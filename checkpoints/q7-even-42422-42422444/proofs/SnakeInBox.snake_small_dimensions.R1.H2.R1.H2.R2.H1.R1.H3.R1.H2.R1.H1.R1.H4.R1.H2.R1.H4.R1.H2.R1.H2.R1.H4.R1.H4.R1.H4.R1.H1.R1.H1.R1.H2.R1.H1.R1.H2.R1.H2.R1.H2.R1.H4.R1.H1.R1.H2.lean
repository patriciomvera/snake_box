import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s17729 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130511271360757822) (lf 57349) (lf 57349)) (lf 90673421238059478307651596) (lf 12765561280206010400794) (lf 102263910383674)) (node (node (lf 42334217805837) (lf 855785095410728998) (lf 42334217805837) (lf 42334217805837)) (lf 16711622839) (lf 15504023779) (lf 1035951071141036076)) (node (lf 1745029) (lf 7822338331541218279556) (lf 2056379) (lf 123159932829786)) (node (lf 8191210140627843104918) (lf 8707854109071898132676) (lf 3244351) (lf 138004682424342))) (node (node (node (lf 1335435) (lf 1130525566220091472) (lf 1335435) (lf 1335435)) (lf 3288719399) (lf 6510321693) (lf 16644137066)) (node (node (lf 1433745) (lf 999906881764573252) (lf 1433745) (lf 1433745)) (lf 4094009373) (lf 1108016365720617126) (lf 7822338323837052616762)) (node (lf 1269787) (lf 1035941177349128326) (lf 25636356158) (lf 136354072445018)) (node (lf 11476967587) (lf 16040730831) (lf 3211601) (lf 1130500274231050272))) (node (node (node (lf 13221568645) (lf 855785093397463048) (lf 13221568645) (lf 13221568645)) (lf 3288702993) (lf 123710025195679) (lf 94568469331996)) (node (lf 5435957261) (lf 12416589985) (lf 16040902830) (lf 1117015865373229114)) (node (lf 8043618172539877081226) (lf 972891882211803272) (lf 3244301) (lf 1130496974085505032)) (node (lf 1035927981531652230) (lf 941365585509941392) (lf 3359083) (lf 138004682539044))) (node (node (node (lf 9739988966106397196292) (lf 999900282413105174) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1515685) (lf 123710025179345) (lf 1116992774689177644)) (node (lf 14027202705) (lf 8338874188302428700867) (lf 1859795) (lf 1026943874033778764)) (node (lf 2080595991) (lf 1679437) (lf 3178785) (lf 1130507969470382092)) (node (lf 90068884532267570048622602) (lf 53332287332377) (lf 3359103) (lf 1130517867088445482)))) (node (node (node (node (lf 286739) (lf 1130525565012131902) (lf 286739) (lf 286739)) (lf 95119232770189) (lf 9224371956933029675210) (lf 136353133191244)) (node (node (lf 112710479126669) (lf 936849888703545382) (lf 112710479126669) (lf 112710479126669)) (lf 34638710399019) (lf 129757741859012) (lf 8043618185729653817398)) (node (lf 10256524826167014998022) (lf 8412670172896167501956) (lf 1711431637323710524) (lf 16644784218)) (node (lf 87046200935750735069642768) (lf 8707854107422429315212) (lf 3178821) (lf 765696606900404250))) (node (node (node (lf 1597603) (lf 6272523563778688778248) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 15101305051) (lf 112163608428568)) (node (node (lf 1695883) (lf 7969930293024530235454) (lf 1695883) (lf 1695883)) (lf 11732412989545260630046) (lf 1630362445917470794) (lf 1117004870256787514)) (node (lf 50031738707987) (lf 119311039013063) (lf 3162371) (lf 16644882538)) (node (lf 8338730055520019054755) (lf 14966972615) (lf 3391829) (lf 1130514567882424352))) (node (node (node (lf 1351813) (lf 6051207673089068548108) (lf 1351813) (lf 1351813)) (lf 3959873587) (lf 1008928926708908190) (lf 8265060165114212745244)) (node (lf 3288604689) (lf 140750240546976) (lf 663601) (lf 15034024032)) (node (lf 88521223397517) (lf 58829979623499) (lf 3211535) (lf 1130512367248523272)) (node (lf 3288653833) (lf 6107603027) (lf 3408241) (lf 1130507971215212582))) (node (node (node (lf 109960357789828) (lf 1071950180137648154) (lf 109960357789828) (lf 109960357789828)) (lf 101717107957927) (lf 123710025113761) (lf 837764095804915756)) (node (lf 5570256915) (lf 1459208065340948484) (lf 958549) (lf 15302557780)) (node (lf 6375596055) (lf 42336231399437) (lf 3326241) (lf 1130525561656688652)) (node (lf 6862972516324592599178) (lf 136904298930389) (lf 3539327) (lf 1130512369932877872)))) (node (node (node (node (lf 1138821) (lf 138004682801220) (lf 1138821) (lf 1138821)) (lf 130304007577741) (lf 9224371956382669815962) (lf 1884299)) (node (node (lf 7527046280383705464964) (lf 1071975469710770214) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 11584825526706189451290) (lf 131407143526599) (lf 1117009268034928694)) (node (lf 86871553228934) (lf 179225630400518) (lf 2105581) (lf 16644833376)) (node (lf 15100813471) (lf 5436465223) (lf 3162439) (lf 1130507970409906202))) (node (node (node (lf 2483101701) (lf 7674566185375712411656) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 15101305045) (lf 136353132675096)) (node (lf 1433759) (lf 12819292319) (lf 7315742797) (lf 119859250413626)) (node (lf 85232590957989897410068490) (lf 114912455598217) (lf 3482023) (lf 138002668888144)) (node (lf 15369347237) (lf 6510223437) (lf 3359067) (lf 1130494776941264932))) (node (node (node (lf 319495) (lf 828753600296828940) (lf 319495) (lf 319495)) (lf 1466515) (lf 53332690018385) (lf 1026937273742688284)) (node (lf 10805715085) (lf 4765294659) (lf 811091) (lf 116561923440716)) (node (lf 14832378013) (lf 120410416455883) (lf 3162391) (lf 138004682309640)) (node (lf 401445) (lf 1744981) (lf 3252619) (lf 1130525563401519142))) (node (node (node (lf 221195) (lf 999900283084193824) (lf 221195) (lf 221195)) (lf 105015642742935) (lf 123709622460577) (lf 8265060173910305767468)) (node (lf 1728659) (lf 117111747289283) (lf 16712130743) (lf 1026940576035717204)) (node (lf 12819112095) (lf 114912724082829) (lf 3244331) (lf 1130493676490096662)) (node (lf 837765199679471754) (lf 136354476007636) (lf 136350985707564) (lf 138004682637360)))) (node (node (node (node (lf 1138823) (lf 138004682817606) (lf 1138823) (lf 1138823)) (lf 1062944631225090188) (lf 6241869901) (lf 136354475368544)) (node (node (lf 647215) (lf 7969930282029413957674) (lf 647215) (lf 647215)) (lf 1126004372998013082) (lf 1108016365720846534) (lf 12214681654)) (node (lf 18143619768329) (lf 127007486189767) (lf 7986733119) (lf 1026943874973302874)) (node (lf 1335331) (lf 6375989319) (lf 3342663) (lf 1130525562596212762))) (node (node (node (lf 4630814725) (lf 828753600028393480) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 14832738461) (lf 868376)) (node (lf 1187857) (lf 12819308705) (lf 15906676909) (lf 8265123232001670463546)) (node (lf 6862900449933387776138) (lf 7969930299079227113608) (lf 3260681) (lf 1130488177992351752)) (node (lf 127005875364007) (lf 123709085556937) (lf 3318163) (lf 1130507971080994852))) (node (node (node (lf 1368199) (lf 6272631657866327261206) (lf 1368199) (lf 1368199)) (lf 12550824099) (lf 12986944728738600517712) (lf 8265123215508996046876)) (node (lf 11879456905) (lf 13624713411) (lf 2023635) (lf 1117009269511323724)) (node (lf 2214846491) (lf 927853687049044106) (lf 3326231) (lf 1130494775330652172)) (node (lf 58827831877675) (lf 14832836821) (lf 3391869) (lf 1130507971483648042))) (node (node (node (lf 1269899) (lf 828759099465662500) (lf 1269899) (lf 1269899)) (lf 9076626847213796245654) (lf 9445746397716005191840) (lf 1117009267363840044)) (node (lf 1286291) (lf 125908377215173) (lf 140754200477880) (lf 1117015867118059604)) (node (lf 14966579355) (lf 114912724033677) (lf 3359035) (lf 1130512368188047382)) (node (lf 26941055131661) (lf 52232909840411) (lf 918836587893719098) (lf 138002669437008))))) (node (node (node (node (node (lf 90117) (lf 1130512370872401982) (lf 90117) (lf 90117)) (lf 97318390292645) (lf 122610379350171) (lf 136351925231674)) (node (node (lf 80999653353768227677749252) (lf 882806693175001126) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 16711622839) (lf 15369789635) (lf 1117015864433705004)) (node (lf 116558702723204) (lf 8412634141899923931268) (lf 958557) (lf 15302606938)) (node (lf 1318945) (lf 8117504253868195217548) (lf 3277119) (lf 1130491477735243802))) (node (node (node (lf 1597579) (lf 138004682899536) (lf 1597579) (lf 1597579)) (lf 4228259887) (lf 6241820749) (lf 981870486713761816)) (node (node (lf 1695889) (lf 999907981276201030) (lf 1695889) (lf 1695889)) (lf 1564735) (lf 9076870067985174806694) (lf 8043699252721969889338)) (node (lf 50029725442067) (lf 114912455614661) (lf 17249018081) (lf 125359358820448)) (node (lf 12013838499) (lf 13893198023) (lf 3244369) (lf 138001058627616))) (node (node (node (lf 1155205) (lf 891813890416492552) (lf 1155205) (lf 1155205)) (lf 401453) (lf 123160269373646) (lf 1116987276057215004)) (node (lf 2214731785) (lf 17248428193) (lf 16040706222) (lf 136353133690956)) (node (lf 1286173) (lf 1663051) (lf 3260685) (lf 1130500272620437512)) (node (lf 3288653861) (lf 1008921229322190992) (lf 3391851) (lf 1130496976098770982))) (node (node (node (lf 79174032212100) (lf 130854232965142) (lf 79174032212100) (lf 79174032212100)) (lf 12349489316) (lf 141302345490649) (lf 900822191598682156)) (node (lf 1204243) (lf 1613893) (lf 1859763) (lf 1117015866581188684)) (node (lf 4228112411) (lf 44535388921925) (lf 3211553) (lf 1130512367516958732)) (node (lf 90068884532267569981440010) (lf 1549291054346960920) (lf 3383707) (lf 1130525563669954602)))) (node (node (node (node (lf 548883) (lf 138004682752062) (lf 548883) (lf 548883)) (lf 130303739125901) (lf 9224371956933029675162) (lf 136353670062164)) (node (node (lf 112711552966797) (lf 972878685722574886) (lf 112711552966797) (lf 112711552966797)) (lf 34638576115755) (lf 129757741858980) (lf 1035930181090885686)) (node (lf 10256632915856673923078) (lf 1630279) (lf 2105595) (lf 15302656096)) (node (lf 10625756950164884619280) (lf 8707854109071898083468) (lf 3195205) (lf 1130496975293464602))) (node (node (node (lf 7158066364012550996100) (lf 6493884492663606050824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879702699) (lf 14832853205) (lf 1638424)) (node (lf 1302663) (lf 12819325111) (lf 1630362445917470762) (lf 8265096210403906191418)) (node (lf 85231410240267290920763402) (lf 114912455614601) (lf 3195139) (lf 137997837049864)) (node (lf 1351717) (lf 16040714439) (lf 3473749) (lf 1130517866417356832))) (node (node (node (lf 1613957) (lf 6272568601973985820684) (lf 1613957) (lf 1613957)) (lf 1499315) (lf 123160269275294) (lf 1117004868243521564)) (node (lf 5436088337) (lf 140750240481440) (lf 202317387923504) (lf 2031816)) (node (lf 10537361549) (lf 58829979639883) (lf 3244303) (lf 1130514566271811592)) (node (lf 401447) (lf 14698586323) (lf 3457393) (lf 1130512369261789222))) (node (node (node (lf 109960827576454) (lf 855785094605422618) (lf 109960827576454) (lf 109960827576454)) (lf 105015777091751) (lf 123709890961617) (lf 1116994973712465964)) (node (lf 1237139) (lf 1459212463387459588) (lf 2023543) (lf 14227947604)) (node (lf 6375858207) (lf 44535388872717) (lf 3227943) (lf 138004682342412)) (node (lf 783720904639398026) (lf 136903762026697) (lf 16644136984) (lf 1130514568956166192)))) (node (node (node (node (lf 1204357) (lf 1130514570432561222) (lf 1204357) (lf 1204357)) (lf 130303739076749) (lf 1810525) (lf 2031751)) (node (node (lf 7527046286980976582794) (lf 7969786166841337839658) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 105015911211163) (lf 127008828350631) (lf 119858981978166)) (node (lf 100065692762246) (lf 1468216364241534982) (lf 2105565) (lf 2031844)) (node (lf 10805813393) (lf 6376005711) (lf 3211591) (lf 1130512368456482842))) (node (node (node (lf 4630585349) (lf 6272631650169745866760) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 15101305037) (lf 14630469656)) (node (lf 1695903) (lf 105015911309487) (lf 7315742765) (lf 123157785346106)) (node (lf 102815008792731) (lf 119310502109321) (lf 3178761) (lf 16846274677)) (node (lf 15369281669) (lf 12396644407632502292496) (lf 3391835) (lf 1130496975964553252))) (node (node (node (lf 581639) (lf 7453250294686092181516) (lf 581639) (lf 581639)) (lf 12550856883) (lf 53332690018337) (lf 1117009266290098204)) (node (lf 11879456909) (lf 5033730115) (lf 13651122103079349665842) (lf 8043735291414593568844)) (node (lf 14832345229) (lf 120410282221763) (lf 3211543) (lf 1130485979237498892)) (node (lf 303113) (lf 12544308438262711230546) (lf 3187075) (lf 138004682555430))) (node (node (node (lf 352267) (lf 130854233047072) (lf 352267) (lf 352267)) (lf 7010591510958326464662) (lf 141302345441441) (lf 1117004869317263404)) (node (lf 10403111059) (lf 125907840311491) (lf 16577781943) (lf 981901274113589332)) (node (lf 14966595743) (lf 112713566560397) (lf 3260715) (lf 1130496975025029142)) (node (lf 1417261) (lf 1794139) (lf 837769595577647158) (lf 138001461477438)))) (node (node (node (node (lf 1335431) (lf 1130517869235929162) (lf 1335431) (lf 1335431)) (lf 1062946280693858444) (lf 6241869853) (lf 15436906635)) (node (node (lf 81605370723245044590002182) (lf 1071975469979205674) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1126002723126591642) (lf 1108016365720846502) (lf 16644489270)) (node (lf 48930482233367) (lf 927851487757353094) (lf 25636552798) (lf 1008926170412744794)) (node (lf 2885984291) (lf 14027448523) (lf 3162443) (lf 138004682457114))) (node (node (node (lf 9463472261) (lf 6494019600652427411464) (lf 9463472261) (lf 9463472261)) (lf 16040452263) (lf 1826911) (lf 2031640)) (node (lf 1140957193) (lf 17248542905) (lf 15906480301) (lf 1035947773545627706)) (node (lf 8043492070650799079562) (lf 936859236700815496) (lf 3326217) (lf 1130491476527284232)) (node (lf 819750800901554310) (lf 123709085524113) (lf 3408225) (lf 1130512369127571492))) (node (node (node (lf 1630343) (lf 6493992586751244533782) (lf 1630343) (lf 1630343)) (lf 12550824083) (lf 12986944728738600517664) (lf 1117012564825030684)) (node (lf 14026940553) (lf 13624729795) (lf 2023603) (lf 123158993305676)) (node (lf 2214846487) (lf 981897982156300426) (lf 3195163) (lf 1130496974353940492)) (node (lf 32438747488291) (lf 14564368581) (lf 3416479) (lf 1130511270018580522))) (node (node (node (lf 1400971) (lf 1071975469576552484) (lf 1400971) (lf 1400971)) (lf 9076653869361651826838) (lf 9445746397716005126304) (lf 119858310889516)) (node (lf 1745043) (lf 125907571875973) (lf 1153058410315055288) (lf 125358553514068)) (node (lf 12819095703) (lf 121510062301325) (lf 3473723) (lf 1130514567211335702)) (node (lf 24741897609229) (lf 12765570287955625001034) (lf 12483387450) (lf 122058139672670))))) (node (node (node (node (node (lf 155653) (lf 1130514569895690302) (lf 155653) (lf 155653)) (lf 97318390292621) (lf 122610245066907) (lf 16644636807)) (node (node (lf 81000833945388945089052676) (lf 891813892429758502) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 2039993) (lf 15369789603) (lf 136350985437228)) (node (lf 1237015) (lf 8412670170696942895236) (lf 893021) (lf 15436824666)) (node (lf 53328528777241) (lf 8707800064226900869260) (lf 3350935) (lf 1130493676758532122))) (node (node (node (lf 1335443) (lf 138004683014238) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 6241820701) (lf 1008892084880637976)) (node (node (lf 1302667) (lf 999913478834339920) (lf 1302667) (lf 1302667)) (lf 4228341815) (lf 59930564976683) (lf 8265060181606887161914)) (node (lf 50031738724379) (lf 119310502125765) (lf 2105593) (lf 136354744500320)) (node (lf 15235063971) (lf 14966972619) (lf 3342673) (lf 1130507970812559392))) (node (node (node (lf 11074117765) (lf 999900281473581064) (lf 11074117765) (lf 11074117765)) (lf 11879686289) (lf 1008928926708908190) (lf 1116994972638724124)) (node (lf 3288473609) (lf 104465954111648) (lf 131407076245678) (lf 14228717652)) (node (lf 18143888236557) (lf 50033081294923) (lf 3326221) (lf 138001058430984)) (node (lf 2617548809) (lf 1008921229322158224) (lf 3457387) (lf 1130500274633703462))) (node (node (node (lf 900799099506311300) (lf 8191075029336124031002) (lf 900799099506311300) (lf 900799099506311300)) (lf 1499191) (lf 123710025179297) (lf 7527109346167288709164)) (node (lf 1812127763) (lf 1459212463857246274) (lf 1728691) (lf 136353132920908)) (node (lf 6375596059) (lf 51132727140427) (lf 3244321) (lf 1130514566540247052)) (node (lf 102815948431523) (lf 189122443157528) (lf 3408255) (lf 138004682588202)))) (node (node (node (node (lf 548899) (lf 1130512371275055172) (lf 548899) (lf 548899)) (lf 97318390243469) (lf 9224371956933029609626) (lf 15033171979)) (node (node (lf 6346382602072256233604) (lf 999900283486847014) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 34638576050203) (lf 125909249589412) (lf 1117004869988352054)) (node (lf 10256632915856606773254) (lf 1468216364241534982) (lf 2056429) (lf 15436873824)) (node (lf 10805829789) (lf 1695823) (lf 3227973) (lf 1130500273828397082))) (node (node (node (lf 1089541) (lf 828744803935240200) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 14832853197) (lf 123158724870168)) (node (lf 1433735) (lf 12819325103) (lf 1630362445917274154) (lf 1026937275755954234)) (node (lf 85232590831888008332066826) (lf 119310502125705) (lf 3227907) (lf 137999045009434)) (node (lf 11611185315) (lf 16040845519) (lf 3178841) (lf 1130525562998865952))) (node (node (node (lf 73735) (lf 6493929530858903093260) (lf 73735) (lf 73735)) (lf 1532083) (lf 122610177917086) (lf 8043735265026314502172)) (node (lf 5436219409) (lf 140749837828256) (lf 974947) (lf 136354475868256)) (node (lf 14832345243) (lf 58829979607107) (lf 3260687) (lf 1130517864806744072)) (node (lf 319497) (lf 14295916739) (lf 3482023) (lf 1130514568285077542))) (node (node (node (lf 109960827576452) (lf 828753601639006240) (lf 109960827576452) (lf 109960827576452)) (lf 105015777091735) (lf 123709890961569) (lf 7822338316140471222316)) (node (lf 1269907) (lf 1459212463857246212) (lf 974903) (lf 16644735060)) (node (lf 10805829787) (lf 114912724082885) (lf 3260711) (lf 1130488178931875862)) (node (lf 837765199746654346) (lf 136904298930377) (lf 136349911965724) (lf 1130517867491098672)))) (node (node (node (node (lf 1335429) (lf 1130517868967493702) (lf 1335429) (lf 1335429)) (lf 1062946280693907620) (lf 6510321755) (lf 2031755)) (node (node (lf 7527046286980775231620) (lf 130854233129002) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1126004372998078634) (lf 135805726941383) (lf 15302311990)) (node (lf 100066162565254) (lf 113812943986883) (lf 1941725) (lf 2031846)) (node (lf 15100813469) (lf 5302214727) (lf 3227975) (lf 1130514567479771162))) (node (node (node (lf 2483134469) (lf 6493992579054663139336) (lf 2483134469) (lf 2483134469)) (lf 12819226795) (lf 15101304989) (lf 15033171992)) (node (lf 1695919) (lf 860289795624386718) (lf 7315497005) (lf 12483117114)) (node (lf 102814874558611) (lf 119311039013001) (lf 3211529) (lf 1130480481410842632)) (node (lf 1026915284114751620) (lf 114912858317001) (lf 3473755) (lf 1130500274499485732))) (node (node (node (lf 1122439) (lf 999900281742016524) (lf 1122439) (lf 1122439)) (lf 12282388643) (lf 53332689952801) (lf 15436316700)) (node (lf 14026940557) (lf 5033746499) (lf 2056439) (lf 8265096220299510841420)) (node (lf 990879889489084556) (lf 120410416439491) (lf 3227927) (lf 1130491476795719692)) (node (lf 401417) (lf 14564368595) (lf 3219847) (lf 1130500274902138922))) (node (node (node (lf 614411) (lf 1071971071261540384) (lf 614411) (lf 614411)) (lf 9076653869361651925158) (lf 141302345375905) (lf 8265096202707324796972)) (node (lf 14161207443) (lf 117111747322053) (lf 136356019617974) (lf 1117012568583127124)) (node (lf 10671579287) (lf 130305886871693) (lf 3309867) (lf 1130500273559961622)) (node (lf 26941055131685) (lf 52233044189259) (lf 12214951990) (lf 138001998348358)))) (node (node (node (node (lf 1597575) (lf 1130525565817438282) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 6510321749) (lf 16644866187)) (node (node (lf 1187979) (lf 1071975470381858864) (lf 1187979) (lf 1187979)) (lf 4094124077) (lf 1071983720075411622) (lf 1026943872557383734)) (node (lf 48929945346057) (lf 1035937878814244998) (lf 25636552766) (lf 1117015867520712794)) (node (lf 2886000675) (lf 14027448519) (lf 3195211) (lf 1130493677161185312))) (node (node (node (lf 1122437) (lf 828755799051681800) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 6510338139) (lf 16644866072)) (node (lf 2214731789) (lf 12819243169) (lf 130307430383788) (lf 981886980462428218)) (node (lf 8043618172539944263818) (lf 972888033719779464) (lf 3178765) (lf 1130493675550572552)) (node (lf 1035923583015338118) (lf 1008921229322191048) (lf 3490145) (lf 1130514568150859812))) (node (node (node (lf 1122313) (lf 828753600967917590) (lf 1122313) (lf 1122313)) (lf 1515699) (lf 123710025212121) (lf 1026943870812553244)) (node (lf 11879587985) (lf 14161600707) (lf 2056419) (lf 16644669516)) (node (lf 4228128799) (lf 981896882577490058) (lf 3244315) (lf 1130500272888872972)) (node (lf 58827831894059) (lf 990910679573217476) (lf 3473789) (lf 1130512369530224682))) (node (node (node (lf 1663115) (lf 828755801064947750) (lf 1663115) (lf 1663115)) (lf 9076653868811560468630) (lf 9445746397715736690848) (lf 123156845821996)) (node (lf 1286277) (lf 125908377247941) (lf 140754200232120) (lf 136354744402004)) (node (lf 14966579351) (lf 130306155323533) (lf 3522875) (lf 1130517865746268182)) (node (lf 26941055082509) (lf 12765570287955625000986) (lf 981886982408585274) (lf 138003608961118))))) (node (node (node (node (node (lf 548869) (lf 1130517868430622782) (lf 548869) (lf 548869)) (lf 130304007577771) (lf 122610245001371) (lf 981896878281670732)) (node (node (lf 81000834017446539126980612) (lf 909828290939273254) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1531963) (lf 130307497435301) (lf 102266795671606)) (node (lf 84022336846697872777953286) (lf 8412670172895966150788) (lf 761917) (lf 14630600794)) (node (lf 10625473221738958618640) (lf 8707854109071898132620) (lf 3547567) (lf 1130494776270176282))) (node (node (node (lf 1597587) (lf 6051162634893771505672) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 6241755165) (lf 981886979388424216)) (node (node (lf 1433739) (lf 130856783380574) (lf 1433739) (lf 1433739)) (lf 4228341807) (lf 58830516477995) (lf 918836585679126586)) (node (lf 50031738740763) (lf 110514274869385) (lf 2105569) (lf 136354878718048)) (node (lf 11476983971) (lf 16040714443) (lf 3375445) (lf 1130512368859136032))) (node (node (node (lf 13221601413) (lf 130854232850440) (lf 13221601413) (lf 13221601413)) (lf 97318457409680) (lf 123160269373598) (lf 7822338307344378200092)) (node (lf 5435957257) (lf 140750240546992) (lf 131407076245678) (lf 14631370842)) (node (lf 10805813403) (lf 58829174317131) (lf 3162383) (lf 1130507969201946632)) (node (lf 319525) (lf 1008921229187940496) (lf 3285391) (lf 138001058676774))) (node (node (node (lf 900799099506311300) (lf 828753601236353050) (lf 900799099506311300) (lf 900799099506311300)) (lf 34638307581975) (lf 141302345490641) (lf 8043618180232095678508)) (node (lf 3422773267) (lf 11953868503918561476612) (lf 1126035161941164210) (lf 123159530176596)) (node (lf 4228112407) (lf 44535388921869) (lf 3277089) (lf 1130517865075179532)) (node (lf 102816082649251) (lf 123709622493385) (lf 3506559) (lf 1130507971886301232)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130514570298343492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 130304007577765) (lf 9224362949183415074970) (lf 1884295)) (node (node (lf 7526974222789667537028) (lf 130854233096230) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 11584834534455804051498) (lf 1062975421309026468) (lf 1026937275487518774)) (node (lf 819742003734659206) (lf 1468216364241534982) (lf 2056413) (lf 15033253984)) (node (lf 123705863954589) (lf 5436465227) (lf 3342661) (lf 138001058578458))) (node (node (node (lf 872488965) (lf 828750301493461000) (lf 872488965) (lf 872488965)) (lf 12819243183) (lf 14832853149) (lf 13690830872)) (node (lf 1695879) (lf 12819325087) (lf 893035) (lf 1117009268303364154)) (node (lf 85232590957989897477251082) (lf 119311039013061) (lf 3252619) (lf 138001997799494)) (node (lf 15369281699) (lf 1712209) (lf 3277145) (lf 138004682506272))) (node (node (node (lf 188423) (lf 6272586616372495335436) (lf 188423) (lf 188423)) (lf 1466531) (lf 1843297) (lf 8265096193911231774748)) (node (lf 9731940489) (lf 1597507) (lf 974931) (lf 16644636778)) (node (lf 10805813389) (lf 99739700883462732043010058) (lf 3293455) (lf 1130525561388253192)) (node (lf 3288637449) (lf 14698569875) (lf 3359091) (lf 1130517866820010022))) (node (node (node (lf 106507) (lf 1071953479075233824) (lf 106507) (lf 106507)) (lf 101717107859607) (lf 141302345441489) (lf 8043699245025388494892)) (node (lf 1466515) (lf 125907571876035) (lf 16712130791) (lf 8265123246295321624660)) (node (lf 10805829783) (lf 130306155323595) (lf 3195179) (lf 1130491477466808342)) (node (lf 837764100167843978) (lf 123159866671304) (lf 837764092583575559) (lf 1130525564072607792)))) (node (node (node (node (lf 1597573) (lf 1130525565549002822) (lf 1597573) (lf 1597573)) (lf 1062946280693907596) (lf 6241869909) (lf 136354072715354)) (node (node (lf 647185) (lf 1071961176327831594) (lf 647185) (lf 647185)) (lf 1126004372998078618) (lf 131407143297191) (lf 15436529718)) (node (lf 819742003734659206) (lf 127007083520195) (lf 140754267504860) (lf 2031722)) (node (lf 1008894837821505680) (lf 6375989323) (lf 3260743) (lf 1130517866014703642))) (node (node (node (lf 4630618117) (lf 828752500516749320) (lf 4630618117) (lf 4630618117)) (lf 16040452267) (lf 14832804045) (lf 1884184)) (node (lf 7600842271574581133446) (lf 12819308721) (lf 15906676941) (lf 16644522042)) (node (lf 120409073885339) (lf 972891882211819716) (lf 3227913) (lf 1130485978969063432)) (node (lf 10846928735012479320070) (lf 123709085573321) (lf 3490139) (lf 138001058660388))) (node (node (node (lf 1237127) (lf 130854232883212) (lf 1237127) (lf 1237127)) (lf 12282388627) (lf 53332287299617) (lf 16644276252)) (node (lf 10805715081) (lf 13356277955) (lf 2023651) (lf 1026937276963913804)) (node (lf 1302559) (lf 8043708269824413548682) (lf 3277079) (lf 1130493675819008012)) (node (lf 1400875) (lf 14295916741) (lf 3375485) (lf 138001058709546))) (node (node (node (lf 1155211) (lf 828753601907441700) (lf 1155211) (lf 1155211)) (lf 9076653869361651925142) (lf 8302034753247350751392) (lf 1035944474071171116)) (node (lf 14161240211) (lf 125907840344261) (lf 140754200477912) (lf 1026943874570649684)) (node (lf 12819095707) (lf 130306155323589) (lf 3457325) (lf 1130507970141470742)) (node (lf 33538393350187) (lf 52232909905995) (lf 136351656796214) (lf 138002266783818)))) (node (node (node (node (lf 1204363) (lf 138004682850378) (lf 1204363) (lf 1204363)) (lf 3288719403) (lf 6510321741) (lf 16644882571)) (node (node (lf 1302673) (lf 130854635896894) (lf 1302673) (lf 1302673)) (lf 4094124061) (lf 1108012517094375590) (lf 136354744156214)) (node (lf 48930482233353) (lf 1035941177416278150) (lf 210014640521278) (lf 136354744451162)) (node (lf 11208532131) (lf 14966989007) (lf 3178833) (lf 1130496975696117792))) (node (node (node (lf 11074084997) (lf 828759097586614280) (lf 11074084997) (lf 11074084997)) (lf 401455) (lf 6376087631) (lf 16643866648)) (node (lf 3288473613) (lf 17248542881) (lf 16040902862) (lf 1026943872825819194)) (node (lf 8043618171440365453450) (lf 972891882211819656) (lf 3195149) (lf 1130494775062216712)) (node (lf 1035927981061849222) (lf 8265082710607389065360) (lf 3514795) (lf 1130525563267301412))) (node (node (node (lf 1677860873) (lf 6494019608349008805910) (lf 1677860873) (lf 1677860873)) (lf 1466533) (lf 123710025212113) (lf 1117015863359963164)) (node (lf 14027071633) (lf 15235342531) (lf 2056371) (lf 8265123241897275113548)) (node (lf 6375612447) (lf 981897982089117834) (lf 3277083) (lf 138001058463756)) (node (lf 90067113590792198824411146) (lf 1777753) (lf 3506557) (lf 1130514568553513002))) (node (node (node (lf 1155085) (lf 828759099599880230) (lf 1155085) (lf 1155085)) (lf 1515703) (lf 9445746396616225063072) (lf 16644407340)) (node (lf 1745053) (lf 8412670172896167502018) (lf 2056411) (lf 136353669791828)) (node (lf 14966841503) (lf 130305886822541) (lf 3211583) (lf 1130525562327777302)) (node (lf 90673421238059478307651620) (lf 12765570287955624935450) (lf 981886982677020730) (lf 16846274744))))))
set_option maxRecDepth 524288 in
private def p17729 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8140f649b18462130a4abc957013526be2a4809a92470a3404d8923025526b63ea828d0fcd26ae03d898a9353140403d820303dd269e146812a933b25ac2a0499181ca041a4c5c501132125e602680c302b6061c083893f0ac918e631c850b13161e344ce89790e7207243c7878704d60b2a4bcc055007a018c05089790f3526764ce8739134b01544d1c03d11fd26764c5878d039e26724c7c055131d262e4c5863909be13544d1827f04ed268e31c84df09aa268c13f8274934718e4137878e934316944cfc5850a8926764ce878e92bb01dc069820d12b926460d3823303e11ad648889908d3308b40dd46398c721ad41528698933b09843c2499b813e02ac4a1499989861e6a4cbc2311305265605889918166130c3c046b58a021ad2489c1c30f7118e64c8826109be098c31c891b056e24063c281d10f1918e626f82630f2201e407688fd0156240431c45b38bb616ca480c9950f220ae448089130f0604644a18738932b13fc28080ed123604fc47e8995028e03f404f87a500c604643a3499193221fca4cac79112221dda489c91312361db24c9c9110f1d16a62ed85a89323246c3c7498f81b2250a4c6c1f10fb1262e15b878e93130654165491182ea24424c3c07909fe1404076814b027d247e068891e930b08f44c1c3a10985260601f8974917f22fc39c497f875a130a4bec3a1016d25ee10f82210f85251602787e3128a05a40864979807a25d24b3c399072e259a136c50102f609b415a47b1839e1ec24bbc23d0985246e076891a9217027c052890a92eb015403180a3098525be1c684c292c303b447e476f92c21db40ac876e8eaf25bc3ab875a92e713fc3ef88e50fb925c60e181c90e7925be0fe81f90f6525b62b2896b8ba214da08ac0570229244e0bd826d1225033e067806292d304640c349678f9a23943e54965809e026c49e810c8af3178c2bc49638192031439d496182b605843c1475783ea1d5a032c03d00c922e628084df09aa05c415c82790569173e2ea853e89a7134c28488b90b9d178628488b90bc1257e40a895b10412576022808c92b70ea44a6495982b2051404d808512af151c2e9853c8cfb0e6c33e452f8a5e25562a5809a92a717442ca495180a2014c3e5467d80ee13fc33e494f85aa0c4a4a6c4ff0899252e01281f092931fac47287e8922301e4488494791ca205a4a2c0e301ca246c3c5413d828e04f24a1c03d00c525061cd80b6927f17442aa493d8aaa17442a5493b82c205943bf493180e201cc3c5491f80ee053c48549198ba6154247cc50b01a20b32320c50d0a021904498807711f2247c11c8919042a069c0f84939833601cc1bc83711022207c01c82d3001d24d62c88560923f23e43e08931123e1f4c0e287510076234247cc9310c8208343f88045123e23e43e981c9126923e602c8239033e23e40dd4149829204f249bc1c90fe124d64688750926717542ad49318c8224642868501042e086c03d8235125d247e320850d0a0202740508245123e085c10d892f834207c248fc641048a1fc4480850b01a2033c166891f0ea124b627f88e506e60dc440c881110460b44494882512570e9422645918ba61642494c39100a60594493c09b0a9614bc492c5950619248e2ad85d50a91190632087fe924315840c4490f830e026c4878560827b140427f807902792436486814500ee1daa482c4df09aa015c02c82791209247e135891d83921f4a48dc17711f9244e075810e8cf715442e985328c83190448987e5056e1fc40fa82610f81190628086410ffe09fc48282b50142246a320c6410cf5246e11c822f0fa61fc40e481c30ea21f0401f80628cf713fc33d4919856e1ffa489c50100f6244a33ec37106b51906287850b09fe027c05280b302fe05dc0b888250f361ebc21e83f9121a207c1ad86410cfa05541b8847a922f00ec031491581a6091a488c50109fe2442489c23503d924460798140921f174c2a3490d828605143b5890b80860232484c4ff07320e5c483c81911ca207a482c501015602b415a49038b961f02480c501013e028415a45cb833e06ea034c05500d114c629885ca9183010446048ff81ae018a47ec50109fe01e40a048fb8752113247cc26b0ffd23de17a88f5886e0f72044c439011123ce2788525050613ea0d1c1a3005523c6276851e91df037c16648ed8b4e16c62f185b08113064c0448154878f08cc0f543bd877a028c1e348eb8026009c18048e9852e0a6c03d81a1046a07aa473c05501b2018a233c2db08cd239603e83a305b60d7a14dc5010535238e1d4817d0889238605180b3032d237e02d831a80cb015406b80648003001c002800107220c3408488dd8b2e236e2e38556834b093413141a38346069427348d980b60e8c18d48d7875a02da46ac52509f9234e06b88d180aa018a467c0eb02052336219838a919712ec28b48c988d2231e1cf83c4918b0ecc2c885d30b3d131611884c488cf01f41d1835688bf119c22f8516917f1d2c1fc874e888f01f416c88be8887111c0598442918705cc234839f0891230602a80db0662019245fc36d07360d5a45ec39d06560c6a0d7c1b3035e00aa45dc4390a2d22e62f185d6916f08dc0f648b5834e07a2459c5090aee17342ee48b1897622be2198516880310641a48400915b10541fe48ab8bc6178207bc0f70275) (ReplayFast.packedGroup 6 0x270605589958a8620941fc890789fe241a485c4ff1006202447283f910091dc64b983f90fc502ae2a186410156150c405458386c20d6a29bc7730ea61dc4485819b0a6d0aa60268119021102ae01689ab0a861f942a189bb020e00b44d58931132a055c0268999013615242ea856f051a02ac0ef81f3138102ae2a189bb051a041c01689ab126226540ab804d1332026c2a685c70b0602c405581991356266415481ba9383073c4dfc09f0162091a4dec04d0136152c2e8859505a20c3a154c265055126ee083879a9333089c3f249958a860c2c01689ab020e055c1cc8391121e1e6c3f28641104a208c33e880b02e605f43b5828d0f5e1e040a2831b82320c6a4c6c35f0fbd261e4b585a2839f073c05980b109861fc24b3c2a109a50d36113828d00160034098834d03c5073e05980b109861904405802d135619043dc8967020e00b44d5893102ae01343d789b702e62094484809b0a9a171c2c182a9039e240a4bcc8e51039259e05980b10986190428581830595251e08c8978925f04644c8490f90320e5440f48b98a8e026a3dfc67d10091ee608582230fb100b605980b1098600b23dbc28d0d71041627f8397073220144728802805b00b40bd81050a531f4c114880a820b14a4016816f02f6041405880a50a021f4c3d7880b104a1edc3f281f1034207143e047b7820e1e6c0388157009a242404d85490baa15bc2ad80b3013e029427f828d033a077c0f9890d025604bc005800507f2207c472835b10320d844ac876b0cfa24a441147b3928e20723cec1a1038a1efa3aac1c5125d16063c381c90f1914a6016816f01861eba016c02d13290416016817d132900b626f84d5020a00b44b38755054609f408381c90a521e0c3c782c10f1914a60e281c904ce08a40ab804d0a521e844e2819d051a0aa42c085d10ad606da294c1c50392099c0588529051a24bc16087d713521eda3aac967005a1d543d281c90fe60b043f34755816204140168967117207243d182b70f4115460ce828d0a6f07cc0ef45298a021a1a016c02d016602c40c0c4c30c8100b608c80c3020e055c026802d0302072429487910fce03944c889790aa2050c0a285d30ec214cc030895d00621ee2294c181005a041c05980b11332055c08c8229038a060c05980b1009a142c4c885550ba2160416582a909860a3409f4181805a060c0828107030204640ab80b1009a1e1c3e480e5132214a44bc85550eb2050c2e88581121614dc3e182270b730a34154402d805a259a2a1c0b30162130a29bc9b304121ec43e24529820e1e1c03881190186055c05880a50a0205140c3831b0ace0a342e387c30a8607b40f9802f01050c6e07280710d6a04aa016c1070232030c0ab804d04ce1e44072802d0286061c2b285d10aaa0422016c2670f660414016831b005e00c43b087b912ba07242dc431b820e1e440728071030604140c08119018602cc05580a5009a143c27f850b00c214cc2e98529001e0b3c1af8443100a11fc16982d51002200c192831a805b041c3c880e500e2060c08281810232030c05980a5009a13fc01680610a66174c294800f059e0d7c2218805089e14da016c09f014a00b401780330ec21d544004537820e1e4403880c302ae013403085330a6e174c2e885290aca003c0c482d30f3a20023d9c0b1014a14040cc819d13191e7604f80a5028a1d84021875586f2023a35ac4ff0ab617542b181890c1b113c221413f8fca26a43e04107937605b40bc80b3016226ac3d9813f121e041a09fc50f0a1601cc03780750f3e1d6c3ef867d08f61f8422a860c820f041c4d589c6820f1ad40b6817702ae029402684ff0a0226fc08381190f461e943aa8227005e03b404d813f0a8e050c2e9853d010607ec130879c8217089c10f87e6820f05dc0ab80b3016201344df81070136089c4de4107820e1ad40ab804d0216152a3aac9870ea926fe0b687bb816602c43dd410b8ba2155408547b382f202cc05884c31049172e05980b1072a205c4128497892e131a083c7b302f2099408387d10b96074c3df47b38f6626ee0838967816602c426187d292c713fc4b347b3816602c43d9890f898624223d9c1d30f651eee06189ba8f671eec2ca85d10a9609940b6817702ae01342e587b30f721e7403982270186026a3d9c9ab0b961eca3ddc7bb1356099435a816d02ee055c05980b10156029402684ff0a0206ec0128029027e0d7c0a187a9100a1f7c061811900e6089c48745cb816202ac2e547bb84ca1eea481c265016202ac48147bb816202ac02681bb0382067c4a7856d03a61f022b6c49703a61eea083c6b502da01744e081070186258c3d04107938226fc0b680b1009a07240e287a1125e15b42e385570ace041a4e0c16d038a270c05980b11382272426187c0939326a44e3c0b30162130c3f249c58f3e26a43ce49c3813e02c406180bb0f3a1d541068246938326fc0b680b3016201342b685c70aae159c08389bb89861eba083c157014a013427f85010232041c0c380e3137526fe0bb80b301621ad413389bd8986202a35ac0b10d6926ee0a1813e8b731f9c13387748adb08940ce856d036d15d648488248a9f153c0ef85b90ae924be28087b50faa01ec49749b7936e1e6a4d4c1a1135126e602b817d022126de14687e48b1b17442c649b58b0a16624d9c0770a02)) (q (ReplayFast.packedGroup 6 0x1c40268163020a1f8c1138926820b14044c5852c8133049c04c823b0462087405a80a707f2059403884ff039e239433e835f059e14dc082804d073214bc1a24537818a02ec3ae4345809a24920fbc7d503b707243e141cf847608c4056412b83ee134a093c099047608c410e80b5014e0fe427f80ad11ca0d7c167812702531f3c0e487ec824f14dc082c7cb03921fa2056c7eb03921f3204cc9830986026408280ad07f20594038802d0a1e142c280838d074e20141a2881b056a048c063826501ca10f44b286b3043e11ec15e87ea815b0fe4261850101520e9c05687de820b260c08241078a0201ec0f8801b03b504163b88105044e073c1fc8165013201c402681231036039406383930136151c2a4854b0ba617542e8859f0ab615bc2ca812b0986206c1c980c70152028c1d588130252049c0ef410587f213fc082810700fa0e9c00e835e839f260c0e741db8a1a140403d81ed03e202dc0d086a6839f015c04c8107044e1dc4261807107f2206c0638165009a0e4c04d854b0ba216542a485d50ade156c2a385d30b3e015c01680a901460eac409812903be049c09580e3022104a6026800d061d049e0a1850f0a1a07cc093808d0126011c1c0412790360e4c3b28081087a0eca083c3f9020a172c2ae8972820b14043ef807b015b262c0e74099824a04a40ed8099015a08f429f8808815b1dfc01685010a7e202415a8265128e1eb415c87fc813304940938071009a026405683af0d6a0874118823d046e041c3ec81050fce02ec01781f90717255c0414347803a02da056c09900e2143c27f850d015a01f41d3835b06be0b3c16c838b00fe1ad410e823d020e0d1c48546b58ee202b604c83f903b604a4092802d0a02048c402823d056a09944a387a905721fda04cc3f909fe140414680990036006400e80ad015e07c44c641db83b614fc404823d04db09b43fe453f8a020a343f1807b131608dc296c1f10f3a1f420edc0570132076c485823d0ef1076e02b809907f204a4092812700e2013427f83990d6a1e9c1d783a1130a041c40280bb005e01f41ad835f06c20b3c04285410a7e17442ea852d0a92003c0ed809a8f4f0fe402b80990a1e13fc286834500fa0e9c1ad835f059e0b641c5807f0ef2087411e8537020d1de61fc83450ee30e9c2614345900a08f41a246b58d6a0e842b889770fb11ad602b802d0a1e13fc28686b500fa0e9c1ad85cb06be1f6416c823d04da0e2c05b80d311f11ad63ef8805046a0d1613687f681330fe4280828d068a1dc403d898b046e07c40d085cb01311a9e06a821a8b97140403d823703e200a427f83a706bd026604c87cc868b0a341fc8125024e01c4016804d09fe0e642e58345075e037c1d085710fbe02ac03e835b017600bc05b8361010a08744ab434587f200b428784ff0a1a0c6c03e83a706b60d7c01482cf05b20e2c1a280d10a6e02dc11b87e08b970e641fc8071009a13fc2ae83af074215c43ef879f015601f41ad80c3005e0d844ac821d098515c61d0856d846e130a2aec3f9005a143c27f850d0a020c6c03e83a706b60d7c01482cf05b20e2c03f83450a6e02ac11b81f08a6f01c41a3c0c712510d16280821d044602dc0f880d30fa90c6e28087df00f6262c11b81cf83e21f340d08099838a1ef2016c0b1016600b426189ba805b00b428084ff0d6215b405880b3098602640b88536805b150c01680c7017607840e7881e83c31dac33e8822839f02640b9854307f22092083c809100e1d841fc87be81571f8c3ad87e107f219f43ef40998f7600b60168107016602c405580990f26125c4dd40998156041c01689ab1262055c05980b1009a02640f0816f02e205cc0e785cb013615242ea855b068a125c3f287810636202a1a2c7790fba200c18dc0e5051a04c20f0c157068a05fc0be854303c20c6c4e141e18a860d140be817f013202ac083802d135624c40ab804d09fe14042b681e10f02202c072828d0d7a04c42ae87af120e17440a28119071e0d1c29685550ed6264441186a31272240a0f0c56d0a8602c4059802d01560d140bf81cf0132041c4d5893102ae027c026809b0a9217542ad856f03c115b62a189c2868b00b41a28543016202cc0558641039d0d162a1802d0156172c04c8107135624c40ab804d013619042a485d50ade156c4988157068a04bc3f28537851a202a1a2c157013e1f940f0c7af1016243414681f3026200240ef4099815602640b9899482471dfc1fc877a813302ac0168157016602c44e0817f02fa02640f08123092e0c6e405828d0f020c6c3d7412382fa05fc0558107005a26ac49881570f4e1de409181190d6907864d587dd092e1f920e7c1cf044e200c24b880a839f26ac3ec87dd092e2662091c7790fba200c07289a6813314dc2a187af005a26ac05587e5039e041c498809f009a051404c8123024a1404483890d0ed60e3c1a5834503e6083441186a703c21f0449c85710ba214b229bc9c102fe00b44d5856d0a6e1d4e4cc880a8a6f27042b68107005a26ac4988157009a026c2a385490ba617542b0856f0f5e04940a1817d039e041c01689ab1262055c27f81450a6e0464221844f031514de3a9895d0a6d270e016897993561f922b6c1430156073c01680b30162131c24b87a7028a1d8c4ae856c8b9702cc05884ff0986242440b85cb12f1) (ReplayFast.packedGroup 6 0x17542ce856f0ab6026427f8501104604fc48380e1051a06741a6834f0bfe04bc0ef83610102050c0f980930ed51aee26e84d50946026427f8501027e0a3435d4771815e1dc429487fe901b20641ce88228fff1f4c0b18071009a026c2a485d50b3a15bc2ad809909fe14044128733104604fc1cd881f051a06741a686bd025e04c40ef87cf869e12942538519084e03a407389668ee3058c0578071009a0e9c1d083ab10361f3c40a82290637026c2a585d10b2a253a057c0af063600b427f877108991f2e2c987bf8baa1672057c0af071a0e441c789b1120d02be18d802d09fe02bc226476380f608ac05b435b80fa0d6a057c31b075a14a41d680af00e2058c026809b0a9217542ad8099005a04fc146813101c60394088878086370c6c3b187b7936214b23d9c4ff07260e3c3d94763863626c43d782c10ffd151e06e819686370c6c2a38803075614b22a3c38d06360264038804d02c6151c294809b0aa315242ea856f0ab6058c0388907027e0d342a485d50b3a156c0b1838d014602a404c8071120e04fc1a7828d06c20d8c1b3812f10221dac0a18047011d151e0b1838d016a02a40388501074e0eac40987cb0452026c2a385490ba6175429e855b0ade16742a8834f000e0d343ee80ab03da1d8c0f980868aa308a405180a900e20d841b18367101a1d8c05580470fba1544048431b863626c4296831b136214a41c88071009a058c04d854b0ba216543df47af875e142c287847b013213fc28088250f5e04fc22a87b68f7f0c3416782d50f7e207a18dc31b10121f240b2852d07220264038804d074e201416a81cf0eb3164c2ca85d50ba216742a5834f01360d9c112876101561f6218dc39100e201340b1831b0a52026c2a585d10b2a15242ea855b02c60e4404c80710b330134186800b02620a3409f431b874e058c05a80a9072201c40268501124a026c113822906361f0c16a80ab03da0c343ac81f30b320d9c4cf852e924b01342a4854b0baa17442ad8595120a0c32486c0af01d60442482c163013201c400582d502620a3418d490392ee14b2056c09b127a042204cc09909fe00b4056844c91f3130c11e85568edf048428081590ede1e94405c27105691f6e27f88c3057a201a3dfc4ff0f7b01f41af47bb920a02da3d3c1c90f9502b605680990ee30eb429640ad813202b406180c7018a1e9c3b884ff1362208c46187ae8f4f13fc3d088c30fd91e763b380ab0fc11de63f280ab0ed51dc605680c70b06026235ac56d120d04a627f83a50546142c4d881290d67230c16540ad89fe0264016892b0159007603e84ff06be0b6400e835b0a1a08b41a380b701a62332056c099005a13fc056838d0899125e11d84968cfb25b40c540ad815a19f2353c22d098519f627f8099005a167e22683a9075a20620e2c0a3016a091a056c099015a071440f855d875a15b2056c59f0aba02b22e1c5c30bb6179428d459f8132167c11681c512fe207a0e2c1c5044e01c40b1804d0136152c2e885950132073c306459f813215740f0881e8abb0714113807102c6013404d85490baa15bc2a385d30b3e0a3404c860d005a13fc2ae834903c611340ce83ad0fa5183601684ff089a160e1cf83ad1045157627f860d0765071604c855d0fca01ec4c587d3126e04fe3f2807b13161f4c0e2813e8abb0eb42ae856d8476130a2aec3ad03c215b40fb435d86ba204c3ee838f0ae220521aec39507221f7c2b8881a868b088c11487c483c30eb44d840ab845626ca04cc099104a02ac04c83450cfa14b40b2807106ba08b42ae835d045a07821aec6a7044e1acc0f0c909044e013404d854b0ba216542a385d30b3e14f427f88e510321fc41ae807d09fe078441181f90736160c29746b3805a0d1c484804d0136152c2e885950a8e174c2cf84ff11ca20641ae88228cfb02641a2867d00fa13fc05a835f059e0874472890902ca01c402686b30d4e026a359c54b0ba21654484804d061a206233ec0990cfa14b21a3c07d09fe0d1a33ec099068a02ac0b280710cfa1a9e05d80c703c119f61138909009a026c2a3854b0ba617442cf85950a7e13fc472881900fa2424016835d10460d1e1cd80e1068e0d7a1aec04d00fa13fc21e830d07660b3c1b0835c81570264055852c8aaf1f240e487e68a5b190440540ab868a01f404c890902ca01c402684ff015602d410e835b06be0d8416782d90a5a26ac11687db0faa00cc062809b0a8e174c2c482e88a5b02ac296822b0aad157606280c70a6e19f43f64557813214fe49b87d28a5b02643f240ab868a026405589790a5902ae03e802d0a0202e406280bb018e02ac0f8801b016e0e6c3f689b30ecd14b604c82a30a520d14484816500e2013404d85470ba614f4296452f805e021a296c07d00e200b427f85010fca07b40f881f3005206841ae87c106c224b401880870ed50d1604c83f9103d04160e487f7056e1faa04cc099020a0d143b8410581320d144c18099020a0d16118823b061f1fbc136c1c90fa1041608284c2839f0e3c026894e824f013418741058132207441080a90756205c0938809020a1f8c0e7826d1275073e280802d056a026440e82d5071e01341878265103a0e3c0638071009a16542cb85d10b8e152c2ab809b043e08943f787d1057a09c43d6892f0245049e04c83ab102e0b54054838f018e))) (q (q (ReplayFast.packedGroup 6 0xe443d340e9851a099c344409389fe252200ec01d0c82024a073c95b0fdd024e049801d01ce26ac3a9852d02c601c4026809b0a9217542b7855b1356007409f40e78126007448e4093801a1fc400ec01d005a1404049823d056a039c2b6826b0b31039e00680e7021625da073c7e9075625da049c01d001a0264038804d09fe1404049810d135615b43dc83ad074e0eac306872f1026205c40187dd01360a342a486bd0baa129425385190ab615bc2ce834d02620d3c00480e901ce0d9409581de821b0074049802d09fe042c303810d039a1f22086c071009a00740498223013615242ea856f0ab6043400e80930216130c11b81da82170eac3d34093801a1fa41d58497039a1f1200ec0930c82007401684ff0c0e024c2968093021626ac3a98071009a026c2a485d50ade156c00687f1027f1f94086c28d0219042e006853f012700744bb800d003a15b4049816311f1024e0068071009a024c085809b0a9217542ad856f020a043414681c90f910416038804d001a042c04d85490baa156c0eb8099005a13fc28089ad0bfa04c407180e502221dd2049c00d020a024c1a282210f91024e0828071009a026c0ed85cb0125041600687e70faa172c0c0401d803a059400681051356007432087f10ea601c4026809b0a9217542ad856f0fca0434146852c821b026403881310012090c0ef401d820a02d40168501075a0074306880b127500761d383ad020a26ac05a8099005a013427f8501003a0ad41328271027e043438381dd0d610436038804d0136152c2e885950aaa043209fc7df0ee60b544a28559136a0c3200ec3a7001a01c4026813f074e04144d5800d00e201343ec87d5044600720b2c1630a590416006853f001a0eb40828165061d041600681cf03ae04144bd82250f89041613783a7068e04143e6434780e201340fbc5750135073e28080b50152003403881f703e206840e7834704421ec21a3c0b5001a0d1a0e7c3a7009a026c2a585d10b2a111c0e481cf0f99111e05a83478eaa1f12137c3a7001a155c0c0c00d00e201341a2801c827f042c00ec09301350036016800d045a04fc1c6801d09862424016882512b6206200ec181071a08b41858395073200741a389b1121d007627f8821103600742244181871a13fc1c8838f0f66241c2248497003a204a09fc00d045a00b4137813f02c61dbc15e87db0c1904fe09f826f001a08b44d58059013200b40c084c30a5a1f9427f85010a51060640683a10756205209fc13f030204fc006802d045a140415a827104ca09bc4d58099088e19022c1c09b0f7e1522223c07109fe0e843f0877d0e02039438381dd12c904fe006822d088e130c296800d045a09bc22384c300b2026401684ff0a0204fc294c28d0bfe02dc0708822888f111c13785290b062092294c3ad07422082223c26f001a26ac04c804d0d4e1d4c2968071009a026c2a485d50b3a15bc2ad826f013213fc280813f051a1af44de8131025e1464408800b001203a407387331046111c0ef881f054212cc2538529069d1a9e03884ff0a020e9c1d0881b100e1cc43f082d5044e0a3404d86bd0a92129425385190baa156c2b7859d02621aec0974607889a1832137c26f0d4e181c01684ff089a2092353c6a70a5a09bc006822d1356016404c8121005a13fc280871b01ba02dc4db85fe8e3710ec3d746a784de181e353800c8aa30d9c303426f84de0adc2a886410b330eac3fa455184de1544320410d861a002c16a810d0ef5154613782b7075a1ff4137800d005a08b41d682bd05461dbc4d5809900e2013427f85510b32026c38081dd0e0d1c0627f85010d6116661d3826f001a00b41168501056a09c415182bd0ede01342a585d10aaa15d43d4877b0232039408445758a9617442ca81ce8aa30ebc285850f08f613fc3cf84550e0109be137855102c618341d488028aa315d4296800d135615d43a98071009a026c2a8826f801a00b42cc816302c209bc3bb45998aea14b400689ab0aea1d4c038804d0136152c2e885950a9217542ad80990b3109be3f9805904de1a6401281168aeb00344d5809900e2013427f8501075a0e9c1d5860d0aea200c39787dd102e204c14682270d7a026c25284a70a3215242ea855b0ade16740978131069a1aee1a78427001203a4073896703bd18360b18165101115d6038804d0c1a026c2ba86bb044e1fca35dc00d135615d43eb42a7875e143c285818308aa11ec153460d874e024a2bac3a7075a00344d58071009a15d4049809b05821e94113879e8aeb0ebc00689ab013201c4026850f0a16060c23d809301360a9c22a8809044e1f8a153c4ff0a021ae438d81dd054e1f62049c54b0ba216542a485d50ab6073c093890510090036049800d071a0602006c00d012606061178180815f0adc15e87a2801b00343208092801b024c15b83a10ff2024c15e83ad015e0eac15b800d0fe902be0b281590f59003604982b70f8e024c1d382b700e2003411287f705aa073c15b809900e2164c2ea859d069e0d9c3eb80ab0ebd0036016822f0a020ad4132804d0136152c2e885950ad6049c00681b68127024c05787b68a53109c26940af815e024c40383a10a59024e01684ff01260e342268575071a26c2049c093015e1832049c77113621f4c0578771136214a435d830b02c601c4026809b0a92) (ReplayFast.packedGroup 6 0x34004874b0f9a1f7c028819d051a042c01d87df0fd600343a5850f09fe143428082170eca07e405f866703be15bc2ea8549013610fc40e88c310360e1c1c8866510260dac3318327101d002602f84ff020e0434461814902ca039c01d84ff1186017c1a2816300e2003439f80e9117e1d3c028819d072e00242ea85490afe026c02b828d02c601c42dc8265021e038c098855f0b8e15cc12081de81cf0a3402f834502c601c427f850d0a02085c073812b03f202fc33385ef0cd20fe41a587d1013606742a740e7801a13fc28088bf01ce1cd20b2c28d09fe230c006850d0a021d0c3f783f9025208543da866703f6247c3ae4149801a26943a0412f8a9a026a083c05f020e043409783ad129904be097803b8076234a09fc03b00aa033a097c50f09fe14342808217070e04bc146812b027e1fb441081f907f2199a095c50d042e13fc280875d0ed20fe40958666827f13fc28083670cca1a8c0fc83f90fdd04be286821709fe1f543ad87e30fc20fe41b3866f02571d5c094c03f11a5043602f810b8a160b2a083c34502c601c4006873f0e9a1d043a18051019a0e3c146819d013615242ea856f03be07cc0fc8735123e0a3427f8093075a1132082c03f11cd017e02f8105133602ba082c54300bd024e285850f08f6003427f8501117e1d3c3a6873b08aa1ae202fc501012601ec11581f10036017c05780d9020d02ae070839f016d017e280809300f608ac0f8800d0156028c02f810b0e71017e04980ab0756028c280807b045607c4006805f02161d1a055c22b0985017e038805f132e024c03d822b0a0207b40f980ab1352075c4a8835d020a26c4051850100f608ac08581f0820b0034082874a8217006c083c01500c50416006873f0e9a1cf439a8229006a0d9c0608957010d024e049805f02ca1e6a02fc1050f22078402f410583c21832049c093020a1e6c083810b0a5a207c18584df09aa09f4086828d09fe140434483f90b3e2092085c00d0216048e4c787468217041c082879b09be1354049827d051a042c086c7d304ce1e02085c4d509ba128c280868a820f1f94082c4df09aa024c13e81070f221e543c587870eda099c31c84a7094a1cb427f850103c21e6434386930a320a241458104820f024c083810b00b60c2c1d5895b132e08c426f84d504fa143c27f850d01d2036405b8077070e0434402890b100e15443b0410d89fe140414685f30bfe18042fc81230692099c3e6410b932e137c26a827d126225444d881e1071a042c40287c91006202440382d507f21fcc1898759058201b2085c1e10a020a343808123021a042c3e6410d8a02048c1fc87d10217099c34340e989be135413e800d09fe140439f87370e8e22fc074410789be135413e87d90fbe1f0c3b9826709fe07843f183f90d25024e04980af01b202e602b8942815f00343a840098b3a15bc2ad83f9001a1cfc3a3872b033a0a341a681e3001204c43e7812e812724344d8406d900e032c3d2402d801a1cec065874c803b0104036400983be00240ce81310f9a0fe43e8400d803a246c00e8093005a140411c82b504d600343c74093821602bc00e800d005a137c26a8501045e0ad415b899304f10076006802d09fe140405c801d0126041c27f807d005a04a2083c3a70ad9024e049801d09fe01f40168501015e0504013810d06bd007600e8106820b0fdc1fa84d2803b042c00e856d012602be0068580803b024c01684ff0a0202a4057800d075a017c1d0810507560e343c687950f2e1e4c111801c821713fc28080790215024e0498107805a258408341298a0202bc083410d8a0202a427f810b805a02ba083c00d0f35024e006802d09fe140404980b981721e42049c231132e041404984c2820b003401680c30176031c3d5876702921e5a049c00d075a017c1d583a7071a02a40498227132e00b427f8501020a041c0578796820f003401684ff0a0200740578794820b003401684ff0a0202bc3c94093932e003401684ff0a02024c4d5878b017301e4057c0ed028102662c88532812726c40828231001a02a41d383ad075602bc049809900be08a405c41058176031c3ce40b980ea0e34026831a8127003401684ff0a021e4c04987dc815f003401684ff0a021e1c04987c28133003401684ff0a021e543ef80939296050202fc16702d61dfc4888798803b013403a81f6801b00b400680b901860314063801d00be14dc3d087ed00ee190411e83a105721eea02fc01d001a030c057401d80be14b400e800d018a017c3f8800d01761de402fc05f074226c400680c5005a031c083801d0fcd017e00680c7017603143f688070f3a0076146800d013213fc280805f0c4d00360068641001a04141c68976801b041400684ff0a160074484810b0d66209200ec105003a08ec4b7401d803a003427f850b0d6604341368092821b041404981c912c5039e0fc8666803b041400e802d09fe201c073881511ca206c1cb895e81cf04141c6856d003a0e541cc881b02522082049c105071a15b400687e7020a00b408687e901260e5c073410d820a0074006839507321fac09487ee8217007441141078fda1f5411b8106820b075400687f1020a0a8c00e800d0fda0e844814105801a1fc400687e702c600743f68571020a1f5200ec00d005a00741c68391071e1ecc35a809312b6)) (q (ReplayFast.packedGroup 6 0x185210cc07700f612e410c457387ce0f722b7c07700f215ba2b8c0a9014a01f403c844b027515be21a819502a915b61f083c904c9159e03e80790856159a2b5c01f0022040a2b3c3cb02710c3e092886a852301ec03c82910f120c3a0f8c1f10af508660d882188abf178428e4557853a155a1fec43d07f9156e0178061133a09f22acc233034e06f22abc4b303b2076c2bc828e8aab067c0de420581c20f0a056c0e50159034e06982050121037606e8173016d15461ce83c0833308ac10181a10331153e01783670109086e1fc826c83bf086c0ef454d80f608d405b40ad809e02b208bc17501e6045a0fbc1f70bce16d40f884a9099a146a2a5c0d3012115260ec889682a30b240a885168a7f0aac12981228a6f08bc15a452f859a02ac23f452d88620f72087c0ed021d14ae26a85168a530f2c47b451987960f72184c28b03490bfe17f80170611144e29285168a1f035404844ad89c6123a0f7c4b303b607bc256450b896e142621484ff0929137e29381950591134e21784d288b316ec22c44d3826e04f21ffc43d07fd129e2428483005512961e581308947093409144978342060224ac5270a2d022621c8089016e01dc0aa449185ae0c9446f447d808e023a23bc033089b09c404c8060888f05d4079810e880b12ec1c440f7880a03da21fc0a30142130a208c47d0a2611da207c0ed02da051c087440d818200dc1b5808680d70cd4035440b81d610260bd811087ef05fc22543f5873e112a1e9c02701de03c40068491092a139a1e3c0eb02210efe1f9844c874303ac4dc42df8772019a108c2df05ba139a0a9c91f008608440a9438d80e6089c491415382a60e0616185168533084414c437b8496098a196c32d00cd0d961d4800c80af015c0bd80b686bf00bc1b5835d80c20d664ce808486af08c4123434f8656019a046c04301190d3621b851686970abc05b40ab845e05fc055432182fe0c821a3c10301de098a1a2c2d104e10c8611e88d6863f0dac042431d873a237a18dc45703110c4e1ce83be8623084c28b415381aa054c1bd808e861f15e40ed430d84822482160c2d700190ade126829a855300fc46842a7873a003214cc37d01210a5e06a8379012109ee022821306fe0242139c27309b609ea14ac0c707650a2e28088e88513056c15441278722049a13ec06f0a5d01860268060810f01bc043412d80e204b2041c06f010509c6029830c84df014c1884109809e0422136c075069d0216037808484cb13a41e941dd8bb60772120c5d3117108962e9859a8443161c2be421b8b7e16f20fbc5bf0b6d07c62e685c483df178c2e041ed8b0a16920f5c5850b1d07a62e385ae83c7171c2b3400f8baa003a0f0c5d50b15077e2ef850883bb176428441db8bae14220ebc5dd0a11003e295800e839f01ec1e3405b80b622f20e4c0df119106ee03e8356812b01dc04a409180ee024202cc0590375070603e8358837f01640df41bd80b206f20dbc0590381067603d81f0833301ec0f4418180f607aa0b5c07b03d9059603d88b4829301ec0f741418a020a5a09ec4ff081504ee27f840c827313fc207413189fe102208bc057022d01ae02a806a811f01dc047408d80ee0232088c0570221019e02a80668257140414c41238a020a5207bc07901ed044e03c813a821f01e409c410d89fe1042085c05b0639041e02d831e81cf0b6c46c40d7823e0622067c0570225026e2e685768127015c075811280db149c457406389760e02016c17308ca065a006c05b06410026004809b0a160b2c01680590012244403c84ff09be1354280800d02da05040128699058209da006c02d0126142c164802d00b2002413f8699002a009447e809f00c600b4006874b0ea2003439d815d00ea26ac067899700d900b6004802d013705b409e405f801a1d12016c02d001a048a016c009131e00b2028c055128500b64888079001a1cfc3a5873b0e6e08a40ae82670ea201d4028800d0a0208c44cb874d005a0e3c04d854b0ba215ac0db8199033a07c43a040098012017c3cd80d70476003439c89811201035e02f8795001226ac3cd80cf0f260b541ca87910f16089c00687391262016406c89970f2e035c073878281af014c0ae80cb124d017e083800900be00343a380d70215041e02f810701ae0024085c0591285041e083828d015e0024006823b09fe14044bf88bf0d61041e02f80091356016400689a30e81039e48b80dd045a26ac28680e700b200fc47f405f8a16017c16540e9833e06d2049c00d01261d1a02fc00901d2017c004822d12fd01b60068741005a1d343a48227071e014c18d405f801226ac498860d00be201440483f90a5a20241cb800d0e8e03643d289ab00b2265c067880700da200c153805305aa026c2a485d50b3a0d3c1b188010082018a02fc00900be03a604980ae81cf0864123405f801226ac4cb809300bd033e1d584968127041406c822d135601642868247122e086202fc00d0e820a340494009821a002402f87870f1a003439c812903861e1201dc07b116d002602f8009021a1f243f3800d0e8e04a4489400980be0024086800d0ea21fc409487d303861f02004c50d00be002403d82370a0207b40f881a10436006c00a80e7019e140411b807b03e2068401d40e7801a033c3a1403b801a25c439f40098a86017c1a2816300e2) (ReplayFast.packedGroup 6 0x20e2156c2ad06950ae621a849484b70cfc19b88d083ef04dc09c410b85ae042a0edc4ed0d35073e14282c882771efc2d0413589de148c1f684f682430f2437640298832076a00dc0ff026a048437e872500361c7c044863d00521a7a044c24d03ee073a014c0290b4e15b2014c43d083a22ac2d882f311e1006e12681210a0204dc21785c705360a2c2fd82af055a069400d82b900520aec0aa8089117604fc1a8837f06fa04ec1f883a906721b2a0e7c53f04fe073c2f1425393420eca090c121026a1c2a0fbc02504b504861298525026a0a140fb8121026e03fc0a382c905461c0c2ff83430a3e17942d986590dd10d0e2768694861310f43194265883a105437841f7849a0a141844135826a04dc126828b034a07dc1fd82bb0b8d07de09a824d026e0a2c0d2829b0b8e00a62178137055e0aec15c83410b0a028c014844b027504d60fb870f03ee04d413283fb096e176c292872884cb07dc1328721087a03fc37f86e50c0e0ec431f83e10aee1162132c70701fe1bac126860707920a1413188d505160f7c090864d04c907de0fb82a78e12149414284f909de1c120fbc135054e07dc25b85db0e4e14941fd41f7854e03fc14183430dc618e41a485fd03ed0d0e07f86e70792093407f82830a4a0a1427c826311aa13ac145814707be0b2413282a30af6169a153c13507fe0fec29284b70bb60bdc21c80ff09520d0c1c4813f0912120c1f882a687ff03fc1ff84b507fe10f4126841509520d2431883e10aee1794332851b0a421a3427582a30a7e09fc2f343ff81fe1494126828509f2098c46a84eb0516051c1ef812105920a8c20a843d0a3e17942d9857707fe0d243684135826a13f43674135826a13f438443fd87360d6a09ac4fd07fa181409a43fd89fa0ff436644b5896a1b621fec4b50d850bce33483fc826b093425b8649026a03f4308860f0912122c17981ae8cd3048415185c68aef0f242bb44fd81fe1494142826b87de13f2091c26b0245199e17d848c8ccb13b428d440183421002331c4810919193e1b384ca85070a0c3274659879222b2327c64f083e1054369464f8daa1064377464d91da0ff2324c6490516122a1fec3c907f9183e24284830c1d192627184850bf5191e20e84170e3918e638e83c90df1189e1d2844a84b309640914615882a1bd2308c079004217ea2f1c5e3055604cc0888272825701e403d812a8c1f0964015825b826a17ea12cc25904b600aa0d4c48503511006115818083b7076c2d884008c1b0b640e044b5869212a2258c4b5096212cc33944b58d0a12d437245ef896e176a1fdc4b70bdd07de0fb83fa8c0f107420a86f28bff10f438145fd887a1c422fdc29b028208d40c045d58baa06022fac5f5082a106c32745f58dde108432645f3884a17ca2eac4850ba917ce20b841d0cb117be28088ba8507105c211841d0dbd094e129853f055613c414185e7839e09d20ebc42303ad178e12982ab0281109e2f184270c8e107c32744278842109c36a45e38846107421286488bc3194c21386d88bbf0b6c1d181c0866f0cdc020833e8bbb04840aa45db85ee15fa2ecc0df0789175e1f0862a8bab0684247458782da02da26bc1a7046606721c6c16307190f4e063858681af030c06b43ab87560f4a01ac03509ad15b620b856c83ef12bc0fb431f81820c7a1ffc41507fd0d7e060835e8ae710c42b9413b885e04ea136c38f04d913060bc84c08b7f05e42df44d182de04421bac0f309a10a6606a829884fb02ec13e40f782f203da0b2c23302c9082e1ba820b0052024400a8017030202d40e0413b826e04ea014c0a10146060401481c08ba70eb411b80b68ba30ea424844cf832a133a2e6c19f00b108064598200845b08b40db45cb833e06fa2e3c24d0281171627984810931170e01e88ce8b830f2c09e410f82f2043a2dbc2d7063909b6169836304d9073e0d381ce89830e942db44bf897e02d426045bf880e044a2dec1e3031511be237846b0a2d16ee0b481088b730da404244d783fa021a08dc11b02b6062a250c4810915127625084d7093916de20384488b6b0b5413640ad82c202b22d7c42b0a2d16a6019806105d2078429a45a58a4a0a1427c84ef0c1d167e278828307d1167625c851688ef0b4423b459b83c20b9a2ccc11910e1165626184a08b1f10bc28b44ad897206c425682628b17120424f45878a72165c2bec271000e0182268c175022106ee16c81ba8607012c181830707b60cfa1a0c5010a2d0a9e19e82a70681133e21a847a895312bc21e857d09a2133c2e184a88afb10f425781f70af9161628a858182aa010c048457f890212222bec415087a0fea2bcc2ef05f600aa2b5c6110bf615d405480a7014a15ac27782b50bee0a94261889e8ad715d41f482910a93086430e44c789de0fa629284f885230a442be8602852315d42fa82910a4e15bc2a483e909f602a405380a509de131c15a82a5113d0fa61f4856a8a9317d405480a7014a01ec2f882b50986152431042918afa17d412485790c3218842b38617082a17c425981d90ace185c14e8291024a03fc2f645798afa17c430c85f50c16188420e84e90af115f62928575014e029404e82b5048e0b1a22dc0a7004201620efc1df08b515e612485788af722ac28e4549854a15222bcc2a50aad0e1e21c83868aef16a41324575850a)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc04e819f00aa124c18b825504ee190425941058a3600fc46880a10aaa13cc2e284e301d209dc28d813f020a04a4155821689df03ac4cd8110842f0b3428884d7042d126e051849a89a701ec2e944b380aa00f42d344ab8bc21094211864a894b237411c4497892e1f2c27643e18aca24fc11c422990ea132443742278452089c43e426d82b209b210fc03307c101660ad805880e701cc10f4497872a16d2229c52708a5036603e80d8874b02ec290425788561292068c14f01a1044e0a3811281ab03542d840f584ae03d2189c3230625068e02481a284db02f4277423982c20e920d5c20d122904ee1cb836308aa09b409d8294810707e4041417782ee15320a6c17901da05340d54237846e125a0dbc239036d126e04f844a856b05cc15a44998902162c2ae849888b7149c21a852f09bd018e073806288a710d42db435190e6218c08c884683fb0d44364402983fa00a4425422f845e091c04f8536889b21b442e8119107110be152866a88430e44226440982b606220e7c525039d100e150829f0cd507f603f802910b207f442f4015802a009408143418a4e0d021ffc39908a609c42e083e287c3035c4b6813484370e5c10d41f1895607c414743c1894e06c4108411381da05b408940d181a2023e021808e86fb009400981b480d300fc0344349894e1232196c4810ccd0c3e34183b10ce50bf638883e10dd90ad6470844a837b02c40de429189760f02108c4b9091d07de26981f70282189a0ffc5db084a108437c41f58c8e185437c41d389760df20e3c03d065906ae20181128083010446841218456048206cc3a704620362070c0e1035507063de81c1085a04f20d5c23112f904d6061811f00c104960f683b28243080c12340d980aa036405b40a782ba088c120405b8422016a00ec3270039019e1938066814b0834023409b8092040a02cc0c312d100a601481fb03ea2132014c84903f2216a011c0bb0ab500860058270803f007c0e681c7106d007e43b81d31071004625b8010803301f403b807b00f20204429884f069204943004011886e0bf420a4009814a0274004856b0052185c0088197085e15c2008c567003201dc011801f00220084081842f07fd00a62b580290bda17ac0048619013a004403d82b70c0601642f8829109fa09fc07f81ab0c1615b42d5809b0c42234425981d903fe075441e40598ad61522014c3f30ad617ac00486190152029404e8079028606140cb8449087a21940928594801b0a14263400988b602a4011800911be04d40064009856a17c4310856f0bda01ec02c853f0c060a7c29385f308b60c2c05480a7098600242f28517086210cc214860b0c12185c2748121024a00a215ac07b00b214fc30186210ade17b405480a7003e004403d807903b2130c43481250c2e159c08140598bee187c02c8617056a0a8c09582a50c050ad62b785ed014e029418782b705690c3e03c812b0c0615d418740598152029c01084290812130c26c84e100b2126a271c4db09c612622f9c4af0c4115ae2cf856a8bcb12e430e445b88b615ac2cf861e88b715ac22d85e50b8915ae15b856a8bcf179c2f9882703ea20aa2f9c1f903f620d22cac2b70c05116e22d861a89df05140c4445b8c3a167c27780a9014e116c2ca42b780f601e415b45e7905220cc0fe883a8bcb02a405384c28bc7136c13145db8ca6107432f45d7884210743284495897212520eec2a1084207722e6c105059917062c885ac8133026427645b7832a11e22d9c8c509d916c61bc847c88b3031c22c45af81da16fa2d3c0ef0055168613a827902f603d408841ff853a07fa04ac0430129166612782628aff12e40d884a0891712e424540dd875a03720a0c1790281033606280c9019a20c210fc04d018a087c097457b89fe16ba287c429086a044a19bc0450a1d074607683368397072c0e881c710fd072e43c81cb10ed00c60188060880f09841664083805e020a1d2c0e502110c6e1b6831a83770e9420381ba8aef0fcc0894523864616da290c02f00c1147e267818a86370e6c30640db8ec6128a035c0db00d508ce065831a834f069c11980588a37173401f80a111a114661d182db0019077e21081de89fb09fc1bd40df82da01e406f894089f30e641a244f787220d12276c39505aa09c21aec36906b9035e229815f01ad03ce07985be857f0afc28b44eb88561702268c8610b3221120c3c0c3030e133e4b6806087a70be42bf434387220f4a045c08b068507de21781f6896b149c26740bf8be617d201ac0bf006912a62158518870b03ac268400989fe206432088e500110e0e1c28515070511660198060889b04641e988db0512002c002844c815b01c40564439809623ac081441980960c0206ec23101b9105603b807d0711102603c807d027110162fe870887ff055407c83fe83ff07640ff43ff80f200aa0bfc17f0df2107c36c417f883a108c371414182fe050218fc22b02d508d601b831e829306840a4419d846a06721e7c279081209d21e4c23903790e1e313813882430484384437f81f206ba07ac27901ea139a14bc0f90055094612782510055095612a837e808f011c14b437f84ae00aa1bec08b070d0c26184863486a3175c36240ef81de03c4273434b82e6112a179c2f310fe073441f43438872101219bc3cf02790bce0e582bb83aa) (ReplayFast.packedGroup 6 0x22342268885079209cc0748281091a0f6c441803302f62204433807102be030c02685c704c60a0c4ae89bf033221440f98227028a0e2a141c2d100e2057c061804d10fe088c493428182f603ac07f84df04eb033c1f884f104e903a602e818301d109ce02e818306ea1132132c05d03061134125809284a7057c22a83930b7a01ca11bc36b04a608d2110c43f111d07fe072885c8153115c08f867d0269029e08f804d02ba029c05441f5871e221a0ddc8670376221a0f8c1f910ee21f411b888e83a7051443341bd8b7e219a0c9c023006a07cc0fc8877046e21f20c5c4c110cd05fe1d0844c81d30f1c22640bf90ce0dd442e40a98ac2031422b818a81170e4406383b30b46254c4b5857c804f009c0bf80690e2a17bc1394027804e022c05484230db502a6373808b883a107c36840278826022c27f8513096e0a1407480270826022c27f8513096e0e9c1248413011613fc28984b7017d009e04584ff0152009c0f984130326144c0de801b096e074a0dec0a9004e07cc00d81bc8327009c0f980a9003607fa05fc0a9004e07cc00d81d3017e076429281ad05460b241638193063e0d5c44a41ad8a0a141c14781f10442133422d40bf8e46107437d408b8506022c25b82648117104c0fa8525050a14ac1f440278152009c0d6808b017e09ca0e9c4830d5906b60e980bf835a003405f41ad804e06b4054808b04c9009e1968413050613fc0bf85250b3a009a139c6fd083a1c920ffc6af083a1b020e9c679083a1a0a0dec1bd084a1a920dec41d05f506860be83f4817f1a0420e8676815311fc21384b7082607fc05f84ff0a25027626e81b10915022e0d0807d013a02a42b781d301160bdc1e241a1897206c414b848f05ee01a20cec4d704fe13f40d082b1033a09ca074c28109e201a426381bd01d110b62b1893301ca04b41f98442873321040e68880866f10bc330416b803605aa0ebc4e903ad084e19b821308bd008648c8591073200842dd43cf809a014c421425989b209621e4c88507322232162c443097e127213bc2c50c4100fe4c1803e815f12fc05741bd87d623ca0d6c4ff085a12ca074c24b01d206f40d6837a81d3092c13b824b06f603f407c80e9079d09de00a81bd837a0f2429b83ce837b09dc13a81bd078d096627084e50b4104f61ba825902790cb6196843d0ce904f621583cb02790646293819085e30f34178451d8a4e156a043c0c1010d145e0ca84350b0109660be84ea83cf079c12c41238ab2048a273c9a5067d0cb620f841d0cd90116022832c837f06fc2e585988933098c0d68548810319fc04086dc890b010c0814483883a1afa212c4230d55106e37f84990d5d100e27f858e870f109437a841b0ca50b162f881d90c0509ce13982c4827b0e1c09e42af82660abc2e3425584aa100c322425d84ba129c273443987b610e214bc48509060a5a1c4c14f071114561ce83c4895b18a41d8862c869304041a4411d9116047442e44a3850a10062f183e883f721dc42881fb10f9028605080b1032d0ac6101840084f313cc13a82b1049613cc13c44a18186062a1a6c3770699127628e88a680d31b2c142859f098e0fa425f84db04c601a42e58847039a223a24cc1d90cf1109621284170cb512361318049119d110617c82610cc50cee14288d4845f0b3411782c884cb0cec13284170e3110f621186708843031c03042fb883e1a8210cc1b1043212b413182ef05f60942108c51704210f0617c80fb02020f021aec0bb06b906462148190810702ec04143fd8186108206dc2ad01b50d7601b835c814f032405343c184320f021bfc37f08810e9e347841d0d390cee13286f6840b081419d8129825217321adc48107fa0d6c01f83a709390cb6106854a836706cc19642b38e0a10f438640278a7e0acc3704017804e005c081444184c603f412841918322110204dc09b04c5060605881810919026e1be809a891b0abc251447f8bae14bc37b424f849e152223dc663091a0cbc25085150a22198c23f855d08f5123625085150a22198c23f847906461262150c009091a120c15040b5814202d41e1403f807e12322aec5d10931081610288ef0785156e1c0847a8883110423d4105864e04142c542a1890a15220efc1850542077a159c4230ded09ce1c2827284f30f1c13c403f807e0cea02bc27504f20acc02b4549820215222aac44b0a9b05e409c454981f600aa29fc41f083a1b5a29bc0eb04f114be2eb84250cb91486076810284b30ab412c451d8d8e10f4364451b8a4e262222dc5e90a39114e0ca856f08b6114a269c3f9092d061e0198186860b0c142694217860a085a0d1c305034505de182817688b70c1422d4349860a0d221e0c3050781038618280e0894f0c1425340db860a036a12cc30504b1037e18280de81bb0c1406e437f860a0dfa156c3050559094618282508a2f0c142bc44ef860a1d8a190c305064102ae18280aa835f0c140d740b7860a02da015c3050055138e1c983b2896712ec2894493896e2332178c2f111e90a5e18280fd052d0c162d2861286030b44173406d896e01b217ec8db06850aae33d8238853f057c0c44255853a0a7c321421780f2161a0cfc305060212dc2504105807e01a2043c38f06ce0ecc4d0808680ab0bf431d403f89de146c13f803f11a202844ba81050a3600fc46880a10aaa)) (q (ReplayFast.packedGroup 6 0x444001888310da032c02684590a7607b402c80e901c6223422a84e281d308841b0836b011e2142071c04f002e013444184590a6616441f884f7110a131c1b24059809a000c441805d10da050c1af88510296219c0ac80e8800721b406c804f0666038c001885d01d6007c12f840b04e9000e06c8325110a0e4419983cf1072032c026815b00b214e41d2806110a2000c179801f025e08740d540598286078c02c40e381b20c9444283331072012c436804f020603ac1fe885c80df222406c804f009a0884037888300960ccc1928839110a047c0168103119e2234071885d05fa16ea08fc009111220e4063804d0286053c428802f074a14d42e780850a9e0d8444382d906fe0c0a037c06f134a20e2037c04d044211642998919023a065c0b7816d00dd04760268143029e0d7c42840e9809a061c41c40d981b2013c0fe888a81b3013c1f740d1809a0de41b688510132221a03dc93509d9013e027806880df033c42e404f80de013c444804d0c5e0ec431a406f80f614a4037407b809e22241e8822107b6220c03d83610222013401984590a6a0784176407b87b6220c027888907a2013403d80e9110a0b44068817b107200cc06c845881a30f6c441822106d621440688043011e21b40a1814b10ce04744688838823b0564026818681d30fac1ed888301d20d8c2ef888681d30134318407b809e01ec44440d98b3614d203dc04d0959013e03d804f095201ba027c04f07aa0f6403780d904ad013e02780e584420312037c04d088601ba070c9b9111901ee027822100f603161cd83c280f701ec1988839009e0884189888507b6222c1e88887018a22341cf83c281b315341fa40c585aa01341ff809910da0344428407b877a013e3e3804f00f60314442834d0f8e220c47a84a909b2139427d805b1072038447180d881c3136427d885d01ca038443640e591860366202888c818b01ec445836107a20134062886d01b2220c25482d107fe01a444683b5088a055c0bc817d10ce217407281090aa6078417240d9818a21b403d888b07a201341b6888705aa03641ff80dd8342223206cc36d110e0314436807b11160d841e8885d05aa01341ff84ed092e22342cb83f3073e112446d8179019f08e443340c580f6013c3e3834d0189026604c83a4818b013444184a91186044c1c2888d10ce217425284f880f70d841e8804d0f8e01ac1ed8839110600cc03d80cf110a0c040f5853b074a018442880c502a621fa067c329073a176203dc88300d620e403d886c809f0d841e88221009e21b406c888b019e0bd41b6888701ba145444240dd809a088416a83ff118e2232067c04d0f8e220c47a84d909c203c412c80cf10ba037407088390656127c31b40e191160d841e88033026a14cc29a891903c20b9c005828881bb013431540d987a201ac1ed8839110601ee061807b00660134030853503c20c041738885059e0c7203dc033009a0ca403088850a6a0784180404f8a2210dc1b083d1009a013c17a8883082a0e1442e807b066a0ca441c888500660c042c48021111a075444780dd10fd01ee0268529118601be184888c809f10dc026804f06da221c0e483d702622234089886707f218ca027c5110bb20e6c1c488e0809b03a443680d91072058c03d885101b220e405d804d00de013c44480e910da088423880e1032e00b40ab8171110201a4194832f110a0f2444182d104e2254c4aa8223044e21fc090801e81c3036441c81d510fe0024027888901d221b40c680e1111d036607480bf934a21b203dc0e910da053c027888901d221b4110807b032e03441dc806880f704fc41c804d009e222406a888301d221b43e3815702da05cc0b88867111a2204038815301a221fc1b08371018a088c44382d3072e160c10d4065829e21b2027c04f027e013c074886d029e0bcc4ae801e809f01ec4418199009e02cc05f8839023a124442880e910da013c0b6886702e6223444280bf03320194443807b110620e408e83db009602cc0c68103002e03c40e040bf80f6220c020c221008101961b384d2809f066405f807b11062144074886d009e222c08e883900ca0c9c004813b023e22140608451111e036444383670b65013e074886d00f6220c05f83af057a0f6c02587c7009e11b423284df0a3a040c1a38487041e0df2027c0bf01d221b4161819910ba088403d8883057a2204027885101821f1c0cb8143028e054443380e503e222341c9838d10fa08ac103816a83e3030411085d1110a0e441c6887d060a223a0ccc0e902ff0e144364163870a047205fc22100f6220c02082f280f721441b582e3075e03a4436817b02fe02fc15e807a817f03a4436813b107201341b580c100de0af4440819903e610342a285cf03da0a5422780bf0a8e055c4d782270406007a05fc0e910da0b0c0f9840d0a7a220409d87c7017e089c1038150817f2204060806f0482059c0b180be83330884095c2470462223a03dc88100f201ec03e812b10ce21f41c1828d0bf105fe0bd817e83070dac2a0827d006a07cc0f8417f857621fa0bdc03d020d04ee1c9811f911e037444640e9844203a4088c0511071041e11088d081d3060c02e811f089a222c075817f111a099407480cf02220dd413c80b310ce0b0428c81071106221c19483f902762222074c26500ba060c08f888b02fe) (ReplayFast.packedGroup 6 0x76227804d018606242b281e312d600740188876803b011c1bc87c7014a0824109887f10fa0f24039400b800621440a7886d0296219c0ac807102860004227804d1112032c0c485650ad225ac0f6801d110a014c1c8830d001620e40188013047e21dc022887e8017222400e88850722000c428814f10da0004227804d0286032c110800a803b0884012801d107100960018851029e21b40a5886702b20004227804d0286222406581890ad207b42b2896b00ba00c443b8013008a0bca009c36106e607d41d940038002050c22780031106004c41c802510da00ac44480bb009a0e9408f8539111a078c14f402b8056219c012886d002620e4001888300021f1c027888b07b60cbc237837705fe121c00f404f80f202ec0a1844f009a08841d285350a72173c0f1818901ae05744468881073e05dc055887d010621fa01ac3230aa100ae012807f000210d42ee4025832a0002009c0bf004a222400080031106004c1108143089e013400e88850722002e00580b910b9002e0ad840900161582012c0031182220a009c0c111822222001c003017602f405f88388007050c000844f0442000c445802510ba004c03581c7111222141c882368027050c227804d10720d7c444847110da004c20440258006222c0008143089e013411080eb1372223405c883906be2224238886d02be0624009c56512d60e92002c8670002113c02683a50a72078c136817e800700041ef84528003013411080d90002000c44180050026050c012836106e2214401b802b10720cac05c888510ba00d404285410a7a24fc01082390316223201ac0d9000201340098143004a0d84002837110a2000c4418037005620e41958885044202e442e8097017a0d144368597028e236c067402b874a02ec1ac4025800203940024013800a0004110801306e2023a009c221022221440008005073600d401580ed10ce004c012804d074a14d42e780bb0006220c01b8001000a0e6c11083c3009e0d841b7887f004602140fc81f3028a21f40da886d01421752027c0ed10ce01341d285350b9e02ec0018883006e0004002839b04420f0c1b08023010a07cc0a289bf032e21b201ac05d009e01d2015c851009a0e9429a85cf044221dc1e18361004600d40f981fb10fe26fc2774005809e088400280eb017200ac03ac075020500ae00188830442001405c88390066221c0268143005621441d280bb06d20d62015c0050056222c443800101b20ca44428395044202e441c8003110601340a7886d00cb030c23b402b8006220c1108005017220e4019802b10a201ec09a806500b101ee01588510442001405c88390006220c44382d30a6614e411281e300f605f40b78175111a21b443380d70436050c1b0808e80f700ac428804f000a01ec1108001000a02e400183df01b20cf41ce802b10a220e44418143029e21b410f844b111901ee02188ce8057088400280b9000620e4441888705a6013405d83690b51001642e88870056222c002803d00eb012400f402b80020364026806b065220e4442809909da21442cb82f3003e236c015895c800b217444380031106000406c804d000a0cac44284ed0b26165c2e788db0472219c03a8143028e052c4368851006e02f42dc4075809a0364000832b110a13b42cb88db0472219c0278520800b2174443804f009a20e400280590a66246411c852110cd016641c804d074a0bcc00f895d10a100160018883006601340a1835d10a2053c0a5886d10ce0aac09a4003800203640268331064620e4442800310ba0014443809909da21442cb80d511b600ae0a580ce800b20e444280d101c9000e000822100060db40624003809e03ac025810301b200041c2886d06462214443833110720cbc445814301ba01ec06b40018006222c00280d91112000422b84e710d9001644480010006222c22b886d015200ac446400180b2220c44480d9000a0e1442e800107220e3c4428887064e01f409d82f280570ea41a54001800a02a444680591106222411087c700562214000816702c2220443380ed028e044c207814d0b7e0fcc0d282bf110e09ec24b836710a100ae054888d02e60164441804b11120364026822105ae0c9c1d488390012031c05b821d015a219c076840f03ce00aa000c889009a0004005853300ea108441c4075934a001602c88830006222c44480d9009a088443680cb000a0c9c05c888510ba0e440ad800b0ac2046a005c591123209c40058108800b222443680a9111a0164441804b0006222c41c800500ea04744284075819601341108077011e0d841b9888700ea0e3c1d985a312d600c443b895d111e21fc19080a71101001641c888910da02a444680591106000c445804d0286047c428814b10ce05641198005085a217208fc0cb009a00bc1d285350a72173c0f180850a9e09b41b081ba800b050c41c80a9111a000c4458889009a052c4338159046615942b181e312d624cc09a8005025a0fcc471834311090476027804d0a42074c31240e383c6128202cc059111a02a6001888b11121144026863480b3016443689a5044201644368173111220e408e819680b30b8c00180d90442016442e817d01720ce41d4844a80b30164037c17b107101660ad88890006222c06580330151001e41c804d12a625ac0308007024d000e444822100de))) (q (q (ReplayFast.packedGroup 6 0xd4452830f072203041b5823503be0eca01ac0b5066a037c268401f85f20404253801f006706bc1a4401f8e2a0be418b801f05c100c613f80690796159c27f844109ea040407d825c805f073c31d82a9027a150c1a8402b8402075c0f785310c9d00960d3822d0429008e0db822d058d0086076840f028e008200fc5ef11ca0d6a00ec2690245001e152800680270bdc249400f8102195a005c0b3013e02c40b982170381001e0ec81ad0aad00160df80008007155422140018002000c003801311060014442800b10ba03ac007888901d200742e1883900461214428401d89520e14208817d11f5003e00288850026001c00180010f8e003c00e843107ba1364272805b00b10076005885d0026220c003888b0006170c41c801d004a21b2007c005110a0e7400788df000a221400980070006000416e852d002d003e29a81e1000a2214009888300060004110832b077220e4047803310a2003c16782db110e0da4174400f800a2214004832b0016217407587c7001e139426d81a3003d003e00288850442000c00083b9011e2144004853903c60e74005885d089e01341c2886d04da219c223800f022e0d942798056801f002c42e800101d605d42878007070a149c23c400b801e00140058884801f003c433802b00de21b40098883000e222c0018001089e0134110801d0a72078c136885100ee010c046808f02060bc412784988057003c433804d044208e446d85390222009600988830006000402682210f8e11641d2888910a211d404688b1011d003e00980070006003c089840f09520082007c025111a05a4003888b000a221400988830002113c026822110da10440158839001e0072015c03d069d009600980070006000407b810f0a5a00860818049034900760198134800b004c003888b00060004227804d000a0f4421883dd01e2007442e83e30b5a164448c802109da08e444681bd110d007600080050862004c00383dd01e20f4444182d1111601341c2886d07fe0382002c005044200040038013061601a41dc80510671001600288870442000c0478851009a026408840058442000c0478851003a22241858001089e0134002885d004a0f24234886d005616bc433402b87c209b2002c0131106000c02685c310720e94299859109f222340798004804b001c445801311060004227804d068a165c0f483e4803b004c44180030002113c1c880e901820ecc2d1895309ed004e001804d0026221400e888901aa214401288870082026441c4025803a0c6c444401d80262214001804d044200742d1896b004a221c0158851074a0442015c373011d00760098885003a00ac0038391075e0004227817b1072031c1d98361067e1062015c003002d00964a984ec803b0f44442800711160e44000844f009a0f8c2d6859104dd004e009801d1071004e00985231111004e009885100160004011836106ce221c03e83a308ce223c1d78221099221fc1188191016d008e02683a50a7607b429c81e30a6a173c05d80030002113c1d98393071e223444788870b7e01f40c9886710fe09b409d886c8027000c02680d51112007441c80c70026168c4b5803110ee2574179401d809608840334013800603544448221011e000422780c70025002e3e383ab111d001e034801d0442014441c800b10a200bc05d8007009a0ca419280611112220c4b58183025621fa00ec00b10a2001c1108051107201340f9801d11120094192802306d6220a012c025110e039c0034025803a22240f982210002014441c800b10a200bc2278086803b088400080070f8e0e74194829108dd002e110800100061f1c046808f0976002c2378888801700041108003011e10cc0468007075e002c1f383db00c5002e00082210006023c219808d00a220e43e3801d1106002c1c9888d08c6232a00ec01d0086001c16b8325033e042a00ec0010442000c0478433011a12ec0288839009a1f1c4ae820900560c4443f887d08de223423980cd1112094c4364007844200040288839089e01344428007003a22241c8800b11060f6c0128361011500ae22e8463062100960058883018e000c000844f009a088423e841910a20b641d288870a760d9c092401d800e0074441800301aa21441ed804b00021184446847110da11ac02684390a42040c1b6886703a2221c0a283f90c450076000847110da1184446815f0442014441c80c3089e0134019851e801f038c29c4007910a0884000805110720134003888908e20cbc230886d11060f24032400780020f9c00180170442014441c844f0722031c00588830096001c2d183b309920d8443f8307111e08c410c82468017000c000844f009a03a422c89870529000e000844f009a050c00188510086053c0a5886d10ce05640058883001e222406581890aca25ac22c81071071003e0058883000621440a7886d0296219c0ac80010286113c026800f107200cc06184cf0311003e0018851008608841a7800310a2010c0008221110a0b7c005888305a2014c0018851029e21b40a5886702b201c40218143000208843e38091003a0a6410680d308be21dc43e888d0072066c27c8593001e02e40ff401d889e01343e3887f019206242b2895309f2223410981ca8017000c428814f10da052c433815902860004110800b06f200d400e88c11071) (ReplayFast.packedGroup 5 0x1a400f8005002a009c29381950a06003433c841b000e1c4c348801989fa09fc0ce8407001222540e284c4801f1c4c034806d001e17bc09f80ae802b1abc21186a8802712bc38b400f8772004a006c0210e25002e12680150bf6060401540058016022407e800b000a006400d80310a2200b40ca800f022a18ec00e84b5005e028c0e283ad001a0244468851b0526101c01485e7023208a2002c50100160012018c09f031e04cc2c240198a220062017c24d02820efa016c67f0017002c389402b81da15da00ec24d00d200ac1a0801d0e2600c40ca802d02aa0a6c145820b005e136423d8714806309340348715002a06cc29085fa805f04e4153402d826e0a9a015c429054d002e15b800a801b003428b402387a2009c20b8022804b108c01540238a120a9a010c57f0e29007e00e87130956007c00e850b070d007e00e802680330fec389400d801a10d400c400d80d20034389401d80d2000c1f5833a8007000c3894011849609fc13c400d87da0cea000c00d0001001e1248006801706c414b80f9097209340d280690afe08440f281a9003a0042002c2b90035000638a80690c6e167c002869706760fb43868285037e024c29281cd07d2002c00082f3105a136426d826707320af441781850caa007c0fb822e803f0acc22188448033027424a40178dca19cc0ec86a880130dec24080190912143400484f3003e008418b8016804306e4240803f0b89007e2408019091214341bd800909e603d42c58317035d0066279837b020a017c17780090902005e07781ae8023172c012400b8a4a04a42514005850a003400240018a4a002c166824500a2131c2cf800b0a4a0b341168001039a12fc423400b8b3e131c29289a500460bcc29284c706760fa426a8401041e0e04236800b04d615ec162400b8a4a0fa419d8245134a100410784d5070211b4008859f098e0af401184d906760fac23680010a4a054400b8021032e002c08682b3039a2112008c443080600b2007c56f032a149c03482af07760edc15680db0595000e1e080ff0006159c15b80110be217b430b860904ee0062001c2f901f6000c1e6803280070be42b98003080a000c21d82f90ae603fc1e0842b0262007c1a9835505b602540178261001e0f4c2888204801f12fc0078856805f0be4150401f81f60404017400381f6040400f8003005f06bc128803104c5000e17c80fb003e0404253834905f215cc09e842b0c7603fc1e08261006a00bc1708315000500be17c8573093603fc15a835507ee00bc2254035859e12a41ef842b0ae60f4427581310ff622841a982db096202544518855006e0bac2c685410b46)) (q (ReplayFast.packedGroup 3 0xfc402a80170022003c0a48165063e21ec44881c31139004602a83f1000a0a1c006803b047a12fc118823b0022006418781d90486224a00cc287113222a40ec8336802f002c00683f1000a0054034816b001e12fc21f84c30632096a00ac00d016a05ac4c1800f801a0fc402a889b03b219fa005c7170dda003c0068005002613a433f86dd053a07641218024800b1adc006867f001601a400286ed09d2004c38a87130bde090c00a81dd0cad005600985c909960ec436e400b800a0034388800b0039001e013800f004e149c00f819500d20014281800d002a1c5c00d8023084612f43398017000e0064346401b8e2e) (q (ReplayFast.packedGroup 1 0x92c13f800d0016026a002c0050d360a94006828703b6002c12a80070026157c27486ec80171c5c00580690e2617bc38a400b80160014143800d002a) (ReplayFast.packedGroup 0 0x200140018068800b0014034827f000e002438a4007800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17729 : (runProg 6 (evenMask 217) (s17729,get4 s17729 0) p17729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h43 h52 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s17729 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6572,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1100,(R Z2320 u61 61),(R Z4408 u117 117)⟩,⟨⟨Z267,(R Z7588 u28 28),Z267,Z267⟩,(R u90 Z1424 90),(R u121 Z2535 121),(R Z5293 u51 51)⟩,⟨(R u90 (R u74 Z486 74) 90),Z1760,(R u126 (R u121 Z3157 121) 126),(R (R Z5789 u43 43) u107 107)⟩,⟨Z754,Z1971,Z3609,(R Z6232 u55 55)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6680,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u7 Z1135 7),(R u62 Z2364 62),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u71 Z321 71),(R Z7745 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u62 Z1520 62),(R Z2664 u116 116),Z5532⟩,⟨Z599,(R Z1817 u107 107),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R Z5833 u60 60) u117 117)⟩,⟨(R u65 Z843 65),(R u71 Z2013 71),Z3690,Z6308⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6839 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z1194 20),Z2431,(R (R Z4928 u43 43) u107 107)⟩,⟨(R u7 Z338 7),(R u96 Z1649 96),(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z5570 u60 60)⟩,⟨Z651,(R Z1870 u116 116),Z3375,Z5984⟩,⟨(R Z968 u84 84),(R Z2079 u120 120),Z3801,(R Z6400 u55 55)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z7254 u28 28),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u90 (R u74 Z1328 74) 90),Z2485,(R Z5220 u60 60)⟩,⟨(R u71 Z370 71),Z1706,(R u121 Z2961 121),(R Z5732 u50 50)⟩,⟨(R u7 Z716 7),Z1924,Z3469,Z6068⟩,⟨Z1047,Z2255,Z3880,Z6476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6592,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1108,Z2342,(R Z4548 u60 60)⟩,⟨⟨Z288,(R Z7592 u28 28),Z288,Z288⟩,Z1449,(R (R Z2607 u116 116) u122 122),Z5423⟩,⟨(R Z515 u43 43),Z1764,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z5794 u43 43) u60 60) u107 107)⟩,⟨Z780,Z1975,Z3632,Z6245⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6719,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1146 7),(R u126 Z2377 126),(R (R Z4838 u36 36) u76 76)⟩,⟨⟨(R u71 Z326 71),Z7787,(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1574 u32 32),(R (R Z2740 u55 55) u61 61),(R Z5540 u60 60)⟩,⟨Z618,Z1849,Z3317,(R (R (R Z5864 u51 51) u60 60) u117 117)⟩,⟨Z859,(R u71 Z2021 71),Z3708,Z6328⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6903,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u57 Z1248 57),(R Z2451 u127 127),Z5005⟩,⟨(R u7 Z342 7),(R u96 (R Z1655 u94 94) 96),(R u56 (R u52 Z2897 52) 56),(R (R (R Z5673 u36 36) u43 43) u107 107)⟩,⟨Z680,Z1879,Z3384,Z6004⟩,⟨(R u20 Z976 20),(R u57 Z2089 57),Z3827,Z6416⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z7342 u55 55),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1369,Z2489,(R Z5231 u117 117)⟩,⟨(R u1 Z405 1),(R (R Z1735 u36 36) u50 50),(R u62 (R u57 Z2971 57) 62),(R (R (R Z5755 u43 43) u50 50) u107 107)⟩,⟨(R u7 Z723 7),Z1931,Z3475,Z6092⟩,⟨Z1070,Z2280,Z3886,Z6508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6628 u55 55),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1118,Z2347,(R (R (R Z4604 u43 43) u51 51) u107 107)⟩,⟨⟨Z296,(R Z7629 u55 55),Z296,Z296⟩,(R Z1472 u61 61),Z2651,(R Z5471 u60 60)⟩,⟨(R (R Z541 u76 76) u107 107),(R (R (R Z1790 u36 36) u43 43) u51 51),(R u126 Z3201 126),(R (R (R Z5800 u43 43) u60 60) u107 107)⟩,⟨(R u96 Z794 96),(R u7 Z1984 7),Z3642,Z6260⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6788,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1165 71),(R u126 Z2386 126),(R (R Z4857 u60 60) u76 76)⟩,⟨(R u71 Z330 71),(R u96 Z1585 96),(R u62 Z2780 62),(R (R Z5551 u43 43) u107 107)⟩,⟨Z625,Z1857,Z3335,Z5934⟩,⟨(R u90 Z908 90),(R u56 Z2044 56),Z3733,Z6352⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6961 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 (R u90 Z1271 90) 121),Z2459,(R Z5015 u50 50)⟩,⟨(R u71 Z362 71),(R u1 Z1663 1),(R u57 Z2945 57),(R (R Z5708 u43 43) u107 107)⟩,⟨(R u74 Z691 74),Z1899,Z3422,(R Z6028 u55 55)⟩,⟨(R u52 (R u20 Z983 20) 52),Z2136,Z3854,Z6440⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7450 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1384,Z2498,Z5261⟩,⟨(R u74 (R u65 Z422 65) 74),Z1743,(R u121 Z3048 121),(R Z5762 u50 50)⟩,⟨(R u71 Z739 71),Z1954,Z3521,Z6180⟩,⟨(R Z1075 u117 117),(R (R Z2291 u76 76) u107 107),(R Z4248 u60 60),(R Z6532 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6652 u55 55),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1127 u94 94),(R u62 Z2356 62),(R Z4668 u60 60)⟩,⟨⟨(R u7 Z316 7),Z7678,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1497 u94 94),(R Z2660 u116 116),(R (R (R Z5477 u43 43) u107 107) u117 117)⟩,⟨Z551,Z1797,(R u63 Z3230 63),(R Z5817 u50 50)⟩,⟨Z811,(R u7 Z1995 7),Z3651,Z6284⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6808 u28 28),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1172 71),(R u126 Z2394 126),(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117)⟩,⟨Z334,(R u96 Z1638 96),(R u126 Z2816 126),Z5559⟩,⟨Z646,Z1866,Z3355,Z5968⟩,⟨Z961,Z2067,Z3756,Z6368⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7203,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1279 121),(R Z2475 u64 64),Z5029⟩,⟨(R u71 Z366 71),(R u65 Z1692 65),(R u121 Z2956 121),(R Z5715 u60 60)⟩,⟨(R u7 Z707 7),(R Z1920 u117 117),Z3430,Z6052⟩,⟨Z1032,(R u74 Z2175 74),Z3874,Z6460⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7512 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1391,Z2503,(R Z5275 u60 60)⟩,⟨(R u90 (R u74 Z472 74) 90),Z1752,(R (R Z3119 u116 116) u122 122),(R Z5772 u60 60)⟩,⟨(R u71 Z746 71),Z1963,Z3589,Z6208⟩,⟨Z1079,Z2310,Z4380,(R Z6552 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6576,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1103,Z2325,(R Z4416 u60 60)⟩,⟨⟨Z268,(R Z7589 u28 28),Z268,Z268⟩,(R u96 Z1427 96),(R u121 Z2541 121),(R Z5296 u60 60)⟩,⟨(R (R u74 Z488 74) u76 76),Z1761,(R u62 Z3189 62),(R (R (R Z5790 u43 43) u50 50) u107 107)⟩,⟨Z758,Z1972,Z3610,Z6236⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6688 u55 55),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1137 7),(R u62 Z2365 62),(R Z4743 u76 76)⟩,⟨⟨(R u71 Z322 71),(R Z7751 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1553,Z2665,Z5534⟩,⟨Z606,Z1845,(R u126 Z3302 126),(R (R Z5839 u50 50) u117 117)⟩,⟨(R u65 Z845 65),(R u71 Z2016 71),Z3691,(R Z6312 u28 28)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z6841 u28 28),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u56 (R u20 Z1195 20) 56),(R (R Z2448 u107 107) u127 127),(R Z4935 u60 60)⟩,⟨(R u7 Z339 7),(R u96 Z1652 96),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5661 u36 36) u60 60)⟩,⟨Z652,Z1871,Z3376,Z5988⟩,⟨(R u20 Z971 20),(R Z2080 u120 120),Z3803,Z6404⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z7256 u28 28) u55 55),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),Z2486,(R Z5223 u36 36)⟩,⟨Z387,Z1712,(R u121 Z2962 121),(R Z5736 u60 60)⟩,⟨(R u7 Z719 7),Z1925,Z3470,Z6076⟩,⟨Z1049,(R (R Z2264 u36 36) u43 43),Z3881,Z6484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6600 u55 55),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1112,Z2344,(R Z4584 u60 60)⟩,⟨⟨Z293,(R Z7593 u28 28),Z293,Z293⟩,Z1458,(R (R Z2608 u116 116) u122 122),(R Z5426 u51 51)⟩,⟨(R Z518 u43 43),Z1765,(R u126 Z3195 126),(R (R (R Z5796 u43 43) u50 50) u107 107)⟩,⟨(R Z783 u32 32),Z1976,Z3633,Z6248⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6720,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u71 Z1158 71),(R u126 Z2380 126),(R (R (R (R Z4840 u36 36) u43 43) u76 76) u107 107)⟩,⟨(R u71 Z327 71),(R u96 Z1580 96),(R (R Z2741 u55 55) u61 61),Z5544⟩,⟨Z620,Z1851,Z3319,Z5874⟩,⟨Z864,(R u71 Z2022 71),Z3712,Z6332⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z6905,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u121 (R u90 Z1265 90) 121),(R (R Z2452 u107 107) u127 127),(R Z5010 u60 60)⟩,⟨(R u7 Z343 7),(R u96 (R Z1656 u94 94) 96),(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R (R (R Z5678 u36 36) u43 43) u60 60) u107 107)⟩,⟨(R u74 Z683 74),Z1885,Z3385,Z6008⟩,⟨(R u52 (R u20 Z977 20) 52),(R u121 Z2115 121),Z3829,Z6424⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z7353 u28 28),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,Z1372,Z2491,(R Z5233 u60 60)⟩,⟨(R u74 (R u65 Z415 65) 74),(R (R Z1736 u36 36) u50 50),Z3018,(R (R (R Z5757 u43 43) u107 107) u117 117)⟩,⟨(R u7 Z725 7),Z1937,Z3501,(R Z6100 u55 55)⟩,⟨(R Z1072 u117 117),Z2282,(R (R Z4044 u60 60) u76 76),Z6512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6632,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1121,Z2348,(R (R (R Z4614 u43 43) u60 60) u107 107)⟩,⟨⟨Z297,Z7639,Z297,Z297⟩,Z1487,Z2655,(R (R Z5473 u43 43) u107 107)⟩,⟨(R (R Z543 u76 76) u107 107),(R (R Z1791 u43 43) u51 51),(R u126 Z3202 126),(R (R (R (R Z5805 u43 43) u50 50) u60 60) u107 107)⟩,⟨(R u96 Z798 96),(R u7 Z1986 7),Z3644,Z6268⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6794,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),(R u126 Z2388 126),(R (R (R Z4868 u43 43) u76 76) u107 107)⟩,⟨(R u71 Z331 71),Z1590,(R u62 Z2781 62),(R (R Z5552 u43 43) u107 107)⟩,⟨Z628,Z1859,Z3351,(R Z5950 u55 55)⟩,⟨(R u90 Z910 90),(R Z2052 u36 36),Z3735,Z6356⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6976,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1274 121),Z2461,(R Z5019 u60 60)⟩,⟨(R u71 Z363 71),(R u1 Z1666 1),(R (R u57 Z2948 57) u61 61),Z5709⟩,⟨(R u74 Z696 74),Z1902,Z3424,Z6036⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z2159 u10 10),Z3866,(R Z6448 u55 55)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7452 u28 28) u55 55),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1388,Z2499,(R Z5266 u60 60)⟩,⟨(R u65 Z424 65),Z1744,(R u121 Z3059 121),(R Z5764 u117 117)⟩,⟨(R u71 Z740 71),Z1957,Z3522,Z6188⟩,⟨Z1076,Z2295,Z4316,(R Z6536 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6656,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1128 u94 94),(R u62 Z2358 62),(R (R Z4676 u50 50) u51 51)⟩,⟨⟨(R u7 Z317 7),(R Z7684 u55 55),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1498 u94 94),(R Z2661 u116 116),(R (R (R Z5479 u43 43) u60 60) u107 107)⟩,⟨Z553,(R Z1813 u107 107),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z5819 u117 117)⟩,⟨(R u1 Z817 1),(R u71 Z2007 71),Z3661,(R Z6292 u55 55)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6818,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1174 71),Z2401,(R (R (R (R Z4874 u43 43) u60 60) u76 76) u107 107)⟩,⟨(R u7 Z335 7),(R u96 Z1639 96),(R u126 Z2818 126),(R Z5561 u51 51)⟩,⟨Z647,(R Z1867 u116 116),Z3359,Z5972⟩,⟨(R Z964 u84 84),Z2074,Z3759,Z6376⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7204,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1280 121),(R Z2477 u64 64),(R Z5034 u60 60)⟩,⟨(R u71 Z367 71),(R u65 Z1698 65),(R u121 Z2957 121),(R (R Z5718 u43 43) u107 107)⟩,⟨(R u7 Z710 7),(R Z1921 u117 117),Z3443,Z6056⟩,⟨Z1034,(R u74 Z2177 74),Z3875,Z6464⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7563 u55 55),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1392,Z2504,(R (R Z5277 u43 43) u107 107)⟩,⟨(R u90 (R u74 Z476 74) 90),Z1754,(R Z3120 u122 122),(R (R Z5775 u50 50) u117 117)⟩,⟨(R u71 Z748 71),Z1965,Z3594,Z6212⟩,⟨Z1082,(R Z2316 u61 61),(R (R Z4388 u43 43) u107 107),(R Z6557 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6580,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1105,Z2334,(R (R Z4506 u36 36) u60 60)⟩,⟨⟨Z269,(R Z7590 u28 28),Z269,Z269⟩,(R u96 (R u90 Z1433 90) 96),(R u121 Z2542 121),(R (R Z5308 u60 60) u117 117)⟩,⟨Z493,Z1762,(R u62 Z3191 62),(R (R (R Z5791 u43 43) u51 51) u107 107)⟩,⟨Z771,Z1973,Z3613,Z6240⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6708 u55 55),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1141 7),(R u62 Z2367 62),(R Z4744 u76 76)⟩,⟨⟨(R u71 Z324 71),(R Z7760 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u63 Z1566 63),Z2729,Z5535⟩,⟨Z609,Z1846,(R u126 (R u96 Z3303 96) 126),(R (R Z5841 u50 50) u60 60)⟩,⟨(R u65 Z847 65),(R u71 Z2018 71),Z3696,Z6316⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6845 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1222 96),(R Z2449 u107 107),(R Z4977 u60 60)⟩,⟨(R u7 Z340 7),(R u96 (R Z1653 u94 94) 96),(R (R Z2876 u120 120) u127 127),(R (R (R Z5663 u36 36) u43 43) u107 107)⟩,⟨Z654,Z1873,Z3380,(R Z5992 u28 28)⟩,⟨(R u20 Z973 20),(R Z2081 u120 120),Z3806,Z6408⟩⟩,⟨⟨⟨(R Z189 u76 76),Z7304,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1341,Z2487,Z5224⟩,⟨(R u1 Z398 1),(R (R Z1733 u36 36) u50 50),(R u121 Z2963 121),(R (R Z5748 u60 60) u117 117)⟩,⟨(R u7 Z720 7),Z1926,Z3471,Z6080⟩,⟨Z1054,(R (R (R Z2267 u36 36) u43 43) u60 60),Z3882,(R Z6492 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6604,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1114,Z2345,(R (R Z4595 u43 43) u107 107)⟩,⟨⟨Z294,(R Z7594 u28 28),Z294,Z294⟩,Z1461,(R (R Z2610 u116 116) u122 122),(R Z5462 u60 60)⟩,⟨(R Z519 u43 43),(R (R Z1787 u36 36) u43 43),(R u126 Z3197 126),(R (R (R Z5797 u43 43) u51 51) u107 107)⟩,⟨(R u96 Z787 96),Z1977,Z3635,Z6252⟩⟩,⟨⟨⟨Z35,(R Z6754 u28 28),Z35,Z35⟩,(R u71 Z1161 71),(R u126 Z2382 126),(R (R Z4842 u36 36) u76 76)⟩,⟨(R u71 Z328 71),(R u96 Z1581 96),(R (R Z2743 u55 55) u61 61),(R Z5545 u50 50)⟩,⟨Z621,Z1853,Z3321,Z5890⟩,⟨(R u90 Z895 90),(R u71 Z2023 71),Z3725,Z6340⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 (R u90 Z1268 90) 121),(R (R Z2453 u107 107) u127 127),Z5013⟩,⟨(R u7 Z344 7),(R u96 (R Z1658 u94 94) 96),(R u57 Z2939 57),(R (R Z5691 u36 36) u60 60)⟩,⟨(R u74 Z685 74),Z1888,Z3386,Z6012⟩,⟨(R u52 (R u20 Z980 20) 52),(R u121 Z2117 121),Z3830,Z6428⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z7413 u28 28),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,Z1373,Z2493,Z5258⟩,⟨(R u74 (R u65 Z418 65) 74),(R (R Z1738 u36 36) u50 50),(R u63 (R u57 Z3031 57) 63),(R (R (R Z5759 u43 43) u60 60) u107 107)⟩,⟨(R u71 Z733 71),Z1951,Z3503,Z6172⟩,⟨(R Z1073 u117 117),Z2285,(R Z4116 u60 60),Z6516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6636,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1124 u94 94),(R u62 Z2351 62),(R (R (R Z4616 u43 43) u60 60) u107 107)⟩,⟨⟨Z298,(R (R Z7651 u28 28) u55 55),Z298,Z298⟩,(R Z1495 u94 94),Z2656,(R (R (R Z5475 u43 43) u50 50) u107 107)⟩,⟨(R (R Z544 u76 76) u107 107),Z1792,(R u126 Z3207 126),(R (R (R (R Z5809 u43 43) u51 51) u60 60) u107 107)⟩,⟨(R u96 Z800 96),(R u7 Z1990 7),Z3645,Z6272⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6795,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1169 71),(R u126 Z2390 126),(R (R (R Z4869 u43 43) u76 76) u107 107)⟩,⟨(R u71 Z332 71),(R Z1605 u127 127),(R u62 Z2792 62),(R (R (R Z5555 u43 43) u107 107) u117 117)⟩,⟨Z631,Z1862,Z3352,Z5956⟩,⟨(R Z913 u84 84),Z2057,Z3738,Z6360⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6998 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1276 121),Z2463,(R (R (R Z5024 u43 43) u51 51) u107 107)⟩,⟨(R u71 Z364 71),(R u1 Z1672 1),(R u121 Z2954 121),Z5710⟩,⟨(R Z702 u94 94),Z1908,Z3425,Z6044⟩,⟨(R u52 (R u20 Z989 20) 52),(R u74 Z2166 74),Z3868,Z6452⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7482 u55 55),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1389,Z2500,Z5270⟩,⟨(R u65 Z428 65),Z1749,(R (R Z3069 u107 107) u127 127),(R Z5766 u60 60)⟩,⟨(R u71 Z742 71),Z1960,Z3524,Z6192⟩,⟨Z1077,Z2297,(R (R Z4336 u43 43) u107 107),(R Z6544 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6664,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,(R u62 Z2360 62),(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R u71 Z318 71),(R Z7729 u55 55),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u62 Z1509 62),(R Z2662 u116 116),(R Z5488 u50 50)⟩,⟨Z555,(R Z1815 u107 107),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z5821 u60 60)⟩,⟨(R u1 Z823 1),(R u71 Z2010 71),Z3663,Z6296⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z6819 u28 28),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u71 Z1175 71),(R u63 Z2404 63),(R (R (R Z4892 u50 50) u60 60) u76 76)⟩,⟨(R u7 Z336 7),(R u96 Z1640 96),(R (R Z2821 u117 117) u120 120),(R Z5562 u117 117)⟩,⟨Z649,(R Z1868 u116 116),Z3372,Z5976⟩,⟨(R Z966 u84 84),(R Z2077 u120 120),Z3762,Z6380⟩⟩,⟨⟨⟨Z141,(R Z7217 u28 28),Z141,Z141⟩,(R u90 (R u74 Z1317 74) 90),Z2481,(R Z5036 u50 50)⟩,⟨(R u71 Z368 71),(R u65 Z1700 65),(R u121 Z2958 121),(R (R (R Z5723 u43 43) u60 60) u107 107)⟩,⟨(R u7 Z713 7),(R Z1922 u117 117),Z3445,Z6060⟩,⟨Z1038,(R Z2183 u122 122),Z3877,Z6468⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7568 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1393,Z2505,(R (R Z5278 u43 43) u107 107)⟩,⟨(R u90 (R u74 Z483 74) 90),Z1755,(R (R Z3123 u116 116) u122 122),(R (R Z5777 u50 50) u60 60)⟩,⟨(R u71 Z749 71),Z1966,Z3596,Z6216⟩,⟨Z1088,(R Z2318 u61 61),Z4390,(R Z6560 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6584,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1106,Z2336,Z4524⟩,⟨⟨Z270,(R Z7591 u28 28),Z270,Z270⟩,Z1447,Z2605,(R (R Z5422 u43 43) u107 107)⟩,⟨Z514,Z1763,(R u62 Z3193 62),(R (R (R Z5792 u43 43) u107 107) u117 117)⟩,⟨(R Z779 u32 32),Z1974,Z3620,Z6244⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6717,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1143 7),(R u62 Z2368 62),(R Z4818 u76 76)⟩,⟨⟨(R u71 Z325 71),(R (R Z7767 u28 28) u55 55),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u63 Z1568 63),Z2738,(R Z5538 u117 117)⟩,⟨Z615,Z1848,(R u126 (R u96 Z3306 96) 126),(R (R Z5845 u51 51) u60 60)⟩,⟨(R u65 Z849 65),(R u71 Z2019 71),Z3707,Z6324⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6847 u28 28) u55 55),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1231 u84 84) u120 120),(R (R Z2450 u107 107) u127 127),Z5002⟩,⟨(R u7 Z341 7),(R u96 (R Z1654 u94 94) 96),(R (R Z2877 u117 117) u127 127),(R (R (R Z5672 u36 36) u43 43) u107 107)⟩,⟨(R u74 Z679 74),Z1874,Z3382,Z5996⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z2082 u120 120),Z3823,(R Z6412 u28 28)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z7322 u28 28),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1358,Z2488,Z5227⟩,⟨(R u1 Z404 1),(R Z1734 u36 36),(R (R u121 Z2964 121) u122 122),(R (R Z5754 u43 43) u107 107)⟩,⟨(R u7 Z722 7),Z1928,Z3472,Z6084⟩,⟨Z1060,Z2279,Z3885,Z6500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6608,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1115,Z2346,(R (R (R Z4602 u43 43) u51 51) u107 107)⟩,⟨⟨Z295,(R (R Z7596 u28 28) u55 55),Z295,Z295⟩,(R Z1469 u61 61),(R Z2611 u122 122),(R Z5467 u50 50)⟩,⟨(R Z540 u76 76),(R (R Z1788 u36 36) u51 51),(R u126 Z3198 126),(R (R (R Z5798 u43 43) u107 107) u117 117)⟩,⟨Z788,(R u7 Z1981 7),Z3641,(R Z6256 u28 28)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6783 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1163 71),(R u126 Z2384 126),(R (R (R Z4850 u43 43) u76 76) u107 107)⟩,⟨(R u71 Z329 71),(R u96 Z1582 96),(R u62 (R u56 Z2774 56) 62),(R Z5549 u60 60)⟩,⟨Z623,Z1855,Z3322,Z5926⟩,⟨(R u90 Z899 90),Z2030,Z3729,(R Z6348 u55 55)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 (R u90 Z1270 90) 121),Z2454,Z5014⟩,⟨(R u71 Z361 71),Z1659,(R u57 Z2940 57),(R (R (R Z5703 u36 36) u60 60) u117 117)⟩,⟨(R u74 Z689 74),Z1893,Z3388,Z6020⟩,⟨(R u20 Z982 20),(R u121 Z2128 121),Z3833,Z6432⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7443 u55 55),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1375,Z2497,Z5260⟩,⟨(R u74 (R u65 Z421 65) 74),Z1741,(R u121 Z3046 121),Z5761⟩,⟨(R u71 Z736 71),Z1953,Z3519,Z6176⟩,⟨(R Z1074 u117 117),(R (R Z2290 u76 76) u107 107),Z4197,Z6524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6644,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1126 u94 94),(R u62 Z2354 62),(R Z4644 u60 60)⟩,⟨⟨(R u7 Z306 7),(R Z7659 u55 55),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1496 u94 94),Z2658,(R (R (R Z5476 u43 43) u51 51) u107 107)⟩,⟨(R Z545 u107 107),Z1794,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R (R (R Z5812 u43 43) u60 60) u107 107) u117 117)⟩,⟨(R Z806 u76 76),(R u7 Z1992 7),Z3647,Z6276⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6796 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1171 71),(R u126 Z2391 126),(R (R (R (R Z4871 u43 43) u51 51) u76 76) u107 107)⟩,⟨(R u71 Z333 71),(R u96 Z1637 96),(R u126 Z2815 126),(R (R (R Z5557 u43 43) u60 60) u107 107)⟩,⟨Z635,(R Z1865 u116 116),Z3353,Z5964⟩,⟨(R Z943 u51 51),Z2061,Z3739,(R Z6364 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z7000 u28 28) u55 55),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1277 121),Z2472,(R (R (R Z5027 u43 43) u60 60) u107 107)⟩,⟨(R u71 Z365 71),(R u65 Z1689 65),(R u121 Z2955 121),(R Z5711 u50 50)⟩,⟨Z705,Z1919,Z3427,Z6048⟩,⟨Z1023,(R u74 Z2171 74),Z3873,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7491 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1390,Z2502,(R Z5272 u51 51)⟩,⟨(R u65 Z431 65),Z1750,(R (R Z3118 u116 116) u122 122),(R Z5768 u50 50)⟩,⟨(R u71 Z745 71),Z1962,Z3531,Z6200⟩,⟨Z1078,Z2306,(R Z4364 u60 60),(R Z6548 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6672 u55 55),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u7 Z1132 7),(R u62 Z2362 62),(R (R Z4704 u51 51) u60 60)⟩,⟨⟨(R u71 Z320 71),(R (R Z7740 u28 28) u55 55),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u62 Z1510 62),(R Z2663 u116 116),(R (R Z5497 u50 50) u60 60)⟩,⟨Z564,(R Z1816 u107 107),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5826 u50 50) u60 60)⟩,⟨(R u65 Z840 65),(R u71 Z2012 71),Z3689,Z6304⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6829 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u56 (R u20 Z1189 20) 56),(R u63 Z2415 63),(R (R (R Z4899 u60 60) u76 76) u117 117)⟩,⟨(R u7 Z337 7),(R u96 Z1642 96),(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z5566 u50 50)⟩,⟨Z650,(R Z1869 u116 116),Z3373,Z5980⟩,⟨(R Z967 u84 84),Z2078,Z3763,Z6392⟩⟩,⟨⟨⟨(R u20 Z158 20),Z7227,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u90 (R u74 Z1322 74) 90),Z2482,(R Z5040 u60 60)⟩,⟨(R u71 Z369 71),(R u65 Z1701 65),(R u121 Z2960 121),Z5725⟩,⟨(R u7 Z714 7),(R Z1923 u117 117),Z3446,(R Z6064 u28 28)⟩,⟨Z1044,Z2242,Z3878,Z6472⟩⟩,⟨⟨⟨Z247,(R Z7578 u28 28),Z247,Z247⟩,(R u96 (R u90 Z1421 90) 96),Z2506,(R (R (R Z5283 u43 43) u60 60) u107 107)⟩,⟨(R u90 (R u74 Z485 74) 90),Z1759,(R u126 (R u121 Z3156 121) 126),(R (R Z5784 u60 60) u117 117)⟩,⟨(R u71 Z751 71),Z1969,Z3608,Z6224⟩,⟨Z1098,(R Z2319 u61 61),Z4392,(R (R Z6568 u28 28) u55 55)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17729 ok17729)
