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
private def s21435 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136353670561876) (lf 90117) (lf 90117)) (node (lf 32438747488291) (lf 972878684648833046) (lf 32438747488291) (lf 32438747488291)) (lf 8265082710607389065360) (lf 3457325)) (node (node (lf 1663115) (lf 1130507969201946632) (lf 1663115) (lf 1663115)) (node (lf 1466531) (lf 130855843856464) (lf 1466531) (lf 1466531)) (lf 6241820749) (lf 3539325)) (node (node (lf 1745043) (lf 999887086058979360) (lf 1745043) (lf 1745043)) (lf 140750240546992) (lf 129757741859012) (lf 1008892084880637976)) (node (node (lf 12819112095) (lf 1130525566756962392) (lf 12819112095) (lf 12819112095)) (lf 972891882211819656) (lf 140754200232120) (lf 8043618180232095678508))) (node (node (node (lf 1204363) (lf 1026943874033778764) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 855785094605422618) (lf 26941055131661) (lf 26941055131661)) (lf 12544308438262711230546) (lf 3227975)) (node (node (lf 1187979) (lf 1130500272888872972) (lf 1187979) (lf 1187979)) (lf 105015777091735) (lf 6510338139) (lf 109962706640940)) (node (node (lf 1261056276323049494) (lf 1130512369261789222) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 1613893) (lf 9076870067985174806694) (lf 16644636696)) (node (node (lf 15100813471) (lf 6125057697579801018376) (lf 15100813471) (lf 15100813471)) (lf 981897982089117834) (lf 17249018081) (lf 1035951071141036076))) (node (node (node (lf 11074084997) (lf 136354744402004) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 1071953479343669284) (lf 792728653582860428) (lf 792728653582860428)) (lf 6510288921) (lf 3408215)) (node (node (lf 1140957193) (lf 1130500273559961622) (lf 1140957193) (lf 1140957193)) (lf 11584834534455804051482) (lf 53332287299617) (lf 109963646165050)) (node (node (lf 6862900449933387776138) (lf 1130514568956166192) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 125907840311429) (lf 130307430383788) (lf 15436906520)) (node (node (lf 12013887651) (lf 891813890416492552) (lf 12013887651) (lf 12013887651)) (lf 8707854109071898132676) (lf 3178765) (lf 8265123229802647207990))) (node (node (node (lf 1122313) (lf 16644882660) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 7969786166841337839658) (lf 11745452199) (lf 11745452199)) (lf 122610245066955) (lf 3285391)) (node (node (lf 14026940553) (lf 1130512368456482842) (lf 14026940553) (lf 14026940553)) (lf 12819325111) (lf 123709622460577) (lf 136353670029396)) (node (node (lf 14832378013) (lf 1130525565012131902) (lf 14832378013) (lf 14832378013)) (lf 1035941177416278150) (lf 2056419) (lf 8043735265026314502172)) (node (node (lf 1035927981061849222) (lf 999900281742016524) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16040730831) (lf 3244315) (lf 1026937275755954234)))) (node (node (node (node (lf 548883) (lf 16644866248) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 7969930271034297679894) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1008921229187940496) (lf 3391803)) (node (node (lf 81000833945388945089052676) (lf 1130522262853320712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 7969930293024530235454) (lf 12282388627) (lf 12282388627)) (lf 14832853205) (lf 3441023)) (node (node (lf 116558702723204) (lf 1130496975964553252) (lf 116558702723204) (lf 116558702723204)) (lf 1597507) (lf 129757741613220) (lf 954865381221548056)) (node (node (lf 14966579355) (lf 5534653800828964536328) (lf 14966579355) (lf 14966579355)) (lf 58829174317131) (lf 761917) (lf 136352865026092))) (node (node (node (lf 1597587) (lf 136354878554188) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 828753601639006240) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14295916741) (lf 3260747)) (node (node (lf 1695889) (lf 1130512367516958732) (lf 1695889) (lf 1695889)) (lf 9076653869361651925158) (lf 123710025195727) (lf 136350985707564)) (node (node (lf 50031738724379) (lf 138004682555430) (lf 50031738724379) (lf 50031738724379)) (lf 1459212463857246212) (lf 1630362445917470762) (lf 125358016397336)) (node (node (lf 15100813457) (lf 7674584199774221926408) (lf 15100813457) (lf 15100813457)) (lf 44535388921869) (lf 3187075) (lf 136350985437228))) (node (node (node (lf 13221601413) (lf 1035951074228043866) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 828759099599880230) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 136903762026697) (lf 3391835)) (node (node (lf 2214731785) (lf 1130514567211335702) (lf 2214731785) (lf 2214731785)) (lf 1126004372998078634) (lf 12986944727638820388896) (lf 126456320581690)) (node (node (lf 8043618172539877081226) (lf 138004682637360) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 8412634141899923931268) (lf 131407076245678) (lf 16643866648)) (node (node (lf 11611185315) (lf 6051207673089068548108) (lf 11611185315) (lf 11611185315)) (lf 8707854107422429315212) (lf 3326221) (lf 1026943872557383734))) (node (node (node (lf 900799099506311300) (lf 138001997799494) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 1071975469979205674) (lf 16040452263) (lf 16040452263)) (lf 9224371956933029675162) (lf 3482023)) (node (node (lf 1204243) (lf 999883787524096026) (lf 1204243) (lf 1204243)) (lf 12819292319) (lf 8302034753247350751392) (lf 126458870685792)) (node (node (lf 2214846491) (lf 138004682801220) (lf 2214846491) (lf 2214846491)) (lf 110514274869385) (lf 1859763) (lf 8265123215508996046876)) (node (node (lf 2617548809) (lf 7010456384819777716246) (lf 2617548809) (lf 2617548809)) (lf 14966972615) (lf 3522845) (lf 981886980462428218)))) (node (node (node (node (lf 1138821) (lf 8265096220299510841420) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 7010483408616565243930) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 745555) (lf 3277119)) (node (node (lf 112711552966797) (lf 1130485979237498892) (lf 112711552966797) (lf 112711552966797)) (lf 1466533) (lf 15101305037) (lf 15436144664)) (node (node (lf 819742003734659206) (lf 1130512369127571492) (lf 819742003734659206) (lf 819742003734659206)) (lf 13356277955) (lf 135805726941383) (lf 102261695397912)) (node (node (lf 8191210140627843104918) (lf 6493929528659879837704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 99739700883462732043010058) (lf 2056413) (lf 1117004869317263404))) (node (node (node (lf 872488965) (lf 1035947775290458196) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 130854233047072) (lf 130304007577771) (lf 130304007577771)) (lf 6376071239) (lf 3342673)) (node (node (lf 1302663) (lf 999876090942701580) (lf 1302663) (lf 1302663)) (lf 9076653868811560468630) (lf 123160269373598) (lf 981884783653765174)) (node (node (lf 85232590831888008332066826) (lf 1130507971483648042) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 117111747289283) (lf 7315742797) (lf 1008926169741606936)) (node (node (lf 2886000675) (lf 828753600028393480) (lf 2886000675) (lf 2886000675)) (lf 130306155323595) (lf 3285391) (lf 1035930181090885686))) (node (node (node (lf 73735) (lf 136354744451162) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 909828290939273254) (lf 4228259887) (lf 4228259887)) (lf 136354006204616) (lf 3375457)) (node (node (lf 5436088337) (lf 1130491477735243802) (lf 5436088337) (lf 5436088337)) (lf 4094124077) (lf 141302345490649) (lf 112163608944716)) (node (node (lf 33537319477261) (lf 138002669437008) (lf 33537319477261) (lf 33537319477261)) (lf 1630279) (lf 202317387923504) (lf 8043618171436002656284)) (node (node (lf 15369281669) (lf 7969669056758351577100) (lf 15369281669) (lf 15369281669)) (lf 5436465223) (lf 3260687) (lf 136351656525878))) (node (node (node (lf 109960827576452) (lf 1130485978969063432) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288702993) (lf 1071975470381858864) (lf 3288702993) (lf 3288702993)) (lf 1810525) (lf 3187075)) (node (node (lf 1237139) (lf 1130496975696117792) (lf 1237139) (lf 1237139)) (lf 12819308705) (lf 9445746396616225063072) (lf 16644866183)) (node (node (lf 2080595991) (lf 138004682817606) (lf 2080595991) (lf 2080595991)) (lf 119311039013061) (lf 16712130791) (lf 1117015863359963164)) (node (node (lf 319497) (lf 7969732112650693017622) (lf 319497) (lf 319497)) (lf 6510223437) (lf 3277089) (lf 1117015865373229114)))) (node (node (node (node (lf 1138823) (lf 1117009269511323724) (lf 1138823) (lf 1138823)) (node (lf 837765199679471754) (lf 6272640667264605274138) (lf 837765199679471754) (lf 837765199679471754)) (lf 14698569923) (lf 3227973)) (node (node (lf 7527046286980976582794) (lf 1130493675819008012) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 34638307581975) (lf 14832738461) (lf 109961632899100)) (node (node (lf 819742003734659206) (lf 1130496976098770982) (lf 819742003734659206) (lf 819742003734659206)) (lf 14161600707) (lf 1108016365720846502) (lf 119860189937688)) (node (node (lf 87046200935750735069642768) (lf 7010456377123196321800) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8043708269824413548682) (lf 140754267504860) (lf 1117009267363840044))) (node (node (node (lf 4630618117) (lf 1035951073825390676) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 7674593222366639472676) (lf 97318390243469) (lf 97318390243469)) (lf 1540282755513466902) (lf 3473749)) (node (node (lf 1695903) (lf 1130491477466808342) (lf 1695903) (lf 1695903)) (lf 2039993) (lf 1843297) (lf 100064618692662)) (node (node (lf 102814874558611) (lf 1130525563669954602) (lf 102814874558611) (lf 102814874558611)) (lf 125907840344261) (lf 7315497005) (lf 125359358738456)) (node (node (lf 15235063971) (lf 6494019600652427411464) (lf 15235063971) (lf 15235063971)) (lf 130306155323589) (lf 3211529) (lf 7822338321638029361206))) (node (node (node (lf 1122439) (lf 136354744500320) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 130854233096230) (lf 11879702699) (lf 11879702699)) (lf 12765570287955625001034) (lf 3514795)) (node (node (lf 11879456909) (lf 1130496975293464602) (lf 11879456909) (lf 11879456909)) (lf 34638576148527) (lf 141302345490593) (lf 16644636807)) (node (node (lf 10805813403) (lf 1130511271360757822) (lf 10805813403) (lf 10805813403)) (lf 127007486189767) (lf 2056439) (lf 8043699236229295472668)) (node (node (lf 127005338427555) (lf 828753600296828940) (lf 127005338427555) (lf 127005338427555)) (lf 6375989319) (lf 3277079) (lf 8265060181606887161914))) (node (node (node (lf 614411) (lf 1130494775062216712) (lf 614411) (lf 614411)) (node (lf 97318457409680) (lf 999906881764573252) (lf 97318457409680) (lf 97318457409680)) (lf 6241869853) (lf 3416479)) (node (node (lf 10403111059) (lf 1130507970812559392) (lf 10403111059) (lf 10403111059)) (lf 12416589985) (lf 15369789603) (lf 16644104298)) (node (node (lf 6375596055) (lf 999913474338046032) (lf 6375596055) (lf 6375596055)) (lf 972891882211819716) (lf 140754200477912) (lf 819749697295401004)) (node (node (lf 401417) (lf 6494019608349008805910) (lf 401417) (lf 401417)) (lf 123709085556937) (lf 3195179) (lf 954875284611039308))))) (node (node (node (node (node (lf 155653) (lf 1008926176720978010) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 999900282413105174) (lf 58827831894059) (lf 58827831894059)) (lf 941365585509941392) (lf 3408183)) (node (node (lf 1155085) (lf 1130512367248523272) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 999917876880851032) (lf 1466515) (lf 1466515)) (lf 6241820701) (lf 3359103)) (node (node (lf 1286277) (lf 1130525562998865952) (lf 1286277) (lf 1286277)) (lf 140750240546976) (lf 129757741858980) (lf 136349911056408)) (node (node (lf 14966595743) (lf 138004682965080) (lf 14966595743) (lf 14966595743)) (lf 972891882211803272) (lf 2056411) (lf 837764095804915756))) (node (node (node (lf 1335435) (lf 1035951073288519756) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 999900282681540634) (lf 24741897609229) (lf 24741897609229)) (lf 12544308438262509879364) (lf 3260743)) (node (node (lf 1187975) (lf 101164465954828) (lf 1187975) (lf 1187975)) (lf 101717107859607) (lf 794719) (lf 981879282806915079)) (node (node (lf 1261056275853262856) (lf 1130514568285077542) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 11953868503918561476612) (lf 59930564976683) (lf 954875276826345496)) (node (node (lf 10805813393) (lf 6272631650169745866760) (lf 10805813393) (lf 10805813393)) (lf 1679437) (lf 2105593) (lf 1117015864433705004))) (node (node (node (lf 13221568645) (lf 136354878619732) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 855785095276511268) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 53332287332377) (lf 3424599)) (node (node (lf 2214731789) (lf 138001058545686) (lf 2214731789) (lf 2214731789)) (lf 11584825526706189451290) (lf 12986944728738600517712) (lf 918836587893719098)) (node (node (lf 8043492070650799079562) (lf 1130517867491098672) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 125908377182341) (lf 16040902862) (lf 16644866072)) (node (node (lf 15235113123) (lf 999900281473581064) (lf 15235113123) (lf 15235113123)) (lf 8117504253868195217548) (lf 3195149) (lf 1026940574022451254))) (node (node (node (lf 1677860873) (lf 16644866154) (lf 1677860873) (lf 1677860873)) (node (lf 12819226795) (lf 130854233129002) (lf 12819226795) (lf 12819226795)) (lf 122610245066907) (lf 3375473)) (node (node (lf 11879587985) (lf 1130514567479771162) (lf 11879587985) (lf 11879587985)) (lf 12819325103) (lf 141302345441441) (lf 136353670062164)) (node (node (lf 14832345229) (lf 138004682752062) (lf 14832345229) (lf 14832345229)) (lf 1035941177349128326) (lf 2056403) (lf 8265096193911231774748)) (node (node (lf 1035927981531652230) (lf 6051225692985136201750) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 13893198023) (lf 3277083) (lf 1117009268303364154)))) (node (node (node (node (lf 548899) (lf 16644882632) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 8191327228716233981974) (lf 102816082665643) (lf 102816082665643)) (lf 1728595) (lf 3522875)) (node (node (lf 81000834017446539126980612) (lf 999873891919446024) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12550824099) (lf 14832853197) (lf 3473791)) (node (node (lf 1237015) (lf 1130500274499485732) (lf 1237015) (lf 1237015)) (lf 4765294659) (lf 131407143526599) (lf 981886979388424216)) (node (node (lf 12819095703) (lf 6051162634893771505672) (lf 12819095703) (lf 12819095703)) (lf 58829979623499) (lf 1711431637323710524) (lf 7822338316140471222316))) (node (node (node (lf 1597603) (lf 136353132920908) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307602444) (lf 7969741125347505913888) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14832836821) (lf 3178833)) (node (node (lf 1302667) (lf 1130514566540247052) (lf 1302667) (lf 1302667)) (lf 9076653869361651925142) (lf 123710025195679) (lf 837769595577647158)) (node (node (lf 50031738740763) (lf 1130500274902138922) (lf 50031738740763) (lf 50031738740763)) (lf 112713432342723) (lf 1630362445917274154) (lf 136353132675096)) (node (node (lf 1008894837821505680) (lf 7969732104954111623176) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 42336231399437) (lf 3219847) (lf 7527109351664846848054))) (node (node (node (lf 1351813) (lf 1008926170412744794) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 855785095410728998) (lf 1433647) (lf 1433647)) (lf 136904298930377) (lf 3440987)) (node (node (lf 3288473609) (lf 1130517865746268182) (lf 3288473609) (lf 3288473609)) (lf 1126004372998078618) (lf 123710025212121) (lf 102263641948218)) (node (node (lf 1286173) (lf 138001461477438) (lf 1286173) (lf 1286173)) (lf 8412670170696942895236) (lf 131407076245678) (lf 8043555121041219354652)) (node (node (lf 125905692565667) (lf 6124994649384040972300) (lf 125905692565667) (lf 125905692565667)) (lf 8707854109071898083468) (lf 3162383) (lf 1008906379203444790))) (node (node (node (lf 900799099506311300) (lf 138002668888144) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 855785096081817648) (lf 16040583343) (lf 16040583343)) (lf 9224371956933029609626) (lf 3359091)) (node (node (lf 1812127763) (lf 1130525562596212762) (lf 1812127763) (lf 1812127763)) (lf 105015911309487) (lf 9445746397716005191840) (lf 126458870718560)) (node (node (lf 2214846487) (lf 1130514570432561222) (lf 2214846487) (lf 2214846487)) (lf 119311039013063) (lf 1728691) (lf 1035947771532361756)) (node (node (lf 319525) (lf 6125039690877872898070) (lf 319525) (lf 319525)) (lf 16040714439) (lf 3178785) (lf 1117012566838296634)))) (node (node (node (node (lf 1204357) (lf 1026937276963913804) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 8191075029336124031002) (lf 783720904639398026) (lf 783720904639398026)) (lf 14698586323) (lf 3350935)) (node (node (lf 6346382602072256233604) (lf 1130488178260787212) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1515685) (lf 15101304989) (lf 16644104216)) (node (node (lf 86871553228934) (lf 1130514568150859812) (lf 86871553228934) (lf 86871553228934)) (lf 13624713411) (lf 135805726941351) (lf 136351924568088)) (node (node (lf 1318945) (lf 6051225685288554807304) (lf 1318945) (lf 1318945)) (lf 120410416455883) (lf 2105581) (lf 8043735273822407524396))) (node (node (node (lf 2483101701) (lf 981901274113589332) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 1071971071261540384) (lf 95119232770189) (lf 95119232770189)) (lf 6376071191) (lf 3375445)) (node (node (lf 1433735) (lf 1130525561656688652) (lf 1433735) (lf 1433735)) (lf 1515703) (lf 1008928926708908190) (lf 1008906381418037302)) (node (node (lf 85232590957989897477251082) (lf 1130512369530224682) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 125907840311491) (lf 7315742765) (lf 125358956036120)) (node (node (lf 11208532131) (lf 7674593206973476683784) (lf 11208532131) (lf 11208532131)) (lf 114912724082829) (lf 3449251) (lf 837769593363054646))) (node (node (node (lf 188423) (lf 136354878668890) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 936849888703545382) (lf 3154468903) (lf 3154468903)) (lf 136354476007624) (lf 3408225)) (node (node (lf 5436219409) (lf 1130493676758532122) (lf 5436219409) (lf 5436219409)) (lf 4094124061) (lf 123710025179297) (lf 119860190339162)) (node (node (lf 51129505521677) (lf 122058139672670) (lf 51129505521677) (lf 51129505521677)) (lf 1468216364241534982) (lf 958563) (lf 1116994972638724124)) (node (node (lf 1026915284114751620) (lf 1071939184081682444) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6376005711) (lf 3293455) (lf 136352865140794))) (node (node (node (lf 106507) (lf 1130488177992351752) (lf 106507) (lf 106507)) (node (lf 401453) (lf 999903583229689918) (lf 401453) (lf 401453)) (lf 6510321755) (lf 3219847)) (node (node (lf 1269907) (lf 792721503199559712) (lf 1269907) (lf 1269907)) (lf 17248542905) (lf 1859683) (lf 16644866187)) (node (node (lf 4228112411) (lf 1130517869235929162) (lf 4228112411) (lf 4228112411)) (lf 114912455598217) (lf 16712130743) (lf 136354743943196)) (node (node (lf 3288637449) (lf 6494001593950499291158) (lf 3288637449) (lf 3288637449)) (lf 12396644407632502292496) (lf 3326241) (lf 136354744188986)))) (node (node (node (node (lf 1204359) (lf 8265123241897275113548) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 828753601236353050) (lf 1417261) (lf 1417261)) (lf 14698569875) (lf 3342661)) (node (node (lf 7527046286980775231620) (lf 1130494775330652172) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1396149973036711958) (lf 8265136760400524181660) (lf 136349911965724)) (node (node (lf 18143619768329) (lf 1130500274633703462) (lf 18143619768329) (lf 18143619768329)) (lf 15235342531) (lf 1071983720075411622) (lf 123158724870168)) (node (node (lf 10625756950164884619280) (lf 6051252706886319079432) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 927853687049044106) (lf 3129438) (lf 1035947772606103596))) (node (node (node (lf 4630814725) (lf 1117015867118059604) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 8191102056431446442020) (lf 130304007577765) (lf 130304007577765)) (lf 1777753) (lf 3490133)) (node (node (lf 1695919) (lf 1130493676490096662) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 53332690018385) (lf 100064887128118)) (node (node (lf 120409073885339) (lf 138004682588202) (lf 120409073885339) (lf 120409073885339)) (lf 125908377215173) (lf 15906676941) (lf 126458870366232)) (node (node (lf 11476983971) (lf 828755799051681800) (lf 11476983971) (lf 11476983971)) (lf 114912724033677) (lf 3227913) (lf 1117004869988352054))) (node (node (node (lf 1237127) (lf 136354878718048) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 1071967773129261094) (lf 11879702695) (lf 11879702695)) (lf 12765570287955625000986) (lf 3359083)) (node (node (lf 14026940557) (lf 1130500273828397082) (lf 14026940557) (lf 14026940557)) (lf 4228341815) (lf 123709890961617) (lf 981896878281670732)) (node (node (lf 88521223397517) (lf 1130512370872401982) (lf 88521223397517) (lf 88521223397517)) (lf 127007486173379) (lf 2023651) (lf 8265060165114212745244)) (node (node (lf 127005875364007) (lf 7453250294686092181516) (lf 127005875364007) (lf 127005875364007)) (lf 14027448523) (lf 3522841) (lf 918836585679126586))) (node (node (node (lf 1155211) (lf 1130496974085505032) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 999907981276201030) (lf 3959873587) (lf 3959873587)) (lf 6510321749) (lf 3441021)) (node (node (lf 14161207443) (lf 1130512368859136032) (lf 14161207443) (lf 14161207443)) (lf 17248493745) (lf 15504007363) (lf 16644137066)) (node (node (lf 6375858207) (lf 1130525566220091472) (lf 6375858207) (lf 6375858207)) (lf 7969930299079227113608) (lf 140754200477880) (lf 1116992774689177644)) (node (node (lf 1400875) (lf 7969759134248457289750) (lf 1400875) (lf 1400875)) (lf 123709085556881) (lf 3244331) (lf 1008918480139583564))))) (node (node (node (node (node (lf 548869) (lf 136354073215066) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 130854232965142) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1008921229322190992) (lf 3424567)) (node (node (lf 42334217805837) (lf 1130514566271811592) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856883) (lf 130856380727384) (lf 12550856883) (lf 12550856883)) (lf 6241755165) (lf 3383707)) (node (node (lf 1745053) (lf 138004682506272) (lf 1745053) (lf 1745053)) (lf 140750240481440) (lf 125909249589412) (lf 136350984929304)) (node (node (lf 10671579287) (lf 130856782831710) (lf 10671579287) (lf 10671579287)) (lf 1663051) (lf 2056379) (lf 1116994973712465964))) (node (node (node (lf 1597579) (lf 1117015866581188684) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 6125057710773940551712) (lf 26941055082509) (lf 26941055082509)) (lf 12544308438262711230532) (lf 3162443)) (node (node (lf 1302673) (lf 138001058463756) (lf 1302673) (lf 1302673)) (lf 105015642742935) (lf 778331) (lf 981879286095626284)) (node (node (lf 1269787) (lf 1130517866820010022) (lf 1269787) (lf 1269787)) (lf 1459208065340948484) (lf 58830516477995) (lf 981896874993221656)) (node (node (lf 123705863938193) (lf 6493992579054663139336) (lf 123705863938193) (lf 123705863938193)) (lf 44535388921925) (lf 2105569) (lf 136354744074284))) (node (node (node (lf 1155205) (lf 136353669791828) (lf 1155205) (lf 1155205)) (node (lf 1062946280693907596) (lf 1071975469576552484) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 123709622493385) (lf 3490135)) (node (node (lf 3288473613) (lf 1130507970141470742) (lf 3288473613) (lf 3288473613)) (lf 105015911276715) (lf 12986944728738600517664) (lf 981886982408585274)) (node (node (lf 8043618172539944263818) (lf 999895882152001584) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 8412670172896167502018) (lf 16040902830) (lf 15435907096)) (node (node (lf 8338730055520019054755) (lf 130854232850440) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8707800064226900869260) (lf 3244301) (lf 981884781439172662))) (node (node (node (lf 9739988966106397196292) (lf 16644882538) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 1071961176327831594) (lf 16040452267) (lf 16040452267)) (lf 122610245001371) (lf 3408241)) (node (node (lf 14027071633) (lf 936833392740794394) (lf 14027071633) (lf 14027071633)) (lf 12819325087) (lf 141302345375905) (lf 136354072682586)) (node (node (lf 990879889489084556) (lf 1130512371275055172) (lf 990879889489084556) (lf 990879889489084556)) (lf 114912455614661) (lf 2056371) (lf 1026937273742688284)) (node (node (lf 8486322024707295297670) (lf 6125012669280108625942) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14966972619) (lf 3375389) (lf 8265123232001670463546)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644636778) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 6125039693076896153626) (lf 102815948431523) (lf 102815948431523)) (lf 696403) (lf 3211583)) (node (node (lf 95118293082253) (lf 1130525561388253192) (lf 95118293082253) (lf 95118293082253)) (lf 12550824083) (lf 14832853149) (lf 3506559)) (node (node (lf 3691192343) (lf 138001058660388) (lf 3691192343) (lf 3691192343)) (lf 5033730115) (lf 131407143526567) (lf 1008908577555300376)) (node (node (lf 14966579351) (lf 6272523563778688778248) (lf 14966579351) (lf 14966579351)) (lf 58829979639883) (lf 2105595) (lf 8043699245025388494892))) (node (node (node (lf 7158066364012550996100) (lf 8265123246295321624660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 1071953479075233824) (lf 97318390292645) (lf 97318390292645)) (lf 14564368581) (lf 3211601)) (node (node (lf 1433739) (lf 936825696159399948) (lf 1433739) (lf 1433739)) (lf 9076626847213796245654) (lf 123160269373646) (lf 918834388870463542)) (node (node (lf 50031738707987) (lf 101166479220778) (lf 50031738707987) (lf 50031738707987)) (lf 117111478853827) (lf 1941613) (lf 126458064961560)) (node (node (lf 1335331) (lf 8191093033839028895752) (lf 1335331) (lf 1335331)) (lf 44535388872717) (lf 3227907) (lf 8043618185729653817398))) (node (node (node (lf 1613957) (lf 1117015867520712794) (lf 1613957) (lf 1613957)) (node (lf 3288719403) (lf 882806693175001126) (lf 3288719403) (lf 3288719403)) (lf 123159866671304) (lf 3490139)) (node (node (lf 5435957257) (lf 1130525562327777302) (lf 5435957257) (lf 5435957257)) (lf 1126004372998013082) (lf 123710025212113) (lf 102263910383674)) (node (node (lf 18143888236557) (lf 138001998348358) (lf 18143888236557) (lf 18143888236557)) (lf 8412670172895966150788) (lf 7315529777) (lf 1116987276057215004)) (node (node (lf 15369281699) (lf 6272568601973985820684) (lf 15369281699) (lf 15369281699)) (lf 1695823) (lf 3211535) (lf 136354744156214))) (node (node (node (lf 109960357789828) (lf 16846274677) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450033) (lf 130854233178160) (lf 1450033) (lf 1450033)) (lf 9224362949183415074970) (lf 3252619)) (node (node (lf 3422773267) (lf 138004682457114) (lf 3422773267) (lf 3422773267)) (lf 860289795624386718) (lf 9445746397716005126304) (lf 136354475368544)) (node (node (lf 4228128799) (lf 1130517868967493702) (lf 4228128799) (lf 4228128799)) (lf 114912455614601) (lf 1126035161941164210) (lf 1117012564825030684)) (node (node (lf 3288653833) (lf 6272631657866327261206) (lf 3288653833) (lf 3288653833)) (lf 16040845519) (lf 3211553) (lf 1026943872825819194)))) (node (node (node (node (lf 1335429) (lf 1035944476218654796) (lf 1335429) (lf 1335429)) (node (lf 837765199746654346) (lf 6272631660065350516762) (lf 837765199746654346) (lf 837765199746654346)) (lf 14295916739) (lf 3547567)) (node (node (lf 7526974222789667537028) (lf 720652914045222924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12349489316) (lf 14832804045) (lf 16644136984)) (node (node (lf 100065692762246) (lf 1130525563267301412) (lf 100065692762246) (lf 100065692762246)) (lf 14161584323) (lf 131407143297191) (lf 112163608428568)) (node (node (lf 53328528777241) (lf 6272586614173472079880) (lf 53328528777241) (lf 53328528777241)) (lf 120410282221763) (lf 2105565) (lf 8265096202707324796972))) (node (node (node (lf 4630585349) (lf 1117012568583127124) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 6494001601647080685604) (lf 130303739125925) (lf 130303739125925)) (lf 5973270551) (lf 3391829)) (node (node (lf 1695879) (lf 138004682342412) (lf 1695879) (lf 1695879)) (lf 16711622839) (lf 123160269275294) (lf 126456052113462)) (node (node (lf 85232590957989897410068490) (lf 1130514568553513002) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 125908377182403) (lf 893005) (lf 119853881704472)) (node (node (lf 11476967587) (lf 7969741112153366380552) (lf 11476967587) (lf 11476967587)) (lf 112713566560397) (lf 3482023) (lf 109963377459254))) (node (node (node (lf 319495) (lf 136354072445018) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 972878685722574886) (lf 4228243499) (lf 4228243499)) (lf 1794139) (lf 3440993)) (node (node (lf 9731940489) (lf 1130494776270176282) (lf 9731940489) (lf 9731940489)) (lf 4094009373) (lf 141302345490641) (lf 15436677259)) (node (node (lf 10478164998020239958042) (lf 138003608961118) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 113812943986883) (lf 811091) (lf 136352864895004)) (node (node (lf 1368103) (lf 6051225687487578062860) (lf 1368103) (lf 1368103)) (lf 5302214727) (lf 3162391) (lf 7822338323837052616762))) (node (node (node (lf 221195) (lf 1130491476527284232) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 130854635896894) (lf 11879702701) (lf 11879702701)) (lf 6241869909) (lf 3375485)) (node (node (lf 1466515) (lf 1130500274231050272) (lf 1466515) (lf 1466515)) (lf 12819243169) (lf 15504023779) (lf 16644882567)) (node (node (lf 6375596059) (lf 1130525565817438282) (lf 6375596059) (lf 6375596059)) (lf 119310502109321) (lf 16577781943) (lf 136354878160924)) (node (node (lf 401445) (lf 828753600967917590) (lf 401445) (lf 401445)) (lf 123709085573325) (lf 3227943) (lf 136354878406714)))) (node (node (node (node (lf 1335431) (lf 981896876067078220) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 828755800259641370) (lf 26941055131685) (lf 26941055131685)) (lf 1744981) (lf 3162439)) (node (node (lf 647215) (lf 1130496974353940492) (lf 647215) (lf 647215)) (lf 101717107957927) (lf 1826911) (lf 819749699509993516)) (node (node (lf 48929945346057) (lf 138001058676774) (lf 48929945346057) (lf 48929945346057)) (lf 14161633475) (lf 1108012517094375590) (lf 15436677144)) (node (node (lf 10805829789) (lf 6125039683181291503624) (lf 10805829789) (lf 10805829789)) (lf 981897982156300426) (lf 3129406) (lf 981879283881033772))) (node (node (node (lf 9463472261) (lf 126459139752020) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 828759099465662500) (lf 130304007577741) (lf 130304007577741)) (lf 6510288981) (lf 3539285)) (node (node (lf 7600842271574581133446) (lf 1130494776001740822) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 34638576050203) (lf 53332690018337) (lf 136351656763446)) (node (node (lf 120409073901723) (lf 1130507971886301232) (lf 120409073901723) (lf 120409073901723)) (lf 125907571875973) (lf 15906676909) (lf 123152416636952)) (node (node (lf 12013854883) (lf 828759097586614280) (lf 12013854883) (lf 12013854883)) (lf 121510062301325) (lf 3260681) (lf 1026937275487518774))) (node (node (node (lf 1368199) (lf 136354475098208) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 8191327237512327004198) (lf 12819243183) (lf 12819243183)) (lf 12765570287955624935450) (lf 3391851)) (node (node (lf 10805715081) (lf 138001058578458) (lf 10805715081) (lf 10805715081)) (lf 4228341807) (lf 123709890961569) (lf 136353133191244)) (node (node (lf 10537361549) (lf 1130514569895690302) (lf 10537361549) (lf 10537361549)) (lf 927851487757353094) (lf 2023635) (lf 1026932875696111644)) (node (node (lf 819750800901554310) (lf 882806691430170636) (lf 819750800901554310) (lf 819750800901554310)) (lf 14027448519) (lf 3162395) (lf 1117004870256787514))) (node (node (node (lf 1269899) (lf 1130500272620437512) (lf 1269899) (lf 1269899)) (node (lf 1499315) (lf 130855172767814) (lf 1499315) (lf 1499315)) (lf 6510321741) (lf 3473789)) (node (node (lf 14161240211) (lf 1130514567882424352) (lf 14161240211) (lf 14161240211)) (lf 17248428193) (lf 15504007331) (lf 954848888546885656)) (node (node (lf 10805829787) (lf 130855843307600) (lf 10805829787) (lf 10805829787)) (lf 936859236700815496) (lf 1153058410315055288) (lf 900822191598682156)) (node (node (lf 58827026571307) (lf 7969786155846221561878) (lf 58827026571307) (lf 58827026571307)) (lf 123709085524113) (lf 3260715) (lf 136353133690956))))) (node (node (node (node (node (lf 286739) (lf 136354475868256) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 1071967772055519254) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1008921229322158224) (lf 3359035)) (node (node (lf 80999653353768227677749252) (lf 1130517864806744072) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 130856783380574) (lf 12282388643) (lf 12282388643)) (lf 15101305051) (lf 3408255)) (node (node (lf 1745029) (lf 1130494776941264932) (lf 1745029) (lf 1745029)) (lf 140749837828256) (lf 1062975421309026468) (lf 100062672109592)) (node (node (lf 12819095707) (lf 138004683014238) (lf 12819095707) (lf 12819095707)) (lf 50033081294923) (lf 958557) (lf 109962706370604))) (node (node (node (lf 1335443) (lf 136354744336460) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 7969732118148251156512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564368595) (lf 3195211)) (node (node (lf 1433745) (lf 1130507969470382092) (lf 1433745) (lf 1433745)) (lf 7010591510958326464662) (lf 6376087631) (lf 136350985674796)) (node (node (lf 50029725442067) (lf 1130525563401519142) (lf 50029725442067) (lf 50029725442067)) (lf 1459212463387459588) (lf 1630362445917470794) (lf 1008918473160097816)) (node (node (lf 15100813469) (lf 828752500516749320) (lf 15100813469) (lf 15100813469)) (lf 51132727140427) (lf 3162371) (lf 136354878292012))) (node (node (node (lf 11074117765) (lf 1026943874973302874) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 828755801064947750) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 136904298930389) (lf 3359067)) (node (node (lf 5435957261) (lf 1130512368188047382) (lf 5435957261) (lf 5435957261)) (lf 105015911211163) (lf 12986944728738600452128) (lf 981886982677020730)) (node (node (lf 8043618171440365453450) (lf 1130525564072607792) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 7822338331541218279556) (lf 16040706222) (lf 16644882456)) (node (node (lf 1351717) (lf 8191327221019652587528) (lf 1351717) (lf 1351717)) (lf 8707854109071898132620) (lf 3260685) (lf 1117012566569861174))) (node (node (node (lf 79174032212100) (lf 137997837049864) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 7969930282029413957674) (lf 12819226791) (lf 12819226791)) (lf 9224371956933029675210) (lf 3457393)) (node (node (lf 14027202705) (lf 1130517866014703642) (lf 14027202705) (lf 14027202705)) (lf 12819292335) (lf 9445746397716005191888) (lf 136354072715354)) (node (node (lf 1302559) (lf 1130514570298343492) (lf 1302559) (lf 1302559)) (lf 119310502125765) (lf 1859795) (lf 1117009266290098204)) (node (node (lf 3288653861) (lf 828747003898052630) (lf 3288653861) (lf 3288653861)) (lf 16040714443) (lf 3490077) (lf 1035947773545627706)))) (node (node (node (node (lf 1106053) (lf 8043735291414593568844) (lf 1106053) (lf 1106053)) (node (lf 102816082649251) (lf 6493974574551758274586) (lf 102816082649251) (lf 102816082649251)) (lf 6107603027) (lf 3244351)) (node (node (lf 112710479126669) (lf 138004682309640) (lf 112710479126669) (lf 112710479126669)) (lf 1515699) (lf 15101305045) (lf 3539327)) (node (node (lf 84022336846697872777953286) (lf 1130507971080994852) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 5033746499) (lf 127008828350631) (lf 126456319918104)) (node (node (lf 14966841503) (lf 6493884492663606050824) (lf 14966841503) (lf 14966841503)) (lf 58829979607107) (lf 2056429) (lf 8265060173910305767468))) (node (node (node (lf 1089541) (lf 1026940576035717204) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 999900283084193824) (lf 97318390292621) (lf 97318390292621)) (lf 990910679573217476) (lf 3244369)) (node (node (lf 1695883) (lf 1130517865075179532) (lf 1695883) (lf 1695883)) (lf 9076653869361651826838) (lf 1008928926708908190) (lf 954863185889493046)) (node (node (lf 85231410240267290920763402) (lf 138001058709546) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 125907571876035) (lf 893035) (lf 136353669611544)) (node (node (lf 2885984291) (lf 6494001586253917896712) (lf 2885984291) (lf 2885984291)) (lf 114912724082885) (lf 3252619) (lf 8264979114614571089974))) (node (node (node (lf 13221798021) (lf 126459139801178) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 891813892429758502) (lf 3288719399) (lf 3288719399)) (lf 136354476007636) (lf 3318163)) (node (node (lf 3288604689) (lf 138004682424342) (lf 3288604689) (lf 3288604689)) (lf 1126002723126591642) (lf 123710025179345) (lf 136351925231674)) (node (node (lf 33537319477275) (lf 138002266783818) (lf 33537319477275) (lf 33537319477275)) (lf 8412670172896167501956) (lf 663601) (lf 1116992773615435804)) (node (node (lf 15369347237) (lf 6493929530858903093260) (lf 15369347237) (lf 15369347237)) (lf 5436465227) (lf 3244303) (lf 136354878373942))) (node (node (node (lf 109960827576454) (lf 1130480481410842632) (lf 109960827576454) (lf 109960827576454)) (node (lf 401455) (lf 8191327243009885143088) (lf 401455) (lf 401455)) (lf 9224371956382669815962) (lf 3449251)) (node (node (lf 5570256915) (lf 1130493677161185312) (lf 5570256915) (lf 5570256915)) (lf 12819308721) (lf 9445746397715736690848) (lf 15436906635)) (node (node (lf 6375612447) (lf 1130525565549002822) (lf 6375612447) (lf 6375612447)) (lf 119310502125705) (lf 958549) (lf 1026943870812553244)) (node (node (lf 401447) (lf 6493992586751244533782) (lf 401447) (lf 401447)) (lf 1712209) (lf 3244321) (lf 1035951072080560186)))) (node (node (node (node (lf 1597573) (lf 954875278302806092) (lf 1597573) (lf 1597573)) (node (lf 837764100167843978) (lf 7010501423015074758682) (lf 837764100167843978) (lf 837764100167843978)) (lf 14295916691) (lf 3195205)) (node (node (lf 7527046280383705464964) (lf 1130491476795719692) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1499191) (lf 14832803997) (lf 819740903416971292)) (node (node (lf 100066162565254) (lf 138004682539044) (lf 100066162565254) (lf 100066162565254)) (lf 13624729795) (lf 1108016365720846534) (lf 116561655005208)) (node (node (lf 10625473221738958618640) (lf 828747002958528520) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 120410416439491) (lf 1941725) (lf 1035944474071171116))) (node (node (node (lf 2483134469) (lf 1026943874570649684) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 828753601907441700) (lf 130303739125901) (lf 130303739125901)) (lf 6375923735) (lf 3424597)) (node (node (lf 1433759) (lf 1130488178931875862) (lf 1433759) (lf 1433759)) (lf 16711622839) (lf 122610177917086) (lf 126456052146230)) (node (node (lf 102815008792731) (lf 1130517867088445482) (lf 102815008792731) (lf 102815008792731)) (lf 117111747322053) (lf 892973) (lf 136354072313880)) (node (node (lf 12013838499) (lf 8191102041038283653128) (lf 12013838499) (lf 12013838499)) (lf 130305886871693) (lf 3178761) (lf 136352865108022))) (node (node (node (lf 581639) (lf 125359358820448) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 999900283486847014) (lf 4228243495) (lf 4228243495)) (lf 52232909840411) (lf 3490145)) (node (node (lf 10805715085) (lf 765696606900404250) (lf 10805715085) (lf 10805715085)) (lf 1564735) (lf 123710025113761) (lf 13422911594)) (node (node (lf 10478164998020239958028) (lf 16846274744) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 127007083520195) (lf 1666395640378834994) (lf 7822338307344378200092)) (node (node (lf 10846928735012479320070) (lf 6272586616372495335436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 6375989323) (lf 3227927) (lf 8043699252721969889338))) (node (node (node (lf 352267) (lf 1130493675550572552) (lf 352267) (lf 352267)) (node (lf 11879686289) (lf 909834889216999492) (lf 11879686289) (lf 11879686289)) (lf 6241869901) (lf 3391869)) (node (node (lf 1728659) (lf 138001058627616) (lf 1728659) (lf 1728659)) (lf 17248542881) (lf 15369789635) (lf 16644882571)) (node (node (lf 4228112407) (lf 138004682850378) (lf 4228112407) (lf 4228112407)) (lf 119311039013001) (lf 136356019617974) (lf 136349911695388)) (node (node (lf 303113) (lf 7969741119849947774998) (lf 303113) (lf 303113)) (lf 123709085573321) (lf 3260711) (lf 136351924961338)))) (node (node (node (node (lf 1597575) (lf 1117012568046256204) (lf 1597575) (lf 1597575)) (node (lf 33538393350187) (lf 1071950180137648154) (lf 33538393350187) (lf 33538393350187)) (lf 102762974726248130400632900) (lf 3211591)) (node (node (lf 81605370723245044590002182) (lf 792710508083281932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 105015777091751) (lf 6510338139) (lf 837764092583575559)) (node (node (lf 48930482233353) (lf 1130507971215212582) (lf 48930482233353) (lf 48930482233353)) (lf 8338874188302428700867) (lf 1108016365720617126) (lf 13422641176)) (node (node (lf 123705863954589) (lf 7674566185375712411656) (lf 123705863954589) (lf 123705863954589)) (lf 981896882577490058) (lf 25636356158) (lf 1117012565898772524))) (node (node (node (lf 1122437) (lf 125358553514068) (lf 1122437) (lf 1122437)) (node (lf 130303739076749) (lf 7969786163542802956324) (lf 130303739076749) (lf 130303739076749)) (lf 5973385241) (lf 3359063)) (node (node (lf 1187857) (lf 1130496975025029142) (lf 1187857) (lf 1187857)) (lf 11584834534455804051498) (lf 53332689952801) (lf 136351656796214)) (node (node (lf 120409073868947) (lf 1130512369932877872) (lf 120409073868947) (lf 120409073868947)) (lf 125908377247941) (lf 15906480301) (lf 136354475016216)) (node (node (lf 15235080355) (lf 855785093397463048) (lf 15235080355) (lf 15235080355)) (lf 130306155323533) (lf 3326217) (lf 1117009268034928694))) (node (node (node (lf 1630343) (lf 15436906602) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1071975469710770214) (lf 16040468655) (lf 16040468655)) (lf 12765561280206010400794) (lf 3457387)) (node (node (lf 11879456905) (lf 1130507970409906202) (lf 11879456905) (lf 11879456905)) (lf 11732412989545260630046) (lf 141302345441489) (lf 1008922873824018516)) (node (node (lf 10805813389) (lf 1130517868430622782) (lf 10805813389) (lf 10805813389)) (lf 1035937878814244998) (lf 2023603) (lf 1117004868243521564)) (node (node (lf 1035923583015338118) (lf 909828289194442764) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14966989007) (lf 3195163) (lf 8265096210403906191418))) (node (node (node (lf 1400971) (lf 138001058430984) (lf 1400971) (lf 1400971)) (node (lf 1532083) (lf 999913478834339920) (lf 1532083) (lf 1532083)) (lf 6510321693) (lf 3506557)) (node (node (lf 1286291) (lf 1130517866417356832) (lf 1286291) (lf 1286291)) (lf 104465954111648) (lf 130307497435301) (lf 981870486713761816)) (node (node (lf 10805829783) (lf 138004682899536) (lf 10805829783) (lf 10805829783)) (lf 972888033719779464) (lf 136905708208312) (lf 7527109346167288709164)) (node (node (lf 58827831877675) (lf 1071953478404145174) (lf 58827831877675) (lf 58827831877675)) (lf 1008921229322191048) (lf 3309867) (lf 1008922878186094676))))))
set_option maxRecDepth 524288 in
private def p21435 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2582586c6870c9319e43244629975e237c1788b0d0c52234408d8b4b10e52ebe2c1858501e62e0c0a38b07175e056408180a511f2019c08d888097572eac4a54bb1894a1cd25d7c8df0b622312314c629170622da5d6c5b111b9191632286590d1918d633c863497572e0c46e4ba981be2d2a5d3c21912611de62c287790f052e9617788dc8ef30b6c3bc4ba3834e0c125d0c4a30b3d2e7e0c382ec973b2cec18345b1830a16c25ccc07d0b0616145cc4b9b80fa160c2c28031114e2e66079815d028d2e5e13d82db05812cee06b8b3a972b09ac5c9c3e10a8d2e460208b80896312c44394b8f87da151a5c6c3e101792e2e126824f12312e261f684b2970f24e421b893296df00fc5c04b5b87b20f5c5b742a18b0a062c15082ec920f07cc48340d581aa2d6a5c2c26b0a8d2e0e07986a2962f02940558b169703016403380a90a8d2da61e68546921303cc58348b996d222dc0b488b89133242444c889c96ff160c49a8ad112652df60f381ed10ed2426112822112112dee2f78b798cda16ea5bbc05b022d2dd602d862983160a843144b7381aa019a5b8c11b032d2dbe4918ad11241181e342860696db02e41764b6b819e032c43a4b6982d605c44684899843a2262034c03f00d12a7e2c285650ab2060417882ad05d919ae33985c28aaf155c2c58a9f0cd51a0e2c58a9f0d052d9e4b68b6112f52d96023809296c7069c1834b6187d22d4a5afc169029a027c0448b5d8b9619c42e04b5b80f600f40494b2987b62ca22d7c5af0b9e027a5acc09f06a6173c5abc66d0c412d5602a805712412ca603d858316512d4e2c184b696a3009c10c4b4f92822b4449f45b180fa16c25a6cad112dd05160ac8144969700fc0334b4987b602f25a2cb45013d2d1e33685d6968b175c33685ce968705c40ba88cc968301d403b88d8967701ec0af8b16966f19c42ea4b2d8cc2178a593c58d01ae0c1a580c585167516ae2c785850b562cdc03d8b01164e099c5968243167706ec10c403b835e01dc1dd83b312d225dc01d830d00192c9e5808917166e2c9c49481e9111e00f455d4b01966e16ac11c8949008e2c9c580892903da2cea580c05d04ce06cc58081dc967f05c4087415b82b6051259ec1ed12912cee55d888e967319cc2ef4b378b562cb42c78585048a092403f826316692c9e2d5858f0b0a02840538277164e09141248b35836a0862593c5ab04ee2524586858d01ae03541838b27111d2cce1f284b68c3b19c430e45a987a2015c0ba809f0b9616a43158b31893e0fca597c5df0ce617322d5c5ab12ad2cae2f58198828b16142c1807d02892c6658c814d00f622d2588c5650ab2016c02e82ad16212c9e14f86a583da24a2351c187160d18a607881108b5716ac595893b05de252410e8293122d16ae2c285ab12ae0acc58882ed014e18a22d5cb270b5518a6133825d125225240f681e7111e245c02080668b57160c35286a30c522cac49d80a5031e062c0c38181130e233c47680eb0b5625dc568843712e12cb617789569657161458ec07f16392ca61d9839c964f063c592c4a5130d2c8e01e8066964319e432e4b1f81b209e22d8c5850b0616c258ec263042918a6314890505e2255a58dc37500d918a60b385850b0605a40b588ed119e01f42d8c0f9029116ae476890516322c5403a85910b0a160c22b879d0f02080c3a5813102ca177c2f18045012e16ac2d883a30b9a18a41c8809f061a03444b483bb12fd2c660a5814d116a2c5e0228092962b160c1ec83d7162725c456889769623161405880b305d92c3e3338916961b161405280a705d92c2e02e82670ccf06cc0ee406d80b201b22dac5b50ccd0dce0218372961303740334b078b0a160c582c07d02912c0e1f484b696030a7c4ab4aff866e2bf624a842e837f06f40df856c95c712645714afb88fe06542624af78ae62bda57cc5730b462bde15b857c95eb06dc0164655898a15bc20686550c6e1082579c0bb09692bc631a86790ca5191e24585988537043414d46378cde18da2f2c6470d0a1792577c0e5060d2bb602581d295d718cc574c6850c8d2b9e0d384f08b6716cc302829a8c7f18cc342863e95cb161416582cd0516084a047c499011e06940b24ae38346023c0b24ae188822b7e086843895bb15845514adb84c2084a204c6830d0a198a1ffc3ff0152102256cc5010b2e10ba56bc01300520d1a56ac2cb059e01fc0da826304252b4e02c80df00cd135618b84d495a302041f1831707412b3e2d08580859f16141674acd87d206342574acb815202e40d54ac980be0d72034c05901ba01a2563c27f052906e605780b5005906de0db81b90ad92b1602f83e306b92b0e1f680bc9583168c2c04abf8ae215fa55ec0dd157701640334ab981ba01641ba8068956f03c40844ab589220f2a559c44b0b012ac629f8598955f135c556c3df080d2aae12f854889ab02041f18398899b135426685988963221422b888c895b12c405c84ac9553060c26b83df09650dce02c80e106e601a2553c3dd06da0d72552c1d1039a00b2551c4990b312a8622c858b0c8e2a7e3428674953b099410a4a9b8376084254cc227152f162c30086690cf92a5629f8a938922166222fc4770716117a548c3f707fa02f2547c6850d0503f607e8142882f105420b802c951b06ec13081e4951711cc24f841108b1) (ReplayFast.packedGroup 6 0x59c02886cb11ea2f8c0d882bd05be183c33685f503ad1b2e0f481ed0532060c365895505f2251a365c0b70d960af459a82f9125e2f0c48646cb8b06161425287ac8bab2f6c01785d511f207b44a582f91279175605b810b005e2f6c54f81ed11ee0bbc47a45bb83620af42d3c21b040900be01780b9016e06462a385aa805f046c064811702ce0144017819103da169c46f893d01d62eec5a385d50296053433888a70b6e01943888033121d169e0c8802f022e02e405b86cb02ce046c12b81e9032602e405b80510b1a2eec2eb866d0c1e0c1416f8547057a14520c8c02f0326042c08b81910236059c05b805111aa247c0758bbb0b4e2d1c2eb889b029619b43078b170b76246412a8897857a0b7a017c02f17b5171e05c80b70a8d16ee5e68233120e246a2d3c11711aa01d408d80c902ce02dc0558585029a065c1ae85f1057a198448c85c7042a086c018808686bb03ac03a86b9025d00be0c98117023603240b380510b22163414c802f029605940cb83050bde19b42dd8065014a02dc0198bdf121d00be14c8b45021600bc1ae80310066229c487871103da2f4a1aec11711be03ac03a81930216064408d80c9017202c405580510b22160c2c680650b6e19c42d3800d06120e84256895d09e20c34187895912b60d9c1ae402f822e237c07580750326042c0c8811b019202e405580510b0600bc03285b70ce2169c0068309074212b44ae84b911dd00be05280ab005e00c401a88a7112e2562477c11711be01d4064816700a201942db85bb0ce219b42d385ef001a066418688ef12b12d1605b80ab0b0a06b40d88ba691df0294055814d114e011444bc3bb01291ae62c185df0ce617b40cc85f7897212b228ac93b1786245a08bcbdd0d7202e405b8bc517c214545ec81168a2b01dc03c843716fd045e08b8bc517c9045e35c817d030e059c05580510b0616145cf8117023623dc47c889704aa00c4079809f028e172c0a586710b82021c111829311dd045e5cf85f70d72061c0b38051022e000c5cd810f04aa2d1208bcb9f17c217dc35c818702ce02dc05880ab00a2160c2c28117028e009c074810f0bb219842e8809f04aa077c4b18515086e256a5ccc255049a24f208bc14b17c2061c0b380b9016e014408b8b9f1732027c12a8bd6973305f40b385cb0ce217ac44b84a30331225e5cc8896973f05f40fec0b9016e2f5208bc14b024a045c0be818702ce01442c680c1177e07f4111809f0b9619c42f58b9f05260c0a5f0c189017202dc2a3898696d702e405b83d512de261c333c5150a9517de5b58189052e17dc493866703ee24525b5cb6b17bb17dc5edc0b9016e151c4944b5b8b062d6a5ecc54716292f560648bda8ccf02dc058866696d70a5c5b586b8961f0a5c05b80b1161d2dae05b80b103ba078c0d98437122207dc48b49118a2a07dc48845f78d7205f40308bdd0bee03245b588f48bef2f745ec817d016e01440f681e911ea2cd42fb86610bb217c45ea4bdd82fa07a45f080b9016e2f745f38547122d2f9e5e18be5817202dc2a3893a97c723c45e188ee97c3029405b80c9018223bc44b8bdf847209e25eecbd902fa02e405b80510bee19842ec85f117aa2f6e2a3890497ab059c05580510b06161408d810f032e03a45ea4bd9830e02e405b86b905322f5e2a389628d7302dc35c4bd58296051a5e9c93d053223025cfc167032e23ba2fbc253036217dc0eb464f962a261a2ffc25d173d174e2e982050c9e17fa59ac585121624ac03f8b34979f2f3c4764bc3836a2f0a5e8c05b031a044a5e7c2bd127518663368618979b01ec2c2822f04292f2e12f854696bb2d7404f4bc98b9a027a597c2bd013e2cbc0974bc792560af449e4bc580fe1c1a5e1c58500fe08b410b4bc1857a04ba5dfc0510182021c0328bbd96f217125ddc0eb021d2ece23984111763127c22d4b0180ba2ec2383c5850e0d045e08b82b316012dbe34386098cf218225a3c051019205ac0cb810f168e17ba580c7790b62045c2b2855917060aaa3bcc1170b1a2c0446d877916de21cc0f688dd11aa0a7c1824b6f80b200fc03380a716de23b23bcc77910e62ea602c8ba5807e2c223bccb0111b607cc3bc4b6580b22ea2580cba5022e15942ac8b0105660aaa580c1170aca156458082b305512c0608b82a311b91f1631886130b911de65de88dc8e2301ec06c823916c91c1e0dd826104311ae62d88bb28c53096c0ee41178c52045c35c82d70b061614388807d0b622e640798147160e056405b81890e0e2edc5df87790236240c16d87c509422eec48247798b1a0b5c182858f10de2f0414c887917622c0443b887b048e088c3bc4bc1911a0b5c2c187c50942223c5ddcbbb0f952efe466858305b612943e246b985b61ae2388c1170c520b5c2c68711116e1c1c5df887300b200fc03380df01ba0c125dfc11b11ba234417c88db03e62ef614988d28e0f0b6c3834bb7814a02c45a5471180b603c408880b701721b2e2a388ec822f1c445db88b7177a23ac0c685850d96045a5dec5830b0a12943f44bbb8b22163418284ed1773097c5c94bb78b621c440798b07176b02dc5d9c0b90a8e233a388c5850f6604343884bb184b6199a5d5c1e7121d18a65d582930aca0a543148b8305de2ebe46981f511b518a62b282950b06237c03e80f3160e02c40c486291762)) (q (ReplayFast.packedGroup 6 0x3600685ad12c209ac150c2a112a916b62c282bd127201fc38382650403086444d8926801b016c01d800d162e09ac35c400d80b600ec22b812d025204ac03a80510b060f642fd87db07de0f845ca811712ba03040188081073a0e841d18309011217142e1866d0ce616b42e6800d0402027a3edc45700b600ec2c885830b1e027404083e7073a0e841d183130796020c35c824b04d60d7408b46b988ae0274308c3e70a8d02764ae826b013917ee2fd83e10b522e1449845fb80b600bc2c885830b1e17ec04083e7073a081c1d08931062609ac15083cb017a036459345fb926a2574131809d8542253a01dc4570b0a0af404e861100fe1c1c1328219036a081c01d45e181b60922103c58500fe099410c802b0b060f9c1d0403b8076248a04ec2bd08ae04a40958075005e01442c183d90bc2081c1f780e507c216a449a809d01020e740608031017a0e8c044824b16b9081e22b802f0b22160c2c781fd01020f9c1ce83a1074600ac18983cb040e035c1ae80bd04ca24da2f0c3d908ae01d40288583070e0fbc1f085a9126a23c404e8081073a032401883a316be092c2a345a987c20e261328546870f115c01785910b06163c2c281fd01020f9c1ce83a1074600ac18983cb0106081c1ae809d04ca08621aec07505bf03342d442078b0a092c12880bd0432036449541fd8b0a24d403f870704ca06be10c8923036a00ee0f48912805f02dc05c802f0a8e2f52017c0b9016e00ec0c18547130e06bc2c2858303fa02dc05c802f019a151c01d817f119e25fc21984a3130613843f241fd8d7202dc05c8547007606042fd41af8b8e00bc06680c103fa06bc4bb41fd916a2ca44bf41af8076060c2e38457130d045e4b0895f114e115c48a409d9272227449b8457165224d201dc1fd005f00bc08b80b9016e0b7c01d88e10cce2f5201dc2df022e00bc5e28b4102ce02e405b8051013a00ec0bf8181030606bc5b5809f0b9a19cc2ef835d0cce24ec467820712c50d76463893312b6081e07582bd026900ee0b38387031e06342e3803b06ba2e6a01dc5c7070e06340c7809d05be045c0178bc51682059c02885830b0a1ae410388cf12c603ac15e87e9026a17844828b130cda053408d83cf071216b42eb88b5177625fc3eb803b161d081e35c85c7016e02e401782df070e063c0d7809d022e2f145a08167014a014404f85cd0ce6177c2fc82068d73171c5cd4387805e0e1c2e380b701720b7c2d581ae870f171c01782df16d6027408b8bc51682059c028809f0b56173433985f90bbe2d040b38387026624ec2fdc2bd12c50e1e0b380a51276081e482896316320af410d8135000e081204ec2df013a060c5df4127919a115c464409d85be00bc0b380b9016e2f6c0c7818d013a081c093866706bb258c15e88cf06ba2412093c18d031e0b7c08b802f178a2d040b388fb118e049c08d86b8840f2f144998667127506be0d7825512b6199c4b141af978a24c4499866717a5049e463893312b603ac5e0409d835e171c482802f178a0b7c49d8b4d022e2d040528051029a027409381290b0a2c4c58c88b5079e0e341c3821b047225fc3ed8207122e00ec2fd866d0b5906be5ed818f005e2f1448881af11232f4c4b141af97b6244408b802f178a2d040b38051013e172c2e686710ce617ac2fc89050252052c0c68b4d022e00bc5e28b4102ce160c0a681af023612b425c819a835f224438881ae973700bc5e2893a9223052c16f8b4d005e02e405b854b0cce23ec0a688a90e2224425b5c0b9016e160c2a38b1512de2dac5cd4bdb85be2efe2e3898708ae2c4e2c18b12962f160c4ad896115a2115c4ae461196fe115c49c42df8b8e16ac16f85c712c5169e5a08bcf026a03ac46741af917e224445d8b17035e169a16fc02f178a171c49d85c717aa045c0178bc516822efc0b3805117a6027c2e686730bf20af416f820504362f6a16fc5c717aa0af408b802f178a2d045df816700a22f4c04f85d10cc2184405b80b1035a2f145e982df03b92f6e5a68bd9814a02dc13c42df852e0b7a5ebc43711912f5608b88ec97a7095449d4bbf8b8e0d440178bc5022e059c1ec83d1166a23b449d85ab130e25fc59489630306063445a82bd120a233c0a6835d82360d725dac3a112692e9e5bc862e969b2d3405c80b70a8e25225cfc2d50aad0e3e12a82bd0012002c09a838f04112d3605c80b70a8e16ac4b1802f178a16ac4878b4d022e00bc5e28b4102ce01444828bcf0306261c58a809f0ba2198430882df03e62c3a5cdcad112e92d3605c80b70a8e16ac2c6819306092d1e08d8b46968b046c5dd4b3592e20f544bb4a9f8b96027a48acb2912b9243e5cc8251126100be05c80b70a8e00ba486c2bd0fc9042e2c183d707b22574568895a805f00bc0c5810b0bab24a412b896282171754017817f0316042c05b80ab0b0a24a44828963130e243449d8219036a07a448b490d822e23b403a816700a22c5404f85cd0ce617e42ef80b9014a02ac2c182bd0362081410d8b19025e04cc001845712ee2b441ce897107462d7c45a8b290b5225fa477cb4d12e9226e0da81e912291b2e0f48b348c1f23540f688da8bab00bc0bf80c9120900be0178bb4821700bc0c68bb4805f15942ac810b005e2f6c2ea82d70562045c0f6860f11a2237417c88da8c1f07a40f6829904ae) (q (ReplayFast.packedGroup 6 0x226c25b48ef8ce6189a2ddc5bb079a0f441e78bcb162516ee00f802f0b0616ec25b48bd80fe096405e439d81020e722ddc01f07da17541f680b500ea05cc028809f0b9a19cc2ef800d005e145415e813501d203ac08988ce803f007c2dd88a9979616ba2e5c58307a60f3c47745bb803e2f2c45d82f912ad042e07181aa803f007c085895b07d616ba085c3cd003e003403a805102e6042c2ea809f0b4f173433985f90bbe05cc03a8b130a2a0e3c2e686730c4e177c0b983cd015202bc0068075162614541c882bd07460e941d4813312d222d40a580490129042e0b983cd017602bc03a858507ce0fac4b5892104ae027c2e585cd0ce219cc2e085df0bf2189c0858391000a0e3c49985e1042a22a410d808a8217095c05480af00ea0e8c1d283a912ca22a42f08049126616ec04b401f82162f2c2d7810b179617541e8800d00ea049401780510b0605cc04f85cd0ce6177c45e80e3120a02041d0801f005202f412c81130b4d24162e7866d0c420f440d7830f12ed22f65e588bb87de16342c884ed001a160c2c28987120a145425f890c8217042c4b0891f02ea16bc1e8800d00ea01441f3895d061e080430f86210ce619b431385cf0722027c1d48253114e1784498410b87a22d142ea810b016a00bc599410b80ea05cc028809f0b9a19cc2ef80bb015e003409285a702162f0c21b88bb03d222f25a2c173017602d405783d100ea00bc0288585168a027c12a8257124e246421b8219117a009c0894b4587ce0f442e685cf0ce619b42ef862103fa06ba59ec0b5166703c408941fd82e6003403a8009061e04d415e81fc813b2e142d7400d801a160c017809d096d2cc62a3826b0bb122e6092858502d222e447c8b29854a0bb2593c58315520bd44af4b258b062c6604083a096232c4405e4b0f83da248204ec09d001a226e1f685ae813b003404e80c9019a032c587889b0b062f2c4bf8aa912092c3e2c188f51552250a4c1c8af0bc224da4b1c93b0bc222d244dc09d019a226c0064925918e2c4a095c58307ca0b5c2c68bcb025624565548304813b160c006802f16660272489c0810b060e84189801f073a163c12d85c3017a036455a409d801a00bc2c1809d079a12da333c2690ccd23f65bd819a813b027447e491184b6151a47ec583001a00bc383c4b707d20fb44b8462b815202ec13c409d801a027438389770bef0fb4463409d8c5617dc04e465d8cba19e447dc6870b3518ae006862b04b61c1c5c789768e0f1c1c12a807502e6014404f85cf0cda18840068201119118ae00685f70bf625da2fbc70704aa01d40b98051013e173433985f90b9619c431582bd001a232401785830bee0e2c10484b703620fb449448c9805e160c25b889b87be0fb44bf45f78b0617dc1f94707801a226c49d807f0e0e24a459e8515927601fc383892903d2145244dc3ed1136231e134854691370fb42fd838905bd1f6e3ed896b12660f3c2d4896c8fb70f541e889350b5225ca311c25104ae246a2fdc3ed1795178612c8bcc801b003459245c38102160c1ed80e70b860e822ecc91f03da24f22d7c5ab12c516b659e89288aaf00c4045411783da253c1778940801b003408b85570c21045e00685571726003408b855784be09a41aec947054307b44934117822e151a100c3cf00a20c3c1a941af80a20d4a08bc00d12ea25ec05783eb12de045c4b0810b127206bc1508b42835f161401782ed001a25d418783cf00a20d4c14b8975079e033403a80510c42188c33686610b9e176404f824d04a6251c49382f5054a240c5a28126822f00341f5896f061e02bc1e780cd00ea01440b9810b127209545ac410b8b0a1c1c100400d822e0034134825f049602ec056845702ea01d42c181af15a22ca41d08309070e042c02883d90b5e0d721c3c0cb018222821aec0510c420d4a16fc92b043f07b448c41af84d2097c04e412d843e155a08bc00d04d2097c12580bb015a115c2c1809d15a20e741d18117025724940f68942822f0d74085c92103da24fa04ec94103da248a006c547001a115c1f583e712d6027421b8126801b2e4c006403b8b0a01fc10c801d035d0036308803b04aa04b422b8175001a01d4028812712e603ac06683d3013e172c2e685cf0ce219cc336862b0bbe17e4310812f0a8e25cc1e980cd015e02a41f5896b0256045c102403b88ae160c01d810b01020f9c00f83a0825b2e4c09641af8b1e161403f8215043202f40da85e0825b016c006810b04aa18442a3807508ae25cc066817500a20f4c04f85cf0cda18842e686730bf2177c2e586710c56016c01780af01520fac4b5812b040a045c09780e9022504ae028800b06a5045e0a585910b1e086c08b8093013201241e0411792e60f4c45580851661042e22b803b040e0e1c5bf403b8b0a24d403f8707035d0036094812d001a00ec085826b0b5a2582085c8cd005e16142d6896105da0a5c5a3890305e2255201dc129025601d4028803b05be0fbc2fd824b04be09ac13281171262042c49e80c10062088435ccb5d010d170e00f80bc85bf00ec03a85910b06163c2e1808107ce0e741d083a306260f2c04185fb049609ac08b82df162d17ee30885c38076115c006812d025200bc2c2812712ba09ac1768297168e23f4178894e8077115c2c18585057a00ec00e8019003e02cc05a82191769) (ReplayFast.packedGroup 6 0x2e00585ab003d03b65b08946803f007c00580ed178a22442d7817300ea014404f85cd0ce617e42ef8bc50016081a076c01f00161a9200fc0091292002e005802f0b0a007c13582ed01da231c14f85a681db00240768203170903b649f83eb1709007e0058009001a01d402885830b0a007c0c88bc5118e243c1f683e707d61754434896b12b624cc04f82bd0b9a1fa433985230a4a177c2fc8627071e04d41c8800701de03b41d3812d04090646005801f005e160c10186db032207c448f419180ea0144005801f04a2027c2e686730bf2177c0c8800b003e080c2a38265043d080e1f58b0e803f002449f83eb0cce07c448d400b803e16ac005802f0b061b6c00f85af003e080c5e2889100ea014404f85cd0ce617e42ef80091292081e49d8191857a0642101c0090b5a007e0058b850012002c463801f02e62cc200fc00900ea014400f8b99013e173433985df0bf2045c0c882bd03da247a08bc07500a200245cc809f0b9a19cc2ef81fb001a00bc2c18585178e1b1409a80e901d6044c460401f8012045c00f8623049e247a00fc11700ea014404f821f040e007a08bc009127a24ac10382028017002c1008009022e2f1400585ab1292224403a8051013e173433985df0bf224ec0c882bd0b5d06460068075026a001c13982048017045c05d802f0b0a0fb400585d516522d0a005c3e707da045c5e280bb001200bc2c2800b05da0a7c15281910b8609341ae45c392aa17645eb435d928e10dc460419186a22e1c45f400b87ce002403a805103220f9c08b8bc5001201d4028893112560944005420182e616ba08bc0090b5a00241f6811702ea0d7208bc009040207ec08b8b8b04a6246a08bc5c307ce176408b89228bb301d402882df8c9e027a100c585017602bc004807505be08640da82010bb2093c48345d9817600242ec420187ce014404f85cf0cda188436581ed0402248a365c0bb0bb31b2c48d45c387ce00242ec8203801201d40288623001506465cc800b803e027a004c02f0016096c00483cd0322151c58a802f130e2d844b8419183220f3412d835107aa0f6410185c317962cd2101c58312f625cc48984b283230f342c183d1079e172c58984b30cce244c4b540098016096c0178203001205cc45c82f5164e1752004c0090406002c12d8bc500ba003401781910a8e16bc49d85830b0a1f9a0c8c90507c20fac4b6400980120644004800b005e096c2c282ed054a080c2d583e10c3e145621b88ca8013002c12d80090a8e16bc005825b040600242a3805d001a00bc2c185850a2a1f9e15e86c7017a039c4bf461f87da0f844bd40098406002c5e2800d00a2187c44880090b5d187e03a85830b0a0f9c1f0897312be21ac49b830f04aa0af404f87e90b9a148c29286730bbe17e431381350c3e04ca36dc4b70ba9080e10187e70db600bc2c184b7130d1f9e3f385af0406002c12d8bc500ba0034092802f0b06161445280e3017a2f3c36348a5893a22ea3f3c2030db7244400542dd87521b6a101c2dd05de080c2d585a787d62532101c2dd0b560b7417783ed12aa0b74005802f04b6161417682a507da0fbc17a858d0b2213b416b88b9178a003403a80510b06169c3f3809f10da080c251884a90db160c2c284a30fc91f9e1f382dd001600bc12d858505da0a945eb864f8b9e19b431082008b4f10dc45f42dd8c9e0b740b985d507d2256a16ec2dd0b5e002c5e282dd112201d4028809f0b4e193e005802f0fce05cc0b8864f11891f9e16e85af00162f1416e8891001301d4028809f0b9e19b431085cd0ce6177c0068515057a04d400481ae8c9f252c02e82a30c52009c08c42dd80162f14006807500a2160c2c283ed07ce0fac2ea82dd12b621a4499896b057a09543f4809f0a4614942e686730bbe17e43138133026a0e3c30fc391090a001c07780ed173e08122eac17302ea258216ec07500a2175404f82dd0c3e09544a5461f80162f1416e892e83fb0fbc2c8858d032612fc27681fc8bab0f9c00f42dd87ce0fb40058bc500ea014416e801f013e0be447c825511e10b761f7800b178a003403a80510b2216340c984ed003e027c0fe84bf12c2095449c41fd8b0616143f2884b04060b74498401f8b9e19b431085cd0ce6177c10081af03fa2572005c01f00160f340c8400b8016007c0c8c25d032116ee17782f511ed002e00585ab003d002e00f82ef07c2254400f82f507da16ec1f582ef001625322ddc17502d2240a005c01f05de247400f83e705de01d40058253129e0c3c10082ef001a01d430f86730c4e0e441d4892f0bc22292005c02f04ba1614176829700a2027c2e7866d0c4217d40d7800b03ad007e2dd88a9003e16ec4af83e10b5d16ee01785830b760f3425b864f079a2f2a2ddc5bb003e23222ddc5bb179624a400f85bb179617543f3835102e601d4028809f0b9a19cc31385f90bbe00342c1858512fe145458980e7057a06c41c783910d8e04cc10283a3010a052c10d809911691f9e2b085590a4200342c185850a2a0af43f345bb803e16ec2ea886c920b25c41ee897e90db24a40b9807500a2027c2e686730c4e17e42ef800d0b061614436897f0a2a0f6c4bb82bd03620e3c3f48133026a081444dc3910a46149424280ef01da2e7a2ddc01f005e0f841f5897b12da10dc59e88ca803f16ec00f802f0b06)))) (q (q (ReplayFast.packedGroup 6 0x242c18585096203b44374203857a160c55480090b1e161443e894708ae04bc121890b0f02088c59d88a0840300245d4887a82b7174404f41178016045c096815b07da2d4a0c8c38b0efd056e0ad803d807a2af20bdc03d00b22dca0adc5910b06163c2c28245078e056c15e813302f6250c4bd822108ae1e02099c58f048a160c2c288a11166115c099878082f7160c2c283a90efe1f5c1108457128d056e2c782450b0624ac44e8939126e115c1d4878d02672264097c041157904b600581278b1a0c1208bc62302e601d40048879110e21ec43e805501a60f3c15e81b1013e173433985f9040a086c110886f16760af42c1800d07da12da087c04115a5002e005810f176e0272087c5c7001500362c6859109da00242c18585096222344438875097e1f92005c585001601fc12c8219003a003404e80df021d01c607383df017900362c2800b00fe096410c800900e202a4006811710e50036005807107d602a42c2807f04b20864004800d022e2202038c2590a8d003603a800d1772002c03f82590b0a085410d85e1178607ec5aa87db00e22f2c054858500fe096408b821880e300240388884822f0074087c01500cd01c60048879110e21dc4378257006e0ea40638b5d0115002e005800d040223b2006c07111be17ec00640718bf61752005c071001623b408781170b5e25dc1a885650ab20ac409382bd0b0616143d684570e0e261a08bc009022e04ae5b28880822f043c00588ed0aca156403882b1057a045c093c9290532233a08bc5590ac214842c287b0821f24ec005c5650ab201c415880090b22163c12f8bb900161de446f88e310e6235445b88e700b2037c14c810f07d602f403d812d0255043e45b85fb11c210dc475400b80e2045c005805f06a20fac5b08bb904be15942ac82b10b22160c2c780ef01be02f403d83c7021e257458b895f05ba229a087c5830b0a0af435586c70d9a1b0c093838b0532248a005c5650ab20ac40058b410bf603bc087895b12c210dc462410f8bf62f2c5dc82bd021e056c093812f0265056e2c185850f5a0be4385810d118504be2c8858f0b0a049c22b892712de0a643d9838b086a1eac4c083c7078200f455c410f96aa16442c684ed025e049c087813392d610dc4ba412f8b0616143d6886d124e0a64466410f879a161422b8127124e240c30f80eb053203443d7809f0b9a173c339866d0bbe175c0978195021d03be2b28559056200242c1858510f221c444084b101dd045e5dc825f0aca156415880090b22160c2c7887b126224d448c88bf00b2037c14c811707d602f403d86bb0d6204b61e3838b0d59045e45f85fb170d01c6038809d01be02fe02d8b4a813b002444740078c4e17e42ef8457001221e4440886703620af41c78209000e04d444d813280e32cf45e5406392be034447c402f801221d40688886803f010c038400b80160954129891e8017045c4984007840a001c0d881351246115c493400980162e0c005801f005e161413382ed053e002446e401f82b6018c0058009005e15942ac858504ba0bb41778bad0559002e004802f0b06161404e800b003e02fc2c18081005e064205fc3e7118d007e00f800b0b060204017858500c60524014817b0741002e096815b0016231c00f80638012183a005c01f005e160c2c280af00c600241f6800d07c202fc1f583cd11b6238c47388e104a2002a0adc5830b0a01f40ad401f803e04b60178909025906462c28063025905ee2c280af0b06056e0178062825b0024476412b8b22160c2c7807d00f6020444983c705ba238a08bc2571231007e004802f0b06161400f809d813a237a00fc25f177202fc00f8546817f002401780c90182033447f88af02b6239a00fc00907da00341f583e7079a02bc00f8255177200bc2c18585017e045c03188e6822f002401785830b0a002c03188e2817f002401785830b0a018c470401f9772002401785830b0a007c5e288d9013b01f4031c0f3029100ee30e85b6803f2f2c05f825f001202bc1f383ed07d6018c00f803b001a095c04e40bf818203344c1409d879a002400588e70c3e16c428a401f801200bc2c1858511c2007c4994063801200bc2c1858511aa007c48c403b801200bc2c1858511c624d400fcb51029100360bb817b119a16c4475400b80a201e416f4009805e002405f80c901960334005800d070e23d44a1807b0b5609ac1f082f1162100360058009019216ea005c00d0b5e002c00480cb001a252400480c112c6003600683e117960024065802f019a00ec005893c801b002406680c10196250c4af898300170af4004800d0b061614031870a801300242d58009013a0f345c24009813a00242c1858d00162c5408b8915130d002e04e800b04d22da2005c00b0012160c2c6891502560a8400f412b813a007c0f68b5a81db08843c0400b813a002c017858312be03b44b68ad112e60f5c5b340ed813a0f34463800b07aa0f644b9812b12f5007e04e83cd118e002449e809d005e04b449f801f07ae03b2096c09d001600241ea83d9128204ac4a34117801625fa01dc9431256099401d409d83f200244a4811705ae002c004894307c2027208bc0091292002449e81730016250c2d481171255002e004802f00160f341e883cf0b96249400f8b6107a22c3a077c2bd05321eb200fc583169d) (ReplayFast.packedGroup 6 0x188612e82788c3f03cc0be81590281186e0638039075a022a30bc2790176100a037c37700dd185607886138316044a307c18f0969183607382788c170f7c25a450b805203d407b80550a1614442b6460581e2044a300c455096d17f602a837c8bf703c45e845f987f201aa18dc31b063215b22f8cb3b008a08f42f845f580ee095459745f182c617a617e85988aaf08f42ab45e784fa0a521b7c36f00d5178e1f480548bc3016c0c580bc8bbf00c41d685dd80ca176e5de80888bb30bec2cc45d784be09e22eac36d00d5174e02280928ba312542cc45cf85ca02f2038c25d031e01c22e5c18f0b95173608480f50529172e1358ac28b870eb404445bb87ba2b222d8c4c1033110061ee8400877b08fc2cc416381b6058c1de80948b5f181c16641b7836e074a2d6c46b165516a618880548b4f09fc167458d80822aea2c5c3dd00a9155e1df80968a4b0ce429d8add0a01148e0c58b768a43036c1dd809682eb05d423542af85be0e8426142a7854e157c1574515819a0fca258c58515a906be1e881ae894f01cc2ab406580a20192045c073011504c603a8130826b01d409a435380ae0d4a043c073010d0e4603c8390811301cc04444258ade1092211c56f084510862b78420883f15bc20f446f8cde190a236c66f0c090b7633c82dc88d719c454f44698ce21892233c6150c150f3630a85e8874f18542ed43a18cb2195a1cfc6590c990e6e32c863a873319642f3438f8cd2197a1c6c6850cb50e1e309863086c7184c30d43618cc217c21afc6730c2d0d76340858a85bf19fc2c542dd8cee162a166c6750b150b2e33e858a859319ec2c542b181d6014c59f42a580ba18a2151c07f15b50a8602f8aa6852f0394557427181020e6204dc07b0135025e03d809683bb01740ee425381020e6a127c081073d079602e81e483c301740f041df80ba077a0f1c05d03c5086603f8218842301fc108421380fe084a10ac07f0429087e03f8a9a842f01fc10b42098b0a0b2a103c58308d108162c1846a8407160c23641fd8b06119a08cc05b023101be02c806e812b01ec04a409380f6024a04cc07b0131044e02d811280d7016403541d78b0a0b320d8c585059103f603e80fc828701f40a1414180fa05020a3c07d028d06b62c1846e8323017c1af414980be0d820a2c317158904ce02e8a8c80130024446412b8012222208bc0091105045600488708223047c0cc40ef80b60452076c6690c01037e02d80f1022903762d28a92813f169454a40678a7e0f02031c18309a606aa02ac05f06c5002e33885dc800f001c02a858d060a002c02e80070b6201f42c185650ab21614031817d0292009c31482f90555018e00580ef0b1a0c0c005805d000e0acc3148015004e2c1c052806700160024442888f001221d40b68079178a04445dc80628017001c005805582fa0512017c00910fd002e00580090255002e0038b650015003602c8b4a801716c403e800910f2221443a887104ae05b414c888f00f20154004858504be2ee4443802f079e027c2e7866d0bea075c0d681b1043221ea003c007001623b40068269001221cc5c88bae801b002c4718007178a23b408888e1061e0f5446f88d904aa00244398b4100ba037c5dc88e7001a045c468400d80ae05b40688b5880170034003800b0012220406e80ec801b002c00680dd000e03b602e8b4a801b04cc15e800d00160274003858d0602064400a8bc501da035c03d800910fa01742c1858f0b0a09a40c881b310ee090c10e80930f02067456184b083230024088888304d201740ee82a3171e21c421b888c81db002443e88850b22160c2c78585048a21bc076822115521e0c3c083c7032104ce0058007178a01740048ba510f500360058007178a01742c780e3026607f4006820181c6096c13c41179646038c12d8bc50b1e045c0fec05d00822c22099c00905f221fa005c58d00160c12096c1b303a5049e05280a9096d03be00480ef1101002e00381270016001c12d8b8e80c7002443d802f110e220c12a83cf00ae0c3c5ac400b800e2f145a085d5001625744b084570b5e25841eb80091102037c47c8bc500ba2ee4088895f00c6256c0fe8057061e027c2e686730c4e0e441d289590086019a005c0070016049e077809c822f091c13c400b800e2f145dc80ef001504461f5866681df043c06f825b178a01742c78279001b2c8c123400b801221ec15e800c800f04b4003800b11aa236c0048873025e079c469403d80fe2a72003c00b000e04b448f893d001222040978baa800f002c003812d0012223c4a4812f1252079c48b40078b1e002c003807f04ca161410a8219036a092400e801501de2dcc2c2826500fe08640da803c81df00245b9887c807b00245be8878800f171c005862302e601d40048007110a248c49a805503620af4093803d126a250400488850b22160c2c78585048a22ac11080c50f0208142fc86730b9a027c2538975155225cc1e383d10efe25ac1d6877d06d2259a003c00b0b06045c0968aa90402080c099803d0b062aa4005862302e601d4004887901de12c4446805503620f5c00386730b9a183404f805b057a05cc03a8897052e044407481350bc619842fe8271040904ce15e800b0c4605cc03a85830b1e161412280ed0266088406287810d3e1e0c22b838d124e027c0d885d281db)) (q (ReplayFast.packedGroup 6 0x10dc08a48f5844a022a478c01b001e0422476c01b001e124c2478108913b11d444e451f89ea140a28dc51f0ab6146a475c16b14190f2e29f809107951ad624485988d230ae435a85a30d2215ea474c03500ca0c941af85b891cf15cc15b82de91c714f42cc48e183d207b447082f9147d1a462b88690919f15cc15a88ce80770c2c01d48e180b601644f889ab0236289a46fc05d00b601644da89f7023628aa46dc35f0645235608d8a2e8d6b02c405a84b500b60ae446a88db0d3a1ad246ec6670ca1236e05a80b300be01742b888d98a8e147a46bc649176523562b982de91a712342cc48d1947207c44d4467d8a7a073c33e8294919f017402d827d0559233627a851c9197061408948c980862c6a138c31304e1231e0df81dc917701341a4834d085a0e020d2c1a510d122262c285988b170dfc2c5838290f300fc0364869892613b23d8c52f09421ec42aa865d8cba149a3d8c4a10fae1ada383c47b0e0d1bae2cb86d582ca011404b46c989ea140235bc47309421162358c32f067a00b2357c6c90d62046405780ad01561bdc35b86d50b462acc17684b50dd6128c35746c98d62046405780ad01561b242b882ed0d7e0b6c2a38a748d93046416f82c30d67223c37946b182321b24367854b8ae20b7e2d1857a85870b0c35886ce8587046416f82c30b4a22ac35987b10afa02bc05680ab0ae2152c17682db14e91ec622388a08d77120c44846b385be02bc05680ab00fe1aa417685470f621bea161c6b105be09ec35986ed0df6226c37384730d5214cc0ff889b0dce0b441618129020a1a6a359c6b10d521bb416f86e30df611ec2b788ba8d63168c08c80ad01560284176827906011abe16d8a728d3b04345014697815e0284203439f815a008c0ee439b87e20aba16fc69d0d761acc16f86b111361abc44482d108f60e6a16fc2df0d2e04141cf477d90d213121cfc6b308e61a7444482d10d5e0e6e2b7839b0ef90b7e09486b308e6115434e888905a202bc055807d095e2ecc24f839f11d20b7a35dc6bf023221e4455869702521aec34e48798b46046405780ad0156020403e86b1090e081410182ed0aba15f443c8302918b1274461c66705991aee03f807d143a07fc35d48c184f20c1a45dc27b117522fe547859c8f630b6c3d848bb85b6070a1e3c499078d22e631a842082330ae408c488f80f601fc29e888e916f111421748ab80f601f445548b58c6a22ce23d877c915f02bc055808100fa12d410248ab8926069c0b248a987161162453c443113b103c210489b810201f4244889c9123103421f842082330464367889111361a6c09486e7114e122445048a78d9e0464448889b0d3604a437386bf010201f41028203093a102c20986e30d2a2296241810d087e18fe21c863f0841228601080110211226e149889b0d52228423884970932123424986e30dba1b9c376856f114a103c21084430d29229629c82d10735228635f889b0d5201ec03e8165034e041434a86ed0dc6110c03d807f089e04344e889f1044627ea44ec4130405226e03d807f00fa090412382f9112f165c0b248918526224444b80ad00460774050807b002201fc03e86951576226c4ea8a1713c628544c9822105de0bc408d8a0e913701fc03e86fb03fe26540f48a18912f1afc35482db014201ec008807f00fa1a5444b8245113314f4379489785de0be44f48abb1422046c4cc489382522882161c07f00fa0b0c46b85ae91230b6c35f488f839e091a341c6830b39070e16881c28b6716cc344488d847609e2444c5330d75221e20383c6910b00c40328bbd094d046601080ab0231220e05680a104f1198633082c891030e6c20f460784c206ec0ef41c38a6607fc1668607057d07060e081c30ad921fe3248653098921f60d981de90f712d4052840490f3134c25a487781ce1012117c04501b208bc04b487581c621ce0c180bc90e30f74201421184b208b40da821090df2c3422d486d80620ea4044486b88ae0e42434c3a105bd219e03f826301791fa613381dc877f0efc20247e789f61f962ba856c8fb7061407c81188faf0e7c346859a847b08f43d9c0d9012d1ec60ff8a648f5f0c0c0b085988f5b0b8414281b08f570974176477f8efe0c1a3c1c5890efa128c32ac6670c65190e2c484a30e0e195416b86428eff01c427846558b1210f432a477d881a10f42104707881a1c1a3bccba1098a1c2e1d0868c8e0f10f45d084210c6e1a2236dc48f085d1b2e07981408d8f15642cc46c5885e1ab62b385008d570b5c18146a588262bfa34fc413085d1a1615c813b04fe0d3e2588ac6868b0d1400b834e8d03168c2cc467f81b6025a33ec5690a0d0e6e1cd82de8cf716842cc4679894211cc262452b8276169a1c6c533059a0e3429543158ace140c280804f062a0d1a33bc53b0ce519d619f85068ce7121c2c1863a8ce316940d3830287330e6416f466f8ca6130a336c33b15b119a627c802c8ccf2a3c2cd445d89421172330c6370841197e27c84f70059196e1f784c28cb3104c0fe46578a5e14aa0d2c1a5033e02f2327c27f036119360da82128c87064c181463b8b4a1662318c49915c602f403d81648c53122c101462786220d9c56446258092025201dc03506a600ec0324623830a03e40a044638a7e0f2207ec46301f913be05480a70a8d13a6277859509d1) (q (ReplayFast.packedGroup 6 0xd3e342828d0272211c23a828d0272211c2d182b9069e04940ac86ab08221294437859e8a631a1c262c63511210ade0138994851b0adc2d1813905720d3c146812502760564256830305ae1314251859f11ae1a1a262c7c30e66128c34e428d8fb603bc013828d12c511be46e84c4884311ec239882e869f09fc15c834e881709a446342af88821c5a09cc139027609fc2588ac7055e25d4179890c85e310fc38d42af827209fc09d84b1158e0b3c486848d02760b9417982f111121bac0548921096a23e209cc40b02722174425827f0e7a0adc15c87cb052a12b425884a5021a1f6c501413988160abc4ba85a30df204e2157c40b055e21542508105108a20ac4b683f10e92110c45c866e855f041421088330a6220742b7873508860fc42d182b90946190c157442184fe04144b68421102e0fc415c8295158212c421d81251281108613f896d081e0ae414a8ac1096210ec092897b0841102e205846f109a09fc39885a3056e0ae43e0857b052a15c4258810d0a861f6c502446f8816192c23789750a7624ec2d1885288df102c298846f103e162c3cf446f820a14c42378793101e162e13983f10cc61542237c27f0b460ae414a84b102b20c0c22ec2d70e0d102e325845d081614ec49d885b0b4625d2205c45d020a206c2058825141e0e2c2c5440b820a206c2c2827f13a2040c23786df102226641c588390ae215b4205858b894a25ca237c40f04fe041440d85a305720a5456084b102b210ec181842105ae22fc319445d8c9611744ba85a30a7624ec19c8499020a1ec41c283c902f6140427b844f0b151176082845d1472117425084730f620e2c3958443117223ea22ec105056e168c13f82b9052a2b0425881590876049418182d708e612842cf86870d12192445c846f08ba0e2c3dc464b8ff2192c40647f98ff2192c40246638946198a51fc3db07391fe632587f90db204e23fcc64b0ff2201a51cc98110311fe64c087fc827309fc29d87f90272040c4e889990a02140c1998aa4942f285c2cf8a2f824a0b5c48648b9881e22e2325c1050b460ae42c0c44d0b01107e3258637083d1ee63dc87230822127c5704a2b87e2154214fc29f0361289e19e85048ccf157410146638cce198a510c593060d0abe23d82ae943b0f941294a19836a264a50ac4f50a0920b61d485509037206c416847d08e6203a416c81108ee20b24bdcaeb142d1fe650a84b10a051f9627a87e48f1b1fe423e87fe8a6325ec29885330f19285e2078bb0933313e427b8998942b15a427c8962942311ec23a884c941f2134207883a941b0f7c1c983c093f70f9425a488780f6020405080af110d27a6403843d10010a2e14581b093c711cc41a49d59592146a4e8c07d0046258a4dac75b05c204dc08982a692832ecc24f89409357016402f80a3016a10141be49a980fa01fc0eb4999851600b44cac13912c50a2e145828d0059071627c81c4932709641094987859a2ba422f439b88fa0e6a4c1c585051613e42b6498187161ec23cec52f0a6e1e724b7c52f12dd25fe4bf85310a661e424bfc7a90a7220aa4a1c9430b3525ee3ce853910390fae28e851907d62b224bbc53b127525d629d895e92e71f5c22c40d581aa0df24b7c5370f5125b623d8473106525ae2518afa92d311bc32549678aea13f42b64093808a0364049496592ca213423c877092cb11cc23f876c92c70b3c1048263042525864b0875f08fa1dc24b0c48508fe2092498c93104251d8e4b0847308f21d8a4b0c82d08fe1d823b4c4830ed124c627c89308ed311d423d876892bf16145514881881e220240dc475090211ec40d42b7850a1eb41708573056e0a8c154495d8946166a4adc481059519a62848503068219a24acc321084922062b788808243043431e83a702411d6e14282e104111d5e3ad89590eae11f43b1495988fe1214408475b890211ec241875a92ab1d9c242881892a30f6c273494f87b613b24a6c3db04a5252e21e885892930c5c1f18252928f0de4021838092871c2c26149418c9219ba49fc12502c924f609b816492770ce4364493995162bac459493781ca101a1ccc39902ad24d60868a048d6f103c35b493382fa0c12498c1b50a0d24ae19c8506871f195c1c7868b0b3924a60be80bc924f06ec1308218924b0dac28d48f596de16722fac1730be90446064811090f70f7c43d450b87d6142a01bc03711e9229e23a88a6877f036c1df45c3818e170a452c40d11491176239845c8bbf031c2ef4923959e12b245bc48f116d23e6246892287230f3c1c848cb831223e21e5c4990795155e0bf811281f303e446544a781b6155a08bc0c1094d04562d08ab2801302c402c805f022e160c05a8115096e002207ec18901f9058e0228162843f098410f43b7876e08dc4908097002a005c10980bb04a5248e09d82049243029c05482130056094a48fc3ed04ca02f248dc3e90c4d24661f884c2922f11142734915834e21a2489c1b303b908a654b822884b7096c0f1491183660782487c5690a39243613f82088eb311d424184810eb1242e2ba84f50a2d241e01f8ab6920b104c10346cb83121b2a2a2c3110b750e4618683a507210a8e0dd82a28a87150c05d8544920710fc220883a91ff02d40598546883f11d4207841e91f311940a148f786c2066a26fc4df09b6166208ac05b00b2) (ReplayFast.packedGroup 6 0x7dc4d843c5886e293a113c2cf030e06c20faca2503e2266a0eec1f703d62672076c1dd131e03b40ee898f134907760fa81f703d626ba076c1ef1341008629d8020815707fc011c08100f601fc03e808513b6275c1c581290d99008624a833f12d9006605580a103ba268c07686e7003206ac24688ae8033226c00c807b004a00840088023021212344b440ed93460f1434d869503ba1bb4050801100fe169c36784b30d520b0c50082b3020a071c37188a70c7203b437d8abb0a6607fc11381f9137512ce4d186b2878b11544d1869503ba1bb405780ab014201f40a58195035612cc2508a130252243a1cfc2b90a9507761cf80af004a077456485a100a90d462b788c283bb220435486fb11561a6c03f81dd0f5a1b3c16985a513720e7c1a880af015a151c1e288990b32123c24884870dc61b74373856f081a04a42c5488180fe07743d686cf0df622ac34d80af015a0084008807f00fa07fc2a38a1f02521b9c44d81088d7f14fc55141dd8d7e1bdc0ee86e711020b5c4d482db0d9d2206455869b015a02ac44085a705d9220603e89a90d9e046444941dd815e02b401184871102151c2ae856703ba146251ac55f0ad2145a4dcc52f0df5268e47386ae931f07c40fc81f714692636208845a910f14ec443833912d90e7e1cf86af11ce1bda1cfc6af073e2c3448546af8b4e1aba4c5c98d1346262c10e898e9347088411189a4921f169c36746ef8abe243a1cfc39f0ddd23660a68198873f1bcc4738571015e02b41cf88d88b4f01fc03e85a6931b26344d1822513712c3605780ad0a8d19a629d86689613157c14a4b078a76140257fc76708f61dc23b2c47f08f61d9257dc53d0c752bae16a847f05b92ba6087830695cb1cfc1f8872a95c704ec3ad4ae1834e13aa56fc3bb0c4926d606689b488c3099c58581bd83ba06f414a431d863a118458c4add81ea00b256dc2a9055a062c07d8112844f0b441134ad5808a026a569c53d039e147a562c53d0a05267e24a833f085d21d61f68874928f06244a340d38196033c069899e849b0144065824d02b51ad62c186b4851b0a342cf4ac3890e124c0a14abd808e19fa55cc41111512ace29d85088f7303cc3dc4aaf8e8e10fc4214aa784ca086251eca3d03ea07ac5244a3d947a07bc51b4a9f89ce03942754a9d8ade120c16e403380660192232c293060d0d260128348810f00c4043427187ca11941384a9b88aa050a549c2ed014e100a2a2c3650a890c3e18783d506a52a360188064951725c40cd4a73814a02e42014a6f810a1c12160c27b0581299645e864e8b6306345bb406f81c201ba130c0d10b6106ee0dd826103b929764898041014e2aea51ccb7701de0294009806a942f0f8c18b8054941f012c0964951895225440fe477d88fe1df2500c2b30bcd191e2c186468b6716cc2cf49cb83ae01fc4af853f15c917760be807d01ca2d2225ec3ab0bb9044625e816f022126264c481f113952416244890493f716cc5d0469189461a424e8c4a3150526f609d856b0411235650188d51385246623e8918935704a45d941978192065c4b8cb7b00c9245602f805906fa0ec44d547cb89461ba647f86e900be017428d46c986761b223b4c0910f951aae24686aa8ec7169448a46758ed21d8a062c53b0ce900de0628036839714f40e5469f89121a7a2abc0f10aad0f162c189710b562b4400343c3878a165c1e149b5806a0192385c4c30e16167a4ccc27704ea02f24cac04d15ae04224c3c04d068d21d612f887492f706a418249738492091c13a821892db01ec04083c8910301f40408202909b13dc19a85008ff711d444045138a2615b23c6c78d08f612043fd41cb89f2072c28146b7894a128c426441f883e1ada4b4c16501fe25a23f3c27d0fcd089e0ff822692d301f40164825904a20ec23e8818904b11ec240882491f7020447d4947831e08224a0c1450a3524ee12c82149213166448481648b8700e42e14217836a085a490c18716091a8e004816500fa1a8c0798b83009a001c47dc3130059093e12784f70626141a47cc26304311a8e01580270b062c1435180b9164a001a309c2ad0c260aa2477c26703bd23764fd820291af0b445cb48c7872a0f0245fc411081a20d2437c0ff1549212e188828281f70ab407d856c905f140c27b84f9102f03fc016428385020a0c0164521850e205a024c0490a41205e144802c9023073c12443c781220f1a402c4a3094a1cc2157c43d055d19ee249867a81eb03d407b856c8ff3060c25a47938f2629240f889bc8f971264231408d811a05923dcc41b040d1e4e0f7873d83f226c22e7c2e30b9d1cd6249863a8e2f0fa41c046f9900210fc39046638c9a193a22cc411071611dc252866312d2116236fc381128e2aea355c13b04051a1618881908cc71294331466f821a2802331c41115bd192e5378a5d03da271a31fc475081a043431f464585720c0a316c8ef0c5916862b885a1089615e21fdc3fb08ea11dc40c43fb906a120440f43f587f60fd405e458b88ee261a2bdc9670059117609d82088273041409c428d8c8a10e209cc139051a210442c845d10a2162c3a1445d851a04e442c845d10810ade13f82b70af5162e2c58633114d162e250847b151e2ba450b445d82761174486457b8f5a0acc15189b4869f1f141f9428d82720a341a78105106d))))) (q (q (q (ReplayFast.packedGroup 6 0x2600780b10012006c05982b9119e099c56384470b9a01643d586708037002415c801b001202d42238690816b2b04004401b803602ca051c2d309cd006e00d800f13ca028a059c6910011028e00485a30166165c247892880bf0c2c191405d881a198202dc53b01b9016600d800f021200762d28b6280131b6400e80090d4e1ba405a80b100b61a4c35e8441021a016437284af093e282c215844e80b3122424688f0803b02c435380b50566016c02e84b5054e0b5c00486e901460164349801d0946125c0d588d4803b1c1c370400980b6017c02e80590f260024259800f003a03b40e9823b0bd21a9c05a80b1096a1f2c46a869281db017c325833b0cfa1bc202fc64b0d4e017402c80ed0702002402f8059001e007417c85d9077e0df419d89eb0dd202d4058805d00b212d40ee4381816a028c02f805906fe0e0419b84048167002405980a30b32223418343bf816a02cc0518371077e245413c84630809192e37a86a7016a02c44f6844f096a1f2c32582f91505237e16b89ae8deb1a9c22786a70dd202d4058805913da12d44e882930d26237c47084a3138d1a9e35382b30b4a002402e80590de223b42cc86f50f251bc605980a304f21bc237ac05d00b22832353c6a70d791bc602e80590f251a9e353869281db0a4c07646a78166028c02e805b00b2043437a86f115a609e4353827313e607c44c84a0d847612ca4f5c23b03a527960d381088d231a4437449c982de06624d7c27f08b924a6004801b001e19ec0844917891e245a325c05d00b2192a046c1a30119147616882d30e99102e2b4855f0aca15ac28e840b1469240e1318a0c8d8b02ec176459586722c1a2bcc33b089215e42c985950d891f162ad855d089219b23d8c07d12510d2e1a583470a76147a2d5c04100d914862b7884081170f3c1d483f30f8a022a28bc903135d143e42c88630f62214220dc41b083200b2020c9c914ba0acc02042458a8e145a020c0411576029c5c0824514ba010455d80a710fa15d405081b300b2143c1ab8521055616ac546424594ba010455d80a710fa15d44858a35025a0aac52e817b021e04bc1708244939303c45db8112848b0c1c2c98927048923ae05489c882e323ac0b4817113d523ae47589e4952f087c58e82a8923f01fc48f417580ea05d2546c059007e2b724aac955090612043af4a338826106c0844a2d890e12a41024a27900e110439045198abe15a428c43498f4a14cc431401180220d2212bca330a9e28b212ac25704aa291a506c55f0aca15ac10c41c18ad2157c2b2856b0382249c553851882830504101462d82d218b2435c03510d51b8e23b8ab8849b05ac371407780ee09324a8c48712a11a8e2c286a285e3169417849b381822a3232cc4890cb126b60af89ac8c7f05644d940db81b62b7a144c43f0c7d03ee14480fa918f122c463496789162832143c28712cd248624688889007128c401440186ca100246cc04b15e918b606188d887af08e458f439187ae0e9425f83910c5a1452043c221010d219e07989208c9b061c433426584ca19321e0c4910a760fe419c83c084cf168c51341e384ce078a366c3850d991c2e251870a946304e429f895e941304345044383870616a41c049cd88921a924e4c0a50969269e0c189a68bef13d446685f70a2d19862b786608eff1694249877f0ce11ffe2498ae680cf051403344098b3a10242a844e78ade2722178c49315c106de2c18413009606da0f2ca9f0806139a099c1e5026606c2157ca31140a046c4e2422b85aa02142428a970455089615782f10ffd0876112821d139906fe15582ad04ce06fa551c25d04f202943d54a3b945227d408d89b083cb099c0f24a2785720a542af857c944b111c5674a1385b61e1247fc8ff09de284a50fc16b0331284e0c785cb00fa0594455848d171119162d1864494230ce455949f985aa0b4c3c2484b80be212a4f6c9030d2505060a08147031207f2112c083043a27b411289f893df0c6c56449e3802a009c08440d781ae02624edc5a5111121ae0888b7b114d1f9e1eb886a8af709f43f3857a936f197c0e789a0828703cc0a149b381e605f40a149ad81ae0256022809490ff207c29c879e88b711cc250887f08b5234609d822f02c907de013801303a501b6020806c83eb197c28241dd83ba07d40fb84bf11a107de51d81f1135907760ee81f703d626dc25f89b293af13d451349cf80962802100c27d05660c04181820105512726241866090e71e8c1f8879087cb02041f2887293770fe455a49b9894621224d7c73f087a1cba4d3cacb0969269605b81de873322541cc49a38a7e100a4d0c53d0a0d22e623a88b8933b07fc13d82db05a20afa4cdcaff090611fc41d498f9422278c41d43c78a7e0f1a4b4c6b70b35243e2b4855b05510dbe01f836e915f100c45784070a7e18ea0dfc1bf03bd010e0218aba915f100c24884068a27039c45742539632094c24582068a1b143428948af84be2e32453c0c9023e019244cc38707e50d4e032800506a508660e0821884a305b4128846a85430c6c1504893814e02a42a4431d87ca0c7200fc369003d01ae1b4806a910b08e40244881852a1bb602581088dc703245b8421d8dc6088c10e89ce8dc7272411089ee8d9b12641e046b390ba110c422458b81822212259c4b303e207ac4d344b3946e) (ReplayFast.packedGroup 6 0x18f615c861796120b7a228c2a50fd20c12055c6d70da21b04350869901561b4a111ca3713b2088c52341ed94da07b44e2406d80da1144423880c88a301b438f84508bc32c045858300874f169427884eb074e29cc1ef8a930609174605380b7035514661ff8697121d0d6e28c86ef06b6151a05dc0bb04be27522d8c22d143115c60e98279005602a427789d4855b15d415482e904fa15d4156431b863606e44f744fd93d22004321880689f70e9c2708306897b03240cd41198566169c08c43a781ce185a0f9c4a510a107a61dc85d082470ae4091843b1581048e2d182b90cd207a4091418f8f562a1a091c2b90a96150c2d182b9024619141808acb134e038c0a48a87035629f40bf84371409048e15c89570b46048c06f818f140a2b1c17282e308561a041d38acb03e608ec18343a7896a0e9a0c7c2b901be28140c786451596269c1d3418f831e1b141d3ca8702920b9e21b8a7c83e702a456588c083d3111c4234191940209f417485e082470ae4500827d0ae60b9c174887d0559028e27d84fd10e901b63c185a500da10ec37c8af704ce0ae406f857d0ae2150c025810900520644502843514f901b63c1806d08a21d5440087210d7614bc31e83a701460acc2d887b7021a048c4f1829313e207a40f989f7054a27f2051c8010eaa1034228866f097a03cc051875b0fa519be39080df0cde1eda2d8c5a516ee148c2d88a39016e029405c81a1060a13a409588af04f101b615c88e70a960b7c2a1855f052a01b448889c503e229623c1c78305660ae411287551002201c39087b7032a048435d4783844a14bc4db87551002201c3c184e6936f089422685a30cd126860ff87988907120c23a876c8d8b02ec5b6418f831e1b1430740e581ca101249ac29500962ada3dac33b05262852321c40d0c86198238fc2b90e3e152c473854301be24d43da488f92221e4a334c57d0ae219a2423c2b9158120de1838aa30605108641b842108ea211a3c7c4810f1d1f5623e87d4867b073c447867d052a0cbc19e8282933f0b3c1138142921f208c1df85d88b97172c4d0490386761aaa463c53b0666231a476c33f0d3d23464cc81c9001d192e1e583c70392192a334c5431509077e447853d020619a2062c0c50042077a355c101020e1aaa426c88f0a7a21340e5887484a3030412847ff890e243a043c0c1010d176641185d88d4716943ff45918b221a8a411c4f710450b1616289028d4f173c3534881891a234225ec27d1101094601c84bc819f033c12846ab911e1aaa318c63113311f2619688b68f7b1ef423d87c890ef10ec2788516906f108441b432d865a21d21bec87706fa04be0978ae88a37069c24980f302c90e7627a8a3f073a01041f3851a8f67006419d88b70ab6040420a83be847308e43d9466d8cda13dc43a48e196ee148c0bf830283a307444eb46ad8a761ab2454c4a311d9208625289b8881f103c45448139026238441040d5942e035200bc029002e04224ccc29502060a0a487c1a1121d1bb637682948edf02dc109876e8ddb07dc376476f85ca193a3b2c7650ede20da1a0c3410cd10d0e1a183350059264609384ec92f70cd4425c28110e9191e29d86468817212c20547878a5e14dc3c34663816e0b94331491f834e04e2478c1cf0a11208e1998b068d271a4c4bd481589ee105456c45f7902a208c24088388a3f28542fb83710a3e165c2c98a1509e2247c27645f78a3e165c2c98a1509e213ac1b285f6902314f4408455b803214140efc4f711e106fe2ad85690ac2159c0df80f1022602dc0c581de9253029c05d840480830104282491f923617da43bc87715de101248ac5e909d9243e25584ec91f723ec42680190a02159c2b0855b0d79077e27c81df121d16ae1b485ab119923ee00c85090a060d0c32f46ad867e1ab44cf48f189f221d240ac47b08fa20523bec19505aa1df2476c4a5108d2386240883691b3155c1534141828203cc10145e1941e0ab630282ac808301041be42eb85520ab417585e0919f03e44864875820e21d245ec4b5111b062410141a9870206a405e414781e6051a115c539045521d6080802c89cf1034273486f890e13c427584ab0701204e23e847b102520be20d857a902f03c4156476f8eca120c3b7480385aa2a723e5c0f302111ec608284508517173c14547ab894a200a37ac09109320592160c10d04f60b6c160829a8b6704344fd42c18c0616cc304849d0dea0b023bfc10d094a16ca37ac12512091bc62d28ba28dd30b6c2ce46b1834e22ac35882f08dcb1b941d483a513b91b9653b83ad13bd1b8608d816b032f00d40cb41a9835213c204cc0d901310026004891e8db300243d8441b8012106a35ec00911b11936004864c8d6300243bf41f5801207d2355c009136d0f9600483e4834b00240d2457b801215ea289c0090a25197e004865e8d4f0024532428b80120a2a349c0091331177600485dc8d23002443a4669801220ba325c00911f518c6004886e8b9f00242e7428380120a0a1fac00907e9176600486688b9700243584497801222f2231c0090c61105e00485ca80e3002403843bf80122a9205ec00901790e060048a90805b002401642478012105a0eec3d307e503b629f8680816b14fc048824681670fbc24e8762816326f435540598a762ad200dc33115f9003e0048103102d)) (q (ReplayFast.packedGroup 6 0x13ee139822a89f31ca4211875c868f09ac182408b818e022a151c445068d0a160d384930da9028e14282e10f5a0a8c05144f7831a2412241c33b14290a2e107828a853f181c14f445393260bbc0d84447890e081a211c44112d5102e16d868287ff214443186e3104d0fd639b838b0e550fae41388510716218a1d3c47d08f61e2a11ccb2105ba15bc2a9884504ea14a2023c04704710d6e1ad876d08ee1d7a1adc48508f2207a196c89b065a1a7a1a3c38109e10d0e4a5884086830a540e48874866b14bc43143338ee611fc42c4331881a108a18dc53700b90c5638b838285030a0443142ff9082110c42c42e9808a0422051c0a304110b1623d87ec854f12043ef421392c6084c0a142278e0611fc39f4213816e084c11342a5890a021411441418f7228740a0423d820e08f2140c7f303fe1e9213ac84513421f8a133c58311a50916241883508f21d9a120c6a903fe1b3a11ec2470f910866251885a84031f6c291820883eb128c42e41e18f520b543bb41cb8e161e8a095c44f095a04aa0dfc8d905fd064646e820682571adc54141198e8e210c221885a81771c1c39640b5826e02ae172890c811f0b442d788d6809f14744fc8752804b0a3c32f856c802b10b44ca401190f2004400a804f020a113445580ff121e004400a8025009e0ae4082844d0206023c07f8671003a097445580ab0ae60ba41fa864b032102ae0088015004a013c15c8105089a023c338801d04ba0f5c0088015004a013c2d182b9020a113400e80df093219c412e88ab034e05940c383f509da23fc2a582af0e39023e15c8671003a09744558a0113322b1c01588f9016a17fc0478278809f009447380110206009400a804f057219c400e825d0926069c2d180bb047205940c3890904760bb409d84fb015502ee15c8671003a069c56382950aca19ec11e85ff112d013e0088015020a1132012c0110f6200564238011037e005424c80250d62202419988870c6100961498011002a126401286b101fe202444385d8804b00440df80150232202429d8340802b06fc00881cb020a1be456b812b002a013c27f8347062a009405d857b101502ee00881bf0396041400a86f9025613fc39a8ad701de0ffc0fa4015802206fc0e581df140200540d3849305e21a8c1ef804914e602ea00ac721002206fc0828ad7140203bc37c83ff0029072e0828344837f0044082880903960acc35881bf0a022c1c2c9878d03c106fe27a81be83c320240e58a01039e004408282b30d621e1c27e41cb9012004408286f903961ac433e80df03c218c401488230a3207d600a8720839720240088119052614140e0c4f909ee003a00ac7b7002a282205dc16505e2124c0d384b702760e9a04dc15f079101b61ee8406802b1ff41f88806802321e40088293017601b400882b303820a0415c88090852009c077801503960cfc27c85030136163c2b687b70aee1c843aa87fd0f12043404289890a1a274a0e0c1c10175079638a83f10e350706036801102320ae40808343101102ee0088119057201b405d8101101206e608381f481770a4c00840ab932209e2008c8790021028e07c82a6802302ac500806d0022078414a80bb12f6028c24785650c760a0443a83310a8102ee05180ab00da0a542b586db088e15a428288088157004403680ab017607840e0806d0cde028a05dc0ab00da040405d833500320efa05dc06d014602ac21685a515ee2022055c06d0146004408080ab0db6105405d81e1077e06e20f0c5a7058506e636d855d0b4a15f440440bb8b4a1b6c2ae84150ace158c34f848f052204040838adb040206cc17481b9096e079402d81d2815702ac03681e10146109c22380110b4a02ec14885e110120734405801101461694036880900b213d4280858f0ada086428882410c22097c135830084830c7c43a88830f2508664a08a810dca1ff20f0c06d0146109c22382910d32202c27a87e50b1e1402055c0110156028a091c4a50e6d02ee3888b9c8157169427083070606097430640a380da028c14a801114022b1c16180ab085a25ec13388088157028c162826700da0a542b5842f0b2e15a4283880881470b140368123144e04ac0518011017620240e686ad066a02aa05dc669020e0a440e681e1102a02ea0f0c1bf15b215741238adb015a21f205dc6af10e9028e03682c50022028c34b81cd066a0cfc055c8751136169c05540a381460b14008806d020e040414880bb039a13d42808ad90b1e091205dc06d020e04b43c940a3802201b444180a3009e02ec0e0c1cd066a21d205dc1d3025a00ac05d8570814701b4008888301460b1455f8107101207341238ad880230c6c5008295050200440f084b280230c6c14a82810aca2b1c50080110b4a2a540e08219060e26b412042198ad2157c13a82a506b60faa008c06d0636041c14a82190b2e14f429f82c50ad62804217801108150b162298123824601b210cc2950502157c2b2856b158e25cc3508243058a08642e882fe8d430a54140807b10ea280413a82a506b50c6e036831b039e19be5128808863719bc0e7806d0cd2114c18d88e70476223a18dc4530636156416f4669908e202218dc66908a509162ae8415048e0c6c0dc80ad04891a6622388088d2f2afc404466f839e152c404466988561a0208eca55023a27d2321cb75119d) (q (ReplayFast.packedGroup 6 0x68a08bc3ad0b8a045c01b821b041d068e39e8a48833700fc08f418b87a629643488a568227093c0898149801a26c208fc24f1575044e0c98061023e28ec52a80f10346295c14c818b01de044c07c82ad0172286c2d48a1702922934528836b08ae0e44529418b853201840c9811f14aa068c52b8a3b07b20a8c0cd82a9126a10b452680350316292c50d807502de0324028890d052a0afc3888bd90422276410d8255029a1ae215fc0610f250aa60c580f1020a19c4153c0ef089e15cc154419b80c2064c0cd42a380c2064c07c8a3a853301840c98a3b04fa037a138c16f097e0f4c47b807684cb0eb41a785c2849f13bc52c41198982047c47e88a6819f047c028816d019e046211ec3cf14a1054e50d827114a105464d985b906be00c41d685df0c36017c0a881530635083e1108a37148e099452c42018aae27d20efc14d143506fe2c580370436088451b8265148d068e2fd8a3a8337181451d413f943603e44fa41198bd6032c260819a81af0f4406683f30c5e2d5c5bc8352814302844128011013225dc10040a181420ae42a585f6814311c408c85830d0214ec15c82ab014211c408c85830d0214ec3de827b08e204642c186810a76068a050c1190b06035c050821b08e2077c340813f027214ec0df413f81ae028410d8139027d077e050821b01ae04e40ef41a381ae028410d8139037e083c0ff85a304320b5c1818301034624ec2eb8a628433162447a82be841f215c23d883e8233206c08c853b08410466238898f0b460ae436382de81db168c29240a181ae083c08c80a101da08020dfc2c50fc104660df80ed81da0e7c08c40ed841e03b406b80a10841083e1d384711036160c41285a311c6204a100c84108f621620efc7e308f61fc20dfc79908f61e8a09fc13f054e1f6209fc47b0fa904ce0c6860a82331e8423d879681af1d943ab853b08e2266c33a85830d0102be2b081cf1589028606b8081014202bc45583c70ed20ce420340d78a7a073c0e085070672004204cc09901ae14f443040d790c2035c3fa801101320cf4481811905e60bec486881101e60574174411981ae1fd404c81cf0e8e2194008890310862224238813f0eea04cc42986470ce620a442d811907e21324329863512b21422099c1bf0132035c3fa827f039e00444818865027e278c09987750a861d1c10088430f9e161422a899f03f606dc42d80dd1052093c1c58a5b140e0a641c741b7832a154a09fc0d70fea1614490895f0e6a104442940d78132218409f853d01ae1dd42b682d3037e1f3c205852f10c904fe2b7884d1085035e04c81df10c102660db885b041e20a43d382190eea021409f80110e8e09cc0ca8861067608f406b8bd90132042c44a423d89f6071c2ad420f90c204fc19f853b020223ea09fc2190eea06dc42d847f0f4e0b540df87cf0dee210c2b7853705962bac2da8687041e20a4430840b0b3616743fa84a105ae214c486813f121d083e1398537145506de3d381bf0f9e06dc3fa827b05b61d1c14d86030c12267443241b7837e15dc00882190dee09fc1078295009612c433180f302860424519823d130606da107c7a710ca14cc0df87cf0e8e0434321827f0022169410c877505aa1bdc2a1827313fe139c17782f917b2114c421864f041e0a8a10cc7a7037e1f3c10c82f105a21fd41e0810504fe20a43a388650a8609cc55780df021a11644ff8a0510a60bbc22e42f18f4e08641e08829020a210c240856f0a72119c46282f088cf1e9c10c83c11052041442184810a7210ec02e42198f4e06fc3e7886502721fd416d899d08ce1a3c10c859e8adb11fc23c885b0ce6214a0dfca01056606fc432856d0fea181c3d381ff0a86298a303c1cf10c106fe2b681b5924e0acc50081b50b6223e40df456d85c21eb41598a010c0e16c40df441190b6260441443c190c216944ba853b0ce61fd4432885305a214cc008810507f2210c557856f07810ad6220841085570ad42b980110a9615b415542e7950e0b9c50244c9832a11fc264463b8bda2ce407581310c271154256461197b224ca2a9c4430aa517fe4ce82db11e917864df81f114951766509877a8b5f112c00842158272085225bc947096d035e47980d7113d165e4ae88b50d0d14c623d853112b916462b7895a8af714ec49545798e0a07fc389423f957a08fc266457180a2015c4e044f78aba13da287c543095a1adc54343d9949e0f6452b418f895a150c0c7424184821bea020cb9300810fae1f5850e813b150c04e456d88922be2076c583091603b22a9c67915e222721e0c40d094a11d43fd8aa106421b32151c48f054503564bb83f9078214ec19c80d51569107e251894287970f2c1e38321070a107a155c27d0aa60aac0e485e68ad322cc57884228aa709f42a9827d0bce040c07f812d0c25154e4f182ab855623bc40b861285570aac15489a50c0913de2b3856b15b5064607c84f7032112a624384a9129e28b222dc4a311850e9e1d3878f0f29064624481908823104422d419188260642294c583105d14760d385a50ce608ec23244f1812214fc00885a5152a069c2c889ba863b0fe42488337122e111445b84f1063a2cec1e14519841602f20efc1cf03bd14462d287fe8037105400d450d8f8a15e2282c5a512290e6e29a839a8a07028434944e7887e139a27ec86702c9) (ReplayFast.packedGroup 6 0x294c004815d143605a413085ef0bda2de459c88a7000604c422a8acd0345026e0008a5514a6002412784bb07a6026c0a580eb13ea02fc4d880cd01ee28a408885ef0be62de41c389b300660fcc4ec8a370746044e023879281ef0804075c00101d310cc52a409b800229540058a4d009a017c55b809a80ff017c00487cb03be1c02039c3610979002e0008a5514a60024127800b14ae12ec1e98073145210cc4fa80bf136226d443585bf02960e1c02e851480e7002c52b800114aa294c04d824f02fe02fc039400b801628a45d4824f001628a40c18a5300e726c409f81aa80170c84000806d049e002c4fa818d017e0dec1f484b48017002c028c19b1361002e0b58a53000229540688035023100164d8800916ae2de40328005035d0006529824f00a205240008a4d1452034400489b50b7e0e1c03f805d0016295c25f81dc8017002c0b9405d849e0e8c1d6809513b1002e0b58a4d001601cc02e89d880e700244da85b90cd610ec0a8814d149e286c1f481890969017602f88a1002e293421d80a1049e011404a87cb05060e8c50d829500e6053c388805d0a9a2922005c009136a16e41af85b7001600d402f824f0dfa1c042ef89d9008a025408487cb074603a450d8131032e24e203fc009000229340308a290296177c4ec815d143605a40894001945201b402f837500fe00044fa80f109660a4430a82a6800301b41b38a4f07a20dd42b889b101a200240b580eb0b7a26cc03289d900021e4c259815b04960f5a075c14b06c2093203fc06d06ce293c1e883750ae2013451480d100be093c08487cb01d203dc0788a1b02e227d403a843714ae12b422a807f165a04c40a689d90c4a0ed4314407f936200242de815b049626cc4ec879307ae12ca028ca5300da017c1278051149a01341ba8367149e03ac0318ab700fe295a075c01914a626c406680090296057c4ec8031136616e4335808910da0e8c52883130c6222ea028c051175226c2028c009049e014406689b50b6e2cdc005813f00c606ac52b816702fe05f40c083d313ea286c0558a4b01d60ac40ba82d90e1a127c09a413f8012052c0af813e832f0c34192413f8bbe2762089c009032e26c2036c06d00be089452a406d889a017e008806d14aa017c5298009022604fc19d81e506d207a41ac8739098212ec51487f914ad07a652a8383062a02e452b8605013507960368a550347293c0bbc431086a295c0b9c5fb13e904fe52a8a530012293434f837909aa29441d28727098212ec5148a5703060fa4257411380da1a94089406d80be294c20e824f085a293403683a3029201ce0048035136a16e41af832880db10b4526805f14a61074004806d027e293c1858173033626c401a8073136905ce2168a4d049e0eb44ec89ad008a0254514814b02ba286c0b98abb136105ce0b48009032d04fe224842d149a04fc1d2894914a104fe004872a80db017c0368a5280e7236c2dc406d8012079202fc07300be1a7c089405f80be109c215811300da196202fc05f01df093c0774113801212b408940ef87b61012039c05f049e1004527842d14aa10c452b83df080901b6446860a80bf2474036805f01de293c0f48afd0d3e15742be8073159a1adc52b40ef80be29540778133886204cc52b40ef80be2954065c43513e9026e21989f480bf0e8c20e8009123a01bc21689b1149a00d404d80ef149e017c1b185bf136601944ec80cb0be22922077c36b07ba24da04dca4d00de26c409f8a2880db0e8c127809b145205cc52a80ef066e05dc0368a4e82ef093c2188aad14ad03be48e8afd0d3e03dc27b80ef00e727d452a843300e505ce20e806f085a26c4526813f819204fc01a800900ca16e41af805f0646293c18485ba827f00d4004836b00ca293c2dc835f00bd026e2c9849501360cdc4b6855713ea04fc1bb836b1362293c21b8a5703f229643488a48827f00243528aa90227201452b409b892a002404d83af14a20a5c21481fd14ae18fc50d84570e31026e2c9893707b6026c5654009822628a40b989b1027e002452981131452093c27081770356018c0bf8a5713ea00441b583c482ef05cc4d881f9149200640048a53022628a40ce851314b105ce089811d975228a2039c4ad14ad01a60af8a28801300240bd8009022628a40af87930e2212ca004c073149a05cc00480b900d226c408e8627022628a4004818314ae293c0b9807f886e27d2034c073008729341278042801305cc4fa8073149a044c514800914aa04744d8806906d2014e21a8a4e8013044c5148073149a01fc1f782f5085a013448e800909ba134c33885050212173427f823b03ed002603f811314520bf40b989f5049e01cc52682f51496014c4ec80c7123a06ac0a581590f5e286c075800914ae0f4c2fa8a4704b208c410a4009818e093c48d8a4f07a217d4523800914b105ce0898557145104fe2ab811c80ff093c0398a4d00861e4a039c9d9075a0c841f781131452066c0d1807305ea01fa039c1131452062c4d88051075a031c03982f51496084410d861b0b9219ac1c38515097204fc08581671792095411684b2827f044c51482fd0436186c2e08a4b0316247409f825504621eba09fca4b018e01cc235817702e604fa108c24f041f09e412f8a5880ff292c03e807f010226a450d8a4707860af436141a38336)))) (q (q (ReplayFast.packedGroup 6 0x276401884b9011500561278001000a24741ee836b1346137a009c24f0002000c48e85d3012a14fc00984df14a5004e000824f0006025424885d3000a0fbc0098445085a019a009c001049e000c04a84910ba600344d8891d002a293400983d314ae13445584015802a0114002831106ce0d2c34240158002093c00180950922174c29f800d1362002448e87110466010c1de8a49148e137c52b84e301a6294c1388a28800b093c000800d136212e40048a4f000a005452983d100262934216803b0746035a021c4cb09a20ef201dc013149a03340018001097200241278625130e276418989b314a216fc1d48898802b001401d8a4d0006036c4ec842d009a00042678a5709c228a426d8009002a1f2c08483af14361ee4528814d08ae1bfa01dc00109c228a42678a5702de093c00689b1019212e40048035151500de03985bc800b293c1278001001a26c4004800514a613841b884cf145229341ec803a800b00042228003002e093c00689b109720f440668013149a0134002862f07e6153c1d18a49069a296412f801f867a09e2009c003000212e4004805d136a2e9c28a4003800212e4004814b00062764022815f02ba28a450d81690026293400f8a5301a206642f78b79136a047c4d8401f8026293400189d902be28a40ae8a1b02d200040a584b90012007c4d88035019225c40cc401f80062764022824f0baa000c4ec80450002093c52785f900de295400189d9008a000448e801f094e13342188a56803f24742188a57047e28f2009c00313b2057c514815d143605a40a58001049e004c1dd8053003e0dcc4d8401f8972002406481990bde0d845bc801f006628da00fc049077624744428233047e292452383d900ed004e00189d902be28a40ae8a1b02d201d40a580010972002452980d1033217bc2f98b79070e007c527805707a216b400989b10066009c1378a37008e2922009c01f149e093c464801314a9007e1278037003e26c201bc00313b2057c514815d143605a400084b90012052c52980d1033217cc1c385ef16f201840198a370226009e1d183b5047a0fca001c001029612e40018a4d004e26c401b8a290086294c0608009136603ac2de8a5706c22722021c043143600dc51480271362000c5268001123a015452a842d06e2137c1dc834509fe12ca02ac07d0182052c25c8009049e26cc2dc85bd0cd60d840cc811102da295c52583df0c9a01c452380871491014e1b28870808700dc0418001092624fa01bc1a70001009e0018042802710d405f89f48007000c06080c3023a26c2001c14b000212e4127800314aa009c4fa801300de0dbc5298a4f07a20992009c14b097200244d885df14a613845148013143d009e0018a550002052c25c8009049e03c45e88a57017e26c42ef8a5309c228a40b78199002717bc5bc89b28007000421d86b080030024127806d0002000c52680530026052c01383a30766276401c8037136201bc1b680bf00f2295201bc9b30182176a013c00101de014a009c0530002093c00983b30129004e127814913b2000402983db00aa00dc0798a1b0026009c00489b30b7219ac0608003149a00e4000805307b6093c202805f07460ec4524858b0112088410d814d148e074c51485d11261017e0798a1b001226cc2dc866b0182000c52680390002014c1ed824f080a0e8c2c58089043605345ec81ab14510156030805f00d100de4ec8009136616e4335824f146e10141d1858b006e086c1118a4917b2125a029c05f049e014c07880bf00aa01a603f810880ab000c526824f00a602fc4d8803514a200240a5805513b226cc06083ab0bb50156029805514aa2944000806d06d6293c1ea824f017e26c40018a4d0012057c514803b819200ea02ac003149a093c02980bf136200d402a89d90136229c034800a813701544ec824f00a602fc4d88003149a294418685b70b7a11a41b0809b031a05fc0c28a571452286c08887e702960e8c04a409b80aa276402f80530136093c0008053017e000c21d806d06fe0f7402a89d9136229340a5815f145221ac25a8a568137011455b4055849e014c05f800313622934528830d001203041d588e880a727d4528805500a6295203fc04b09650156000806d06d6293c03789b10006293421b8a5707be01540a586e10ff228a202ac00100da0dac527806f001616dc30e830e80a727d4000806d00be10cc21a8a57149e0f7c1b680530876005c28b8abf00a9014e4d8843b14a2000c526800100be00240a5825113b2058c0ae85171246199c2bf400b936200244d9879309661c444ec4003800201b41b8836514aa293c065806d00020d94527837102662952000ca530002295400184c11452155c4fa800114aa014c5298003000229542608a290136002c52b40038006155c4fa809b14ae000c0008a55086a293c005c3e90ff1000e0058a4d00022954036824f00060da405f80798196293a001ca531452026c52b800b149a01340008a551362000c03c807f13b101e60688009049e01ec04a83a3076a294403c83cf07e618bc5bc8033146e1c4452c8a49082e033c52540039362294c514809b14ae002c526800114aa00240a580eb13b2057450d816904c2000c31d89f481d703440048031136616e42de866b06c20224436862d0746054a001c14b1362026c52b800114aa) (q (ReplayFast.packedGroup 6 0x2e3a18099006a1cac03a87050a720044019800b09061cbc02c87488017004403a870504e600cc01a872b0a721a540e381cd00161cbc2b7848100e61d22005c1d10016091c3364035802201ec3a140338e86004403e807901322b4c3828273006a199434385510b3a166c1f78ae505ae12743d9864f0ec61cbc0fd8703006625542b782d5045100d6008809915a61c14139807d0e5601e401a868b0b6a154457287b30e5e15bc24082dd05aa1c0c038806c806b2c843a4807d00f216742cd82d7093a193c0fd8657006a0e144d786590e06200c397407d802201ee4bb809880f314bc3a4407791720f2c329865a80eb2b4c04c4059890215bc02c87050af209cc16882290b220e342da882c80e3071c3828743020a1cbc34a81c10e9209cc29b827f0272124c008857b0e561204038845d0a560b5c0fd859d08120e3c34381a70b4a0fbc1d2863510ee1092036c72b020a1cbc240856f0e921c14139853900e601b403840738e0a01642bc82d1153101c63a4872b0e6e048c021406d84fe16940d3813b0a5612c4254888107122902035ca3f129a106422340698b5e211a033c1550bca263201ac749006a195a032c1bb04b6090a030c1e304b60c0201dc0f30c3e056401d405f839e0a5202ec2d300ba0e8c29a83f108fe128c25c895d11861a2c34685b507421544263805f130a25e41f0840501c207e4445405f829621ec475897d07da12d40c488e5029a0254456405d80c2017402f8065005901861cf806080bb018402f82d308fe128c02e839f066a1484461405d80be01744ae868d0742108c3a1405d80d20172030c061013201740338069939a0042030c05f05a611fc251883d00c2217a033c05f00ce194c211874080cf017c32489ab109d019632489ab10a1017e02e801100be122c2ca84f30ace25dc2a183390a760b4c23f84a309722574343868d0742108c3a2852f0cba0b741c2898512ce000a030c52f06a1017e25c84ad00ba00444bb805f0a861434169847f094625744c28687151e0b34324852f1356165c419405f80ba00442cb895d0d1a0e8421186870c9226ac39b872f001623b202ec05d0021006e0ca801a80bb257434683a108461cac4ae868d0742165c21187230296143427c405980b200fc251805d00b200fc2cd86870c6a004400588b30e110176423871280b31c4c00885a10e1d015e0e4824880ab0acc051404992ee0122029c477081d01162d2804480a316940d4402980520502026c0ad05150126568839c808f0a7414f4045814a140a021c7d70dc5005616d8014807f1fc41cf87ee806f0ce402c400b820a11240058742805b1a1c4ae400b888a112439f800b0e6e0cec11387030d5612b4382853705aa09cc016868712d100b624f864905ba2ecc4a2809317b2042c458814d1201002e22484450e7e002c01b86508017112422282270e7e10ec01f804b0d2a0734080802d09462464261800b0e5500fe19d8449142a026201bca8f12b900d61fa874880671cac537870280630b9418240278172029405b81830db2094a00dc441094611ba00ac1ff0432070a009c20b05c6075a005c3ef118d002641d839f107100162c98a210c420c0a001c8bd095900060008003000a00545268027149e004c4fa80f10012294c02e800b120e26c401882e913b1002e34f855709d206345814009804e293c00a80050006000448e80090036123c217855d0ad60a84005401b802627d400a8a4d000a29540018907136200cc0218a288013009c52783dd00122b240138a4f002a0014001800106321b6c00b40098b720d7c0138a4f002a29340018001049e0db41fc89b1012a00d44ec800906120c5c52883ab064900260138a4f00320db400989f501e22474004856b0abe1af42594009804e293c127800300020fe404a89d9003216f41b083dd002627d425c80090aae28a43168a1b0c46006c3ed85e30aea0baa00dc01313ea00040788185158600142ab85a509d5004e00d80270026293a00dc037143600fc0288a29002a29340028a550006000425c8009049e00cc2de83610c5a276403d80450ba60254084801b10960d0201fc015149a000c000824f123a011c52b84d909ae294c02e8ba9136200c401f89d8808f00140744043802a293400180010012093c48e89b51366294c4ec84e5007f174c54a8094806f00540028003006e18fc30f869f007500de0218a5702f2001452a8027149e00545268001097200241278a2909d200fc4d88037006500fe01f85d4808700540028003000203f436586db007704240258ac6806700d44534015802a293c013c00502ee295200ac015004e26c200ac0150a8a294a00ac01513b2004c000803107460ea4528808107c6135452c83ef049e153c524825f0a2202f2018c009136616fc1c385bd06c216e433580c10006000425c83f307a60f3c52b8a5914a2232c04081bf14362924316818b14510056001800901b6294c01389b1019a00543178b79006628dc3888792804f0134127806a802b000c06d8a53049e025400084b9019a009a009c91d0a162962002c011002a093c00689b10026276401880c1000a00241b5836700ca294c5268b79022e083c524401580262764002824f001a26c4004821b002a294c01d83670b160eb4526403b807629440a2800480770054529821b049e000400689b10026) (ReplayFast.packedGroup 6 0x139c42040458f4a09cc29b877305aa209c56a8085054a227c45182ef17b2050c486402b8f4a14dc3b982d50016005442c8333032a01cc02f8ad5104e02141f8839902ae2b2c07283cd115a0d7200ac6f3002a007620985a5090e00443e48107088a254400e886f0342014200ec02b014e013200ac0110016003c3b98841066a00543d282d509cd00560058673001e1dcc00a8193003a1f3435d843f024100763d682351401005633985a5002a1f3417087ad04620c1200ac4870b4a1bcc00787730d76229413f8633093a2a3c276859d07ee0ff416b80610089003e00e80050f9a069c2d2800f020a2104005810d087e103400a87f3027602ac29589af004212a4131876308c612744138439090213143204015820a148400287cd0f4a09ec00a8862803b003c03b8858801f003c0298859104e11f4082800b05fe0192007c5830de6024435f853f0022007403882fb00ae003a00ec01100e22342002c0530b4a124c00289db0e6a1b1c14082b30aca2a5c4974005803a2b8c14081a7056628044e781b5000a04b4012889314c500760d384930566028c00e80050ce2036427e4053834e124c3a180530ce6147450087cd01021fcc036c27b0dd21a24236806c810304ec295823702c9014e0f9810509e2210400b8863104e1f5c02940778e860414039c0730ee615a4420407380e61fcc1a4884108f614843d282d108b501ce25c813880cb02044134013897228c424c86f300ca024400b80770276004c04686f5017a0bdc1c980b080cb12e40508841036e01943b9405f80be1124423405f80e6041402f800a80e701cc2c9853f063901ce19b88b70ac60372019c0330015017e001803390b21dcc199801a804b09f415982ac802f0044039803311ce143400b80ed108e112c019884708760284041805f0a62009420f405f8066211c21d80a101061f041cf80330572017a041c7310e4a02061f8841e80f3112c423405f8066168c256810d1042017a039c033108e112c25688a90e6600cc15582b90f86037c34e404784f60052019c85100ea00ca01cc1cf038203fc29e827f158e004456985cb041a07140238038806702043cf80330fd621540ff82d100f221fc40f827300e60fec11c838d045219944164081802e15bc08288348067005c15b8081002e04e424987c70106247c2d28033004222fc43b8869021a12741464083820a005a040c27f002e0b5c09c80170de206c412c85a50dce18ac30684b7034901fe39a813880f3004403d885080ef067449e405f91c2280a00bc05f002e0e7c427405f90a2005e00b884d002e073c02f8a110021017e03c805f00ed01e62978535103901de00b81cf0c7a20d202fc01700ee017c2b782c90c6e14f403c88f0802f017c00880170f3e1db4001853704e6091441a856f059218dc04c8977103e08ac0e38a1500f30c8419840178022017c286801712ee03543ce80a100f215bc418407985ba1a1c4ae8848802f004428682b9073e168c473863d05be045401381cd0ab2157c24d859909fe084c00b8837159603942fe40778eb2203c242876080bf017c42882b9001a01da02fc05f00f2073c03f82d30c7a1db203fc63d0fd501e603c874b05a61e0203cc2d105aa1d4203bc39f00ed017e03c8ad300f2026413f805e80f301dc03c82d5073e1e7a03cc39f0ed901de3cd82d50ed501ce001801080cb110c0324071891a14fc048839506560f22036c2db053501962508076808b06c4022851880c7097c1a340618b9e04f4104405f8572017a02cc0af15f501061598018805f20ac3c881ff0fb900662f384f5005e14042c780190aea0184020835700b101060ed84f50082242a030c4f5005e14042c785e7003215d407d88cd06ae0efa017c5750bce16ac017832f003213d402cc0f5077d01262518473056a28bc3bc40399222019201ac913037900c605d873a804f168c097863c801b168c013830704ee00342a588e7004e168c183825b000207c42a189c4804f239c2a585a3175201843c985a30a96211c16f85590c2e08ec2f484dd004e160435a818e804f168c16f884704ee2ea430b823b0ab217a426e803111ce152c17a80610aba211c22484dd0002168c3d78017007606ac01381ad104207c44e14031895a099c031402580120fc44074023816e0b9409b803102ca272c11781d6804322ac0d385a5002202d41fe83f70b9e1a9c182400392060414001889b0b4e0084354869b0dce1b74120802280070cec0808003082a0162001c33b116e000c35b8003093a0cec45b848903fa06440128395072e0c5c01a829300721b242c9837c8073150c17340358676156a012c101020e0092001c101020e01240018025877e0a0c012829480070cec0808049020e197c0dc833b116e0644244800b020a240c1498039006a0c7c1aa8002806b0cec45b88eb020a269c1cb860f006a12d201cc3090d3e10ec24488b7083a24140fe895314f20e5418b897f15aa29ec4f08039064e18642e2862f00da29fc43983d1018e0eb42e1877d07e501b649483770bba2352024c33b020e197c0248059877e06e2024c33b116e12b40828965120600ac0248059018a25fc2a1850f130a0a3c109804f1185012619d835700920c7a02cc33b116e0a4c287402585660044209889b0b061ed42bb81070202009201ac645001616340c885c7055d))) (q (ReplayFast.packedGroup 6 0x1c2e880150892278c31e8aed001a000a003c00700320142003c0030b460b5c1818011108e112401d800b000e003c02c80198006002c003800f0b460b5c180825f094a2a1a003c0030b460b5c181830101c609e400182d7000e00642af82de8033000c2d182d706020c0c14a823b02c21a0200ac0030b460b5c180830301c6007c008401391ce000a005c069000500264238002800b003c1f240038056000c00882b3000a006404c4005800609f41598023000a1bb2001c003001201b400540098046000c15d800b000a013c01b874f09ce1efa002c029000a0022007c0b715e50016008807b0009002600480030576008c009844f0a2e005400d800f042e087c49d8a4514be079c538401b8a2e113c00182bb004600f4135854304be09a4012801b10e607fc1398a6080370aec5338a8903fe176200ac0090046113c001801300220854007854309de151c1ac86de801f145c2278023001e29a40ff88728027008c1f78929042a2e4c007c2bb0026008c2278517150a29a415981ff0bb2072a004c0030576004401185a51156124c0d3800b002a0ff41fc800f009203e41c080630052002424e84eb00de0abc159804d00ba040c33f851a802b1d8c24e80290013002c009800900060aec0098023006e1e6413a85ff05a21efc46182b3036a24b2004c6551121000e0098023006e0024001878504e6005401f801b0016224431c86330b6a2a3c2a880b30b35006e0018023001200dc3a9804f0039005602a80088007008c00a800300421d3400d800a8043000c0088015001215bc0098037013200144bb802d15d61d7c1f8804480070054011802f0042000a017c01500121dc40058023006e139c2b482d50f4500263f180290046004400a8099000a25dc40c80430ece002c001801b0011004e05080330142169400981a7002200542c38023007200a402d8041090215043c8802f008e015c3dd405b805200440098015007202842d281a70b0e008c3cc8275008e00143df805794020acc0da84650032298c3158aaa80ab14c40054033800a004402d803312ee05ec04e40398fc612043ee40378a5e00a2019c3f9006d008e03a8004804309fc4f189630ede015200ac039056e040c01c805f006604e402b8593002a069c0108b770016000c3b18023015218ac1f6800f012e2aec37882c708ca08744c5811b04ad017e2c2803900fd015e052819f026e1baa019c5930065008e13f89470c01005601c80570b4a00a40198791002a1a8c21d8039056e1dec02b800b08b2000a00ac0390d52015c24985a5004600541718381002100561f7803900ae169401987910052161439a852d034e0c1413680e70dd6049402985510cca1924590801480af04e401cc039000901560798a9a809b169402684ed00aa000c161801107fa0fdc1c083f900c6026403081d908a1015602685a503420154276801107f201240358058800709fc008804d13b6000c002805f034e014c0b282cf09620edc02b855d0a3e026202fc27f002202644f181d10f96258a001c01100be01344ed801100061502030c4ed09d62494201405d88aa2c1200bc207002d0166102801680af080c00b40558956005a029c13b002d01462468016809b121c00b401b88fe006a01cc5a70071008e0ce8022801f003c1424041883a0102001c50d000501260c38610808b10f420f4043894a010a020c0a108ea19cc00b401d89ce002a009c04500a21214020835b0092226c04c85890026002c3dd82c1003a0132028c04506b6026402480410b12002c009874f058201443a940138826160c008828700250146022804906b6226c00e8040809b1f742428752808b0114024c00512aa01040228677048901064b08045014100a600280750f5200a43fb82d1002201043bb800b000a000c422807d12fe139a020c00500fa00440058005000621142b7804110ba1ea401487f705a21acc41581f5073501060028105108a16944b780410d4610ec2068049090211d44158647002d01064b78105108a15bc00887a900521fdc1fc83fd10560a142408125011e026402087d080931ea401487f705a21982014c00504fe0044014885d0b0a1ea4001805b108a25bc415856f04e601243bb81e109f60a940e381fb01320b3c4eb87ca809300a442e80110006211402a87d10b4a247c249802100161d8c43b810d093a1034144828d11be005a019c975000900a60148845005700440018004805312e409c87770ad2002a00ac38b08be15542934013888a0cb2007c00f09260162007c01100f2001600780130fe607cc00a87cd0566273c00580290ee600140828343025500a600b814b08f20b4c09481471446019c09385fb1576279c08d8996802b004c3f9827b05b6003c00b877f0015003e00a87cd00261fcc13d82db001e21642d98742801f19cc296874300261fcc007877305a60b0402640158132273c50082b304fa003c3b9858300261bcc00a8487055a06cc507841b0a52027c014401580261fcc02e8858802700540f980170026002c0158139020a001442082890f990056009800f0055004e00a8013001e00ca009c01500921dcc1f5800b10b204140094049802a01243a140158b0a005404f81f30fae0ffa024c01710b206542208048808b017c008402b8f4a14dc3b982d504fe002c008802b133e07ec022805f009b) (q (ReplayFast.packedGroup 3 0x20da002c0030b4604bc00080110012148c224800712260014005827f0096003c17a85b1059e1f2c0298613094a2354018400f8006168c09787928003001c0028035002a0002003c00f04ba001c230800104d607b200ac1d503d607bc2f08a43021e29aa007c003000a168c180825f14e9001e0138002800b000c00582d70b460c0c18080e3000e001400784a5002a097c54340158006002c1cf85a305ae0c0c003830101c6001400784a5150e0f9c2a4400f8006003c2d1805105ae0c0c0ac80170aba0b7a007c0030b460b5c181830100162b2c1cf8007142e004c4708aab05cd001e0018011108e168c16b83030016) (ReplayFast.packedGroup 0 0x182b90026000c31e8003073e000c00380010b4600141768181001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21435 : (runProg 6 (evenMask 217) (s21435,get4 s21435 0) p21435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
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
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h43 h52 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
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
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21435 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5670 u36 36) u60 60),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1034,(R Z7253 u28 28),Z1034,Z1034⟩,Z2078,Z3531⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5996,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z7762 u28 28) u55 55),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u62 Z2365 62),Z3879⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z6337,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u96 (R Z1654 u94 94) 96),(R (R Z2607 u116 116) u122 122),(R Z4744 u76 76)⟩,⟨⟨(R u71 Z739 71),Z6692,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1869 u116 116),(R (R Z3123 u116 116) u122 122),Z5227⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5732 u50 50),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R Z7353 u28 28),Z1079,Z1079⟩,(R Z2159 u10 10),Z3645⟩,⟨⟨(R u71 Z318 71),Z6060,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1373,(R u63 Z2404 63),(R Z4208 u36 36)⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z6424,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,Z1712,Z2665,(R (R (R Z4847 u36 36) u60 60) u76 76)⟩,⟨⟨(R u96 Z794 96),Z6793,(R u96 Z794 96),(R u96 Z794 96)⟩,(R Z1923 u117 117),(R u126 Z3302 126),(R Z5293 u51 51)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5777 u50 50) u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),(R Z7521 u55 55),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u43 Z2249 43),Z3718⟩,⟨⟨(R u7 Z335 7),Z6192,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1470 u61 61),Z2472,(R Z4376 u36 36)⟩,⟨⟨Z646,Z6512,Z646,Z646⟩,Z1757,(R (R Z2821 u117 117) u120 120),(R (R (R Z4889 u50 50) u51 51) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z6841 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1971,Z3372,Z5481⟩⟩,⟨⟨⟨Z141,(R (R (R Z5855 u50 50) u51 51) u60 60),Z141,Z141⟩,⟨(R u71 Z1167 71),Z7639,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2332,Z3823⟩,⟨⟨(R u71 Z367 71),Z6268,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u96 Z1580 96),Z2498,(R Z4582 u60 60)⟩,⟨⟨(R u74 Z691 74),Z6592,(R u74 Z691 74),(R u74 Z691 74)⟩,(R Z1816 u107 107),(R u121 Z2958 121),Z5013⟩,⟨⟨(R Z967 u84 84),(R Z6998 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u71 Z2013 71),Z3445,(R Z5545 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5696 u36 36) u50 50) u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,Z7283,Z1049,Z1049⟩,(R Z2082 u120 120),Z3591⟩,⟨⟨Z269,Z6016,Z269,Z269⟩,⟨(R u121 Z1277 121),Z7787,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2380 126),Z3883⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z6356,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,Z1659,(R (R Z2612 u116 116) u122 122),(R Z4816 u76 76)⟩,⟨⟨(R u71 Z746 71),Z6714,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1874,(R u62 Z3193 62),(R (R Z5256 u36 36) u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5745 u51 51) u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,(R Z7413 u28 28),Z1100,Z1100⟩,(R u74 Z2171 74),Z3666⟩,⟨⟨(R u71 Z322 71),Z6076,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1389,Z2429,(R Z4248 u60 60)⟩,⟨⟨Z609,(R Z6448 u55 55),Z609,Z609⟩,(R (R Z1738 u36 36) u50 50),(R (R Z2741 u55 55) u61 61),(R (R Z4853 u50 50) u76 76)⟩,⟨⟨(R u96 Z804 96),Z6801,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1928,Z3318,(R (R Z5308 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5818 u51 51),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),(R Z7578 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2282,Z3735⟩,⟨⟨(R u7 Z339 7),Z6212,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1495 u94 94),(R Z2480 u64 64),(R Z4404 u51 51)⟩,⟨⟨Z651,(R Z6532 u55 55),Z651,Z651⟩,Z1761,(R (R Z2876 u120 120) u127 127),(R (R (R Z4899 u60 60) u76 76) u117 117)⟩,⟨⟨(R u90 Z895 90),Z6903,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1975,Z3380,(R Z5488 u50 50)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5926,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1174 71),(R Z7684 u55 55),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2344,Z3830⟩,⟨⟨Z387,Z6281,Z387,Z387⟩,(R u96 Z1585 96),Z2502,(R Z4654 u51 51)⟩,⟨⟨(R u7 Z707 7),(R Z6628 u55 55),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1848,(R u121 Z2962 121),Z5029⟩,⟨⟨(R u20 Z973 20),Z7179,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u71 Z2021 71),Z3458,(R Z5562 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,Z7298,Z1070,Z1070⟩,(R u57 (R u43 Z2095 43) 57),Z3610⟩,⟨⟨Z293,Z6036,Z293,Z293⟩,(R u90 (R u74 Z1322 74) 90),(R u126 Z2388 126),(R (R Z4030 u51 51) u76 76)⟩,⟨⟨(R Z540 u76 76),Z6376,(R Z540 u76 76),(R Z540 u76 76)⟩,(R u65 Z1689 65),Z2656,(R (R Z4822 u76 76) u117 117)⟩,⟨⟨Z754,Z6753,Z754,Z754⟩,Z1893,(R u126 Z3198 126),(R Z5266 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5763 u51 51),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1106,(R (R Z7452 u28 28) u55 55),Z1106,Z1106⟩,(R u43 Z2194 43),Z3696⟩,⟨⟨(R u71 Z327 71),Z6089,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1393,(R (R Z2450 u107 107) u127 127),Z4340⟩,⟨⟨Z621,Z6460,Z621,Z621⟩,Z1743,(R u62 Z2780 62),(R Z4876 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z6808 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1953,Z3324,(R Z5426 u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5826 u50 50) u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z7591 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2292 u76 76) u107 107),Z3758⟩,⟨⟨(R u7 Z343 7),Z6236,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u62 Z1509 62),Z2486,(R Z4472 u36 36)⟩,⟨⟨Z666,(R Z6552 u28 28),Z666,Z666⟩,Z1765,(R (R u56 (R Z2902 u55 55) 56) u64 64),Z4971⟩,⟨⟨(R u90 Z910 90),Z6913,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u7 Z1984 7),Z3386,(R (R Z5504 u60 60) u117 117)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5964,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z1194 20),(R Z7729 u55 55),(R u20 Z1194 20),(R u20 Z1194 20)⟩,Z2348,Z3866⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z6304,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u96 Z1638 96),Z2506,(R (R Z4686 u50 50) u60 60)⟩,⟨⟨(R u7 Z716 7),(R Z6652 u55 55),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1855,(R u121 Z3046 121),(R Z5040 u60 60)⟩,⟨⟨(R u52 (R u20 Z980 20) 52),Z7211,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,(R u56 Z2044 56),Z3472,(R Z5570 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5715 u60 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1075 u117 117),Z7320,(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u121 Z2126 121),Z3635⟩,⟨⟨Z297,Z6048,Z297,Z297⟩,Z1358,(R u126 Z2394 126),(R Z4076 u36 36)⟩,⟨⟨(R Z545 u107 107),Z6404,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u65 Z1700 65),(R Z2661 u116 116),(R (R Z4841 u36 36) u76 76)⟩,⟨⟨Z780,Z6770,Z780,Z780⟩,Z1919,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z5275 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5769 u51 51),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z7496,Z1114,Z1114⟩,(R (R u43 Z2212 43) u59 59),Z3712⟩,⟨⟨(R u71 Z331 71),Z6176,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u96 (R u90 Z1433 90) 96),Z2454,(R Z4354 u117 117)⟩,⟨⟨Z631,Z6484,Z631,Z631⟩,Z1750,(R u62 Z2792 62),(R (R Z4883 u50 50) u76 76)⟩,⟨⟨(R u65 Z847 65),Z6818,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1962,Z3352,Z5454⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5841 u50 50) u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z7596 u28 28) u55 55),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2316 u61 61),Z3763⟩,⟨⟨(R u71 Z363 71),Z6248,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1564,Z2490,(R (R Z4506 u36 36) u60 60)⟩,⟨⟨(R u74 Z679 74),Z6572,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1797,(R u121 Z2954 121),Z5004⟩,⟨⟨Z956,(R Z6961 u28 28),Z956,Z956⟩,(R u7 Z1995 7),Z3427,Z5535⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5980,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7745 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u62 Z2358 62),Z3875⟩,⟨⟨(R u65 Z424 65),Z6316,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u96 Z1649 96),(R u121 Z2542 121),(R (R Z4714 u60 60) u117 117)⟩,⟨⟨(R u7 Z723 7),Z6677,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1865 u116 116),(R (R Z3118 u116 116) u122 122),(R Z5218 u117 117)⟩,⟨⟨(R u52 (R u20 Z989 20) 52),Z7227,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,Z2067,Z3519,(R Z5653 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5680 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,(R Z7254 u28 28),Z1038,Z1038⟩,(R Z2079 u120 120),Z3574⟩,⟨⟨Z247,Z6004,Z247,Z247⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z7763 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u62 Z2367 62),Z3880⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z6340,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u96 (R Z1655 u94 94) 96),(R (R Z2608 u116 116) u122 122),(R (R Z4749 u60 60) u76 76)⟩,⟨⟨(R u71 Z740 71),(R Z6700 u55 55),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1870 u116 116),(R u126 (R u121 Z3156 121) 126),(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5733 u51 51),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R Z7359 u28 28),Z1082,Z1082⟩,(R Z2161 u10 10),Z3647⟩,⟨⟨(R u71 Z319 71),(R Z6061 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1375,(R u63 (R u43 Z2407 43) 63),Z4221⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z6428,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,(R Z1734 u36 36),Z2729,(R Z4849 u76 76)⟩,⟨⟨(R u96 Z798 96),Z6794,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1924,(R u126 (R u96 Z3303 96) 126),(R Z5296 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5781 u51 51) u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u94 94),(R Z7522 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2255,Z3719⟩,⟨⟨(R u7 Z336 7),(R Z6196 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1472 u61 61),(R Z2475 u64 64),Z4380⟩,⟨⟨Z647,Z6516,Z647,Z647⟩,Z1758,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z4892 u50 50) u60 60) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z6845 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1972,Z3373,(R Z5482 u50 50)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z5858 u50 50) u60 60) u117 117),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1169 71),(R (R Z7651 u28 28) u55 55),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2334,Z3826⟩,⟨⟨(R u71 Z368 71),Z6272,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 Z1581 96),Z2499,(R Z4584 u60 60)⟩,⟨⟨(R u74 Z696 74),(R Z6600 u55 55),(R u74 Z696 74),(R u74 Z696 74)⟩,(R Z1817 u107 107),(R u121 Z2959 121),Z5014⟩,⟨⟨(R Z968 u84 84),Z7174,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u71 Z2016 71),Z3446,(R Z5549 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5700 u36 36) u51 51) u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1051,Z7287,Z1051,Z1051⟩,Z2083,Z3596⟩,⟨⟨Z270,Z6017,Z270,Z270⟩,(R u121 Z1279 121),(R u126 Z2382 126),Z3884⟩,⟨⟨Z493,Z6360,Z493,Z493⟩,(R u1 Z1663 1),Z2651,(R Z4818 u76 76)⟩,⟨⟨(R u71 Z748 71),Z6717,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1879,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5258⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5748 u60 60) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1102,Z7419,Z1102,Z1102⟩,(R u74 Z2175 74),Z3689⟩,⟨⟨(R u71 Z324 71),Z6080,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1390,Z2431,Z4316⟩,⟨⟨Z615,Z6452,Z615,Z615⟩,Z1739,(R (R Z2743 u55 55) u61 61),(R (R Z4857 u60 60) u76 76)⟩,⟨⟨(R Z806 u76 76),Z6802,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1931,Z3320,Z5420⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5819 u117 117),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1129,(R Z7588 u28 28),Z1129,Z1129⟩,Z2285,Z3737⟩,⟨⟨(R u7 Z340 7),Z6216,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1496 u94 94),Z2481,(R Z4406 u117 117)⟩,⟨⟨Z652,(R Z6536 u28 28),Z652,Z652⟩,Z1762,(R (R Z2877 u117 117) u127 127),Z4929⟩,⟨⟨Z897,Z6904,Z897,Z897⟩,Z1976,Z3382,(R Z5490 u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5934,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),(R Z7688 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2345,Z3833⟩,⟨⟨(R u1 Z398 1),Z6284,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1590,Z2503,(R Z4656 u51 51)⟩,⟨⟨(R u7 Z710 7),Z6632,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1849,(R u121 Z2963 121),(R Z5031 u51 51)⟩,⟨⟨(R u52 (R u20 Z974 20) 52),Z7189,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,(R u71 Z2022 71),Z3469,(R Z5564 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5711 u50 50),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),Z7304,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u121 Z2115 121),Z3613⟩,⟨⟨Z294,Z6040,Z294,Z294⟩,(R u90 (R u74 Z1328 74) 90),(R u126 Z2390 126),(R (R Z4042 u60 60) u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6380,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R u65 Z1692 65),Z2657,(R (R Z4824 u60 60) u76 76)⟩,⟨⟨Z758,Z6765,Z758,Z758⟩,Z1899,(R u126 Z3201 126),Z5269⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5764 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R Z7482 u55 55),Z1108,Z1108⟩,(R u43 Z2196 43),Z3707⟩,⟨⟨(R u71 Z328 71),Z6092,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u96 (R u90 Z1421 90) 96),(R Z2451 u127 127),Z4344⟩,⟨⟨Z623,Z6468,Z623,Z623⟩,Z1744,(R u62 Z2781 62),(R (R Z4877 u50 50) u76 76)⟩,⟨⟨(R u65 Z840 65),Z6813,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1954,Z3333,(R Z5427 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5830 u51 51) u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R Z7592 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2293 u76 76) u107 107),Z3759⟩,⟨⟨(R u7 Z344 7),Z6240,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u62 Z1510 62),Z2487,(R Z4484 u36 36)⟩,⟨⟨Z667,(R Z6557 u28 28),Z667,Z667⟩,(R (R Z1788 u36 36) u51 51),(R u57 Z2935 57),(R Z4977 u60 60)⟩,⟨⟨(R Z913 u84 84),(R Z6916 u55 55),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u7 Z1986 7),Z3388,(R (R Z5530 u36 36) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5968,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z7738 u28 28),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,(R u62 Z2351 62),Z3868⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z6305,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u96 Z1639 96),Z2507,(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R u7 Z719 7),Z6656,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1857,(R u121 Z3048 121),(R (R Z5045 u50 50) u60 60)⟩,⟨⟨(R u20 Z982 20),Z7216,(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2052 u36 36),Z3475,(R (R Z5575 u50 50) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R Z7322 u28 28),Z1076,Z1076⟩,(R u121 Z2128 121),Z3641⟩,⟨⟨Z298,Z6052,Z298,Z298⟩,(R (R Z1364 u28 28) u59 59),Z2396,(R Z4116 u60 60)⟩,⟨⟨Z551,Z6408,Z551,Z551⟩,(R u65 Z1701 65),(R Z2662 u116 116),(R (R Z4842 u36 36) u76 76)⟩,⟨⟨(R Z783 u32 32),Z6779,(R Z783 u32 32),(R Z783 u32 32)⟩,(R Z1920 u117 117),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R Z5287 u51 51)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5772 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1115,Z7498,Z1115,Z1115⟩,Z2242,Z3713⟩,⟨⟨(R u71 Z332 71),Z6180,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1447,Z2459,(R Z4356 u117 117)⟩,⟨⟨Z635,(R Z6492 u55 55),Z635,Z635⟩,Z1752,(R u126 Z2815 126),(R (R Z4884 u51 51) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z6819 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1963,Z3353,(R Z5462 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5845 u51 51) u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R Z7622 u55 55),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2318 u61 61),Z3801⟩,⟨⟨(R u71 Z364 71),Z6252,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u63 Z1566 63),Z2491,Z4524⟩,⟨⟨Z680,Z6576,Z680,Z680⟩,Z1803,(R u121 Z2955 121),Z5005⟩,⟨⟨Z961,Z6976,Z961,Z961⟩,(R u71 Z2007 71),Z3439,(R Z5538 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5984,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R Z7751 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 Z2360 62),Z3876⟩,⟨⟨(R u65 Z428 65),Z6324,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u96 Z1650 96),(R u121 Z2547 121),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u7 Z725 7),Z6680,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1866,(R (R Z3119 u116 116) u122 122),(R Z5220 u60 60)⟩,⟨⟨Z1023,Z7234,Z1023,Z1023⟩,Z2071,Z3521,(R Z5656 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5685 u36 36) u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,(R (R Z7256 u28 28) u55 55),Z1044,Z1044⟩,(R Z2080 u120 120),Z3575⟩,⟨⟨Z267,Z6008,Z267,Z267⟩,⟨(R u121 Z1274 121),(R (R Z7765 u28 28) u55 55),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 Z2368 62),Z3881⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z6348 u55 55),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u96 (R Z1656 u94 94) 96),(R (R Z2610 u116 116) u122 122),(R (R Z4782 u60 60) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z6705 u55 55),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1871,(R u126 (R u121 Z3157 121) 126),(R Z5233 u60 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5736 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z7398,Z1088,Z1088⟩,(R Z2162 u10 10),Z3661⟩,⟨⟨(R u71 Z320 71),(R Z6064 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1384,(R u63 (R u43 Z2413 43) 63),Z4224⟩,⟨⟨Z599,Z6432,Z599,Z599⟩,(R (R Z1735 u36 36) u50 50),Z2738,(R Z4851 u76 76)⟩,⟨⟨Z799,Z6795,Z799,Z799⟩,Z1925,(R u126 (R u96 Z3306 96) 126),(R (R Z5301 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5784 u60 60) u117 117),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1126 u94 94),(R Z7563 u55 55),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2279,Z3722⟩,⟨⟨(R u7 Z337 7),Z6200,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1484,(R Z2477 u64 64),Z4390⟩,⟨⟨Z649,Z6521,Z649,Z649⟩,Z1759,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z4894 u51 51) u76 76) u117 117)⟩,⟨⟨Z859,(R (R Z6847 u28 28) u55 55),Z859,Z859⟩,Z1973,Z3375,(R Z5484 u117 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5864 u51 51) u60 60) u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1171 71),(R Z7659 u55 55),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2336,Z3827⟩,⟨⟨(R u71 Z369 71),Z6273,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u96 Z1582 96),Z2500,(R Z4642 u60 60)⟩,⟨⟨(R Z702 u94 94),Z6604,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1845,(R u121 Z2960 121),(R Z5015 u50 50)⟩,⟨⟨Z969,Z7175,Z969,Z969⟩,(R u71 Z2018 71),Z3451,Z5559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5703 u36 36) u60 60) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1054,Z7294,Z1054,Z1054⟩,(R u57 (R u43 Z2086 43) 57),Z3608⟩,⟨⟨Z287,Z6020,Z287,Z287⟩,(R u121 Z1280 121),(R u126 Z2384 126),Z3885⟩,⟨⟨(R u43 Z503 43),(R Z6364 u28 28),(R u43 Z503 43),(R u43 Z503 43)⟩,(R u1 Z1666 1),Z2652,(R Z4819 u76 76)⟩,⟨⟨(R u71 Z749 71),Z6719,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1885,(R u126 Z3195 126),Z5260⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R Z7443 u55 55),Z1103,Z1103⟩,(R u74 Z2177 74),Z3690⟩,⟨⟨(R u71 Z325 71),Z6081,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1391,(R (R Z2448 u107 107) u127 127),Z4328⟩,⟨⟨Z618,(R Z6453 u28 28),Z618,Z618⟩,Z1740,Z2772,(R (R Z4863 u51 51) u76 76)⟩,⟨⟨Z811,Z6803,Z811,Z811⟩,Z1937,Z3321,Z5423⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5821 u60 60),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1132 7),(R Z7589 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2290 u76 76) u107 107),Z3739⟩,⟨⟨(R u7 Z341 7),Z6224,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1497 u94 94),Z2482,(R Z4408 u117 117)⟩,⟨⟨Z654,(R Z6544 u28 28),Z654,Z654⟩,Z1763,(R u56 Z2894 56),(R Z4935 u60 60)⟩,⟨⟨(R u90 Z899 90),Z6905,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1977,Z3384,(R (R Z5497 u50 50) u60 60)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5950 u55 55),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1182,(R (R Z7696 u28 28) u55 55),Z1182,Z1182⟩,Z2346,Z3854⟩,⟨⟨(R u1 Z404 1),(R Z6292 u55 55),(R u1 Z404 1),(R u1 Z404 1)⟩,(R Z1605 u127 127),Z2504,(R Z4668 u60 60)⟩,⟨⟨(R u7 Z713 7),Z6636,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1851,(R (R u121 Z2964 121) u122 122),(R Z5034 u60 60)⟩,⟨⟨(R u20 Z976 20),Z7203,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u71 Z2023 71),Z3470,(R Z5566 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5712 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1073 u117 117),Z7308,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u121 Z2117 121),Z3620⟩,⟨⟨Z295,Z6041,Z295,Z295⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),(R u126 Z2391 126),(R (R Z4044 u60 60) u76 76)⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z6392,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,(R u65 Z1694 65),Z2658,(R (R Z4838 u36 36) u76 76)⟩,⟨⟨Z771,Z6767,Z771,Z771⟩,Z1902,(R u126 Z3202 126),Z5270⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5766 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,Z7490,Z1109,Z1109⟩,(R u43 Z2198 43),Z3708⟩,⟨⟨(R u71 Z329 71),(R Z6100 u55 55),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u90 Z1424 90),(R (R Z2452 u107 107) u127 127),(R Z4350 u51 51)⟩,⟨⟨Z625,Z6472,Z625,Z625⟩,Z1746,(R u62 (R u56 Z2786 56) 62),(R (R Z4879 u76 76) u117 117)⟩,⟨⟨(R u65 Z843 65),Z6814,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1957,Z3335,(R (R Z5450 u36 36) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5833 u60 60) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z7593 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2295,Z3760⟩,⟨⟨(R u71 Z361 71),Z6244,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u62 Z1520 62),Z2488,(R (R Z4496 u36 36) u51 51)⟩,⟨⟨(R Z675 u10 10),(R Z6560 u28 28),(R Z675 u10 10),(R Z675 u10 10)⟩,Z1792,(R u57 Z2945 57),(R (R Z5000 u36 36) u60 60)⟩,⟨⟨Z917,Z6918,Z917,Z917⟩,(R u7 Z1990 7),Z3422,Z5532⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5972,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 Z1210 96),(R (R Z7740 u28 28) u55 55),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u62 Z2354 62),Z3873⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z6308,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u96 Z1640 96),(R u121 Z2535 121),(R (R Z4702 u51 51) u60 60)⟩,⟨⟨(R u7 Z720 7),Z6664,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1859,(R u121 Z3059 121),(R (R Z5049 u51 51) u60 60)⟩,⟨⟨(R u52 (R u20 Z983 20) 52),(R Z7217 u28 28),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,Z2058,Z3501,(R (R Z5579 u51 51) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5728 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R Z7333 u28 28),Z1077,Z1077⟩,Z2136,Z3642⟩,⟨⟨(R u7 Z316 7),Z6056,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1369,Z2401,Z4196⟩,⟨⟨Z555,(R Z6412 u28 28),Z555,Z555⟩,(R u65 Z1703 65),(R Z2663 u116 116),(R (R (R Z4844 u36 36) u51 51) u76 76)⟩,⟨⟨(R u96 Z787 96),Z6780,(R u96 Z787 96),(R u96 Z787 96)⟩,(R Z1921 u117 117),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5774 u50 50) u51 51),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,(R Z7512 u28 28),Z1118,Z1118⟩,(R u43 Z2243 43),Z3715⟩,⟨⟨(R u71 Z333 71),Z6184,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1461,Z2461,(R Z4362 u60 60)⟩,⟨⟨Z641,Z6500,Z641,Z641⟩,Z1754,(R u126 Z2816 126),(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z6829 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1965,Z3355,(R Z5467 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5848 u60 60) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),Z7627,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2319 u61 61),Z3803⟩,⟨⟨(R u71 Z365 71),(R Z6256 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u63 Z1568 63),Z2493,(R Z4548 u60 60)⟩,⟨⟨(R u74 Z683 74),Z6580,(R u74 Z683 74),(R u74 Z683 74)⟩,(R Z1813 u107 107),(R u121 Z2956 121),(R Z5006 u50 50)⟩,⟨⟨(R Z964 u84 84),(R Z6993 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u71 Z2010 71),Z3441,(R Z5540 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5988,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z7753 u28 28) u55 55),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u62 Z2362 62),Z3877⟩,⟨⟨(R u65 Z431 65),Z6328,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u96 Z1652 96),(R u121 Z2548 121),(R Z4741 u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z6685 u55 55),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1867 u116 116),(R Z3120 u122 122),(R Z5223 u36 36)⟩,⟨⟨Z1027,Z7244,Z1027,Z1027⟩,Z2074,Z3522,(R (R Z5661 u36 36) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5691 u36 36) u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1047,(R Z7282 u55 55),Z1047,Z1047⟩,(R Z2081 u120 120),Z3589⟩,⟨⟨Z268,Z6012,Z268,Z268⟩,⟨(R u121 Z1276 121),(R (R Z7767 u28 28) u55 55),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2377 126),Z3882⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z6352,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R u96 (R Z1658 u94 94) 96),(R Z2611 u122 122),(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z6708 u55 55),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1873,(R u62 Z3189 62),(R (R Z5254 u36 36) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5741 u50 50) u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,Z7407,Z1098,Z1098⟩,(R u74 Z2166 74),Z3663⟩,⟨⟨(R u71 Z321 71),Z6068,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1388,(R u63 Z2415 63),(R Z4246 u60 60)⟩,⟨⟨Z606,Z6440,Z606,Z606⟩,(R (R Z1736 u36 36) u50 50),(R (R Z2740 u55 55) u61 61),(R Z4852 u76 76)⟩,⟨⟨(R u96 Z800 96),(R Z6796 u28 28),(R u96 Z800 96),(R u96 Z800 96)⟩,Z1926,Z3317,(R (R Z5305 u51 51) u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5817 u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R Z7568 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2280,Z3733⟩,⟨⟨(R u7 Z338 7),Z6208,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1487,(R Z2478 u64 64),Z4392⟩,⟨⟨Z650,Z6524,Z650,Z650⟩,Z1760,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z4896 u51 51) u60 60) u76 76)⟩,⟨⟨Z864,Z6878,Z864,Z864⟩,Z1974,Z3376,(R Z5486 u60 60)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5874,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),Z7678,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2342,Z3829⟩,⟨⟨(R u71 Z370 71),Z6276,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u96 Z1584 96),Z2501,(R Z4644 u60 60)⟩,⟨⟨Z705,Z6608,Z705,Z705⟩,Z1846,(R u121 Z2961 121),(R Z5019 u60 60)⟩,⟨⟨(R u20 Z971 20),(R Z7178 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u71 Z2019 71),Z3456,(R Z5561 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5709,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1060,Z7296,Z1060,Z1060⟩,(R u57 Z2089 57),Z3609⟩,⟨⟨Z288,(R Z6028 u55 55),Z288,Z288⟩,(R u90 (R u74 Z1317 74) 90),(R u126 Z2386 126),Z3886⟩,⟨⟨Z514,Z6368,Z514,Z514⟩,(R u1 Z1672 1),Z2655,(R (R Z4821 u51 51) u76 76)⟩,⟨⟨(R u71 Z751 71),Z6720,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1888,(R u126 Z3197 126),Z5261⟩⟩,⟨⟨⟨Z35,(R Z5762 u50 50),Z35,Z35⟩,⟨Z1105,(R Z7450 u28 28),Z1105,Z1105⟩,(R Z2183 u122 122),Z3691⟩,⟨⟨(R u71 Z326 71),Z6084,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1392,(R Z2449 u107 107),Z4332⟩,⟨⟨Z620,(R Z6456 u28 28),Z620,Z620⟩,Z1741,(R u62 (R u56 Z2774 56) 62),(R (R Z4866 u60 60) u76 76)⟩,⟨⟨(R u1 Z817 1),Z6807,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1951,Z3322,Z5424⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5823 u50 50) u51 51),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z7590 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2291 u76 76) u107 107),Z3756⟩,⟨⟨(R u7 Z342 7),(R Z6232 u55 55),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1498 u94 94),Z2485,(R Z4416 u60 60)⟩,⟨⟨Z655,(R Z6548 u28 28),Z655,Z655⟩,Z1764,(R u56 (R u52 Z2897 52) 56),(R Z4964 u60 60)⟩,⟨⟨(R u90 Z908 90),Z6906,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u7 Z1981 7),Z3385,(R (R Z5501 u51 51) u60 60)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5956,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z7727,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,Z2347,Z3861⟩,⟨⟨(R u1 Z405 1),Z6296,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u96 Z1637 96),Z2505,(R (R Z4676 u50 50) u51 51)⟩,⟨⟨(R u7 Z714 7),Z6644,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1853,(R u62 (R u57 Z2971 57) 62),(R Z5036 u50 50)⟩,⟨⟨(R u52 (R u20 Z977 20) 52),Z7204,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,Z2030,Z3471,(R Z5567 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5713 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1074 u117 117),Z7311,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u121 Z2119 121),Z3633⟩,⟨⟨Z296,Z6044,Z296,Z296⟩,Z1341,(R u126 Z2393 126),Z4064⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z6400 u55 55),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,(R u65 Z1698 65),(R Z2660 u116 116),(R (R Z4839 u36 36) u76 76)⟩,⟨⟨(R Z779 u32 32),(R Z6769 u28 28),(R Z779 u32 32),(R Z779 u32 32)⟩,Z1908,(R u126 Z3207 126),(R Z5272 u51 51)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5768 u50 50),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R Z7491 u28 28),Z1112,Z1112⟩,(R u43 Z2207 43),Z3710⟩,⟨⟨(R u71 Z330 71),Z6172,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u96 Z1427 96),(R (R Z2453 u107 107) u127 127),(R Z4352 u51 51)⟩,⟨⟨Z628,Z6476,Z628,Z628⟩,Z1749,(R u62 (R u56 Z2787 56) 62),(R (R Z4881 u60 60) u76 76)⟩,⟨⟨(R u65 Z845 65),Z6815,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1960,Z3351,(R (R Z5452 u36 36) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5839 u50 50) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R Z7594 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2310,Z3762⟩,⟨⟨(R u71 Z362 71),Z6245,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1553,Z2489,(R (R Z4500 u36 36) u117 117)⟩,⟨⟨(R Z678 u10 10),(R (R Z6568 u28 28) u55 55),(R Z678 u10 10),(R Z678 u10 10)⟩,Z1794,(R (R (R u57 Z2948 57) u59 59) u61 61),Z5002⟩,⟨⟨(R Z943 u51 51),Z6920,(R Z943 u51 51),(R Z943 u51 51)⟩,(R u7 Z1992 7),Z3425,Z5534⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5976,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 Z1222 96),(R Z7742 u28 28),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u62 Z2356 62),Z3874⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z6312 u28 28),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u96 Z1642 96),(R u121 Z2541 121),(R (R Z4704 u51 51) u60 60)⟩,⟨⟨(R u7 Z722 7),(R Z6672 u55 55),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1862,(R (R Z3069 u107 107) u127 127),(R (R Z5052 u60 60) u117 117)⟩,⟨⟨(R u52 (R u20 Z986 20) 52),Z7223,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,Z2061,Z3503,(R (R Z5582 u60 60) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5730 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1078,(R Z7342 u55 55),Z1078,Z1078⟩,Z2157,Z3644⟩,⟨⟨(R u7 Z317 7),Z6057,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1372,(R u43 Z2402 43),Z4197⟩,⟨⟨Z564,Z6416,Z564,Z564⟩,Z1706,(R Z2664 u116 116),(R (R (R Z4845 u36 36) u76 76) u117 117)⟩,⟨⟨Z788,Z6788,Z788,Z788⟩,(R Z1922 u117 117),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z5290 u60 60)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5775 u50 50) u117 117),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1121,Z7518,Z1121,Z1121⟩,(R u43 Z2246 43),Z3716⟩,⟨⟨Z334,Z6188,Z334,Z334⟩,(R Z1469 u61 61),Z2463,(R Z4364 u60 60)⟩,⟨⟨Z644,Z6508,Z644,Z644⟩,Z1755,(R u126 Z2818 126),(R (R Z4887 u60 60) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z6839 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1966,Z3359,(R Z5471 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5853 u50 50) u51 51) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z7629 u55 55),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2320 u61 61),Z3806⟩,⟨⟨(R u71 Z366 71),Z6260,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1574 u32 32),Z2497,Z4562⟩,⟨⟨(R u74 Z689 74),Z6584,(R u74 Z689 74),(R u74 Z689 74)⟩,(R Z1815 u107 107),(R u121 Z2957 121),(R Z5010 u60 60)⟩,⟨⟨(R Z966 u84 84),(R Z6995 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u71 Z2012 71),Z3443,Z5544⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5992 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z7760 u28 28),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u62 Z2364 62),Z3878⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z6332,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u96 (R Z1653 u94 94) 96),Z2605,(R Z4743 u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z6688 u55 55),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1868 u116 116),(R (R Z3121 u116 116) u122 122),Z5224⟩,⟨⟨Z1032,(R Z7247 u55 55),Z1032,Z1032⟩,(R Z2077 u120 120),Z3524,(R Z5665 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21435 ok21435)
