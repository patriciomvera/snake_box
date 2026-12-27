import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s38613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 8560081977201117233194) (lf 57349)) (node (lf 6644129827) (lf 9150485866255372320796) (lf 6644129827) (lf 6644129827)) (node (lf 44535120437257) (lf 9150593986731289870426) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062977070778040516) (lf 999900281473581064) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 109960357789828) (lf 918828887084204043) (lf 999917877686157380) (lf 109960357789828)) (node (lf 90673421238059478307651620) (lf 112161729380396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323595) (lf 1130512368188047382) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056439) (lf 118759604977676) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 125353386082390) (lf 14027071633) (lf 14027071633)) (node (lf 105015642742935) (lf 125356540198966) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916741) (lf 1130531061228175402) (lf 14295916741) (lf 14295916741)) (node (lf 3260675) (lf 6125039693076896153626) (lf 3260675) (lf 3260675))) (node (node (lf 8043618171440365453450) (lf 126457259556888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13356277955) (lf 954875276960628812) (lf 13356277955) (lf 13356277955)) (node (lf 6510338139) (lf 7231799291609604079624) (lf 6510338139) (lf 6510338139)) (node (lf 3359035) (lf 7674593222366639472676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138823) (lf 3219847) (lf 972885283463266352) (lf 1138823)) (node (lf 125905692565667) (lf 981870486714236956) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147913) (lf 137998776573974) (lf 128106595147913) (lf 128106595147913)) (node (lf 1108013067185733798) (lf 8191246156226359771144) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 81000834017446539126980612) (lf 1026920779927552054) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 119858310889516) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448523) (lf 1130514567479771162) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 7010483406417541988374) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286277) (lf 1117015861950873696) (lf 1286277) (lf 1286277)) (node (lf 11584834534455804051482) (lf 954865381355978810) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1117015867454554312) (lf 16846094520) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 909828290133966874) (lf 3178765) (lf 3178765))) (node (node (lf 14832378013) (lf 123151745466392) (lf 14832378013) (lf 14832378013)) (node (lf 55531042021381) (lf 119860458373196) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332689952801) (lf 828750301493461000) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 999900283352629284) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 94567060045848) (lf 999903583229689918) (lf 4630618117)) (node (lf 2617548809) (lf 125354795368476) (lf 2617548809) (lf 2617548809)) (node (lf 8560262142083443753096) (lf 1130512367248523272) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136355080093924) (lf 7231799293808627335180) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302673) (lf 12483387450) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 999887086058979360) (lf 123709085573321) (lf 123709085573321)) (node (lf 136904835801273) (lf 6494019608349008805910) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84023517546408279781031942) (lf 837755296490422296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341815) (lf 1035953271103848506) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 1130514570432561222) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 972868789714862112) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 6715389547731715719196) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853765) (lf 1117009263874195540) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709890896033) (lf 972867688592605192) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178833) (lf 828755801064947750) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 136348502523928) (lf 1044949475108126800) (lf 581639)) (node (lf 1342104577679573002) (lf 8412553061706957799468) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1679437) (lf 1130511268005314572) (lf 1679437) (lf 1679437)) (node (lf 893033) (lf 7305649320498383061004) (lf 893033) (lf 893033))) (node (node (lf 3288473613) (lf 1117004866834595916) (lf 3288473613) (lf 3288473613)) (node (lf 12349489316) (lf 8412670160794827784246) (lf 12349489316) (lf 12349489316)) (node (lf 6107619411) (lf 1130507971215212582) (lf 6107619411) (lf 6107619411)) (node (lf 2105565) (lf 7305793441184017317910) (lf 2105565) (lf 2105565))) (node (node (lf 50031738740763) (lf 126455380279320) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248493745) (lf 981894675970048072) (lf 17248493745) (lf 17248493745)) (node (lf 6241820749) (lf 5903588682303826657288) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 8191237162221244547104) (lf 3211559) (lf 3211559))) (node (node (lf 10625756950164884652048) (lf 8264961085922410414108) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 113812943986883) (lf 1026940568519524438) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369789603) (lf 8191120055436793167880) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 7305793449980110340134) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548869) (lf 3482023) (lf 7674728333653995716650) (lf 548869)) (node (lf 15235063971) (lf 8265060165114212745244) (lf 15235063971) (lf 15235063971)) (node (lf 12101532526851584983048) (lf 15436824666) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1062977070777794724) (lf 7674701293364533772296) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 106507) (lf 11543085067) (lf 972891882009526342) (lf 106507)) (node (lf 90673421238059478307602444) (lf 8265096202707324796972) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301381) (lf 118757323087894) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 972885281047347212) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 1138774) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 7527172404258653405242) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804037) (lf 1130512369932877872) (lf 14832804037) (lf 14832804037)) (node (lf 3326211) (lf 8191075029336124031002) (lf 3326211) (lf 3326211))) (node (node (lf 33537319477275) (lf 981896874993221656) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624729795) (lf 1035944476218654796) (lf 13624729795) (lf 13624729795)) (node (lf 6376054815) (lf 8191029983444245594120) (lf 6376054815) (lf 6376054815)) (node (lf 3178813) (lf 7010528450110397169700) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1204363) (lf 3441021) (lf 7674737344151785357360) (lf 1204363)) (node (lf 125905692565637) (lf 10469687324) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906181) (lf 1130480481410842632) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258185) (lf 972891877848776712) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552868493) (lf 1116992772206690358) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 123156845821996) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 1130493677161185312) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 6272631657866327261206) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702723204) (lf 1117018060974129252) (lf 116558702723204) (lf 116558702723204)) (node (lf 105015911276699) (lf 116560715481146) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354476007624) (lf 1130511271360757822) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293453) (lf 1044936278955327514) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 1008926169741606936) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115943859833552900) (lf 123158993305676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457250336) (lf 972865489569316872) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342663) (lf 7674728330355460833316) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 109960491499544) (lf 936856486981271620) (lf 11074084997)) (node (lf 7046750217) (lf 6863008545114027376684) (lf 7046750217) (lf 7046750217)) (node (lf 1486229663507824650) (lf 999873891919446024) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 136355080077512) (lf 8559964867118130970636) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433739) (lf 1008916276754251848) (lf 1433739) (lf 1433739)) (node (lf 1532083) (lf 900819986804178998) (lf 1532083) (lf 1532083)) (node (lf 123709085524113) (lf 1130500274499485732) (lf 123709085524113) (lf 123709085524113)) (node (lf 1121531562716496056) (lf 972874286601994262) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 100065692762246) (lf 1008892084880637976) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819325103) (lf 136351925076026) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 1130525565549002822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162395) (lf 972874287273082912) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 7822194192156302082076) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 119860995244116) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345375905) (lf 828753600028393480) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342673) (lf 972874287675736102) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 918820094950866972) (lf 8560172060188781084734) (lf 1630343)) (node (lf 6862972516324592599178) (lf 7822320301741961707564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 999876090942701580) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315726417) (lf 972870987395973132) (lf 7315726417) (lf 7315726417))) (node (node (lf 5435957257) (lf 981901276328181844) (lf 5435957257) (lf 5435957257)) (node (lf 65424633159703) (lf 1026920777310191670) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698586323) (lf 1130517866820010022) (lf 14698586323) (lf 14698586323)) (node (lf 974911) (lf 8191237156723686408214) (lf 974911) (lf 974911))) (node (node (lf 85232590957989897477251082) (lf 126456051449880) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140750240546992) (lf 1117002666804428872) (lf 140750240546992) (lf 140750240546992)) (node (lf 14832853205) (lf 828739306377019400) (lf 14832853205) (lf 14832853205)) (node (lf 3424553) (lf 8191246169420499304480) (lf 3424553) (lf 3424553))) (node (node (lf 10805813393) (lf 9150404801462079504412) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 1026943867054456918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 7305703361494888349704) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8560172046994641551398) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 891813893100847152) (lf 548883)) (node (lf 12013887651) (lf 9150503880653881835548) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 9150612004428334268512) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805324288167) (lf 7453367386077380771848) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155211) (lf 918834388870463542) (lf 8560289158177139441734) (lf 1155211)) (node (lf 95119232770189) (lf 9150539918246993887276) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1130493676758532122) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 5903651740395191353366) (lf 1859763) (lf 1859763))) (node (node (lf 1728659) (lf 14630871130) (lf 1728659) (lf 1728659)) (node (lf 16711622839) (lf 7822338323837052616762) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672326) (lf 1130525564072607792) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3514795) (lf 7231862351899992031258) (lf 3514795) (lf 3514795))) (node (node (lf 51129505521677) (lf 13690830872) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235375299) (lf 1008918473160179788) (lf 15235375299) (lf 15235375299)) (node (lf 123160269373646) (lf 6493947543058389352456) (lf 123160269373646) (lf 123160269373646)) (node (lf 3350935) (lf 7010555471708161441828) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3359103) (lf 972891880533131312) (lf 1597587)) (node (lf 1324087979878400006) (lf 1035947771532361756) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 119311039013001) (lf 1130493675550572552) (lf 119311039013001) (lf 119311039013001)) (node (lf 991337) (lf 1044953869933412360) (lf 991337) (lf 991337))) (node (node (lf 6346382602072256233604) (lf 954865381221548043) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 101165808132128) (lf 5436448841) (lf 5436448841)) (node (lf 136356019617974) (lf 7674584207470803320854) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 30238650343447) (lf 136354877988984) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004372998078618) (lf 1116994970223034426) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398212635) (lf 1130517868430622782) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244303) (lf 6493992592248802672672) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 1026943867054456856) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 9150611993433217990732) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212065) (lf 6272631650169745866760) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162443) (lf 8191246171619522560036) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 5771558919) (lf 936857586492899398) (lf 13221601413)) (node (lf 7046832137) (lf 8412535047308448284716) (lf 7046832137) (lf 7046832137)) (node (lf 120410416455883) (lf 1130485979237498892) (lf 120410416455883) (lf 120410416455883)) (node (lf 892973) (lf 828747003226963980) (lf 892973) (lf 892973))) (node (node (lf 1695879) (lf 954875280248963148) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 918834385313693750) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322190992) (lf 1130512369127571492) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 893021) (lf 891813891356016662) (lf 893021) (lf 893021))) (node (node (lf 153933775577110) (lf 819749693805658136) (lf 153933775577110) (lf 153933775577110)) (node (lf 860289795624386718) (lf 8265060189303468556360) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1810525) (lf 1130525565817438282) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 936849888300892192) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843104918) (lf 8412490002516081475612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 123159530176596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005126304) (lf 7674593206973476683784) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473749) (lf 891813892429758502) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1677860873) (lf 85770967367708) (lf 972891881472655422) (lf 1677860873)) (node (lf 837765199679471754) (lf 109962706092076) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928820162629) (lf 1130493676490096662) (lf 59928820162629) (lf 59928820162629)) (node (lf 958547) (lf 7674638245168773726220) (lf 958547) (lf 958547))) (node (node (lf 9731940489) (lf 14227767303) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 1035947773277192246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569875) (lf 1130500274902138922) (lf 14698569875) (lf 14698569875)) (node (lf 2105593) (lf 8191246163922941165590) (lf 2105593) (lf 2105593))) (node (node (lf 102814874558611) (lf 1008908577555300376) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 123158724870216) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 7674476113383164837896) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 999917875270238240) (lf 3309867) (lf 3309867))) (node (node (lf 1008894837821505680) (lf 8043618171436002656284) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1646665) (lf 126459138834518) (lf 1646665) (lf 1646665)) (node (lf 130307766132963) (lf 8191147077034557440008) (lf 130307766132963) (lf 130307766132963)) (node (lf 3490145) (lf 8560181054193896308774) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 7231979457584931782704) (lf 1138821)) (node (lf 6778298403) (lf 8412670146501176623132) (lf 6778298403) (lf 6778298403)) (node (lf 128107132035271) (lf 1117019166726881380) (lf 128107132035271) (lf 128107132035271)) (node (lf 1108013067185963206) (lf 8560172030501967134728) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1155085) (lf 981884783385329718) (lf 8560289163674697580624) (lf 1155085)) (node (lf 130304007577765) (lf 11543429164) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 1130500273828397082) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958565) (lf 8191048005539336503318) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 33539064422427) (lf 8412634134196832010298) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709622493385) (lf 138001998348358) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 828755800259641370) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 126458064961560) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 1117004865827684428) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160269275294) (lf 8559982879317617229832) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227973) (lf 8560081973902582349860) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 3506559) (lf 8560289146082511536176) (lf 872488965)) (node (lf 1035923583015338118) (lf 1035951070067294236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7969930299079227113608) (lf 101164197519368) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608659657) (lf 6124994649384040972300) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7527046286980775231620) (lf 1026922978682372154) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 401425) (lf 7822257256844736544822) (lf 401425) (lf 401425)) (node (lf 6510223377) (lf 1130512368859136032) (lf 6510223377) (lf 6510223377)) (node (lf 206716307161204) (lf 828753600967917590) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 47832447049751) (lf 16643981323) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 119859250413626) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287955625000986) (lf 1130512371275055172) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162391) (lf 8560027928508030550048) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 15301640216) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 1008922871206690900) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490641) (lf 7231862342004387381256) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342667) (lf 8560226089090658467876) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 123154362794008) (lf 936859785516154954) (lf 1105927)) (node (lf 1400875) (lf 7822257251347178405932) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1130496974353940492) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 972865489837752332) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574581133446) (lf 1008918475777507404) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606373) (lf 1035940076695683126) (lf 12416606373) (lf 12416606373)) (node (lf 5839167571) (lf 1130496976098770982) (lf 5839167571) (lf 5839167571)) (node (lf 2105595) (lf 1044936278686892054) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 954857684640038936) (lf 1269787) (lf 1269787)) (node (lf 12819243169) (lf 8265096218100487585864) (lf 12819243169) (lf 12819243169)) (node (lf 6241869853) (lf 1130525566220091472) (lf 6241869853) (lf 6241869853)) (node (lf 3211553) (lf 8560145022098342395936) (lf 3211553) (lf 3211553))) (node (node (lf 53328528777233) (lf 6863008536317934354460) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027664485213765386246) (lf 15436775508) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6778806339) (lf 6494019600652427411464) (lf 6778806339) (lf 6778806339)) (node (lf 3424599) (lf 999900283486847014) (lf 3424599) (lf 3424599)))) (node (node (node (lf 110510650499205) (lf 10469212171) (lf 8560181070686570725444) (lf 110510650499205)) (node (lf 59926672416811) (lf 8043699245025388494892) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947084) (lf 101165137043478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811091) (lf 882806691430170636) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 119855827861590) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091735) (lf 1035951071812124726) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531287651155091538) (lf 1130512369530224682) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 3195139) (lf 8191291199919214952470) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 954873077803057176) (lf 120409073868947) (lf 120409073868947)) (node (lf 5570617411) (lf 9150611991234194735176) (lf 5570617411) (lf 5570617411)) (node (lf 14832738461) (lf 6051207670890045292552) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 828753601907441700) (lf 3359031) (lf 3359031))) (node (node (lf 2886000675) (lf 102265050841116) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 16643981398) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307766132933) (lf 891813890416492552) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391845) (lf 999917875672891430) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 891813892698193962) (lf 90117)) (node (lf 11208532131) (lf 7822338307344378200092) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 1035953273251332186) (lf 57729259970569) (lf 57729259970569)) (node (lf 1062977070778040484) (lf 1044936277747367944) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 109960827576454) (lf 954857684640038919) (lf 1044953873959944260) (lf 109960827576454)) (node (lf 90673421184014633310388236) (lf 9150503889449974857772) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082829) (lf 1130514567211335702) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 999900281742016524) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 15436144726) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 9150611981338590085174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510599237829) (lf 138001058758704) (lf 121510599237829) (lf 121510599237829)) (node (lf 3285391) (lf 6493974574551758274586) (lf 3285391) (lf 3285391))) (node (node (lf 8043618172539877081226) (lf 13422362648) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624713411) (lf 8043735291414593568844) (lf 13624713411) (lf 13624713411)) (node (lf 6510338135) (lf 7305586267904576503816) (lf 6510338135) (lf 6510338135)) (node (lf 3391803) (lf 972868789983297572) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204359) (lf 3375485) (lf 8191237171017337569328) (lf 1204359)) (node (lf 15369281699) (lf 1008892084881113116) (lf 15369281699) (lf 15369281699)) (node (lf 119311039013061) (lf 137999716098084) (lf 119311039013061) (lf 119311039013061)) (node (lf 1108012517094375590) (lf 8560181037701221892104) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000834017453136398098442) (lf 126456052113462) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062944631225090188) (lf 9150566939844758159404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448519) (lf 936833392740794394) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 972865490508840982) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295474309) (lf 126459139154020) (lf 14295474309) (lf 14295474309)) (node (lf 11584825526706189451290) (lf 8265096210403906191418) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123159866671304) (lf 122058139672670) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195149) (lf 936849887898239002) (lf 3195149) (lf 3195149))) (node (node (lf 14832345229) (lf 15435743256) (lf 14832345229) (lf 14832345229)) (node (lf 97926090784102505085681668) (lf 9150566957436944203852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348688) (lf 7231844327605877866504) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227975) (lf 1044936279626416164) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 100064618266648) (lf 1044939579503476798) (lf 4630814725)) (node (lf 7046750245) (lf 9150611967044938924060) (lf 7046750245) (lf 7046750245)) (node (lf 1663051) (lf 1130514566271811592) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 7453160222693544607756) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433745) (lf 1116994971229945914) (lf 1433745) (lf 1433745)) (node (lf 3691405347) (lf 9150422830154240180278) (lf 3691405347) (lf 3691405347)) (node (lf 123709085556937) (lf 1130525562998865952) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315186392) (lf 828755799991205910) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 100615985488019) (lf 918820090991050776) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 125356808634426) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 936857581996605510) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424537) (lf 8191102054232423186464) (lf 3424537) (lf 3424537))) (node (node (lf 14966595743) (lf 6862963500321660567580) (lf 14966595743) (lf 14966595743)) (node (lf 125907571875973) (lf 8265123246295321624660) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345441489) (lf 8191093033839028895752) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211601) (lf 828759099599880230) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122439) (lf 819740903148535836) (lf 122060287705182) (lf 1122439)) (node (lf 102816082665643) (lf 1035930180419797036) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 1130512367516958732) (lf 44535388921925) (lf 44535388921925)) (node (lf 893009) (lf 972867688861040652) (lf 893009) (lf 893009))) (node (node (lf 5435957261) (lf 116557292945492) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1035944474742259766) (lf 1499191) (lf 1499191)) (node (lf 5839151171) (lf 1130511269750145062) (lf 5839151171) (lf 5839151171)) (node (lf 1941725) (lf 7453367393773962166294) (lf 1941725) (lf 1941725))) (node (node (lf 50031738707987) (lf 11543085080) (lf 50031738707987) (lf 50031738707987)) (node (lf 17248493729) (lf 1008916274136924232) (lf 17248493729) (lf 17248493729)) (node (lf 6241820701) (lf 6051162634893771505672) (lf 6241820701) (lf 6241820701)) (node (lf 3227943) (lf 8560172043696106668064) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884619280) (lf 8412535038512355262492) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 127007083520195) (lf 126458467663958) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007363) (lf 8560054936911655288840) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 7674728331454972461094) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548871) (lf 3359091) (lf 972885283060613162) (lf 548871)) (node (lf 11476983971) (lf 8412634117704157593628) (lf 11476983971) (lf 11476983971)) (node (lf 12101532530700077023240) (lf 136354072559706) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 128108608643271) (lf 972881982243979272) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 221195) (lf 11543863340) (lf 8560226107782356140102) (lf 221195)) (node (lf 97318390292645) (lf 8412670155297269645356) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 1130525562327777302) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056403) (lf 7674737324360576057356) (lf 2056403) (lf 2056403))) (node (node (lf 1237139) (lf 136348502523990) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651826838) (lf 8265042167208377647162) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990910679573217476) (lf 1130514568956166192) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3350935) (lf 8560009910810986151962) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521691) (lf 1008918473160097816) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161600707) (lf 116561923440716) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393756520478) (lf 8559964864919107715080) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3277117) (lf 972870989006585892) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1335435) (lf 3473789) (lf 972886382974910512) (lf 1335435)) (node (lf 15369281669) (lf 1116978477548617756) (lf 15369281669) (lf 15369281669)) (node (lf 119310502109321) (lf 1130485978969063432) (lf 119310502109321) (lf 119310502109321)) (node (lf 860261) (lf 8191291192222633558024) (lf 860261) (lf 860261))) (node (node (lf 95118293049477) (lf 918836587625283642) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 9150593961442522431532) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 1130494776672829472) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 6493992586751244533782) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 1117018061242564708) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 9150539925943575281722) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454554312) (lf 1130512370872401982) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 8191210137324945391642) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 126458467663896) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115943860034904068) (lf 9150593979034708475980) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1585320401323032608) (lf 8191075019440519381000) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3408201) (lf 8560172045895129923620) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221568645) (lf 112159246352408) (lf 118760410644548) (lf 13221568645)) (node (lf 3288637449) (lf 7527091331768779194412) (lf 3288637449) (lf 3288637449)) (node (lf 1486237360156401674) (lf 1130525561388253192) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1941613) (lf 6051225687487578062860) (lf 1941613) (lf 1941613))) (node (node (lf 1695883) (lf 126457260073032) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 109963377180726) (lf 1466531) (lf 1466531)) (node (lf 1008921229322191048) (lf 138001058660388) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058409375531192) (lf 8560081966206000955414) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 100066162565254) (lf 1026906483658555416) (lf 100066162565254) (lf 100066162565254)) (node (lf 12819325087) (lf 7822338331533634011208) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 936859781019861066) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195163) (lf 8560081971703559094304) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 774704903586414620) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167502018) (lf 9150566961834990714964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191888) (lf 7231871349203642138632) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375445) (lf 8560081975002093977638) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 918820095219302428) (lf 7674737351848366751806) (lf 1122313)) (node (lf 783720904639398026) (lf 900814489246040108) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928551710789) (lf 1130525561656688652) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315529777) (lf 8560054939110678544396) (lf 7315529777) (lf 7315529777))) (node (node (lf 3288604689) (lf 1008922874092453972) (lf 3288604689) (lf 3288604689)) (node (lf 11437260579116744491030) (lf 12214517814) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295916739) (lf 138003206160422) (lf 14295916739) (lf 14295916739)) (node (lf 778303) (lf 8560172038198548529174) (lf 778303) (lf 778303))) (node (node (lf 85232590957989897410068490) (lf 12214255640) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140750240546976) (lf 8265123239698251857992) (lf 140750240546976) (lf 140750240546976)) (node (lf 14832853197) (lf 7231754255613330292744) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 972891879459389472) (lf 3457321) (lf 3457321))) (node (node (lf 123705863938193) (lf 7527109337371195686940) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035937878814244998) (lf 126458870366294) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 107598678076773038304280644) (lf 7453277314084833198088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375457) (lf 7674737338654227218470) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 118759605272624) (lf 548899)) (node (lf 15235113123) (lf 954848888681562140) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 15436873824) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608413863) (lf 7674728314962298044424) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1269899) (lf 954863185621057590) (lf 1044953874362597450) (lf 1269899)) (node (lf 130303739125925) (lf 1008900880974135340) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 1130494776270176282) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 6125012669280108625942) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 1117012563415990362) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 918836584336949306) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672278) (lf 1130531061630828592) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3547567) (lf 828753601236353050) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020239958042) (lf 1117004865827602456) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8338874188302428700867) (lf 1026932871938097228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926708908190) (lf 828747002958528520) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3547567) (lf 7305703376888051138596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3383707) (lf 8560226095687728234544) (lf 1597603)) (node (lf 127005875298467) (lf 119857237147676) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035209) (lf 1130494775062216712) (lf 128107132035209) (lf 128107132035209)) (node (lf 860233) (lf 8560289124092278980616) (lf 860233) (lf 860233))) (node (node (lf 7526974222789667537028) (lf 102263641784378) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 855780697969082534) (lf 15436447788) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 6510223437) (lf 138001058627616) (lf 6510223437) (lf 6510223437)) (node (lf 2039929) (lf 972867689532129302) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 136354878021752) (lf 47830836387863) (lf 47830836387863)) (node (lf 1126004372998013082) (lf 8265123232001670463546) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232909840411) (lf 138003206357054) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 828752502127362080) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 126458870366232) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 15436709964) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179345) (lf 6493992579054663139336) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195211) (lf 8560181053094384680996) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1351813) (lf 9060401176) (lf 118760544862278) (lf 1351813)) (node (lf 1333122667527847972) (lf 100067101294636) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 120410282221763) (lf 1130491476795719692) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693645) (lf 7305604284502109274124) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433759) (lf 954875276826345483) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 8043699250522946633782) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322158224) (lf 1130514568150859812) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 892989) (lf 936849887629803542) (lf 892989) (lf 892989))) (node (node (lf 153933305790472) (lf 837764092583575576) (lf 153933305790472) (lf 153933305790472)) (node (lf 12819308721) (lf 112163608428616) (lf 12819308721) (lf 12819308721)) (node (lf 6510321755) (lf 1130531063375659082) (lf 6510321755) (lf 6510321755)) (node (lf 3490077) (lf 118759605141536) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 1035922482764546076) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 9150593983432754987092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397715736690848) (lf 972868788104249352) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3490133) (lf 909828290939273254) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4899086345) (lf 981870489734168604) (lf 7674737355146901635140) (lf 4899086345)) (node (lf 1417261) (lf 9150485875051465343020) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1130494776001740822) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 972874285930905612) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 14227767307) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503480342) (lf 119858981978166) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 981901281160872082) (lf 138001058709546) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2105569) (lf 8560181045397803286550) (lf 2105569) (lf 2105569))) (node (node (lf 120407060603027) (lf 12482723864) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 9150593976835685220424) (lf 4765294659) (lf 4765294659)) (node (lf 15101304989) (lf 972854494452875272) (lf 15101304989) (lf 15101304989)) (node (lf 3326251) (lf 1044953871544025120) (lf 3326251) (lf 3326251))) (node (node (lf 1335331) (lf 8264979100320919928860) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 15301640278) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425541) (lf 8560081958509419560968) (lf 128108474425541) (lf 128108474425541)) (node (lf 3514795) (lf 972891879862042662) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 972881984928333872) (lf 1204357)) (node (lf 6778363941) (lf 1035944472997429276) (lf 6778363941) (lf 6778363941)) (node (lf 114912455614601) (lf 136354743648356) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108013067185963174) (lf 7453376393276635529224) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 42334217805837) (lf 981884783653765174) (lf 1044957173837004894) (lf 42334217805837)) (node (lf 130304007577741) (lf 1116987273641639980) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 138001058578458) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958549) (lf 8559982887014198624278) (lf 958549) (lf 958549))) (node (node (lf 1286291) (lf 15033171979) (lf 1286291) (lf 1286291)) (node (lf 34638576050203) (lf 1035940076964118586) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930389) (lf 138002266783818) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 828759098794573850) (lf 3227913) (lf 3227913))) (node (node (lf 10537361549) (lf 14227767320) (lf 10537361549) (lf 10537361549)) (node (lf 55531042054213) (lf 8265123241897275113548) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610177917086) (lf 6051252706886319079432) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260741) (lf 855785095276511268) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 9059893259) (lf 891817192172601406) (lf 2483101701)) (node (lf 1035927981061849222) (lf 123155772080156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 138001058430984) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 6272568601973985820684) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1215988393138274310) (lf 126456320548922) (lf 1215988393138274310) (lf 1215988393138274310)) (node (lf 11879702701) (lf 837769592020877366) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632368042000) (lf 1130514567882424352) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136905775456473) (lf 7231871356900223533078) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84022336846697872777953286) (lf 16644137080) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094009373) (lf 9150566947541339553850) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955624935450) (lf 1130517868833275972) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211543) (lf 6494001599448057430048) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 1884184) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 1026937269984608340) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025113761) (lf 7305649318299359805448) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375437) (lf 999917875538673700) (lf 3375437) (lf 3375437)))) (node (node (node (lf 73735) (lf 125353386082328) (lf 1044946176573243466) (lf 73735)) (node (lf 10994520700901422022666) (lf 837764094462738476) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 981897982156300426) (lf 1130500272888872972) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906676909) (lf 6493992581253686394892) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 126457528508492) (lf 1187857) (lf 1187857)) (node (lf 1515699) (lf 112162400469046) (lf 1515699) (lf 1515699)) (node (lf 6107603027) (lf 1130500274633703462) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 7305766419586253045782) (lf 2056429) (lf 2056429))) (node (node (lf 32437539397651) (lf 94563771711512) (lf 32437539397651) (lf 32437539397651)) (node (lf 17248542897) (lf 8412670170690432434248) (lf 17248542897) (lf 17248542897)) (node (lf 6510321749) (lf 138003609223262) (lf 6510321749) (lf 6510321749)) (node (lf 3244321) (lf 7305793446681575456800) (lf 3244321) (lf 3244321))) (node (node (lf 53328528744465) (lf 7527091322972686172188) (lf 53328528744465) (lf 53328528744465)) (node (lf 1468213065706651654) (lf 1117019165653139540) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 6778806307) (lf 7231889363602151653384) (lf 6778806307) (lf 6778806307)) (node (lf 3490135) (lf 1044936279760633894) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79174032212100) (lf 10470121500) (lf 972891881875308612) (lf 79174032212100)) (node (lf 24741897609229) (lf 8265060173910305767468) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939107644646129676) (lf 138001058545686) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 891813890684928012) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 119856096297046) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 123157516910646) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531287650685304900) (lf 1130514568553513002) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3219847) (lf 8560226081394077073430) (lf 3219847) (lf 3219847))) (node (node (lf 6862900449933387776138) (lf 109956934729752) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6644359235) (lf 15436677192) (lf 6644359235) (lf 6644359235)) (node (lf 8265136760400524181660) (lf 6124994647185017716744) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3408183) (lf 7010510435711887654948) (lf 3408183) (lf 3408183))) (node (node (lf 3422871587) (lf 9150422815860589019164) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 8412724223781565628506) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132901) (lf 909828288926007304) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424613) (lf 1044953871946678310) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 118759605223466) (lf 155653)) (node (lf 11476967587) (lf 918820091662532636) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 125358956118106) (lf 57729796874249) (lf 57729796874249)) (node (lf 1044961022799544484) (lf 7231979435594699227144) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 109960827576452) (lf 954857684640038923) (lf 8560289157077627813956) (lf 109960827576452)) (node (lf 90673421238059478307651596) (lf 954857684774584364) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 936831193717538838) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1044936278015803404) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252833928) (lf 15436177494) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653869361651925158) (lf 15436529718) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832836821) (lf 1130507971886301232) (lf 14832836821) (lf 14832836821)) (node (lf 3293443) (lf 7010483408616565243930) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 1117002666804314136) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 8265096220299510841420) (lf 14161584323) (lf 14161584323)) (node (lf 6510338079) (lf 7674521149379438624776) (lf 6510338079) (lf 6510338079)) (node (lf 3506491) (lf 8191102056431446442020) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335431) (lf 3391869) (lf 8560172052492199690288) (lf 1335431)) (node (lf 11611185285) (lf 1026906483659030556) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035269) (lf 138001460928574) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 7674755336560062316552) (lf 1908841) (lf 1908841))) (node (node (lf 95118293082253) (lf 12214919222) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 8412724198492798189612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966989007) (lf 1130517866014703642) (lf 14966989007) (lf 14966989007)) (node (lf 974935) (lf 8191075027137100775446) (lf 974935) (lf 974935))) (node (node (lf 1745053) (lf 15301640203) (lf 1745053) (lf 1745053)) (node (lf 11584834533905444192282) (lf 8412670162993851039802) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136354476007636) (lf 138003608961118) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244301) (lf 118759605092378) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 704536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681079912863791333380) (lf 8412724216084984234060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348640) (lf 7305631303900850290696) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260743) (lf 8560145024297365651492) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 102263641554968) (lf 891820490707484740) (lf 9463472261)) (node (lf 3288653833) (lf 15436316700) (lf 3288653833) (lf 3288653833)) (node (lf 50032947060803) (lf 1130517864806744072) (lf 50032947060803) (lf 50032947060803)) (node (lf 1117020816129425608) (lf 7674521151578461880332) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695889) (lf 109960223178824) (lf 1695889) (lf 1695889)) (node (lf 3691405331) (lf 7527172402059630149686) (lf 3691405331) (lf 3691405331)) (node (lf 114912724066449) (lf 1130494776941264932) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410315186360) (lf 828759098526138390) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 819742003734659206) (lf 954848888546885656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1432179320012849182) (lf 9150611983537613340730) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 120410684874907) (lf 1130517868967493702) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 8560036935707285307424) (lf 3490073) (lf 3490073))) (node (node (lf 10671579287) (lf 7379472334386467536924) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 8412697198885266473044) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709622460577) (lf 8560027915313891016712) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244369) (lf 7231916401692590342182) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 819740903416971292) (lf 127557845844072) (lf 1237127)) (node (lf 102815948431523) (lf 102266124582956) (lf 102815948431523) (lf 102815948431523)) (node (lf 51132727140427) (lf 1130514566540247052) (lf 51132727140427) (lf 51132727140427)) (node (lf 860241) (lf 8560027917512914272268) (lf 860241) (lf 860241))) (node (node (lf 2214731785) (lf 116557561380948) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 116560447045686) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151123) (lf 1130512369261789222) (lf 5839151123) (lf 5839151123)) (node (lf 140754267504860) (lf 7674728322658879438870) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 85231410240267290920763402) (lf 1116987273641295896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17248428193) (lf 1026930672914841672) (lf 17248428193) (lf 17248428193)) (node (lf 6241755165) (lf 6272523563778688778248) (lf 6241755165) (lf 6241755165)) (node (lf 3260711) (lf 7674737335355692335136) (lf 3260711) (lf 3260711))) (node (node (lf 10805829789) (lf 1035927980322766876) (lf 10805829789) (lf 10805829789)) (node (lf 127007486189767) (lf 14630469718) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007331) (lf 828759097586614280) (lf 15504007331) (lf 15504007331)) (node (lf 3211615) (lf 972885282792177702) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 155659) (lf 3391859) (lf 855785096081817648) (lf 155659)) (node (lf 12013854883) (lf 1035940074950852636) (lf 12013854883) (lf 12013854883)) (node (lf 12101532530700077006856) (lf 1035953273653985376) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108608643239) (lf 8560145008904202862600) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 352267) (lf 1116987274648551468) (lf 999917877820375110) (lf 352267)) (node (lf 97318390292621) (lf 1035944474071171116) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1130531059885998102) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 8560181039900245147660) (lf 2056371) (lf 2056371))) (node (node (lf 1269907) (lf 1008926172627337306) (lf 1269907) (lf 1269907)) (node (lf 9076653868811560468630) (lf 109963645616186) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 1130517867491098672) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 6272631660065350516762) (lf 3449251) (lf 3449251))) (node (node (lf 33537051025421) (lf 1026932871938015256) (lf 33537051025421) (lf 33537051025421)) (node (lf 15235342531) (lf 9150539935839179931724) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195727) (lf 6051225685288554807304) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309885) (lf 8560054952304818077732) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1597579) (lf 3506557) (lf 8560181059691454447664) (lf 1597579)) (node (lf 1026915284114751620) (lf 8265123215508996046876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 1130488177992351752) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032805) (lf 8560226073697495678984) (lf 8121032805) (lf 8121032805))) (node (node (lf 112711552835717) (lf 918836587893719098) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 1035953270164324396) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1130496975696117792) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 828752501456273430) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238247673875) (lf 1884171) (lf 30238247673875) (lf 30238247673875)) (node (lf 102816351084699) (lf 1026922976333447226) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 1130514569895690302) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 7674737332057157451802) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 14630469656) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 1035953272311808076) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025212121) (lf 8560009900915381501960) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457353) (lf 7674737337554715590692) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1155205) (lf 116557292929048) (lf 999906881764573252) (lf 1155205)) (node (lf 7046832165) (lf 7822239236948668891180) (lf 7046832165) (lf 7046832165)) (node (lf 1486237360089219082) (lf 1044909888193232904) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 893029) (lf 6272586616372495335436) (lf 893029) (lf 893029))) (node (node (lf 1302663) (lf 13422878792) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 9150485880549023481910) (lf 1466515) (lf 1466515)) (node (lf 8265082710607389065360) (lf 1130507971080994852) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056411) (lf 855785094336987158) (lf 2056411) (lf 2056411))) (node (node (lf 819742003734659206) (lf 10469212184) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292335) (lf 918844280918343752) (lf 12819292335) (lf 12819292335)) (node (lf 9224362949183415074970) (lf 1130517869235929162) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 882806692772347936) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 8043555121041219354652) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 8412724220483030745172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 7305658325498614562824) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3391829) (lf 855785095410728998) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1677795333) (lf 954848888546885639) (lf 972886383914434622) (lf 1677795333)) (node (lf 837765199746654346) (lf 8265042159511796252716) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 42336231399437) (lf 1130488178931875862) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047094321) (lf 828759097855049740) (lf 7047094321) (lf 7047094321))) (node (node (lf 5436088337) (lf 1026937272601968724) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 1116992771199778870) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 1130525563401519142) (lf 14295916691) (lf 14295916691)) (node (lf 210014640521278) (lf 7674737329858134196246) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 102815008792731) (lf 1116992771199516696) (lf 102815008792731) (lf 102815008792731)) (node (lf 140750240481440) (lf 119860189937736) (lf 140750240481440) (lf 140750240481440)) (node (lf 14832853149) (lf 7305541231908302716936) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 8191291205416773091360) (lf 3195179) (lf 3195179))) (node (node (lf 15100813469) (lf 7822257242551085383708) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177416278150) (lf 15033172054) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 107598678076773038304280612) (lf 7674638242969750470664) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408225) (lf 972886382303821862) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 999900284157935664) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 8043735265026314502172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514274869385) (lf 136354475212896) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008828350631) (lf 972885280778911752) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 954863185889493046) (lf 999917878491463760) (lf 1400971)) (node (lf 130303739125901) (lf 1026915279752052780) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132676) (lf 765696606900404250) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1126035161941164210) (lf 828747003898052630) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013723795) (lf 1026943869671735392) (lf 12013723795) (lf 12013723795)) (node (lf 2039993) (lf 8043699252721969889338) (lf 2039993) (lf 2039993)) (node (lf 12618104419007622332438) (lf 138001461477438) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3383707) (lf 7231871359099246788634) (lf 3383707) (lf 3383707))) (node (node (lf 10478164998020239958028) (lf 1008922871206674456) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1613893) (lf 126457528107084) (lf 1613893) (lf 1613893)) (node (lf 123160269373598) (lf 7231817306008113594376) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178821) (lf 7453277329477995986980) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 999917876343980080) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 9150566931048665137180) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906121) (lf 1130496974085505032) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121032777) (lf 5682272791614206427148) (lf 8121032777) (lf 8121032777))) (node (node (lf 7527046280383705464964) (lf 981886982408585274) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1117019162968784940) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 1130507970812559392) (lf 53331750395921) (lf 53331750395921)) (node (lf 1693419988264583272) (lf 8560027923010472411158) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47832447000599) (lf 16643981319) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126002723126591642) (lf 8412697184591615311930) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 50033349713947) (lf 1130525565012131902) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 972867690203217952) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 15033171992) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1117019165116268620) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490649) (lf 828752500516749320) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244363) (lf 972891879727824932) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1613957) (lf 119855827861528) (lf 999907981276201030) (lf 1613957)) (node (lf 1333122667527847944) (lf 9150404810258172526636) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 120410416439491) (lf 1130493675819008012) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315693613) (lf 7453178237092054122508) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695903) (lf 112159246434380) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 8265060179407863906358) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229187940496) (lf 1130517866685792292) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 761917) (lf 118759605059606) (lf 761917) (lf 761917))) (node (node (lf 1261025489527685128) (lf 900814488306286616) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819308705) (lf 9150503904843137646664) (lf 12819308705) (lf 12819308705)) (node (lf 6241869909) (lf 138003206504528) (lf 6241869909) (lf 6241869909)) (node (lf 3522845) (lf 999900283084193824) (lf 3522845) (lf 3522845))) (node (node (lf 53328528793629) (lf 94568469331996) (lf 53328528793629) (lf 53328528793629)) (node (lf 8412670172896167501956) (lf 125358553464916) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9445746396616225063072) (lf 8191102041038283653128) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3539285) (lf 936849888703545382) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4899151881) (lf 126454307282972) (lf 972886384317087812) (lf 4899151881)) (node (lf 26941055131685) (lf 7822338316140471222316) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140365) (lf 1130496975025029142) (lf 51132727140365) (lf 51132727140365)) (node (lf 974931) (lf 8560081960708442816524) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 14228217940) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 9150566945342316298294) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1130507971483648042) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 7674755344256643710998) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 1116994970222805016) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033730115) (lf 1035953272043372616) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 8190984947447971807240) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 6272640672762163413028) (lf 3391789) (lf 3391789))) (node (node (lf 2617548835) (lf 8412553052910864777244) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 1117018059967332438) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474425509) (lf 855785093397463048) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539297) (lf 8191291208715307974694) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 7305793455477668479024) (lf 1335429)) (node (lf 10773348923200854310916) (lf 116558702215196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107668906183) (lf 16644882552) (lf 128107668906183) (lf 128107668906183)) (node (lf 1044962122311188646) (lf 7674737322161552801800) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 80999653353768227677749252) (lf 1008906381149601846) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 8265123224305089069100) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 1130507970409906202) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 6125039690877872898070) (lf 2023543) (lf 2023543))) (node (node (lf 14295474323) (lf 15033524320) (lf 14295474323) (lf 14295474323)) (node (lf 32439015923739) (lf 112162668904506) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762026697) (lf 114361558278224) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260681) (lf 8560081968405024210970) (lf 3260681) (lf 3260681))) (node (node (lf 14832345243) (lf 1117009263874179096) (lf 14832345243) (lf 14832345243)) (node (lf 55531042086981) (lf 8412697194487219961932) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 6125039683181291503624) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 891813892295540772) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 9060401163) (lf 936853188446388286) (lf 4630585349)) (node (lf 1035927981531652230) (lf 9150593952646429409308) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262138234951729288) (lf 1130507969201946632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 6493929530858903093260) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187979) (lf 12482723847) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 8043618185729653817398) (lf 11879686289) (lf 11879686289)) (node (lf 114912858317001) (lf 936836691275677728) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303956185305) (lf 972868789043773462) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 84023517438318590189256710) (lf 774704900767711256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1423171021246398492) (lf 8412724206189379584058) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 121510733439179) (lf 999906877268279364) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227927) (lf 828753601639006240) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 136354877866008) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 126458064978004) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890961617) (lf 7453223270889304653832) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391821) (lf 1044953871812460580) (lf 3391821) (lf 3391821)))) (node (node (node (lf 188423) (lf 15436144664) (lf 118761215950928) (lf 188423)) (node (lf 1342096881098178570) (lf 8043618180232095678508) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 981896882577490058) (lf 138001058463756) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906480301) (lf 828752500785184780) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140957193) (lf 13690830859) (lf 1140957193) (lf 1140957193)) (node (lf 1466533) (lf 9150503894947532996662) (lf 1466533) (lf 1466533)) (node (lf 5704933443) (lf 101166210785318) (lf 5704933443) (lf 5704933443)) (node (lf 2056413) (lf 8191210135125922136086) (lf 2056413) (lf 2056413))) (node (node (lf 50029725442067) (lf 1008900880973791256) (lf 50029725442067) (lf 50029725442067)) (node (lf 17248542881) (lf 116561655005256) (lf 17248542881) (lf 17248542881)) (node (lf 6510321741) (lf 138004280311912) (lf 6510321741) (lf 6510321741)) (node (lf 3277089) (lf 7674728328156437577760) (lf 3277089) (lf 3277089))) (node (node (lf 10625473221738958618640) (lf 7822239228152575868956) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1468220762355195910) (lf 136353669906516) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15504023779) (lf 7305676339897124077576) (lf 15504023779) (lf 15504023779)) (node (lf 3359067) (lf 7231979452087373643814) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900799099506311300) (lf 900814488306286603) (lf 8191291225207982391364) (lf 900799099506311300)) (node (lf 59926403964941) (lf 8412634126500250615852) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 1130507970141470742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 679987) (lf 909828289194442764) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 123154362794070) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841255) (lf 9150593966940080570422) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531287651155091524) (lf 1130517867088445482) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 3227907) (lf 999917874599149590) (lf 3227907) (lf 3227907))) (node (node (lf 8043492070650799079562) (lf 1008916274136809496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5570650179) (lf 1117019164847833160) (lf 5570650179) (lf 5570650179)) (node (lf 1826911) (lf 6493929528659879837704) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 7231871364596804927524) (lf 3424567) (lf 3424567))) (node (node (lf 6644097059) (lf 8412616103305648078876) (lf 6644097059) (lf 6644097059)) (node (lf 57729259986953) (lf 1035951074228043866) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474179749) (lf 936849886690279432) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457381) (lf 8560289140584953397286) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 1044936280029069354) (lf 286725)) (node (lf 12013838499) (lf 8043699236229295472668) (lf 12013838499) (lf 12013838499)) (node (lf 12101532530700077023300) (lf 9150612001129799385178) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1062975421309026468) (lf 7305766411889671651336) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1138699) (lf 94567060389932) (lf 7674755370644922777670) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 8043735273822407524396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871693) (lf 1130517865746268182) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 7674728317161321299980) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1106006) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 136351656640566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368581) (lf 1130511270421233712) (lf 14564368581) (lf 14564368581)) (node (lf 3318163) (lf 7674566195271317061658) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 954875276826345496) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 8412670172889455689804) (lf 15235326147) (lf 15235326147)) (node (lf 6376087639) (lf 972859992011096072) (lf 6376087639) (lf 6376087639)) (node (lf 3522875) (lf 8560036937906308562980) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 3416479) (lf 7453376415266868084784) (lf 1597575)) (node (lf 15369347237) (lf 126454306881564) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 138003608412254) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032805) (lf 972888579313844232) (lf 8121032805) (lf 8121032805))) (node (node (lf 112710479126669) (lf 12214951990) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 1035951071141036076) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 1130525562596212762) (lf 13893198023) (lf 13893198023)) (node (lf 974903) (lf 8560009908611962896406) (lf 974903) (lf 974903))) (node (node (lf 1745029) (lf 15301959780) (lf 1745029) (lf 1745029)) (node (lf 105015911276715) (lf 1035944475010695226) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354006204616) (lf 138004280049768) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260685) (lf 999900282681540634) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 136347495612440) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 1035951073288519756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600452128) (lf 7674566185375712411656) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293511) (lf 7305793448880598712356) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122437) (lf 109960223064088) (lf 909834889216999492) (lf 1122437)) (node (lf 7046832167) (lf 136349911810076) (lf 7046832167) (lf 7046832167)) (node (lf 12175256454401242972170) (lf 138003205914632) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 136355080093896) (lf 972859992279531532) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302667) (lf 981894679258415176) (lf 1302667) (lf 1302667)) (node (lf 1499315) (lf 7822320307239519846454) (lf 1499315) (lf 1499315)) (node (lf 123709085556881) (lf 1130496975964553252) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315055288) (lf 7231916392896497319958) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86871553228934) (lf 981870486713761816) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819325111) (lf 15436562490) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 999907976779907142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 828759099197227040) (lf 3522841) (lf 3522841))) (node (node (lf 12819095707) (lf 7527046286976412385308) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 1035947775290458196) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345441441) (lf 6494001586253917896712) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260753) (lf 7305703377987562766374) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1368199) (lf 900805696441352220) (lf 1044957171689521246) (lf 1368199)) (node (lf 102816082649251) (lf 9150422824656682041388) (lf 102816082649251) (lf 102816082649251)) (node (lf 59928820162635) (lf 1130517865075179532) (lf 59928820162635) (lf 59928820162635)) (node (lf 663601) (lf 828753600296828940) (lf 663601) (lf 663601))) (node (node (lf 3288473609) (lf 981901276059746388) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 9150539923744552026166) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586627) (lf 1130514568285077542) (lf 6107586627) (lf 6107586627)) (node (lf 974943) (lf 972885281718435862) (lf 974943) (lf 974943))) (node (node (lf 85232590831888008332066826) (lf 918834384642424856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104465954111648) (lf 13422477384) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101305051) (lf 6493884492663606050824) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 972886381901168672) (lf 3309863) (lf 3309863))) (node (node (lf 15100813471) (lf 100066027552796) (lf 15100813471) (lf 15100813471)) (node (lf 927851487757353094) (lf 1117012562409111638) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1035953273856082082) (lf 7231916385199915925512) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244383) (lf 8191237165519779430438) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 882806693846089776) (lf 286739)) (node (lf 15235080355) (lf 112160655638556) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614661) (lf 125359358771296) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805324288199) (lf 7305793433487435923464) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 614411) (lf 900819990092513334) (lf 1044953874094161990) (lf 614411)) (node (lf 130304007577771) (lf 116559775957036) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301325) (lf 1130491477735243802) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 1044953870201847820) (lf 1859795) (lf 1859795))) (node (node (lf 1466515) (lf 14630469639) (lf 1466515) (lf 1466515)) (node (lf 1515703) (lf 9150485882748046737466) (lf 1515703) (lf 1515703)) (node (lf 52232641372183) (lf 999895882152001584) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 6493992588950267789338) (lf 3482023) (lf 3482023))) (node (node (lf 33537319477261) (lf 126457528025112) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161633475) (lf 981896874993303628) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195679) (lf 6125012661583527231496) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277119) (lf 828759099465662500) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 3539325) (lf 8560199074089963962416) (lf 1335443)) (node (lf 1368103) (lf 8412697168098940895260) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 1130491476527284232) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121032777) (lf 999917873659625480) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552966797) (lf 954865384644313146) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 125355869110316) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 1130500274231050272) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 7231862349700968775702) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830433718291) (lf 1884299) (lf 47830433718291) (lf 47830433718291)) (node (lf 1126004372998078634) (lf 12482953274) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52233044189211) (lf 936853183950094398) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211535) (lf 6125057710773940551712) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 1117012562409111576) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 125358016593996) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025212113) (lf 6125057697579801018376) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490121) (lf 972886382169604132) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074117765) (lf 116557561364504) (lf 1044942878038360132) (lf 11074117765)) (node (lf 7046733833) (lf 8264961094718503436332) (lf 7046733833) (lf 7046733833)) (node (lf 113813212455107) (lf 1130531058946473992) (lf 113813212455107) (lf 113813212455107)) (node (lf 893005) (lf 6493947545257412608012) (lf 893005) (lf 893005))) (node (node (lf 1433735) (lf 13422911560) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 7822338321638029361206) (lf 12550856883) (lf 12550856883)) (node (lf 941365585509941392) (lf 1130511269615927332) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056379) (lf 882806692101259286) (lf 2056379) (lf 2056379))) (node (node (lf 18143619768329) (lf 1116978477548142616) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292319) (lf 8043699260418551283784) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956382669815962) (lf 999910175803162698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 891813892027105312) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 8264916049926136627228) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 1035951073825390676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191840) (lf 7453232278088559411208) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424597) (lf 882806693175001126) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899020805) (lf 954848888546885643) (lf 8560181067388035842110) (lf 4899020805)) (node (lf 837764100167843978) (lf 8412616112101741101100) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51132727140421) (lf 1130491477466808342) (lf 51132727140421) (lf 51132727140421)) (node (lf 1657384043480219696) (lf 7305703363693911605260) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 5436219409) (lf 126458065379412) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 8412697182392592056374) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569923) (lf 1130531060959739942) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 972886381230080022) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407194837147) (lf 954865381221548056) (lf 120407194837147) (lf 120407194837147)) (node (lf 140749837828256) (lf 9150566955237920948296) (lf 140749837828256) (lf 140749837828256)) (node (lf 15101305045) (lf 7453115184498247565320) (lf 15101305045) (lf 15101305045)) (node (lf 3260715) (lf 8560226086891635212320) (lf 3260715) (lf 3260715))) (node (node (lf 15100813457) (lf 837755298369716252) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177349128326) (lf 1117015860944044118) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 107598678076773038304034852) (lf 972874285662470152) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440993) (lf 8191246172719034187814) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1044936280431722544) (lf 1106053)) (node (lf 1351717) (lf 8265096193911231774748) (lf 1351717) (lf 1351717)) (node (lf 119311039013063) (lf 15436906596) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805189808295) (lf 8191237149027105013768) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1663115) (lf 100064618528822) (lf 1044953874765250640) (lf 1663115)) (node (lf 97318390243469) (lf 126455380623404) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 1130496975293464602) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991349) (lf 7010456384819777716246) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 126458870685792) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 8265060181606887161914) (lf 1531963) (lf 1531963)) (node (lf 12618104422856248573974) (lf 108864000139334) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3178761) (lf 6494019610548032061466) (lf 3178761) (lf 3178761))) (node (node (lf 10805813403) (lf 1026937269984591896) (lf 10805813403) (lf 10805813403)) (node (lf 55531042021443) (lf 13690912844) (lf 55531042021443) (lf 55531042021443)) (node (lf 1008928926708908190) (lf 7305604282303086018568) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195205) (lf 972874287541518372) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3441023) (lf 1044953872617766960) (lf 1089541)) (node (lf 819750800901554310) (lf 8412724189696705167388) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262142083443769540) (lf 1130500272620437512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835916005) (lf 6051207673089068548108) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7527046286980976582794) (lf 1008908580172857402) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 401453) (lf 136350985551916) (lf 401453) (lf 401453)) (node (lf 6510223433) (lf 1130511269347491872) (lf 6510223433) (lf 6510223433)) (node (lf 1693419988264583272) (lf 6494001593950499291158) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47832446984211) (lf 16644104312) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094124077) (lf 1035947773545627706) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955625001034) (lf 1130531062570352702) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326223) (lf 8191093047033168429088) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 126459138834456) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 136353133035596) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025179297) (lf 7010501413119470108680) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260747) (lf 8191291207615796346916) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221798021) (lf 119856096296984) (lf 1044943977549987910) (lf 13221798021)) (node (lf 1333122667527831560) (lf 7527109346167288709164) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 8043708269824413548682) (lf 1130494775330652172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 828750301761896460) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695919) (lf 981896878281670732) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 8412634131997808754742) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 1130525563267301412) (lf 1728595) (lf 1728595)) (node (lf 1711431637323710524) (lf 999900282413105174) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 153933775577096) (lf 918828887084204056) (lf 153933775577096) (lf 153933775577096)) (node (lf 17248542905) (lf 954873077937373256) (lf 17248542905) (lf 17248542905)) (node (lf 6241869901) (lf 999913474338046032) (lf 6241869901) (lf 6241869901)) (node (lf 3178785) (lf 1044936279357980704) (lf 3178785) (lf 3178785))) (node (node (lf 53328528777241) (lf 9150359765465805717532) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630279) (lf 9150611997831264501844) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 8560036922513145774088) (lf 1859683) (lf 1859683)) (node (lf 3359063) (lf 118759605190694) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760533807327459983364) (lf 10470088732) (lf 8191246189211708604484) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 918828887755554860) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458639373) (lf 1130500273559961622) (lf 51132458639373) (lf 51132458639373)) (node (lf 974899) (lf 855785093665898508) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 1117009264881107028) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 8412724203990356328502) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879364) (lf 1130511270018580522) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3187075) (lf 972891878788300822) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 918844280247222296) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 125357748158536) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 8559919828922833928200) (lf 14832803997) (lf 14832803997)) (node (lf 3457325) (lf 6494001601647080685604) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 1035930179346055196) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1884246) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497681061) (lf 882806691161735176) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375461) (lf 8560226090190170095654) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7674728336952530599984) (lf 1597573)) (node (lf 11611185315) (lf 9150539909450900865052) (lf 11611185315) (lf 11611185315)) (node (lf 119310502125705) (lf 137998105485324) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076843046387410583718) (lf 972886380290555912) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000833945388945089052676) (lf 1008906381418037302) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 1035947772606103596) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 1130511268944838682) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 991351) (lf 828750302432985110) (lf 991351) (lf 991351))) (node (node (lf 1745043) (lf 1117015860944044039) (lf 1745043) (lf 1745043)) (node (lf 11584834534455804051498) (lf 9150503897146556252218) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136904298930377) (lf 138002669437008) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326217) (lf 855785094605422618) (lf 3326217) (lf 3326217))) (node (node (lf 10805813389) (lf 119852807929880) (lf 10805813389) (lf 10805813389)) (node (lf 55530505150469) (lf 1035947774753587276) (lf 55530505150469) (lf 55530505150469)) (node (lf 53332690051153) (lf 6493974564656153624584) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162439) (lf 936849888569327652) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 85770966892568) (lf 118760007991358) (lf 2483134469)) (node (lf 3288653861) (lf 1035953269090582556) (lf 3288653861) (lf 3288653861)) (node (lf 8560262142083443769480) (lf 1130511267736879112) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020816129425608) (lf 828744804203675660) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187975) (lf 12483354682) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 1035930181090885686) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085573325) (lf 1130517866417356832) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956054201) (lf 8560036930209727168534) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84023517546408279848181766) (lf 819740897712504856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564735) (lf 123157785346106) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 1130525565414785092) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 7674593220167616217120) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 16643981336) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 14227783764) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890961569) (lf 7674584199774221926408) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457357) (lf 8560289139485441769508) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 1105944) (lf 999913478834339920) (lf 319495)) (node (lf 1342104577746755594) (lf 8264979109117012951084) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 981897982089117834) (lf 1130507969470382092) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 130307430383788) (lf 7231862344203410636812) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 2214731789) (lf 13691347020) (lf 2214731789) (lf 2214731789)) (node (lf 1515685) (lf 954863182332723254) (lf 1515685) (lf 1515685)) (node (lf 5704933395) (lf 138001058676774) (lf 5704933395) (lf 5704933395)) (node (lf 2105581) (lf 8560145016600784257046) (lf 2105581) (lf 2105581))) (node (node (lf 50031738724379) (lf 1026915279751708696) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416589985) (lf 9150539933640156676168) (lf 12416589985) (lf 12416589985)) (node (lf 6510321693) (lf 5534653800828964536328) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 972885282389524512) (lf 3309861) (lf 3309861))) (node (node (lf 87046200935750735069642768) (lf 8043600157037493141532) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1468220762288046086) (lf 1008926169741606998) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 15369789635) (lf 972870987127537672) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 8560145025396877279270) (lf 3391835) (lf 3391835)))) (node (node (node (lf 900799099506311300) (lf 918828887084204039) (lf 8560226106682844512324) (lf 900799099506311300)) (node (lf 26941055082509) (lf 1035940076024594476) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 1130511268676403222) (lf 114912724082885) (lf 114912724082885)) (node (lf 13651122103079349665842) (lf 936849886958714892) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879587985) (lf 123151745466379) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 1035953270835413046) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368595) (lf 1130525563669954602) (lf 14564368595) (lf 14564368595)) (node (lf 3252619) (lf 1044953870872936470) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539944263818) (lf 1026930672914726936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6644392003) (lf 136352864600136) (lf 6644392003) (lf 6644392003)) (node (lf 53332690034775) (lf 828744803935240200) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522871) (lf 7305658340891777351716) (lf 3522871) (lf 3522871))) (node (node (lf 3422904355) (lf 109961632350236) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874309) (lf 123159932829786) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307497435301) (lf 118759604944904) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506533) (lf 972874287944171562) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p38613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46d40d8810900ba038413b808d1116472406c80bb0e621bfc39e81410cce347c25284a31a4a143c68c51c9820246de3338d1ea36b326c8c3c197230d340e00590db1a0546be023807aa323128406c50dba33a45f415880670dba1b3c36682f706aa45a41a88237018e03540d381cf038e007401981f30406069422f90db232232bc64c8c5b199233c46888d0b030e14cc13d89cca32301748c891af236a09d413b8c54a35f01748db8cd2a3231b740d286cd18b2331c64b8cad19f633fc13f81870a66273286dc1cb018e45f48d78c7480170ac4033800b0406464436c90db03820dba8e3d1bf0175469e8d380baa38b203c39e51bf8e7a203c39851a78e6643cc09d50db856246ac0058203009e02448d380670db21b3c1a880d906de0b8c18091a1237608e48df8c9b1a06019c344868121b6186425183e500fe47041288d26a1b7019c309807b18f6017408490db01ce02ec68c87310dfe1cf40a086670a1e347c2528d24a1b71b3462091c10942129486d8c4b2387143c5f251c18cce31128dfcc7b0362326a8dec1b1036a322a8ddc08b011a325a8d6c091033e45b239cc81f0e71002e00582b100ce1a348d68236a36701748c151b18a1e05028d4c2b100ce464617b823680171b6c1588091234e0a7c366801d005e00cc8c091b3018203540d381cf038202d4058845f08c2061400581cb2351002e017918103e6007436d82b1234e0a7c033808d2362017400591b71932344468581090a66112c8c88166a37320043a651b7849609d48da807b188546d604686cd154209743b686fb0e5e02ec0758c8f0a66330a005ccc9192232a466b8cd3021203ac00551b38562019c367835105ee46ac03d8ccb1a06092c61d51b18db60ac48d3829f0d9e46bc1a882f7060231ea8d7c02f230200cc36680d5039e072c22f8c7718e231b46418c8b04ea14cc55051a9a35231d28d6c2f705c146ae36c80f306dd46a66568cf1192e33fc67d80eb01160424005c5330015469e367820b04e146968ca8756a34706c409d51a18332461a8cfc8210e95467636d86cf05420a9404a82af2331466e1529199840a09c28cbc4a90b35465640f879ea3271d2c381c8210e5d002e0b3874b0e9a1bec381872f0f6e02ec0058446a3231d3440087b6a31f1d5c0ef518d81d6462a8aec6d922b9462e0ee9189817645be8b78756a30f1b3c366817f812605fa8c2c68d0d020194033830922d5460e08480bb0e5a1cbc39886f70df61bfc3ab874b0e7a077c0b3857f027946060e39154a2ff042c0a2517d8d9e45d604a9174a1cb120c22d4767812e4392383c7070ecd45ee022807aa2f30be40a2517781ea0afa8b8c6cf0d9a45c28bac2af04d945ce215915ea2e3044c0c1516f903e1cb28b6c04d016145ae36780cd019e0d428b4c6cf22cf03048b2c0c306a1458e03382b122c3080c11b515f80c60202403c0670562080c11c470f8e1e201a8aec0fb06dd456e36d86890092012c30344278096109a8abc6dd0d16455a8acc0f900f5455e1df850aa2ab1b3c36691538126060a8a8c4ab0b35453e25b862f222145361dc877f8aea142a389c7130efd083e106820f0d2944662bc91188d7313e43e986b90e231c4440d514b8abe075c2d25149814e127a0c9c15f0325451e40887158e2a20c48a2c69f0dd945063569140a2871ab4378914186261b1a89fc207006944f62d2869b09b21fbc3e784f8a2771c544189136a2730814027822ca26f1a9c376477990661de289ac0d70b3144ce2d191318f9a209c3f6512f8d2e1ae2896c56b0dc944ae26c9116a25304d417751278ea21f3e40b87ce8e8b1c443a2512580ea361a891c05304591e163f187f30f0944863e587dd90661f723bec1ed0ba91c36386877d05dd447e3e587d790661f5a88ec695223700bc01885e683d715e405381eb034944660f480a70349445e3549115826a144a889c2ad04d5444635a910f8b46135640a88170fdd132e26580c509a9443630086e30a15442e34d84d909ed442600d80310799441e1988335012a0814157826aa20b018c07d807aa207018c21a8080a203025c253838908bd43fe71483f91c3d43f637786ca866b1b3c19a50fb818203142cb50f9818a03540f850f780d20f9a87ac06301f201f2879c8010e7d182e305860f0d2943c616482e0a1df032c0688034a1db1a642f790eb8dae1fec40b8828840f081c1048694a1d301a425383e6a1cf025c62590e58952117a871c11109e5438637886ca8d931aac36450df81f24376031807aa1b714b486290c2a1b3042c09450d78ae2127a86ac063086601fa869c51f0d95434632e86e4a19f129426950cd8c92190c35586c70db21a52865c063085a01fa2e4c5c90b821b92864c5b90b5e1b92863c4a509a603042cb50c3988614cc62545b1838607c437985b10dc9165604b8383218516462ca80d50b2143160e185bb094a165a1f4c0630946106c1f4442780c603f4213807ca18711fc2508456a18308ac1118034a17f1a2c85ec5790dc942ee4198822a1731a5c35b85ed216f204c3fcc8270ff11dde36b8777101220aa85ac68b21671974858c5710dc942be3498685038a071c18350ad8aa614e2855c4c109920362854c811214f20cc41850a58d2e1a8435c50a38d2e428635186b889db13ac2768034a13f154c2bf909d89c214da35ac6970d69) (ReplayFast.packedGroup 6 0x1c9292cc1090275495e2a984e10afe14e292ac0672475491e8b482530dee20628b4c69722d1490e36d86cf054a0a8c1538270a4671b3c9214ca5828a0c3c6524783904e1e0a8e2c05b01ca06ac0ee813b238a1d6a3b7c8010edd32966528d03028a1a343409225060d32960a286d9246632649238ca5185a091464d8c9324a70bdc1b64ca5a4663264031804700f603f43338ca4a48f491c616924f80c6011c8ac5247a46632641259246a473018c91c5233a46605143468681249e49461878306a49f05143468681249e0c3c182524f828a0bec64d524b8f921e4439547718ee21fa43945247a48e326a8f9c09101ea0a5c8f9524384160ab413847058ee200543f48704917f0aa411b46b78d6e1dae36b8813104e209237bc8090ed5051637b88bf0d9a1b3c0a280931a0604340c09155032e07249219235249649340a786eb198549363758c4aa497322c925834115d5492e36683410b0e2bca0a2c8bf0dee0cfc36c814518da490c9258c2d00c6011c03d80fb01f20db2925c14f1936323c1af8c990496491e16f8c90a4870d044b55235818203348d741458dee01940858145039a48d245fd243249631b49238ca7039a1b3c45f814aa48f1b3436792471671492e68192430dee04348aa81c924931bac64552478b0e2cba921c6cf158225cc09a8b2e8d731a5c26d85550d711c4638887d2a4770aa48b051fd89aa16928b5c23f199945a634f86b68def48ec16f86f68dff020466d46f78d1a0b848b48355244a45ac1a986ff23fa1bdc64c51698d1a0b843668c9d012604348aa80cd039245a49218d34a48b20d43efc8270fbd490620c84cea2d3490464e835522d21bfc647814f235e30b2920c6cd0d9e0434912818122aa49040cb8121018232d403d814f187948ee91d8d14a48726b42c389a4902b205c40a47358e6a02ea920cc9d1a0631f291fc35923391bfe37f922518d948f63ed87f310711f3641387cca477489464d523981f646ba91bc27119e948d63758ca6a4670d4c64d523183da0db2917c6a50b061bb2915c0930d9e48aa916c1c706a148ae137826d005e034c8aa51a1837a4682914d1ad06dd340e0e28d02a393024c36686cf021a066c0c051b785820d0419051ad81e646b28bcc2b5001645e466f823f048a091c6658c3b1a4e46dc8aec0f922b946de86a91b6a187430c61651b180ba33fc67c91c9037246c28bcc2b522f2020217cc6cf03960be41a85227849633128f1c0f123c548960869180a2db0304063916ca2f3480c9129179034e488a8bcc063034e489c00d835522f2486a913c06321be486c17c916900f5489690181a70d9a1b3c5508a65048a05846169223821a455290dd1fd18da06a4637521380be481639980baa4070ad437b4ccf84ba1bee05d87030ed91bde040805f240603ac37d9205011e02ec39686f70e42486c01b80450092012c8ce917d23f608fc62a8ccf08da02828fdd21323f6316290dc6fb00c601ec1879168a40b1bec902866724354816031800b0dba1b6c36686890d02188c9119205244a025c22f845b003e0e0c906849ea44b199c6a651038092440a902c0630dba1b6c36680c5019601ec00f80450092012c8ce849f08ba4814559522380161a04344862300c61b3407e807b0032007c0228049233a2acc90284a108bd48860e7859aa437018c36691011a9a03f420dc41b01051bee0409203048a03ac02f921b186a023405d872f0df61db415b921f83f24876046825ca4371b3c04a82af04da46741489214a4231b3467d910119f1480e040921106aa480a90cc6cd08b647fc2308039013d485e4078762a40b48146695215847e0914618521384fe09dc663521186aa018c908807b01fa199c65f5211809208fc654520f8eb64826407871aa40f01940a55203848a30ba8bfc6cd188644046204081810245c603286ff83960be48bf4081801645c437f86cd18e602040d581b9195633b48628ceaa2e31b3c043808b011a324c66c81c722e11bfe06d80e71866018c9044081801631cc02e80bb0e5a1cc437b86ff0eae1cf43d1808106aa32aa675c66719d1020602e9203029e30cc6758063008e020420f842b21ba339467180c1018a0dcc90383dea407480c02e86cd027a078c2ce85910b0633b2906c0f100f5482e0a781dca37f017405d91bf0281482607380e1186645ec62b5203820e042490152078d9a143c2cd8cec8f0320cc3c0520584e609d48be8cfaa4074604649520181aa0d428ffc6cd012e440422d8c63090635128fec1ab0362323a8fdc27518a947e6367868d0d0207041aa830906a147de4108722a17719fc36b90bb101520c637686d7217620c28facd4523d635628f9c04f016147c63b091ef90421db28f6c1ed06dd47ae25591caa3d306a40c391e78176027c8f2c72d103e1c828f1c091008a02c28f0c6cf168d439625090e48e171ea405d870b0e6d477e37f91dd8e6202ea8edc37323b302ec1ed873123af203c3d151d580be018467251d383e609c2872c0910d9a43928e8c6d906dd473e1bb91cd8a1e0f7a8e5c6cd0b3545c68aa82af005e09c286dc3770a661132681c09322e1002e005919d22fa436c6818cf2a393041c0849181192d340e00590db0db2340c1b751b58212469a681cd030016436c8ce82b10d9e07041a882e3060246d462e50d5809243528dacc7b00ce)) (q (ReplayFast.packedGroup 6 0x16c3668d512202117c6a483710706466290cc1c324f509e613c90baa39b069c05d8731101e1e8c8e652138a1e46fa8fcc06f24c233d493991bb03ee09728e2c06f00161b640e9836c9937053c8e24c21829e49623cfcd35039a31f237dc72d017502068728d2c80df1e7c04081cb193649cc0378ced1a6a329c6108cff0636308467f81f924e6329c04586faa33349f469f4c2181a6031c36782710e3708141208cd680df02040e58c2100de1c6c069824504824662037cc2124e601bc6498245193130866528081037e072c61086eb196930863cf81a700b6022c05d806f0e5a207c390808103961bac04580d3018e1b3c67a826d24d209cc9408c5e83171bac67a406f8f3e069c02d808b01761cc440787a30e5e20843d9876d0e961cb440f8721010206fc0e580d5018e1b340c5910108b6117c230837118420e0c25690e523f201bc6318187243101be045805b07b601bc1fb91e918c147e602d8cb924fa32da610c0c701aa1b3404081cb037e069c02d808b01761cbc410874b0eda1ecc0c5845f06e24404398880f0f46308465f8cb9191f0fec1ed4c21810206fc06386cd01aa072c0d3805b011602ec39788210e961db43d9818b08b61184880872d103e1f043758d311a5616841fd84ba8317022c0d386cd0d9e1cfc3758ce1246e3094696853316720974225844d06320c74373818a8e7f1b34367873f19691e7e04081bf0396326c93980d30d9a1b3c07280e701ba03a46478cb5198632bc6298cbf24d24394656873f99760c6c2998b388103020406980c70d9e31cc39f8c7504e208141208c708e7f02046398c9b19161cfc9398c6d011630840d380d300b61b34367879f190614cc59c86e70dd60c6418e8c7d23f231bc07280bb0e5e20843a5876d0f660974225844d0317195c008837d06fe42ec0c581668f3f49cc636808b034e0354063805b0d9a440422d845f19021184018801f06e20e0c63f803d07ee0f6c3cf87a3103e203c3ca8731074602ec27a80e501ba31bc628819f0251326e04081cd18e6091463b927318da073c63e824118e2497c63a831b0e7e022c0e18c6f01ca1bee0d3805b0df6098239fc0d3018e1b3c0f981f904e231d2040c68d0d0204ac040873f252a0cfc1869273048a484c6478c9b06be3262909c241048a0b9c0d3808b250e32bc93a927706360d143c7880124254a1e120824505ce070c94392979a4a0d7c688528781a64a1c18d919906be33cc92f8ccaa50f1b34367928715794a5639f8081252a32d41228d1506be341294ac0d30256020439f91f9048a32cc1a98caea527070c0e78cb4901b209c406867ea52307e418d928f84e6096a945cca70386323a943c6cf0b0e2aea8e8c35f19bd1cfe0408cab038633b4069812b23f21c6e3758ce081031c6c39f808123070d4c66f40818e361cfc0e98cdb0102474239fc0e524e6069c02d91830e7e1d74400873325151cfe8c192870e7e200439980e524e6069c02d928b848a326404580baa50f069c072814f03c6460c0e7927300b6091464c8d110212160c09e527184e645b28c1c1cf06a634948c182411995460e9398c9b0116053c07281a700b631748c1471b8e3632940d3814f01ca016c04591b48e37074c095927303a20394069805b0e36324c670928718ae4a3c0c2916d251649c466f86db05be0a7a945d26905224a2a947d28718ae49cc649814f01ca069c06980c70d9e462c18d8cd904e249a4102928ba44e336a943d2731926022c0a780e5034e034c06386cf030e07748c5875d0636200466c872704da09cc01c809ca4e3022c0d380d324d247cc66c8cc5063607dc8b682730df6096a8c5c10901164a1c0b2471ba4e6053c07281a700b60b9c64e808b0e3606148c5471b85ce48dc09592890e364a2c01c803b18be33348f9824524e14a2e9398c9d0212022c0e9812b03a2053c07280d5019a031c02d86dd0d9a1b6403b8717103e1bd400a837108be164469685d506ea0ddc6948d2b08220f9a38dd28924e63274084808b03a604ac0e8814f01ca0354063805b0d9a4a2c03b8717103e1bd400a837108be1644696859d0e354a2e06080c7006e00e401e8c5f251a34a238dd273193a022c07281a700b601dc38b871b103e203c37a875b002a077c1ba928f1a5148de06980c70d9e07cc0fc9236a513074c095927303a21b34944928b1a614a3e06080c7030e317c026928d891a02ca945c5910b6634ca944c3f101aa03341fd84011a5634a41c083e6a50f1b343a588210eb24a160ef92838b3a1642940c039030e027247fc6dd0db20234044808f195a316467d921121ca143c2e88cfd0b4223fa93fc05b007a100c03b51cd81aa031c3668d2d2202117c69583712399458606980cd22c149f61fb83daa4f71bac67f527990021e3a93bccad24be32a293ac0c101a6039406e8ca918a60a5c15f527382b232928b7c0bb22de078a938cd0505ce31da937c2ab24591c0e00a80bb0e061be2936c68d0d02053c63d810b00ca051c0a481cb060946663678cc919e202548cc525f840a497a935c065039a051a3ccc80f0f311ea63c887a8a4d30244367828d04d947968f280baa4cf2084932c72f0175464e18d80bb23260592931ccf106363412930c095246531760c2818723e6317292fc6cf012a0a2c13751a9840646a292ec05b01ba027403b925ba412) (q (ReplayFast.packedGroup 6 0x45b4139825e98ff1bac636c6cd1a5634d488085331a59056e908853319fd001e65286cd0d9e327c0ad8b39193e056c86d8007034e31b463f81cf2526462c63e4c7fa4e601bc93091bb034e016c63f80baa38b042463a4c7f98da327c63f4c6d993e05746364c9fa1b6001c36681d3038249d48e68c7d0a1e34b42998be482b7056c939806f24c246ec0d3805b193e02ec86d8007027649cc03792612376069c39788210e96059c08491c518f9327e0ad927300de49848dd81a700b602ec00381a70d9a1cb440f875718fe15f40e792930f3f1e7c0a7928498ff1cb440f875721b604ec93981a703a20d4c659920b21b6035406386cd191614cc641845f193e0e0c63f50db800e49cc03792612376069c02d812b03961e7c05d872f10421ecc8e690db1a594736939806f24c246ec0d3805b000e02ec06a80c70d9a466622f8c9f070634a20adc0070d9a057c0ad8c6d03a606fc0e092751aab470c63e4c6d98da073c63681cb027601bc1a9927324c246ec0d3805b01761cc4407873d196631ec943850f1a4931b60c28007027649cc03792612376069c02d8cb5030e02ec62f872f23e645b44108ccd04e61db48fc4007a4e601bc93091bb034e016c05d872f10421d2c6528007037e070c63691bb1aaa05ac08492489aab0c6c93d4d3ba4e601bc93091bb04bd31b6652800703ce01bc93992612376069c9458c6d23320fc41fd8d551a76141c2915199a4e601bc93091bb034e016c05d8731101e1e8c1ee858724ed318691d82df060d001e939806f24c246ec0d3805b01761cb440f8757000e318494f8cac98c3001c939806f24c246ec0d3805b01761cbc410876d0e9604ec06080d306360594007825b04e60afa3c7c5070a551cce230845a800f001c0c28c6d24e601bc93091bb034e016c05d873310021e3c39788210eda1d2c06080c7239a0c6c8cc816b243200440078c6104b609cc058929507f6319a8e6c18518da49cc03792612376069c02d80bb0e5a207c3e08717027603040638cfd195a0fec0c38c5923e601340598cc708c200ec25d81d700ed001e0c2927300de49848dd81a700b602ec39988010f1e1cbc410876d02be466490c91cd000e00ec6638c5524e2096a8e6cc6d0db21b748e685d1039a1674037926124e646ec0d3805b01761cbc410876d02be1ccc400878f233248640c2872d103e1f0406080c718c24a749518cbf18a60fec059846109754a8e939806f24c246ec0d3805b254302ec396881f0eae053c0f151cd8d9a16448e6529d98ea3144638916d251f07dc947528780b6053c09e5219830e32b465481f704f6096a8e6d27300de49848dd81a700b602ec39988010f1e31b40af919902ba061439788210eda1be419f80d5019a031c36e86cd0db61a2c0e89219030e042c63091cd250e436428583b308be00d424d81f322da0054139837704b633ea8e6cc6d00de035406980cd018e1b74366868d0db6042c630812905c2141c94382fb239a1252943c0d50182031c366845b016631942998c6a98c301bc93092732376069c02a804d2516318290cc06f24c20cfc93991bb034e035406386cd195a330c945873f196e0e0c22f519980de069c06980cd04064a1a636d27300de49848dd81a700b602ec396881f0eae31b4652929d19f648646568d3f23324a7e653927aa3330ddc39788210f661be4396881f0f2a04ec939806f24c246ec06080c700b606148f98cc7009a00ec8cc80b319ee11841fb8447074a057410c8014a53b3294939806f24c246ec0d3805b01761cbc410876d06364a7c12d827325394a7e652831b24e601bc93091bb034e016c05d873310021e3c06980cd03e64a1e9438236a53b04ec94dc0c12533034c15f5295a4e601bc93091bb034e4a3602d91d8a517016c05d8731101e1e8c1fb837307b54a1e1718344a50308040ff91e98cae42ea8ccc0c1018e4a32653c06f24c2069c6534d3f80de49846569273192e069c62c81870dd633fc653c1cd241631d2636c0d5018e1b34221845b08be11fc872846106e2007c01880330dd631b264fc731101e1e8c1b8805b24f931b6939806f24c246ec0d3805b01761cc440787a318da070c8cc4c6da4e601bc93091bb034e016c05d872d103e1e5436e81a518da32dc01e83f7074613d40944c6da4e601bc93091bb00b631b40e68ca71a7e47a46354c6da4e601bc93091bb00b6327c63f8c5118da47a601e91e8993f49cc03792612376069c02d80bb0e62203c39e872d103e1c5c06980cd029e4a0464f803d07ee01da940d25905c608da8c5c14f231549de02d86cd07b60ddc2c89198a4eb4a4c69a81c1198548de1a98d24a38b0d4c63d4279a4121f1209dc06f04f204ec0058d04a2c30c6c63bc01304c104ee939806f24c246ec0d3805b01761cc4407873d24e609e464c806f24c233c418d81a700b61b6c8e28caf0dd634440e68c77029e042409d918b05c606140c38c5b22c20a7c8b651cd88be00cc11b51c5838632763758d1084f34714939806f24c246ec0d3805b001648dc9498cb5193a309467a8d35037e31f405d81090e5e473441085330e961db43d9816b02ce112c226831d06321594373801306fe0df413c825ca46f01bc00586d906da070c8e2806f24c249cc8dd81a700b602ec39988010f1e1bac9458cff06360d1417191610496335a8ccc0d5018e) (ReplayFast.packedGroup 6 0xfec04b86cd0b0e16041ec84bb06e2118422e415ba35606d404580070d9e1bac17c926102b633d4158835107ce0b8c1808c750212484a17cc6eb05f246c415782a719c2091468251b185f246ac1f386cd012e1b3c138803308ba1184102826d04e61a0488086890c4606d4045805b01761cb440f872123d247140578cf3a3c2057c52242f98dd61b348d59101036a022c02d8cf519e60f9c8ef82f899e71bac67a82ab198d0be639e80070d9e0d4417191b118ea0be46794ce399c6439468643e7812e001c36780db01ce037407483e704e2009406c84a11a1a49a463351e9807202828e2cc57048231528d5c53323561bac69682b10556327a8d5c533036a022c02d91ab017603940738cbb1a160d648f451ab8a6606d4003805b0d9e1cc4407873d0dd634b41a882e32356339c8e2800aa3d31bac69651c586020d646808c21197546ae1228d1b06a6342a647c05b06ee323a6adc05b191d1c6e36792330e3534ce02d91df19ad338e07380dd18b5335e02d87a307b60fdc67182451a0d331e678824519b132de1228d0c99533394653c2451a11327e685824519cd04ee367809504e2009436d86cf012a09b413880d9040a04ea630c05b00260f6a3cfc02701b11cfe13a91788e3709c438d8cec82d303d48d5413b81ee0a92037c24119a5001e652879f0d9a1b3c59c806f02d2070418d8d3302d2070406a800701d204ec037831b1a621cfc695406f80de05a40e181c124c2462a3cfc00701ba03a406a813b23fe05a40e181c118da34fc09d8169038614cc6a48d5b000e03a40e18d5901aa1cfe06084170b8a134a09dc169038607040df806f24c21b34367813b231646cc3668d551a6904ee0b481c30382001c07480dd01ce020439f8d3f0a6604ec688473f8dd61c1663590e51ab104ee0379261000e0374074816903860f9c0e08081063606fc382810924e646ec1bb853318d604ec66b81e523e5020669a8d3118be14cc04047059a0231448728c8687cf33fc62c8cfd0a66439467d4169800e039c0728caf02d20d4c6594169800e039406e8c5301d232fc8728cbb00de498465686cd0d9e32d40b4831b06ea2ce465b8445091a2c720b4c00701ca037462980e9197e43940379261195a039c6579273237603343468681196a1cfc18d8cc3039a31bc084813b18c232a209dc05b007607dc3828260800f3294003927300de49848dd81a700b61e7c09d81bf0382070c05d872f10421d2c3b687b307ce059c0b491c487cf1b341f3910123164844084816b06720c6c18e8c251a6a34b4226844b00260df41bf85650dce47a412e43e7990233e46958109063605aa09dc79f24e601bc93091bb034e016c1f381cf039a04ec64f816924ce1d2a0b4c16702d2042418d8c7c993f01bc93992612376069c02d8ca7017504ee0c28c9f00de001c1f381cf039a1e7c09d927324c246ec0d3805b0d9a02ec396872f103e208438b874b0eda1ecc6639101242204240b5831b196a34b4944814f089a002403b521198fa320c8b0844c998f34ac18d8cc6993f0f9c0e781cd193d47e61a98cf287cf01bc09d80070f3e49cc93091bb034e016c05d91f906a6072c9088cb30d9a4404939806f24c246ec0d3805b01761cbc41087b30e5a207c38b879f18f6053c1f3844d1a350f9e06a80cd00b60dc400483e707e201da908c0071a3147e639788210f661d2c8dd81a70d9a47e40b481670022462c18d8d2b2202113469651f98182031c3668185231647346958cb52202061c6968c5f009a112c23080b2a39b1b3436791b386362ce28c5d27b19e91cde39b80ba8f3f001c939806f24c246ec0d3805b0d9a1e7c0df81c1038631b40ad831b01761cbc410874b0eda1ecc63f91011a02462c0848164a317309c69fc6eb1aa1309e2ac831b0a6614d48b0825f04c2112461386e906764a02680cc8b0a66320a63fc6eb1a911e7e6808c7f24e601bc93091bb034e016c05d872f10421d2c3b68ca721b631fc6808ca70e5a207c3ab81cf0afa069c366831b0f3e32d2653c72d103e1d5c0379261194e32b269dc80f0df9340663f81cf039a057c0c28007027649cc03792612376069c06080c700b61b3405d872d0e5e207c41087570eda1ecc64f8cc7220234049498cbb22c2112412f8461013609cc05b8c529a03057c0c281cd027649cc03792612376069c36681871a02053c2c8859d03c5340662891f32539331e0c28cb9030e318c8f9916d251e334264fd27300de49848dd81a700b602ec398880f0e7a1cb440f8757000e04ec06980cd19ea33e46568c751a7e053c8f99259198e0b8c127823d0c26340263fd27300de49848dd81a700b631fc05d872d103e1d5c64f8d3b1916482c6614d3b993e01bc930927318fe46ec0d386cd0a66462c8808cbb1a76320a8c5c00724e601bc93091bb034e32e46408d3b829e46ca64fd27300de49848dd8007034e016c0ad80bb0e5e20843b6818502be327c0af818524e601bc93091bb000e069c02d815b18fe02ec398880f0e7a1cbc410876d0d9a14cc8c591011976061c632916d04e634ea8c5c15d034e32e46408587250d31fe037800724c2056c93991bb034e016c0e58c6d063602ec63f872f10421d2c3b690db82ca003c1304c7f830a01bc930800702b6072c636831b24e646ec0d3805b01761cbc410876d18fe327e661818718d6)))) (q (q (ReplayFast.packedGroup 6 0x1a040adc62318110206003808104b6056c06d80e501ce03740748c1f1846314c1558359012232fc1a984a502b9056e04086cd000e056c2cd4c1f8d9a34c48628cb48e47056436781a9243632d418083508e371b3486283591a61117e366825f812e117a0aed18501b1056e12d80810956056c695815d1a12002c1228ce482bb096c04084ab1a32056e12d8081094a056c698815d1a1a002c1228ce882bb096c04084a519c6056e12d815b02ba002c3338d0482bb02040ad84a90956022c02d86890d02188c64f87230e3602ea0adc25b010212a460f815d02b6031406b808b191e1e8415f882104e61db412f415d82ba020425480d704b6001c367815f02c631dc696835106b20b8c1808cbb1936320a63bc08b00b6058405d87238e62203c3d18c8e82bb05743914c1f9a5a0d4c68d472381021a0425586891a3d057612d808102b612a406b808b000e016c367816101761cc440787a30ec6460c0fc8c8f046246c4696415b84b6056c0ae9261001633d20aec08102b612a425586890d02188c663815d0e3705848f0415b84b6056c930872282b7020425586890d02188c0ad91e08dd31b7436d809908d2126c3678b1c82b7096c040808b02c2057c38d86e902b61e7c391d1f919e9056e04084a902b6316238dc0810952056c67d46e9807211a404f872310421f0c38d425b8102001c366825b01ca03a43748c1f218a47ac65c4c6785ce2b0260fc57d23e91c1625284ab1a891ba6040825b01ca03740748c530122039c6118c1f0636036c00387050dd2318603382a901b11c1604084a90e09314e3668c67218a314a611c6cd195e43146864c1f8d9a307c8628cad0f3e314a60fcc670f3e33f2382c25b01d20374073808100b612946a68d0d18ce0ddc3cf8cfd03fe20843d0807307b507fe3a5876d0f6607fa374c3d71a65096e3668081000e465c12d4535880212ea298c0970d9a117c1c1802708b61b6c15483e701b203d486b425b8e0a06cc040808b000e016c36680bb0e5e20843a5876d0f66096c0ff91511a81096e04080070d9a166c382808b0366016c05d872f10421d2c3b687b303fe1cc440787a3063602042528d4d07f6318412d82730402199c6854201818a035c15f41ff863606cc04586cf0a6a14c48b0844904c2230412f84610cae003c0fb820103fe09cc3748165030a0cec04d90bb183e308c02780b898ab0c6c699471b8d9a0fec94184ba8e0b020438286cd000e465a382c1b30102022c003805b0d9a02ec398880f0f461c6c9308cfb0e0a22ee45d8c27800e472a45dd261094a323c67e471b83660204222815b0e36020445d80070d9a454467248bb800e1b348a88ca68e3706cc0aecc9f0116001c366815d19b61be406b859a8df302543678271040a489a0aec05b01761cc440787a3000e1b34647859b094a32da0adc0950116016c05d8081000e1b3c153925f0f3e09b4138827303e6056c8f58d410e5e208437c872d103e1c84045805b19a2318c01d815c82b7022c02d80bb0e5e208437c872d103e1c8438d803b0482339c62b837702b51c6e39788210df21cb440f87210116016c6698c5506ee00e40adc15b0139111604581b300b602ec398880f0f46001c3668cfb088a1c168a88cf8888b001c3668c8f19fa0be6252859a8103020417c8445029634d42cac595184d052e382808b03660c6c0a5470581ba03a4382414b8d9a025c02d80bb0e5a207c390814b1a22199c6ac90e509421ccc635414b8d9a44046a4805b01761cc440787a30ec6052c39788210eda001c15483e71ab231dc6ad414b800e016c34486810d9e33b431181f9046222ec17182e70296322a222c08105f233fc04b923319da111404b82a70e350be604082f901ca039c94b8cc29a671a243408d1f8d9e335e3118b468f3f0a9c93442f98102354417c8d350f3e309e676923700151e7e0408595a46e111217cc0810116016c0d980bb0e5e20843a5876d0f660be49308cff0636309c86d42f98102022c0d9805b01761cbc410876d19da0be467f831b03f2098217cc08119da022c0d9805b01760be4222c2451a210be604a872f10421be4396881f0e420204045805b0d9e0a9c934826d04e231ac13981f3007205768f4809d088a056e0ae80148103001c8d585950dd6056c07280dd01d20204158879f0015056e0ad91ab0b2a1bac04b81b50116016c36680bb0e5a1cc440f880f0e421f043d18d1f0016341463682f91a62335c040473384ee1cca68fc08b036a46ac2ca86eb00b602ec398880f0f461cb440f87c1000e0aa41f391c519c734c41a98d1e99af09dc25087338e6647a22cad1ab0b2a1bac66b80e701ba03a404082ab19c5335e8d585950dd6025c36680d708be0e0c1b89101036a022c02d80bb0e62203c3d18cd7055634cc6544cd780b631b493e8d288b2b46ac00386eb0b2a039407380dd01d20204671879f87ce0d6465f459582b61bac36691ab220206d4045805b01761cb4398881f101e1f048ef859519511bfe37f8cde8b2b1d8c3d180970d9a0be43cf85950942117c1b88cd6a3bf022c0da815b0dd6016c05d8731101e1d8c3d1872d103e1f048d5800707ce1e7c8e2c6cd22020be468ccd2b06a634628c1d18319c146c6171835087cf025c36683e68f3f001c02d86cf19d234c40fc835105c608c21f3c4a102061e7c22f42f980b6) (q (ReplayFast.packedGroup 6 0x119405d872f10421ecc396881f0e420204366814b1a621114696809721ca12843998c5e8297001c04091cc800f096c18c92610102001c3668cf502960dfc382414b82960c640039261063b1b342cd918a82970c64930825b19fa33d42ca808b00b602ec39788210f661294375814a8633119418c831d01021be636686cf16710c66232831908ca1bfc66c86f9184e329a37cc0d70df11bfe12284648b2b06cc0d48c1f05f1119612d806f01021b3468684650016336c2ca8d090492344c20c8b6d00ea26b22cac00b18ed1196037825b1a1a11942528c2684b701bc2ca800b04b6104e12286fe84b7096c0378595001632a4045800700b6336c20980bb036a47ac68844138e5e20843d986cd2202342c040808b089a112c1ba82490962341c689841316d91c163758b368b2b199c037825b1a0a34242ca8c271939165603784ab1939119664e8d04863b0c6c18cc24519c1096e040806f1846498400586670d9a1b3c9318b3880df01bc15480070632096c0d9872306b21c6c17c425b863201bc15480670102022c003805b0d9a1b3c18e859506b20d44171830108ca02ec398880f0e7a096c38244658116016c05d8731101e1cf438284a308c91c1602d8cbf1842321a2cac31d063201bc154926100ce0204003837f0b2a1bac61245959a62040c3b180d886ff1c141bf83e78dd61b9a1bfcd31094634aa18ec081000e1b3418e8c5d07ce0dfc2cd859498bb0c7418c80810116016c1f3837f0b2a129425487571a9914c629880ba87cf0c74037800705521b3c1a8830106320204045805b190e0f9c641875781761114298cc8b0e5d0dfe36691c2863b0c6403782a90102022c003805b06fe02ec39788210f660c74375875686ff0c64045805b06fe02ec2988d31094a34d2298c72f10421ecc18c806f24c20204045814b094a12a42228d4c86ff0c6403782a90102022c003805b01761cbc41087b30dd60c7669883e718b90c6603782a9000e1b3418e831903661c8c1ac859b05f10c6618c806f000e0aa4367835106020b8c1a9835906fd0c6618e806f000e14c418c8c251a6a47ac6954c25a4c2020400386cd166f166c373c6cd0d9e46cc67f43198116016c037853101761cbc41087b324c2020436686cf0dd6309467a8d2b22020c646964531863a01bc040808b000e016c36686e701761cbc41087b30eae34d422285970a6234b23abc72f10421ecc0379261000e1b342cd814b8102022c67f814b088a3542373c31d0102022c02d86cd01761cbc41087b30dd61114696809723310c7603782a9000e1b3c18e833f06b20d441a9872305c60c041bf44659902308465c437f8116016c05d8731101e1cf463d9259029e32ca1becbff0b062f9218ec757063a06cc17c84ab1a550c763ab806f24c20204045805b0d9a1b3c05d872f10421ecc59b8c2519ea34ac88084ab1a5a34d418cc44d1672112c1be837f063a0c64373846508ce42ea59bc06f24c21d5c04086cd0d9e1bac8d988bb99fe12ac67c475780de001c45d81b303621d5c63e48bb8102022c02d80bb166e1cbc41087b3117634d42548c5d888a34b245dc06f0116016c05d8731101e1e8c39788210e962cdc04088bb063605ac0088d5a9177498467f84a90e62203c3d19261117633ea59bc06f0102001c3758b370eaf1d5c68a4b378d9a35523abc06705f622fc017814c85f306cc0da8d3484b7040c48880d882b716845ff406f80de0d4c1ac815b035232ca0adc06f06a6337c037835306b2022c02d80bb0e5a090440f8cb319961d5c9368c5d03b901be037825b1a62001c366815b05f234d20adc06f04b634c40818c2519c20204045800700b61b3436781b502b602ec39788210e961db43d98c771a5601a48808d2d0ec603641538cf503f2113459c825d089600441be837f063a0c64373865702ce159485d47638d9a24420adc06f04b634c404086cd0d121a04251815a84b7096c61380810d9a1a2434084ab02b5096e037876301021b34367825b236601a400386eb1ab233fc0818c628ec701bc3b18c7f09461bac6ac47638d121a041eb8623194e06cc045805b01761cc4407876301ae032c04086cd0d9e2cdc18d83410dd633fc8e9823080df01bc64d80070d9a166c040808b095612a46958d2d06ee323c2268caf8f42322e41087b280df326c00386cd00de166a631c095054e036222dc09708b501be0d98c9b0102022c02d84ab095202ec39788210f6601bc6728ce7088b0ddc226406f811606cc02d80bb0e5e20843d9876d0d021a242558623095202040378d4118c6322c223406f81021b34367806f06362cda037c08b0366016c05d8731101e1e8c222925f191e01ba64dc4ad0102022c02d86cd1846326c69a8ce11a5606d48808d2d01761cbc410874b0f6632bc2264cb781fe07c2657c6cd220234b4040808b0dba1b6c1b8801106ea059c69482490482061469b8ccd082617f402b91f309360f3a64dcc230102022c02d86cd036602ec39788210f6631fc8808c9b00b6020404581b301761cbc410874b194e1cc440787630022004c0b583410461329e3758cec993f090485c4c9b8dd611346a84c63818a032c045846108c611a469c8c630f3e014467c92910169322e045916119f2090492f8cd098ef1b34344868107ae056a629ccd90f3e315a611c3d704b702040aec6cd0d12) (ReplayFast.packedGroup 6 0x4702159c2b30386001c34486810d9e30dc931806301f2230406c91e107cf12ac311406f80fa01ec003806f1886339c685831908c901be03d807d00de0f9c04a86db0d9e1b9c06780c30e5a0c6420dc2a5083609ba209c095000e1b3c61b80f90632104c00e8045248609ba209c00721ba30da037c07d00de0f9e209872c80df01ec03e83e700de462a1f3c007186e33c422583e68dd3199c11f8cd48dcf025436d86cf233609b2232c23f19a50c760039215186501be18d807b0db61b3c150806f063a09dc532406f800e1b3436790c300de30a2225c31b0d9a431400386db0d9e30dc688853306320a7c6648a5d04f646b462d43e787ce104e02290de87d30114031920c87cf1b7436686db0d9e0a8424d83e706360c741f48d0d1ab209dc2998a5c863b1b6c15086cd0d9e316c6358533063a29721f4c6cd0d9e11a452b8b1504ee14cc68843e78db60a843668cf118b233fc67e853308d229e418ed1fb0633012486f407d80f61b641b6407b994a01f403d831883a30124882407b83a201f406980c7000e1a3434486810d9e0c746218ce700f60c3464182e70e3633ec13880330f46186c6a983e90cca353218ec1d100fa034c06386dd0d1a1a2434086cf00f60c341f381c308961e7c13881a500660c742328007186630ac6178c2905ce061c4f3431d8d9e01f406980c7089609c413682730dba0f9c0e1879f034a497c12c868d0d0201ec18681d10116069c34486db063a126c3d1861b160a0d0420982e719d21ba4629444b80fa01ec3468681061a48d437343e78d1a1a0403d830d03a201f40d380d3018e1a2436783e724be1e7c136827104e600cc225872d08cb1e8c30d83e88897022c3448681063a1e8c30d870487cf49ec18d83e70dfd01ee03e81cd03a21cb406a80c1019a1a24340807b0106007c210861b07dd104e3678c6f190e31440c3846913d5074603e81d10633001c91a8c3c83a31a0403e86890c461a3422581d100fa1a04344862323aa022c06080d3019a031c36e868d0d9e119418687330386104c12c925f0f3e09b413881a504e607cc39e831919ca31cc6558c53198a0ddc0848187007e037c00a872301390c6600382e7185631c418c824319191cf636686cf157e2bc40af89e488271a0434486230d9e104c39e8cd906362d1a399c07d0182034c06680c70d9e3154396918b083609c20e8c68100fa1a24311868d03a2112e673844b061a320c1738b048897073469f41d180fa1a04344862323aa022c0d386cd0d1a1b3c232830d03a2070c39980990f3e104c39e8c5319d232ac18d80ed08962ce239ec2e723c20c6c63a46e7800e30d418d86e68e671a0434486230dba1b6c24d81a50e6633a462b8cab08d21ba40c3834113b51cce39e8b0483a31a343408465061a01f4344862318aa07448c5879f160a1cf48e8446580fa034c06386cf039a1cb462a8465231501f603e80070e9630b203ec07d000e1d2c61e407d81161b3c03e8095054e09c4012826d04e61e7c92f81b30e661d8c3a5876c8e0b1c1458282e719d2199467747a381f6009400e842100fd1db6003831d18851d8e08184a301b11d2e03e80950d9e0a9c232c46504e10c760038c3300be0c7239ec2e7190e31441a086e88e671b3c03e8095054e09c4012925f0f3e09b4139808b03661ccc07d841a8e6747540038c43063a1cb4398c103094a0362232c0fb08c91cb6003924c8e4734ec39247058db61b7424d86cd0d9e34046438c5108d22c541a08ad288cb009420dc01d00f50c760038c45186230a401f846901c605768f280a080fb1a2434086cf00fa329417c91eb0c4605740b08b4680fb46ec00386cd00fa329423287050e4630f407d8d1506be0c742cd815b800e30f41eb806918da106c0ad431d89560c72391c6cd0e461bac8a88d508e470c6c3468681061a1b34367871b0e5a2ce438d86cd0b361c8a396c4ab07cf0f9c391c5331a020b9c676471b86361bfa382c0070e0a48e461e470588ca315465246ff8d9e2b02373c0070d9e30cc6338c2a88cb1a34340807d061a1b3467a8cd918ea0b9c209915124f5104e34486810c462c1212ec13518f501f603e825d1949056e69a8cb50dba1b3436c85d102b634c212ec25d01f60dfe03291ae863b0c741eb84a308261b6436e85d106fe34d46768cc31ab21b9c02f80ed0897499c0ff437f8d9a14cc1bf86eb02b632d218ec31d082734fc696431d863a315469a431d8a66057218cc4330c86456c03f425d800e1b3434486810d9e30f418d8b39218647ac66b418b800e30bc0768c4480fb46ec0c5831d000e30d467d8cd900be0194366807d0176462c862825d19f901f60038c3519b2017c07d8cf500ca1cc440787a30dd622ec1bb83db07e201f400d8146831746ec18e8cad19f6336402f818b017603b467e84a52315062e66c805f000e30d407d8731101e1e8c0c58cff117612941bb8cfd07b60fc41f98cf7010b012c042425d81c6316412dc0452419001e0038ca48307024c08681828103465438b40078102001c36680711359052e8cf87a080df09dc52e400780de1194003800b0825004e8808622800f119412d80810116016c366859501761cbc410874b0eda1ecc003814b239a34c469591011a5a1d8c226844b0022004c230816704ba0614139827718be03dc05b414b800e096c2ca808b00b6))) (q (ReplayFast.packedGroup 6 0x6cc0dd8e9899a706d40d98edc99a347dc3d04ccd81d203740738e7099970384664c46d00820572663c03d07ee0f6c662c08100ed330e1fb9020997f0714089817a8ba7197424e45cd8ba61b842e64cbb85560afa65cc119059205ea65ac0fb0096432a659c10d037a065c0bd4cad81c6010423980a099570afc06b84ce9953170c3724ca78862020a652c10b193b072c0a34c9b839e166264cc103057d324e05781a4992312942cc4c8f8216051a646c35f01fe46b40cf804d05360a5c0598c510aea31f2643c3ef0875320e085926a871b0e341c58694891f46b4026829b091d32060469192891f123c63e4c7f90460f3263ec3650dc920b614d882c98ef136c29b4c73858e0b82638c41f00fd31be25583ee98db00e4200847300ee31ae92d809e98cf0d8437247398e72463a62fc01921b9104e032841298bb01340584c5b86b61b9262bc5750dc9059618d81b302c93156167833498a70d2c06c47318556073c3984c518252043c1704c4f86e60f62625c82307a1311e25583ec988b11cc04f409d81d6061c13b809c9887128c87b448f81ee068c24780b298831e044054c3f80660f3a61ec207045930ee37d918e986f0e041f748ff85920cd2419c04921b920be1b983da905b124405a482b8c9a1ef2414c5fd07a1209e0e592068ee303dc24680b4813b02743b8921c90470e1c1c28694904306d437d481f904a1fa42d1476d829e30da185c04d033e1db2181c3030d0e0c2a0aec08902b914d60748534902f15f447f480f81124972404c6cf220d1d8e0348762900306ac94347fd811247a23fdc00721851fce36690e680ef016c03b416581160592050c0890141059e045816682d7022c0b543db80c20f6a04ec08901391126047844887b301841ec43df80c20f7a1eec06107b908c602f8230828301740a0413d80ba04f209fc05d027d111e0478446813f022404f40a38112028a27dc69b09f513f634d84fc89f31a6c27c4261811a0982226c08f089913de34d84f68bdf1a642f745eb8d3217aa2f6c6990bd91f6640b87d88ed3205c3b44743902e1d0a3f8c8170ff51ef641388228f63209c3de4775904e1dd23a7c8270e9d1bf640786fc8df7207c37d46f5903e1bd23c9c81f0f611e1e3c987868eab1e4c3aa47478f261d1a3f4c7f30fe11f8e3f987e28fb71fcc3ed47d38fe61f4a3d7c7f30f5d1d4e3f987528f7f20243df47ad90121eb23e4c8090ff919fe419867e8f231e443e4479d8f221e72384c7e90e111d7e3f4875e8f1720043c5475d90021d723cbc8210f2d1b5e41786d6904b20b436b4823904a1b5a405c8230dad1e3641586d68f1320a436b467f901619fa19ec78906791e2e3c5833c8e131e3419e40158e120052380c70100291bf637e80148deb1bd400a4c37821201748d148bf80ce22fa61ac0952225115e04b84568173024405c40b5812202d211bc067046d116604b845888bb025c22e423b80ce08ea11cc067047108f6033823c84e302541384269812a09a2135c09504d509b604a826c84df025413743318d9e0cc22a4c6cd0a91152e366854a8a9b1b342a645478d9a151a0a6c0650299020e03180828167024405940b1812202c205bc091016d051e032814680ff018c03f43338d9e0cca197c6cf065d05f6049817c82f7024c0bd4181812606022a7c6cd0a9d0fae03483ea87db01a41f64c33800e45fa618c38921d130be07e90d4985b001c6254c2b800e311a614c0071889309e0038c40984b001c61f4c23800e30da610c0071869307e0038c32966f001c6184ac1800e30ba487c007185522f60038c289177001c61647b9800e313a3d9c6590dc91e8e0df9206829301940a4479f80ca042c0a4476f86c61b9432c822c8edb03cc04880b301621d240f8474d8de642c23a5c65d053d1d2637990b28e7b197424a47338b8e1b92397c1c30b6e07c21f7c06907dd1cb60e1859a8e471dbc3a6471b8d9a33cc60447058f221ee237fc25b0dd30d4c03746e78e42119640f874885f30224070827f007e0272037c06f05f21b641b5806f02b20c3c0a2444b80620f4a222c09303921cc217cc1bd230d096e0038c3a80fb018c8d7407b80ba017c639406f994a01ec037807d000e30f407c825a80f701f403d80f900de096e03391ae80f701ec03e8007186e1b3412d872c80f701f4037926100ce1b6c07f82b305f201ec20dc0ff05520afa209c1bf01b10be6033804922b10ace003835f187501f636c807d06d907fe101822c82b7030405dc0c50b3501f605d806f000e01f461e40bb8176001c621807d00dd02ee03792612376056c03e81b324c2001c36686cf186a30bc18d8b39117a07fc410872f0f4202ec06d818b01be30a41598c41000e498461a831b055247843098c4f0d9e1a2436d82bf0c560a5c3018b4285670ddc36788bd000e1b341ed83f1218e16cc623415b80de49848dd8067000e1b3417c82b3187a34b465a8d3501f614cc487815b1a5611143d988210e5e02ec06f917b18bd0ace037872d00fb074407d82a924c2019c36d82bf00f745ec151406f80fa01bc03d8c931932001c6168319047e3242037c07b00de01f46708d05000e30f418c916a84b74314225406f80f601f403786cd218a0acc209844b00c6096c18c80f900c6025436d86cf08350ace36690c5056633ac36690c508960c64374444b800e) (q (ReplayFast.packedGroup 6 0x9f613e8e4512753c6e31c86009e33180c34882e09ca3086c2f74e458de2219406480c7017a0d4415f83689b6f025c049856d0a9535466a88e4508c639026a8c46908da3b9247dc341208123a609a8ed691cb032c05e84d2918f0324445c02b046d215e259881e909f156c191c69b06451e1e8c985a486473544883427d914e47e46db88651116213c47288e9248621ec191827d218e243213ec6970192024404a802b012615640af82c1066e3c647288e9504fa1b5c3c3832105ce08dc78943239116213c8fc886511ca21ec16083370d2e0244049864b0dbe215c2ac815f0dae0c8c7288e950f0e09dc1908f1b067e0b9c1b5841b1e25215e8fc8865109e23a492180cb005a00644868f7510ae3e4428c85c511f6231c87b90f5026a3b446bf83fb1da53e4680280c9018e0d427bac6df1f21325615f836e91d3213c78788e591d62472450c7d309ed227e2b0876a909f222c450884f024a21ea427c8a70d2e025c049887b113e15442ad8553109e23a4850854b0a9a2044472857d09ae1f5c88b489f992a074c19b8697012e024444f87e90b5612b485188130f7a192c32b88df1e1b15e424d4c95866e032c06480c70042024c66d88df0cae33f47ba48a19116157c45088a698bf1ef4409916891430cdc34b90a3102648cc3de489f9036428c453489b8f9a13e2432c3151276227c46088651115225636b8787236d219604880951e1a317c450864d192a219419c923b0ac6156444a9243113548ee34f925a9e1b32543518f0d0c96197443d83391e1e490c92d8f178aca156446b4f0d8122025416f82a29c9f024404a8c5f8cb648ea48ac5190a15227e44f88c091d7024404988ea91db02f462f489fa3f20c5449d889f11da2452725c0cb018e025c04985990a9523b647692431e1d245678689151c9e0b7c7254f0d819209cc05e8091012a024c72682df1e1a09fc15f8f169c9f0244049827b04ea393a92dc6970ed548de15f836c9f23032406380bd057e3e261a8836c9b6f0324063809706a201ba3b5c76b225d245613991f491db48dc43d489f8122024c44f88eb8ae607b40d2489f817a006486e80c9005608dc19b80cb018e008404b809311d6237c2bc8cdb05be0d7c1aa8363024a01bc372864b0cb223b467e889f1b6e2452476c0c9005608dc44a88ed1b6f086c6db4cfd8ab633f27bdc8151a0923ae4758657066e04947ba8cfd8d2e20943c487d319f93dd634b88950ed64282475c5610aba04944754db7812a392c7ba831b1ef636dc1228f909eeb3e2475482e71ee9496626d84f8a487025c0498569248549363549128a493158c922c6a9026a144c88f84f89e1f00a400c81289c97024404a80931c963c3413b8f0ea48713a42a64c9585be024404a8093053a0a8c1af8c418dc60692191c09501260c8c64a8c40a477089c151481d85de207435a523782be2442919c6511115489e3268926a4331a8c90c470d8e1a20da90dc299057d4866177912f103b1c4c40e521389a6126a908c5810a71483601c807724b61ff2802c09501263c94802831b207d47fe38884f8a3f300a4063814ca3eb032405e82be9a0f341c3c451eb9aa213da35bc6970d6d47a6156820b0471479615491cca3c3014405a51df8ce619e428851d38db2084610882130d2947463ef87ed0b4947361018238813b010404e51c78b320304268444d995e11328e2c5b70b31470e08184d0a38309447ed4d6181c203ac6b051bb81fe46ce0e180d8a363412c200905ca35f00c48c284ed025146ae31385ef216e1ad28d1c70f1031331666283d88cef491429c40158e0a0052179c2451d790bae175867705e5466e01c8469013d46662998446a3271fa4412518f856208da8c5c49109a1461e02b8034a30b178c8c1c6af0d2945fe15e865d01520a828bdc6070cb2196c05c516b81ae031411c801d00fd45860e28113029904fe0d591c7027d456e14d915981ea02d28a8c36b03421b9289ec347059e0cba854c341214642a4376511985560d42398c73106dd33a636a85832196446419f8ce88e631cc42ea51198daa44f2889c1d30b49441e26c84f8a197136486550e98ff217b2873c6d521cb160c91790db8b4a43563f48838a19748bc27c87cf106d431e2b78ce4a18b15bc28550c3821a05ea85dc50b21631a3c3004f2b867e0daa76ec4e922993a66274850a9ce3202487843d59aa213f21e5c3cb003e0f526adc78d0e1e19ba6acc6f10dc9355607b80b49aa71a443034d518fa620926a6c6ef0dc935262c08d458aa616926a0c7cd0ff217ac69fc67909ed34ee34786030c02015c1c283cc9a7319646964d378afa451269ac3c50c0d34ce2be85489a63189c35a4d2d8ace1b346724d2b8de607b41b54d29867e0cc268fc56d1a311d4e3a988249a371fb42d14d1982ea152268ac3bf2219344e2f080349a23160429d4d0d8fa6342e40d912e9a13136c3f08d078f9e13e2682c69f225d34062b587b299fb205427c8675225d33e6327847899ef17842ef803499eb12b42d14cf389d2151a678c2c9065d33be102826a99db023c04484b308f133ae92b8ce70fc133a60e9836a99cf20548974ce58de61b92671c2af065648b2670c09101e6036266dc5792232036404881a499b315ac2a64cd78702104487b4cd580a202ca669ccd50362334a66accd51d2e06e47954cd5836e) (ReplayFast.packedGroup 6 0x1940138023002e232428383d1079a04a432c90bd0b8e170c2da88d9029e3bc41fd8ef891b33db41fd8f68919301a403288c907f641dc77085b711dd2326464907d1dca16dc0a78f5c919316cc2e28ee9029e3d821bcc8c906f11e3e1f8852886f30de41f880d1019a1e3c1fd859925751e3e06880cd00c61664717437986f21e3c95c85a9124218bc46c806900c6388c1f8864891b301a4031892107e237e43178e2301a202fc2698e1d0962236432c92dd85be4b4a3c7c5a900d2018c3c792dd0cfd1e3e1f8878ea5bb387c48bd05310b30b7c1208fae8cff01a40338fec86f74224202908e86f34ae403a885885d3061c48b41fd8356481439a875d0e0e06ac118813503c507ee0fe81fb0cfd0b968ee91d707be00441bd8379237e0ba417286b50cfe2042006c7a523ae43cc8ee800d02794b3e1f89296a573167495c84b707e2034405f806900c64b3c2698e1ca5b70fd470952cfa5b612dc95c92cf07e2034405f806309a60b7c6df52db81a202fc1f88063257212dc2698dfca59f4ae41f880d1017e134c96752d98bba180a96bc57525ab008c00b90bd02511ebe3d7881aa59f12dc0318e2900c612dc10b83f10b521e3c70983f51c5a4b3c6f692d125a7192432385dd0c0d4b4606780bf0c92196c15f52cf80c6019c11f8dd0a57312dc1f892cf25724b441fb85a90f1e034405f806709a609047f152d181a202fc034806709a609047f552b987e24ae425b92d107ee0b7c06880bf00d2134c7d652d1a59e0fc42d4878f096e4b4416f92b8a5a3034405f84d31f514b3e95c84b707e2034405f806709a64b367f982df04823ed230ec6210d061872780c1ab1e014ae625b92cd096e0fc406880bf25714b361f885a900d214ac28392971ca14b2e767814f1e994b1e76a814f1ea54ae6269905ca3cf16648264e51a0a20fdc8244829804e005c4144917811200e48f348ef829e3d6a09fc2e7027d23261f888c891971974057849e919316a4294489d86ee111a447c5690dc91b9e03480631bf20fe470145a9862a1b9c37885a9258a1b12433c03d00ee0e943cb8718908f195472845a98dce16a4423863b10b9211e96388468dcf3f1c95c88cb0d8216a4373889d10ce0fec20080690a0e4112433d2b90dce147446586c1111e231409a81251192033405f806503e2219c46dc1d71d3d228e09281f0913b4ae4373851d1196227444788a31189227695c88cb0d8216a425b889c914704d495c86c100ca018c6bf489d913a236c47e46e791961b9c95c852325721b0431d89031146236e032806310eb04d46bf46e78b52232c37392b90d821bc4291863b120623bc48b84b3000e091412088a309b2033c05f8065026a49247628ead10ea236c15f829921794af6098812d0e054ade1fd840120891b9e95c88cb0d82019c03186e71b91447e32687868dcf4af406880cd0b2614b495c88cb0a4610a403386c10b52019475c80e9019a02fc033814f1f9e01b479e81f1032e067c0c28f131cce311408481b10dce059a465c6f1257216a4256806900c623a4465851d08760e5418a86c50d3a1aac45188ef122e240c2ad84d9026a447a474c6ad06264012465c8cb0b5201a418a92b711d20fec82a48cb8de20c5436286ab11954b2632d86e4a583090412292c106be3e5a7b3d2c700d201941fd8eef029e3d9a963c4b710b14ae618a92b8a58b1aac42e4fc78d5a0c449554cc786e6331a7bfcf7f04963f1a961c23f048237ba960c06500c63cd67598dc1029e3cd27a0c06700ca018c6e98ebd029e3d022d4c3150b514afe3cb83a28b5316a495c52bb81a202fc2699094a5730344066859920c516a62d492b781a203342cc4d19829e3d522d4c5a9062a4ae2474c0631c0116a62d480cd01a2166495d8065062a4adc68c88a311d2240a95ec067062a3f6295dc6c1085e417a95cd29720bd16a62d486c101a2033405f885d0c76134c2cc905e9a3301a403386ab0c4116a606880cf019a216418a92b710861bc480286850d0e214c2cc85a9067e0d4489b88390fd2168c2a885530abe215468c883e8b53216406680bf20820d04422833106d605640e981f10b5205d43f688550fbe495a95bc6ad20094a7694e9116a56b15b4372511f8a26447c27b4f819f0209246df52b39fee09047dc52b180d201940318ed11bf2053c7a752af848a09047c752ad8cb6089c6a9cd5305c14aae0338065058e0c22954c06500c63b4c6fe814f1ea14a9e1208e2ca54b0b9c28952a38bba187a7cec06900c637e41208f9ca53f01a40318df9048a404294ec7d70fd54a5e06880bf09a54a5621a8082a5271c743d283fb07b2002403b52918d1e1a4c10a528f838a051a03fc04500fd45ce0259172a5171e643da52898706115a943c0e123b94a16107823682d714cc0b55283836204240a0528186aa0cba93ec3910d2949ee02a83cf07a6141c21f52778336430a03fc0f100fd060e0c181a492a3051c186402980ca051c01480d8927f254404d893ea4eb1b3c3725273808e457a938c51d229949b62b985d0a4d319e427c50cb8ab6432a933c6e324c7069402680b49e37177478d525f8aa6160429b525d8cba02bc15051f987620f0c01a444b8036112a87acdc91f9e0fdc7e848058fe22012850c6ab200b1bc4362427d84fa23027c8d0071d0a09dc80b4f758fae144a722c563220d))))) (q (q (q (ReplayFast.packedGroup 6 0x15f41af85cf07e24a5c1a985af027e16d603280631b5238a46c385a10a1e23f209fc06700ca01641fd8f6b1fe63bdc83880e5029e143c41e813e8b5f0fc494b806909ca3d9c84444e580d2018c70f437987f60ff484b400f87e20de400785b50de6245c1fd83f70b5e13942dd905d06be17522ddc3f107f60fdc2d786f3000e034406780bf1b12133a2d7c841210216bc83d44e58b6a245c1bc800f0de638841fb800707e2034406780bf00ca016401286e503f642047738cc30b76039c7af84cf0356118432e849104d63a24272900a9c430fec0338ff3048a40c248bc5b5001e01a403389171fd93786122902a83f7034405f81fa9b13434415f44e5807213926bac0070dc916d6007837900d2018c2da8e1f0b72018c1f880671ba638a41f98e1510820b7c6e086f30baa0d7c69ec23f1bdd23be8a391688a1b009c00b850c9083009c00b85090ae20f322dcc0631bfd16d600780631bfe0fc406880bf099e0de400785b510820b7c23085bb0b7216bc47780cf017e01940318059004a361c6d48dc11c2a06ac02186e50cba124415f826b1ae637bc06f873f02b923be06880cd239521062458379001e16d416f88412192018c42d8c229083018c6e0806700c608fc6e9473f84ee09fc6d845b580c638ba0fdc48b099d003e1bc83f100d2018c013801703f6003c2d985c50b7a170c6168e011c4236ac2da8e3307ea34f470b45b580c630b436085b51be24b4437245b580ca018c6c481ab01d6034405f84cf00c630b400a8e170dca118403180cf00b2009432e849104d635d46f0804109cb09dc0ae40158a0e1cfa007c1fb06f20fc40318027002e003c00a8c2d1c560fcc70b8507079a365c37992d4802b0de40fd800f10820fc42db85ad0b6a00541f98063004e005c47784e504b634f46fb48ef80ce018c0138017183e34f46e5473f9b2e4b52272c0d1019e018c0138017004a23bc7128e870a0e0f3496a82df0d9e117c42d8b3704e201bc14f84e50e7e3082743c063184a1b92712c0bf00c6005c6cb8e190d82192432c865b0bf602d46dc803f1ad523be032806311de365c70c8d811b4606ac07686c11c37018c02c8e1b1bb6023437d87210c92034405f8063004e005c32c865b0bf602d422c8db91ad6384413d84690141386e067802504d6196c3244d978a0e2482477c0630dca1ee447784e510b61b92477c0630dca309428388292429216e0688063004e117c37f44e580c6308c372401586f216d42d6806318521b9400781fb00c60de46fe88411c5a1b041f88ef9001e07ec03183791bfa2104716885b0a0e384c0328d8500ce374406880bf004e005c272852d024a0b7c0598dbf1ae2010c0fa801508b2389200ac08906e60164236884b11aa111c0978014919338942368d7090b71b041f8852690830fc40318027002e0fe41fa8e13185238ac28383cd124216d496a400f83f60de41f8806900c6009c00b8c271c3a38842da800f07fe34f4707400f801e07ec031806909ca388237ec55524b1139606880cd0b35003e0fd806300d237e471186c106f238842db8da501da01946c181ab00ce373402c884109ca242c34f91691022429c37682e7237e477400792170461139603181fb00d201946c180671b9a37e41bc8e210b6e36940d580ed1c461b0427281350dfa22a40318069061e37e237ec06303f601a40328d8300ce37346fc83791c4216dc6d281ab01da388c36084e507e2149c2838e0f0d421ad440887d70a22138c031806900ca360c097806300d2388442080ed0df921060348063011e022c70d85431b2d1bf6031806900ca360c0d580671b9a37e402c91dd05be36ec02181f50df9139602c883b10c2214c35091691022429c3eb86ed0a220b9c27291a683f70de41f8806900ce07ec1ca840108060fdc42d851b0ade13fc420800700d201942d985c50b863bc47b4814f10c2214c35086b510221f5c28884e110aa151c37280d1017e1204267485b87ee10041ca800707e2034405f806900ca23242d985c50b7a170c7788f69029e2134372839b099e196442d48c980d2019c420ce511fd60b7c1208fac83fb0fc4034806707f6101482b8fd110523e720fdc379257207f42da85b3000e0fc40348027002e07ec69e92b7209107ee1bc92b903fa16cc2db85b511de16b446480071d0e146c28388530dca218434b86a110760394034806700ca016442090731dca3f8c1fe81fa9083192c350806907f6101483c86b5102620443fc87d723be17ac42d85fb10813a1e00383f100d2019c16f86e512423a1c1fd8fe104823e9a743c0671fc609047d44841819e02fc00b80250cb2196c42580b5108209ac2588e87201209ec7d44921804e005c1e88659079923be00383f100d2009c00b8d3d11b33d6c1fd8f5c83fb001c1f88069004e005c0fe88ef07f623644908d3d8a0e14361e8850d0799248683e85c51ec123662e385c311b123be0348027002e41dc7b4850707a20f342e3850d8cb24b520fec06900ce07f482a8fef05be09047d841fd81ca23241f8806700ca01641fd83fd11de16f42e189210a36141c429883b10c23ba469e8fe70d4207ee28686b5102207ec0fe4921800e034405f8921210a413436086e51edb133c77cc6590c9124860038027002e0f443d983cc91df019c83e8ff52132141c41482411f6d232600383f100d2) (ReplayFast.packedGroup 6 0x422a204d073080a41e20fdc6a10a221f6c68541db84823e4a00ac6b50f5e1022007c3f101a202fc00784d3002904ee0ed91dc802b07ec00a806900c604ec6fc8df707e637f209dc01503f60b9400785b502750c2e6d18da707e63692172c06900c60b947078e1d07fe388a172c7111c320fcc716400f83f6005409d800f019e0334034806500c6016401282e50a1a13346138e0f1b4a360c2e281b91c3a0c2c6b6804101c611cc1af8de902ba09cc13b826b1bb9133639f83f1019a019403186bf099a36046d181b90a1e171439987111c260c2c2e38e191ad6038c70d803f1b7219fe2fd8648899b018c26685c507ea36b436085c30d7e1cfc1f886e50afa1af2266c37307e61afc066806300b220a46d381b90a1e0c2c6b8835f1bda133404480e10e6d143617281fb002a04ec03480631bf237dc6d083f30b8a37f2172c1fb002a04ec00783f100d2018c0d782e504b637e46fb83f306e637f42de850d0cfe1b9c6b4467f80b2022406f87368a1b018c0348df900ca35fc28784cd8f520f7a172c1fb002a04ec00783f100d2018c39f82e51c1e1434711806900c6383c4208d6d0082037c61381af03a615f433f85c309992106360806300d2309c0e9857d0dce174441ec6df25b91b9e2e186e68a1b01a40318c2707e20ffc70e85c30a1a35b4373c8590dc91436031806907fe38742e18c27035e0fc406f8041099b1b9406880cf017e01a40318059004a133c230865d04d637740ae8277057e37a2172c13b002a07ec00784cd0a360b9441e850c85cb0fc40fd873f001e1b9c2be81d30dbe174442c81af00ca018c4208d8b1aee037c172485981a202fc24884ce908304ec266851b001e15f40e9873f0dce0fc435e44cd899a07ec00a806305be21041fa82431b71210609d81fb001e0fc403280631082143c29386c11b1521061f8813b002a07ec2e38526905301940318d810f1f0fcc6c2471187f24b6a373c00f19ca1afe2be80d1019a0194031802700461b34487845f22aa143c3fd88f88d7b1b7c37186bd0ba10b96044813b002a07ec007850f0b8e13340318059189a0b9448545c780c6008c00b86c10dde146c70c87b911c604a41cd83990ae624043d988d48a1b0fc40328063121e36041f983f51b0a362c2de85c30d82171a266c1fb002a04ec1f8806900ce018c6e68dc91b960fcc1fa8dd11bae16f42e186c100c6019c60f85c683f704ec1f8806900ce001c0fd84cd0802100c2868fd11fd63fc436092970d7e170c2e3c6bd0dc9143609d850d0b8e1b9c2e185bd1ae91b9e96785c78a1a1334201840103f6005409d83f100d2414484582df0b8d1afe01180170a0a04a42b9852a8b8f1b04969450d8b8e133401e840103f6005409d800f07e2034406780bf00d2019402c80251ca23b4428681b9099e3d3c230865d092203941358e7b2006057413b82bf2021171e266840303f6171c06780bf00d20914120902d24363eca2e3c13b099a10040fd83f10d824b442e386bd81a202fc7b645c780d221022dcc27f014113360fd8007002a04ec00783f100d241142669073080a41e436085b90d7a3d6c2df85c70dca01a40338fe125a2091480e46bd80d2411483c86c10afa074c29385050cff1bcc2e845b980d241cc20290790b6b1b043c744cd87e2034405f84d300d200540fd80671fc2092400a81fb00d20194770813b0b8a3d6c0a784ad208a41e420386c10f5a218440c916883f701d400a83f7001e07ec287885283f7019c0328ecf1d760b7c1208eae802b04ec1f88027002e005428383cc802b07ec09d83f1004e005c2838d9707a20b7c00a86030d82149a00ac5070d12005435f852685d31c448b441fd81ca0ba20fdc1fd07e21334031825b0276034405f84d303f632a2286c5c5252d07f609d850700c60fc403381fd0a1a37f47ea83fd20c220a41208f9e8a1b003c0fe83f1099a018c12d813b0afa0fec37385b50a1a174435e85268a1b018c12d89210a1a1b920fec06903fa41422dac027002e0f3400a85c70a1b1af429541fd80c601a40fe8df8899b0fc409d806304b6140c370850c827f0fdc825413b8276008c00b813f0999139601180170251133609d86dd0dc60fc427280d1017e133437092d689cb04ec00780690b7216d427288590cfd16d639f885b00ce16d41fd92cc90b7033405f81a103e11cfe0118017027f15cc2b781288277019c031813f027616e439f8def1ba60b7c11f8dc08e7f388439f4841848a40a239fc0691bc219fa09dc13f001e0fc4032873f10824b3c42d83f711fa04ec1228ec88277003c42d83f1027e1cfc42092cf07ee23f428783f101a202fc267813b048a330a47ec0d1017e019c0328ebd1fca143c47e485b80d2019c7f6813f00d2216c81548fd8276133a42dc2450e7d210639f813f00ce3f5c3b7c24520251cfe0318dff259e04fc007857d07e2034406780bf00d201940318017004a30ac6f78e1f1b0e143c267876f0dbe197424885cf110e09ac39f8d728edf018c6158ce48e7f1dbc39f413b81a2033c066806303f60b7c24682a5110e1bcc372813b23f6308a09fc00f00c604fc6ff85b910b60fc406880bf00d2134c82985b907e201941fb8ed52096143c0fd85c9258e214a2dcc0690b72414c1fd905c827f003c1b0813e907b143c317890a8b7741d4201908e8b5f0fdc1fe9082827f)) (q (ReplayFast.packedGroup 6 0x202430151838bba460a9b3cb4b0aba2d62908c4db24214d1e2f085df268d0a0615b828085d30ba427d53658d22178498d4c018ab61554600536388a212529b0c4a90b31484e0488097017a032c909535f8ab613f29aed343065d4d6e2a98bcaa6b343dc30e5357812600ac98d476f9fae1dbc6ff5351a6a2127a9aad2f1068e05b49a9c14706054a5e92b857f252d4d4622784d2a69b018c03480bf01a24d329a7c3e30c394d36268843aa6970cc4199809526854d26049809506654d1e9a18035268b05c498d534385aa0b5c01a53418bc208524c4c55d0aa62622963d2c709394cfe153826a90af157442b533d870611628dac05d23694cee3288aa0a6732adc32b8bb6a66f2a8432b8ba092a30d1c1678950a66b196492c53338cb24c0a23cc4b3013611e2998c651156d4cbe2ad855317913e9e7d3850f1d5d4cb62c1914aa657157c2ae8a0ea6530e0c22e53278c9e194454053258fb21f82991c6510c9a2aba990c55f0aa628ca95cc58125714c7e35785e50d294c7607a80b0947b4c74600855914794c762a9855f14694c6e19a8331055e09aa5f4c58717d14c668fe912e97572eac508855d14792eae2b2855f17554c5e98b855d0abe282a98bcba50aca28da688c5810fc220dc6888d29a28a05646945315978e155c5c450ffa1fe09aa989d3130aa6156450b53139786157c50a5311a21e45a2450c6550f791ffe45087fea61f15cc0be8334a61b136c26c8be6a60b158c98251498af24522985c5550ac22e72984c39d07362d4a87fc5e121fd4c1e2aa855b17fd4c162aa855b14594c0e36790bca603136c8f552ff873a350297ec5550ac2156c5cd52fb81e602c297cc2cf227a0d1c3568313186a0c12689c6090c060f1c68952f78d5e0c228f5c69b23d5065604c8194a5eb04d43ea874702a14bce02780b89f5315b47d4527d871e49f2978c2cf068e0cc2977d2ef0caa194c54052ef955e195c5d752ed89ae13e2143c777050d2e169768b851406157450b4b858abe15945c252ed8ac2156c2b18a08a5d7013c05952e9943e15945c652e78942172a972c4a10ba14b8e07b80b2a16f42dc8b445e78722179a970c4f102f2152296fc4a108b14b6e2c18786a5af0e242538458a1d743ac2f652d586be437412d52d182be302a967c0c504bd4b36352858710614b1e12f84a1093d4aee2c38bec89ab169426a86b4a573160c5f048cd801e23323b5c6a10ed54ade017803104e2035c12f525f81a6035492f52978fbe346a94ac15903494a4e26280d8a51f0e4412f528789a604040d2526d8fa61ffa92fc2710066097a92cc3bb1e3549261839215838a044c0be51fba13e44847c951df8202134a8eec1590661471e31b85dd238d3426684837aa39f12dc3d751cb80c205728e3c6ab0c31471609a912486f7136c92f437986f20dea8dfc58717d546c660a85811815469e8d88dfe8fd71f743f54d0d9a1a13f28c9c2bd0549462e26a9168a28f451c89750ff840a181a869c3bb0c0d43261e382298452181a854c1bd01b14266326925aa0fb204c35a5079896e19ba839c42f20e541de10582ad04e141ce20b861ca0ab193460d41838ae6060a80ec6a7215132060d98c808e73039439c500b81d24a4a804c089250d389625291c69be71a847124711895a37ca0c9c339032516e601f85b88b770ff438845af8b5e16ea0b5c1b502d5400e07b918a988b038c6224ff189b249227f7c1c3238934462a98d1099db193c6764c6d81c631b27f6c061239d203e01c880e922b15bc48a4fad8ada3eb27dbc1c90e65232e2bc88ca9f6706fc0a34fb182264a3a6b0c0e71ac13e4e2ad9106905b03dc41647fd81ba1ff23f9c0070fe5328637790d2992f022c366808f194244040468c9724c21a243408f9282ff1b343678181006205fc06a825f038e01ba35fc0cd00c601a461386cd01a21afc2cd8c2c890f121c14a8deb016a007400f826b01ae11627d6c1750a953ea60ba85490d260cd27cac6e30dbe3daa6f5c0c3018a09ac01984589b7b37ac6de82451f2937ae11f82411bd53e4e311892c9eff12ac66b4f6d8966168a7b5c5190b953da60f6926c9ecf18dc36286c30c36186415882f70956335c3028f61840608da142c77705093d7e37186df0a161a143634f5d8a3213a48624f5b855208f277cc203047517ae32685ea9dd319bc8d191689d131a4c1844e8785920cc205bc0f7016d39ee0fc82309c4315547104e518c9e19345d74e2b8ca22a3a712c4d90a2938862b18561140d386e314862f183137ce1fd84089bc31abc6eec5dd0c312df63188b7c86f30de487f437b9c620de61bc837a97b718cc3188b78976b2f6c1ce8bb49b8b18a43138b7c9b53271c4e8839d13913696102822c9b2f13a42a44d8981c605720c9c5590325361634a88231af3179401a4d758702310a223c37508c6111a685c33506a130d61058c3483b73dfc12281da8edb03e494a47398362053c39c876c998701440584ca9811604240d88702989b03ec94a49218106457c062801f21ed245e32985ea91fb194c85c485b847e35e2322c5fb0c8921662aa84db09ed210632685ee9053375c6f9823f1b891ebe8c985aa8e6f14b42c947338a8605f2373c4f30d291af632c90bc8b8f146c32445c3867e23ba2dac75d03c514362e185bd0dc913360dc850f0279102620484010806) (q (ReplayFast.packedGroup 6 0xfec7705115824605d488a47678ae60ee4261914d09d64e9c36f849f092a067c3b385cca74f15cc2ea85cb033e1d9c24b534382ea153288ac69324864d0c2a64fad8c921862249c38107d502ee092849304261bcc05d85730d9e0b24372865f1f5a1a7c9d386b90d3e2a844d68af30c4e45a440988110ff21f5c88a8b6d0736211a88ac6f3098644547b453a78d3e2b945e4899b214620443eb8bbf273b161c9ce53a5826a3b529d1c5550ac22e829cfc6af0c3544565f2857d09b244529cec4e1222902ee16480ba91e30e7447853918aaa4e429c4c6f327114e0e81a8ff9048a38ba05dc21301761bcc2b99382a713197c37240bb81763eb45ee8bf91816161c24989bf248a2c1a9b5d389101549162aa84d9248939c635286a715d902ee7d68e7102da02ea9b2c31506d502ee05d8212a6af322c3e140bb83da1bbc18a836b06de0d2464c82bf01763da27d6c17506620d241a59357042605d498d81eb004a0364228858d1f594d569aa85550aae2e329aacbcb0ac22e8a478c39b16a919de76786c11dd50b9626384bf01b1084e109867705ca303a33bc21305ca19dc2ad812517a919de09282e50cee084c60d8bd526aa0b9433b821318362f5416488f0a6ab339c60253458d2e1daa109c2c9042535e62f18d78a3bb0cfc8ee853889cf4c7c01a4213824a084c34f84e717a244bc9a28bff260e136c95d8d28a68b26d42498afb155219dc0ba880906622fb49b5852505c20d4c09a82b71d9149a619f926782ea0cc291ec55509b6451e2c38d28a16f015c1e78f7b806608b2109c12504253dd691e85129a53204c40887df214e34a429c4d118d3e451a66dd0b70bd920de9178f7b106d23ce7ba881089cf049410984e70ab6339c478849315422bcc85188130f9a19542ad869f043618b493490b891e31a7c0ba8331067e44bc40988110f9a429c27c939d2289139e1098cdb09262f2447888f3265e2b942c090a31026204440d88150fbe429c3f48d11228a16942d1833f068603b4743926502b2322c29c84e70966112266dc2130d3e05d4198833510124c6c19f82af21e20094933834b06aa336c897845110223eb48538d36842719dc60a821309270b249a2935484274e7c109867718162c1c24987cb0df937ae15b8256892716042ad90a70fba4d9489b4213859219dc17286cf02ea15b4743833510124c6c19f834b069230d4878802504260d546f58357034a336c85e83e908a2124c2488cd91f5a149434284ab0c4610e4320837921962da29d0c655156d44ee89d87caa6ab44f41878c3526a94e7e33b8bdca73b15f426b8d1ea737492c25d53258ab6453a97cc4e1264a14e233bd2f90de20c547388bed02b205d4092819717fe2f441b59307067e19da9ccc3110c761b229c1c65f24e919de35284e10b0e19dc3765345805e4d1297cc6f1062a39c40ba8197024a0dac19f92f917ca432c5e450dba1b61bb29b5d161029200bc16bc2d726354be697c86f1062a39c40ac8125032e0dac19f8581273220d441b87df0fb24dac9c15399a45e44dc57553978aa6474484f499f8b02160c4cf534388a64d0a9cac55b0aa62f129c9c7470fe92016402866ea7230e6c9805325a64a144a949c4bd25254e3e41183cea6ef2b844cb813517754cde1c683eea53b0e7442c926da4da17ba738c2c9062a39c2172c2e502ea0b2440490f1253a4ccc1ab8e86a53b0b94933c2c902ea202487883351d0e37ae2b6817506960d5c1aa927524ce03146f585991f5933ae3508ceaa52f0cfc6784f678bba3d9a92cc1170291448694e85a28c6b4c9484f42e585ca2ffc17281250c6a1a7c83cc6b917a10b9683c865905ca496431a81251812339c5ec50798c6a04949939079154248445d05079a64e339c5479211171518d631a8c1517fe0b244da92f9062a2bec170859117da20242c3813522c23b5a31ac2e50c6a4ccc32c92590de2307231ac635181616040928bdd176e4cbc2598d1ba716346a31ac1250c6a2f2499b8ba10d3612cc378831517ca160c67493768c6b0b24092932f0c6a2e2c259831505c22efc4048159252d18d6164932f09b60c54170880902b2448427c44af8952116a172c2e5095e2ffc5b68aa10d3e18d435a88190e1e4cec83c44af85ca04942578b7117a218d49c3c55509b6453e8ff9168895f1a7c2a9858119ce453c5ae42e5a70e04945ee8b7f181630542ad82e50b0212ba83cc2b720f14e36250845aa42312cc684c6310fd70adc77442e58aa64ccc32c857905920b9468484430fd60e542fe885921e21f2c1ab87dd1d0e056490847eb8b02154c9698495101212b40ac85a30fd64842684c5531a114d969a3921099cf16042ad869f19ce1f8441b9211228a4d1e0ac833f1d0d0b962c0855b059204849ab936502b248443f087df0f9e1fb442c85a3072a1004256860105ca4d1a257c4af176d4e2e26d889aa70f4e1c37886cf05920c5417088090bf6067437253898fba14e23d7c4b30f5d4e1e09286f1062a44ce29186ca895f0e64257913310b14e163f087cf10b14e0e5728bbf13364e06270857f222d4dfe17b832ea6fb0f0c302537b8dbe0dba9bcc4b3221d4dde2ad881ea6eb12a422c53738732442a9b8c205267d4dbe2ee8604a6db1efc3e84701a3721c02887d10f225d4dae26d90aca6d3007401983cca24344849085365a6ca) (ReplayFast.packedGroup 6 0x52fe6a0907c85fb1a54311820f05f952f610f865e987f007461f42fd85620bf411b54bb809a02e2a5cc8bf24aa52de16582e0a96b196c11392d8a967196c30154b181f207c2810c40120413f2e2ba83c50a15201640285ee9cd307247344f878af215cc2b68b9a905320a47c3824504823e627c3cf8704963f2a752c1b1035206d47524da780b652c2077c0e701d603bc6d354b180ba01846c154af8b420782a56c05b01ce4812945c2db0669223e366888ea2231a842bf91109eeb1a947ba86ec816b0dd4224928b0749011602280b4a95711b413d8a80a953013c6aa54a780aa142aa52c34105820c7aa51c6590c114ebe08693aea943114c1c9501789460fb27c7cf8f1f46405c11f8fda9f1f3e3c12682431f853e3e7c782471ef1527e2e581010b9d527634d85630f791d7e318875ea347468c337475f8c563062394c75f0e51222e44580d8a93737fc0a78ed4a9330b7c1b754979bde053c7645451a8a23702a4ac02d079d04f6084813ca67b11fc99e54938212059a134c21104d14a262548543251152460d5814f2879523e1a880c3099d3a5e0d68e96a91b05fc45d548b8dca122c08184cea9130ddc1ed520f807201da0f1d20f03c529be328864d14dd2b2635186a11591521e06080d5099d4cf6250933ca8ff006ca3f548585820c82a41cc6319e152060e4817a8603073490342fb86020bec1b34e4d811a022c726547f80620f3a81dcfd105ce40eaa3ec79d0e55329e07e8ca6a8f7196c300547984160ab411b54779ec2012406190dc894f129c1c483eea8eb014c0ff546da8da15342a4860528e70e0c9ba42f180ba017c17852e78b1a4b9c2a35471856a19ba6a2c57f1a891e1e2af8786a8df13648a7546d8d1e15242a6839126e951ae2c58167233e1f92a34cb3d06822bdaa33c575093d51961a78366a8c70ce43de4c5f8d2e0ce42b28c5ea8c30c3c639512d8d9a44b2739c0571ce5517e3f686650b451e163c28538a84f509c682470d8d4e1c3489b545d84c6084a8c8c1bd012604048c8545b833605f2a2cc20f0475515e1bb83d8a8ab044c7db545386ba1b926cbc5691b2d1eae3e687aaa8a3053c759503f9fae0b9c81f48b98cb622e2a27c6c11d4d51361df865b1e35512e352870d245d5126a1c85a8a88f50e483147078e0e08c2a22c1750d260cc268cced71a3238028d2d1a507b53db62ae8f6ca887057c92b54418aa6157c439543f89b21442a1ec0e503ba483e9078076a69b01a4031843b09024d3283fc3f720fd50ee48c85830b0223e2a1bc00f286d50e62c18852a86f160c46254358b06225a98cc55b2631468e8d186b4a867019c03294318d221a0c184542f89b250b68ff86b4a857143c008542989fe1a52a13c8130f9a442a955c6af255550961878302a81b1abc31153b7877e3c6a9a1c0af276d4c4e2b693429ed31bcc7b45305a60a4c4a864c65d219134d632c8d348b7303842dc4ced8aba33b295ec65b28193a662b48e989f67042c7d951818d9e46028d7c033235d447e02e92bc9ecf0b541974cc58d32447a0fec05d03f9003602e800c89331aac7b3449789321b8c24b4801880200f403b4011829e402c1fd90f3100200440028cc491431a6445050d58b4643543765423857a0aec06c54218aae1e22a0fc055221204a2a0ec5190b9d4dce2b09372a83701541e651278ab2136c27c9127032550663278bb6a82f0a9415182bb04e150562c09136a32702948c954138122025c24e53e38b5e38549f18e30a823426c84683fd1c5d02d607880b4a81f177c1db8600a603155498053678d221a0c1834b51a6ce156c2b08b50a68b15749a2540d8bc20884301540b85a6454aa04c6890c01501e22d806ea80b01046c453859f7a38c41208ffa86f74e141bd53f1858e46128bccc2322f222f27ffc3c5093d3e2e0498095066939ce04b93f09cd3073c1984e639cc63ffc739827b1f2d398e731827504fe39a2731ce6304ee3e2aa01cc910a9550062ad85aaa7ff30c430e53fd854e09b2911c6e5244606929fdc04b22bd45f616f9064a2f345f48bc8277184131160208c44a7f3081413753f786aa3a1a9fac1c722a54fce35f81a501264604086922500aa01bc9f8c38300694fbe1578270a30300cc01786cd22a6460406a845f00dd32761848c9d06094fb61588238a7d74d842a653e98d2e317a9f3c337236d4f9622984949bdb37b480f83f720514f8e1fa8e1ea7b715b49ed53e1a07e4f7e3759062a7b713c40b993db27bb4dd42a653db8ada4ed42a4845902e643ba9ecc16f0a914f5e08d90c0a7ab1abc9e38694a55f0e049e64de59bca36d49578f78822f0c2408b8694a7a70fe42028df8a7a3180c2ef85e1279f046c01a53cd85960b3401a53c785a24f323b8c0510ee137969e38de4a79b0b4c01a53cb9b16143c71153c98cea13da9e3c24b047e37229e2ce03202e09147ed53c3844e0a929e0c0af1e19267e4cf89a90b0e26826f2cfc3255e37929dfc6b10d294ef62b6816f0a9935362b98d4ca777043c08886949ce31a7c73853b9838616629d6d3ad1f8609246f253b78af2174a9dac56d0a8d22de45b858311654ece3609048a59b155c96653b1814a06929d7c4f10a914eb612382511b91227e34b889ea757193c92d4c538692314a9d4c57319c94e9e255843e8ecf3b743b34ee599de33c2770cee51b02)))) (q (q (ReplayFast.packedGroup 6 0x2fb468288110ef21a1ca8f812d18021f9409b880d10b208bc175890d826a25c242cc61d27fe0f8c1f2933508b12036a9389b48fcb2cf4a9389b08e472fb409686af0d0e1f945fd85871a0a344439194688fcb04dca5a8bed2a3e1a1c68293e709b21f9454e85870aaa40746948a5e8fcb547c9f3813717da246434187e50aaa4bf44868659289e0ed49eb86028fcb136468286970d06509c1ca86010c961dac10983372a422cca09bc6850d0e547c5f687e5101a30042b681370c4a45a44098783167e549c699895c8fcb14b42c8862522d220448538587228a13843eb86110d561a749ce87e50a22144c2909073086a0b9c2148fe71baa53547fa480d826e18948b488130f9a2fb409686ab0d022a745fd8bc30c7214845b5812126e60adc5cd8f870cb226a48af80751bde319c6ff41378c4a45a440887d70d0e1a143088bed025a547c355869d026e30042c887230c7214845ff87e589c2161c688851305ce3fe2391cbcd247a2fea09bc62522d2204c3e68bed025a547c09b82c10682549c90c88ef0a1e161c4d8860f0d561a0431c865b0a4241b482983570dca15b47c38bc326e62daa09bc62522d2204c3ef87cd17da04b40c28b23167a18e4585937310b22c5c296856d29c904b634e812d102634c2096d51f030a1a5c34e87830f9a37cc5dc8bdf05820d0409684d9243234444068139026e161c2ed9523064b52948db921d0e46059a096d51f17be37cc5dc87832a52547c1a082c1030a1a744d08d05243234444088131025a162c3bc946b0fca0bb419291ef243d216626c8b33162e161c2aa88590a6e0e54221934297bf547c5dc8bdf0d0e1a146008b3e97bf46945ef95298aaa4e2a8d2cd052a3e46942c38bfea34b136440887d70d3a1a1c2898135135225c42aa8d2897731a745dc9529234a2f0aa94cbb90d0e1a14600899596462654a93c3410582549609a92189be737cc5e853e797722f0c34e91a59a0a20443eb939d132937ce3e68bed2a4622846f985510f06547c3429307167e34ce9f3834102b234cc6884df38aaa1a1c3428c0109b2547c0c2869d09f60e6c1cb89a91a0a206c3a288110fae136409a815302a237cc28980e50b1246940f055238daa441aa90c8110fae1a743438587273a34a44b8551f8d5e2bea9b0c4d926b70e742b084f69803347c9898e6926c12f4e600935b17a5516e37086df092a12749e0c0f701613c5632e93c09e231a4434183048347365478a82411e21043e170810f009a068c0598575025106ee0dd86faa65312149945001821a516a74ace95030e38fa638c04718e13e66a8f900104f63e62a8fc27f04ee3e326e2c0ed0df52dd66e28b74aa37133ca8d84d32a3b1974672420f841e08e2025c04b21b95436153950ca2d71084309916b07d9371e2198dc6905f0fcc417551b899e15c4269551984be11642b58548aa2f0cc413846178c2a185c34a55158832310aa89c3f323b554463c884ba801301dc00483daaa1f0fcc6274211842209c2a86c28b057d542e0e5814c882703fc209550986ea11228c3c823230d14fe254853e810b10540425507852e1dc2a82c6390cb64b4aa81d5031c2a0fec83d550387e60fdc714550185c253fe0298128a9fb257ca7dc657131953e63298956a9ef09441258fbca41703949054e3da9ee09ec13a8e3ca9ef38dc13b8eaaa7b315b49ec54f58af2125260cd2cb1bed02d623180b4976b2ed460c520d81ba4832a79c1771d0d3e8ea798fa31fb6090470154f3a9e609241218db4a9e73de41278dc8a8573f5479e8fd91d723f44a158dc8a9e30cd40e3832ea78b4eb49e24db3994e09326d7cf2f0492366a445c24f04863672414c11902f50936414824d111636bc414824d111636ca6e3c0fd01050936414824d049e090c6e34daf848e36ba4e2ca690ac62712a77c3fb07e638627f6c5630aca2e2244fc6a1113d1ebe2ae87ae9eef12cc2d54dd98cb215d41e29412804318c449d8021019600b41f78625062a42826d8c6cd0ace1b926b3c65d2179359634386910c31315628c914c881318941fe840891170924128824f1eed188632c92130776504a010c62111160082499c09501263152445c62511d224ca310c0210c4218946f040218c4a24bc06580c9018e008405e888b0c3924ae6b2892b1ac609d46b3492b84ee09ec6d949238ace1532310c621124523fe0c381de918f141c1e8462191fe189449586ab118e1882495c62511d123fe315892a82d7025404988fe82973fb40a5816a9acb35946d8827f1bb1248e31589229a27196468954ed8d0e0b82a27c6590c013a8e751944f1d3d53ae01884ef19b252042a3534ba69609949ae534b806a05e49a554e98766114c2e951158d9e05d488a81a528a60cc2a73c4510b1a151aa72c6f90cb6538459f8bff147649d40578175034a538e1ae8e86a9c3196c67254df8aba15944f942298cb60f2411454dd8546536e07a80b2a6434c8451d855917fd536619d855f0f79535e0e8836ea9ab03a466354d384c60cba8d5c64d235553460ba92f081030204a2b54cf890603dc25084cea99b07b42e754cba32a1e52a64c48d19a920060748800861b1abc18654c79fb63b641739042a98b06f465b54c38562458c106c237041a0b82942c2b1250914fe1c7853f04bd53069dd8034822f0c1418481cb022e051a9d9d3b320f5) (q (ReplayFast.packedGroup 6 0xc1c00594c09edf1894a3b804921ba030c8e686af19a235940ff830728ee0fa40e88319068e3dbaa97c65d17854f2e21593ca9e1304ac0d58ea503723c22a96c6890c314f2e0e8842705be404c333905c8ed7280c5088a051c421daa871c10b246a051a7b7c36f0dbe41dc1504f078d5e37842ee838d29813c1628090e29e03075c4fd4ea1818a3dba74ed3cb1c653a5e0d58f069d273a4c0d481b11d393a4e7808e929d233a440d881ab036e3c12748ce91035206cc7504e919d2e3a42987d30f0ba1334631c8de09053543c6688cac9043022c4104329838e0ca4414552b818203542695523835e06e475354c180c6011ca60463f96ea18fc83255218aca261a974d2e90ac615845085495867629629d0c5670b1a152a856c3ad16d5330e08184d2995f2274657945688bf072425491550062117a558c6870d22186a541c49b198612523fac7f51762195c55847f58caa194c5414755a742306a3a9c6a50dd91d467e5868f1a6919f634c864d28c50c863c187df064219f48564669896619ba0c9c1d70d2e064c3a987510eaa20543fa91690cd216aa00cc0192929547e31c92d88e73061c39c47858f0a521258bcb170abe27aa88ec829223a05ea070c0e102b9542e32689b8aa131a1c34686930421540e08a950aa9df1a4434390770c3553ae8e8854c8a2313842c38510a9d30d0491754e7868244da1efc1a907bd4cf62b4933ca5ff194c97f43f987f253baa64c56929d152b622994eaa41706ac9055469811a52b2973c56725cd4e76017939ca7e71b3c9f940bb8bd202ea3b3c5190ecd470612291c0a7eb118ca84519d8de651a26cec5711b3944e61489138a2f346748bc53e58ace539a907c0dd241d33ce2b48cf29e77067c79d4f45832e3d12726c0891c994f6e07b94c8a35f00b48d7476b8d361daa23cc55f08f132a602e8ca883fb06ac0fe539d80364f6a98fc6a527394a76329929c9a13194468452118ca24842987c567261d2dae2b593e485a30b4498f4b6196c2160c5b54d75986235d424d513f81e6335247fc053227d0f7e06f88fe827b06c409e400d8a1e00341ef5177852e45da9abc4630b42111c9ab85349a7b374c69e8dc0a0eb04349fa4e898d0a3a22486d503121a41d2797c6830d221a24797551d8ae2196426194bf877612529bec6f126f910ce219842d11954c066ff8c2f20b9462e158823c8fc715741ce94be8a6f462c8a5446b904a4c043f1846b0a6d3dde2ae8f76a1ab160c86a5303842619749814e65826a3992a72c1351ded20c62c18341106151f609a947ca3fb47f485254d5a4ae06246a241058d42156c89788130f9a441a052c0a5020953362208c37087d527e31d90a0a937147476e50cfa19e12947b7c0c10b311b067b786c11ea126a60e189a8a8fb0d04160944aa8e30b049264d078d36341a398c6f30ae61cc469548f391e61ad29b5c55902be4daa3bec5730ef951ae3248378a5ff158497f4e1f8d36387a78dc3951e3551a62b994cca85f1b4ca38836ea67b3a6499e8cf28267197493a412f826604bc3815427867619443c45089826a38fa486c90d211130f636684e900a630f2140c65105013aa6a4f84cf0b9538f69a9814c8eef0cec04d85650eee0a22667c08d199d231e02a88c69c773aa471e8e3a841f0c1c18482b1041d502e15582bf018244629f3cf3d1d72053c6e453d98bf2190a9bec31526f94e5e09a8ecca6fb0b8434386c6a1fb146c87e51db80820e8ca3e809e9fd301848ed424f8482093c7f45365885e132a97ec59b02ea0d42971c14f1ae54abe0d581dea54f1bc49b2523d8776528a90ec33b0672299a8f7c069255d0f5634d83d4a3a305ec0c081c90a8d384e70984691c213b066a88ee29d53026471e8ea904fe3b028d9c039007e01046dc51a5871a43da8a3c01d005e04a2836c02f00664da468983d09ffb048408d8d78903f127c2b5825f092d1c06379927487bf143c1ef4165811607dc380816488d7118c235881e89cf0b1c9f884e69f7f33dc11387228ea70ce43a981929f0b04340be4f81809a4b8a7a2c10d037a05f279dc0f31e6301340594f2f871a0faa70dc4f109de430229cc5530b02474429c4b759c362dd26cfc58f27b13676340951c9b37366c6ce8d9f04823cea6cec24b047e36726cdcf311b3609147974f39805e006c1164dc38092457a6d7c33924b536b667b8604911736b44458daf1b8616847c04dc39f0a09246e1488b9116093c1218dd50b4237426d6cdad1e723efc2d08fb89b5b41b46d682411e8a16847fe4dad9b5a1684719506da54e3fda81cc6a90c5a50ba7fac39d122d3e662ee863926f93e1e370849e9cd7014ca304e65a2d205443a2881a8637410c803831b1e51106e163830f06d20dac20d83049c3f158c6834df3955612cc5414d338942120c22d4d31812e12a48d94c018afe4e5a5f1cf991cea399413a8e6a97bf1b7c1b44bc38986435a5dcc6650cce40e2599cbe30b062ff2585c1c922a526c6167940a935343e42cc49a18d0a1a4c183499581a608e24b8ce2f0dd6382a486d5030802387a42ccfb1060d1f96a4d8f52850f0cec32b809b0aca0a1a391c65b0c0d04de2709146825b0494a8f86870d0a2fb43918c01132a1a14343951f17da1c8c600869d09b2341440890a70fae04b489b851306822432096c57d0dd61c8c2b686850a8e) (ReplayFast.packedGroup 6 0x221c11685c10dc922e69558640915750cc034806700c60a647d1940d0c81137626e88a48b831bcc034806700c64f141b785fd0b7e170421c488780ce018c00b80251bca4f142fd822c8b5b0adc8d144dd90be1bcc35f88870afa137428c85b70b5a1b944558936916704d428984e109b2239a455d0a310261f3406780bf1a22407419f836d057e0a3c32e8cf1115622bc45993611171234674c859a89bb1374483489f80ce019403182df1b36525c4ec9450911b0194031835f06a63d0416f92c11b0e0b9c70544dd89ba019c03280631119221e26e8887113d0bce032806305e6361a44fc06700ca018c483888d826a361c75e82df2581221e26e86bf0a3222348518813113e238c31888d1095a130c2868d0911aa221c97f865b1201227e28c8023002e04d4318889f00d2019c03280631d7e3a7412082df1d69238616f824c911b137406780bf00ce0194031890b026a2384312862b126224a4a5a82bf111a0adc75b82491af9238628c806700ca008c00b8cc911c2227c75f4cc98a3201940318023002e362c44fc42f113d2386122824111c20b7c74b48e18a321afc06780bf00ca0afc46884ad0a1a0a6474648d18046005c44fcf690251137606780bf00ce01940318ec90a32227c66484dd121604d475c8d7f048a09041248ec51d5a3b6415f8297085e10a4a978e3f1da63b3c23988e089bb14641f8806700ca018c85184dd11a204d475c82491afd332637986bf019e02fc034806700c6008c00b85b70b5a04a4695836f0dca0afc14c865b05c23e8c34986870d220bf432048d1a146204c3e6851907e2033c05f806700ca018c26e81351d7235fc76c8245048210bc2148ec51d5a3da47698ecf057e0a5ca978e3f08e6234226ec81b0e8a204c3e6859d00d201944718edb1de6137476882e719913bce0988ed7035e054226ec59d00ca018c011801709ba35ec68c4cc9a56233241ac929e9db701a403380651d723f447ec813109b9227e76488612146204c40c870f1db61f3431885190046005c6bd8853109a1364379889f0ba2154427c489f8de612b4261942f113e212a76dcec910c218c4379857d0b6e3cac4774ec990be241c736c1351cd93aae14c822c9af707b409448d191a22354722886890b735f442d8d7a85e7019c03282f31d913a5e03380651d56090475b4c4fa89224623f3c1091d2d162e092852489bb1bf42c587e723ae313c1ec84dd09f53a5e29681669d1b3ac42178eb49ceb391443149d980ce018c4ec4e6f815e197415247e38ca61f8a736c0651da939560d781de9ca740fc76a4e2d8592499a711c9b1225e206c3f4889710c6143c8a54c1980ca018c60c4cc980d2019c0328cc89a2b1aac3634ccb8d7e008c00b8d4d0251332681d8eda997f15bc7b54bdb8ade172a5dcc06700c64e0a524c55928c5276611f89518496374a196c1e92761071665f811322c207144a842698d2a0cb413449b18d421a8c44b47a9866e0ce44eb474187f238b483f908a855f0abca84471181ae0d421fcc71107f2388a39dca4906762762361c63d077e147436186df0dc242ea395c6830d0a147468a4705812642a2336c62b17b518560058dc2874b11cc02083f306e620bca6583a487bb150c1ee45978112023c72a4437811646d21eec9b1065e454a0a0c093215e3b047c240499e9639d40c38f1c80170b7c0e8814100d60124005412b82b61732024d3010cce404a005c04921ba03f40a0800b02564f2c30a84368283012410193cb249e51dc86e80c3239a10d416e82df083e0744357952d00163c1c0ff827301b603141f4843107e20504a9786190bc611641ee86670b2e1cac8078cad1cd9165e3d48665205a522481743dd80ba3d4482c90491cfe06ac664414183a2012410193cb249e51dc86e80c3239a10d416e82df083e1abca96800b1e0e07fc1f4901b04e6031405e82e3246a10c41f880630c32178c6bc8ef3103e116408381410b320f7482287050cce40421eec50f1772417a0a0c59707ba1e94879928302823a5c0d58f0b0cda3c0a2cbd0450e0a165c3958741195a4a0c729470580ba40a474590871eca06ac66545978e0a14b42cb8f0902821cec8fb8cad1d1a19b473747058e0a111c3339026a037493c16f81d126f53a5e9418e9702813c1e05e84351e0d3dbe838866720353d1e34c869b17ad3bd623484bb2496028244fc64f113d3b8e03091d89d831b3434a8ea789e213bc01a4e438cce3d1a005d0e30015354631d88e8801751dc187800a871f0e3c9f840a39aa23b047718e42801751dc02490dd0186473435780fd01b602f41f493cb07e2080c031800b1d4e440c8b586390c1a07fc13982c7060e043491282fd006a0dc48d7838f030a028a753c04921ba030c8e680bd00c63a9c779c10d1af13a9e02490dd22ba51dc06191cd0d5e02f410194c107c61862005c6151ede51dc02490dd0186473435780fd01b60fa40e893cb07e2018c66881ff04e60b1c183800b1d4e0dc42f193f1235e18641c781852206028e71f80a31aa23b04771c4731de9028e051872523ae0f6c7774ea7a8ee012486e80c3239a1abc07e80db018a02f41f48319040653043068eeb1df639247538e9b1de63b8c02081a923953dbe30a8f6e9dc711846a884591dc611cc7214615a8ee012486e80c3239a1abc05e81d10406018c30a83e3278e))) (q (ReplayFast.packedGroup 6 0x3437888c30dc615bc66540b3887612b48d140a386e60e8a034c2270cb63c62033c6590e9901962be85c280c7008c00b812900b31bcc8f64027824a02c2006c00d119900962be919c801b137448c800d0aa2009c02c86a1214a204c40d87df0fd2009403185750aee15a4425883f10aa15fc675909f1a8a443c0c484672689018e0128059004e137448c90a510261f34350800d0aa201a4031884d0a4a241c885402580b2009c26e8919004a429440d874510261f340068067014614940328899112615b473a406580ca04d476a888d05e5028e48c85770ad221cc44c81d7026a0542033d0a510361fa440887d70afe13848a59117020a218c2bb889280b3009c012800d09ba246406880cd00ca2184454813500b2244c2c9857f1dfa141429240598ad215b4272402792160094006855109ba24640118017004e01644298d051a22204c40d833f0f9a1fa42d280670ad215b4094406783a6246403385770a0a227c45540678046005c094819d1d0e019c37e8893203a22ba033c899203a22d202cc4dd1232019c02c943880cf137400680cd017e07c42b6943a80b313740138025001a225ca1d889f0ad21492013c00d09ba154448c80d1019a0194031859910a6341440d87e9004e50ec8898d18804f033405f806500c615a42b6852503e21f92012c30f2556240c06684dd01a20c3c03280670b320c0c19f800d123202fc031802710c200942c1857703e23462013c065061e019c181833f09ba20dc48c402591ee432c485400d819e009c2c584dd1232033405f806900ca018c21e8625117210fc09281f1014610bc01288611086214c41f89b10abe00340ea81d900b235fc7688cc71d9d0166421806900ce01647e8903b1f3a4a7c1ad88c280b3214c4d8883b12320344066850f221e479c02c9512801b01a403280631ea23d346d08f4f1d3e1354074837302720032012c4dd1232162c01380bf019a04940f8843d019e22e403292b1004a22a44318e2311b5009605f84dd019a162c013843f024a07c460c80cf087a4ac41b989190c4a028c21792a900ca018c27a83f100b220bc3d091d723ee1e5c01284610746000c0368d7f1b4204c409d40259232034406680bf002e02cc012859900c624044714025923203440668017004a08b41398cad0b32395c2d08e82887f009c21e858b09ba10a406680bf1146246406880cd0b32221a21ec065004e019c03193c50d7e162c7d18017004a033c116829918b60c0c1458cf118fa137406880cd004604942cc817b1b2e50ec68c86a710c1033e26e80270b160efc956891901a2033c06680bf00ce019403182bf278a189431c812503e21664051842f10ba4aa468c85a11c85028e034806500c61f9474c843910c2214c42a9441095a4442013c58b087a0b7c21f84dd019a02fc45b8429085e228c18780d1019a009c2cc873f0146115e22c8cf2814703340688599123202fc0328027002e50ec22b888b10be075c092887110c621a405981350145217e430884b131226c49bc473f819a03442cc89190e7e50ec445885f03ae049443b473f8d7e033403380630046365c092817b0e7e19746338d9b10be075c43b473f819e02fc0338063004a0afc13588771b3633c40eb833f28721cfa45bc0bf09ba03342c582df024a07c448c80d10b320c3c45b9435113e50e245bc06700c63eec71782411ff1222e03380631e6e36ac1208f42887b162c26e843c887f162c26e8625087b019c03188e1087a1afc0348063002e00941af8c67116e10ec1df8eab12320344066806700c61664445443d81a202fc0348063087a10fc1dc84d08b17162c2724907872a10e42569439221d230e35f80cf017e230c372490180d2019c03280631202090479e80e5285524067998fa10b423e7a47cc0cd18e643c488c836a91c7368470085a11bf9230e90d836e916f034406780bf085e108c801934d057e174c26848ab90c6075c4214845a1e6402a353c845203a210a2c5c6a7116e162c26e891901a203342928599115650eca68943491572ee41af90628d4f162c26e86a7115522ce19f8e2c9157246406880cd0a4a166448588ab0b060d7c5dc46a789ba24642c581d3116e230c35390a31022206c3eb87e91a921494471943b116623e2471c06700c605d471693f706b21dba461c6a710c22134a1c9318916f230c0338065116e22bc4718d11203a0cfca12889291c722dc26e89190b06238a45bc4dd1232230c2c581d3116e1a7c98c94350afa019c032830f1d1232cc473c549287522de26e89190ab6230c2c581d30d464c6426e88e7068222da473c4dd0afa033c06682e306a2239c29293e091cf230c26e89192146162c0e9881b0fd216ac25680cf019a0b8c1a8835f0a4a3dba461c58b03a6137448c88f71186156c473830f11521a9c1a090db0b06242a473c4dd1157246406880cd0a4a1664485858320c500ee01d9490913f223444f458b8b16137429288aa91ab0d5c37248ab89ba246406880cd00c6166444382df1156227c7a0888d258250d471748ab90c221340828852910f019403187e5288d162e26e891900ce0194031830f06060cfc2c587e510a6432c42645c18cb252fa26ec4dd061e170239fc8ef10c1170626e86f30d7e019c03185c10e7e1b9432d88ab11724f122e0c6f30d7e033c05f806700c6005c01282bf1bca) (q (ReplayFast.packedGroup 6 0x313ea75810d0a9930666478308846b155c50a41438d5e0c141838235028600a25dcc6cd09d21a525b7c6ff22f12d9695d837c8017002c21d47a1803e1e82537c12714dd2d8e2cc8b61839215325adc56f0d1e178ca5383cf21892166167885906611c162f5870501b12c3e167834724924bc23bbc6570eed29be08f80349403136470f458f8ace17542e7858f0bd527f62b18555145d27662c6854727ca3da422a92de8cc3160c34b8660938b15742ad8b86936322942734661a8be19843de498982160c224bfc34f01b10bae336916910261dd43fc82eb14de2ddc34f85a912fe049453889ff13120cec2b28b530c920adc5bd88470436468c9238289072a12b4117809927fe125a4c4ca71125227fa4bfca6f01761a7c4bf86d5138a086c85c867916ba387c4ff497f8d3e25fc10d8a7092ff42e433c942d16b924de086812890c738c49c294f7117e40da0b1c163169520be09285268e4f07b42b986f30d3e00942ea833f095a244c15a91a285d71c9c8b4881316ee16a434b86cf0c9a0bac3de879b0cba27fca4e855f16ba2dc43798c568f372d4c2b289fe85d716a439386cf05d619744ff874d16e2260c29b858316cd0bae36a8b7722d21c9c40d87e913fe2d4c3cd82eb16e2260c3fec1d71eed0bae2d4856f0e022ddc8b4864d159620443bc869f0592049c324915f0ffa33c419a833f22c2260c5b3924d026a19ec1758c9f1b151ff6149828f0f6f51e4126479b90261f343fc8b5316ba4c2469f8ff48e4f1c9c8b4881316ee16a434b864d0f7a15443cd87b716e21ff42a9865d015e218c5b647fd96e215745a947b796e2156c5ae479b83da1e6c0928b5c8f3715442aa856116da2d4c0ba8c928e4f04942d48b7722d2204c49b86490daa061413985a9062e14ac090878b22be1e94393879b0f6e38c44178461015e1ff4747482f8796132c8419097105e00f484792d721260dd4223846327160e8a49bc6d50da61a7c49b8913056a468c2568b5d1a820e544659308926f23ac19f834b069223bc2be8f6905ca2d742c58b5290bb210c42e432186720d04a0a858102be0c8441a4931838245940f8492986762282485c3371141241e5b085810b0e2d8a46dc0af0af206922d4c5a911b62de45668b0f0d3219344858a01067222545b7898516d21c3609a82c106821c3492647818682429c3c08907226d246609a944a8e1b1dec3868783120f15f44839484922f04d42c3870c920f05646cb48db8cda2b2c58689070b520d0446d864d122d22560af85591129245e35186b511de1adc409857d0f0652140ac852f1b2e2db2483c90b120d244e3799230921704942d448db92fe549c5b245a996fe19b448585a922d2204c46d8b5d22d2204c326949d13fd236e5ad89fd11b65272485c66d161a16a45bb890b158e2d5ca938978921719349f4855b15960d04293802516e116a62d4890792162c322d4cb7f0cda241c5868b7716ba2b2c1a088ef0afa1b4c8b488130daa350419b86cd261229c46b3865d0de616a2485c33913fd241e33689068e6307b447587312339241e4838b7e804b0094477490796da4e1c5ae490381364222480cf85101123fe09a8ed891f30e548d548f78d264312478c4ff023e222c34a48e79c863d4246dc64d16ed233671f8ead04f63b0a464c533195d231646288c908d2118c73c48c9a08e11cc73e400f801e232423184731add231673f905908da4122461c14f035622e601e943c916f525c7a448b58aa64442457c649115719b4832470583de1752006c00d0e09050600681409153003476048a5801a3a9a451c00d11fd1cc60068730913f00346d64899801a386a44bc00d1f7d224e0068d30911b0034836488b801a35e2443c00d1ff9139e00684e690ef00348c34873801a39ca438c00d269521a600693d490c7003488a4861801a33da42fc00d29052176006935c90ab0034a114853801a4642426c00d27a1212e00693d690870034629483f801a4f32172c00d05c920ee00692929053003468947ff801a36123f8c00d23f11f8e0068c628f4300348d7473f801a46ea35fc00d19c1111600684448d4f003486040d9801a03622f5c00d215500d6006803489db003427644d58afe47f20cecb55033a13545b94133826602ea2d4c0af0ad6204c8ff87f91a82135c33c83950a8e17b44658451042e330c152458b8c4e1b541ce84670ce619d43ff85ea8aef19746ac44e5858e469226ec561073a1f8c33986750ffe245a26ac4b320f5119e97f907c887f1fc433c85ec887b197405782a282c712cc5ac416182c2058c381435b8afa3da217bd44526250bce3499312833b2d7c4788b7882770484098c00d1f52347c1328ea681a3196486b40cf85ee51e2066c3b30efd018e28788288047003409093ce802f08cc9cf400f9c2635aa006c017019a00340078023062a3f1c9be90f10a36314403191191a55008e00685a90afa04c4067800f002e4df417090f10a3a1a4c6288023196606844734023801a003c06786f111f20dba007c00d062a003c068802311890346011800d293e240a011c00d1f8e04ec0118e6d1149008e011800d0a361474068413b8046003409d851b189d04ee00686f1258a1b1a011c023123200342c185a8817f0ce470f40238046005c6bd80be82730fdc7f14131801a03462d494371231033e18a800c817f) (ReplayFast.packedGroup 6 0xa9c1084ad38d421ada4efcad313b6155c4ef5249894e125288ad3a322292a065408a8f15324dcc538506da0da156c2b18a3aa2bf457c2b0855b1751491e8838b96a31b12cc3278f771eda19bc0d7918ca4631b4411a502fa05e4e542aa8bfaa437031479851ff97f6156451b51fd8186545a8fcc07f196a0a928f7c2271c9e4ab417083b1078620fa8f6c4a7087121de10f887685ab0b5413291e7866a53c47c251cb9cea1a9c41451bf8cb24b4ca5151bb8fe21c8a7cec4e927ba365a591c21316451d466ec87511f3a3f2a8dac3bf112d46be32c83b516d546ae41f82e0a3233bcc10f80228247451c16490f1263608ac49b411d824604744305187a2c651e467851798abe4fa28b5c04d126d457e5c5855d17a1423e8478a40a2b3359c09451179686119c58e5115971650845e442c59c9e196c16251138ac228127a1c5631e8521363cf8efe858b048442642c3858a0b0c37a4a6389da099494842a99a6a37641544a0794c6281a44bc11f024e225a6dbce4f0cb6503c95e8a6e85d71acc17541319b6e04c209dcdb7027504ce2bc81328a231a94288488d8056223285dc0ed217500460728010905339d4414477d8de61df200bc5e5002d1cae31e872a9e0b0e1478251118ad652b286bc03127393d1e36e93f29ceb177c73a45978116165a193c6971e8d0abe19382ae85ff0bfca81412f80ba04ba42fc84310bd43061639500911b00744464dc5835e371285dc1af295d11e632b8478912f393c44b4871a69221c2425c84b1de542c63268b00a15f413c82b83f320c142ae19d8a8ea153015462849ed93da0ce4a4a49ed93da0cdc4e4509fa13e0cec19b89f8a14b0ce44e0509f94ca0ce44ea5093943a441c5145091977e04dc5e4508f8c62283c2338a1ca10b25344f38a29263e28ca837c14f133d38ce842909107ee38ca834d06f1c1a0fdc834508b8996469a808d011141d33de629845901aa430c67b50899e760dba843c82307a701541e9507f824e4e3a83ed00f122941c69bb856115ae2e4c09a898ca0db2f442af8a1ca0a3154c2af8a2e9f3f3e7c607504793c61564577503f95c2156c57b502da60e40b281dc5670ae22e82817d395179940b69978bd0a0530d04a385027977e04d44cd501b93ce158c57247af83ae1eba809d0111466155c50750118ab215945d04ec1a6563b042b28ba8a01f0ebc537500b939651c449e50038a163ff62758a6e9ff30c64a6b4fed83da15cc08681a49a1b1b546864fe3946e0cec55249f59fc627d419d8a609fc70cdc19c89d09f8f2a2c19d8a189f7f4bb434a4fa98dfa2f824a5c94b0676257a005c5dd271a002c30e4f9f8abe2902277c5e307c60eb427794a0999703046654d6f80420efc48a8d6f1f3b047c27586a69a6334c47b44f6f852e45627b5cf69084646727aad207104e06fc1b54f518a323a6476e84e925ce314c1d784589e9f13842c3936a9e9b192c62b8e509e9700843128e8e9e9308ac7cc4e8f9aca0f8c41f4b9d9d1e15945ce4f438ac2250a7a0c56b0cba127c24a80ad0152114442188709af319646bc42359c4208d42b285591705298e2a98a08941b298c7f68a0c8ed71dac50e8561141d1dae2b18565171508d636a8e21046a1daa79bc33911293cae50c910714493c760eb85aa9e331a843518ae89caf534c06c40639eaa3d4472b8f4d1e9e018c74f4be9a5722fa20b8c17100693c467438cf102da517406c4d858fca36120a5c10902953b969858b870aae2f12684cb250ac22c62675cee51a112cce5998581237d27164e28ceb17493c2e51f833b155934266848a1894c73fb450d49f793ee274c19c8a6293ef0cec19b89f685af05e416b4901a1e20b244804f098062007c0944f07838e430a1e0c3c1075e20fa781cafb0ab62b92779c2e1024220fa761cec30abe159456a4ee58ac615845054edb89c63b8a49fc93f12cd3b461708f3929fd3b261a58cf09d87276c2ae89e09d834cac51d4ebd9d7a2b3c2b289dc9d7b158c2b089da9d6f146476e4eab878e213223dd36d08f53a9e2ab855d17f935ee6bd829e9d3b035c87b43c987920edc01a4e978cba315a70ec15b0ba116ee1db82cb14dd102620485bb1c1e0ffc70e43fda7a637f41fe905095a715942ac8ad29d1f28bc2ab8a0a973b15645ce4e8d8cb244b2744d1ef1ac939fe3288a709cf3034c1a58ee48c13089c3044d559aaa310273ac3b5289d39ce151829f01ea3cc211cd1e9047139b69dd81288cc3157c3304e4389da142a711c5df09d64432705c651156535166a28ba70ac22f3a6eed36f1bba108c96c86e30dbe4dbc2ea8e0b0ba1377696c86e30dbe4dbc2ea840f1bb936ae32d93c29adf008431286050553177c6b7420f8d061a44344868f041e042c0a380d3039636aa11cc23905520a7a70dc2a91931384e06180d709a1002e00586049c173dfc6ee4dad98fa17425b7cb6f00dd36ae2f082391e2136164cf90629afb105430a92a29af74bac1504d79878a42c47e54d6f8bc229ba6b3d11b277528362b08a0c9a8b156c2ae8b88850f09641434d3f83ae0cec3c34d31867e34da689c033003e08b2684c565170d2fa65f48bfa99ef365c2548c5299d715845e64ce19f660c0a665c1e50ada05bc9314cc98d5e327a657c35b1a21327e163830f28c251d41824c93a8c239ac1164c63858e4942629c4e90ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d41878b070732291c32486470bba14ac2948bf9026a16ac2fd86590bf2047c5db8149024e49cc8bd8d5f0cb6026c55b45ab8ade1bcc380888f0b563392295cb7f17ba14ac379839b176e15c432c86338e021d3489685ab96924b440a2439b8ac612c43d540b78732191405b9064873318cc5bf40b7873619145bf893b073202dc3368d270b5639ac27f811f09ce30722d5cbf9137e2c1c3cf88fe816f15bc5239045156e18cc6938ce50cb22edc258809b20c202dc742439b8c8a2dfc52389bf182a12dc0eb85ab00d219b483087b31ead0e663228b7f148e26fc5ee852b0d36158c1cd8d9d07324cc40918ab7160e427ca3082170f1a01d431982b70dee095a1cdcbdd16fe306c336839b209e01544638031025119163228d21100619dc2b78ce50c9217ec2fc88f705c119de32288031a42291c5ee86772182043479292f116920ce40af8c0b0ace33945fc864b140119de32288030cee2c1a401cb7f148e26fc60a84b703ae41743d98f528c8b24ec29386c1100616aca308e6b0ade440c27f811f04b6139c3228ce490072c1c29386c1156e26fc2d5856f17f21e7c09a8c7b19ca19242fd85f90be20b8487882cb04de049c8bd88cc8d83411432445ab982a2dfc25b8a470abe26fc0eb85ab0fda4cc455b833b29b230e4658467796fe19241ccca4717ba158c34d8d9d2662048c84f8b4907aa22541cc8c0b20762edc366865919c9097674f89a91dad04fe33b86f1062a0974870937d0d8e1a143558b7b027e1b0432147b3a1f2477a360c5fd1f96370c845425d862a097436090a116f51b064678e1f062a189436094611cd60b1c88184ff023e096c8c28b7a8d8327fc33b8b710abe260c0eb83150de22d9c3cf8acb026a31e463d8ea30d8243e48ef8ed309662d4c2ba857714e20cec96d425d862a1bc470f867704ba518473582c70d5a23a488184ff023e141412d82070dca17ec64982930532190c89e836f230a3b1448e425d862a1bc470f86770f3e097485086c50d021a1c17085050a0e1b944018a45189a1ecc7cf855f0c5226d457d88ff17d9313637282991b862dde77c93c48f670c5433b86f10d8a1a1c1708e1f0a0e1a0428286e51006049c08f86c121421ecc32f88091cf205f45bb8dc3045a00cc1f583fd215d2dde24090cf19e5200e32c8dc30996200c478d0611bfa100c82447b3862a1bc43cf8677213e32ec0e989a921f230e45bb8d2307da2fb463c850f1a2d1b067a6904520a5097618a86f11c3e1e7c3d986c1216219347a6950b04ba2fca360c7b30d76387c32186c10d9e238e0b582c9024e23c2360c7b30cee387c3608a3b167e0ce468e46c19c3e189418a86f10f3e19dc25b8ec506de0dac62691191e0e073ca958d9711c61b0482f906f1da53b1625b89a921f21db48ef905f1bfa32cc6cb8075133d30e60e990f923be30e268ecc0f147626d457d8b3f17da1a647a7870d17fd30e625b8d1d239d1ece35d83150de2387c3cf86770c6e3b148228cbb0eda096c8298c390aa21ecc76050538c96315c99350458a0e4ab2762c6cf059243c42fa94289873427c65d81d3135243e43b68b7707da348c63c8d171872143c03a89a49c3f19dc2914d9da55a089c8544b77a39e304a21fc64d0d360cec10d9427087e387a43ac4b703ae01d4a00939302ad200e25b84b1175119de37883150cee43849be8d210d8e1aac401813f16f5200e18a86f10d8e1aac34290e10ade43149ec86e4827f014c094803107d6414c93986431bfe17f409f471b9da6199c7624677862a146c184879f0cee1c6c4018b8b13362b945ae9027096201d47698ca71afd200e18a86770e36146c3b58803182e0c24378887500d21b149938123213e1a0ca76822b0252442430086e3197616dc9d78b7699770dbca05836a90eb19dc18a871b0a361dac4018c1706121e7c37888750b7e16dc3b681e704b64b2437293270246427c2fd90c305c21a4c2a48b779a0e136c26c8be490eb0dbc6268bf713762dec03a8d7f026a2c12401c5e92612190c1e5862b209d1c6e28d83090ae2200c32c8ce50e360512401c6f1062a190c36286871b3a3b4233bc3150a360c243cf86f1214219dc4cd8ae516ba409c03a8d7f189a1db41b74677862a428431b86250a3621d43b58e510cee26e45d78b77096201d43d54677862a428431b851b10ea0f2c3b5862506121e7c37893090cee200c98486370a360f2c2e285b70eda4ecc8268df719762e5c2588b6699771894885850f0fa241143e486130bde09047e748038c4a4c246a0880306de31346fb92cb134a260c4c884d9096250bc8f54875862a428431b851b06121e7c2b88cbb25461db44dc8bf316ee2c0403a8874a54719342b8869b062a428431b851b06121bc465d85b70eda079c12d90d11da21a4c1648cb9213e152495192a9165e2bac44a8be4a5532804951c9ff272228ca65dc315214218dc18486f106de0dac626825b21a232ec76880c105924462184c31528c20b1c35690c111d2440c8a381110216096c63183090d2a18349f647ab873210343d584fc9d4f3a9c5cf8553174d28b62ae85570aca28b294fc9c90aca29d2949d2930aca155c4e65293938e156453c4b15962a15942ab89f0962b2c542ac89ea93fb27f45e2855914314a0e2748f9d07061532928c5590aae28228c2d185111621a2925ce6f087a) (ReplayFast.packedGroup 6 0x3f0209fd0411dae0b9c7ec4123a4e6048a09cc13918f5048e09f812326fa51848a3839910c604fc091937d073230ac32480b70b9214ac03393270ed645a440987cd1502424c19d923a8a5745a440d87e910261f3483686490a56424c96991bf0c962a0419d93e88b9304fc091937d0c92191c2ee8c2b0e46374409f812326fa192432385dd0e4602dc1cc91691026206c3e687e90a5741b41ca84fd2126266c5df932d17a1048e09f8a710a5604fc61586250246192432382270bea17ec03387d519ca159c05b93270ed645a49f4881310221f343eb8a8106764212091c52b0de604fc615831522821b1c34286870d061aac86680530252089c2fd85fd024600c465d8ce50b920fac0e98567121a2d72295c13f0a5629c64ff917d073318c41cc49ff862a4382295c2df0a55207e84f93e88a5714ac324822720da04fc61586470bea1f5429381230c8e19242fa87d50bfa08ac0948e6d0062183c68e890d192a36ec1b347d5861e1f52295c13f062a1bc48a086c71abe1a1434386830d5643340298129021a36742fd85fd024600c465d90f90f6626a468e91ad2a32207c2a7852b1305149e4ff8b6714e239fc5658b7f06761aa492d413f827e149a5aecb6d13fe2d748938b0c9ddb266c4dc89ad253a2642773cf7b07a13b6e19c8f4e9d8b1bcc1a5930e9d4749548b183689d3f420c71893e30802405c84b4e1f879a132c1c083789ba3019ca0f43099c62420c9f18401212e132ca9587b31886481c1848f7322223bfc837909a9b9b100462190969b8f18c483245cf8de617542e78b53290e1294a47836c9b870b6c7df49539b5e0cec4a94dbf8c1e46926dcc0c31b7136ee2c9952b22ca134a6dcc0d303e1239626588e5239535c60b582c9115135b606b93589abf1e7c16381548c3f0e3430f4d2585164dc2690c22d057e00cc06293589a3b43e43d990f71219345e1638c198d5e0c141a782c70d5e3062674d29903e132ae307838d871a43bc8d244e5858e13941c690ee8cef2da45af867716e53256324822719322d4c06b8cc300ce149c6154c9396a617141b74c899b76358c6df83a51b7131ee6e88dcb07e6373263cc6f111fe0d6465d4139827210041fd8fe0827304e47f547419ad635c41f98d6c881310243a04c4d88020fdc7764c398de60d7ca4584a50b9d16be2d78e0297b736cc8c5836c90cb0c3c0b5886496e338c45abd4f7206d01fe4b28a9b00fe29525a9c10319552b1e20092b2934f197c98e84968f6f197c3db829c92430c3c3798c471e5e2f6c358942891e323c4490840507fe37da490ce030802413a314c62912032fd42c38c0687fb0ff4480491d81ae031487c8c949203380c83083fb20ad23fe18a9461058e1ab41a6834f239a306247bc6910725178e2f185e514dd23364c28b690f3e4e945664875aa360afa3ead0c10d5e4eea3dfc13516051d1e5e0813515cd01fe09a912500fe4fec4908dc71c8e3b9c77783a51ded1c464bc8ac7026a2d5a319c9a717de075c51545ab8ac6155451a459381ae480223ec1cf0e22326a184c4ab21ee44442c940b780e202da12ec10109a10556170805321b102fe87882c91f0a18cc480407186122fe40aa8a47137e02fc12e830f160e04d403886f30ade1e7c2d58c890c9611f477e8747059239a43df81271d323b741d783bf0de6306c3158eff084a197c43883550ba91efe3798bf90d4a302c2cd855925f213040ac93f70ba91d1e5238b491ea20ce444a8c0a88fb15f42c38f95267a302a038c30902aa02fc038825d92763074690825d1cd60b1c35787a1023e29bc4458233022d09765fc825d137d02fe1848bf9148e26fc5ee8e450faa1f343a387ed265a305437980bf061e2c1c09a847d1fe102fe1848bf902aa26fc05f825d8f3e4e9458341558612291c12e830f160e1efc28c8071861226fc5238c1503ae157c5fc830f160e1aa409a893907e2160c8a590db0fde0d0c3a187d902aa144c28b80711db5200e1df863905be4dba3dfcbf9137e04d45ee85251c8a3fc437987d50e8e11f60a88153000e074c72287d10f7e15f43e785630d36161ca138c0b156e159c96490d10ba2306c82a8bb7095a28041ce818f08f909761848c1d06122fe449d825d1cd602fc28c84ff023e305427385830d9a164469240bf948e2f74860869b0ac61364722810d0f9e4bc4a138b49156e02fc8f7905484bb0c245fc8a47137e2c1c3cf813518f631e44018519182a075c2c1825c900726fc5fc8135148e2f7429285631fe23914379857d0b0e1f443ea87cf18161c3c3a394270ace054455b8ce503a647bc32585d118362804256862b285d0c2618a949f0612450c3cf8ed50f5726ec582813517ed0c2618a949f148a0c54a4f851f0a3a304c18491ef02462f6470587aa86132f6418486f1062a21d440192a706d203fc0f881bd1d0e1eaa401cbd9067e200a38dc1350e3521d6325864d1ca2542c858912d17e64ae47f84803a1962fda3d5cbf7168e0ce4500467789b233a4683463385260cd2295c7e521f20fb422d890d073723145a940b7827e26fc5238b7f073202dc18780750a560e6c9398e3087372c1c5bf89bf0c920e6c5ee811f029249cc8e28bf8873701d41cd8bb70cb221d460a86f30ae218ca295c9bf16fe02dc03a830f160e0e642958bf9026a19163cf92731b1514ae4df8b7f016e)) (q (ReplayFast.packedGroup 6 0x1afc36084e507da035c06282bf27891b0640391e506d11afe2ee91830db618022e3cd1328ea345c1f584e588122dea108c019042200a203dc1230052146c00c86f30ade122408f821109ca1e7c2e382230bf63a8c3808ce5111e4fe413e81811976325c45d8c25185222f4487807b183e308453785b7237a0104071810903f20dc438144e58c9217a42fd864719ca345c6128c29117a0e943098c26891347cc91442118de617141b7836b05563262014c12300520b84165801928c243c413e8a6f0422141c1c085bb07664df42d484cb28d50846014821126fa048c17086930efe132c28586e30d22181c878946118f50c26969866d080a38c4200909682d31e3c6c140298422048c0b480290c8e0c24249863f044635e41db84cb0d7e29ba184c4e50446388c18440c7818e269a184c92f14dd00a60918211005212242ff82230bfa0edc1848a6f019643dc35fc379119d12263d988ae805300a410880190246049c08f82dd0d7e088c2ee84890c02443436d88e28913084400c80290d7e088c091812705ba17ec244876f0bba184c308890d18561a5446784ec8d7f048c09387b30c9207fc9e2402984221ecc00c812323ea00a402b8069079f088c05fc3b714dd01a6324822d03fe00cc6b68d208053048c00c91f50bc647cc10887b31d3202fc093802916a601a411184ed221902fe108812300321ecc8f9812700523a645a9806904460b7408f80bf055f243458440bf98621bfc65540698cda192411681ff079e10240198e9d1a4100a674c85750efe1a1434784eb258e196432481ff0c350066091802928c20b8434682cb003208ec03486f30ade4b243218fa280d30b84165946121e224bc53780bf26fa191c03484e50b52124c1d984cb06f102fe82285290c8634f200cc1230052049c17082cb0d1a43c4a3080bf0de615bc85992c90032146c36094ef055e0dbc79d829c855f1a4434388bf0c3502fe0918029024e0b8405f86e30cb6197410880198d264df4285864900323a22108c52902d31acc05b40bf85c20b2c343868d0d2643c4a0b80bf053e0abc108810f9b720d9a05fc2e10596049c348868d28c20af445f94db021e2ac469a85770c9100a609180bf0052089c32190fd16ea1ee4863829917be201c9e240c79862102205fc029043e089c0918643017e025c537838309ca14a40b488e905322dda05fc029043e089c09186430d7e02fc272849316f60de4265865d018d02fe091852902d236744748bdf038226a44988cf3017d13964ff8b7509c905a629481690d02401235fc123044e00a432182990dfe05a44ff863e89cb3a6474f83cf920e164484d4169969e14a2014c123005205a4112821f012e29bc018838309da431428d86f3044e1b0433687b909ce3a8c9ff41698052048c10f809714de0e0c1e791f302d10f3e091821f044a025c537838309da0f3c29486bf1b3a1b6c5ef81c10dc621221e7ce990a161dfc22d86e121f20dba0b4c2bd0532087c112809709da178c618822705ba29bc0b484cb079e433430c861d0d5e49521e7c4430a5214143788d59111e30cc6128c29095e0fcc4838c2c82d315d49a840298052089410f8227024605a427286db0dbe197400c947f079e13b427383811d46141c3d986490c39139610f812309ca1bcc863836f06d248fc048913f076629ba272c21f044e048c35f87b30c9219b418487b90f66089410f822705ba031c83f83cf0d5e0e041bc82eb1199031e28480c682d300a4112821f044e048c0b486db0dbe1b8c32e8bdf06de0704424811f05ba13947af90c516b61924471c685071a1862272c12317be1b7c1b781c10db6146c2db85c50c9233cc05f811f09fe139447885a889cb1abc27384e50812233a424c225043e07c405e85e309da0b7428586950d5614a20b4c029043e048c42486f30ade431c1b783690e021a2c91f816927de43146bd85c5092921260148225043e048c35f8849012213b4285877f0dc24222424c2270f66192433687b905ba047c112821f05420254276918528f24f123d9c6f11a291afe09185290de2367435583691b7243e40e086bf054248fc47193ee8913048c3d984cb1b3a15d4a0985291c8500a6112821f044e048c145829905760af48f98dd3214219b43dc90c70a5200a4184829905160894113850905ba316c24d8cf120fe0f3c35783811ba10c262658489018f0ecc9098a6e8053048c85085290cda1ee48f98e991dfe132c014879f018e1f9446283590b6233c418488fa818f14a474c866d0b22267c833402982460b1c35787a1023e29bc877838d018e243401481f10fca212277fc5750939374e0918299044e192437886ab0d8e1bfc5a7c5051ab12c262c88dd2958b0bac4c248fb958a2c245a788fa9df7418482784731d093bde77d8eeb08e639225a7cb4f0b0e2d323b1d4870ec61872777c66d10c53b9e30889509cdb3f441fd8fd492f726144bd946f12f1374e48390629ba30de42d44d9d862a1bc41b74d5f9ee638c40a78efe880b420c83d84051c2934f618a8d1da9da401263dd1a70b512db645f918f06d925464a892c31b8209147cb49519f9225447c14b5d9b823ed41fd8fae94e301d469e47d58d0e3b422fad021206114ae2958dd28b93014c10386951146177c116452b9fca10047f943998bfa3b9a0fec47303f909ee7bc8e6704f6) (q (ReplayFast.packedGroup 6 0x1d41fb81a31d4a45ba0b2c13902ca076c1e7824507f6407a0b2c1390e82322411f8ded1bce0e946f440bf8032059405f82df04210b0e4bb84b312f9084609180190422219418a830f023e05241e4839a817f006416f8123024e0b0c091801910ca047c0b28211062a02fc33687b9061e00d41c083b306f24f6c265850918721edc67242c38246141c0b240bf824600640b28865017d093e31880b68423219418a80bf0c91059600c8865062a0c3c0918211023e05240b284e50736059400c831502462194108811f09ca19b43dc830f049e08ec7fe82c30efe07d4294864b0a2202dc256824d0b5f0ad477442c382ca006418a812310ca084408f84e50cda1ee4187824f1ffa0b0c2948511202e16cc71985af06a61bac83445af84760932288c01902460b6c18a892108111396093889e849f048c00c886504223ff40b2830f023e052418a936f0cda1ee41cd824f05b61dfc29486f309ca09345b686170b8a1022272c1230032219418783150422047c0a4816526de0e6c127866d0f723ff4093877f016e07d432e864b056a031c1d4c4ad1dd10e6e3368ac505d62b345b481351d6a191412582411d9622fc75f424f82ca006418a821126de19b43dc812310ca3ff4187811f02920b0c294839b0ade22fc1a98c670c96049c16d888b0c3e1a74272828f057602dc678861d0ec61ad41eb8c31102253ac3eb851109620ea4563824f1f5514464ef89e71b5e2af42888aba89cb4dbc32f44b784361dda258cfa51fbe090470644078aca24a21d4cd8b05ce375a161c1230a161b8c161439b8032048c4328ffd02ca006418a821126de19b43dc8123061e0b6c16186df0dc6142c1cd8b6d04990e6e294936f0cda1ee42e28409068b185c126430986820b0448b42c380320c5409181f5218a132c18441f580320c5409185290a0a33920b2c1230422047c00c8865062a0c3c31286490c8e4b4c2f482a92a0a17c436d86df0dc6049c16d8a6f09da32ac05c83710a161a541c985290d3a18440b28acb03ea0d7c1a98b53267e1744678857d16fe407458641f59596142c29481491b4e13d45bf86b51022206c3bc874503ea4e342e285b3094215241b684cf19c60cfc06d8983068a0b0c4958153061704d453542c3807a0c2c1d38e3b05de1e5443e82c2868b0d146b58e171c1e368c04481af1dc50d161858eaf04823aea185c14f1b3507d65bf852903ea2dfc565814906aa0c2c0e98acb09ea1ad440d8745068a055c4c14345999a00f41d387950f3a465438f807703b639941ec430b8616372c70282e71b010c2e18583451d8e091475d434585ce3df41258fc486170c2c7ee416580320c54323812310ca192410892d30dc60b6c36d85f1024e13b434a86110d3a142c294811f195629bc1c983710552541405c86df0c9617a4312830f029213d405b86b510361d141cd813900f605940fa81d306aa16dc1a283cf0e8212240ab82e7127d0d161aa814900f60d1470286eb1c2d0d1618582e700ea0914120893f1cb50c2e122901883eb0db403285d082cb01ec09c859d1b4e0d7c1a9933f0ba23edc7488165080e1d04644830b236607d406f848905ce08c43b087650f2e1d7493c83a903c2317c1a244899c0e0fcc704441b927e0b9c477440787ee10048358e8b1e5a3d94173873882cb393420387411c0a36546ed8c89061646cc084818702c9101e46c80e525410e6e35a881b0e8a20643d684ad16a64e342e285b30a920db4671833f07360f3c205892b12c6054c54c850f11dd0f3e1fb81da87371ad440c87ad081a0e6c81182451fcd0e6e35a88190f5a10342038075134a3e9c2878ec7047e3aea108c2df0031082670e82be803349cc00c41ef8c5250420b4cfb1060501a62c88029133e4252014c4b70962262a00cc06928c2048c00c827d05c205a42dd80290ade1a3467282cb14de0ecc32f416980d207bc0b48de483df0064014806928c243c409182e10d264314104851b0d221a342b786f3197632340f786050b8d07be00c802900d2518437990f1197607bc15f80d702460b8434990c50b6e32cc6cb868d191a082428d86490552116c1cd8019005201a4a3086f321e232ec09182e10d2643142db8cb31b2e146c32482a90c4a1a3415a856f19ca192c05b8ee90962404440f42098de6171465d4169805201a417086930d1a1a1ca3086f329724a141b440d19cda372203dcee1189a05a2034c019024601ec068827d079e00640688123005201ec02b85070de63a8c11682dd0a02082486690fd0cda1ee410386b100d24f12068c07b024600a42b7811f01a217f42ff83b70d4e339401087b881a3048c00c802900f6141c37991410c9215bc85b94750cda345c3dc849319ca122c1bc8b7a80f7048c01486f30032047c244807b218a13ac068827d0d4e084213ec16b04f9084686284eb0d0a1a3c37986c70ade1a2c67280d10cfe3a8c30d83eb024e08b43368da50b8e197c01584c7097e21742d785a881a31bcc862868509d61a3c3458e990ade0b7408f8127022e106c101834f21de166c7548067045901ee108812309ca01ec014856f09fe146c00c86f309120b7475185c701a223c45be87b919ca17dc9df40d1803200a4091856f0b8e034447893ff0735171e33687b919ca197c24b8c3108120bac5bf44e580f6048c01484ff00321bcc16e82110b8e) (ReplayFast.packedGroup 6 0x46c39888e501720594300944f0dbe2d440b141658bba083a0b1c0730296518411380a7001e049418787310236239405c8e7f1b8e19da0a5c073014e003c0a58731255a1e7c13e884b006239d447280b91b8e055e04e8984829701cc053800f10ca0b7c30280c78bc2177c01140a7801e30ac03980a7018e518473582c7061e089c11185fb0236191c68b8cab121a055c0a58fb3028e4a6c17d414b8d5e0c3c631835d0295055e1878c2b001e4544372834f191e06840a5c7e51305031e00780a70efa01cc06392ad04fa212c0ab86df029653d45b58c31055d055e0078c2b00e61af40a5c14b001e0494053877d16a2031c3cf8073255a18948258ed5119a417409c871115921ad43f288131e761f34740910708e62d320a5c0c7014e469a063c83d001e30ac03986bd00e6191c2ee800f024a029c61580c702964b24372864b0bf6003c3be81390c8e30ac312879f013a058c3088951056a055a04ecb69159a0274a72416396a22b2435a88130f9a370c5ac8b4b242229a20abcb5115921ad48d188130f9a058c8838b66807716444838e2f1dfa00ec7b8414b8dc64b7209cc977130a25f49088954818f01cc32385dd001e029c3be8c2b121a184c30780c725921b9410985fb025f046c09082db234a0e3406b826d0429031e323890d0c2614ac3078c2b0dc64b4c11382d90426469406b80c501aa12ac15f835112e209142fa40a780e6003c05381ed0ae61bcc398919d061e129461580672592521c26780f7017f06948ce857303da166c0ba85ce814f003c0928c2b099615e40398659014e1884a9580bf28c239ac187811b192a191c0a384e7113226842c894530fca267c81a8e2f211a42040738cc6817f003c09284cb00e6196496e800f099619642bc8621255a354c4258c95042636ec0638367033e1272039c649001e049403986f3025e02e409c85a905d602fc4658212825f003c09280730de6192436f86e1014e4f8c256812f02730c3c455412f85d62b145b48b73159a2d7c26c855b0b064482053c4cb1862128c24e80a709a5048e25184d2818f54ac265803108a6533c2279153250d01ce0078c2b018e15e485e807303da23ac398919d0efa129424884c70c9219b40d282df03922dc4630938480e7031c00793030c92048c05c85a900e65182091c12300e7192400780c7260630ac2bc90d10cda344c03985a916f60c3ca3a8d168247031c0078649260651842d493e30946330c3368b70818f003c06381ed233a1df425284cf0c9219b40818e3129322d5a063c00f024a132c32480b9017e0bac318830f20c902fe265819c8173101405c83ff080238c205cce290806425a04ecb5509662dca00cca6b020a29b200ac35312e1003e93980150172003c0918019061e02fc18a8507013a19b456282eb159a2da409a884c813b4af41e2809c802b02e405f82cb00320c5409186490c8e088c2fc85f30a0214242838c2b002a1a5205cc00f017e006405c82df00320c3c0178149006600744328315113e19b42d48ac505d62b345bc8b69026a3ad4322824b04363b2c539835310e20b5205cc019061e0c540078647017e1924111950502460aa404ec79b0a4d003e00c82df0246006405f8315001e1424283809d0172031c61f866d09161ee46338b70818f003c05c809d024602fc28392bd078a2d4c1278b70817302740918019017e003c283850105960c541bc84931856185c05c866d270902e605f82cb001e048c0198507013a0de424985011856185c87b80c501ae4af415f824c813b048c00c80bf001e141c2848501062a192432385f900f70b2c017801d10ca30ac3ff801598ce3b9a007c0bf006600bc00e801910ca0c54007889f0cda0054039d08327c637347184015801e006418a80bf003a2194017889f0cda1ee40918033061e0b2c29484ff03ea14143798015016e01cc32e87b9003a00bc44f81f300661a7c35a881910361bdc3a2807b0922310c24084c7097e1874117820b1c3621745f191d112c601d40ab8e191aee378c6cc809d04a901ee20480c7068900560078019062a02fc00e8865005e227c33687b9006614a4379830f002a01ce1f585110b8a16cc7198bdb06a63d6c37584b0802b003c00c8315017e0074432802f113e19b43dc812303ea192c27f82cb002a082c30b840907f23e0432f829d0b5e02da00ac0bf0596003c00c8315003a2194017889f0cda1ee42f2803303ea0854126828f054e0afc5a980c521ee1022007c0bf0066007400c8315024619243239505055202e40078e9908ba00541058613121a2d4c73180731c2a377c7138d7329563702039c07512c5005600c831525a61b8c091800f0a1602fc01986490c8e54142f8801521ee035c06282bf12a100563428622801f006418a8649016e048c15480bf003a191ca8280b925a61b8c36f86db0be217a43128033061e00bc0a482cb03e614a4a14869d0c22183c35a821510321eb4039835f06a62d4c9fe82a70ba23a1c09c807b057e15f47db80db02961d0400780892366106c00a848905ce2b6a00ace051c2200541738377025e2b420a5c0750482106c7308cc71cbd01ce2ce8165095a17142d992df06da45d419583170b2e01cc206840b06e6216c0d18d8f1baa052c6e741a39b7a068c6c8814b1be1068e6b0823f1ac636348d98ca880e7366c6d381db00e6)))) (q (q (ReplayFast.packedGroup 6 0x19cc1074409a78212521fdc3fb0ac615645434405a3da1252201c65115490ffe2748569024a313a1fecae10ac22b5a175c2eb24b50fee4e4855513990fe62ad8b3c85d71acc33a93e924b6341c35182ea87d71c3451543d18ca6195453d43cda6360f347c243cf8772519a1e6c0d304d653c21e4d0770c390f1e05783ad2a5d0a162b2809b05090f166cf80d88767053c76f43a5899217521cdc4250ba90e36093821c870b1944326895e86f317146aa4345826a3bda185cbd90ab6304a17dc69311ed0be636692b485b30b64329865514e90bae3188ae685cb537414f42d99516195c5c342af8b562f2c2ac8a1e83d707ac5ee42758ace4b8212ac65529f5093e327864d17610876276907c8423157c5cd420f8d3243aa105d161104e0cc2104ca1f16562a445c68bcb0e8e026c0af8e3483eb30542c18bf883df2adc19d8a4683d70e745db41c7a22215ac725803483472a6c5558a550d5243520cecce106cd05b65a18337155d05969f5854882c7286c19d8a8c82af1b8436f91e3194e10ac24f414b9346432c4cc40ef82da03ba09cc6e106ca0692097ce031eae053c76c40ef86963a1a024c0491b52409205fd16706d902e68198ff7047e3ee2053c7a9243a27ea04eca43180e2d1479b8b0280ff3b4c81e82e71fa901ee0f68ac100f6244c9018c2280f706a40d588bb1a06243a03ac11b024201ce16d88610d2901a6283941e80af202473c8f848077142c371860680333d8c70c814f1dd50056939800f00320c5400a86f1007604942918d2b00b223ac08d805700d2089c8e593330c6e31e2034c00f002a006401d8315024a148c02b8d2b00b20aac8bb800f002a006401d86f1062a0494291812100ae01642bc8d2b05560b7408d88eb03da06940e3922505ca42cc2e880692142311c1fe8b7a80d31aec62585c90a7e125a02bc3151a56016415588eb28c23bcc878803327de10f493781eb057d00ee00780190de20c5400a803b03da15cc02c8d2b055604840348057044e3dbc64981a50ba2126447f80731975015e090946100ad01a60078019062a00ec02c88eb002a046c090807528c20b1c4748f6f00d2222c3214075801e048400c801500760c546958059055615cc0f686f100ae3dbc0d281c724460a641a8807382ea324c10440698a361bc435d8d2b00b215cc0f681a5038e489491186950532324c68985d10a8213ca02bc3151a5601640f690f105c21a346a6915b24de310201dc00f002a04942914019801e20bc00ac00f002a0c5437890e126fa450436387310f3e1a0400c85fb1ab215b40d085911b09006600a83150f66190c8704015801e01cc00c857900d21cc400a83b50c42212a00ac00f00e601a40928c2b0076015c1e8802d00620e1400a84e70c7d005603d80730076015c0078069024a0f441c18381070a1cc400a8ac506f254ac03a407b807601cc007801900d20494398879f00ae0f441c18381070a00543f2819719b2419403d85a929c64c0a03dc5910c5e07ba03acc9128224ed44cf406985be00ee00780190af200540348731023600ec310882880d3003c03980150032219401d86591d5500ee007812500e6005444694611ddd006600a8073001e0064092910926d230ac01d8057044e21cc2ff83cd1a764ea40168e1f00ea01a4273807b00fe1f944c0407f828e4a6ca32407b801e4ea40d081970a9a16444838b7d213501a603a800f00e6006409280150076015c61585ff2752387c884814900d101d616f803a80d3371c26581568077003c0398019002a0b14a30803b03da15cc8ce877d094a1dc4a4380be8077003c0398019024a0054162803b0272048470f403b801e01cc092910928c2052400a84cb024a4da40908e1f013a18c44314019824a0f2a00ac073001e005439880190af219242fe83b50c423bca00cc015001e049439884cb0c4a006403f802920b9006600a800f00e619242fe812522124da4a30814921e217e42f48731099630ac3f281a11e7631f46d5826f1cc600ec04e801914d100ee3128068802b18940398395001e0c3c43286490c8e04942fc85fd185600542bc83c7076a1af4633883f06c639bc08d879f0076254430887ff1596135c03a898505d225e203acf35116e092c15b830b1b0d00ee00780730c9217e40928c2b275200542bc88d50bfa319c7378865076a008c10981f3061e1e7c08d86bd06c6191c312803b00ea01ec78280a703363a444a894790c262d746d3812f01de02e2097cdef20620fec81540a78af23c342a281a480eb39bc2bc877108fe54ac0d28c9122a64ed426b895128f2398c4ae8959264a259201dc00f0bf230ac9d4857911aa17f46338e6f10ca0ed4011821303e60c3c3cf86bd06c617cc2f481851e6a22dc03a803b091a066c0778e9100f6029ca3c86131b4e02e61258ddf04ea333a053c685025e188a03ac03f04fe0be4394821c8077391c9718e58802b01cc32485f9001e049461585fd0c8e442400a803b06c201d201dc00f061e052461593a900761b9203fcb5112f500ee2b681850342241c2c8803b1f7500560078649024a01cc2fe8647002a0d84615807582420b6c7738c7e80d301a48b4807e80d3204c3e68a80802b003c3248125185601cc2fc86e50ada0c3c9d484cb26d217f40d08b6d00d215b42c88075002a29c2039c00f024a01cc053814b061e) (q (ReplayFast.packedGroup 6 0x50a45dc841b23ce099c04d833f06960d542f98b3311dd026e3708e8680e309f4359800f0552005499a86030d12019c5ec8c1313ee382c67e403b8b0214da007c0b700760274038800f0076005434982cb20fa1a7c34886870d1a0b6c537812707c63d2c35a831f1022429c04d864906720cdc4e794e91395026e977869f24b612642948ec325260d0410d82fd1f3501c6007803b059608ec16d81270c823e8c8828f8e8077003c00a8617097e1a4416682cb002a1fc430386df0c0a1a4c01d838d05b629bc20e891d19760e4c4d48cb31b2e116a007c071001e4ba405385c8801f01c4007810d0222026c04e40b3a46a437c03e923901863e2204ec2150165026e00a869f0c6212fca8f8639264e1b8c9b7946d072a08d435b8d0d13d901c608f800f80e202740d194bb029204a4007809b0fea0c9c97480a70dae1c4c1f5832307aa14ac5fa43eb933a2f048148ae6801f3e6400741a3813a01c409481a3002a3d2410ac69f042a2e1411ec6f30cbe36c210ad2ef247627b44fa8627225e51bc4098d41073a281421f8a76834704a400a8f49016748c434f92ef247627b432489f50c4e44bca378813102235043eb839d0b5236bc502409da9760524038809d016608f404d87f5014e0ffc221821517560fac27b8479068237cc0d143eb929e0fac4f4447989ee1e043dd880b0d32304423c8bb089ef2b74581896d15fa1a643d7423d80e2027411e80b30d3a4bbc10a831f09321b543248339066e0b041a089cb139e24642dd4499a4b63b0c3c0881121450c7e97786971a0a204c40d88150fd219dc316831f27d21264a13895314b64cb452f4499863e270c4f592110b2d0c7ea6f8b16842b1bcc2d540b3816618e400740b3a6de0edc67b409d829252ec0598215014e1fd404e809b958627ec4ba8b451662299c58f81350436026c71b409d8c8602745218a3513d228ac508869906824b3204ece71013a1a644058779063e2bb47a78af4863f0b041a0889509ee0bba04ec09d1606301c48086710682057c3c2421580e202cc093888b25de1a7c00a8527042a192489788110ef21f5c2d48339066e402a10ad2ef0d3e48ec4ef9293173a2c5416086270d6a204c40887750f061de4a42831f05da09641178215071a23bc10d82b7133e14bc14494710931149e977869f0a4e192489788110fae0d042d4c6d50b52254c19d8a5d263e296a2d4c94113de4c7c4f84527a5de48ec4ef8341162902ce038801510060b82038c6b1016608f400a8071097f4c9c34f8631141a09be84f86b6847b1b3425f420994562cc41908aec8167082405992ef1d4e1d7c00a909f27d201c2104c0b30d6209bc0938861002a0efc30386db0dbe1a542d484ed252209b49fe91750a9902cea5d8181047a00540a48527228e04a411d804700aa48c4320875f04121d7c32087b925de1ac434f824d056a080499b80b28a4f0054379823d024e15bc28c83a50ade19043af87b9271108f611e826f802a149c038423d8de6005413781271ade0efc28c838d10c2455c9a0860720a61cec11e426f8e82451c1374741802a049c6b783bf10c2181c325826d0e77034c06b859b1f2a12b484f801500e21a7c35b85ad25251ce614f91e912a11ca635088f28e1b196c8a3870d1ce61c469f782a72a2d1c368a38dab0e1a3cc49f791fc8e1b0a7c14e865b009a456235fc3e924720a721d2c3a524e5180e32c86bf0c051c0e1f481d105411b9e8f8921e8dc33e147a280c1246d1b0643883ad0a151afe86986468d7b1944141c2b705051aa616491e68cff15742ad8a748cef2c6459e921114c119d655683371681184e5e78467174d173e3188ab3066e4fa20cac613151d064e5a38193260a45a49f4881306721f340ca4193a60a45a440987cd0326065650e86fd1465064e3e686590326065437e89ac832b1f343a786d30dfa173c5ff822703ae0654a0b419397a22f240c9899a8ce74bfc3f68f768cdb1a8c160881c8c931cec19b90a48c8b46d43238db68a5714ac5e046438c8628d42ab8a108c8715942ac8ba28c5f28ec4a68a29270228ca314c6970f121adc3e786750d421a8c27c8ade8b172c842c58b128c4318e4a5a461fa486403c74c46179e9218e47474613866e496a26ac4d515f513763188b0115ca2bec26e8ada8c1f39145f945f78c62445c59445f584763be4a5b44d592d62bcc4f38aeb03ae1352263c4c7197d17ce2f585d48bcb0b8410f8a6e8b9f4cec37e8e2a8b934ce45fc832317b9171e8bc925b0aba271a2ddc953127916be7fd8fbd270a08fc91c90368b57197c44745a99eb608f4158854c8a570e745cc4499971e026c5104209937a2ad4104930d09f21f443e48499176a211a24cca43180e2d1424c852a874b493c1d290dc8b2f28dc4e7890b13e515366dc836c8a57057c74d4527a4624c9c2934529a0a247fa293c631103d146e523855f182914464438dc288071934201450b8cba05ac678887129e6098c41d8b6a8a132f742b18a468a03275c2af8aaa89ef2f9c09a89ae89e749f424e44e5a61a13da263d3a7299912fe67b927d18a512c68a383cc89331efc5fa42c39e763e042ea402980520b0a249d2c7009a4f040588495018a4a3a246c8230dcd05a60b4833089131494832444fa20e3ea221ec42d0a15106e08f8127006a208c801440da62a15542b08b9e8817) (ReplayFast.packedGroup 6 0x1c044438dc3089e1a140ba9313034a121c94542dba2d2204c3e6807119d64fa419d8f2a847b45a440987cd047a0bac16d8a4b12ae0cf453b95270176295a1c3d03914ed0cf64e38e4514ed0bae11e8a4d12b20bac542952701762962175c959149a45a41e1827d10361d1437986b3001e451c4e4929f05924fa410594bb150a04d4732815303a6063c5b68e37048238e216dc69f08cd08f60388a8b14fa1584a378a9484770e742f7404580e21acc3af823b008a1a7c03886b322d2204c13e8125001e0b24977823d05b6086c85c85d70cf21ac45dc8ea7166624a46948a3285b704948b4881b0fd22a9c4e98961265a2a5a12acaa912c627549968a98847b4bbc8b4881b0fd24c5c9f48fe3129608f419d9211141508f64e887fd14f908ee022856f00e21acc10cc12504fa003c100c65f0e01058ea3c8950808b01c4359875f0d3e011410081630c262e249088a8c82c7058c0c29169102601c4977847907420e5c6a2916910264bfc11d83170f9a13e49f4867909be42e410d8219110221fc37a833c8477351453f890b163508060228071181a2ab49088bac82c72e14038820104760b640b193e884772e148b488130f9a13e497f8679047642e410d8a7e8477195453f420184022f3416c8a191f8e45e2100cb8522d2204c3e684fd04023c2c9f44201a2d2206c3f48255175a195c23889d11e3a2a92024c57d026a136439440458de601c4359804903da15cc3208045040208ec1a9865f1a5a501c672423ba1e232ea022c57303da1bcc4898059070e0cfc8c58045004a34447f681a51b6615f409080b305b60cac7624049878609f400a823d00e21acc00791470d9e08ec78486410d620bac0249239253608041f7885f099210ea024c5af1e1252ec038824d1b66530492780470172175c49b8cdb0436199c02442eba2d2204c3e688150d2e33ac1758f2b1f8e509c7228a94878701c497743879226462c126423d8d6601c43588457047a0e5434f82130ebe4bbc35a849908f2204a11ec44b079607b47b5823d02b60f4c8f083c3070e3d1c0e491530592123223ccd4508f1126697789c50cea48ea23cc7f91a8217bc10d8a8c88af01c478483d284ab53f412a94f8887f21845dc4425902a204c88a87bc8837038c77a440d9d82283ca318b1c8137013404d43ff8cae4fa21f5d23b293a444a1eac4e919660592186d13d25e247a418643c383da15cc9314169859e0d1c89e8c3502d10e6e2cc8456861b485418141c5838a0c32193c34727dd0c7e0e68d9685fb10a41cd42cd8aba356a165cae50ac22b6a162c4250852172a10ac3bf032718e49b740b783920362038c07100ea0b1472780c70e4600548f78621085210b432d8c2b016e15b46338738816f01d409286b300e2393c063872328c2005431082c5085247bc08d82db085a30ac165409b85ca3cc4061827080eb01c432d8075112e4ab439186890d22026c10a85510c6245a440987cd0bba064c2b580b68327064c038865b00ea225c95687230d121a4404d82150aa218c48b4881b0fd2204c3e685dd17b2441c2a8823997da424c4d287fd172d085663388d5054a45ac198419380e201d4318916910261f34391865b0bba1a2444b8ce51a5a154405bcbd90dfa441c5f2409b8c6201c403a88970cb61c8c34185dd255a1a442f08689282e013449b870d00ce026c3a583611d1a064a04dc07100ea225c39186890d221a0c2ee85e10cb6505c02689370e221c3403383e90472085203ac0710c620e5400a91b50c420eec506916910261f3427e8bd880e301c403a816b018e02dc30282cd0c6201c403a816b018e1acc05b86050136084c16480ef05d215f4477833f24ce244c100859a85d346742178f68816f01d403880b7042618c400a8639266a03bc0f68f6b1bba15f4a3986852626166c10085c31225099e133885c816f1acc038807502d6031c3018395024a18c434f86b5002a204c3e682131ed651cc5ec84fd09f6135c989840c80eb518403a80b726de0b3631c8014816f01d403881250c620054a8f864b266a0e5405b82cd05d2158426c8b96859b2ca45df8ae52a4e266a05bc69f0d6a204c3e684fd0c5202dc52c8a85149a549c4ac40b7866e2ca203ad46100e21acc13e80c70c0601d403881250c62181c36f80b7059a35140f682db19750b3699381a3a7d2068c2e78a6483470cdc5a340b78d661ac40388075024a181c17081210d3e18c435a88130f9a2f6405b8ccb0db609f445486951b86156c60981a312264ff47ad9290834745d41a882b1252102de36d86b3081a02da03ad46100e209f400a83c30762212c1dd869f072a049431886b510261f345ec935f18261bcc7b580b328e6068c31886b300e2049400a827d0762212c34f86b510262f643e6839509f6135c358807485971ac424641a38dd201ea04ed1e926fd01c6a3080708137191c302407180e21b3c16490f1013600548a3931b126e011c7cc823b013a068c0338214834701c416490f10136451c04e8015263624dc7cc823b008e12c412681a30be234b410a42359376304c8a58a44842b1acc2928950834701c4878809b002a0b248a3931b126e3e649938631141a4fa40b186cf22d2204c3e686b3016f1ac46e1409da67e0d4c197409b80e243c416486cf04fa1acc318811f024e005443083bf1006181c36f86e30d62))) (q (ReplayFast.packedGroup 6 0xd240628ea1073600cc1b883e3231e369c09d4153847a141c2b484e90592082c0b583f128f209941318a6f06e20f8c30e8393086a11546d3813b1cd2166209dd16910261ec409d881b0fd21d142a4817701b2036c16181530b062e5c4d287fd1451054e57d89b517da04d42c4815323b2076a161d16910261ec409d8ec110361fa447782c31eda169450781d713210b0e57d89b517da0d0c09a8ee31de108f62b48e990c3e4a0c1d7826502ee0e6c90d829c846b003c8b4812d02c63b0435980710592518432086b1047a08d414ac37d0b0209f609b8bec847b0b2400a8071047a2ee428382350afa33cc96b85e70722099496f86bf087508d68b4881b0fd208d211ec2c928c2082c87880150c3e09944dd92810d7e357a11cc2c9024e05ac87886cf002a51841b0835324720cc4678828f28f2099493a888f14c6403c2828f8501aa470c22084390c1619020b1c12d170a45a440d87e910261f3411c909328de2f445c587fd133504ee48d8ced11b904b60388e51002a1a7c379813b056a04b411e856f1ea2146409383a5234612b465f85d50e5a0d7c06584ab05c20f0421c412d801e04ec15e916910261f3434f82c921e20d4c7988cf1025a0a3c69687010aa2086209dc6f3002a5184007813b047a15bc28c82c3024e0a741d28162847b01c48b488130d3e1dac847867d0bed04ee3798015001e04ec2b78519058604b209dc2c928c2003c10586f300e239448b4881b0e8a204c3e6869f02761dac9f4823d052a1dac849827d08ce491a13ec99b15ca409c0a881d3031e06241b6832b1c6908f63b582c922d2204c3e6869f1a5a086684884670dfa2e820f0c137177d04ee14e916b0669026e04d941681d718c4a30813b01d645a440d87e900e2303c7b6858317e503ae03880eb175d04ee0388bae81d71bcc0078071002a193c075856f024a1464161812d1686317c520412d802a049c878816b071a00cc16a826510e20d4c14e40eb801e01c4075812d160226e45a1952717e504b68b488130f9a01c40328ee5089e2f52032c2c90276019493340eb80e245a440987cd17aa183c520406d88161ada022c561073a4f24233400fa8c218c4022806d01d6049408f8149297604b434f869722d2204c0078655043253640f08943140a276c10d8583026a42e433c872883c345a432a88190e1e078210cc21913162b545c88a09043604d47328929032238da10cc7f9080e252451189e1026a086c4238e371d6a3acc23993651d61003e8b4881b0fd2047c13e86b3024a003c093888b29760b240a48219047a45a440887d7062e00541f886530b8e0b6c49e89c113961c2409a85830f4e144c28b84e307b50b6e8b4881b0fd20b6c175c5831ed90b6e3fe895a843345a440d874510221f5c5278a7b07a2257454989cf026a4c7c732856502a62a749f48bb9031e38dc72482410c2238e2096c69f00e21ad440d87e9025a086490882d9931a282c9968b9284334c5c5d28fe307fd04b610c8aa481d701b409680eb05b22e2c8b488130ff203ac423865504361dd416d86d508ee0adc14442dba2d2204c07582db0caa2064387890b03c22c8a16dcb851252285c9088a0285b3086c8af869f0caa42e433c914e81d745a440d87e900e20b6c16c8a89149a29d44ac867f27d20bac0758a592a4e2a12075c18511062214544916910361fa440c870f062e1c247b686691eee1614075873485d7256453a87fd13910b6e34f846714f6292c2ad8386847b255c4e3932d14ed04b68b488130f9a01b4038823d025a2f349088b86825b01b48b488130f9a08f403889c505b604b48838b92825b45a440987cd04fa01b402280710cae4fa419b9211025a2cf4367851121e10b6e8b488130f9a08f403889c5220e2e4c4e2865727d248447f1423d80e22a945458f93152908664af89d1265a2a520f0c2b70cd101b603886b300da15bc10c406da2d2206437b88130eea1fe434f801507e20f0c11e82db0436211c85c85d905d607840c2806d0daa0adc12b82891dd211bc07491da80db08f48b488130ff2211c0f0869f0786086c85c85db0bb219e440c86f712164fa403688b1162225bc55c839f056e468c12b84ad01d20de42c5406d847a45a41e188190dee1a7c15b91a3067a095c25680e911a62b3c4c3806d17020de67b4911f0afa1ca219ed16910261dd434f82b7234612b42398f690d7a15f412c929711dd078634f916910260f0c11e821b2172176c33d87f9108e09f42ce86b3001e0c5ca5d81e1067624a42b2826083c30b24105916910221de42ce894510da27744378a13026a49347328e370686037c8c481e085d701c411e82db0d3e45a440983c3043642e42ed87f9108e1bcc2ce839d05d60cf41bc812101662cdc32f93a886f31b5418b8261a2d2206437b88130eea0adc3f5828104ae098429a87910ee50cf68b488130d3e086c85c867911350bae8b488130d3e0f0c10d90b90cf619e4408877911361b5475e8f4307d604d492686eb0e510b6e8b483c310221f5c03882db15c2265c175872717764c7ca938bc5164a34b4716817502420cfc1bc8cae85d73f1c67593e885b70f0c03882db05d63b942b083fd1a5a26343938b9320e2549c26c8d090e5204840ba857d06f23da2175c04504fa45a440987cd07860b6c03893e9066e0baca378b2c85d715cc0f686cf21e2) (q (ReplayFast.packedGroup 6 0xbc68b4881b0fd2339c177c9ad265a2f92144d07917fd0a060b580150cba15ac0b190ad1e820ef4360833f11de15f49d7812882c705ac1648015097a131442194f31cad02fe02b825504d20514140916910361fa440887d710261a7c05f932102c6426205fd16910361fa440880bf05720a2459f42b986721e0205fd169102641b405f9169102619f48b4881b0fd20a264b9932d165d0a060a2916915f6206c3f4896b265a2baa0a2c0150cba45a4409869f0ae21bcc85990b51a5a1c040a28c550502057c35c8b2885032ce45e485630cf909a600a825522d220443eb90a700ae279c1348a3b05020ee44a68a2929d220dc9c0812713f20cfc2858a32850309a451d8a1d020a28a2134c65d0ae21c044fc894d2a4e28a2130d0ad1e81095614082610bd2015c99191690d32204c40882690512206c3f4825485130b2400a916910261f3414486d505722a8409b8a9885730ae475b83968573391454c4289a2d2204c9f4949d0ab22a3c75b8aa084d3299484f8a49293a0a22130d169102617a4991828106761a64a6c87f90d3e015c2308269062e211c10d8261217109a61409169102624a42ac85e926460ceca4e869929b20054408805704d20ae49908bd10f022bea15cc0150de6130c15c834111de19b42be8cbf204d0ae680d8f5115e509a61348b291d6e2cfa144ca651542294c3c08a8e850327542f4932322d220443eb88190dee1a7c4f3821b056e42e4129867914520a0451d88370b064a92140c01507e217a4991859d22d220443eb88190e1e1bdc40987f90d3e015c23089e710f22534423821b056e42e433782570cf217642ed80e90a6a00f43e2911f1452475c1ed851484d345a44098b390ab2228453241db83b6154c2ac89ce83b72a742af89cc80af18b4007821705021b4c36a85e9002a0fc413480570d3e45a485c8813103619e43fc87e911ba2ea456d85ef172e20dc2c183430b4616940ed81fa850317a4007821700ae1934760806c84d318b400782170ca6015c34f916911fa204c40d86790cf617642ed87f90fd217bc1cf8ec104d20a047b68f770b06075c4d24281a2d220443eb869f15f626d45f69525026a1bac2894269a2d220443bc88190e1e1a7c4f38a3b10f225342598669221e0ae4375911f05dd015e316801500ae003c34b8281043e089432682690a32087430f816b1122235c4358f37115909a602b800f042e193434f90b90cf22e2c1348a0e8503003c140856f002a085c977916910261fe42f78395122a1a2c9c4428180ae003c10b92ef0d3e42e433c82810daa0a2419d826914e90a268b488130f9a280c8838a048503003c10b92ef22d2204c3fc85ef10221de440c86f70eea015c34f90b90bb6176433d80150b3a01b41d0837d067a0d5417882b705020a2412b808d0082038c29a911f0f8248641a186fa80af18b402b86a3002a194c00782170d2e23f435a867b10261fe42f78395073a0e1c036839b043e08941d785190c3e0874484816b122221ec76d88c0875f20443bc86a3143a0ce459482c9212234b4149832f067e409c17743a18b5a0cf21cdc015213e0b2473c88091f0a3d741cbd0ab14390e1e3b58f5d2025015e00a8653001e085c1be806d00ae087c112865322d2204c3fc88a70bde08741ce8ae480af197c3248d2d0592015a1bec00f042e3af44ef85191d321a7c47c437985922022130c5db04c10d7e15b84b686ab3d0ca908944867b4a7c2b08563138d0bf628c856f0de60d540e785d505fa130446843318ade5072192ca2d140d0c762b48f9c85db154c92840cd89d60332172c72b0d850b6e36c86dd0d9a16442ea84c3271a01bc260922082831a4c0a0416181160582169c17f2239002e31c800a82870b4c0a142cb8de636b2161c64f10ad0a56352883084d3158ca16423da45609a211cc3f51fd108d62168d7c843306c421b420b8d4a43520fcc1bd1b2d076e0768fe882a71b8c14d813ba0ea0692096c2b70eed03ae475857313b20f1204dcce31881019618e8c22801f03ac31680eb0136003c032812528c21a7c03884dd0bee0d04336902708ce02ce5d48105172d003e0328015024a06140388e5122d220443bc88130f06518434f800f04e61a5c2fb8121025a02cc36a82cb084a52948db834105824074336852d036a042417681f9064902ce34f80b3056a468c2568f690afa4074575946f15c902ce393879f03da1bcc34f8913067e02cc477857d1ed20ba4256841720e6548c8d18da728f22db415c81f3199e3e3412582b9199e378a096c06500e21a7c09285f722d2204c3e69461025a0b2c1a087ab0cd904b60928bd9220e2fda032c12500e2003c03282c91ca245a440987cd0d3e1a5c21286d50431026e03880eb025a04ec0a9946100e23944096916910361fa440887d710321c3c409800f0d2e3b0420693e9024e058c67b803301360ad43348a3b017f19f459f409b813602fa0b1c4d50c5e1f7c33e8b3f16725354597409b813609c49f786df0a9902fe17286df053a3cc479d80be82a739445c2869f0bee36bc847413b81d604b48b48015001e0b240b58163023e049c7608235111604ec16a8ffd201e29bc1f1839308b603547c28331067e0a54477413b801e0b240758163024e05ac08f86b300e204b411c823511165184105801507e213a42b48153053a33c476486bf1e62) (ReplayFast.packedGroup 6 0xc2c0658165a66a0052070c3bd062a0054a4f830a8197303c2ad8bd4816740b42a88e4b20da07a4a6886cd22be0384057865d01960be418781650d1e1a44341924b040e02cc92e82bb027211140b98053230a179a0b2c55120da03848af865d015e07a41878e4b019606d40b280d701aa114426f84b105de1abc7d641658aa241b4070915f03d20c3c11f82ad1c9619740b288db064e05bc42a4165a9a21b340f2945318fa0cf40cc8164855b197417c86cd0a8a236ca2983631f66268211fc5511c9607a4836823f0d0a1a4c278946122be038483693430d9a21da11fc547277a16620f4c1e920da457c07080cb036a2f4c022902e83d3154472581b503d201141de41e9a0da457c07080cb036a154436a823f207e18c434f86b5102620443c190a7076a0fe40ba88db20da03840ba81e90f460ab42be9137067e0ccc17b826311250fe61fc8b24855b41b40f281e90d9a457c070865d036a15442a4854b217e11442928c7d28a60d8c06c8e53055a49721dac6cd0cba52948db825902b2497463e88da836b0ed40da840d862a527c00a43b5a2be0f14816423f97ae156c6084221881a096a0dacaa70ab62a32070caa90ab62a3a03ac6a700e9017e353845328b500fe344803f044e52ca01fc6dd0d9a1b3c06584610cb609cc2859077007e088414585fd05224fbc2e9849f220212b461791d5184a523461188bd00821654070403f8d9e142c83b80cb0d1a1a24340868b08c2196c13984d707760ed48fc948d166e307c02f823f054a22f437f803f08fe1fcc61481b51b1108fe3679077183e0a3411f8c228a171a2486486cd0196196c11382a322f61d2c9948cb50dfd11162bc8f15088a151a27bc6cf24be4552065c0cb09ed13ee31e80148197025c05e80cb11d63c549a183bb09a513de32d8227018e181c271c3bb0029137e41d8f148787075c1e1435f8d320d7a26ed077061e51841028d2527de06721ffc347227a0c3ca3091e91a4a06721bec3110d5a0054a4f83ff06f9135e30386db0d2913562fe83ca898f0b7c6d944bf90c2513a25bc52d0b2112c6290863e861b0d1c187830c88131aac204449b844e01c224ccdf51f9a0924821448d9c7e0b9c73344878dbe3e1a23cc51f002911de0e992a684031b3c499820084db084c13644718122025c24d446f9bf638042998d9288cf188400a44578cb2434a227c0d50182034c2178874889700f403b880101ca3cfa21ec6ef216510de02d80611bf10cf60df833c8867146426341658ada0592216c435087910962178496864b1a14192440da2ba4372205c6410ebe1ee2204c6370d89101e7d88fb318810c1e16386ad06fa047c1838c7284530fd4114891487ff14748a143fd8ad611fca014387870e0daa1d0c63d11d10c9ea328367064e0d341d043f58cb61784110860684531a3c11484ec87d7160468d43d195a6198c98843c58d9a15ac2bb43c39a9244c437e425582b609521e0c347061b0c343578b0e877b2f742ad8c14870f32dc1b4437b91963c541ca844306f50df6163838706fa087c63943af9f2644c499643a1815203621c3c2c707360e1a1cfcf39060f327440391cd060e034c0a3439b858e31cc090811b03fe32721c3d14706fb0df49f6898919390df61838305132a323a193c2a1054a0814193419986062f7c1b3907703320a821aacaab12ca075c4eb41f9935207e219ecfb102c90c963478693022d0c7e7d8831f04ad0bc62b3858d25ca4e82177cc311aea127212bc56904ad0bb62708538851315d42048efe842328b4108425789d20592108c32505da084212ad19715050806167918482a71b344d84095812a0244150413384ca3d9a082c57300b234ac0f6819502a6339414b9225034902ce9f7907706090116316803b0266003c08280b3032a049410b9169102620443e687d7008906560f686f31a5a0a64a4c40458bd23bb40ca804515b62e5c98f8ba0832b2b945df931f179102ce01d81250266003c10b916910261f342f48e5109ba336c33c80b3204e2efc5e885830e5102ce02280b2820b04cc007803b0bd204142b9820103da1bcc16f8cba82671acc01d8133046204940ca4231815e197400a86f3216607b47a38bc2832b19742bc801507e214940ca843318561b941188c7d06c64974a3c876e846330ac0578273030a09543cf8dff1d021f9440741959aba095483241338bd200ec230801507e204142ce86f3098604cc9918f690d3e15f435a8813103220443fc86f70fae0654477833f12260ad4423821b19b6095c12985d90bb600f477485350f8a475c90b879907b608c41d1943f203a2cba0cac10500761bcc0998194850313148a4410580760494082427d8c46107430d419594ca294c4b19527153104162f493230076084c8b48813032a09f4140890b167e041459742818ab63c0c59f880d17d909f655481051531065634f8a8f0fd62b945e88b29203a167c0ca42698cf243a2130c451092d095632e857918ce0b7c737414581b220ec9b141378cce3b2a05fc81b0fd2206438788130f6233b48c6403b8c5a00ea02bc4c30ae20ee465f8519122a175429f91ad092d00ee12a916910361fa402b801504d2051405f82c900760ee40b1932104fa0bbc2c081370a6e26920b1c16b002a19740b1826080770a0401d427d84fa2ffa01dc69f05120bc45e4803b1335))))) (q (q (q (ReplayFast.packedGroup 6 0x1479e80f11b9247047e180f9032e3c4a07ccfd101b6399c0788dc901ba02240028f3d06b23f340d98ee281e30014070d24f1e79036e0028f3d033e012c7ea80051e7a000406d81f11e76130c00a40db87d2372402d804b1faa4f6c7e780051e7a337c0d381bd03863c4c7ec808b091e3cec7e184610906039c7e983750a624662025c0051e7a012c66f8c8d040d012e06d8fcf009603547eb8cd71cce001479e804b037a3c4c0e18fd91fa203e425680d101c23ae428780f11fa6036c7e78fd70a0e015406a81e502523c24088951881f3036c07ac1b51f9d03c623488c880973f5c0028f3d01b63f3c02584ad06b2141c02a8cdf01e216fc2db8d2b059604a462885ff05323ce2078c04b000a3cf41b280e11d7200041ac8fcd00ba399c0718cdf03e206140cb91511e2604246408fc1054e0a3c13640e1800a3ecc79e404b81b63f3c0258fdb002a10a47eb404b8002036c7e7804b2759036e73380cb040e001479e8dc900b60d6406d8273195a1c847e680e301121bec0db81b301c1036e0028f3d06b23f346e4805b01c6022400080db030a31143908793057e4a6c15386fb037606dc0d98fd927ea3ae47898fd302260f748b040db800a3cf41ac8fcd1b92016c23980e30112000406d87c30f82322c37d81bb036e06cc7ec93f51d723c4ca2a8fd281b714d42ce8ce88197011c028400580020014050c07d1b91014600090dc800b074c03593e71fae042c0658fd9000a01440a481471f62306406a8f13186e129c1f68fcf1fa6105c29993571fa90146002806b03a63f5c0658fd927ce3f4402880a101b605542838fcf21ea3c4c1b9808b035e039494640db8396042c0928d2b017b052429286ad0609028603581d30331014603581d31f624f9a002c06b03a64f9c163879e8003030400280f90002399c07880bd0002399c0788dc901ea3f0c0288fd901f23cf40508fd501b6040c7e0810105223792081c1af0b4216d4a3441018002399c0788dc900b601447ec80f91e7a06bc0508fd50b42001434886870d26036c061823d1e26022c8b7400180a23f6407c8f3d01423f542d081e901b6000425d87c70eba42ec07c81ad1e7903e600282dd01f203fc6f240fb88e64e6c62240bd822a4f9a028c00503d2014479e8173029a3f3c07d8dc9020200f4a1e815b0206399c028804d000a05347e780fb020209fc0f480a11b92112c38b87931faa02f429684471fa60e2441f4103829a3f3c0f480a100a203ec0808dc908961c5c3c981dd1e7a00147ea80c1030e040c7898fd3023205f4296844681f707740288f3d000a03040788e67032205347e780a11faa03c473381dd000a014479e8173188a1c8423280fb05fe0ca40ad8eb90fce3c4a07dc0fb00a20d9a0eec0a11faa08fc0c2814d1f9e00140288f3d02e607a46e48101117105360a68dc9036b45cc7eb41ad800a03040c28191830e32e47894173835a06ac7e682ff1d7105367eb806b00a23cf47bf8fd102e603d4035800505ba379208ac115058e0532080c10100a3030c06280a11faa02f439f82068003118400080a11faa11a47e9847328e63f3a002cfd7000207747e880511cce06d40c88fcf01423f542398004832345cc0da400581f23cf40508fd503d2036c0608ea102b6167429684bb0f86467c64591f7032222740028fd30a86040c6418f131d26059a0dac05103ba3f4400080c502e63fbc79e41739cce372401c80a11faa07a406d81d3036a032c392875b0f6a1f140798fcf02e612ec1ef846108d2094678992891fa505ce0508fd501b6167487d852d032211a47e9854302e5064606d80c1013e227415640f3a41e1c643cb8717232a00e42398c6d195a543c051818f03221944191405183ba000407880f501e637247e180cb04fe3f3c0288de504a23f6c214850709aa02a41cc427f81e237247e880db198d077666f80c5000207747ed80a10cca3f520eec41d1b7e311a000c0011fb202847ea85a11e7a03fc10340019fb200047e882ef03ba399a0dac06b03a607a406092090369077613f8fc301f603fc0308f3d011202847ea81e90182371438b81dc8003000473382ef81ea0c2a000c0a11faa3f640f480db018a02240008eb900ba06e437d82ee8003031406180bd00023cf4209830b9f8609fe05086671fa9000604480a11faa3f640f480c303a60c2c6e2805b0002372407d8fc3064e3f4c20d827304fe09dc7bc8cef1f810c9e02d8dc9014230c4253841f084217347ed86c90c62247a185c1e901423f5406d80c505df1f0425d84731f9e335c7eb41e983d23f5a156c1031fa507a60f480c5055a335c7e742ad81423f542008dc9047f03ec103c6671f8507a61f880a11faa03447e883f327f63f3a081c185030e3c4c0868732820303040cc40cb99064f9a050cfd70196040479e81af01ee399c07e8dc902063f0c7eb80a100b6402490482511fb610bc06081dd21ea379466f9515202e0e2c16e860a83bb37240dad20f0333323c9f341739e26061c0d481dc814302847eb40e19e263ec475c40a182063f0c07e8dc900b603dc733808901b6108c070926523ee379401c91c10bfa231c68982730142118428384d481c3040479e81af01973f642d98ea0801303a425d87c523ae482400440b3a2be038418580cb0d5e41b4059827302cb0c3c1cd40e182ca0c2a065c0e1008a) (ReplayFast.packedGroup 6 0x1490780110e3a3f643ae8e5480d700a400d8fcf0006337c7eb85070846143424583cb0bf217fc7d1404b807202640018573252900e60f68002805303d400dc01b01ba037c0708dc880370614001859d00023f5c0148eb90036329c0418fd507e203ea00dc041072a06142ce8005000237246368fd50b8a3cf400d92ae80533f5c0208395000606142ce80050002042c9358fd906fe37246368fd50b8a3cf40d781df00371d6c3ac920923ee483c93f809f21ea3f6c23084a32481000e00280db07e2000c0258fcf0072006c0c2802908c2120c733804100d63724040cca71fad01ae90780dd18d500a600181030071006e01c80030002006c2418f30803700040508e67000600e4250804b1f9e036c1f880010036189420c8fd106e601ac2688053042e036c1f88005241e1c648fb80dd00963f3c020802901663374230920d013e219c139833b0bd219546d28fc104ee094c3b4878880d7037400280011ef21344230920d0436219a00dc0db1cce000c01c84a100d603c40868f13003600bc06d83f1000a483c38c91f701ba012c7e78041000600e4250800109a2020423084811f86483404f827704e6061c7e0822d1e7a36e487f4081821a3c4c06d83f1000a483c38c91f701ba012c7e78041000600e4250800109a21184906809f04e6061c94d81f11e7901ae0358029010103c61f88e67000a483c38c91f700023de42688461241a16e4139827b1f864a6c3f140398006036c01480010072042c1bf8fd7085e03c4040c081025103c60258fcf000200e41bf8dc9007a3f4c06d83f1000a06140788e67241e03742368c6a81e300e47eb800301b6105c7e8800106fe37240258fcf000a067c79e80a381ca331a01cc00301b600e42178fd680733ae47e980391fad02060298fa28073000c06d83f1000a329c20b8dc91fa2028c04094571cce1e949e28fa321e600e48f940a38006036c20b8fd1194e37240258fcf07e2143c7ec84a50146061446193b91e79028e00180db082e3f4465383f101461c5c8ca948881473724002920f278a3e8c8f98e668097000c06d84231fad00e60cd80f08007000c7eb401181da001401c920f0e321c748fb875d013e466c1ef846104a1000e7ea8001021202840018fcf1e7a03b406d83f1000a200438f8791002202f40258fd90b4212ea025c0a3009502f6000846108e63cc473340a380523c240028fcf10021c5c8ca80db0a4a028ca878fd1293e31ba051c1ab1f9e036c05e80f30146399a079c00510021c648fb83f101e6061c7e88f13095607242cc40a380523c3c7848fcf01b602cc000804d1e6224dc41f84611e260b84051818923e60c8c3358fc2817b0014400871708ca00a44a2894918da399c0268129126e041c7898167022647ea008c00500063f3c0358f3d01b60fc40c28c6d1cce066c78981a90201000e79e80db005210ac214801100063ae40858fa305ba329405e400381b6104421584371b9203b41f880050356045438e80770006481208ac1850eba482a008c0db08223f4421584371b92015479e80ed005200040948937020e04440858f131d263ae404580110a1e3f642c8852d240a46e40b381871cce33542428cd882133f5406d83f10052001400081091f9e01542158411085237247e881150e5e04a486c8fd9020e3ae42878845099904567ed80211faa37240748005030a067c7338039241e1c648fb809f233611847e98383109649ea084c109249e3722084c0050002016c07488010e2e042439781f11fb206f44108f12821300140c2819f0211044e3c993f4821331b47334101800a22e46e440db9fae00a429140cb81ca016c0459204805300a47eb404b99063ae2014c04b1faa13d400085071f9e032c01484610142028e06d8005007a200438c879701463f4420e80e78cca3f6a065c04b1faa039c23080ca81cf012c7ea85071f9e036c27a80050002020c6e4803d10021c643cb80a307463f441ba8c311fa5036e00083f308023f446388dc88197141c7e7800108e6399c0928f308053141c7e7804b1faa13d4002802907e2039c7e883730202032c6e4803d01b62002080c5071f9e0fc400084731cce3cec0268f311e7a06140cd8f13020243746e441018352001445c40e78a3a0fc42838fcf09ea001420f841d1b923f6c01e88010e321e5c073846325ae3f4a073c0051326189c1d54029809600a47ea40dba57e1c62014c0050051012e02580e71d32036a073c0e709fe141406d810119e5039e07381038002040a06dc0050b22036a081c4a109a104065b08c9081f346c40228be881cf039c7eb40f1827a3c4a040c081241d039e23084f5000a337c65385071b923f3c01e80f101f23f4487a80a30f3a1c7c90780771cce039c2478fc281f3105c25191de81e33f3c6538dc900023cf407280f101f2048c87a40f981ca03c401e800500ee1c643cb80a307463f441b88c4281e300f400283f1082e01dc7e887190f2e028a06dc99f1fb1012e2838fd6800b3f5c06d8e6701e2372406e805b0112012c7ea80051e7a00042e280f903e21cbc0d381bf1fb23ae400a83f1082e108c7e88fcf0a1e0dcc38583d881f3001479e804b1faa171406d8e6701e2372401c80dd0002061407c84d30996128c25084611fa23f4c04f83770e421e4c22440f980963f542118fcf082e3f441b9842f07e2)) (q (ReplayFast.packedGroup 6 0x66456c856513c90666a73848d08ea2c6a0c8d1430f3d061e0c481730de21b1c34287b3228600540c3914d03322b8a0c3c1890f66450c0c3937d042e1bc436580150c7a06240b987b3228606445e88af9181a049434c8a390f3e3fe44d9812d026a1f9455389a9043e3b5c30f8b3283231574378937d0f66450c0c4817303222b8c25981250f3e25a47fc87e5041626a49ef4191831205cc3d99143032206663cf93a51331064637886cb002a18f49be87b3228617d43cf84b30aba064444794bd0c3d06462c18591027e0cfc105418982e61bc436386850f661b2c8a18905177a00549be812524e21e7c4d18ff90c7a289c5ca87e517e20d7c54b821f0146187c5f589a921f22ccc259825d20bd05ce3d98bf70de21ecc36580150c7a305c37887b30d9618949be821722861364326817302fa061e56c879f274a263a0bec39d24da4d6a0b9c7b302e613d460986f10d96005431e86c70d0e1a04398843d1da105ce7c987cd0fda156c2c190cb02e3169419f847682d3462c7ad836882cf0de4007415b9792156450e415596ca160c2c08be4829b04346598197000903f611382e081ef29440228a5480b70ce42c1814d0586053423084b30b3a016c2c88e250a5a03dc0eb81d903aa03f464d85991a5e07240e683411946086464240fd895212ac6a58d43011e01843ab40f78b3a016c0a684611c4a12cc0c289a91979016e0a68461096616742c1855f1aae132c1f8805b1982169c12e87ed094612843ef8d471a9e510c1bb844d2911016e2ce84cb07e2075c0ec81d500b6128c2508d471a9e0ddc0478ee280b7132c1f884d1238603f407b8d0f189231a402d920f241240220a7c6991db505360a78339029a157c0aa81490fda4cb420689be82ab053c0aa8339029a103460d414f82ce0ce40a68c1d029e056ca4d801482cf055460b83390abe19341918bd882b705540ad87ed265a26dc34c864d1db626aa0adc1550672157c3ef81492886300a0aac14f002a05540ad933505ca0ce42af8bd90d360e841e28b051c160a520adc01502aa053c99a8c0906420e845824155829e005499a8339029a30720a7c14f02aa0ce42af81850b0600540ad94e7106a20e40a487e905b1056e2af858302b6075c6628bad1aa22b5a0adc98f0c7623a44b3414f802a05542c1814f05ca2e241d0898f1fe22b620a7c155029e0b940ad922f10721fa4996898682b70b941a083a1159d055619c814d176d053e19c855f0b06053c3f685a30cc60c8a0a7c7cd293a442c3258f1a829b157c2c1866107a1032e0ba80ca82931a6441541478ade403c801413d843e0a92095c30f02d1048e1888306823300541d0837c80174cd400541158d9a13da089c3bf045104262aa8c76820f06c4a4941038ad20f52080c6f30e090326064826681f7011c1d2400ba202002a04ec2f5013903d60b58f1081e73e2c0b8931a81e312cc16640ed8772130c48a851900ae121c2748c5d235a04aa073ce6b28c20c3c27682030649039645191d30545036e31a9380817f02fc28e89be817f14644da80bf01b6264499a89ba81b726944dc80bf01b61b3492184e9132226ec02284ef01c30b4453740db8d3e18c435a89b910261f7c02282e301b626b205fc5190c9e18c48b4881b0fd2204c3d88f6d0aba12cc2be899f19e6110c67c855d0c6245a440d87e91eee3db42c193e910a2063c05f40db916a495c2bf84e10972086439440d18bbe181a006c0d50182034c0e1800d2a3100be01782d681970bcc19a40bd802a15bc28c915719c9028e093838d0066087c8d540a1839e4bf204fc26306920cca042d2c701624b3c144408387b61c1c3d340818bea000203bc4fb1a7901ae70683b31eb101a618986ad002a5184163840d07420e7a028c1c12961012e8b0830124b2152201cc6511551006e7568db5029e3cca008c32b27dd00265b18590800b04a402990f080033f5c00a8001082e10740738fd480030004001807d1b9216740028fd10072012c7ea80d100363f3c283801108c20022008c01b1f9e03a400880030b3a00140008cd52836399c1c1920f1fa61c7c2349510809700e40258fcf00224f6c733850700aa000c2d98fd90b8a3cf42de800500d224dc094847f1e264ebc7e981870a66251a025c0030b8a3cf42d98fd9035e000403e8dc901ca3f442ce800507ee00f40f140399fa20004001807d1b92001401c8fd50b8a108c79e80a31f9d00e6000807d1b92006c7e7842901cd00a68f782be80370044001859d000a02f440082790a690046001859d000a06140088e67009a067c0cd8f3d1e2606a400d8fcf00523f5407681df0eb6482440080511b9100a600d8fcf0022399c0cf8f3d03363c4c0d48003030a1674002800119be02046e4803d01ca077c3ad920900ee0fc487a8fd70946133c248850c80370044733819f1e7a066c78981a9009a0614001801b0052109c6e440298b3a001466f80e503be1d740148f7904963f0c7eb882d0a1900a63b8950705223f0ca348fc080370044733819f1e7a066c78981a901160614001859d000a3f54076801b1fa2018461d401b8002006c0428dc880370044733819f1e7a066c78981a90006167400281851faa03b40ef875d0195004600181850b3a006c7e780291b9200e479e804b1e26024c0358fd500220fc406883811fae212c463401181ba) (q (ReplayFast.packedGroup 6 0x4c8491d40838c82020a088c1db252603b41fd40fd83e6078c602407781fa01dc60240fd81fa044460540fd81fa07ce186803a822303f43678077002a0c5420680a3022214740028d670d76003207eca3306722ce203bc0fd03e6126c11381fb067201dc51a41fb80ee2cea0f9c1f3139a0ce452e41f3866e0cec4f840fd946603f419d8aa08223103408840fd8592126c07e83151815078e16480710936088c1e64111953e0cec518410da8c2089c9139461043e39ac0868035061e192c0888153078213741879461058e1e84381825a8223518410f8e6b021a00d411383ff1ca244441be830f0c961d7c3208d270e9a020a086d461044e0df41878e6b0c9600c4088810d0216047c9788e5109ba45fc381825b0e9a4154a85863103c621a40f4c6410911078e88d936728620d3c30681f1025d077e9cc801483bb15b432e80af08a60eb424e41d98d4a0d04894408b8b02022a0eac9e301ee411ca1341cd904613ca0e5c3b9092d07162fd9064838746d400a41bf8dce39ea068c3b701a106f63508516836f1abc9788347227a534461a81c4807f15c401f94e0802f00541878016816b19647ff40118022481201ec01124c9008600886fa802f31cc2ee8639016a180436d801700421abc66883e3007902d63578c73046a096c1d880170042177401ed3bb0d4d005e01e8639266a1774357861b1bc2005c05a8417081e1b249b7947b1c3652a461a8f91156d02d631c9061266a4b5c0db8411082a02d20dbc63920b64cd42ee8601209e1b7c2318409176d02d62ee86391a4e1b24220893b27761fc201ec5dd00e218e499a83f10bd21abc30d8de10c2a0f941f181b71c0641848328411209e116401e80b520b506de20b90648357160c352855305da4d1c86d419b8d5e18620c4cef9031105fe7b0820c8297052c4d941738de23fe469e4115a6aa08c41574081862a103404040df87120e44311400d8de200341b782bd00fa028c23c8011214223a48028115001a1bc41b7836b1eaa3d6c000868101463e8c1248299052e36846b48d7f18b606ac06f81730cca37f420b84231bf208e46fb400d91d24284378924f02d24f1437890a101464014340924f1a3a0a6463e85bf001a05ce8998c570a06132c4788b7a801b1bc480280a3057a04549278d1d05321a0463e85bf02e623a4850835902d21a14051851d0b7e000437891511e1205340f8800d0a9e2ccc1248e0082e7164417c872e822b045492786f106de0af403e8115822a0af437890a111d205a480286871eaa26ec0978359298e3e8ca86817319660c6c55f41158de242844748169278903be1498da4816f52cc8dd864680e7129405b404191d607b4379801501de1324260884310be0db2005c93b023e002c275819a80170efc48a81f5023e049c00580410d4e20fc03982e08083047c005812710c205fc1df8915063e15a44df8125236a17a416f8041022a0e4c1f08008822b0efc48a8ea1024a26a422a8c9b022a1662020c3711d3215a448a83f109ea365c2a38d23209a114c99c94bb1d0601041d387990e4a1f140db905f1be6038c2398c451a7e12ea0dbce130862214c68c400b824e2184005819b8d4e05fe10a8c1c801730741df83e300160e4a039c30f002a13a492186cd10061ac4093811f00e5045695389bf1066034c18f801506ce1f9415f91b520aa04545238c1503ae32c43c3414181a60d3c8e68302822b26fc08f812709d22fe45238015067214645a48c1503ae4cb43f78c1d0e8608040a88135160d023e0448014811b4cd460e408baa520dec3f68cf48113188460e40878cb65024a704011836e0044897869f036d004600881b7008a24940db849b036e01144098775124a222432881b700e2085c046401190261dd40089461042e0452008c8130ff206f43268889002206dc31880870116023c0448e6b061e0b1ca30821f042e17b449685d70d5e1a540df8f211cfa066c0a04011802205fa0dfc6af27760e3c01a41bd90261dd40db89250936518410b8889022b1944046c089011a0a0a008c08f0112023436786cd192e004462c811518c9004664b91810d9a1b3c05791a1037a0044138806f01ae116a0decc971a06023c0468c7519f6205c22f8cfe837711e40514115a56e04520bfc17f192d06de49c840d125906d6273864081071644599906680db011431882e30d3e01b432a82730bd206d4a308015061e39ac163821728ea08b41f890b9183200040f98a27147219e42ec8583010607ea0dac125008a09cc2f49461061e39ac10b94751b4a44f416386310166195434f8d0527d242e440983370cf21f3427c8c19164d01b610d8185007618c419d865504e617a403681b50abe0b1c18794750076306460941b5a8c200ea087c34d021d06ce1a6897e83633b647428f57209e3bec830805d035650120d7cc0f137214dc52041ada36a19020d4c61504b504ce09982128333494c1b741919536011454a4189a8f23d6c14f41879fea19e49ad40a3862a028a04dc2a501360a720b9c36905160cba001c0031f42090470040a381461ecc0b98bd881474df410b86f10d96005431e86c722861ecc49781870e620624312869d0d0a43142b7819120fa028c9388395058a081497794bb0afa066457f8a3f136e2ab44818bac833321043fb90a70bea1bb419f836919e20ad44fb880521da) (ReplayFast.packedGroup 6 0x4cd435886450552013c164822b24fa0a22004c0831dba02fc28c8009266a049460d869900a24c8c01381ef016a305428d88a117f202e63f6932d148d02d60c883550a024b6c555408380124cd402893231dba146409280bf004e18c40229169103620543f48a411f3e03f49f4932d1fc501461dc81630d9a009c76e8519024a3a5c00484ef266a02fc921807500fa014431880450d3e1ad44089235024e29bc41f821f0bca0d843a590771b36020c57b8a3705722cfa041c1d71481014676e8519024a01d401380bf00a218cc0418f01167d020e60a81d728fa27a203ed0c304ad01d60fc810280a31b3476e865d1d2e0024028836100ea0f3c1508417085e0f2203ac6cd1d2e01441b0800909de490c0138a6f043e1d2c1f494791b35014600484ef1dba490c028804d107e1792028c65d079e105c2178d650bc900b625e82608013002476e842f005a114c9218641009f049408f8075001500b62ba85c10c81002676e8519077215d402783e9001200b421d40099dba14642748575097a120c0048cf2809f3b7428c84e90772490c36680270aea0494093811f0d62013c32e81630dca532407281c6809f0ee40939243023e12fc09280271dba14643af86cd09d21ac4a2c8575017e012c61e804f0862493c91a910502ae02e412b836d19c62f8c07b8191026a04da027c3b9024e490c08f84bf0aea3b7428c802d024a009c025843b098a12f402781f903e1013e28c875f0d9a13a43589459017e490c09784c72536095c42f82d2804f013c01384bd098a0ee4093811f28c20c3c0288dd9097e10bc3a84051845a51d401581b326a64a6c0ce404f804e130c26283b90aea1974a098125024e047c8da90dd009e5184187821f00ee096c7fe81c709ce1d7c041404fa36a14740ef8122804f009c32e83cf07d20ee42ba804f080a051c21d851d0359013e013865d079e02b41f485750772504c39e804f00a2440421c4051823e0b1c27f9185061e096a027c0270cba15d41dc94130d9a13a485680e080630b3c0db402d89d2129c67984ab0011009ea3080271dba02fc1dc8105293613a492186cd00a60b1c09282df023e0c7c8c2802d1a2607fc6d286410ebe0c0c018805107d207447c881b0806310ec09790f907dd00b68d786a6804f00b42ba8031016a170412f80c500fa013c013407d8cb237641dc857508ae04742494031805a01f40b883b90062440412f843b01aa190464780d1858e39aca30830f03fe4bda018c02d077215d424a81cb0db600c4068809101cd034604880e080630ee40e5802d00fa05c4320843b07de03140a4402d805a46b406680bf00fa0414018865901a20b7c092859122da05546478d188063344ca30402d89d6007c018802d00fa05c41dc8575079e02d424b86db220206d421d407d82e20ee42ba83e9016a125c03e825f0066007c68990dd018609ac1dc83e9092e097c00f90e3249e15d4275842d220a4a3c88080b503361d7c5f1830f036101f6062807c82e30ee493884eb02e2011c1f490dd259e125a0b8c2e50a3a0ee4220863b02450596163830f183105260928c5c828f0ee42ba8417249104163b380ec81fb01143598697144a509c0c8403ba03a2cb2009c0150076004c1d082e50146147c07e840d17ed03f64d68bff0d4a02cc009858301fa1f6c3ec88390fde05c437640fd8b0603f4578912b178d03f63528013238e0f5ca1f8bc88077004c01d80f38a3e028a01dc01306fa0c5420680f300762fda079c013081a26aa01dcaf100261bc42c88135166600ea04ec62b02f9004e605809d008a17a40098c0901e61abc0b240f3813a193460580451a0a204c3e686310d3e004c092830f28c201dc0828217217219e405984f917910276602809d181618c48b4881501fa004c34b933b15420cdc3c48c09002a049499a93a31791027660280fd002602741098b38813b302c07e8013013a2ce403882c902560054604822b044617ec8c3934f01e503f624d8c0a813b1be49d44077861e0ffc1a386af10b101a611380c70236196c16490f1002a18848dd8265268202740c4403b9eaa3b5a009c013081a00ec009801500ee028c28e851f016605243f68a3113562ff4599914a8077004c01d840d1805004e0098c0a807701a40e18069044e004c01d80150c42051c91e403b802a064c01d80fc8327193c5d040fd80d2089c0098bcb0c7a34f201dc0690c4200ec00980770d361e243e780fd028f18f460e40fd8cb6089c30483951a7a1392034c01300ee00540348aa3146a002c32882b7055e2f2c34d87890f9e307499a8ba30eee085c0c9839509c901a600a81db002a0b9431e8315081a1bc40348d3d200a32840b982230d021a1c2bd86e50bfe0f347848cbb21f20974643403b9c422e0c2b28a148027004c03b803b267648ea01dc03b01fa051c00a81dba66a30220a3c03b002614a44fe80ed002903f6368803b0026341400a8813022201b407681468077404c01d8077247500ee00980770da21a7c9d5865114f1004e0ed8c0900ee48ec809803b00ee48ec2a88d05102603f4009814780ee28cca4e8bc880270054261865d08e21abc28c81470bc60ee411980130e79076e086803b893600ec60240fd893603f40ed803b15de2cd45fd8341106e2f820edc49b01fa1a5c682881303b62cd45178529021a518a0edc0770c9a)))) (q (q (ReplayFast.packedGroup 6 0x1222035c02b024218c42f4801928c2046c5e8821f11ea054c2598bbf116a004a01ac02d0c9a34144098697006a1dac3de4035806a341440986d500d500d6318802d0c9a341440987f9001e085c2f685d70056089410f83ff0d5e35c4186402d808a00b400a80090d6617a4015863128c23c241d680090cba0f1c9a1828110660c3c12d838f03d100b60228077005619740168d2d002a00ac00480451a0a01ec04382c700e500b6015804500f6021c016809128c100b601580150012011403d8087228e00b40568035005602a400a80090cba01b4366856b28c20c3c8f993af021e16c4a328144805b00ac00a8009008a01ec04391470cba505c0488bc3005a15ac036c01301660b1c682881309ba01b2016c65d1786089401a92c7093e00b4262830f0366042c9d7814302823242048c02b042e341440987f90c620e5408685ee810f0c3c8c8407b802a0024015865d0126024404b809511da2dbc7878139217901ce40987cd00261bf40ad81e100d501b63e6852d0dfa479c035cb290cfa2872015c02b008a18c417185e90d665184735830f28ea369400081bf200e190435780d1193e0d3c647402b80da01146828811214e17a400a94611cd6019479c822d067e0d3c1a6802b0bd634dc18786f31ed232fc86040658de65184187836928ea3ce4181929b1c790186329823a807b467c01e404380d61b6c02182a507d201ac36d8043053e498403240438db601ac8c986cf0086505c039801d25a9010e0358047015e0fa41468c2105660fa405f8b3723922b0461681f70d9a004c36788bb0ff614cc699932908ba30cc614818b184a0dc403085a10086058459f40738dba1b6c367941723020692035c06b03a21b7436686d90d9e0c641b683e9027501ae16f825a808f005400c865b01e6011ca8f80711839011e113801983da1bcc2b9801907d2069407d8047194e441486e8f691226016406180c5061e028200cc06b122601ec0e78015046223ac039800f003216cc2f582b112a101ce03582df00b1006603d80730b1a0054079806b1226016400c82fd0c4a15f41188e51067e306c08a81eb17ba350441a875317f101ce00a80f303da01ec035891300b2006417e80a50efa19040e782311ca223ac2cd88430366036486b82b1032a026c00780990156306c445827d0d0a49dc491844303d62f745db856108f613f200cc06b122601ec0e7801503da23ac00c8087014a01cc06680ce810f01ec2b9801500d607b4079891300b245c40648631010d0066035891300f6073c00a805911d600642f582b111c1006600a80f300d607b400c807b12261d7c06681cf11d60294067c59b01b20ac40ca824c803301ac489807b039e00540f680f300b245c411888eb01921df40528073019a166c06c82b1032a18740078f7f003226fa066c913039e07b402c86f301ae16341f28d650c3a46a40cc80cf013640046854073802a01ec03580f300e6016448982310de610cc06684ab08760c3c2c986b10592421a066c06b122601ec0e7859b002a03cc1188195001e3072064c57d067e03cc2d98d5f11de26fa03dc01501e601ac02c891303da3dac17486f3066245c411882df001e26fc60d81eb0c560062039c07b00b101ae00a80f3046201ac3408689081601cc05f8f6905d2105c30c40bf8d9a12bc37f407383da0b6c8ce406b85760af447581ed0ae6339414d81a500d61df4039919c80d7005415e82bb0ae607b4672829b034a02fc14c80c9061e01aa064c1ed0ae634ac878813a80d715cc672829b002a101c15e82bb03da069405f8fed051e0a6411880f306a6003c60d8cf1137e060c5858f690c56113c01d806a817f23ac0b780eb0bd615047b440878c4a0e54043862b1835029e0f58c1a810b44ec37e408380120052019c4e90de6159c00a907d024e146497380330b1e079c08040338066030c0644057a5ea3912011c13d0045014600a81dd2321013e26d855b08d50016002817907fa239a01dcb0706822d22013c3bf0c623a649f4855700250026004851d01450026013805700a20114092804f0012004c1dc85750d3e020c29480f9225e204c40887df214e021432e80a7221e12b424a8443213a00ec57440a7967e539c57b40858d3e44bc40887d7102a204c2948697002627d40ea87bd00760e149c084028107015c0048591024a009c1dc8dd9266a19643a8864505521ac4111822b14de13b414483911cea0b740aa8435185a1a52028c057024a013c0048013004e0ee42ba8a3d137e002c8d8805104120214325865d014e020c34c8c1a810b13840428443092a12b42d191210fda2c0c4f4867d1585021606d8c0103ae27a202bc0850dbe197402b408587722454345874c80a32cfc57e830917dd013e09280090772013c28c80ed019a1974042404f8012009c0278659017e011402840bf809e197432c864b0012004c0138a3d236226fc60d869903de020e3c487bd0fb21fb460a914b13d24c7c515404f809e0b242ba8083001246c451e86cf004e0ee48f39479010a033405f83cf039a41cc35840bf819a009ca3c89bf0aea49d40048013077244e487883571d0e056405f849520e6307205fc4430a761f843ec8bf9263e2c1a05ac2c9079902160938575282629bc16a80848107002c027c027008a0024027805197d218c40d7404f8aea0ee4a0986cf004e) (q (ReplayFast.packedGroup 6 0x4a017c007024a005455b8c1b0eaa086c01784ad098618ac15b80a7100900be00389bf024a2f740138f690afa2fe426c8c1d005e320c068402f800e2c1c01d81351ee900ae0038ab7004e2d2419b8d06804f001c0158c1b0176001c5238ab70056306c10d8699002a009c60a893b005e00cc00486a9050e2eda017c007005607bc3aa8bdd148e00b65008bf88057001c1648015004e30543678ab70016019c5ee9331176e1a6c15b802b148e07bc0968285042e096460e83351f3224da015c007004e305400a800b17ba04ac5838041137e3da45fc81350afa13649228f751166004a013c0070b3a084c0f78a470a362fe40138bdd000e005400589bf18361d540eb869925b5009e0038bf90b3a084c5238025875e26fa00cc007148e005e60a800f80b62fe2003c00f004e005c00c8125004e0ffc01280270032001c0078071061e0c7c0a0807c804b1a7c00c8007004a00ac00a8009005d00ae1ff8027801e126c00c8125001e006400a800900e2009c34f80070d6600ac497802d005f0844318932704dd00b63668c5304460b7453786b124f900ae013800f003201c4359802b005e490c02986b1059210fa015c00f00e2088c05a4027801e006400a8071000e18c431c802b005a51340179243004d00ae0158019002a003c9db86df289a001c01c880300ea32ea01cc631002a18e4016c1550b22200c833402b824a00660078019000e1acc00a80710c7218c416f8488804f18e48c3934f0d4d006600380b30c6200640128e0b03450066007849b17b2001c00786310d2e084c8b488130032009c3698a45156653646094027842602cc34b87bd007248cc367801500e200ac67383bb00263404017805e8033084c03882170d2e29145d9812d1565001e0078071004a01240228d2d0bf60064016869f000e18c400a802b004e4c9c35b92f305be3a140c689371e5101260078071002a18c405e851905be0712022c0130d3e003c00c8025000e18c400a802b004e4c9c35b86b9072d009e37986590ae23a341dd8bc3098602c497d85d101820952003c071042e0054379863122d2206437b80270cb21d3474680071bd60442013c6d10daa01c4111802b002a1dac10e851924863c5c013886a8063146430f40258936003a00cc00f0936003c00c80710c6245a440c870f264e009415b866f095a3da42be88ef067e0b7c6954025802a0064007932700e2085c31891691022429c01882b500b2244c19f91a9004a45142be8ab320e63da2018c63122d220443eb88190e1e1bdc129866f045e2acc25686391ed2005c54c861d0afa258c529813507ae06f200cc015001e006400980832a3a4cd4261844306b618c48b488130fbe04245ec402d801e00640388d2d0bf617fc979932713aa159c318916910321c3c15b866f141e29142568017009628a44f383451299006669c800f802a01240188045005a00240078d130032014418e4019803218c400492ef173a4fa2028c631008a00c4004802d001e3ce4028857d290207247c28c3d00a61a746d286b519e2204419f871480a3011401680310012003c79c805119e63e1473c818080a3024c022802d006200240078d131e724bbc02480190c62117422c80d502f600cc98b93e8809300c4022802d00321acc4fa816b002a002403b800f02ce39e47c28033024e3f8c6d28cf1067e20dc0c8833b144900c6022802d00320124018932300a100c64fa83ff00620c32028c63127d20064028856317a9014600c8a40809300b400c8bd50c62006478c86b510261f340248a40808b00b431891691026011400c8a4117aa1f34024c0190c1d011602280150032249c004800f00a6087c10e4045803218c48b4881b0fd2303c00a800917e60bac5d7403582ea027c93382f702661a4c3438691046e347c1f380df2772236c9ba40238ada010c32e80af00a207746338022805b18c48b488110fae00b40238019006a01145a18c0f16020b244dc8bf3263e20dc9348012808b006403b8b42806b1a7c01680470032249c607803528c239ac092821f02362f5435c801302a6305a01ac63122d220448538019160253a45f9402d803200b40228035062e18c48b48811214e4c8c0328049067e451434f863100320182032c3170c6245a440890a70d3e4c8c00c94e700c3468c607816d0b3e4fa2024c0191602332460b4045803200b49918631008a0184032804906822c02024d1691022429c0244061a2d22044853833f009345142be83a91ed1011600c8035856e2aba016c63122d22044853802d056a00d410980411a62244a01ac019168500b60928019005a084c5a1402da6461a7c3188019234626e45a18bd5095a01dc7b48b0100922fca015c22b00e1006601a8653008a18c40308019005a13a4275869300560c34035887b18be2302035c30f0bc901860928018805b011400c8125006a194c3188d0510261fe4016800f042e17b42eb863100ee01845228c5f168d0186163830f0d5e05940d48694806b006409280451a0a204c0168077006a283c33e8b1c806b011400c811f005a39ac007802b043e2ecc80988df02a50066022802d0032341440987f90c62518410b80610056087c73582c70c6217a47288d0510261fe410b85ed0bae1f3446f8bb30d5e22a437e8012803300b45c580350c6200ac2f486b300d619042f4830f0032) (ReplayFast.packedGroup 6 0xb9c0718ecf00421c846224017800a1bc419f836906d603fc0188db9057e0014378833f06d60da40188cb7081a00cc0b48017246a1bac0014017800a1bc419f83690012003c14c8d59002e0014018833f0de20da41b58015014643e400794c50a3a3c24a8c401997ee160c57c400f800a1bc419f8369002a028c28e836b006200746dc89a9298a00a400f80190d26003c1708ed1044a04a200fc0050de20cfc1b4806f003a0054051851d006200e400f86e506d636e407f8035057e0a646288037053609cc20e89a9085e00cc7aa84351b4e10a465b81a7298a02042378023118a03a40ae82411cb900d6002801501461bc419f836b006236e4014851d200a00d43ea4039800a005405186f1067e0dac018801d1b7200a403783690a3a32348a380391a7a00d489140398852109201ac00d0009007600e80390015007600286f1067e0dac00a80a30a3a053401880350056007401cc005006200d401586f1067e00cc7aa840d02d2009409f8b04806b0014378833f06d60794206892f002a0da407f80d9006a0f848c882be806b0014378833f06d60da407f82bf000a0cfc037840d125e00540519191006a1a1c17d8429200900d600286f1067e0da41b582e1053206846ac4029800a1bc419f836906d603fc014801480670464002403183760012017c0a3000900b6449802b81a644d2013c00b0dc900962c38bf68047416482f85331e45007e296857a80271524009401d8a96004a00cc54f0025005e29e8012802305d4009400f89e2004a005c56d002500263668012800f09046bf4005800e001400c8bdc800b001c005800f182a005c0048a47002a00445a48005002624ec0898bf9029e306a00cc0070016003c60a801700222d2400280130012291c34d8edb17f1003e0038009148e00440078b488013001c00a80050026002c0238043182a154c4df8009176e12cc09283eb17b9005e0038017007e415200bc00728310046003801100ee2c1a008c007000a004c00b8bdd09b6007460a855323620b2400c8010802f001c00e89bf002e04945234011800e0044005822718360054367801f176e00244df401f800e1f2c9b08bf8803b001c0058011044e306c10f8225042e00543678005002624ec3a49419043a2edc5ee84db01390046003800b011e001c0028013002a24ec008800b008e0b541c68bdd09b61b3c4df8009176e155ca308b070592306c9ad87cb0032001c2c38bf880331f7485391dd226d0046003800500261b3c00a89bf00122edc2ab9461160e0c5c0058273126a24ec60a91b1002e291c0348125049e2f7401d808507d61e2c1a184b50021005e0038c15000a004c0eb81ab17f1002600380050026002c3a48009182a02cc5ee808b0786291a002c00700161b3400b801d000a00645db865d0ad6005487888d50d8100660038005004e291c2b29461160e005c00c802318360074315801f17ba24dc094839d1a823a1c41a833f226e15f413a81f4803f001c0029461160e005c4df8027148e24ec0198bf9182a04d40eb932d27260542002c007000a085c01380231836006400b893b002a00cc315800900ee26fc60a851b17f207d45db8b07096602e41349120800b001c00e8027148e005c366800b002a007c5db865d0e9215ac86886c102c6316c60a835d06960d5c4df81d70009007e00380190046306c10b8bdd17f2136404e401d800e007460a8027148e008c60d80170016049c5ee8055137e18ac0b181d70ce62eda00ec007002e00940bb801f003a009c523802318360064366800b0e922edc00a80311cd601341e98bdd240e26fc5838bf9073a015c09a8a01031e3902012c007003e009c52380170d9a002c9788b07004a00ac3a48567063a11645fc8bdd0a9615f47f889be8057001c005802500560af400b809f25e200740138a47182a005411290f1046e01e49fb89bf03ae366a015c007002e24ec4218e86804b001c00b92f1160e007c0138a470d9a002c01286f30e920c741788bf917ba074c02b89be804b03540038c15004e291c5fc8257004a2f72013c121000e005c005893b004e032c98982651149009e003800b002e05d4098856d065a011ca68893b0952210c01a8c1c8047002c23380071839006600380170016506482a84e302c5005e0038b490046291c19c80170a122f7434d86cd0016009c3c688250f921f4c00c86f30e92159c5db92c9183618ac0c34027800e0054005808920a9008e003800b1276009c0118014804f001c0058047176e435c00b80b317ba24ec00a80270056442c5fc402b800e30543e687ed03ea3db2013c007072a0e7460d82270c420fd406380b6802f04940038b49148e005c3798f510029002e0038ab7004e2d2419b8015005e291c015800b17ba010499c802c8057001c60e8007127600aca308e6b061e0b1c35781ff1e72222c1108116805700ac003802716922c1c16089bf005e291c00a8ab7066e1bcc5fc81d90ef61e0c3e691b71c8a057c5ee8f51002500be01c802f0083001c0468014805f001c00a803900162f7434d802f182a2adc0138b49066e2edc0fa82c28077001c34d8c15002646c40274039805e00ae0038ab71836086c34c8755182a00540138b49066e0adc31580f1176e00245ee80b3041e19e4015402f805e001c0928bdd0de64cc45fc84d9005615842aa8bb71d1a))) (q (ReplayFast.packedGroup 4 0xcd449b8011096e009468c814a801f001402982c90de23fe428e8d9d278a053431e86bb066a03bc6b38d59034204a2000c005001e00045fb8015001600c437880a306d614740e980b321c9003e002800117ee002c0188af90de23d549cb89b28003001400a8009001618ec0bf80210001002600280310016007ca61840d002a028c28e82ab1b3a074c00780090de236e4013864b00264f14011842f01663d545fb90e50e362be2011c9b317ee2664873884e8043410c1178243048e12647cd81d12019007e002800b006200ac82080d3240e3b340dc805d001e035c06186f106d60e1c009818501ea37d40cf8cb31cee3c7c06e803d020d00764d9858317ed003e002840d004a003a00bc005081a0092007c0d301ae00c439b800b2082530c00082ab202a003c00982451c01004e00280a30eda05ca007cd9d0009002e0028031081a1bc419f836b03a600cc007844306d203fc016800b00262fdc6008af88027001401886f1067e0dac1b480ff001e00b400580331eaa10340b48025027d002e00286f1002a028c19f836b0a3a005c005801d0d260534009401d800a005c378800b030a103400784a7006600540518f55067e0da41b582e103a2065c0cf8da719a6004c3429005085210bc5828005081a1bc40198f5502d20cfc246808100fe) (q (ReplayFast.packedGroup 2 0x1034002800900020054018802f17ee209c3788ff904b6002c916847d06a207046ce8cbb04e6003414c8297085210bc20e8063001e006400b801d026a009c7698e950b4228e2007ced71e4e3a0c700904d03fa417a005c0050de23fe412d8001002a00bc413851d00123d8400580310592014c00783591a4a) (ReplayFast.packedGroup 1 0x5062a00cc0028001002a0024018800b21e20d4437880a3081a05a40408d3d0f3e073c0e08bf7086a000c00c801d026a001c00d400b800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38613 : (runProg 6 (evenMask 217) (s38613,get4 s38613 0) p38613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h44 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,Z7641,(R u1 Z3 1)⟩,⟨(R u1 Z830 1),Z5000,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1831,Z5821,Z1831,Z1831⟩,⟨(R Z2607 u122 122),(R Z6845 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4211,(R Z7812 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨Z1098,(R (R Z5264 u53 53) u117 117),Z1098,Z1098⟩,⟨Z1953,Z6208,Z1953,Z1953⟩,⟨(R u121 Z2954 121),(R (R Z6997 u28 28) u44 44),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4598 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1384,(R (R Z5495 u53 53) u117 117),Z1384,Z1384⟩,⟨(R u74 Z2171 74),Z6488,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3323,Z7294,Z3323,Z3323⟩⟩,⟨⟨Z650,(R (R Z4844 u51 51) u76 76),Z650,Z650⟩,⟨(R u65 Z1689 65),(R Z5708 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2404 63),Z6756,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3589,Z7496,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7708 u44 44),(R u65 Z24 65)⟩,⟨Z897,(R Z5021 u107 107),Z897,Z897⟩,⟨Z1854,Z5886,Z1854,Z1854⟩,⟨(R Z2664 u119 119),Z6866,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨Z270,Z4348,Z270,Z270⟩,⟨(R Z1126 u94 94),(R (R Z5288 u53 53) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2007 71),Z6272,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z7193,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4666,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1470 u61 61),(R Z5542 u107 107),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2289 u107 107),(R (R Z6556 u28 28) u44 44),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3372,(R Z7356 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u74 Z691 74),(R (R Z4869 u76 76) u107 107),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1732,(R (R Z5728 u53 53) u117 117),Z1732,Z1732⟩,⟨Z2463,(R Z6783 u28 28),Z2463,Z2463⟩,⟨Z3644,(R Z7528 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3982 u76 76),(R Z7738 u28 28),(R u1 Z42 1)⟩,⟨(R u20 Z973 20),(R (R Z5043 u53 53) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1870,Z6004,Z1870,Z1870⟩,⟨(R (R Z2714 u84 84) u120 120),Z6909,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4408 u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R Z5427 u53 53) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2061,Z6337,Z2061,Z2061⟩,⟨Z3117,Z7227,Z3117,Z3117⟩⟩,⟨⟨Z519,(R Z4737 u76 76),Z519,Z519⟩,⟨(R u63 Z1566 63),(R Z5572 u51 51),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2334,Z6632,Z2334,Z2334⟩,⟨Z3430,(R Z7419 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),Z4922,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1753,(R Z5759 u107 107),Z1753,Z1753⟩,⟨Z2495,(R Z6802 u44 44),Z2495,Z2495⟩,⟨Z3689,(R Z7568 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4042 u76 76),(R Z7761 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1049 u23 23) u53 53),Z5229,(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨Z1924,Z6072,Z1924,Z1924⟩,⟨(R u56 (R u55 Z2879 55) 56),Z6952,(R u56 (R u55 Z2879 55) 56),(R u56 (R u55 Z2879 55) 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4546,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5467,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u57 Z2095 57),Z6416,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3202 126),Z7265,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z615,(R (R Z4779 u51 51) u76 76),Z615,Z615⟩,⟨(R u96 Z1650 96),(R Z5672 u107 107),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u62 Z2365 62),Z6716,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3500,Z7465,Z3500,Z3500⟩⟩,⟨⟨(R Z782 u32 32),Z4959,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1792,(R Z5790 u107 107),Z1792,Z1792⟩,⟨(R u121 Z2542 121),Z6826,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,Z7605,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3830,Z7662,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z5005,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1842 u44 44),(R (R (R Z5828 u51 51) u53 53) u117 117),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2612 u122 122),Z6851,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4239 u53 53) u117 117),(R Z7823 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1102,Z5270,Z1102,Z1102⟩,⟨Z1961,(R Z6217 u44 44),Z1961,Z1961⟩,⟨(R u121 Z2958 121),(R Z7012 u44 44),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4608 u53 53) u107 107) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,Z5521,Z1391,Z1391⟩,⟨(R u74 Z2180 74),Z6508,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3327,Z7304,Z3327,Z3327⟩⟩,⟨⟨Z655,(R Z4851 u76 76),Z655,Z655⟩,⟨(R u65 Z1698 65),(R Z5712 u51 51),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2420 63),Z6761,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3598,Z7503,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,Z7713,(R u65 Z28 65)⟩,⟨Z909,(R (R (R Z5025 u53 53) u107 107) u117 117),Z909,Z909⟩,⟨Z1858,Z5956,Z1858,Z1858⟩,⟨(R u56 Z2678 56),(R Z6874 u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z289,Z4362,Z289,Z289⟩,⟨(R u71 Z1161 71),(R (R Z5294 u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z6296,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z7203,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4686,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1485,(R (R Z5547 u53 53) u117 117),Z1485,Z1485⟩,⟨(R (R Z2293 u76 76) u107 107),Z6572,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3378,(R Z7360 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),(R Z4876 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1737,(R (R Z5734 u53 53) u117 117),Z1737,Z1737⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6789 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3651,Z7541,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4004 u76 76),(R Z7743 u28 28),(R u65 Z64 65)⟩,⟨(R u20 Z980 20),Z5208,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1894 u39 39) u53 53),Z6017,(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6915,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4486,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5445 u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2074,Z6360,Z2074,Z2074⟩,⟨(R Z3121 u122 122),(R Z7244 u44 44),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4744 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u96 Z1581 96),(R (R Z5582 u53 53) u117 117),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2344,Z6644,Z2344,Z2344⟩,⟨Z3441,(R Z7440 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),Z4927,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R (R Z5764 u53 53) u117 117),Z1758,Z1758⟩,⟨Z2500,(R Z6808 u28 28),Z2500,Z2500⟩,⟨Z3696,(R Z7584 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4078,Z7774,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,Z5248,Z1070,Z1070⟩,⟨Z1928,Z6089,Z1928,Z1928⟩,⟨(R u56 Z2890 56),(R Z6978 u44 44),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4560,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1361,(R Z5475 u107 107),Z1361,Z1361⟩,⟨(R u121 Z2115 121),Z6432,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u55 Z3229 55) 63),Z7269,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨Z623,(R (R Z4808 u51 51) u76 76),Z623,Z623⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5678 u107 107),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u126 Z2380 126),(R Z6721 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3510,Z7471,Z3510,Z3510⟩⟩,⟨⟨(R u96 Z798 96),Z4964,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1814,(R Z5796 u107 107),Z1814,Z1814⟩,⟨Z2560,Z6832,Z2560,Z2560⟩,⟨Z3756,Z7610,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R Z7690 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z5010,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,Z5841,Z1846,Z1846⟩,⟨Z2648,Z6857,Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4328,Z7830,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z5275,Z1108,Z1108⟩,⟨Z1966,Z6240,Z1966,Z1966⟩,⟨(R u121 Z2962 121),Z7173,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4636 u53 53) u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u90 Z1424 90),Z5532,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2210 u44 44),Z6524,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3337,Z7312,Z3337,Z3337⟩⟩,⟨⟨Z667,(R (R (R Z4855 u53 53) u76 76) u117 117),Z667,Z667⟩,⟨(R u65 Z1704 65),(R Z5718 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6768,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3613,Z7513,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7723 u44 44),(R u65 Z32 65)⟩,⟨(R (R Z943 u23 23) u51 51),(R Z5031 u51 51),(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨Z1862,Z5976,Z1862,Z1862⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6879 u44 44),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z294,Z4383,Z294,Z294⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2042 56),(R Z6309 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7210,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z499,(R Z4702 u51 51),Z499,Z499⟩,⟨(R Z1496 u94 94),(R Z5557 u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2304,Z6584,Z2304,Z2304⟩,⟨Z3385,Z7400,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R Z4883 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z5741,Z1741,Z1741⟩,⟨Z2484,Z6794,Z2484,Z2484⟩,⟨Z3661,Z7549,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4013 u76 76) u107 107),(R Z7749 u28 28),(R u65 Z68 65)⟩,⟨(R u20 Z989 20),Z5216,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1899,Z6036,Z1899,Z1899⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6922 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4514,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z5455 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2080 u120 120),Z6376,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3191 62),(R Z7250 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4769 u76 76),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R Z1605 u127 127),Z5656,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2348,Z6664,Z2348,Z2348⟩,⟨Z3454,(R Z7448 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z754,Z4931,Z754,Z754⟩,⟨Z1762,(R (R Z5770 u53 53) u117 117),Z1762,Z1762⟩,⟨Z2504,Z6813,Z2504,Z2504⟩,⟨Z3712,(R Z7590 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4086 u107 107),(R Z7787 u44 44),(R u20 Z158 20)⟩,⟨(R Z1075 u117 117),(R (R Z5254 u53 53) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1936,Z6180,Z1936,Z1936⟩,⟨(R u57 Z2936 57),Z6987,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4573 u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),(R Z5483 u51 51),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2128 121),Z6452,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7275,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z631,(R Z4819 u76 76),Z631,Z631⟩,⟨Z1659,(R (R Z5689 u53 53) u117 117),Z1659,Z1659⟩,⟨(R u126 Z2388 126),Z6726,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,(R Z7483 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R Z806 u76 76),Z4971,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1818,(R (R Z5802 u51 51) u107 107),Z1818,Z1818⟩,⟨Z2587,Z6836,Z2587,Z2587⟩,⟨Z3762,Z7616,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,Z7697,(R u65 Z20 65)⟩,⟨(R u20 Z868 20),Z5015,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1850,(R Z5855 u51 51),Z1850,Z1850⟩,⟨(R Z2660 u119 119),Z6861,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨Z247,Z4338,Z7846,Z247⟩,⟨Z1115,(R (R (R Z5281 u53 53) u107 107) u117 117),Z1115,Z1115⟩,⟨Z1973,Z6252,Z1973,Z1973⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7185,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4658 u53 53) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1455,Z5536,Z1455,Z1455⟩,⟨Z2279,(R Z6544 u28 28),Z2279,Z2279⟩,⟨Z3352,(R Z7333 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z680,(R (R Z4863 u51 51) u76 76),Z680,Z680⟩,⟨Z1723,(R Z5723 u107 107),Z1723,Z1723⟩,⟨(R (R Z2452 u107 107) u127 127),Z6777,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3635,Z7520,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,Z7730,(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z5037 u51 51),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1866,(R Z5989 u28 28),Z1866,Z1866⟩,⟨Z2695,Z6904,Z2695,Z2695⟩⟩,⟨⟨Z298,Z4398,Z298,Z298⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5421,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u56 Z2050 56),Z6324,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7217 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4715 u53 53) u117 117),Z512,Z512⟩,⟨(R u62 Z1510 62),(R (R Z5562 u53 53) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2318 u61 61),Z6604,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3422,Z7409,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4890 u53 53) u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R Z5754 u107 107),Z1749,Z1749⟩,⟨Z2488,Z6798,Z2488,Z2488⟩,⟨Z3670,Z7559,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R Z4022 u76 76),(R Z7754 u28 28),Z88⟩,⟨Z1023,Z5225,Z1023,Z1023⟩,⟨(R Z1920 u117 117),Z6056,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2815 126),(R Z6942 u44 44),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4526,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1316 90),(R Z5459 u51 51),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2086 57),Z6404,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3195 126),(R Z7255 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z599,(R Z4774 u76 76),Z599,Z599⟩,⟨(R u96 Z1640 96),Z5665,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2358 62),Z6680,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3470,Z7459,Z3470,Z3470⟩⟩,⟨⟨Z773,Z4952,Z773,Z773⟩,⟨(R Z1787 u39 39),(R (R (R Z5779 u51 51) u53 53) u117 117),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 Z2515 57),Z6818,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3719,(R Z7594 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4107 u53 53) u117 117),Z7801,Z180⟩,⟨Z1080,Z5260,Z1080,Z1080⟩,⟨Z1948,(R Z6193 u28 28),Z1948,Z1948⟩,⟨(R u57 Z2945 57),(R Z6993 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4590 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1373,(R Z5489 u51 51),Z1373,Z1373⟩,⟨(R (R Z2159 u10 10) u44 44),Z6468,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨Z3319,Z7284,Z3319,Z3319⟩⟩,⟨⟨Z644,(R Z4839 u76 76),Z644,Z644⟩,⟨(R u1 Z1674 1),Z5696,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2394 126),Z6750,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3572,(R Z7491 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4975 u53 53) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1824,(R (R (R Z5812 u53 53) u107 107) u117 117),Z1824,Z1824⟩,⟨Z2598,(R Z6841 u28 28),Z2598,Z2598⟩,⟨Z3776,(R Z7627 u44 44),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R Z7645 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z5002,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R Z5823 u51 51),Z1834,Z1834⟩,⟨(R Z2608 u122 122),(R Z6846 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4213,(R Z7813 u44 44),(R (R Z192 u76 76) u84 84)⟩,⟨Z1099,Z5266,Z1099,Z1099⟩,⟨Z1954,Z6212,Z1954,Z1954⟩,⟨(R u121 Z2955 121),(R Z6998 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4602 u51 51) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1388,Z5497,Z1388,Z1388⟩,⟨Z2173,(R Z6496 u28 28),Z2173,Z2173⟩,⟨Z3324,Z7296,Z3324,Z3324⟩⟩,⟨⟨Z651,(R (R (R Z4845 u53 53) u76 76) u117 117),Z651,Z651⟩,⟨(R u65 Z1692 65),Z5709,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2407 63),Z6757,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3591,(R Z7497 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,Z7709,(R u65 Z25 65)⟩,⟨(R u90 Z899 90),(R Z5022 u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1855,Z5898,Z1855,Z1855⟩,⟨(R Z2665 u119 119),Z6867,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z271,(R Z4350 u51 51),Z271,Z271⟩,⟨(R Z1127 u94 94),Z5290,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2010 71),Z6273,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),(R Z7198 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4676 u51 51),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R Z1472 u61 61),Z5544,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6557 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3373,(R Z7357 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u74 Z696 74),(R (R (R Z4871 u51 51) u76 76) u107 107),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1734,Z5730,Z1734,Z1734⟩,⟨(R (R Z2475 u44 44) u64 64),Z6785,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3645,(R Z7529 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3990 u76 76),(R Z7739 u28 28),(R u1 Z45 1)⟩,⟨(R u20 Z974 20),Z5045,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1871,Z6008,Z1871,Z1871⟩,⟨(R (R Z2715 u84 84) u120 120),Z6911,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4414,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1250 57),Z5429,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2067,Z6340,Z2067,Z2067⟩,⟨(R Z3118 u122 122),(R Z7228 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z531,(R Z4740 u76 76),Z531,Z531⟩,⟨(R u63 Z1572 63),(R (R Z5573 u53 53) u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2336,Z6633,Z2336,Z2336⟩,⟨Z3434,Z7420,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z740 71),Z4923,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1754,Z5761,Z1754,Z1754⟩,⟨Z2497,Z6803,Z2497,Z2497⟩,⟨Z3690,(R Z7578 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4062,(R (R Z7763 u28 28) u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,(R Z5230 u51 51),Z1051,Z1051⟩,⟨Z1925,Z6076,Z1925,Z1925⟩,⟨(R u56 (R u55 Z2881 55) 56),(R Z6955 u44 44),(R u56 (R u55 Z2881 55) 56),(R u56 (R u55 Z2881 55) 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4554 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R Z5468 u51 51),Z1341,Z1341⟩,⟨(R u57 Z2097 57),Z6420,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3207 126),Z7266,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z618,(R (R (R Z4780 u53 53) u76 76) u117 117),Z618,Z618⟩,⟨(R u96 Z1651 96),(R Z5673 u107 107),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u62 Z2367 62),Z6717,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3501,Z7466,Z3501,Z3501⟩⟩,⟨⟨(R Z783 u32 32),Z4960,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1794,(R (R Z5791 u51 51) u107 107),Z1794,Z1794⟩,⟨(R u121 Z2547 121),Z6827,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,Z7607,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3833,(R Z7663 u44 44),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),Z5006,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1843 u44 44),(R (R Z5833 u53 53) u117 117),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2642,(R Z6852 u44 44),Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4240 u53 53) u117 117),Z7825,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5271,Z1103,Z1103⟩,⟨Z1962,Z6224,Z1962,Z1962⟩,⟨(R u121 Z2959 121),Z7017,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4614 u107 107),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1392,Z5525,Z1392,Z1392⟩,⟨(R Z2183 u122 122),Z6512,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3328,Z7305,Z3328,Z3328⟩⟩,⟨⟨Z656,(R Z4852 u76 76),Z656,Z656⟩,⟨(R u65 Z1700 65),(R (R Z5713 u53 53) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2423 u39 39),Z6762,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3602,(R Z7508 u44 44),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7714 u44 44),(R u65 Z29 65)⟩,⟨(R u90 Z910 90),(R Z5027 u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1859,Z5964,Z1859,Z1859⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6875,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨Z290,Z4378,Z290,Z290⟩,⟨(R u71 Z1163 71),Z5296,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z6300,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),Z7204,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,Z4688,Z493,Z493⟩,⟨Z1487,Z5549,Z1487,Z1487⟩,⟨(R Z2294 u76 76),Z6576,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3380,Z7367,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4878 u51 51) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1738,Z5736,Z1738,Z1738⟩,⟨(R (R Z2480 u44 44) u64 64),Z6790,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3653,Z7544,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4006 u76 76),(R (R Z7744 u28 28) u44 44),(R u65 Z65 65)⟩,⟨(R u20 Z982 20),Z5211,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1895 u39 39) u53 53),Z6020,(R (R Z1895 u39 39) u53 53),(R (R Z1895 u39 39) u53 53)⟩,⟨Z2772,Z6918,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z326 71),(R Z4494 u51 51),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5450 u53 53) u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2077 u120 120),(R Z6364 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3123 u122 122),Z7246,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4745 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u96 Z1582 96),Z5653,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2345,Z6653,Z2345,Z2345⟩,⟨Z3443,Z7442,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),(R Z4928 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1759,Z5766,Z1759,Z1759⟩,⟨Z2501,Z6810,Z2501,Z2501⟩,⟨Z3707,Z7586,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,Z4080,Z7777,Z141⟩,⟨(R Z1072 u117 117),(R Z5249 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1930,Z6092,Z1930,Z1930⟩,⟨(R u56 Z2894 56),Z6980,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z342 7),Z4564,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5477 u53 53) u107 107) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2117 121),(R Z6436 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u55 Z3231 55) 63),Z7270,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨Z625,(R (R (R Z4809 u53 53) u76 76) u117 117),Z625,Z625⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5680,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u126 Z2382 126),Z6723,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3512,(R Z7479 u44 44),Z3512,Z3512⟩⟩,⟨⟨Z799,Z4968,Z799,Z799⟩,⟨(R Z1815 u107 107),(R (R Z5797 u51 51) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2581,Z6833,Z2581,Z2581⟩,⟨Z3758,Z7613,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R (R Z7693 u28 28) u44 44),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5012 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,(R (R (R Z5843 u51 51) u53 53) u117 117),Z1847,Z1847⟩,⟨Z2649,Z6858,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4330,(R Z7838 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,(R Z5278 u107 107),Z1109,Z1109⟩,⟨Z1969,Z6244,Z1969,Z1969⟩,⟨(R u121 Z2963 121),Z7175,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4642,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1427 96),(R Z5533 u107 107),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2212 u44 44),Z6528,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3339,(R Z7322 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z675 u10 10),(R Z4857 u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1706,(R Z5719 u107 107),Z1706,Z1706⟩,⟨(R Z2449 u107 107),(R Z6769 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3620,Z7515,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,Z7725,(R u65 Z33 65)⟩,⟨Z958,(R (R Z5032 u53 53) u117 117),Z958,Z958⟩,⟨Z1863,Z5980,Z1863,Z1863⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6881,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z295,(R Z4386 u107 107),Z295,Z295⟩,⟨(R Z1177 u119 119),(R (R (R Z5303 u51 51) u53 53) u117 117),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u56 Z2044 56),(R Z6312 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3071,(R Z7211 u44 44),Z3071,Z3071⟩⟩,⟨⟨Z500,(R Z4704 u51 51),Z500,Z500⟩,⟨(R Z1497 u94 94),Z5559,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2310,(R Z6588 u44 44),Z2310,Z2310⟩,⟨Z3386,(R Z7401 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4884 u51 51) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R (R (R Z5743 u51 51) u53 53) u117 117),Z1743,Z1743⟩,⟨Z2485,Z6795,Z2485,Z2485⟩,⟨Z3663,Z7550,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4014 u76 76) u107 107),(R (R Z7750 u28 28) u44 44),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5218 u53 53) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1902,Z6044,Z1902,Z1902⟩,⟨(R u62 Z2789 62),Z6925,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4515,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),Z5456,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2081 u120 120),Z6380,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z3192 62),(R Z7252 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z4770 u76 76),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u96 Z1637 96),(R (R Z5659 u53 53) u117 117),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u62 Z2351 62),Z6668,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3456,(R (R Z7449 u28 28) u44 44),Z3456,Z3456⟩⟩,⟨⟨Z758,(R Z4932 u51 51),Z758,Z758⟩,⟨Z1763,Z5772,Z1763,Z1763⟩,⟨Z2505,(R Z6814 u44 44),Z2505,Z2505⟩,⟨Z3713,(R Z7591 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4090,Z7798,(R u20 Z160 20)⟩,⟨Z1076,Z5256,Z1076,Z1076⟩,⟨Z1937,Z6184,Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z6988 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4575 u53 53) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1366 u28 28),(R (R Z5484 u53 53) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2131 u107 107),(R Z6456 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7276,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z632,(R (R (R Z4822 u53 53) u76 76) u117 117),Z632,Z632⟩,⟨(R u1 Z1663 1),Z5691,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2390 126),(R Z6727 u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3525,(R Z7484 u44 44),Z3525,Z3525⟩⟩,⟨⟨Z811,Z4972,Z811,Z811⟩,⟨Z1819,(R (R (R Z5803 u53 53) u107 107) u117 117),Z1819,Z1819⟩,⟨Z2589,Z6837,Z2589,Z2589⟩,⟨Z3763,(R Z7623 u44 44),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7701 u44 44),(R u65 Z21 65)⟩,⟨(R u20 Z877 20),(R Z5016 u51 51),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1851,(R (R Z5858 u53 53) u117 117),Z1851,Z1851⟩,⟨(R Z2661 u119 119),Z6863,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨Z267,Z4340,(R Z7849 u44 44),Z267⟩,⟨Z1118,(R Z5283 u107 107),Z1118,Z1118⟩,⟨Z1974,(R Z6256 u28 28),Z1974,Z1974⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7186,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4659 u53 53) u117 117),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1461,(R Z5537 u51 51),Z1461,Z1461⟩,⟨Z2280,(R Z6548 u28 28),Z2280,Z2280⟩,⟨Z3353,(R Z7343 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u74 Z683 74),(R (R (R Z4864 u53 53) u76 76) u117 117),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1726,Z5725,Z1726,Z1726⟩,⟨(R (R Z2453 u107 107) u127 127),Z6779,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3637,(R Z7522 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3895 u76 76),(R Z7734 u28 28),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R (R Z5038 u53 53) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1867,(R Z5992 u28 28),Z1867,Z1867⟩,⟨Z2700,Z6905,Z2700,Z2700⟩⟩,⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),(R Z4402 u51 51),(R (R (R u7 Z317 7) u23 23) u39 39),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨(R u96 Z1210 96),(R Z5422 u107 107),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2052 u39 39),Z6328,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3105,Z7219,Z3105,Z3105⟩⟩,⟨⟨Z514,(R (R Z4716 u53 53) u117 117),Z514,Z514⟩,⟨(R u62 Z1520 62),Z5564,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2319 u61 61),Z6612,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3424,Z7412,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4894 u51 51) u53 53) u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R Z5755 u107 107),Z1750,Z1750⟩,⟨Z2489,Z6799,Z2489,Z2489⟩,⟨Z3671,(R Z7561 u44 44),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4026 u76 76),(R Z7757 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1044 u23 23),(R Z5226 u107 107),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1921 u117 117),Z6060,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2816 126),Z6948,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,(R Z4534 u51 51),Z334,Z334⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5460 u53 53) u117 117),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u57 Z2089 57),Z6408,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),Z7258,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z605,(R (R Z4775 u76 76) u107 107),Z605,Z605⟩,⟨(R u96 Z1641 96),Z5666,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u62 Z2360 62),(R Z6692 u44 44),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3471,Z7461,Z3471,Z3471⟩⟩,⟨⟨Z776,Z4955,Z776,Z776⟩,⟨(R (R Z1788 u39 39) u51 51),(R Z5781 u51 51),(R (R Z1788 u39 39) u51 51),(R (R Z1788 u39 39) u51 51)⟩,⟨(R u57 Z2516 57),Z6821,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3722,(R Z7595 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4108 u53 53) u117 117),(R Z7808 u44 44),(R (R Z188 u76 76) u84 84)⟩,⟨Z1082,Z5261,Z1082,Z1082⟩,⟨Z1949,(R Z6196 u28 28),Z1949,Z1949⟩,⟨(R u57 Z2946 57),(R Z6994 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4592 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,(R (R Z5490 u53 53) u117 117),Z1375,Z1375⟩,⟨(R (R Z2160 u10 10) u44 44),Z6472,(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨Z3320,Z7285,Z3320,Z3320⟩⟩,⟨⟨Z646,(R (R Z4840 u76 76) u107 107),Z646,Z646⟩,⟨(R u1 Z1675 1),(R (R (R Z5698 u51 51) u53 53) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2396,Z6751,Z2396,Z2396⟩,⟨Z3574,Z7492,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z825 1),Z4977,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,Z5817,Z1825,Z1825⟩,⟨Z2599,(R Z6842 u28 28),Z2599,Z2599⟩,⟨Z3778,(R Z7628 u44 44),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R (R Z7648 u28 28) u44 44),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z5003 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,(R (R Z5824 u53 53) u117 117),Z1837,Z1837⟩,⟨(R Z2610 u122 122),Z6848,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4215,Z7815,(R (R Z193 u76 76) u84 84)⟩,⟨Z1100,(R Z5268 u107 107),Z1100,Z1100⟩,⟨Z1957,Z6213,Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z6999 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z386,(R (R Z4604 u51 51) u107 107),Z386,Z386⟩,⟨Z1389,(R (R (R Z5499 u51 51) u53 53) u117 117),Z1389,Z1389⟩,⟨(R u74 Z2175 74),Z6500,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3325,Z7298,Z3325,Z3325⟩⟩,⟨⟨Z652,(R Z4847 u76 76),Z652,Z652⟩,⟨(R u65 Z1694 65),Z5710,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2411 63),Z6759,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3595,Z7498,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,Z7710,(R u65 Z26 65)⟩,⟨(R u90 Z907 90),(R Z5023 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1856,Z5918,Z1856,Z1856⟩,⟨Z2666,Z6869,Z2666,Z2666⟩⟩,⟨⟨Z287,(R (R Z4354 u53 53) u117 117),Z287,Z287⟩,⟨(R Z1128 u94 94),Z5292,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2012 71),Z6276,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7199,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4679 u53 53) u117 117),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R Z1473 u61 61),Z5545,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6560 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3375,(R (R Z7358 u28 28) u44 44),Z3375,Z3375⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1735,Z5732,Z1735,Z1735⟩,⟨(R (R Z2477 u44 44) u64 64),Z6786,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3647,Z7537,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3994 u76 76),(R Z7741 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z976 20),(R (R (R Z5047 u51 51) u53 53) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1876,Z6012,Z1876,Z1876⟩,⟨(R Z2716 u84 84),Z6912,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4478 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1251 57),Z5443,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2069,Z6352,Z2069,Z2069⟩,⟨(R Z3119 u122 122),(R Z7238 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4741 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1574 u23 23) u32 32),Z5575,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2339,Z6636,Z2339,Z2339⟩,⟨Z3437,Z7421,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z742 71),Z4925,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,Z5762,Z1755,Z1755⟩,⟨Z2498,Z6804,Z2498,Z2498⟩,⟨Z3691,Z7580,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,(R (R Z7764 u28 28) u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R (R Z5231 u53 53) u117 117),Z1054,Z1054⟩,⟨Z1926,Z6080,Z1926,Z1926⟩,⟨(R u56 (R u55 Z2884 55) 56),Z6957,(R u56 (R u55 Z2884 55) 56),(R u56 (R u55 Z2884 55) 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4556 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,(R (R Z5469 u53 53) u117 117),Z1355,Z1355⟩,⟨(R u57 Z2099 57),Z6424,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7267,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z620,(R Z4782 u76 76),Z620,Z620⟩,⟨(R u96 Z1652 96),(R Z5674 u107 107),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u62 Z2368 62),Z6719,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3503,Z7469,Z3503,Z3503⟩⟩,⟨⟨(R u96 Z787 96),(R Z4961 u51 51),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1797,(R (R (R Z5792 u53 53) u107 107) u117 117),Z1797,Z1797⟩,⟨(R u121 Z2548 121),(R Z6829 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3752,(R Z7608 u44 44),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R Z7688 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z5007 u51 51),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1844 u44 44),(R Z5838 u51 51),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2643,Z6854,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4246,(R Z7827 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5272 u51 51),Z1105,Z1105⟩,⟨Z1963,Z6228,Z1963,Z1963⟩,⟨(R u121 Z2960 121),Z7020,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4624,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1393,(R (R Z5528 u53 53) u117 117),Z1393,Z1393⟩,⟨Z2204,Z6516,Z2204,Z2204⟩,⟨Z3333,Z7308,Z3333,Z3333⟩⟩,⟨⟨Z660,(R Z4853 u76 76),Z660,Z660⟩,⟨(R u65 Z1701 65),Z5715,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2429,Z6765,Z2429,Z2429⟩,⟨Z3603,Z7510,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,Z7716,(R u65 Z30 65)⟩,⟨(R Z913 u84 84),Z5029,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1860,Z5968,Z1860,Z1860⟩,⟨(R u20 Z2681 20),Z6876,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z292,Z4380,Z292,Z292⟩,⟨(R u71 Z1167 71),(R Z5298 u51 51),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z6304,Z2030,Z2030⟩,⟨(R u121 Z3048 121),(R Z7205 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z496,(R (R (R Z4695 u51 51) u53 53) u117 117),Z496,Z496⟩,⟨Z1490,(R Z5553 u107 107),Z1490,Z1490⟩,⟨Z2295,Z6580,Z2295,Z2295⟩,⟨Z3382,Z7378,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4879 u53 53) u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,(R Z5738 u51 51),Z1739,Z1739⟩,⟨Z2481,Z6791,Z2481,Z2481⟩,⟨Z3656,Z7547,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4010 u76 76),(R Z7745 u28 28),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u20 Z983 20),Z5212,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1897 u39 39) u53 53),Z6021,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6920,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4498 u53 53) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5452,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2078,Z6368,Z2078,Z2078⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7248 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4747 u53 53) u76 76) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 Z1584 96),(R Z5654 u107 107),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2346,Z6656,Z2346,Z2346⟩,⟨Z3446,(R Z7445 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),Z4929,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1760,Z5768,Z1760,Z1760⟩,⟨Z2502,Z6811,Z2502,Z2502⟩,⟨Z3708,(R Z7588 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4081,(R Z7778 u44 44),(R u20 Z155 20)⟩,⟨(R Z1073 u117 117),Z5251,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1931,Z6172,Z1931,Z1931⟩,⟨(R u56 Z2897 56),(R Z6982 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z343 7),Z4568,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),(R Z5479 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),Z6440,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7273,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z628,(R Z4811 u76 76),Z628,Z628⟩,⟨(R u96 (R Z1656 u94 94) 96),(R (R Z5683 u53 53) u117 117),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u126 Z2384 126),Z6724,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,Z7480,Z3519,Z3519⟩⟩,⟨⟨(R u96 Z800 96),Z4969,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1816 u107 107),(R (R (R Z5798 u53 53) u107 107) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2582,Z6834,Z2582,Z2582⟩,⟨Z3759,(R Z7614 u44 44),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7694 u28 28),(R u1 Z18 1)⟩,⟨Z859,Z5013,Z859,Z859⟩,⟨Z1848,(R (R Z5848 u53 53) u117 117),Z1848,Z1848⟩,⟨Z2655,(R Z6859 u44 44),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4332,(R Z7843 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R Z5279 u107 107),Z1112,Z1112⟩,⟨Z1971,Z6245,Z1971,Z1971⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7178 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4652,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5534,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R Z2213 u44 44),(R Z6536 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3341,Z7324,Z3341,Z3341⟩⟩,⟨⟨(R Z678 u10 10),(R Z4861 u76 76),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1712,(R (R Z5720 u51 51) u107 107),Z1712,Z1712⟩,⟨(R (R Z2450 u107 107) u127 127),Z6771,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3632,Z7516,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R Z7727 u44 44),(R u65 Z34 65)⟩,⟨Z961,Z5034,Z961,Z961⟩,⟨Z1864,Z5984,Z1864,Z1864⟩,⟨(R u20 Z2686 20),Z6901,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z296,Z4390,Z296,Z296⟩,⟨Z1182,(R Z5305 u51 51),Z1182,Z1182⟩,⟨Z2045,Z6316,Z2045,Z2045⟩,⟨(R (R Z3092 u44 44) u64 64),Z7213,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z503,(R (R Z4713 u53 53) u117 117),Z503,Z503⟩,⟨(R Z1498 u94 94),Z5560,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2313,Z6592,Z2313,Z2313⟩,⟨Z3388,(R Z7407 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4885 u53 53) u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z5745 u51 51),Z1744,Z1744⟩,⟨Z2486,(R Z6796 u28 28),Z2486,Z2486⟩,⟨Z3665,(R Z7557 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4018 u76 76),(R Z7751 u28 28),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R u20 Z995 20) u28 28),Z5220,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1908,Z6048,Z1908,Z1908⟩,⟨(R u62 Z2790 62),Z6926,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4518 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),Z5457,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2082 u120 120),Z6384,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3193 62),(R (R Z7253 u28 28) u44 44),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4772 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u96 Z1638 96),Z5661,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u62 Z2354 62),(R Z6676 u44 44),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3458,(R Z7450 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z762,(R (R Z4933 u53 53) u117 117),Z762,Z762⟩,⟨Z1764,(R (R Z5775 u53 53) u117 117),Z1764,Z1764⟩,⟨Z2506,Z6815,Z2506,Z2506⟩,⟨Z3715,(R Z7592 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4102 u51 51),(R Z7799 u44 44),(R u20 Z161 20)⟩,⟨Z1077,Z5258,Z1077,Z1077⟩,⟨Z1939,Z6188,Z1939,Z1939⟩,⟨(R u57 Z2940 57),Z6990,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4576 u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,Z5486,Z1369,Z1369⟩,⟨Z2136,Z6460,Z2136,Z2136⟩,⟨Z3317,Z7278,Z3317,Z3317⟩⟩,⟨⟨Z635,(R Z4824 u76 76),Z635,Z635⟩,⟨(R u1 Z1666 1),(R Z5693 u51 51),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),Z6728,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3528,Z7489,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z814 1),Z4973,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,(R Z5805 u107 107),Z1821,Z1821⟩,⟨Z2590,(R Z6839 u28 28),Z2590,Z2590⟩,⟨Z3764,Z7624,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,Z7705,(R u65 Z22 65)⟩,⟨(R Z889 u26 26),(R (R Z5017 u53 53) u117 117),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1852,(R (R (R Z5864 u51 51) u53 53) u117 117),Z1852,Z1852⟩,⟨(R Z2662 u119 119),Z6864,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z268,Z4342,Z268,Z268⟩,⟨(R Z1123 u94 94),Z5285,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,Z6260,Z1975,Z1975⟩,⟨Z3018,Z7189,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4660 u53 53) u117 117),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1464,(R (R Z5538 u53 53) u117 117),Z1464,Z1464⟩,⟨Z2282,(R Z6549 u28 28),Z2282,Z2282⟩,⟨Z3355,Z7351,Z3355,Z3355⟩⟩,⟨⟨(R u74 Z685 74),(R Z4866 u76 76),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1729,Z5726,Z1729,Z1729⟩,⟨Z2454,Z6780,Z2454,Z2454⟩,⟨Z3641,(R Z7524 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3939 u107 107),(R Z7736 u28 28),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),Z5040,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1868,Z5996,Z1868,Z1868⟩,⟨Z2706,Z6906,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4405 u53 53) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1222 96),Z5423,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2057,Z6329,Z2057,Z2057⟩,⟨Z3114,(R Z7223 u44 44),Z3114,Z3114⟩⟩,⟨⟨Z515,(R Z4734 u76 76),Z515,Z515⟩,⟨(R (R Z1521 u26 26) u32 32),Z5566,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2326,Z6617,Z2326,Z2326⟩,⟨Z3425,(R Z7413 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4896 u51 51) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,(R (R Z5756 u51 51) u107 107),Z1751,Z1751⟩,⟨Z2491,Z6800,Z2491,Z2491⟩,⟨Z3672,(R Z7562 u44 44),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4030 u51 51) u76 76),(R (R Z7759 u28 28) u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1046 u23 23) u53 53),Z5227,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R Z1922 u117 117),(R Z6064 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2818 126),(R Z6949 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4539 u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5462,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u57 Z2091 57),(R Z6409 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3198 126),Z7262,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z606,(R Z4777 u76 76),Z606,Z606⟩,⟨(R u96 Z1642 96),(R (R Z5668 u53 53) u117 117),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u62 Z2362 62),(R Z6696 u44 44),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3472,Z7463,Z3472,Z3472⟩⟩,⟨⟨(R Z779 u32 32),Z4956,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1790 u39 39) u51 51),(R (R Z5784 u53 53) u117 117),(R (R Z1790 u39 39) u51 51),(R (R Z1790 u39 39) u51 51)⟩,⟨(R u121 Z2535 121),Z6822,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3733,Z7597,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4207,Z7809,(R Z189 u76 76)⟩,⟨Z1086,Z5262,Z1086,Z1086⟩,⟨Z1950,Z6200,Z1950,Z1950⟩,⟨(R u57 Z2947 57),(R Z6995 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4594 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1378,Z5492,Z1378,Z1378⟩,⟨(R (R Z2162 u10 10) u44 44),Z6476,(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨Z3321,(R Z7287 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z647,(R Z4842 u76 76),Z647,Z647⟩,⟨(R u1 Z1677 1),(R Z5700 u51 51),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2401,Z6753,Z2401,Z2401⟩,⟨Z3575,Z7493,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z827 1),Z4996,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1828,(R Z5818 u51 51),Z1828,Z1828⟩,⟨Z2602,(R Z6843 u28 28),Z2602,Z2602⟩,⟨Z3780,Z7630,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R Z7650 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5004,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1839 u44 44),Z5826,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2611 u122 122),Z6849,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z194,(R Z4218 u107 107),Z7818,Z194⟩,⟨Z1101,Z5269,Z1101,Z1101⟩,⟨Z1960,Z6216,Z1960,Z1960⟩,⟨(R u121 Z2957 121),Z7011,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R (R (R Z4606 u53 53) u107 107) u117 117),Z387,Z387⟩,⟨Z1390,(R (R Z5504 u53 53) u117 117),Z1390,Z1390⟩,⟨(R u74 Z2177 74),Z6504,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3326,Z7302,Z3326,Z3326⟩⟩,⟨⟨Z654,(R Z4849 u76 76),Z654,Z654⟩,⟨(R u65 Z1695 65),Z5711,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2413 63),(R Z6760 u44 44),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3596,Z7499,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,Z7712,(R u65 Z27 65)⟩,⟨(R u90 Z908 90),(R (R Z5024 u51 51) u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1857,Z5942,Z1857,Z1857⟩,⟨(R u56 Z2677 56),(R Z6870 u44 44),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z288,(R (R Z4356 u53 53) u117 117),Z288,Z288⟩,⟨(R u71 Z1158 71),(R Z5293 u51 51),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z6284,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7200,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4680 u53 53) u117 117),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1484,(R Z5546 u51 51),Z1484,Z1484⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6564 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3376,(R Z7359 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z705,(R (R Z4874 u76 76) u107 107),Z705,Z705⟩,⟨Z1736,(R Z5733 u51 51),Z1736,Z1736⟩,⟨(R Z2478 u64 64),Z6788,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3649,Z7539,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4002 u76 76),(R Z7742 u28 28),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u20 Z977 20),(R (R Z5052 u53 53) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1893 u39 39),(R Z6016 u44 44),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6913 u44 44),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4484,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5444,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2071,Z6356,Z2071,Z2071⟩,⟨(R Z3120 u122 122),Z7240,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4743 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u96 Z1580 96),(R (R (R Z5577 u51 51) u53 53) u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2342,Z6641,Z2342,Z2342⟩,⟨Z3439,(R Z7434 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z745 71),Z4926,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,(R Z5763 u51 51),Z1757,Z1757⟩,⟨Z2499,Z6807,Z2499,Z2499⟩,⟨Z3692,Z7581,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R Z7766 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,Z5233,Z1060,Z1060⟩,⟨Z1927,Z6084,Z1927,Z1927⟩,⟨(R u56 (R u55 Z2888 55) 56),(R Z6961 u28 28),(R u56 (R u55 Z2888 55) 56),(R u56 (R u55 Z2888 55) 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4558,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z5471,Z1358,Z1358⟩,⟨(R u57 Z2100 57),Z6428,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u63 (R u55 Z3228 55) 63),(R Z7268 u44 44),(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨Z621,(R Z4802 u76 76),Z621,Z621⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u126 Z2377 126),Z6720,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,(R Z7470 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4962 u53 53) u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1813 u107 107),(R Z5794 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2556 u117 117),Z6831,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3753,Z7609,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7689 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R Z5008 u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1845,(R (R Z5839 u53 53) u117 117),Z1845,Z1845⟩,⟨Z2647,Z6856,Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4322,(R Z7828 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R (R Z5273 u53 53) u117 117),Z1106,Z1106⟩,⟨Z1965,Z6236,Z1965,Z1965⟩,⟨(R u121 Z2961 121),(R Z7032 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4633 u53 53) u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5530,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2207,Z6521,Z2207,Z2207⟩,⟨Z3335,Z7309,Z3335,Z3335⟩⟩,⟨⟨Z666,(R (R Z4854 u51 51) u76 76),Z666,Z666⟩,⟨(R u65 Z1703 65),(R Z5717 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2431,Z6766,Z2431,Z2431⟩,⟨Z3610,(R Z7512 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,Z7721,(R u65 Z31 65)⟩,⟨Z917,Z5030,Z917,Z917⟩,⟨Z1861,Z5972,Z1861,Z1861⟩,⟨(R u56 Z2683 56),(R Z6878 u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z293,Z4382,Z293,Z293⟩,⟨(R u71 Z1169 71),(R (R Z5299 u53 53) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z6308,Z2041,Z2041⟩,⟨(R u121 Z3059 121),Z7207,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z497,(R (R (R Z4696 u51 51) u53 53) u117 117),Z497,Z497⟩,⟨(R Z1495 u94 94),(R (R (R Z5555 u53 53) u107 107) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2299,Z6581,Z2299,Z2299⟩,⟨Z3384,Z7398,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),(R Z4881 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R (R Z5739 u53 53) u117 117),Z1740,Z1740⟩,⟨Z2482,Z6793,Z2482,Z2482⟩,⟨Z3658,(R Z7548 u44 44),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4012 u76 76),(R Z7746 u28 28),(R u65 Z67 65)⟩,⟨(R u20 Z986 20),Z5215,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1898,Z6024,Z1898,Z1898⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6921,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4500 u53 53) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),Z5454,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2079 u120 120),Z6372,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7249 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z551,(R Z4749 u76 76),Z551,Z551⟩,⟨(R u96 Z1585 96),Z5655,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2347,Z6661,Z2347,Z2347⟩,⟨Z3452,(R Z7446 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),Z4930,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1761,(R Z5769 u51 51),Z1761,Z1761⟩,⟨Z2503,Z6812,Z2503,Z2503⟩,⟨Z3710,(R Z7589 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4083,Z7780,(R u20 Z157 20)⟩,⟨(R Z1074 u117 117),Z5252,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1935,Z6176,Z1935,Z1935⟩,⟨(R (R u56 Z2904 56) u64 64),Z6985,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4570 u51 51),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),Z5482,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2126 121),Z6444,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),(R Z7274 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z629,(R Z4816 u76 76),Z629,Z629⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5685,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u126 Z2386 126),Z6725,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3522,Z7481,Z3522,Z3522⟩⟩,⟨⟨(R u96 Z804 96),(R Z4970 u107 107),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1817 u107 107),(R Z5800 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2586,(R Z6835 u44 44),Z2586,Z2586⟩,⟨Z3760,Z7615,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z7695 u28 28),(R u65 Z19 65)⟩,⟨Z864,Z5014,Z864,Z864⟩,⟨Z1849,(R (R (R Z5853 u51 51) u53 53) u117 117),Z1849,Z1849⟩,⟨Z2659,Z6860,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4334 u107 107),(R Z7844 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5280 u51 51) u107 107),Z1114,Z1114⟩,⟨Z1972,Z6248,Z1972,Z1972⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7179,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4654 u51 51),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z5535,Z1447,Z1447⟩,⟨(R Z2214 u44 44),(R Z6541 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3351,Z7332,Z3351,Z3351⟩⟩,⟨⟨(R u74 Z679 74),(R Z4862 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1720,(R (R (R Z5721 u53 53) u107 107) u117 117),Z1720,Z1720⟩,⟨(R Z2451 u127 127),Z6772,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3633,(R Z7518 u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3883,(R Z7728 u44 44),Z35⟩,⟨(R Z964 u84 84),Z5036,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1865,Z5988,Z1865,Z1865⟩,⟨Z2694,Z6903,Z2694,Z2694⟩⟩,⟨⟨Z297,Z4394,Z297,Z297⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5308 u53 53) u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u56 Z2047 56),Z6320,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7216,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z509,(R (R Z4714 u53 53) u117 117),Z509,Z509⟩,⟨(R u62 Z1509 62),(R Z5561 u51 51),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2316 u61 61),Z6596,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3390,Z7408,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4889 u51 51) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R (R Z5748 u53 53) u117 117),Z1746,Z1746⟩,⟨Z2487,Z6797,Z2487,Z2487⟩,⟨Z3666,Z7558,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4020 u76 76),(R Z7752 u28 28),(R u65 Z71 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5224,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1919,Z6052,Z1919,Z1919⟩,⟨(R u62 Z2792 62),(R Z6936 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4524,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),Z5458,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z6392,Z2083,Z2083⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7254 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4773 u76 76),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u96 Z1639 96),(R Z5663 u107 107),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u62 Z2356 62),Z6677,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3469,(R Z7451 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z771,Z4935,Z771,Z771⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,⟨Z2507,Z6816,Z2507,Z2507⟩,⟨Z3716,(R (R Z7593 u28 28) u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4106 u53 53) u117 117),Z7800,Z163⟩,⟨Z1079,(R Z5259 u107 107),Z1079,Z1079⟩,⟨Z1942,Z6192,Z1942,Z1942⟩,⟨(R u57 Z2941 57),(R Z6992 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4582,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,Z5488,Z1372,Z1372⟩,⟨(R Z2157 u44 44),Z6464,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3318,(R Z7283 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z641,(R Z4838 u76 76),Z641,Z641⟩,⟨(R u1 Z1672 1),(R (R Z5694 u53 53) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),Z6729,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3531,Z7490,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R Z4974 u51 51),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R (R (R (R Z5807 u51 51) u53 53) u107 107) u117 117),Z1822,Z1822⟩,⟨Z2593,(R Z6840 u28 28),Z2593,Z2593⟩,⟨Z3775,Z7625,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7707,(R u65 Z23 65)⟩,⟨(R u90 Z895 90),Z5019,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1853,Z5878,Z1853,Z1853⟩,⟨Z2663,(R Z6865 u44 44),Z2663,Z2663⟩⟩,⟨⟨Z269,Z4344,Z269,Z269⟩,⟨(R Z1124 u94 94),(R Z5287 u51 51),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,Z6264,Z1976,Z1976⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7192 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4665,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1469 u61 61),Z5540,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2285,(R Z6552 u28 28),Z2285,Z2285⟩,⟨Z3359,(R Z7353 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u74 Z689 74),(R (R Z4868 u76 76) u107 107),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1731,(R Z5727 u51 51),Z1731,Z1731⟩,⟨Z2456,Z6782,Z2456,Z2456⟩,⟨Z3642,(R Z7526 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3974 u76 76),(R (R Z7737 u28 28) u44 44),(R u1 Z41 1)⟩,⟨(R u20 Z971 20),(R Z5042 u51 51),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1869,Z6000,Z1869,Z1869⟩,⟨(R Z2713 u120 120),(R Z6907 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4406 u53 53) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5426 u51 51),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2058,Z6332,Z2058,Z2058⟩,⟨Z3116,Z7225,Z3116,Z3116⟩⟩,⟨⟨Z518,(R Z4736 u76 76),Z518,Z518⟩,⟨Z1553,(R (R Z5568 u53 53) u117 117),Z1553,Z1553⟩,⟨Z2332,Z6620,Z2332,Z2332⟩,⟨Z3427,Z7418,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4899 u53 53) u76 76) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,(R (R (R Z5757 u53 53) u107 107) u117 117),Z1752,Z1752⟩,⟨Z2493,Z6801,Z2493,Z2493⟩,⟨Z3675,Z7564,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4034 u53 53) u76 76) u117 117),(R Z7760 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1047 u23 23) u53 53),Z5228,(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨(R Z1923 u117 117),Z6068,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6951,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4540 u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5464 u107 107),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u57 Z2093 57),(R Z6412 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3201 126),Z7263,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z609,(R Z4778 u76 76),Z609,Z609⟩,⟨(R u96 Z1649 96),Z5670,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u62 Z2364 62),Z6714,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3495,(R Z7464 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z780,Z4958,Z780,Z780⟩,⟨(R (R Z1791 u39 39) u51 51),(R Z5789 u107 107),(R (R Z1791 u39 39) u51 51),(R (R Z1791 u39 39) u51 51)⟩,⟨(R u121 Z2541 121),(R Z6825 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,Z7603,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4209,Z7810,(R Z190 u84 84)⟩,⟨Z1088,(R Z5263 u51 51),Z1088,Z1088⟩,⟨Z1951,Z6204,Z1951,Z1951⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6996 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4595 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1379,(R Z5494 u51 51),Z1379,Z1379⟩,⟨(R u74 Z2166 74),Z6484,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3322,(R Z7288 u44 44),Z3322,Z3322⟩⟩,⟨⟨Z649,(R Z4843 u76 76),Z649,Z649⟩,⟨(R u1 Z1678 1),(R (R Z5703 u53 53) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2402,(R Z6754 u28 28),Z2402,Z2402⟩,⟨Z3579,Z7494,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4998 u53 53) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1830,(R (R Z5819 u53 53) u117 117),Z1830,Z1830⟩,⟨Z2605,(R (R Z6844 u28 28) u44 44),Z2605,Z2605⟩,⟨Z3782,(R Z7639 u44 44),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38613 ok38613)
