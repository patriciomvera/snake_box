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
private def s21422 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 102265050841116) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 1130500273559961622) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 999907981276201030) (lf 112713566560397) (lf 112713566560397)) (lf 210014640521278)) (node (node (lf 352267) (lf 119858310889516) (lf 352267) (lf 352267)) (node (lf 1499315) (lf 1130531061228175402) (lf 1499315) (lf 1499315)) (lf 6510272537) (lf 3342667)) (node (node (lf 1269907) (lf 954873077937373256) (lf 1269907) (lf 1269907)) (node (lf 12819308721) (lf 7231862342004387381256) (lf 12819308721) (lf 12819308721)) (lf 12986944728738600452128) (lf 918834388870463542)) (node (node (lf 1302559) (lf 1117015860944044118) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 8560081966206000955414) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7315497005) (lf 12482723864))) (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (node (lf 1342104577746755594) (lf 138001058578458) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 14966972619) (lf 3178761)) (node (node (lf 6346382602072256233604) (lf 9150485880549023481910) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544503578662) (lf 1130511271360757822) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 51133398212635) (lf 3375461)) (node (node (lf 30238650343447) (lf 15436677192) (lf 30238650343447) (lf 30238650343447)) (node (lf 4765294659) (lf 891813890416492552) (lf 4765294659) (lf 4765294659)) (lf 15369789635) (lf 14227767303)) (node (node (lf 14966579351) (lf 9150612004428334268512) (lf 14966579351) (lf 14966579351)) (node (lf 57729259970569) (lf 8560009910810986151962) (lf 57729259970569) (lf 57729259970569)) (lf 2023651) (lf 1008922871206674456))) (node (node (node (lf 1122437) (lf 125354795368476) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 1130517866417356832) (lf 26941055082509) (lf 26941055082509)) (lf 1008921229322190992) (lf 3277079)) (node (node (lf 1695879) (lf 123157516910646) (lf 1695879) (lf 1695879)) (node (lf 1515703) (lf 1130517869235929162) (lf 1515703) (lf 1515703)) (lf 6241869853) (lf 3539321)) (node (node (lf 1269787) (lf 1035947774753587276) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 7453160222693544607756) (lf 1613893) (lf 1613893)) (lf 1062975421309026468) (lf 1117015861950873696)) (node (node (lf 1335331) (lf 1130493675550572552) (lf 1335331) (lf 1335331)) (node (lf 936859236700815496) (lf 828759099197227040) (lf 936859236700815496) (lf 936859236700815496)) (lf 8121147447) (lf 126458870366232))) (node (node (node (lf 1368199) (lf 9150485875051465343020) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 138001058676774) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12544308438262509879364) (lf 3424567)) (node (node (lf 9731940489) (lf 9150539925943575281722) (lf 9731940489) (lf 9731940489)) (node (lf 1126004372998078618) (lf 6493929528659879837704) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1826911) (lf 109960223064088)) (node (node (lf 6862900449933387776138) (lf 9150566961834990714964) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311429) (lf 7674737324360576057356) (lf 125907840311429) (lf 125907840311429)) (lf 991337) (lf 837764092583575576)) (node (node (lf 6778298403) (lf 1130494775330652172) (lf 6778298403) (lf 6778298403)) (node (lf 981897982089117834) (lf 8560081975002093977638) (lf 981897982089117834) (lf 981897982089117834)) (lf 2056411) (lf 94568469331996)))) (node (node (node (node (lf 548875) (lf 7822338307344378200092) (lf 548875) (lf 548875)) (node (lf 3288653833) (lf 1130512368188047382) (lf 3288653833) (lf 3288653833)) (node (lf 130306155323533) (lf 1044949475108126800) (lf 130306155323533) (lf 130306155323533)) (lf 3162371)) (node (node (lf 1400971) (lf 1035953270164324396) (lf 1400971) (lf 1400971)) (node (lf 12550856883) (lf 1130512369932877872) (lf 12550856883) (lf 12550856883)) (lf 6510256201) (lf 3211601)) (node (node (lf 14161207443) (lf 981894675970048072) (lf 14161207443) (lf 14161207443)) (node (lf 17248542897) (lf 828753600028393480) (lf 17248542897) (lf 17248542897)) (lf 123710025113761) (lf 1026920779927552054)) (node (node (lf 4228112411) (lf 1884246) (lf 4228112411) (lf 4228112411)) (node (lf 57729259987013) (lf 1044936278686892054) (lf 57729259987013) (lf 57729259987013)) (lf 130307430383788) (lf 1008916274136809496))) (node (node (node (lf 1597579) (lf 1026906483659030556) (lf 1597579) (lf 1597579)) (node (lf 102816082649251) (lf 1130517866014703642) (lf 102816082649251) (lf 102816082649251)) (lf 6510223437) (lf 3244301)) (node (node (lf 7527046286980775231620) (lf 1035940076695683126) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091735) (lf 1130517868430622782) (lf 105015777091735) (lf 105015777091735)) (lf 12765570287955625000986) (lf 3506533)) (node (node (lf 84023517438318590189256710) (lf 8043735291414593568844) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5570650179) (lf 7674728314962298044424) (lf 5570650179) (lf 5570650179)) (lf 1876069) (lf 123154362794070)) (node (node (lf 53328528793629) (lf 1117019166726881380) (lf 53328528793629) (lf 53328528793629)) (node (lf 7047028745) (lf 6494019610548032061466) (lf 7047028745) (lf 7047028745)) (lf 2056403) (lf 1117009263874179096))) (node (node (node (lf 11074117765) (lf 6863008545114027376684) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 1130494776941264932) (lf 97318390292645) (lf 97318390292645)) (lf 5839167571) (lf 3178785)) (node (node (lf 7600842271574581133446) (lf 15436529718) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1531963) (lf 999913474338046032) (lf 1531963) (lf 1531963)) (lf 6241820749) (lf 3391869)) (node (node (lf 50031738740763) (lf 123158993305676) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926681079912863791333380) (lf 6272586616372495335436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1108013067185963206) (lf 1884299)) (node (node (lf 6644129827) (lf 138001058430984) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 8560181050895361425440) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 15301640216))) (node (node (node (lf 4899086345) (lf 9150503889449974857772) (lf 4899086345) (lf 4899086345)) (node (lf 11745452199) (lf 1130514568285077542) (lf 11745452199) (lf 11745452199)) (lf 5839151175) (lf 3506491)) (node (node (lf 10805715081) (lf 8412697184591615311930) (lf 10805715081) (lf 10805715081)) (node (lf 4094124061) (lf 8191029983444245594120) (lf 4094124061) (lf 4094124061)) (lf 6376087639) (lf 119856096296984)) (node (node (lf 8043618172539877081226) (lf 9150593983432754987092) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8412670172895966150788) (lf 828747003898052630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136904835915977) (lf 94563771711512)) (node (node (lf 15369281699) (lf 1130507969470382092) (lf 15369281699) (lf 15369281699)) (node (lf 59928820162635) (lf 7674737338654227218470) (lf 59928820162635) (lf 59928820162635)) (lf 761917) (lf 7822239228152575868956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035940074950852636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 1130525562327777302) (lf 7046832165) (lf 7046832165)) (node (lf 8707800064226900869260) (lf 8560181070686570725444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3227907)) (node (node (lf 42334217805837) (lf 136350985551916) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 1130525564072607792) (lf 12550824083) (lf 12550824083)) (lf 5704851481) (lf 3490133)) (node (node (lf 1745043) (lf 1117002666804428872) (lf 1745043) (lf 1745043)) (node (lf 17248493729) (lf 6494019600652427411464) (lf 17248493729) (lf 17248493729)) (lf 1013431976714698912) (lf 126456320548922)) (node (node (lf 10805829787) (lf 123159932829786) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 8560172038198548529174) (lf 44535120453641) (lf 44535120453641)) (lf 958547) (lf 954875276826345496))) (node (node (node (lf 7158066364012550996100) (lf 8412697168098940895260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 1130496975696117792) (lf 837764100167843978) (lf 837764100167843978)) (lf 123709085573321) (lf 3244303)) (node (node (lf 1302673) (lf 1008906378532274230) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 1130525565414785092) (lf 105015642742935) (lf 105015642742935)) (lf 9224371956933029675162) (lf 3482023)) (node (node (lf 86871553228934) (lf 116561923440716) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161584323) (lf 8191246156226359771144) (lf 14161584323) (lf 14161584323)) (lf 130307766132963) (lf 1138774)) (node (node (lf 87046200935750735069642768) (lf 137998776573974) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128107132035271) (lf 8191246166121964421146) (lf 128107132035271) (lf 128107132035271)) (lf 1728691) (lf 15435743256))) (node (node (node (lf 13221798021) (lf 837764094462738476) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 1130507971080994852) (lf 130303739125925) (lf 130303739125925)) (lf 5839151123) (lf 3227943)) (node (node (lf 3288473613) (lf 9150485882748046737466) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 6124949611188743929864) (lf 34638576050203) (lf 34638576050203)) (lf 14832853205) (lf 3506557)) (node (node (lf 85232590957989897477251082) (lf 9150611993433217990732) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289283) (lf 8560027917512914272268) (lf 117111747289283) (lf 117111747289283)) (lf 1108013067185733798) (lf 774704900767711256)) (node (node (lf 15235063971) (lf 1130514566271811592) (lf 15235063971) (lf 15235063971)) (node (lf 1486237360156401674) (lf 8560054952304818077732) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 2039929) (lf 6715389547731715719196))) (node (node (node (lf 900799099506311300) (lf 1035944474071171116) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 1130500274902138922) (lf 1450033) (lf 1450033)) (lf 52232641372183) (lf 3547567)) (node (node (lf 14027071633) (lf 123157785346106) (lf 14027071633) (lf 14027071633)) (node (lf 4228341791) (lf 6125039683181291503624) (lf 4228341791) (lf 4228341791)) (lf 123160269373598) (lf 1105944)) (node (node (lf 51129237069837) (lf 136353669906516) (lf 51129237069837) (lf 51129237069837)) (node (lf 1468220762355195910) (lf 8560009908611962896406) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 136355080093896) (lf 918834384642424856)) (node (node (lf 15369281669) (lf 1130517865075179532) (lf 15369281669) (lf 15369281669)) (node (lf 51132727140365) (lf 1044936280431722544) (lf 51132727140365) (lf 51132727140365)) (lf 2056413) (lf 100066027552796)))) (node (node (node (node (lf 1335429) (lf 8043735265026314502172) (lf 1335429) (lf 1335429)) (node (lf 1333122667527831560) (lf 1130494776270176282) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 14027448523) (lf 8560226107782356140102) (lf 14027448523) (lf 14027448523)) (lf 3449251)) (node (node (lf 95118293082253) (lf 102266795671606) (lf 95118293082253) (lf 95118293082253)) (node (lf 12349489316) (lf 138002266783818) (lf 12349489316) (lf 12349489316)) (lf 8120967193) (lf 3490139)) (node (node (lf 1745029) (lf 9150593976835685220424) (lf 1745029) (lf 1745029)) (node (lf 140750240546976) (lf 7305703361494888349704) (lf 140750240546976) (lf 140750240546976)) (lf 1153045214430625952) (lf 109960223178824)) (node (node (lf 10671579287) (lf 15436824666) (lf 10671579287) (lf 10671579287)) (node (lf 5436416069) (lf 7674755344256643710998) (lf 5436416069) (lf 5436416069)) (lf 811059) (lf 126457528025112))) (node (node (node (lf 4630585349) (lf 1035951070067294236) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 1130511269347491872) (lf 26941055131661) (lf 26941055131661)) (lf 123709085524113) (lf 3358995)) (node (node (lf 1433739) (lf 1035947773277192246) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925142) (lf 999907976779907142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810525) (lf 3408249)) (node (node (lf 18143619768329) (lf 1026932871938097228) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235342531) (lf 5682272791614206427148) (lf 15235342531) (lf 15235342531)) (lf 130307497435301) (lf 14630871130)) (node (node (lf 10805813393) (lf 1130480481410842632) (lf 10805813393) (lf 10805813393)) (node (lf 114912455598217) (lf 8560226083593100328986) (lf 114912455598217) (lf 114912455598217)) (lf 958549) (lf 126458467663896))) (node (node (node (lf 319495) (lf 102266124582956) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 1130517866685792292) (lf 792728653582860428) (lf 792728653582860428)) (lf 14698569923) (lf 3391789)) (node (node (lf 5435957257) (lf 9150503897146556252218) (lf 5435957257) (lf 5435957257)) (node (lf 11584825526706189451290) (lf 7305541231908302716936) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15101305037) (lf 3408255)) (node (node (lf 102814874558611) (lf 14227783764) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840344261) (lf 882806691430170636) (lf 125907840344261) (lf 125907840344261)) (lf 7047258185) (lf 85767678558232)) (node (node (lf 12013887651) (lf 1130531058946473992) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 1044936279626416164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1153058410315186360) (lf 8043555121041219354652))) (node (node (node (lf 109960827576452) (lf 126455380623404) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318457409680) (lf 1130512369530224682) (lf 97318457409680) (lf 97318457409680)) (lf 8120885333) (lf 3227975)) (node (node (lf 1812127763) (lf 136351925076026) (lf 1812127763) (lf 1812127763)) (node (lf 12819325087) (lf 6125057697579801018376) (lf 12819325087) (lf 12819325087)) (lf 1843297) (lf 918820095219302428)) (node (node (lf 10537361549) (lf 1117012562409111638) (lf 10537361549) (lf 10537361549)) (node (lf 927851487757353094) (lf 7305658333195195957270) (lf 927851487757353094) (lf 927851487757353094)) (lf 893005) (lf 1116992771199516696)) (node (node (lf 127005875298467) (lf 1130491477466808342) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114897932) (lf 909834889216999492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140754267504860) (lf 837755298369716252))))) (node (node (node (node (node (lf 548869) (lf 9150422815860589019164) (lf 548869) (lf 548869)) (node (lf 3288653861) (lf 138001058545686) (lf 3288653861) (lf 3288653861)) (node (lf 121510062301381) (lf 936859785516154954) (lf 121510062301381) (lf 121510062301381)) (lf 17249018081)) (node (node (lf 614411) (lf 1035951071141036076) (lf 614411) (lf 614411)) (node (lf 1532083) (lf 138001058758704) (lf 1532083) (lf 1532083)) (lf 8120885321) (lf 3375437)) (node (node (lf 1466515) (lf 8265096218100487585864) (lf 1466515) (lf 1466515)) (node (lf 12819308705) (lf 7305649318299359805448) (lf 12819308705) (lf 12819308705)) (lf 123710025212113) (lf 954863185889493046)) (node (node (lf 2214846491) (lf 126459138834518) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 891813891356016662) (lf 1646665) (lf 1646665)) (lf 15906676941) (lf 1116994970222805016))) (node (node (node (lf 1597575) (lf 9150539909450900865052) (lf 1597575) (lf 1597575)) (node (lf 1342104577679573002) (lf 1130507970409906202) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 14966972615) (lf 3227913)) (node (node (lf 7526974222789667537028) (lf 7822338321638029361206) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578646) (lf 1130512370872401982) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 52232909840411) (lf 3391845)) (node (node (lf 47830836387863) (lf 1117019164847833160) (lf 47830836387863) (lf 47830836387863)) (node (lf 5033730115) (lf 936849886690279432) (lf 5033730115) (lf 5033730115)) (lf 15369789603) (lf 14227767307)) (node (node (lf 14966841503) (lf 15436873824) (lf 14966841503) (lf 14966841503)) (node (lf 7047094345) (lf 6272631660065350516762) (lf 7047094345) (lf 7047094345)) (lf 2023635) (lf 1026937269984591896))) (node (node (node (lf 11074084997) (lf 9150611967044938924060) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 999887086058979360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1008921229322158224) (lf 3195163)) (node (node (lf 1433759) (lf 9150593966940080570422) (lf 1433759) (lf 1433759)) (node (lf 16711622839) (lf 999910175803162698) (lf 16711622839) (lf 16711622839)) (lf 6510321749) (lf 3187075)) (node (node (lf 32437539397651) (lf 119860458373196) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042054213) (lf 7674521151578461880332) (lf 55531042054213) (lf 55531042054213)) (lf 128108608643239) (lf 126459139154020)) (node (node (lf 2885984291) (lf 1130494775062216712) (lf 2885984291) (lf 2885984291)) (node (lf 8560226109437932765320) (lf 891813892027105312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 974935) (lf 15033171992))) (node (node (node (lf 1630343) (lf 7822338316140471222316) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 1130507971215212582) (lf 11879702699) (lf 11879702699)) (lf 14295916741) (lf 3522871)) (node (node (lf 10805715085) (lf 1008908577555529786) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998013082) (lf 828744803935240200) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 53332690034775) (lf 109960491499544)) (node (node (lf 8043492070650799079562) (lf 8412724220483030745172) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182341) (lf 8560181039900245147660) (lf 125908377182341) (lf 125908377182341)) (lf 860233) (lf 900814488306286616)) (node (node (lf 6778363941) (lf 1130496974353940492) (lf 6778363941) (lf 6778363941)) (node (lf 1679437) (lf 891813892429758502) (lf 1679437) (lf 1679437)) (lf 2056379) (lf 9150359765465805717532)))) (node (node (node (node (lf 286739) (lf 8043699236229295472668) (lf 286739) (lf 286739)) (node (lf 7046832167) (lf 1130514567211335702) (lf 7046832167) (lf 7046832167)) (node (lf 130305886822541) (lf 1044957171689521246) (lf 130305886822541) (lf 130305886822541)) (lf 3187075)) (node (node (lf 1663115) (lf 125355869110316) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 1130514568956166192) (lf 12282388643) (lf 12282388643)) (lf 8120967253) (lf 3244369)) (node (node (lf 14161240211) (lf 1008916274136924232) (lf 14161240211) (lf 14161240211)) (node (lf 17248542881) (lf 7231871349203642138632) (lf 17248542881) (lf 17248542881)) (lf 123709890896033) (lf 12214919222)) (node (node (lf 6375596059) (lf 16643981398) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 8560145016600784257046) (lf 40136939708425) (lf 40136939708425)) (lf 860241) (lf 1026930672914726936))) (node (node (node (lf 1335443) (lf 126454306881564) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 1130525562596212762) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 12396644407632368042000) (lf 3260685)) (node (node (lf 1215988393138274310) (lf 954863182332723254) (lf 1215988393138274310) (lf 1215988393138274310)) (node (lf 101717107859607) (lf 1130525565012131902) (lf 101717107859607) (lf 101717107859607)) (lf 122610245066955) (lf 3285391)) (node (node (lf 84023517546408279848181766) (lf 8265096220299510841420) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6644392003) (lf 8191237149027105013768) (lf 6644392003) (lf 6644392003)) (lf 107598678076773038304280644) (lf 15436144726)) (node (node (lf 53328528777241) (lf 136354743648356) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912455614661) (lf 828755800259641370) (lf 114912455614661) (lf 114912455614661)) (lf 2056371) (lf 119852807929880))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1130496975964553252) (lf 97318390292621) (lf 97318390292621)) (lf 6107603027) (lf 3211553)) (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (node (lf 34638710399003) (lf 1130525566220091472) (lf 34638710399003) (lf 34638710399003)) (lf 6241820701) (lf 3416479)) (node (node (lf 50031738707987) (lf 9150593979034708475980) (lf 50031738707987) (lf 50031738707987)) (node (lf 112713432342723) (lf 6493947545257412608012) (lf 112713432342723) (lf 112713432342723)) (lf 1108013067185963174) (lf 136354878021752)) (node (node (lf 11208532131) (lf 1130507969201946632) (lf 11208532131) (lf 11208532131)) (node (lf 50032947060803) (lf 6494001601647080685604) (lf 50032947060803) (lf 50032947060803)) (lf 16712130743) (lf 1117018059967332376))) (node (node (node (lf 4899151881) (lf 954857684774584364) (lf 4899151881) (lf 4899151881)) (node (lf 12819226795) (lf 1130517866820010022) (lf 12819226795) (lf 12819226795)) (lf 6376054855) (lf 3522875)) (node (node (lf 11879456905) (lf 1035947773545627706) (lf 11879456905) (lf 11879456905)) (node (lf 4094009373) (lf 8559964864919107715080) (lf 4094009373) (lf 4094009373)) (lf 123710025195727) (lf 123154362794008)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 7674539171474529533974) (lf 1630279) (lf 1630279)) (lf 136904835899593) (lf 1008900880973791256)) (node (node (lf 11611185285) (lf 1130511268005314572) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 8560081977201117233194) (lf 44535388921869) (lf 44535388921869)) (lf 1711431637323710524) (lf 8043600157037493141532)))) (node (node (node (node (lf 1106053) (lf 112160655638556) (lf 1106053) (lf 1106053)) (node (lf 7046733833) (lf 1130531059885998102) (lf 7046733833) (lf 7046733833)) (node (lf 8707854109071898132620) (lf 8560226106682844512324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3252619)) (node (node (lf 80999653353768227677749252) (lf 837769592020877366) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515699) (lf 1130531061630828592) (lf 1515699) (lf 1515699)) (lf 8120868889) (lf 3408215)) (node (node (lf 1286277) (lf 119860189937736) (lf 1286277) (lf 1286277)) (node (lf 17248428193) (lf 7674611221371986198536) (lf 17248428193) (lf 17248428193)) (lf 1153045214564941984) (lf 12482723847)) (node (node (lf 10805829783) (lf 9150593986731289870426) (lf 10805829783) (lf 10805829783)) (node (lf 7047028807) (lf 7674737329858134196246) (lf 7047028807) (lf 7047028807)) (lf 974947) (lf 112155958018072))) (node (node (node (lf 1089541) (lf 119857237147676) (lf 1089541) (lf 1089541)) (node (lf 837765199679471754) (lf 1130500274231050272) (lf 837765199679471754) (lf 837765199679471754)) (lf 123709085556937) (lf 3260687)) (node (node (lf 1433745) (lf 126456051712054) (lf 1433745) (lf 1433745)) (node (lf 135801968320663) (lf 1130514570432561222) (lf 135801968320663) (lf 135801968320663)) (lf 9224371956933029609626) (lf 3359091)) (node (node (lf 100065692762246) (lf 9150539935839179931724) (lf 100065692762246) (lf 100065692762246)) (node (lf 15235326147) (lf 8560181037701221892104) (lf 15235326147) (lf 15235326147)) (lf 130307766132933) (lf 136348502523990)) (node (node (lf 10625756950164884619280) (lf 137999716098084) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114912455614601) (lf 8560181047596826542106) (lf 114912455614601) (lf 114912455614601)) (lf 1126035161941164210) (lf 704536))) (node (node (node (lf 1105927) (lf 8043618180232095678508) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 1130511269615927332) (lf 97318390243469) (lf 97318390243469)) (lf 14698586323) (lf 3457321)) (node (node (lf 5435957261) (lf 8043699252721969889338) (lf 5435957261) (lf 5435957261)) (node (lf 32439015923739) (lf 6272523563778688778248) (lf 32439015923739) (lf 32439015923739)) (lf 14832853197) (lf 3539325)) (node (node (lf 85232590957989897410068490) (lf 136353133035596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 828753600296828940) (lf 125907840311491) (lf 125907840311491)) (lf 1108012517094375590) (lf 837755296490422296)) (node (node (lf 11476983971) (lf 1130517864806744072) (lf 11476983971) (lf 11476983971)) (node (lf 1486237360089219082) (lf 828759099465662500) (lf 1486237360089219082) (lf 1486237360089219082)) (lf 1693419988264583272) (lf 7527046286976412385308))) (node (node (node (lf 900799099506311300) (lf 116559775957036) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 401453) (lf 138001058709546) (lf 401453) (lf 401453)) (lf 103367511432038389123694614) (lf 3178821)) (node (node (lf 14027202705) (lf 125356808634426) (lf 14027202705) (lf 14027202705)) (node (lf 1432179320012849182) (lf 6493974564656153624584) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 1008928926708908190) (lf 1138712)) (node (node (lf 10478164998020038606860) (lf 1026940568519524438) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1468220762288046086) (lf 828752501456273430) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 136355080077512) (lf 954863182198259736)) (node (node (lf 1026915284114751620) (lf 999876090942701580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458639373) (lf 7305793455477668479024) (lf 51132458639373) (lf 51132458639373)) (lf 2105581) (lf 9150404801462079504412)))) (node (node (node (node (lf 1597573) (lf 8265096193911231774748) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 765696606900404250) (lf 1400875) (lf 1400875)) (lf 14027448519) (lf 3482023)) (node (node (lf 112711552868493) (lf 9150422830154240180278) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 138002669437008) (lf 1499191) (lf 1499191)) (lf 8120770585) (lf 3318163)) (node (node (lf 116558702723204) (lf 1035953272043372616) (lf 116558702723204) (lf 116558702723204)) (node (lf 140750240481440) (lf 7674638242969750470664) (lf 140750240481440) (lf 140750240481440)) (lf 6778806339) (lf 1008916276754251848)) (node (node (lf 12819095707) (lf 136354072559706) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874309) (lf 8191291199919214952470) (lf 57729796874309) (lf 57729796874309)) (lf 679987) (lf 13690830872))) (node (node (node (lf 2483134469) (lf 123155772080156) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416811) (lf 1130512368859136032) (lf 59926672416811) (lf 59926672416811)) (lf 1008921229322191048) (lf 3424531)) (node (node (lf 1695883) (lf 119858981978166) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 1130525565549002822) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510321755) (lf 3424633)) (node (node (lf 2214797335) (lf 126457528107084) (lf 2214797335) (lf 2214797335)) (node (lf 14161633475) (lf 6051207673089068548108) (lf 14161633475) (lf 14161633475)) (lf 1062977070778040516) (lf 1117012562409111559)) (node (node (lf 15100813469) (lf 1130485978969063432) (lf 15100813469) (lf 15100813469)) (node (lf 128106595131529) (lf 6125057710773940551712) (lf 128106595131529) (lf 128106595131529)) (lf 2023543) (lf 14630469656))) (node (node (node (lf 581639) (lf 9150422824656682041388) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 1130525563267301412) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14698569875) (lf 3457325)) (node (node (lf 3288604689) (lf 954865381355978810) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276715) (lf 7674476113383164837896) (lf 105015911276715) (lf 105015911276715)) (lf 15101304989) (lf 3441023)) (node (node (lf 120409073885339) (lf 1117009263874195540) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377215173) (lf 909828289194442764) (lf 125908377215173) (lf 125908377215173)) (lf 860261) (lf 1008892084880637976)) (node (node (lf 15235113123) (lf 1130485979237498892) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 7305793448880598712356) (lf 927853687049044106) (lf 927853687049044106)) (lf 140754200477880) (lf 8264916049926136627228))) (node (node (node (lf 1138699) (lf 11543429164) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 1130514568553513002) (lf 3959873587) (lf 3959873587)) (lf 5839167513) (lf 3260743)) (node (node (lf 3422740499) (lf 918844280918343752) (lf 3422740499) (lf 3422740499)) (node (lf 12819292335) (lf 6272631650169745866760) (lf 12819292335) (lf 12819292335)) (lf 6510338129) (lf 10470121500)) (node (node (lf 10805813389) (lf 1026943867054456918) (lf 10805813389) (lf 10805813389)) (node (lf 8486430125394151096454) (lf 8560036930209727168534) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 892973) (lf 954865381221548056)) (node (node (lf 819750800901554310) (lf 1130493676490096662) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082885) (lf 936856486981271620) (lf 114912724082885) (lf 114912724082885)) (lf 974943) (lf 8043618171436002656284))))) (node (node (node (node (node (lf 548871) (lf 109961632350236) (lf 548871) (lf 548871)) (node (lf 2617548809) (lf 1130507970141470742) (lf 2617548809) (lf 2617548809)) (node (lf 130306155323589) (lf 1044946176573243466) (lf 130306155323589) (lf 130306155323589)) (lf 2105593)) (node (node (lf 1155211) (lf 123156845821996) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 1130507971886301232) (lf 1466531) (lf 1466531)) (lf 5839069209) (lf 3490125)) (node (node (lf 1728659) (lf 116561655005256) (lf 1728659) (lf 1728659)) (node (lf 17248542905) (lf 8560027915313891016712) (lf 17248542905) (lf 17248542905)) (lf 123710025212065) (lf 981884780365135879)) (node (node (lf 2214846487) (lf 15301640278) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 936849887629803542) (lf 44535120453701) (lf 44535120453701)) (lf 15906676909) (lf 954873077803057176))) (node (node (node (lf 1204363) (lf 981870486714236956) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 1130511268944838682) (lf 102816082665643) (lf 102816082665643)) (lf 1712209) (lf 3178765)) (node (node (lf 7527046280383705464964) (lf 8043699250522946633782) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503480342) (lf 1130514569895690302) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 50033349713947) (lf 3424613)) (node (node (lf 47832447000599) (lf 136352864600136) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033746499) (lf 1044936277747367944) (lf 5033746499) (lf 5033746499)) (lf 15504007363) (lf 119855827861590)) (node (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5436416009) (lf 6493992588950267789338) (lf 5436416009) (lf 5436416009)) (lf 2023603) (lf 126458064961560))) (node (node (node (lf 13221568645) (lf 15436316700) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238057828838834188) (lf 1130525562998865952) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1008921229187940496) (lf 3277083)) (node (node (lf 1695903) (lf 1035953270835413046) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 1130525565817438282) (lf 16711622839) (lf 16711622839)) (lf 6510321741) (lf 3219847)) (node (node (lf 50029725442067) (lf 9150566957436944203852) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042086981) (lf 8559964867118130970636) (lf 55531042086981) (lf 55531042086981)) (lf 128108608413863) (lf 15301959780)) (node (node (lf 2886000675) (lf 1130496974085505032) (lf 2886000675) (lf 2886000675)) (node (lf 1044945627757707400) (lf 936849888300892192) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 974903) (lf 1117015860944044056))) (node (node (node (lf 4899020805) (lf 8043699245025388494892) (lf 4899020805) (lf 4899020805)) (node (lf 11879702695) (lf 1130511269750145062) (lf 11879702695) (lf 11879702695)) (lf 14832804037) (lf 3359035)) (node (node (lf 11879456909) (lf 12482953274) (lf 11879456909) (lf 11879456909)) (node (lf 1126002723126591642) (lf 7305586267904576503816) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 6510338139) (lf 116557561364504)) (node (node (lf 8043618172539944263818) (lf 1035951073825390676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7822338331541218279556) (lf 8191291194421656813580) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136904835916005) (lf 918828887084204056)) (node (node (lf 11611185315) (lf 1130500272888872972) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 1044936279760633894) (lf 44535388921925) (lf 44535388921925)) (lf 893021) (lf 6863008536317934354460)))) (node (node (node (node (lf 548883) (lf 8265060165114212745244) (lf 548883) (lf 548883)) (node (lf 7046750217) (lf 936831193717538838) (lf 7046750217) (lf 7046750217)) (node (lf 8707854109071898132676) (lf 7674737355146901635140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3195139)) (node (node (lf 1155085) (lf 9150611975841031946284) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 1130517867491098672) (lf 12282388627) (lf 12282388627)) (lf 6510256153) (lf 3375445)) (node (node (lf 1286291) (lf 1026930672914841672) (lf 1286291) (lf 1286291)) (node (lf 12416589985) (lf 7305658325498614562824) (lf 12416589985) (lf 12416589985)) (lf 141302345375905) (lf 12214951990)) (node (node (lf 4228112407) (lf 8412724223781565628506) (lf 4228112407) (lf 4228112407)) (node (lf 5436416071) (lf 7453367393773962166294) (lf 5436416071) (lf 5436416071)) (lf 663601) (lf 13422362648))) (node (node (node (lf 1597587) (lf 10469687324) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 1130493677161185312) (lf 783720904639398026) (lf 783720904639398026)) (lf 114912858317001) (lf 3162383)) (node (node (lf 1187979) (lf 116560447045686) (lf 1187979) (lf 1187979)) (node (lf 105015642841255) (lf 1130531062570352702) (lf 105015642841255) (lf 105015642841255)) (lf 120410684874907) (lf 3441009)) (node (node (lf 84023517546408279781031942) (lf 8412670172889455689804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13356277955) (lf 8560172030501967134728) (lf 13356277955) (lf 13356277955)) (lf 107598678076773038304280612) (lf 15436177494)) (node (node (lf 53328528777233) (lf 16644882552) (lf 53328528777233) (lf 53328528777233)) (node (lf 128106595147973) (lf 828759098794573850) (lf 128106595147973) (lf 128106595147973)) (lf 1859795) (lf 123151745466392))) (node (node (node (lf 1351813) (lf 7527109346167288709164) (lf 1351813) (lf 1351813)) (node (lf 130304007577771) (lf 1130500274499485732) (lf 130304007577771) (lf 130304007577771)) (lf 6107619411) (lf 3244321)) (node (node (lf 1140957193) (lf 7527172404258653405242) (lf 1140957193) (lf 1140957193)) (node (lf 33539064422427) (lf 5903588682303826657288) (lf 33539064422427) (lf 33539064422427)) (lf 6241755165) (lf 3441021)) (node (node (lf 85231410240267290920763402) (lf 1035953272311808076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111478853827) (lf 828747003226963980) (lf 117111478853827) (lf 117111478853827)) (lf 1044962122311188646) (lf 16644104312)) (node (node (lf 11476967587) (lf 1130511267736879112) (lf 11476967587) (lf 11476967587)) (node (lf 12175256454401242972170) (lf 828753601907441700) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 16577781943) (lf 1884184))) (node (node (node (lf 79791760533807327459983364) (lf 8043735273822407524396) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226791) (lf 1130525563401519142) (lf 12819226791) (lf 12819226791)) (lf 6376054807) (lf 3277119)) (node (node (lf 14026940553) (lf 119859250413626) (lf 14026940553) (lf 14026940553)) (node (lf 1564735) (lf 8191047997842755108872) (lf 1564735) (lf 1564735)) (lf 123710025195679) (lf 123154631229464)) (node (node (lf 18143888236557) (lf 9150611997831264501844) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027664485213765386246) (lf 8559982887014198624278) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 136355080093924) (lf 11543085080)) (node (node (lf 15369347237) (lf 1130512367516958732) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 1044936280029069354) (lf 42336231399437) (lf 42336231399437)) (lf 2105595) (lf 8264961085922410414108)))) (node (node (node (node (lf 1138821) (lf 9150503880653881835548) (lf 1138821) (lf 1138821)) (node (lf 7046832137) (lf 1130491477735243802) (lf 7046832137) (lf 7046832137)) (node (lf 8707854107422429315212) (lf 7674755370644922777670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3285391)) (node (node (lf 81000833945388945089052676) (lf 8043618185729653817398) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466533) (lf 138001461477438) (lf 1466533) (lf 1466533)) (lf 8120967241) (lf 3359067)) (node (node (lf 14295474309) (lf 9150566955237920948296) (lf 14295474309) (lf 14295474309)) (node (lf 104465954111648) (lf 828759097586614280) (lf 104465954111648) (lf 104465954111648)) (lf 9445746397716005126304) (lf 12483354682)) (node (node (lf 12819112095) (lf 125358956118106) (lf 12819112095) (lf 12819112095)) (node (lf 4899528713) (lf 8191246163922941165590) (lf 4899528713) (lf 4899528713)) (lf 974899) (lf 1008918473160097816))) (node (node (node (lf 872488965) (lf 9150566931048665137180) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 138001058627616) (lf 1417261) (lf 1417261)) (lf 114912724066449) (lf 3293455)) (node (node (lf 1695889) (lf 12214517814) (lf 1695889) (lf 1695889)) (node (lf 7010591510958326464662) (lf 936857581996605510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9224362949183415074970) (lf 3252619)) (node (node (lf 100066162565254) (lf 981896874993303628) (lf 100066162565254) (lf 100066162565254)) (node (lf 13624729795) (lf 8191291192222633558024) (lf 13624729795) (lf 13624729795)) (lf 130307766132901) (lf 1008926172627337306)) (node (node (lf 10805829789) (lf 138001460928574) (lf 10805829789) (lf 10805829789)) (node (lf 128106595147913) (lf 7674755346455666966554) (lf 128106595147913) (lf 128106595147913)) (lf 991349) (lf 136347495612440))) (node (node (node (lf 73735) (lf 8412553061706957799468) (lf 73735) (lf 73735)) (node (lf 130304007577765) (lf 1130512369127571492) (lf 130304007577765) (lf 130304007577765)) (lf 14295916739) (lf 3195179)) (node (node (lf 2214731785) (lf 1035940076964118586) (lf 2214731785) (lf 2214731785)) (node (lf 11584834534455804051498) (lf 6493884492663606050824) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14832853149) (lf 3359103)) (node (node (lf 102815008792731) (lf 1008922871206690900) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377182403) (lf 8560054939110678544396) (lf 125908377182403) (lf 125908377182403)) (lf 1908841) (lf 918820090991050776)) (node (node (lf 12013854883) (lf 999873891919446024) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 8560081973902582349860) (lf 120410416455883) (lf 120410416455883)) (lf 141303956185273) (lf 7822194192156302082076))) (node (node (node (lf 109960357789828) (lf 9150539918246993887276) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702701) (lf 1130507971483648042) (lf 11879702701) (lf 11879702701)) (lf 6510272597) (lf 3162439)) (node (node (lf 7674638256168252833928) (lf 9150611983537613340730) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819325111) (lf 828750301493461000) (lf 12819325111) (lf 12819325111)) (lf 123160269275294) (lf 136348502523928)) (node (node (lf 10805813403) (lf 126458467663958) (lf 10805813403) (lf 10805813403)) (node (lf 127007083520195) (lf 8560027923010472411158) (lf 127007083520195) (lf 127007083520195)) (lf 1941613) (lf 100061329932312)) (node (node (lf 1368103) (lf 1130525561656688652) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 7674737344151785357360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2105565) (lf 7527109337371195686940)))) (node (node (node (node (lf 1138823) (lf 8412670146501176623132) (lf 1138823) (lf 1138823)) (node (lf 10994520700901422022666) (lf 1130496975293464602) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 14966989007) (lf 3547567)) (node (node (lf 112711552835717) (lf 7527172402059630149686) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 138003608961118) (lf 34638307581975) (lf 34638307581975)) (lf 1794139) (lf 3408225)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (node (lf 140749837828256) (lf 8560081958509419560968) (lf 140749837828256) (lf 140749837828256)) (lf 6778806307) (lf 981896878281670732)) (node (node (lf 14966579355) (lf 1035953273653985376) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 8560226081394077073430) (lf 44535120437257) (lf 44535120437257)) (lf 13651122103079349665842) (lf 1117004865827602456))) (node (node (node (lf 4630618117) (lf 9150593952646429409308) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1130514567882424352) (lf 24741897609229) (lf 24741897609229)) (lf 8265082710607389065360) (lf 3162391)) (node (node (lf 1302663) (lf 9150566945342316298294) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651826838) (lf 1130531063107223622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6241869909) (lf 3449251)) (node (node (lf 1677910025) (lf 1117004865827684428) (lf 1677910025) (lf 1677910025)) (node (lf 15235375299) (lf 828744804203675660) (lf 15235375299) (lf 15235375299)) (lf 1062977070778040484) (lf 15033491552)) (node (node (lf 15100813457) (lf 1130488177992351752) (lf 15100813457) (lf 15100813457)) (node (lf 128107132035209) (lf 6493992592248802672672) (lf 128107132035209) (lf 128107132035209)) (lf 991351) (lf 1117012562409111576))) (node (node (node (lf 1122439) (lf 8412616112101741101100) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907596) (lf 1130496976098770982) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1744981) (lf 3359031)) (node (node (lf 5436088337) (lf 8265096210403906191418) (lf 5436088337) (lf 5436088337)) (node (lf 105015911211163) (lf 6051207670890045292552) (lf 105015911211163) (lf 105015911211163)) (lf 14832804045) (lf 94567060045835)) (node (node (lf 120409073901723) (lf 8412697198885266473044) (lf 120409073901723) (lf 120409073901723)) (node (lf 125907571875973) (lf 936849886958714892) (lf 125907571875973) (lf 125907571875973)) (lf 8121032805) (lf 10469212184)) (node (node (lf 8338730055520019054755) (lf 1130491476795719692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982156300426) (lf 7674737337554715590692) (lf 981897982156300426) (lf 981897982156300426)) (lf 136905708339384) (lf 8412490002516081475612))) (node (node (node (lf 106507) (lf 1116987273641639980) (lf 106507) (lf 106507)) (node (lf 3959840803) (lf 1130517867088445482) (lf 3959840803) (lf 3959840803)) (lf 6510272585) (lf 3195211)) (node (node (lf 10109185075051814371347) (lf 8043699260418551283784) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12819292319) (lf 6493992579054663139336) (lf 12819292319) (lf 12819292319)) (lf 53332689952801) (lf 94567060389932)) (node (node (lf 14832345229) (lf 126458870366294) (lf 14832345229) (lf 14832345229)) (node (lf 1035937878814244998) (lf 828759098526138390) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7315693645) (lf 102260353220632)) (node (node (lf 1035923583015338118) (lf 1130494776001740822) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 1044942878038360132) (lf 114912724082829) (lf 114912724082829)) (lf 974911) (lf 8412553052910864777244))))) (node (node (node (node (node (lf 155659) (lf 9150485866255372320796) (lf 155659) (lf 155659)) (node (lf 7046750245) (lf 1130511268676403222) (lf 7046750245) (lf 7046750245)) (node (lf 114912724033677) (lf 999913478834339920) (lf 114912724033677) (lf 114912724033677)) (lf 2105569)) (node (node (lf 1269899) (lf 9150593961442522431532) (lf 1269899) (lf 1269899)) (node (lf 1466515) (lf 1130511270421233712) (lf 1466515) (lf 1466515)) (lf 8120885273) (lf 3178833)) (node (node (lf 10403111059) (lf 9150539933640156676168) (lf 10403111059) (lf 10403111059)) (node (lf 12819243169) (lf 6494001586253917896712) (lf 12819243169) (lf 12819243169)) (lf 141302345490641) (lf 981884783653765174)) (node (node (lf 2080595991) (lf 1117018059967332438) (lf 2080595991) (lf 2080595991)) (node (lf 4899528773) (lf 999900282413105174) (lf 4899528773) (lf 4899528773)) (lf 15906480301) (lf 109956934729752))) (node (node (node (lf 1335435) (lf 1008892084881113116) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 936833392740794394) (lf 102815948431523) (lf 102815948431523)) (lf 5436448841) (lf 3195149)) (node (node (lf 7527046286980976582794) (lf 8265060179407863906358) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015777091751) (lf 936853183950094398) (lf 105015777091751) (lf 105015777091751)) (lf 12765570287955625001034) (lf 3457381)) (node (node (lf 84022336846697872777953286) (lf 954875276960628812) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6644359235) (lf 7305793433487435923464) (lf 6644359235) (lf 6644359235)) (lf 15504007331) (lf 119856096297046)) (node (node (lf 1318945) (lf 15436906596) (lf 1318945) (lf 1318945)) (node (lf 57729796874249) (lf 828753601236353050) (lf 57729796874249) (lf 57729796874249)) (lf 2056419) (lf 14227767320))) (node (node (node (lf 1155205) (lf 136349911810076) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307602444) (lf 1130531060557086752) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1728595) (lf 3490077)) (node (node (lf 1695919) (lf 9150611981338590085174) (lf 1695919) (lf 1695919)) (node (lf 2039993) (lf 1130531063375659082) (lf 2039993) (lf 2039993)) (lf 6510321693) (lf 3375485)) (node (node (lf 50031738724379) (lf 1035951073288519756) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926090784102505085681668) (lf 6051225687487578062860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 127008828350631) (lf 1117018061242564708)) (node (node (lf 3422904355) (lf 1130500272620437512) (lf 3422904355) (lf 3422904355)) (node (lf 1044949476249731208) (lf 1044936279357980704) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7986667575) (lf 126459138834456))) (node (node (node (lf 1677860873) (lf 112161729380396) (lf 1677860873) (lf 1677860873)) (node (lf 12819243183) (lf 1130512369261789222) (lf 12819243183) (lf 12819243183)) (lf 120960574963908) (lf 3391803)) (node (node (lf 14026940557) (lf 1116994970223034426) (lf 14026940557) (lf 14026940557)) (node (lf 4094124077) (lf 7674521149379438624776) (lf 4094124077) (lf 4094124077)) (lf 6510338135) (lf 9060401176)) (node (node (lf 8043618171440365453450) (lf 123159530176596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8412634141899923931268) (lf 8560226075896518934540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108608659657) (lf 954857684640038936)) (node (node (lf 125905692565667) (lf 138001058463756) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132727140427) (lf 7305793449980110340134) (lf 51132727140427) (lf 51132727140427)) (lf 892989) (lf 7527091322972686172188)))) (node (node (node (node (lf 548899) (lf 8412634117704157593628) (lf 548899) (lf 548899)) (node (lf 3288637449) (lf 1130517865746268182) (lf 3288637449) (lf 3288637449)) (node (lf 8117504253868195217548) (lf 8191246189211708604484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3219847)) (node (node (lf 42333143932933) (lf 15436447788) (lf 42333143932933) (lf 42333143932933)) (node (lf 12550824099) (lf 999895882152001584) (lf 12550824099) (lf 12550824099)) (lf 8120868937) (lf 3391829)) (node (node (lf 14295474323) (lf 13422477384) (lf 14295474323) (lf 14295474323)) (node (lf 17248493745) (lf 8560036922513145774088) (lf 17248493745) (lf 17248493745)) (lf 1153045214564942032) (lf 918836587893719098)) (node (node (lf 6375596055) (lf 1035951074228043866) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874311) (lf 7674728322658879438870) (lf 57729796874311) (lf 57729796874311)) (lf 1657384043480219696) (lf 1117002666804314136))) (node (node (node (lf 1597603) (lf 1116978477548617756) (lf 1597603) (lf 1597603)) (node (lf 837765199746654346) (lf 1130494776672829472) (lf 837765199746654346) (lf 837765199746654346)) (lf 123709085573325) (lf 3211535)) (node (node (lf 1187975) (lf 9150539923744552026166) (lf 1187975) (lf 1187975)) (node (lf 100617327796375) (lf 1130512371275055172) (lf 100617327796375) (lf 100617327796375)) (lf 9224371956933029675210) (lf 3457393)) (node (node (lf 819742003734659206) (lf 1035944476218654796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624713411) (lf 7674737322161552801800) (lf 13624713411) (lf 13624713411)) (lf 107598678076773038304034852) (lf 1106006)) (node (node (lf 10625473221738958618640) (lf 137998105485324) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 110514274869385) (lf 7674737332057157451802) (lf 110514274869385) (lf 110514274869385)) (lf 1859763) (lf 125351037157400))) (node (node (node (lf 1613957) (lf 7822257251347178405932) (lf 1613957) (lf 1613957)) (node (lf 95119232770189) (lf 138001058660388) (lf 95119232770189) (lf 95119232770189)) (lf 5839151171) (lf 3277089)) (node (node (lf 2214731789) (lf 109963645616186) (lf 2214731789) (lf 2214731789)) (node (lf 34638576115739) (lf 6051162634893771505672) (lf 34638576115739) (lf 34638576115739)) (lf 15101305051) (lf 3473789)) (node (node (lf 85232590831888008332066826) (lf 125358016593996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907571876035) (lf 8560009903114404757516) (lf 125907571876035) (lf 125907571876035)) (lf 9076843046387410583718) (lf 16644137080)) (node (node (lf 12013838499) (lf 1130512367248523272) (lf 12013838499) (lf 12013838499)) (node (lf 1486229663507824650) (lf 8560036937906308562980) (lf 1486229663507824650) (lf 1486229663507824650)) (lf 136356019617974) (lf 16643981336))) (node (node (node (lf 79174032212100) (lf 8265096202707324796972) (lf 79174032212100) (lf 79174032212100)) (node (lf 855780697969082534) (lf 1130531060959739942) (lf 855780697969082534) (lf 855780697969082534)) (lf 5839052823) (lf 3350935)) (node (node (lf 11879587985) (lf 9150566947541339553850) (lf 11879587985) (lf 11879587985)) (node (lf 4228341815) (lf 6051252706886319079432) (lf 4228341815) (lf 4228341815)) (lf 123160269373646) (lf 15436144664)) (node (node (lf 51129505521691) (lf 15436775508) (lf 51129505521691) (lf 51129505521691)) (node (lf 1468213065706651654) (lf 828750302432985110) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 128108541542600) (lf 1116987273641295896)) (node (node (lf 125905692565637) (lf 1130514566540247052) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 891813893100847152) (lf 44535388872717) (lf 44535388872717)) (lf 2056429) (lf 1035927980322766876)))) (node (node (node (node (lf 1204357) (lf 954848888681562140) (lf 1204357) (lf 1204357)) (node (lf 1333122667527847972) (lf 1130493676758532122) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 8707854109071898083468) (lf 8191291226307494019142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3293443)) (node (node (lf 81000834017446539126980612) (lf 1035930181090885686) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515685) (lf 138001998348358) (lf 1515685) (lf 1515685)) (lf 6510157849) (lf 3391835)) (node (node (lf 1745053) (lf 123158724870216) (lf 1745053) (lf 1745053)) (node (lf 140750240546992) (lf 7231916385199915925512) (lf 140750240546992) (lf 140750240546992)) (lf 1153045214564843680) (lf 12483387450)) (node (node (lf 14966595743) (lf 9150612001129799385178) (lf 14966595743) (lf 14966595743)) (node (lf 57729259986953) (lf 8560181045397803286550) (lf 57729259986953) (lf 57729259986953)) (lf 811091) (lf 1026932871938015256))) (node (node (node (lf 2483101701) (lf 8412724189696705167388) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 1130507970812559392) (lf 26941055131685) (lf 26941055131685)) (lf 123709085556881) (lf 3326223)) (node (node (lf 1302667) (lf 1116992771199778870) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925158) (lf 1130517868967493702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9224371956382669815962) (lf 3375481)) (node (node (lf 819742003734659206) (lf 1008918473160179788) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 8560226073697495678984) (lf 14161600707) (lf 14161600707)) (lf 128108474179749) (lf 14630469639)) (node (node (lf 15100813471) (lf 138003608412254) (lf 15100813471) (lf 15100813471)) (node (lf 128107132035269) (lf 8191291202118238208026) (lf 128107132035269) (lf 128107132035269)) (lf 958565) (lf 1008926169741606936))) (node (node (node (lf 188423) (lf 1035930180419797036) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 1130514568150859812) (lf 130304007577741) (lf 130304007577741)) (lf 14295916691) (lf 3309867)) (node (node (lf 3288473609) (lf 112162668904506) (lf 3288473609) (lf 3288473609)) (node (lf 11584834534455804051482) (lf 7231754255613330292744) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15101305045) (lf 3383707)) (node (node (lf 120407194837147) (lf 126458064978004) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747322053) (lf 8560081960708442816524) (lf 117111747322053) (lf 117111747322053)) (lf 8121032805) (lf 954848888546885656)) (node (node (lf 15235080355) (lf 1130525561388253192) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 855785095276511268) (lf 120410282221763) (lf 120410282221763)) (lf 140754200477928) (lf 774704903586414620))) (node (node (node (lf 109960827576454) (lf 1008900880974135340) (lf 109960827576454) (lf 109960827576454)) (node (lf 11879686289) (lf 1130511270018580522) (lf 11879686289) (lf 11879686289)) (lf 5839167561) (lf 3211591)) (node (node (lf 1204243) (lf 15436562490) (lf 1204243) (lf 1204243)) (node (lf 12819325103) (lf 8560009900915381501960) (lf 12819325103) (lf 12819325103)) (lf 122610177917086) (lf 819740903416971292)) (node (node (lf 88521223397517) (lf 14630469718) (lf 88521223397517) (lf 88521223397517)) (node (lf 127007486189767) (lf 828753600967917590) (lf 127007486189767) (lf 127007486189767)) (lf 893029) (lf 12214255640)) (node (node (lf 1324087979878400006) (lf 1130488178931875862) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 100344827939109294114947084) (lf 999903583229689918) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1941725) (lf 7822257242551085383708)))) (node (node (node (node (lf 1204359) (lf 1035944472997429276) (lf 1204359) (lf 1204359)) (node (lf 1342096881098178570) (lf 1130500273828397082) (lf 1342096881098178570) (lf 1342096881098178570)) (lf 13893198023) (lf 3383707)) (node (node (lf 112711552966797) (lf 109963377180726) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437260579116744491030) (lf 138004280049768) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 52233044189211) (lf 3514795)) (node (node (lf 30238247673875) (lf 9150611991234194735176) (lf 30238247673875) (lf 30238247673875)) (node (lf 1597507) (lf 882806691161735176) (lf 1597507) (lf 1597507)) (lf 15504023779) (lf 1008922874092453972)) (node (node (lf 12819095703) (lf 125359358771296) (lf 12819095703) (lf 12819095703)) (node (lf 4899512329) (lf 828750302701420570) (lf 4899512329) (lf 4899512329)) (lf 2056439) (lf 116554004594712))) (node (node (node (lf 9463472261) (lf 1035953269090582556) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 936836691275677728) (lf 59926403964941) (lf 59926403964941)) (lf 941365585509941392) (lf 3227927)) (node (node (lf 1433735) (lf 1035951071812124726) (lf 1433735) (lf 1433735)) (node (lf 9076653868811560468630) (lf 936859781019861066) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241869901) (lf 3473785)) (node (node (lf 2214797321) (lf 8412697194487219961932) (lf 2214797321) (lf 2214797321)) (node (lf 8338874188302428700867) (lf 7231799293808627335180) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1044961022799544484) (lf 15033524320)) (node (node (lf 1008894837821505680) (lf 1130491476527284232) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1044949476249747652) (lf 6494001599448057430048) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 8121147479) (lf 1026943867054456856))) (node (node (node (lf 1237127) (lf 109962706092076) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 1130500274633703462) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6241820741) (lf 3408183)) (node (node (lf 5436219409) (lf 116560715481146) (lf 5436219409) (lf 5436219409)) (node (lf 1126004372998078634) (lf 6124994647185017716744) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 14832738461) (lf 94567060045848)) (node (node (lf 120409073868947) (lf 119860995244116) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377247941) (lf 1044936278015803404) (lf 125908377247941) (lf 125908377247941)) (lf 8121032777) (lf 1116978477548142616)) (node (node (lf 1351717) (lf 1130493675819008012) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 828759099599880230) (lf 981896882577490058) (lf 981896882577490058)) (lf 140754200363192) (lf 1035922482764546076))) (node (node (node (lf 221195) (lf 8265123224305089069100) (lf 221195) (lf 221195)) (node (lf 3959840787) (lf 1130525563669954602) (lf 3959840787) (lf 3959840787)) (lf 8120967255) (lf 3260747)) (node (node (lf 1237139) (lf 112163608428616) (lf 1237139) (lf 1237139)) (node (lf 860289795624386718) (lf 828752500516749320) (lf 860289795624386718) (lf 860289795624386718)) (lf 6510223393) (lf 11543863340)) (node (node (lf 990879889489084556) (lf 15033172054) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1035941177416278150) (lf 7305703369191469744150) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7315693613) (lf 1008908577555300376)) (node (node (lf 1035927981061849222) (lf 1130496975025029142) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 936857586492899398) (lf 130305886871749) (lf 130305886871749)) (lf 778303) (lf 1035930179346055196))))))
set_option maxRecDepth 524288 in
private def p21422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3840374cf9827206ba67bc057015632b40964cf581ae03444e18c9113c133c607b80f919e1199636b866499e708d411b8c9514f533c664c8a1899df031417f43fd8bc2022c62f83dd13da0ff455b4ced830a061c50a4ceb88da25da674c23713bd339e2f185ab0b3e065418182bb05fd30b62ce85eb185a1aca36ac6010bd630b436a4ce5956e337c5654ce380920282670c1bb0639337e2118cbc99bb060c0b680ab012a336e31686c30c493366042803f0141335e2f188f6992710646494cd58c26334e31880aa99a30c84667c0ab06de18c4666c6b50cf1332e02c805b14cd33260e08232992702142f08c92998f17b418e4cc188e20dca65ec5e109ed310663c826b005608ca541c32509460f4a0b4c08702d100160028ca9192a31045418a72997703dc07c8c9914392a0e0028c410bda2a0c18e4cb581f232aa541ca83000a3104654826d0bc6065417f829b056232d44f34c3b808630ea65aca0300c232d40c380f900ae034411c80810dfe32ec06480ab0c62184c31f812d0b1a2a6c20e841b153a11c454b4cbb81e2163454d4cb59442327e0ba8c9e950700146208a82994b01040374c419952325413680610be2178c2f082a70606321c17f81fb016e03140c081a30336006401781c1039605fc1f08c41194a28cc50f89e5149a29c45488a8b02da128c11e87d8994b015c6528cb5197608dc11c89de996b015c65e8a56994b17c40bf85e113c6292c50e8a3114f629fc120816d09461f62620c19f016e325465a89fe800b09b40308005039632942f68c41032a0c72655ccab015532c635a863e995b18fc35a8630995718cc62b8126988309b46588005039601240428cad00c217b42f182ff01920c7414d82b1195632fc0fe8cc114422a0c03085a70b3e31042a4841b06ee01cc6618215153d3106030854500de280c02b80f91882035c0558a970c62184c31f812d0b1a11c454d841d153931062f089cf1986106420e8c4113ae33162388976998716344e94cc19406061c5104cbf80fe020450e4cb3810a05ec6454005800a09b403085ab196607ea65cc057193532360558c8d0c4132de238812c995f09b40308ca5854e07ea002c5ef04da0214656825b0bc20064015802f193232e405880c50302068c0ca80a501420f841f1816b000a067c6574005805632640e080190bde09b4656825b00c2020465b8057000a32f450f8a91151603e425183d1194a053a65ec20f046e32ec03789d0997702042f08881043e1954307862f0156036c50a84a3148900165268a17145a296c52b80f901b6001265cc26d00c2178c17f82a7196201bc5278a83041e272265bc5ef04da32b412d85e3196a0bfc15382b1140532d60158c99005e178406281a3033e0f8450089fb13ee282c508823709462202657ccaf13fd32ce1538298996317b4071831c995f28c45388a1d14fe29ec06d807f01f200162518004995b178c0e98232995705dc64f4ca98bde178c12e8261011209ac33f4ca784c219fe0e682328c8b108427b46158d8a18ba002c14f0c86191430786150c5e19fc05580050799329632286ab0cfd32062f68c80994706bc650c0ab191a192264fc5e30bc205960438164993b16ac2cf805f00c20aec6444c9b81f202ac316862f0c62182c30786130c92190c31f81b1029e138c0944c99833631e264bc0ff025d32562f18c8f8112323a649c3fd07b9324601f806e82d3178c2f08168991f09ac1174169820e05a2646c6c30c59322e02380a09913178c05e80bf05fd321e2f180b101660bfa642c06104da320e0e581fa80eb017403a46af80c209b40e581fc8c37186c3574c8181d60c7263fc5ef0b4e010c0228540877301141dc4c7b8be216a463d47638ed2120c3b14c7d81d201ba63dc35b08cd31e62f185e118ef021c0b44c75884613da331c3570c3b137423341d78c3a198a0eac1d503ae16ca30fc6b70c3e1b54639c5bd0c0131ae2f5850118d61b22637c5cb18dd31c62e5860518df0b142ed4c6d8b8a180232ec6d70cb931ae365869c98d3049415146698d321a7c33446958dae1a52330c1bb0a31186630c86610545319e134822c888b0d1c00886730d86182221dc43b016a1112632c53b0bee119a631c2e105ca02240e6826b0459318602e80eb00dd317e045841f066a0f8262ec6030bbd0e4e1d18b3707262cba172c5e305c9316e05a80c5037d0e8e1d1838d16653166031837898af1aac3204c5585060a62629c0bb018200c2628c5b70a5e313e2f586a50d7a1b320e7c1cf03a216ca626c063083e0de2625c08b13ae10841f04c4989b2104a623c6050bbd17762e485dc988b03a4621c05d00dd310624e8c330a0930fe07f811a987b136420b4c3b80ba0ef40394c398b0e17e261bc5730ade17242ed85ed0b65143602e83bb00e5142e286850b0bf130d628385030bf114164e884a313ad13c60cb81bf0c0e14142fc43d981160cbc1ec44ef89e203142774c31883630c2619c1970a121074279437b80ba106c1d9837a8773017407683b900e10f661fd841907b130c61d98442985f07c40f48030894f129c2f58695185b1b5c3634c2b8b6a174c2968c298d721a8e36586a28cb717ac32d86b10d9d309e2d48c258b0e308e26c85f8984312ec2544c1f886210e40644c1d8dae1b52085c10b02c5306e22a845700610fd62bc84c507e9) (ReplayFast.packedGroup 6 0x60409c80d500aa01fc65a4033834e047434d81a501aa030c02a80331432298c32589e11a0605ac6458ca30c4629842f7829704b5328e699824f1945340e32589e10d36286409c80d50302030c05b85e30c120b4452e82331a660734651ccff14bd192e34d8a1900fe04e406a8181018602dc2f1816d035e182432782d10d562974315822f046a00d4049462380fe06040618d3319c6297452482d10386322c11a860f0439182607c807f0c960532019c69b027203540c08055053a288c03f803302d6328a019c29d0c7a00cc34d81a7023a06942f885e10bda14642774033887a1a6c51180f900fe069c08e81a50272035406280b700aa1784019806d0c421b0c3048011063e0f842778aa509f2188a019c0b1016e00cc01a803913d2352455046238d36288c03f80d50302015403686210c461b0c35a86090c9a00440d883231a962a8231ec0c3016e178c0e081c51a2110f61c18d47155210f41cf8aa0887b1a6c51180f900fe04e406a8181018a02c402a8d45025218f436186250c92352c0d884f9087a0f8c2038d0313d1352e05880b702da27a40238d49880e028a6a2c0c5017a11bc6a28aa29a8f0e0c06280bd07220e745518aa11a8b0cb41bc464b8bc2190c362864b1a8706c46a0c4f909dd34fe01a816d0125330606280b70bc22a9462f83e115460c7c6604c83818602f46414d3d87160dba69dc5ff14fd34e65188d2b145934de05880c301aa033451689dd04a609e234dc14102d1185600880ab0c2a183232bc69b0cad34d62d5859f0272280c07f805f026204cc0cf82b68cff178c5268a71011219fa695c1cd1a5534ce04285e3049608ba66dccdb015534c6362862f015534be53882d1150934b60448d0c93cf05ac0b68ce313cd34ae2f18089049208c2657c1cb195d34a607c812689c712ec22684e3095134760308d14842f322410b860b0d7d32262da8c889a2f17bc2f1826104be098c1194d0d8bc634720b4c12f058205a2333c6cb0ccd28a602a80d5030a06bc0938cb10c9905a65148169025e16ac2cf8cf3057128a609785ed1a1a287c68b8a29137a08245108a191a4f0a9c18d4a299a1a287c02e804100de03b42c68a289a2f345c4de8d2380ba010463e4d179a1a287c1078d169a2701746894d0d9a1a04bc2d5859f1a46349616082b89a4704bc2d5859f1a460b0415b4d23825e0aac5104d179a2e2882671c08501ca094c6714d1d83a609a411946178cae004434d86168eef09940fd47158ba6194e2f586b90d961b22305c6b10ca504be30587150bc2178c097808702d204040b38c7902ea06743bb8d0f1a3a348409c85ff148934862ff89d69a3b284468e82ef116934762f082ef09d222ea097c7150c160bb42f6812f13ee1ddc68e89bd00ba010403780eb01d20c6a68ec139144228541868a1f041e345e14b8a168eef0bbc3bb4d0f816202f4652412f8c16017c07f812f0342343a38acd171a4227dc68e8a2b0342178c38a81349a3b17842f18d1d11d934860b48d170c16040463c819d1a3f17fc5084d1d89d2239268bc5e311321e0409288e49a2b09946414ced84062942644c5bd0ba5182e68a82970c15184e03d8a5e8c1716ac14c8d17060633cc64483010c2633b43058a1e9a2f16ac14c85e11446021c0808c79017a067468b8d191555346e36c86978d961a5a68bcd1714460c0c6438613142a04e465289bc9a2f17842f1810119e6059c63c8d1702ea044c0588a3700de04e44e54d159a2a2a5268cc7bb09d21eca35dc6bd0d7518d631a80aa9a2f288c0b48a0499530c1c65446138c2633cc4fb468f8d961a3a68accf31441344e0758ca49a2308cc53a4d0f8bfe28aa686c3011441342e0dd831a9a13170c27386009a03066c17f4cbb99660c720b4c19902d132de13d82ef05ad32ce0718cb2990303a464045058a0a26f20c7c05714fe29e465d818f196d0aa62f1819f05520bfa67fc20f149133660708cd899e7040464c4c8b816202dc6454c9799da27dc0c189f8992b016431980aa94a7087c307c0ab0c2a1952305c07b00b2325c06d860f19e6020c055862d0c1618946808033007e010c0228ca9192a33a410189df14a60fb404b4ce999fe33a44f14d018c1e017403782c1190d33ce3078cf30b1a3402679c05d000a17c42f785e10b4e167c2a98d0919e6342c04583e107ba006c1978cfb082d342e2c68ac099e701742f885ef0bc202d405d806f003600fc02180451952105c1ef8cf3111d3426002859f0b4e154c02e85e101da01bc00a801b007e010c654888f19e610641f04d07834613da680c05d0bc2317c56080ed07670ecc03b460f80f6325c10480db00b234044e28081015618bc307865504e60714682c081043d34062f1808904d608bc654824f1a0133d62f08a7b18be29e264bc07b19ea0c0c64b43fd8bc20f741fe83e31a0700d404a4cf399e6295a680c2030412270267fc2410472292a67ac30300ba33d403780ed0b1a290267ac043040628b2678c6b50c45325e10489be80f701ec620c05f0c27067c1548c9680f7001403d8cf10bc227f43098185031e28bc5368c3319f901ee2f1807b00fe020450c8a5d03363102678c0cb01ae270c02e8cf48c2700144fe8057015618b4318860b0c26192431f8cf1060628ba67ec58d14d533c609d8cf100ae178409481b309f213bc2738a6c99f7)) (q (ReplayFast.packedGroup 6 0x1a6c65f8181018a02dc2f08a31148a0c843118a39065e0f82179c0330302030c05e81cb05e5078634d80331a5a32fc0c08055015618b43618649068e05a46738a7b145228c450e81e1069327dc69d41e1864a18bc362867d0c1a18b4361867304761a6c0198d2d197e02c405b805502d6338c5258047006e28940518a7707c60e2c1e68349028a07840084ce782d21a6c0198d2d197e060402a80ab0c5e1b1432a82d11a6e087411a8ce69a6f05a4168869b006634b465f818100aa02ac31986ab0cda030c05e81c105e70bcc0fd4ce78476337605880c304f1330634d80331a5a32fc0c08055199d0c8602a80ab0c621ad433c838b06420dba179c29b05e52ac60e481c7145716046164a25816202dc6a449f7806634b40c089f6943b00cc6968a310d3628740c089e302da17fc53f89f7834233e44ff4347818a02dc2f083c907ba0f841fd8c9307c60c7c00d802d005e17fc1a3463d8c621ad433c831f00aa34f21a3c69b006634b465f818100aa02ac31886b50cf20d1c0cb863c868f1a6c0198d2d197e060402a80ab0c5a1b0c33985f102fe27dc51c803907160d1c22e811a93ef1a6c0198d2d197e01544fb81a114562ac466089f493ef1a6c0198d2d197e01545128a0713b627dc660c03919b9289634d80331a5a32fc0c08055015618c435a863f0c5a1b0c31080c3017a04e46608a2500720e2c0364cc19a520a6c0fd460982721822651c0550bc20dbc19284ef0c7932566888aab032a2912641c301153928061808a02847700cc11d8a01000a2a12511c2d11443003c1114a018d3600cc6968cbf0302015405586310d6a18fc34d823b143e00cc6968a7105a2060402a85ef144228cc2ff8a910342280409c80f9024e182414d816b02da2794641825b191528860cb867f8bfe2a4211dc67f0d3600cc6968cbf030201540028c951a2228dc51189b514ea2aac0c98a05015603e43178a210d8a128c32186550cfa054c0a783d107a60b4c16684cd0bf6003c19583290476087a64ac033000a17b418d81970cfe00cc696869b197e060402a80ab0c661aac33685ff194629fc16882f30536320c1078a5a8c7b031405b80550bc22b1462f83e115760c7c197863c9453065c69d423b847630b2510c181015618c435a8679198128562388cf6912700cc6968a750d3632fc0e1821e8cff00cc00285ed034e0c6a33ac1391451183e09c8d2887fb2aac0d08a0480cb324c55240338cea00cc0cf88930d3601945368aab14560ff453f82d107fa29fc0e2869b145601fc307463d9a7a2ac21fec0c3016e178c119807b839a081452d40658066067c1fe806500f6030c10482050cfd01961fe869b00ca28641048a1e87fb05a40198193033e0ff42ff8a3687fb19d40c0805500fe02ac032862d0d861894019819f0bfe01fc06180b70bc629d41178d33046a34fc4f4416f8bfe29d2032c6750302015403f80ab0c621ad433c862f0d8a19f432a86430c5a1b0c31280330326067c06280b70bc205bc62f83dd07c20f8c18f863d065e10946498a1500ca27b40b683fc80cb01fc02a836f00ca0e2c66e89ea942b015451d8d3d147118f605b80c50bc200cc0cf81930302015403f80ab0c5e1b1432186550cfa05bc1f0831f18be18c435a86790c7a290451d89b187220dba31ec033032602dc2f080c5033e060402a807f015618bc36286430caa19f40b783dd07c6317c31686c30d0e17fc5548aa309fa0e44215416f80fe06042f085e30c4617fc531863d136a2a9425188ed043e0f441e982cd05a617ec0b746238bc2178c3118a368ceb00cc0c9819f11261a6c06185e10bc6035406b80cd01b2285451b8a45146627745208d33192628c4311ca3d05a2128c47640338066030c05b85e313fa188c4ff8233039a08144fd4623806627f44498a110c461a6c4fb807f1362060406180550bc2178c33a8a0b094623b42fd85ff059a0b4c5028ce713f20354055862f0d8a190c32a867d043e0f441e9816f8b020034194832b185a05bc0a746758d3627dc03f8181018a02dc02a85e118be0f741f08a0907c600b400d831f065e281c01c838b06de19d433c86c30d6a19cc31883470156117406a80cd13f2276c0bd811a912700cc0d089fd0412280434d89f70346281410289fb1a5627fc168862300fe065c4fc80d50c1f060402a860f0445188e06180b70bc607040e2823313fd00ce2d5859f023a00cc3118d4505da0afc34d820911262854510830d143d224e1028209053a060403f8893146634dc69c82d105e619b43558c9491270814104829d032e224c44aca9d061a2a42449c0c311260b4433f830d14e634ac52748938bc2178c44988949a8b188c0198d45146e082454a830d15093516061811d0066188c6738209146a0c045194d11832e068c51b4d03838a0b44663c2350439328e51581971429224e2f184e91125326e1868a608c4700cc517819714da030c08e8ce700f717fc53140338066188c03d86418602298203dc0330c46069c52f807b198d188e06a869b0302015431186410c9e1aac3198ca28c83188c64d86410d5618cc06a869b03020154651c209143e01fc0554c9b8302035409c81b30c46068c34d80550412287c54880f909ce04a2325c2351915188e0d18301153a188c1028a4e8c471a6c510807f027203540c0805513ce326a019c03302d2) (q (ReplayFast.packedGroup 6 0x1542f080ab0c5a18bc36186c50c42190c32a867d0c12317c50380f902a60b4451b8aa5087a04e41e9800300d9281e5028a0b14460f4a304caa305a218221a3c379034606841a34a01860229ca1bcc03304760004190869b1a5a32fc0c0805501562804180819f140e28d42f08c5f0d3600cc6968cbf03020154055862f0d8a19f431686c30c420c84501813906f20f4c54c4379818a02f402a831f00060de41c1806c940f000454b4a018c5e1b1433e8643197e06042f08a0102a2053c00689eb05a22a8c62f83d31549280605880b70bc205ac4f589f7154628dc62f816d154a27a402383d107c6028a4fbc5e10bc627be16888ec93d734ec53a46378c6e02aa190c0010d3600cc6968cbf030201542f08321032606540cb81a702860b44055862f0d8a190c32a867d07fa317c33689eb01f205324f5c893136f17fc562489389820b4425184a51446088411183cf136e17f41758ab08cdb28442518a0a87fb17fc55d43218cda0c8434d80331a5a32fc0c08055015618bc36286430caa19cc31e83210cda19cc31686c30c92068c27081810bc20b441fe8a368ce718b43618649006634b44fb8a308c231ad4308466d8642068c0d0814702d6000411d869b006634b465f8181016202dc02a85e1015618b431786c30d8a192432a867d068e182462f866d1a2228f451183cf04420f8c0488235014e2772336c14702d6068411d869b006634b465f81810bc205b4336813909de13e40d9466d93b6338c514460982d628ec0b689ed19c6322c5128a54868f1a6c0198d2d197e060402a80ab0c621ad431f862d0d861924000823b018602f453a8a79146227fc50e813919c634a4525829b042608042a28a8086431a6c0198d2d197e060402a8321015618b43618649068e18245088cf9148918261a380331a5a1a6c1908cbf03021784251866d18be28f43048a0a8cdb000434d80331a5a32fc0c08a3b1412182609c8cb8868f1a6c0198d2d197e00040c08055028602ac31786c50caa05ac0a38609028e05ac34d80331a5a32fc000818100aa050c19080ab0c621ad431f862f0d8a19542f084a30cda317c51e816d13de322c11a83468cdb05140c08a3b141213a44f543218066000469681430d3632fc0c08055033e069c16880ab064218bc36286430caa18f60a6800b04450c860b580331a5a00040a1819f034e0b4434d8cbf03020154055862f0d8a19541908609948a05b44fa8c8b046a0882190c5ff034f17845518aab18be128c552414399ea128c53f400182d217842f181a7028623b40d381430cda00040c083210c7a068c6888609140918f634d80331a5a32fc0c080550c7a02aa325c0f913fd18f619081a70c790c860d381450641069e33680010bc2069c0ca8c950c9628142388aa5094625da0a1c1430d3600cc6968cbf0302015433980ab0cda000411d869b006634b465f81810c5e1b14321814f01f22804502467382861a6c0198d2d197e060402a80ab000206042f0862d0d86192431e84e1034634441fec3fd0272350a31ec62d0d861924336823b0d3606040d28301146a33e433680c5016e178450884a314160f8431e832f140d19b6000869b006634b465f818100aa04740cf83fd015618bc362867d0c962a0c552464b8d3600cc6968cbf0302015400080ab018a02dc2f0863387c218f41978aa0828700042f0814702860c840d38193032a32541a4ccc514090c8619081a30642067c11d803306021a6c6968cbf0302015405586310d6a18fc51a8a0313d611c454e432182d6000411d869b006634b465f818100aa28dc0b680ab13d218bc6718c8b0d8a294411a86551125000634d80331a5a32fc0c08055015618bc362864302d200040c98197064232fc1a4815301f2347a1a4c2d11a750d1e34d80331a5a32fc110432182d200040db83950d3600cc6968cbf0302015405586310d6a19e41b884e919450bce68a82970571000634d80331a5a32fc0c08055015618b4361864900020bcc1a48a3085e7000434d80331a5a32fc0c08055015618bc36286550c8608ec05880c305a20534005821d046a09e20f0c3e307b90006000816b03c21a6c0198d2d197e060402a80ab0c661aac336862f0d8a195432180b1016e0d1c16882f302a619cc006800b0642087411a80a119820e444f8434782d6078434d80331a5a32fc0c08055015618b436186870c4208ec05880b714fa28c41c8816d13c6338c02380a314960f8c01b842b035601b2000c16b0d3600cc6968cbf0302015405586330d5619b431786c50caa051c1798673068e000401b8a4b13be192c10e434783c217b42f883470a2a068427c80331a5a1a6c65f818100aa02ac31786c50caa051c31986ab0cda0bcc339816b0c5a1b0c34380b1016e0c845148c3f148227741c880a307c610aa61fc69b006634b465f818100aa02ac31686c30c9204e40d943478bc213bc1a34a2993fe276c4fd8c8b144b070c66349eb80aa04e4094467382da28c451681c3047a08721a3c69b006634b465f818100aa02ac0f08147028a05ac31786c50caa183417680c5017a02dc2f885e10bde16a40d2834702da03fc1908673187e119c1a883e10062104c0e08c8b002208d4192821d14f519ce06280b1016e17841ee80a313de128c4fa4321806634b434d8cbf0302013c023832113d50d1e0198d2d05da) (ReplayFast.packedGroup 6 0x1a6c27b841d0c1100de044807f00aa02ac03280010bc6098c6958613045e08cc11a81c10286337c559862f0d8a183431686c30c4a01fc02a8a5513da00dc0a2414380fe0154055862f0d8a183431686c30c4a0f2c01b820514d227841928142879718bc362860d0c5a1b0c312807f00aa295c4ef8325006a050e0a18092831f01fc0c48055015618c435a86790002178453d818f064331d453c418f8002178434d8a7d00f7107427b406580ca063c03d8135155608ee1e58620826b08ec03f818905a204d211dc0cd01b20c8209ac5e101160154055862d0d86189409a8a910b1a2b2c649841903c227d209ac5e118be2aec02a80ab0c621ad433c8651026a18bc3628655000209940a88acb144219ca09ac00100aa169c2cf85e314da154c0e281f70e220a6c14e8135142101ee032818f14fe022c6868a6d0476022c131807a831f01940c780d501ae225452246878b4e167c325c5e30c7b154c47b461384c634ca0c7c065158a063c55586130c4329b464180048c2701941e5cc830475063e032807f00aa0624055862f0d8a190c32a867d031e34b453f82d1112618f20c7c06500fe062402a80ab0c5e1b1432a8a6d031e29fc16881c50445063e0328a6d00fe062402a80ab031e08ee1048a90831f022431786c50c1a18b4361862500ca01fc02a85e304c634cc117823313ea08d40e08035028b287404983cb028705140084065800226c411d85ff0286035406680d900ca09b430980048287050c4d8823b0bfe022c0c5807f00aa1784055862d0c621b0c35a86250d0e19e43258005150a069c0c78aa90c4201920f0c23903c1192e03f818b136208ec2ff8055015618c435a86790c5a1b0c343800104ca0544503862395520c0454d4621847210640f0c1e1143908ee4d8823b0bfe188406b80cd01b2019413386228c4326c411d85ff0116178406383e1065e0c7c62f818b00fe015405586310d6a19e431082670c9610f2310c055034e34f4550423b936200042ff823b01aa035c06680d900ca188c309c151060e290211dc1430bfe17844d88c5f031601fc02a80ab0c5a18c436186b50d0e285411d843c87b3184c530423b8ca219e404585e1031e08ec1ec841907c20c7c3104a1580fe062c0a185ff00aa02ac31886b50ca219e431686c30d0e26c400081510476281e2f08c5f031e21165518301152d19063208a6285530a6c17f4151811617840a8423b800201542f18a6b1552071417f829b03ed054620c80f302a20f820c7c0550722022c2f084e909ca0db4215831f07c60f7a0a1c9b1031601fc00085e30bfe063c696814314ea09b417f823b05360ac44ff80f91429063e2ff818f055209ac1318a6304122a12154c18f136208ec2f0808b0bc608cc01783df07c6073411782350b3e317c2d38553031601fc02a80ab0c5a1b0c3128a1d140e027c66b81471089063e2ff85e11362317c0c5807f00aa29d4154823b19aa063a154c5ff14ea099c30b418f8c7e00042f182ff0536063c4ff82a914e5188e3118c93151908ee04580010bc6032c06b80cd01b208ec1198021019210645468d3313e1287601a8096940f278410289de9363128c4d885ff154a09b413383469363128c0c5807f00aa26c405580d501ae28f45458307143926c6251818b000201542f186310d6a18fc2ff8aa505fe0a6c4d88a69140e001250ec5ff1549281e15883070cda183c51e49b184122a641808a8a8d37015419289b08ce701544d8407b8bc6343403d464b80aa3354310462381ae03344f2462180aa19e41b7838b14ca0824543461794e2082452e460984122a3221eca6706f3082454443479516082453440338bc6022411980210bde178c044822f046603240e6803285e70154007836e82a3008c064407b846601ec536403381ce0982001c20514ad00060b485e10bc605440ca81970002000c01989ef155500ce00085e10bc623b4001800102a206540c985e105a233ac5024003806605440cb81951a5a27aa000c00302a2065c0198001019a03646968143032a069c168819305e6178c09e8780800705440cb8195032600cc69685e10bc6000c4f589ef0bc20d24555400382a2065c0ca800101b2033406b8065068e26dc251800315210d1e2ff832193ea324c5654003806634b400080cd01b205440cb823b032a0194168819305e603e434d8cbf064a128c4fa800314b606d4671406595562aa44f484a300c90bce33689db1926283a11dca7f13c629f42518c9314f5054600080d701aa28cc0a883011469054600080d5019a277406c8a41192628f40198d2d146217842f18a3702a20b4419188ed14720f2c20388d682a3000406a80cd13ba03645208c93006634b451880d714661a6c65f80bd0b56167c51b862305a229140d089f901f2000c1798a2c8007015401b81c30c2e088a000c16900021a6c0198d2d197e060402a83210006064c0ca8197015618bc36286430caa19f411d814f02a2192a11dc5e10476317c4f58a0701f2054c17482d105a626d45558aa507a60f440078329065613342fd8a2b043d08ee5048a79154603e4168815280070c8434d80331a5a32fc0c0805506f2068c0d0800304760544698864282a3053c0a880f905a2281211dc0330d3634b465f818100aa19cc055400382d60d1c019800106f2068c0d0832104761a6c6968cbf0302)))) (q (q (ReplayFast.packedGroup 6 0xdc03f80550bc2178c055862f0d8a19f40e289b514ea2a8c62f8423154a2aac166c3d311da0f44194832b05a60b342fd83e707d230b20e2c0031a5a054c01b85e10bc617fc4f781af94fe108c53c4153800600040a98189030e06bc5024153806e01fc02a80ab038a18bc362867d02a62aac21082ab831e2a920a9c00300fe015405586310d6a19e431786c50c86071401b82ab05a2054c0068672855734b453f84210c621ad433c8d2d079629ea0e2c003006e00042ff81c5035f06bc54a41c58bc20d220d7c06105561ddc015813681af06240c58aaa80f703cc39c80c880cb13f44c8400380060c041838065030628d2032c003060229840018301060e01fc02a80ab0c5a08143618a35149e192469a89e7035d000e00180d7155200042f0806500f62aaa032c00301ae2aa407989b514c600dc03f800100aa17842f1818b00ca02ac31786c50c86195433e82f31546018c62f8aa503ee03241318a75038a0f4c476821f07a20034194832b05a60b342fd8581029e133461641f78bc21ce2032c00301ae2aa401b85e10b4e167c20d806481af035c30480370bc2169c2cf842300c9035e00181f7006e17842f180d713de018c00085ff159629fc07983cc83ef000c0fb83fd083617fc56541f78b4e167c1b58553094a062403f8055015618c435a8651018e02ec01b85e10bc623ac16882ef0bfe29fc66481f68007000c18f80010bc213dc01b807f084610845518aa5064a1a6c1e983dd8cee0f3e362867c80070c7c00085e1000613da1e6c08904c603221bcc08b07b9000e0c4831f006e01fc02a8423084202ac31786c50cfa000c5338a69031f0c941e9400380fe062402a80ab0c5e1b1433e86550b3e169c2118553084200dc0018ab3079e0de41e64003806e17842f1800305a223aa001c07f0312015405586310d6a19e40c78d2b0d36000a18fc425006e01fc02a85e102860f845558a631546062c62f8aa5015618bc36286430cfa0f4c2f08c5f154a00dc03f85f10bde0c7c0068323029e2a84106820502d62ab452883ad0a6e0144671841306cd0f860a1803700fe01542f08189015618bc362867d07fa317c1f08055006e01fc0c480ab0c5e1b1432184a50c621ad4328800d001e054c17781f6894b17fc53644a1840a30aa1f0c5ff07a62b121e7c0b5017601fc1f183e507d62abc4f68613009629e468180a486f301fc5118a79040a34ac52a42f38bc2169c2cf836b00c9088e52e861313c1050e1b580d7806e01a62f085a70b3e01962a98998806f00040328069006e032c06a80d7019a0364154822305e6099c183808514820c0420e8142868f02ac6568128806f01942f08001006e13da154c5e1155230cc51b42218282178c0c18c97146e0ac417f421d8bc230cc1838aa8838717840a5c08b07c1050e64e80c8806f01a40328423006e2a8c0a18a89000a0824533414380d201942118845006f01a4032841d006e2aa40a18a8d000a0824535414380d2019420e8623006f01a401b8143000a1634542414380ca00dc210842300fe01542d3859f0aa60d1c10e81c3015500de034806508420aa40a18037016a031c03f869b0cee09e436282350caa08820a1c14300ca108406380690002178c0a3814b06f22a9417f830705360ac451e867514150de603f8055029202ac10ec6310d6a19e434d414382860872154caa506022a6210ec0650b3e108c2d3864a828701a403280370842031c03f800100aa178c0a480ab0c621ad433c86510c82071434d81f705522a9201bc069006e050c696800514e9050e03280370842108c2d3859f0aa6185c0a181c38292335a01bc069006e34b410e403780ca108c2d3859f0aa600dc66b40958be217bc04683eb0826178c46b403780d2019403f8149028e070c04a80370c2608765008a74806f0194210803713c5070e0328421006e29ea04ac03507d6025431386c50d120de2034c065000217840e180d501b201a410e8c3319be28ea190c29d113108762708ce4839310742118ab680d301940e180d5019a0364179808501ae088c10e82d10196000403481c900c20994064406980ca108403442f38bc227c461989dc844717845198c33151908762f0821d186628c430989dc843b27c43098a7c80d3070c06c80cd01ae019402a841d15822a344f883250c2629f40a686c50cee01a41b7414d8c86195433e814c83930dac34341c38bc2019400086450385071e04585e107c20cbc01183dd0bde09940a880c901ca30f20e1c3210312019403f800100aa1784055862f0d8a190c32a867d0386053463a8ab28387019400085e109ee0c8403f818900aa02ac31786c50c86195433e814d0c621ad433c82d100ca1074560839105e6087411a81c30b1a2a2a0e1c0b5018e09e20a6c2d1031201fc2f184a50942288c1e782230e2e08841f185810016070c0e481c7046a17f40a6816b05d6024461689af13660124054460d85a21a1a1bcc5e107223504215432180ca0c842f080010c890c860c4806500fe000402a85e1015618c435a867906f234b453d832107970f2c304c00119790f2e696841d0d3629f21bcc18900ca063c01b83cb00ca0de400085e118ea299a1bcc0010bc231d41bc43cb8312050e1a3807f000217840a18a5f028a031c27b41458112178c11981cd19fd050e02a80ab0c621ad433c80010bc2) (q (ReplayFast.packedGroup 6 0x167c2d385530be217bc209817f039229ac4f08a2f07d602540b682ef0fcd07260f088c8834b16ac2cf8149057e019c2d385530c1a06944f586131192078464d414980ce030c05b85e3034206bc306814913d5019e033800103ee26f2033c067000207dc4e5406780fe178c033808904c608cc010822f046a184c6958189039208740fb821e82a7054c464829d14d6162c537422181d6008400c83b500e5087e000807b13a10876079841b019107de03380890bc6098c0a4c149046501ee00089c300b201ea0f0c29d141e276c17780948393178c033808904c608cc0108d2b0c2608bc11a807f0312072407581348393332c00089d100f606bc0e3c0f3083a03220a4c0eb029106be0008d20834f184431441538bde17c420985e10bc619b450789db07d6234c17788a48293008409ac01900dd01ee00089d3138226e401d83eb01a601a666d809680cf169c2cf85e300ce05a406b8cdf0aa601a40a488f680cf32fc00085e100ce05a409a8153035e272c0758a95061a01ec27b80658002272c1b58063034e0ecc032407b884601ea0d7c5e1035e17fc63a8ac4835f0b442d5859f057e17842f1816f038e23b40b785e109ee06ba0e3c423038b071c0d7c4a30cda0a74536416f85a2053a0a9c00102a6344c4e54153826a18340b4414f8bc622620a1c0010bc6270c19089ba826b16ac2cf8067057e178453a8a5d13fe0a740388c751a7501c62d3859f0aa62322033c06700e205a2032caab146e17c42f085ed0a2a0194554407180e203ac053c05f194901ee03d836b0836029c2f685f10a2a04d45558a6d148a2b2c169805901ba04e6698814c826b178425181530bfe019451b407b80f6029e4db8aa480f701ec3068aaa80f7128c0344079877a15bc63f807280e300042f085a70b3e178c4e582d111da141466f863c80d700044df80dd13a5019e65f806b028600044e28a7b14ba016402f85e100e202ac4f58c3300ce29f2038c001138a297402c80eb14ea017c31886b50cf217fc0d7832506de0e0c0388017026101ae65f8143146229ec52e805900d602ac06e8a7d083a27aa035ca5d00b200044e280eb0c621ad433c816f14fe06bc20e832514fa0dbc1c1838514ee011403c406781a6278c01bc03f19f500060b480370002178403387ba800708e44294001800601ac00080050439003e62f8552800301ac03d803700fe01542f08151015618bc36286430caa19f4000813513ee2aa45518c5f154a07dc1e983d1001a003c1f1814f043e05ac11a823913d2039c0534135800201ec0a8807f00aa01ac055862f0d8a19f431686c30c4a00dc2f081351552063c552808b192610640f089e8826b000401b89f6800301ec09c8d2d006e00042f08a75026a054c0e44135826a04e40008d2d0287178427b89ea826b04e4696807b14fa29d40a8807f00aa02ac31786c50cfa10742ff8134827301ac09c8143006e05162f085e311d904e6035813900d6071452e81450c1212920a2c0c702890716104806a82a306240c182a901ad01ae03d8003006e17845468151000a297c0e28a89041a2a4c1d8891300d61eea0e2c00505e50546001807b151a054420e860880f7000c0e2800500f6087610483d880f701ec00181c5000a10f403f800100aa297c10e80ab0316337c548421d8c5e1b1433e85e118be2a2c01b807f07a60f44191820d084e2a1c54983ad122507262ff8328838b1634001807b150a2a240e286090cfd071600184230cfd054633f8a8482870b4409cc20914c501ee01b8003028634b4002858d0bc2178c69788ec8007000c1328001027201ec0c48221060e087406b407b8272000c1328061006e01fc00080550bc2178c0a881c9060e0bfc14d82b1038a02ac31886b50c7e01ec11d41c580fe015405586310d6a18fc11d841b038908ee02a8a410c1e283a0e4c1510272000c1328d2d00c200dc0008153039217fc19541c9955203cc0fb80c882a707240a981c78bfe0b4a0a9caa908362a8a0a8c037000217840a982cd02a2071c27b823a859b054c09c803700fe01540a881c70476107421082ab158105460a98003000209942f182ff056204e401b807f00aa283c0a88a0b055702ac0c783cf0c5d071e2f08cc482a704e40018265006e01fc0008055038e02ac31786c50cfa054c2ff831e838f04e403f8055038e02ac1558aa9083a2aaa155c62f0d8a19f409c80031a5a00dc03f8135083a10840c78ac0838f04e40018265006e01fc0008055015618bc362867d0bfe054e5548151055504e60018265000217840a981390312088418384f701ad04e60e38003000209942f182ff05620a6c18083070271071e0a980030002071c166832b1556337c551432b9a5a00dc00085e1065313dc169c5e10bc627bc53f42cd80fe015400181c7015618bc362867d1a5a00dc2f085e30bfe26d453a8aa318be0b3455241c782a6000c01b807f000201542f082d3015618bc362867d063e2aac0c784f3038e2a9218fc62f0d8a19f40018d2d0002178427b8135806e01fc53f8135031e2b12169c153006e01fc02a85e1015618bc362867d0bfe063c552808b0c65054e00182650002178c0a982ed060e0bfc180822105360ac409c41c59412183c51d413980fe015405586310d6a18fc5018d29027228d20a9c153038a062406b8423154507160a980031a5a) (ReplayFast.packedGroup 6 0x4b602b812c8253015c094412b80ae04aa093c057024d0f6621483f487a716e423043d181060f4a1e7c5b50ba50f2e2db852e876716dc29543b18b6e14b207ec6bd01f90eb635e86a486471b2c19143818d9619621bfc6710cd50df634f869886f71a7c34843738d3e1a121b5c69f0c8d0da635886a685c71b5c17142e18dae0b821a4c6ab0c9d0cae36985ea86531b442f543238d9217aa190c6c70bd50c7e36785ea85e71b342f542e38d66167207ec63b01f90b8631c80fc85bf01843bb42d38112319a168c0ed186102a604280a8814b021405241fb80c207ea166c08b07b50aa604583de83ff01840ff41fd80c207f2100c061040108ce044823284570224115422d811208b2117c089045d08c6044823084df178c170423b8bc212c2111c5e1096508862f084b4843f1784257413780be04da051c0850145028604280a08263017c098407380ba01ca10ec5e305c507de2f182de8217021c0854163810e058a0b0c08702c1059e043816683c3178425b41c980c60df20e2c06306fd070619a8c4c835f03b461d41a78002275a0d2c00113a5063e00089ce831300044e641818002271a0b7c001138505a600089c082a700044dd414f800226e20a6c0011379052600089d88267017c099414380be03fc0994139862217e42c181f2826b181c61140ef8b0e096a074c6071849035e2c3840c8157018c1c040938cde1a02032c0370602000e00180650bda0c640018141058204ba03cc02d06d101960c88c9e806f00044e4401180ba3292001c1690022000c0328001139603a401b401180ca00440748003006f018465240118022019400089c70bc200dc0d7401180ca000c69680610bde03bc03c809300220256077826504f1024e030804318f901e6000830d139101962f68065063501ae0e581f280cf02c405a84f680cb0194001800100ce272a032c06500022744033800280cb000c6968cbf00ca019c0c48d2d04ca018400085e10bc627144df82d10e2e23b4389814d0d8a18bc33b80ab019601ac06781c7137206844dd8079139e000469689c505a2099466b854513b2178c2d385ef04f2156c129853d11e501e619285e30e2611bc1b94065800634b465f80610002178406b807913962a9451b8aab01d6128c39b80651546063c33e86c50c5e02ac0678c9113d101e600181af00cf01bc07582651a5a01842f782790023324412f400380ce000c0088a19143e00044de80710406285a001c0110006019c5318a850002272c0388cec806f30cc09a40038022019c00185e1186601e4049813500ba00dc03880e900ba02242f785e3012901e62f08c3300f233f42f08c33026a01c40a141358002330a03cc26f032e00042d3859f0bc6271c697805d01d21c5c0648cd700ef108c2a9400380ce0044000800313a229a4545807100ed000e0088067000601e404485ef0bc604e405f80b3035e01c404ac261026a08c2049c0890002178c4e380e900e2024c00c803f1a2e08c2049c0011886271a001c067000601e604981ae800700440338079000627aa03cc001138e29c404a8078828716341018a58827302242f785e3194e08ba03bc20314ad000e16880110bde178c12e800300ee08e442c4003800217842f18505000626e204ac2d10bc230cc00085ef0bc6271c54884a300e2096c5268853047a32cc4f2407980f2024e01f8c4480f700fc02e8cfa80f317c42f085ef0bc60974209807905a201dc03d8a8d159608e4251885280ef17bc12e85e10bc627944fa84a300ee214a03dc5e10bc60fac42688d30472128c54840798bde09742f08a7113c629fc53e84a307d6219403bcce900e3010c6224067802217b418d401182d2019c008807080df010c63040118022019c06180b7000216ac2d3859f0bc601dc4e88a6900de0afc505829d02de29ec119802f0442152c563837b0b162b0203bc01100ce030c05b85f10b56169c2cf85e300de0afc03b81970126184c119817f005e01e409c8001138626ec4df89b9053a05b43f840798bc6019c06180b7012608cc11782350be201dc0cb861302fe34ac10d85ab0b3e01bc15f801100fe06042d385ef00f6104c110854b11920bbc03c829d14d60254111409380ce01bc2d5859f057e343c0a140778b56167c03782bf0022019c0c080c3016e169c2f180771a56184c1178233046a00bc04981af027308842a5837a812701fc2d3859f00f608842a5815280ef34ec16881c5029d01be03381a1002206bc06280b1017a169c2cf806f00ee006c1da854b070101e62f189f9141e276c0b683eb0fe90046033801100e3000468789ca8023167c03385a70aa616ac0d2813900ce167c2d38553199601fc05880c3017a02dc2f885ab0bc6052415f81c9032e01c410d8d2b0c2608bc119817f046a07040f0807914ce27f4517822314920c9407c816d0076033c00881a7012501e6000829d137627ec03c8207142507862f085e3112e22e40a387ee80e3167c2d385530bc601c40f08a5d05a223da0e4c0670162030c05e80b70bc618340d789eb026a08ca09cc59f00ce169c2a985ab0272069653481a5057e282c14e88c8834b06844db413980ce167c2d38553199601fc0c085e10b56178c0a482bf034a065c0e4808d0c2601c40f0822314d628bc16880dd027223b20f0c29d19ae0b444ff41438002271416881428393))) (q (ReplayFast.packedGroup 6 0x2c042fc858704f2080c58b40db818202f465e4097880a101c1f186eb0e3e142428385030dea0a5c1f38097186a01743888180812f09c4130822b00ba036c02f80530dba1cdc04b8add15de061465081b2812f018402f805d0076025c315834904062bc456f81b3827606140d9473780ba0184567820315a108ae05f805d004208d41158735159e08dc56947358472090457d471f8706018c02e8b31071a0e1c59a8b2b0e4e181c38f47278046004c201846506c91c7e02e806316620e1c595838d166a069c1c180c1015e1c6e2fc8713880a10fa388c0c100ba008c0e180648e130a5c1028bdc8dd71bd436b86ea8dd3018c03086e917d11c1e1d283a918311bae375849b0e8104a609d846f0dcd001e33d8ccd18ae334c00381288d9b0e0c36646f589f21bd21c4c38916511c0e28f853c8dff15cc2b8851f0a811bd636b86f48a9b15442d0854c8deb125424b86f48d7b161c04f84168c2b13442fc41218afe1af208fc121023e185237bc5cb058a1b0a377c5850bf11bb62e486ee8da3172c16186d08dd3018c030805d071a0e9458646e18dc21ba439484970e311ba624084850e351b8637586e108fa1b9a36bc2c70dad1b9609e86e68daf1b5c02f806318022e1c23786e50b921caa372c6050bb51b6e09d8ae28daf030405e84f48da713542fc46d180c2017c14082ba8a9f147c2a746cf80c60174590820917dd1b3606080af08851b2e2d685b103b901ce0cc8130807f00fc03946c981a2334a096c235047208b458940f9830e03e409646c7867a16ca039c0e100e5009602f8131004a03221f3c5e30bf10f161e283e7078d1b0602080748a2b136c28a40a582fe011c05243d98a3e1b0215ec4c5057a0f62362c34f06ba00c203cc01700f11ab61d686ac8d8718142ec4137826e1c5a358cbed16be08e45f84137826e1ac43a746c18ace14ea35ec1e307951ac6302866d017202dc05682ff04f20c5a352c08b010e135411146898d122d0c1f28b3e8d130fac1f68b8e8cfb0bbc5fb4679864a18521bfc0b9047f009c0fd41378e1a04dc352866d0dfe19e435886890d0a1bec33e823f0c7e1cd211fc5b5017202140448027010e13040a3827b05ce2eac5a68b69047e0cac1bf82d7053a07ec5d3467d8dfe19e409b866d0d621bec13d82e70b6a021404385750be61af42608147065619f45a68b6906fe08e416b8bad05da0a7418c8095174d1af634486850dd21a1424387268d1319e435886888d6b0ecc359c59707a51ac633b873e8d37137c209467988fe1cc2336c2c70e9e19b438b86790dfd1a06195837f196d19e604280890d3619e438485770d021bdc17486ab0996130438186850e0d1aae2de86528d371a042e0869b0aea161c37d82e90d121a1432984cd09821c7234dc08501120a5c12f4699810a022433cc5850cf119b633687168cef0214043869a8cdb0b1c3a786990cee19b2343c0bb016e022c04384f5044519de33b86850d1119b6358866d0d560a5c34346b1817208d405680850112021c5a482971746090413c8ba88d570214043823d046e2d2a329c5b50ca51a9e13c831a8d4b02e405b808b05fe000a329c6530d3d19b611a866c8d3f15841e746778cee1bea34cc085010e1a6434dc4db037605fa34cc1170d32122c24986ec8d331b9424c871e8d0b022c04384d10d091a462e38c688d13009400a811a8d0f02140448087168e2e8c11c8ba48d0b114c1104681852e0214044808704b2097c186867f8bee05fa33ec089010e0b6450d83fc8cf307b412f4671854619c41e74677828e1ce233ac5770e89186630c86da8ce7095413c467183ae1b02337c443082504de01280b7026d19b605c80ad04f1076e13481d303f907660ec81db0b6519ae0e581fc8cb313d4058844087bb0f741e8465581e6110206dc0d101b62b32328c02d0c92306c08d464f8aae0f2c61483ce8b2b186c35f42a59a3612a214fc29f0b2a0a921a3c057068d192e02880308c9314942e685b28c8f15042c185850151191606380b503fa006403946438332041c09b464185ea0a240fb41c7863a071c28c463f89ae14b231ec4d708cd18ee08081608c73119c2d6853a8c67114c331463188a6119a317c3e118a918b618f861b0b1d18a630285f88c4f039c052462586f60ca2311c6030bf11886303850e8c2f1584644461386be1502308c4cf0bc214b2307c60703760c62306c2ed04dd182626a815b047517fe1ad8c648bfb10a42bc83f68bf7148c29080308bd7114c10f45d3850607da2cec1cd045914be041807d08520fda296c6070bf114ae13582dd1a01145e26982208097012c0514511872a0e7c5f9450d807e028a282c199020e058227ec587082903ae28b85f50a21011607580450a1910f6196843c89e709e4063843e896f067c09844b5834613d2259c0f304f112c604f817e895f107427a433981fe04c219bc339066e16ca189c3130bf1129614082988947011c0504309861217e2230c4dd0bf1099e17c80c8838f099c0d181c6887b108c62c4427883631621fec66506410fd6017836687d30a0c17243e7883602aa199c57706450cc619983310b650af61b98328856b0ad42d282bc80d301f403443938aaa0e4a1f0c5e318c50f7e000850487470e941d143db8bc2312a036c05500d9025e03e809686df016c1b7436d80b60db21b8c05b06e1) (q (ReplayFast.packedGroup 6 0x181416385de9367256424087a686bb0d7429f49b188420b32458c1cd116125a628f853e9297112c610466f884213d2244c085011602b405d866e874725a424483a31295264e14881f692d325a44d8899292d325544b48483120526c623c848f121526be62c854c9327246423b89809297256c23e8906925704c415a492386ea153247bc26f043a022414848eb8ede120443e4787810e022410e4495893211fc24a878691af235c243849b1215235e3c484830f590a461478291006122e629181dc8dc31b8420a48b184c608b244cc5bf0b8222c244bc32f0599225602b8cb4912715ec440488b912216044a943d98b060f621fbc42901220fda433c57b1121213626184bb12bd0aa619782a8908b15e42bd8866907b15ec2bb888a901b131c25d88329017173429385b28eef1ddc4c984c110791dde25d84c710691d16172826f04d608b23a0c4d108a6119c197804f06cd1cfe39f8815098a20f239fc4cd098e252a306cc730282183239bc57f06451cd6225844912f10d0e1a2834311fd1cce25e84c313210b16144864105ea172c162822b056d1ca62e682ba8a1b135428646c786761b1a393c28905ea09ba392c7250afe15f44334725911616044a742458cb6091238fc71f0e4a2024262881a8e4b131c266892a8e3f132426184cb10191c6e41184cd12651c4e20c850e8e23039c051470988b6057c11d470789261d5237ec335083e0b321d8cc4f07611bd63e7848512491bae0a3899a8dd317242a946e7816a052a372c5c309d21b52370c14b0832105a36fc91709321e3236ec43501911b3e19e814a8d530dec35443d986b20f620ccc2b9020f066408381628d9b050413746258c4a0f4a364c05b00d1158e2468562874711fc24a890087270e4c1d146bd89d225f232cc9a509ca266a315c3590a810d861b081ef83de150230fc3230d7232222eac1d304d208ca244c489091611d44884563891211d43c3455f88fe1e7a2acc577135514be03e86c887b7107432c43a7884a0e9a029c39700a5048e1ca8122834f15e4297418f89be1af20b2c193026101ce0838072800300041ed40c18bc2178c0b3802d02ca03140a5819b0005008e05e805d00c6063c2f080c1004613dc0d3450d82b608ec2d882e48a1717dc2f9850e8a0f072c0fd42438cb6090a281c5f70be6119c2d185da89f7114c31e447184ca0802205c1cb03fd1026141826e876712f41d943df8af215dc4a743b38996132440543a98ab2157c4d443a78722036a1d0c5cd0a3e15221c9c3a107250e8e1d083a3166d0e861ca8706873b158c2b0891e871315642ab892281c303842864349839a07ca187c4530475034e069806885ff149c01842d385ca0bfa115c1d305a5054e23d8481090e25a209cc57d076504b62be8c2a825315dc1e540df961e2c741018b0481b7036c1ce83a11831036e60683a71821025e29a857280a70e3c1c4402389c2030405e805f00ba008c00f85e102a6070c63c847107be1c92019c033003e004c04b84db09ae046a019c05301be00cc11580db027204b4270838308d604a4370413980c601741c984e100be2cbc5728b3309f611b439481298a1e1754399849b0dcd036e03183950dd20e941048bf48067036c1ca805301be036c09486cd07060304057806300c2017c09c8b79073e11b40198be68273037c06d806300be04e41048b7e8273014c06f80db02521b341c180c1015e018c09c851108da00ce019843e8273082406d412981b6037c0318061072a1b3c5f140db8706018c02f805d027200dc5908ae3070e2c7c06d81290d9904e6366805301be13841c180c1017e02bc031805f00ba004c010843f061e063c58c8ae508da181c2fc85130b0e102437e822d02722b62187c0af0706030421f84e100ba11ac1c38033162e181c02e8189017e004c01085f90a26161c20486fd045a2b5c09cc1390e6900ce06080bf017a017406d8297080e098437e86070bf200cc674818081bf1c440298383018202bc031805f00ba037c115830f16422b8c1c38b1f0886036c094c50b02510c3e031805f072a2e0c23686e48457018c1158395074a2ffa096c06300ba0e541c9838d166d037e029830f01bd048e1cf83a91821037e270830d0a26025e1c186e080a7014c1ca805300c6025c37483a50e122ffa06dc0c1015e1c4a04bc053073e1bac04b85030c0e00041c180c1017e02bc031843f01b6037c2888c3904f1037e031806104122f9a06dc0af0706030421f86eb00a6025c2818607080a00042fc40978c0e00041c180c1015e018c1cf83a5181e305c393871a80a71bac1c1806300ba1c7c06d8097072608ac0968b2f16660e64593860700ba018c14b8b030692017c5728b2f00a6008c00985190bf214cc186836716320f8c205858701be2b6401d824100d21b7c09186fc825b08ac031805d07261c7c06d838300be0e341c38ae7166e2ca4237860702590d9630f8c88825b0d2402e80bf0046004c01085190bf214cc18683671636102c2c386fd025a2b6a1a4c0230026119426c83648457018c02e8b21071a2c8a04bc6eb0e3e018c02f805d0a12025c5908ae3025304a457a4097870603040578097087d06ce59983871659025e375871f012e0a5c283850301b606cc61a805d00c62c0c0308b0d017e02bc2c3827904062c620d9c0bf015e018402e83871616) (ReplayFast.packedGroup 6 0x2694246897082570614237812a82bb0574204400d868e001c006836c840f081c5ec8be5040a2c92103c213041a081c57f4213979a084c584421185ca066c0fb420b938e1eaa06fc0df0422085410580df0422085457e421181be08441098207160d082e1058af8870b0e441c28b2c8aa3132c266892e872f160c26e835f13f100762b0874f003a02ec01480ab0aaa0b1c2ee437f8bc2133c2fc423f8b4a16bc2a440db8aaa0e5c06d4215841a08541098bca803b08fc00e85550dee1d2a11fc01d06fe15541d0401d8aaa1d2405d80b9016e0074056823f0a990fa652b83e9159e08dc56a43e9847208f457e437f86fe1d0a0d8c16d03610dfe1f485550e8e17241bf85508e8f155437b43e98ab61d1a043c089010e0fa252bcad315f6090458847438ab61d0a52ac5a50531287601684590a2e287410f48f791ee089c4c948f78062057c47b42918bc6056c148817f141609ba528c5850a5907be2c2836303dd039607280a2901b203441d84c11321293e17584c706452936037831c949708940fb464f8aee193a524c15b0e4d0b2e16584a8948b06ec2894407880e012a4b2c96509321e92255c48b09261f0215fc5cd057d0ab619d84ab0295067e4e9803082130adc15d819f021204c20eac5b30aa607541564a4183ca16221fac01907e90ab613682ad03f528f602380a894770a1414c4a398b0a07b43814a378b0a14f251ac4dd06be119a356c6ad079512be0ce84ae81bf037c51a8209040a2f5251acbcf041e2f8230ac5e10c29189e02486268387070c19780029467013c2334a318b821a7a4e5c101139528be5178bd917e2080c5f24a2f945e08441038bde945f2f4c1058bcc945b143c0788512945716e42658322935315844d445958b2a163a4d4c55b135108fe11f80c88db704fc36d4a29852e0c72512c13f02762b82511c13f02762b7244bc02906cd05361fd8896818303040a64a218bf21014079843e86df0c941b74035806a01b242ec57b0aee217244bc419112d286e00b8a1a943f09ec16b43cd879a174a50ec19d02c1286e01683669433161429d426983a609a40fd45078a0e010c0598c42883f107c19a80aa942f0134035486f90de088411d853f065e26c2389c4eb0e26087a437c5ad0476088419e89b08ecf21bc3b5848b0ecd21be24c849310dd1dbe435876e942b137420b4a1385fa0c52508c2e90645283e2da82e9099a187a334c2c10949186633484a88b8b171430c8c6c82f305e40b14a0b861617e2187c4d1061d0af62bc82bc9413056c2d8826e89c7051c271438b8716304a2cac595079d273e04f89ce938b13544e243618b0e0d82309c5830c25069e26281a693eb16144fa463189a218c20b2c0ff02c919460178650823f015c08f4a07851e07da208c0571955001e02b8006881f10442fb840e8e6f16dc39b4a0584ee09d40644a0383be0f2a500c57912a527fe130825f04ea08ca4fec4e518d927ee32082f504920c6a4fcc085011610524fbc5af0b420ae24fac52303ce14f24f8c03d01a523ae1408648910f23ac44349ef86be105a4f6c08701120b92257c1a304dd088e257822293d707042a6426384c608ba4f4c3030811279e0cd8c7693c7008c0bf808713c60404679804f00060cbc01849e584d608ca4f1c02f0056178463b8c99018a070e0e18002896f0aec25b82b693c309b40fe466f8cde08824efc2e7196d27761eb840c93b726c411049d98b9a0a342d948d7865a1eb224ac49511ad042615d81090b651ede08680308f5b0a141438030851b0a2c14680308f572c945f8820917c91a6e04f869a8f0b1eac3db84e90f59158e2b1878493af13540ab82208c47136c31149d3820604142d949b38b7a26ca4e8c19709e9271e4e38bdf041a2c524e7c4df09f91b9625f86e4939b02640bf49cb88b608ea4e3c20b042a2c22483c5790ca5099e17b826690fb136c29646f58dea262a247c48f08f2124c3d9447788ee271a248c90710fa124423d891090d721ac23c84930ed121ae43584870ecd123e4ac84870f4d120e241848f139311e44874483920a120c4ac447793921ecc23b878c9393124423d890e938f25643d384851209241e4ad87a9090a241a43ec78f08ee1ed22cec59d0ba51dbe43a887d08f61dba148c11502b60a424e2c15b04410a462d88685052208824e0c32d039126fe25e84c9128526f62e6854a9373181c2c485f8936f26e419049b38b86171445b497b8f7e121c4bd47af88fe12643d742ff8a4a0bfa366c2ed0d9a12a2162c80b00610a9608b82a5058a27124a5c15b04dd1836274860c921701441b3802f03e50a9608b82a48c1b1ae435b8697183a183425442c5822e0a9424589c1054b0a944d282c5054a26fa317c57f11210b164b882a5858a1814163862f12fe05040ad811702ea26444b383190e660bb41524901858622d62b485dc854b170c22684e9054a1802162c62f02b6045c4de82c50c0a0b1c3178141022e05d418c82ed09ca22d436c8697129626ca45acd0918da22d23d5c4e509ce1eaa148c3d705211ab6356858e8dbb10b436e479f86620d9a354c6a9079518be14182c70c5d1e163cf890109021e123c4c9b7121611ec3c449c592ce270e24987c2938312643d349bf891a1f3a4dec95f091a1eea4ddc41906f126e634a84a8936f11dc24887ac8f3f11f424b879e936b))))) (q (q (q (ReplayFast.packedGroup 6 0x16e44b641538ba204ae0a9855e824f016c66740f98bc216cc067c45b08b200c2065c58d1781001648c85070086310c059866b1202141c1608004801317bc696825c800b141c0218c43016619ac2e680ed016a02c4056807b00de01c400381cb00ba0014004836d0ace150c03582810572040467981d50062306c014845906760ef416e825d0be62cf427b8515019d00260218c43016619ac056805d0012040417f40098086310c6408507016619ac2e680ad0396067c1ba8548800b01e400485070086310c059866b0b9a03b403d806f00e2001c02e886900d608d414082b9000a032c475802908aa0cec0c7817f09b62cf4067c0cf0d12270c1f78b98819f054c34d40cb8a0e010c62180b30cd6173407680cb016a02b403d80710396067c2a18b91173a2d145b88b6d172e033c01e81830d91002603c8008819f0f8c34482cd171a0fbc5a040798a0e010c62180b30cd61734056806f039601742a38375051a0ae4002819e801315542838043188602cc33585cd10d208fc03582b90a0e01ec037807105ea225a003c04300ba0eec1dc83af000e00742838c43016619ac2e68281019e002403c80ff052e162c5c240798a0e010c62180b30cd617341dd800705020ebc067838300f1033e2d3854880f304742838043188602cc33585cd053601ec038801d07720174004833101ee274c08081050a3e01ac14b81110bba27dc03c8587019e11bc1b8867b18ae04ac07c8b9e819f0f8c06580b5019e08cc25a84f917fe10ac3458cb11786061409d8126819f145c62480671802158432c40a790121c1c40a407d97de11bc5be4007875e0ee403e80a7038604ec0038c1908de04045dc807b16ce05b40868758800f070c08080f700fa029c0c2850705360ebc0938cb10c9a001c5d984ff019e01ec5b141c3814e141c14d807d075e0e0c0e182af1579070e28380430386310a157c2af0cf6315c09542af88de0dc20e1c1cb00ba02b405989b71155029e28381c3014e2e2c6578b88814f017415880a701fe0abc1598aad015a00220e1c50700ba0bb44ee80a701fe0abc15980ad016a070c00449dd852e2e224dbc5cd0cd5246607f8d0f026101f61d78d231792291c02181cb00ba141c621807b053602b405980cb169e19ac03e85cd115603dc07f810116e22e84237818719ed22ae14a864a912f0c742f985d504b9065e28c81970a1d223605a89b68e2b16d438a48698ace0e820cfc05d0082067a427c4cd0f211c6e38d84cb09922052405c2eb109d1dce3b9880b0ef211e43ba480b88f6124c45b47738ee622ac24388ae8e270d2c1d24703892a2464240878e8dd312543da8911092e2602328c5a50b5e152a31ac63512a2160444646358afe15f4434462f8c5e26aa30cca350b5a184a2fec5b70aee284216bc6670d2e0b5c2cd8c208bd710a42c74015802a225a248c5670e05034630c8a1e80d3034403444838b4a16ac2d881d882cf059c110438f85de34220a6c2ef18d9033e0c180ce81bb13440a6400781ba001a095c13b02550e161c7838487af0f5c50e43a9899e1c4a0c8c5e313c5033630385ea806b033401a417b82f60ea20bac1750321101e0738406805300a432843f7898e0fda1d2c4d313b90a2e2418490836313142fe40e38516202a025c0e30095033e06781b0873314dc2b786e90ae5063602b818d0c690b7616e838d8202279a1c3c399072a0e341c38b2887330e941cf8399165d0e9660683a5164d29161ac840c945b181452c43bd877a0eec0c7408181020b6207ac4e705de1b5204cc09901e926de05884f48c8b065c322495584f61a420e3c60709b6071c30749038982051c4db466189b6198230fc5b50c3d17ae26d8a44829b18c40a685ea8f43049459e4789945a10fc287465b85d60244266865b048d158e2b1878912061e842428954810302045294a5b8a6615ba52cc2c7053216942ed4a5780b633424e3c2eb05d2216a46bc06311ad059e0b08167033a087a4e1c689171925d619b8c5892cb0064015811a92c7181c1f34679810619e2162c28111d60b12200c5fb03da10020b1c10102c51c460238710832304040c881628753038c051c047014500361d4800c925f24bc4b18af3040a2efa4b1c20f04062bc2497cbbd15de08245dd491b8056005c0f947ab808601d23cec5fb0a7d04e61a2813886bb147c2b3835c8e9717d420b44ab809a19a204ac28105820c5c18c8095056d0afe11582be82a7054c10684930932255211cc4ab12c908de11c8b5716a208dc5aa47478be60c5a3a1c43318791b6e4ba84e7131d157e2af87c50f5211d43da455f8abe270c3d0455f8916157a34dc7910f2a122c3ce464598b613d2306c5a30b620ae20fec0c303f911b603982b884271b6c109424585d6160404884cd048910062c28540876b11343064389854611b4636424181ce02820bec5870d35040e14c8103008e05f405184dd023508f620082a882f304040bc423984722fac11e8bd48473090411c8bd0801b0e2448d40098396192a003c18502760e34237800700120032003c13b071a001a1b6c3b50a8a19140e24007830a11bc003423382960b34269823a80db035409f806c800f001c1b641d983b208ca325c3310c950ab621082ac891b159c2c286fe87231d5c3ad848b0ebd0d1e026811a842b124c24c896284272bd409e8b6e841b) (ReplayFast.packedGroup 6 0x27404d83d504ce10aa053c3b3014e133426089288aa31bb42a8865a8bff17fc41084c9102517fe26584cd1261029e1d985ff014d1bc6174855e8dbf207423c88288db7115431e46bd949603220acc1590061192e36f864a89cb1b6c27286bc8c97192c40e46ed8aa2207a327c64f0fbe0ba442b464f85d60b9c3ff44ff98aa0a0c27f4215842a193a374c02d0036046a0cdc19b0c751b4636884c7099a229a36fc4cb0992203a1a3c34705311b76249881a8daf238c243877e868f246c1a346d18fce13143f646c98d92228c26687e88d93132c26487e68d8b16fc2e088b2873712fc262898e86c70d8c1aa803081b70d5414285a080a7036c0298b2707362cba359c4cd09822292348c831097e203a345c4c1127d1a2646b823e8d0315ec42f459d81860be42ce467383760a9229fc57b111d12ce00e85550a7e1484339426584ca12ca002c0050a7d153e46d847f11b9010e1d780430a9d19ee3348111054d19ce29185a08cb71324408424584360912327c7bf09161e8a326c02f003607ca325c4cd1259190e18784210c4518e60b282b48c530a04692462388a613440b3c1670202088215dc33905750c660db83188bff12fc40c42bf85120bd43938641020e0afa2fdc5e108a616ca002c005078500a600d80288b4304642d045d789ae16b42928a3306ce18f2236c28908da09ba067c26b019e03220ccc28905ea066439345c58b02196a2d0c111006113b626785190a2613b413544a1899612f44184343864a049a14fc0130589085e07f82ba811b0bf4064407580f2322435c83810d4601d442e891d0b7a0a7c08b885f100a0d0c17584cd11fe15cc13989210242078c2ca8217048e0d0421281f5011a27ac207434390be1634402429f93922412148c101023501d61488c890d72247414585b50bc615dc03a8323049a161c4028a2b098e241448b860708c1093647f84cd100901d614585e300ea161c09a86de80eb17a448e8c8906861b7c14584d712c624746448577113e1adc32e85bd050604642b98075049a174c17282ed0c861e344878691024a166414f84a115d50936128824d096309a406f43438d721a3c35188ff120a0d0c35981388523168464486b9123a0a2c2da8577064612e425885c5122e175c25d8587013e0a4448945d7922e131447f45c5922e130c48244b1837612c408b8904896312e425e84c9122623fc0ad84b08b43045c1d185e7017f16f426d81bb0c0e02fc2a182710b2a109428c40bf85da02fa1dcc26707710b5e17482ef13fa13940a382d70db1163617587368b170b9c39b43ff813e137c0bf428b85160ffc48f88a111a216dc2bb8517100e0ba42af89150f1e24442a3c12504f60bbc2a386908a130bbc60e86650a1231b22a3c65f0b8a199c284c4e10a12287a28ac12509d21712284c141061d0ffe03c889f0a2e233c284828b05de14542a385e108a61344318811102ce1d041ff852d0dbd151e2bb85468abf051c26086808a8f09ec2e08c8906ca187c35c86b70cce307432e8a1f0712127c48445098a2e14222a1c6071a15145e08b828a8a2b1e2c243890c8a131424467450d8aee187a284c2e91009071e0dd8677038e033205fc0bf06c9141e04887a089ff058c1f04483824a2e221f6c3410c9d0fae2d8863c8197032c5e241bd837a0fb41f583e516b10fb65fc83ef16b506f65ae8c0307da2fea067c1bd0a31004e00980ce838f004c0e3446b80261e72200c01308010bfe00982fe858b004c16244598026192a215c01311ed0f3600989d88523004c14843bf802617ea1dec01307990ee60098992874f004c50242678026099a1cec0130f590e6600986dc8563004c3624029802600a2153c013185d032600980c884d7004c60f4031802600c2104c013183502f62c38628815f0b9c38a406394122712030c5b11389017e38186e880bb004c2868609044e033a019c2a704d1008e1a8861c8043004c08987b6803f07e44de4013841228b410482c70066007c0098718803f004c10488b50e55004e10480bd015e017c02e80130da2007c1098117037e008c010870a804708243028013015e02f402f801f00ba084c08b81bf188e176c2d1863d0b42018c0308398803f082430286ed0bb5004e009873d0412139c36b4013803e004c15882090c0a008c2fb84d704d50e2e2c18134870b181c6704371822e028205fc4e10199008e01180bf015e17e4339831c86db0ba4481433b860a17e216ec58314890ace139859484130824378429b8c6213da104c72f090e1d3203ec29701bd0086011801300be017400f82130376181c08d84d70bf2018c0308021024a0a6c5bb8ae30a12081410483c116e601f41ad825503e50ac60dd811a855f24bc512813f0276288c1018ade8537018c02f8b8308d62e1a146c5c90bb509ae011801f0026188c08d423389ae143a0e1c4c1142106e60dc89cc833f0b9c17487e2823b047459b838b1831063e1358482823b0e9c1c28b3281f3212417587e481d715ac1ad85d70be617d431c407f8b42168c2ff40798ab60e72021c0050f5500265b08c1507da3032003c07f1129001614b85070086310c059866b0b9a03b4056807b00de348c002811d03960174003836d0ad2159c2a1806b052a0ae407c800903aa306c095806780ce03aa003c043188603b4002811d000e01e41df41838b6e)) (q (ReplayFast.packedGroup 6 0xde42fa8c5b0639012e0f281eb0116082418c81c103da0a5461b85490a9a173468e4025804a07ac0f281ed08ee022402585ef0be6161c00a8a1b06ce0824162832d0a220a342b9854c8097079423b80b70c0e18fc18e83171952021402583510b4102de0f281ed08ee0a342b981bd051a07ac0f281ed016e0d9c196839300bd02de23280b6811300940f581e503da11dc04485ef0be617dc2c38747063a06540df8111052a140c31e85d70ae6168c08e8548837f07ac0f281bf015a08242334089804a07ac0f284770112021410484670c3a17d43ee408983da0a342b9807902920a5408881eb03ca097404482090c9209a4105402583d607940f684770492095413a827719c618842ee8079029218fc01281bd04aa09240f581ed08ca0a5418484130ba61e7c1b385cd065a14ca0dec43b080602de1a884890b41009623b85dd00f205246718631082a10ec0128143016e084c0de830709e2174c2e3836d892a0db205bc63100f213bc3c28c0a804b11dc14085cd005204442d08c53023a02dc1c38025037e084c371441589ba1052310c1ed0ae60a36302828c8bf301d43c745c7913a23342e3867c87df30245fe83ef16bd171e47e84e911f514ce1c9828a8a4f0b1c52a86c2890b31642428c5a8a4b2014487885f0d02227c49282eb0b8e194a289c2e90e05144668e8c85062d125e05980c3037d10fe06389ae866f0924458427983e609e401780b5135d0aee14081b38b9a0adc17e82810b9a0aea08ec33718a625d2029c0530239048e09181b2872b0e7c1ca8511041e2f6a21ec63d0b52168c3608497070d0f9e303830d1442107428942a98c4210f41c941c58582135c303857306be14cc296861507ce0aa40018303190e071421f851889e7048c59244b18582021c33640f381e613ca257c5890962096224bc4d7052625d4242c4230c41120e4c384e9132d0db61b6849708fa1ed21b6c7c5090a260218cc5250a4e168215fc95b024a22ba0e2c0c719dd066e06e81c481e303c422040dd8dea1f3c4c5847b090225c44d280dd03361e344d6419b908e0b0437585751196135c303874f135616dc18c89ad0506066c08c86310c660d34110877f052e1624215852b0a4e0774181826d09d9066e26b8607057e12bc27b84310336146215fc4d70c0e144c0db819b82c627a206ec6f513161f3c24089a50c0e11ec4b888470e9e037433484ab0502044424189ab0ab216dc4d682ff0b9a17ec4cd844d09d20db40cd88f902ca27ec15f448386b61b6c33d419b82220a04255874f135615642db89ad05fe17342fd862913360bd41b688f881bb1bd44c587cf09022694303847b12e2211c3a788cb02861bac09280dd03362e1c14184af0bf212cc3c384828bf331542fc86310c6629043bf45f998aa0a0c0b185f909fd0c6642388f90e160ba42af899a81bb1384274850b01ba266a0cdc84711f21c2c4cd814716d2066c18c863a8f1b0d6c2b3829712d11bd616388b50c0a28b4623856b0bb6168c2cf87cd13121d2423d848112de268c331863d09ae1dfc520852c838b071437a45f984a20b920e2c2c70c0a311c6388a2d0bb611dc0a1859f0b9217e43c6856f0bb604642e485a30a6a14dc0f68a350f56185421d80a903891e363d9878d08fa1f0a0e2c21318b607141bc8387037a23fa3dbc1430d822baa375c4d70c0e258c30a852d11f21bac097448393161f3c465814309051e1e29a853307d70fac14c44618aea118442245f9858e18142ed85c90b46311c26b863d14b617e21cdc39b128212ec4a3475b8eb6133425f87d88eb71f4c26088648943128426684bf0ff5128646984c10fe90c3e250895d09822072110c453061e0cbc11046498c920bfc1e646b38d661f9c25f87ea8d6b1edc26184cb1075198633084c909862522347c6a30d1e1ad23acc98d098220da01fc03f008a098220fc41f078111660f28458851f0a3c113871985ca08440b1430f88a6276c18746a5854a237234cc3970c321c6451a44018eb611fc3ac439d86b6100208ac39d0531043e08a810f077d19e664282690ba5198649884c512cd0ece26583b28803044408c840080eb174403a405d8d4a01721ebc6070cc1007e293801e80ff15ac03f42db89a60f5a0c8c5f10321060e2da8182831f0b6c0c743898b860e221dec2670779160602d867887ef16041fb44018d321002215c78708551f8e17588728fc31f84174880a8fc31fdc17387d48fbf1f7c17582e710011f4617487d08fbf216417487e08ef71dec23c84930ef91dee3bd848711b51d4e3a984870ff11e6e4ac83b512bd190e3cd84cd0eb90b3631182cd018a18ec32147dd82f60c723cfc1190f3d1efe3bf863c8f6f259c26388208f5b12ec26388308e671ccc3d647af8a3204aa3d6c84d12cd1e8e4ac81250f4d1e863f884cb11591e763c58833097e204a3c5c4c1099a250a3bac7150b7e170444c84990ee91dfe1a685a08ea31f5c4aa87508eab119c3a6c4550b4101c60388a4c8e831d043fe82eb10a91d0617382e90fb9001628f89bb000a153239ec7af12f51cbe41484cd12711cae3c88487124d12ce00e835b0c7a12cc38cc11108aa0a9a385c6310c66114c1d48623069a0b32381c44d09d2240a376c01d0aaa1a2a348c1f106b91a2e11f83750739196e34884cd0d150ece2648754813b134c2c38417081a) (q (ReplayFast.packedGroup 6 0x135c0e784d70ada26a40a489b884030804118c025060e0372100c607004a08c408c84b306b607041df8c7b1172150423082b3040108c61fa896504610fd6012811909660d6c1df85410aea08bc159c0c3018e13dc28584250fbe009406e85bd0e2a0acc3ad41cf839e1b02105c583041614f21a5c363110d01be03d806f04b902c60b1817501621a9a15fc42b06960afa105c62b0ae1042e3a2820b02150fae1418718864f0c9c09343918722126436e43e98b8209ec33840f981f20b9c3e843318662256a1f3c3e7106a12fc40a43e7899a13044a243b18ace28e21d2c6850efe18c21b6c36d0dad0e5634885670d150e4e4c2847b0f910e1e0ff840b14750d9e200849906cd0de6135851886db126423f877c86cf121c413436386c6126423f876886c71dac243887686bf162430a435188e20804136830c86630d1449e432d926a024441241cf9a46073c621430d892e0c6a183c0a70d8a1584057c76f0af602bc3bd42fd92fe121c3e142df8f5a1d6215fc587010e174c215815d044a0e641d242bb92e2132c42342a992f204943de42958e6a1892137c2cd0d8e188a120c5b912e105ee0bd87110a31011e37080470482028420680b50d9d071608284cf0389005600a826e85170eec23342798222046401883310ea9063e2c9818e84d3090420642438486132c260886c84b7107c206424d8a9e11e424588e282cf114c268811702cd090e3ea84bd0fb108ee2a3882e84231d141058162841f0d5c50a420b818608b4108420591ea1f2c4638955130d076626680910485074e39e85570ee9073e21c851883930edc28c41c5939626c40b341c1823206520dfc96f0986268a0dec5e10da5047608e8970833f133c384419584121efa0c7c5b70761055641188e110ea24cc4b082bf0122051c59c4137934a139c4c5412391220bac423411d868a254a081c2db09a61a1c01840f389261caa072c6390629036e337823a816f055403cc2f9081101d617383fd13bd017e0cf89c710050146421899711ea1bc4463404b87c216740b1402b88ce17dc2a04025801a009416381c7022e158a010c5230a420082012c517001b1b04006829700be02dc0258477001a0b04012802b02660b1c02880790bf201d44508911024a2dd43db820f027e036a028c9f506be014202fc0b7001a0b1c02f8476816f012c012800d016e0a5c00682c1005604cc017801909620b1c2358079051617e403a88a1123e24440928b750f6e083c0f18b8110c20c04215828e816f003416082c7009615c4012857303d2123423b861900a30934292404b801a0a5c0068025058e014405b80f301ca0fd403c8405029204d402540e580a203cc21280b708ee0094231828513ea0d7c291853d108a066c07285ef0b6616ec24d859504e61d8a079c0b708ee00340288465058e0aa402540b788ee003402882c700bf012c16381c480a30094017802b0032003425882c708ee017c23580790096048c26b84270c0e01441c9405f804a006400682c708ee15cc2b8848d0c3202a40cd805f03a615141c380f3072a126c1f4876280bf003416386ff0bee11dc2338025005e15cc2b8853100be109c21e804a80bf168c2a94025801a009402f8297016d036e5b8830d170102de23b800d01b612c416382c1022204cc1b180b680bf003414b8477023211dc00684b10222009406d82c700be01e40a482c100620cb41a88393080e10ec23283e7095e14b202fc477001a0094258805e81cb15840cd40db89620b1c02f8572816f01e42fc8075114224440928b750f6e083c1028b8105be2dea012c00d08ee12c43a68024812b078c2e24089899a1632029c2ef04f61452012c00d058e11dc31e804a801b1b04006401580e60ad2006c0150cd211dc00680970532014c06d802509ae16ac29682850b420d442c44053804a00541f5847680a3121428c4015801a11dc0298089012e02dc006808908ee009402980510c0e14440f9829508c6074461b8c5d00f205240e785cf002a082a044c05308ee009426b8111011214dc29c8355054e14b400e8148811311dc006802500a6181c637857309ae242c50b8079057605244e0852d080a0e4c490405388ee0094303800d0222022431e8455012a025c1538052812f021c09b40538c7a11542d185ad0c0e176c26b85a90a5a025404b85110a96072408c81f300f20d240298589004e10dc21783b909e60a2a04ac6070c7a168c22a85ad0b5218c426b829502220464084809503960bf462984f70f120e2c0f9405380f205242968589081e07040298075124902266718cba804b0224012828d009502de0f4805f86aa168200ac57303e601ac017843f04f1003623b800d0cd20a642d58285002a07fc02f860709ae1bbc2b7820680bf28b4012c57100bd005623b800d02320a642d580250c0e135c61286ef0029009623b800d02320a6401285f70b0a161c00ac5b1145a119c2b980150d1102262e8819a804b0a6414285a50b5616c462a89ff004a096c0c781d9092e0c52012c299050a04642d785ab0cd209dc16f80e50206194430980bd0ae5003623b8089004a07b42b78c5d001a052431f82550e8e1abc105408983da00942b7805f936a012e1b6805e804b11dc012804b03d6079404585a1065e082431e404b804a11dc025847703ca07ac04585a1065e082431884670c3a) (ReplayFast.packedGroup 6 0x237a079c8591102212c2848872815f322435c88ed09821cdc42c4097812e12ec26087da812f21fc26387d8809714a40a4855d004a012c00685b5012e07940f58577015e06541d280870e021c7437c86f10e1d02be02580ae812f003404b84d703be1c9464486b90d460f2c1a0863d0b5226e204bc04b01e603e4175809710c503e6383880881e700340ef87250096022407981868097157402585c1004a15f400681df0b6a04b41e785990d721a8c1e58341068a03e4044816303ca07ac0e283a5032a1cc404387390df6144c38b41c58d6e19742e0882105d2237c141879b0c2209440fb82ed0f460a8a0b1c7df050616741f0816309f6066e3f1882081f317fc27d879c809700942be800d03be066c044804b03ca07ac2be8c890d721a8c38683cb032a0d14456404b8b1203e430882830095066e00681df0d921acc31885bd07d9063e1a283d2812b09cc04a41878766213c3ab418389ae181c18181a30a320724218829a81d71344110402388aa008a03fc07f01d5000e2f685f10bc213bc28c84331376000c2188d06800b159c00240f58b8603d2021c3bb0085001e0c3800682f717dc12b838d02fd041e13985c4817f14ac33f400d820e157405f800c82a7045c0a940bf822e005c0a983df017d0036083800d02930bf423f84990f6500363038c890d720094006848f0e1605240ba878b0bf905d63ae8487105905263c0848711c90036303800d091e135c0bd8174820f15840a48017129e181c00680170af2041c26b811702f605d44798a0f108105d6012811918aa021c0e0802f051e089c215830104b1059e3e484871309041e00b810682ab05d44f44107872625aa044c18f0e2900363348561001a041c08b81490b6a322435c83630afe02245278366811302243ca8487126d022604483668293005c39e41338f2e120449c4107801a04cc3b381491262322435c86a30ece04842bf81e30702041c2f483f304e6091a083cc890d721d9c0aa857f0d7e186c2c581070d4905562e8871f0b1a0e420a4cc890d721a8c09083450ba2124c34d4133801a005c10a410784e617aa006c0170ba2041c26b800c820f21ac099814902aa041c05f415599121ae443581550b1a133405741558eae121c40b414990d604cc08380bf19121ae43518121068a117c2c687068267041c05f80170c96187c17586de812f124c3b2400d822e025c006858912c5041e00b8724820b17843428453079903fe268815f04410346320872703b6034206ec6230c620cbc16640a58376136c052401585120bd4320822b0029034608382b481630bd44f240af8e5603cc23c87928153131431640a7876e143a02fc35b0ace25a2028c19d0191005e00b802d804a0e74247402b84520ee200bc017022e123a00bc669091e005c62a82830bc6025c2e885610222046401283bf06b61e342a085f30bee173c2fd82790e3208a401582ed05f20c0c1bc84e506c900ae0588408802f025c2e8800d0c3200941ec820b0b4e0e2c11c400d8336005c057802b001a005c01285b1050a1efc2de85af0b4a16ac14985a102320dd437683cf06da1adc60e802d01f20ba417387db071e1f5a016c7250b7a00b40e982df0da21d6c17781e303aa2f5a015c00d002e0a140ff8293023200aa016c7150aba1cf2015c56d040e31845174017801a00941ca82630b5e0a1c1428025056216c4015400d801a01440538017015203fc0688017015203fc4458025020a040438d805f005a12442b385f712d221bc1a080dd04820a5206ec1550f5100b60168231038a04aa053c051001a040408280a7015f05240b340a7804a16f42b082630922159c2fb886f014e02ba028c111001b037402881dd147a04cc08d800d01a3034431a81830e36017c195832305e6075c36c83ad0ede1dcc177827b040a0e242ad8331024100361ae800c83bb014406e811b03ba009434881498b7a052438f86070b120dfa0eec11b004a1a440b3c0a70b7a052639286ab0fc21d042ab869f08f21ae4347834501e61e4a028ca3d02660374028814903ea034431a805f02ce0f240ee873f047608bc1a5423b8ebe08ec3f9422f845e142434183210b6e26841fb8950845f22dc3bc8481118507d606e805102921c940ee836d03a60ba41b341d383a61b4428486b714610776303835e829305242b3800c829325a41aa82cc80a304cc51e814903ba017c31a805101a3226c401878311ea239c42d88d9024a078c0488b3a80a30f9c0288843106a1fcc41788150b6e0bbc3724051936601442db83210cba034445b87031179034613d82ef0abe0aa4151405180a2231c4cb84830b220bbc0a380d083bb03740a4811905fe16f4012822f03ba03e434f86b70cba09bc17482e70ea1077639285bd0d561acc3ad865b094209ec2ab83cf0d721adc1c086670cba287c16a82a1043607d40ee81c106ca078c1398785093e091c4aa832c845f08bc07c82ef04df1d4c1758761090e2142117c7250d561acc17784a082930374012878d053103762e78149045e009406e8263908a16f42b085510fbe1c52117c5e104dd080641788e705ae22da0a4c20102921c941cd89a9004a1f7c3ba80dc840305242e7823102320efc012835b0a8217bc2f985b306a20824365822f04c6323c1864149840200940a4811b0dd20104027856d0789052630382010232)))) (q (q (ReplayFast.packedGroup 6 0xfe41a0803914ae00240708b2e80b7016c0408505176a0d0c5d7408197320d0c5c9405b88de10445d780f702c101561f182e9033a068402a8b6b00ae10440b9800b01f60244040405582d605b400380a3168500d603283e3085213e401a84ef07b6127402a81ab035a06a402d84b509ea2a9c0ce81a105de289c0038a0c80b710842118abf156a020c02d82aa80ab13e401a806507c60f6c214816b0c8a28fa01ac06507c610a427c84e7098e2b2421d8383006a290c28080f10d3a106c20c869715722b0c271832507ba0dba01ac4f908760e0c0d581ad035200d420d841915722b0c1928083024d00d621d83830882195407680e7151e27544f98055006a33c429740b18b6e144a032c0b108fe120403287ce816302f406d80b101bb18cc01240bd88ea25ba058c0b109021f1c2db85770a261ee2058c0db004a037407183d900fe0ba4263896f0b7202c405e88c90a7e03d2071c02501ba036c1ec899905ae02c446440dd81b600941ec847f1359036e07180dd05d2131c27380250216053436c80db0265042e24087990ad21bdc3b840e381c60092077c47b0f31038e06e847500fe12043c840dd88fe254a030c15b00c1036e2db833281ab114c33180dc802b0b0400a40c38586030a002c3d90009034e1ad8162819f13240c740b98c0e033a015c0b9005503062d8810a817701040e7400598be0012056c9ed02b21d12054c4290151028664486b90d2e0b2c30f406786ae10cc31e809d0322114c2518cb300cd026e2558669058208240e5812e8117038c2d0406180c20b92039c119038200bc0f2811480db089417b821c80d31b8405086e7025901660568526809b0154646806c807301541cf80d5191a00e201ec11b009a315201cc03900d900ee20780d719b10086330803d037e00ec2e686b5004208d4022c2c1021900f602281be807700f405781bf007601161ec8024807b05541638025116a06fa01dc99f098625aa010c73309721ad401d86610d0e00f401080c7018a0f540e183a2804312e435a803b0cc20084160804500b21a1c2c3806907fe026c0ab83a680d329242f081b514160c4c039815301b501662c381bd0bc212b41ff8a0b06220594306404589721a1c01086b5008a168c2d8845b0cd2198401d86b5139e178422c4045843e275c27a4021807a0084057815480431ad4330803b004200f410a8044807b016401e8065858e0a3202cc661017a1cca022c96d0986268201fc171006d00f644184c310e100ee44284c310e500062d3800103da28da000c5f10bc2178c01083e30b0a08d402285d50002079c1248537049e279427e841718be10940d78ccb031203040c0814f007a054403440018bc601142ea80210b56169c2cf85a907c6161411a819706b20d4c01f80c102d205bc02c808b04c2053c032803b07f600040d2818b01a5022e2f185d502de092c1018180808b169c1b085e1004216140f6825f0c8e03bc11e804500c900860458020815b15ac012408b811602b405d867702fa273c1ac8442804316140f680210a8207161ac802483870e640be40958b6e02520cdc5d5058219a40e6833713ca03920ccc2f50c820b0433481db066e03920cbc5410bde16ca068c2f505820342098c5c90261064e59e829d16a506462f9874a827b02140458412827704ec09e8af6830f0ec4012417b8b0618aa0bbc603184901ce0c9807281b7135406d412f8b4604ba0b8cc81188504c62b285d881870a042e581310222030c252416382e2058c31e417589a60fec11140b18ad61bda04dca13062a02c417d809a82e3161429181e70a81058e2d681ef041102f62f084d30179057617a80d181a217340cc415592e2130c4d24131850204c40aa81e50949026e04d80c882630a04086815c818712dc357866b0572030c098410d85021294089810d00d612da0aec96502ab05544f08217096d055615c82b703fa0ce2058c25d04c207340584153856a1d1c18a85d502ee0972039c07301b504be2d685b1021104b626e82690829048614483b4823f178414f40f9844e281a06cc4db070a183c0dd80f302f614b41298cf302fd02be02580d9001a02bc14b81c681e706ec303861104aa28a204fc09f0b0e00943038c25037606443a140d98096137c01285d1015e181c0dd811708661eba057c15300971574025409d886613641ab82330c7a14641568cb3081d021e04380250b0e02740438283004a10b421a826702ba1af2025c04b015e05d40a480250b0e322435c84d90c0e3094613861112c604bc33180d9028e1dea06cc8ed12be132c2fe409d8e260272057c175015e14a4025883d191216dc35c86b701b20a0c0128c890eda03cc2f480f911020ed443d40f981f218cc0cd40f988f621ea079cc890d72187c51584c110e618cc44040d990b21f7c0e18a2b01e502be0a480af02ea322435c858d098212e4294883d004a0e0c02583e30c0e10cc07c80d90a3218cc0cb815509fd036664486b905d628ac2c686bf0c36182c1c086a30d6e16f439187210f4e04840f182731856163c10c82470b2e166428d851d01b200e40b88445023e0b8207cc7a10c6622ea057c17519121ae42c684c10a5220f41758a2b0b6e293c01286b7009602bc07c880d12ce142446040f9804a181c21980f905de0d941f484e104661e8a07cc7a10e1622ea057c0af0c66) (q (ReplayFast.packedGroup 6 0x30a010c1170945002601a8008802b156c01c40099336005405785290012266401085cd0089008600a899b015e00241608669001e03643dd8499132100564ca80151336158464486bb005200242da889311020b9c1798999004a045c1ec89bf12bd00564ca80290012005415288ec802b266c0148009004223b400b8283002a00944cc81f103d214d433c8923015900a6016899a8043051443e400f8582066417a85cd08d9002601a899b001e002401088930d5500860148021006200941ec8998806300a400782df061e019c01240218bca00a40078617004a1ae402c802100ce01ca014c79d005200243554029801e00242f285bd120e15ec432400f8052266400486ab0f3a012c00486ab0972185c35c8031001e01ce00488331456257a007c0250866161c09e85cd03820c641ab81f9001e035a014c029009700b40258994806300b4018804b131a11fc4b94031805a00c42da86170d7201cc474883105be00a45084073801215dc40686aa80df15b40394059812e1d6c0338242806301bc018899480130164004899480b3016401a899a80b30164037c0d10095016641982e911d90026004806f005a07b404a82e900b220d204ac05911dd01be03787d905d2214a037c2e705d61fea004c83300120bac4404009850600b400482c7133500c61418017005a07a410840298cd207b433a866903ca12ac04a8031058215d4050811f02ba066c1608669050200a40378036814319a40f284ab012a00c40f6819907be0b6c63882c10aea26a42b68a9f026a01ca04ac66903da31c416085750202044439383df033601bc01b81350255024e48080248123170c1778c6880870d5c207400189b20004528401d8582007200fc58313dd0076252851f0ace010c29d85ef003e00742e6886906ea0242021c5cd094a010c01b834f003e007428f809193a60a9a00fc00b0ace0f6428f85cd0a960e8400f8091075617744b48a1904ca189c11586b1112102462b38c0907b21bf404983af0121024e2b38c0507b2147c29d8bfd0be60f9409889528123147c2b38a9f0bba0f1c3a789d30561023e2e68548811b0cd419e8552811309441a44051883a014202fc6770376181c01280b7087210c413383bd063500163a78111000a115402f4005822200141ad8630800b04641df800500bf0a9c02f89ac800b26b41ad8375000a0cfa041c02501030ec44d6407389de1394605402180e60d9c08b80af046a14a433484ab069219042b080210afe187c173824c80e7078c0b5804b0ac20bac2bf82350a52022403984c705020b0450b804b0366268a039c669009501c617d808c80af2e245af8bc717fa0fbc6048057030a27c202ac13b00a9019607c82a480b7349c18e405595d604fc5b8404f8272165c0674035858e00d2026c261017e096201ac04d051a00d44b7404d945a077c30285df004a15ac2ed8c71051a1d2402781c7009a15542dd85a30c7a135c02a87bf00e6198c1a080a7039a1c9451e84e100b6231441f87c71112141c4a6405b82521a8460e83870c020bb418b85d304e2193c3568c5100b622a426687ee80b705340c983f111a901566388142809f013401a86050bb6168c1468025009e198c02a8966809f0134146804f128e12043cc404f945a077c30285df004a15ac0268035051a31c40278967117e267408b85b71072050c03887c1020e049410988830c8a07945c383a509c9013e027804c80ab12043d2404f851a12043e6404d806a18142ed85a3051a177c638872d12ae009451681170cc6050c3d880710ad620ac49d82131306025443c81e500e60e944be864518b6139421480f1180d00d614689890c0a0a342ef80250ad6269c302828d0bbe155451681df089215dc01a80ef00730d1435480ce806b0a3423a845d134618142ef80250ad6176c2d2859f038e05dc1a3400b891e0524012800b02ce0d6c31e845708aa005c01c8487006900e637982a6806b1cc4153400b801615842868025007200d40a480af091e002c2b085e7009a121c2df844d1a320f3c1b280a102421e02026c731015e19a408b81c1105a0794175887a807300e42478631004a0d6c0b3856119121ae43518631009e1a141a680eb020200c41ad83410ac200340f2883d140500e606e848e8017002c247403592ee121c3dd400b822e002c01a84870f7613043ae4035905a13044bb400b804a002c243848f0c66190a005c00b105a132c4ac400b8d0a18c431980d5009e0d341ad800d01fe00c40e8872f009604144c4400983da0a62003c2e9098e139c2e184f908fe01942bc8429006a144c36a8a1106420ca407a8c6b090211f417886930cca0dac1b981ad034e00240058141059e05b400380810362111c22783c907a2078404986370e7631c4382400b898e01942bc82e9006a0ca41b5817309ce131c0328579085213e42e182e9006a1b5407a8c6b09020bc4190866506520dcc0d681a708fa0dac004803914221a4c179816b0592023c048804d0016015402d808108d2020c2828aed05a22ec2041cb9505a22ba2040c473064e0b8a02dc4e708fa170c2cd827d08e6295c2c082bc80ab114413f80fc80730ba40b582c9007202440b68bb70a0a2e6c005c18d0822195c00580fb1a0a0b6201cc3e307f22d9401c80e1166900261f1816b05920f6c446805509ea1084211805b02da) (ReplayFast.packedGroup 5 0x1f3c013c47b1315008e0058283004a00844d285e3112200141c5897110ce254c2dc82730046211c091810703b2077c10d89ad05ca0d741484023801600844d28025000a181c33984db00be1eba010c00b1316002c24087ce802f002c4238007934a001c4c5400d82b601b44a5806300ca16c42d285af03f6182403b808d13a20ffc4d84003804a000c2c280350046124400b89ac8007181c26d80bb0006150c06681a3004a06ec01a83851882027c33b8023001a1f3c010826b04da0aba011c003052e0e12010c025006a136c0dd80cd0006150c1c280210306181c3d740218006150c06681a3004a0e1433b802104d609b403e4021804a00d400181bb004203342a189a90046068c33b809909ee032413680f301bd00860018543019a06ec1c28c410041008e2a181a303760e1430380c709d60ddc11f854d195e016c019804d02f20b4a010c4e105da00d402a83650f9d000e01280210376000c066402184ea09dc33b81bb09b614b412b817f07ae0144066401f823a26aa00dc4530c0e133c01287bf02320ea400d84ed036e02e200dc02f016600aa008c03d02be05d4065400f806a003c00f8011015e1a6439e4011803e045c00886330012003c3e7801b0902080200fc01f0be6161c04e401f86ae18f42d48134803723c446180531301004608b863306ae006c03380230b0e004200dc00f0036160c00f80af0e79007e00d85830f9e26ac2db800f0c6619641ab81430eee161c2ba800909ba119c22385b1018227b438c8019011208ac1148c550246129c19483c906fa12a40a0840900f227a4180839900760aba00dc63306ae008c008c11909ba27e42d0828f00d1003e0078011085a10d408c81110cd20b0434c81f3142e009c038892b19ba0392007c011086610d41ab84dd0b0e27e408b811902220e74621801b0cd20b040f2800f006e1d3408182c5135201ba00dc39d0126030a008c0110b0e083c03d835709ba096c0088587041e01ec26e835701ae006c62f83c0803700442c384dd06ae27e42f084530e26022a008c63300461374008801f05ba052c05a801b00920dc200dc583072e0d5c26e817b021e011a008c023002200a41ab801b18be052c1e180c50ada0ce414084ab0cd20b0403587288037008c1ab84dd081a010c2f7801b0042021404d4021810a022a00dc3570086008c00880290ada0f0c05580b500410046014835709ba01ec00f840f0022052c017801b0c9a310c059822d06ae01ec207814b0036246469184dd08aa0a2c63086cf18be007c04789a9046e0b0402b4011816a0042014c3570cc61154014804100f6310c373840e805301fc1ab83c70ad2))) (q (ReplayFast.packedGroup 4 0xc143e781ab002100660058017003a26ac0ef89711316112400a40138016006401283a500510036089800b000e00143a7800d00c227141138012801b002c002800702b6017426a81b9000629243a7842104ce00344d6401d800a061c00589ac802f002c0038005140215640e28086800f002c47c801d108e0ba400382bb12e216e42f08005003e0c7c194836906f6005c30380e9099e254c37789ab0ab6013a00fc00b004a00140408558803b002c0028003000e08343e74007822e002c47c8847000e181c3858024800b002c01287cf003a00140138970803b002c4d6800b0e9e007433484ab05820a042e6806b12360bfc01f8108803b007c005802311f2232c13d87cf003a211c012889105ce181c4c580910cbe199c65b847b028e25c43858008803f002c00f87ce803b002c01287cf0056001400e820c8057007400fc00b112226ac2db862f134a009401188f905ce09cc2ad80a912a6003e007820c803b007c1eb800b10ce045c4b885b9004a224401188f9086610e44a980a50992050403a89ad003a232a00fc00b022e009444889ab0c5e078c1eb84250866156c139801f0d59008e0058021134a181c011867309b6017c28c40238016211c44880231356078c2db8025004226943a7802b0036003c1f5824512a500ae005802992e2) (q (ReplayFast.packedGroup 3 0x25c42258014801b002c00280830016001c00480250e9e00440028003051e07044b8844b0bc61f3c0068953097e19a446582831356033c3468013001613a44c540138d2a30743668c6c8023002c00c400f822e0832006c00b000a03a40074007801600142f080070026004400689530b0e134c0128c5506760afa006c00b0022003442384cd0cd2232c0038017003a26ac009855b003625c4148811b068a1a3c20486d905da31b4270819f026d006e005801a8023002c008801b800e1d3c00d80198f9e2694240898a8023002c009800d108e001c2f08005004a00644a9858701d2134c61c82bf010e0c244d2830b05f2) (ReplayFast.packedGroup 2 0x35001600a40058005004226940008003108e009400688f9000e00243a780d3131602c44d5400380160014001800f0f9d0006005801100021562008c00b1401003600580190016001400681ed135607940f581df004a178c00380090e9e03a4500819512a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21422 : (runProg 6 (evenMask 217) (s21422,get4 s21422 0) p21422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h20 h28 h44 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u32 := (R u96 Z1606 96)
  have u108 := (R u44 Z2242 44)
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
  have good : Claims4 f s21422 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4975 u53 53) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),Z6192,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,(R Z7751 u28 28),Z1957,Z1957⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5288 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6488,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u44 Z2249 44),Z3670⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5663 u107 107),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u96 Z1637 96),Z6798,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R Z2478 u64 64),Z4328⟩,⟨⟨Z705,(R Z5800 u107 107),Z705,Z705⟩,⟨(R Z1817 u107 107),Z7246,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u62 Z2792 62),(R (R (R Z4822 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5017 u53 53) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1047 u23 23) u53 53),(R Z6256 u28 28),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,(R u71 Z2018 71),Z3351⟩,⟨⟨Z294,Z5452,Z294,Z294⟩,⟨(R Z1363 u28 28),Z6572,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2304,Z3775⟩,⟨⟨Z499,(R (R (R Z5698 u51 51) u53 53) u117 117),Z499,Z499⟩,⟨(R u1 Z1663 1),(R Z6841 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2541 121),(R (R Z4573 u53 53) u117 117)⟩,⟨⟨(R u71 Z749 71),Z5841,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1834,Z7305,Z1834,Z1834⟩,(R u121 Z2955 121),(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5043 u53 53) u117 117),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1088,Z6332,Z1088,Z1088⟩,(R Z2080 u120 120),Z3427⟩,⟨⟨(R u71 Z329 71),(R (R Z5490 u53 53) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z6656,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,(R u62 Z2358 62),Z3864⟩,⟨⟨Z599,(R Z5727 u51 51),Z599,Z599⟩,⟨Z1712,Z6911,Z1712,Z1712⟩,(R Z2611 u122 122),Z4666⟩,⟨⟨Z811,Z5976,Z811,Z811⟩,⟨(R Z1866 u108 108),(R Z7434 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z3022 57),(R (R Z4884 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5256,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R Z6412 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2161 u10 10),Z3575⟩,⟨⟨(R u71 Z361 71),Z5549,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1496 u94 94),Z6753,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2401,(R Z4002 u76 76)⟩,⟨⟨Z646,Z5766,Z646,Z646⟩,⟨Z1757,Z7017,Z1757,Z1757⟩,(R u56 (R u20 Z2684 20) 56),(R Z4770 u76 76)⟩,⟨⟨(R u20 Z868 20),Z6052,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1923 u117 117),Z7586,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4933 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5002,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z976 20),Z6208,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1966,(R Z7761 u28 28),Z1966,Z1966⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5298 u51 51),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1274 121),Z6508,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u44 Z2253 44),Z3690⟩,⟨⟨(R u65 Z428 65),(R Z5672 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1641 96),(R Z6808 u28 28),(R u96 Z1641 96),(R u96 Z1641 96)⟩,Z2489,Z4348⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5807 u51 51) u53 53) u107 107) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1821,(R Z7255 u28 28),Z1821,Z1821⟩,(R (R Z2821 u117 117) u120 120),(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5023 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1060,Z6276,Z1060,Z1060⟩,(R u56 Z2044 56),Z3375⟩,⟨⟨Z298,(R Z5459 u51 51),Z298,Z298⟩,⟨Z1373,Z6584,Z1373,Z1373⟩,(R Z2318 u61 61),Z3782⟩,⟨⟨Z515,Z5709,Z515,Z515⟩,⟨(R u1 Z1677 1),Z6858,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2560,(R Z4594 u107 107)⟩,⟨⟨Z762,(R Z5855 u51 51),Z762,Z762⟩,⟨(R u44 Z1838 44),Z7332,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u121 Z2959 121),(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5208,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z6352,Z1103,Z1103⟩,(R u57 Z2086 57),Z3469⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5499 u51 51) u53 53) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1447,Z6677,Z1447,Z1447⟩,(R u62 Z2365 62),Z3874⟩,⟨⟨Z615,(R (R Z5734 u53 53) u117 117),Z615,Z615⟩,⟨Z1735,Z6920,Z1735,Z1735⟩,(R Z2660 u119 119),(R (R (R Z4696 u51 51) u53 53) u117 117)⟩,⟨⟨(R u1 Z830 1),(R Z5992 u28 28),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,Z7472,Z1871,Z1871⟩,(R u121 Z3046 121),(R (R (R Z4890 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5266,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1167 71),Z6428,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u44 Z2191 44),Z3595⟩,⟨⟨(R u71 Z365 71),Z5560,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1510 62),Z6761,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u63 Z2413 63),(R Z4020 u76 76)⟩,⟨⟨Z651,Z5772,Z651,Z651⟩,⟨Z1763,(R Z7178 u28 28),Z1763,Z1763⟩,Z2700,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u90 Z899 90),Z6068,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1927,Z7613,Z1927,Z1927⟩,(R u62 Z3193 62),Z4956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5007 u51 51),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z983 20),Z6224,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1973,Z7801,Z1973,Z1973⟩,Z3321⟩,⟨⟨Z267,(R (R Z5308 u53 53) u117 117),Z267,Z267⟩,⟨(R u121 Z1280 121),Z6524,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u44 Z2257 44),Z3713⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z5678 u107 107),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u96 Z1651 96),Z6818,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2502 u108 108),(R Z4402 u51 51)⟩,⟨⟨(R u71 Z733 71),(R (R Z5819 u53 53) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,Z7270,Z1825,Z1825⟩,(R u57 Z2936 57),(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5030,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u117 117),Z6304,(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2061,Z3385⟩,⟨⟨(R u71 Z320 71),(R Z5474 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1384,Z6620,Z1384,Z1384⟩,Z2344,Z3830⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5713 u53 53) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1694 65),Z6866,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2587,(R (R (R Z4608 u53 53) u107 107) u117 117)⟩,⟨⟨Z780,Z5886,Z780,Z780⟩,⟨Z1850,Z7380,Z1850,Z1850⟩,(R u121 Z2963 121),(R (R (R Z4871 u51 51) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5226 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,Z6368,Z1109,Z1109⟩,(R u57 Z2099 57),Z3501⟩,⟨⟨(R u7 Z337 7),Z5530,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,Z6718,Z1461,Z1461⟩,(R u126 Z2380 126),Z3878⟩,⟨⟨Z623,Z5741,Z623,Z623⟩,⟨Z1743,Z6957,Z1743,Z1743⟩,(R Z2664 u119 119),(R Z4734 u76 76)⟩,⟨⟨(R u65 Z847 65),Z6008,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1895 u39 39) u53 53),Z7510,(R (R Z1895 u39 39) u53 53),(R (R Z1895 u39 39) u53 53)⟩,Z3071,Z4922⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5272 u51 51),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1182,Z6452,Z1182,Z1182⟩,Z2207,Z3620⟩,⟨⟨(R u71 Z369 71),(R (R Z5568 u53 53) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u63 Z1569 63),Z6780,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R Z2450 u107 107) u127 127),(R (R (R Z4034 u53 53) u76 76) u117 117)⟩,⟨⟨Z661,(R (R Z5784 u53 53) u117 117),Z661,Z661⟩,⟨(R (R Z1790 u39 39) u51 51),Z7200,(R (R Z1790 u39 39) u51 51),(R (R Z1790 u39 39) u51 51)⟩,(R (R Z2717 u84 84) u120 120),(R Z4802 u76 76)⟩,⟨⟨(R u90 Z910 90),Z6084,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1939,(R Z7695 u28 28),Z1939,Z1939⟩,(R u126 Z3198 126),(R (R Z4962 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5013,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z6244,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u71 Z2007 71),Z7825,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3333⟩,⟨⟨Z287,(R (R Z5427 u53 53) u117 117),Z287,Z287⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z6548 u28 28),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u44 Z2261 44),Z3739⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z5691,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6832,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,(R Z2506 u108 108),(R Z4478 u107 107)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5828 u51 51) u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1829 44),Z7278,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u57 Z2946 57),(R (R Z4854 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5037 u51 51),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,Z6320,Z1079,Z1079⟩,Z2074,Z3401⟩,⟨⟨(R u71 Z325 71),(R Z5483 u51 51),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1390,Z6641,Z1390,Z1390⟩,Z2348,Z3859⟩,⟨⟨Z551,(R Z5719 u107 107),Z551,Z551⟩,⟨(R u65 Z1701 65),Z6901,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2605,(R (R Z4636 u53 53) u117 117)⟩,⟨⟨(R u96 Z798 96),Z5956,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1857,Z7390,Z1857,Z1857⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4878 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5231 u53 53) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),Z6384,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 Z2126 121),Z3528⟩,⟨⟨(R u7 Z341 7),Z5540,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1472 u61 61),Z6724,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u126 Z2388 126),Z3882⟩,⟨⟨Z631,(R (R (R Z5757 u53 53) u107 107) u117 117),Z631,Z631⟩,⟨Z1750,(R Z6993 u28 28),Z1750,Z1750⟩,(R u56 Z2678 56),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u65 Z854 65),Z6024,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,(R Z7529 u28 28),Z1919,Z1919⟩,(R Z3119 u122 122),Z4929⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5280 u51 51) u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6468,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u44 Z2245 44),Z3645⟩,⟨⟨(R u1 Z398 1),(R (R Z5582 u53 53) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1582 96),Z6793,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2454,Z4080⟩,⟨⟨(R u74 Z683 74),(R Z5794 u107 107),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1813 u107 107),Z7220,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u62 (R u56 Z2786 56) 62),(R Z4811 u76 76)⟩,⟨⟨Z958,Z6176,Z958,Z958⟩,⟨Z1950,(R Z7742 u28 28),Z1950,Z1950⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z4970 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4977,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z971 20),(R Z6196 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1961,(R Z7754 u28 28),Z1961,Z1961⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5293 u51 51),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z6496 u28 28),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u44 Z2250 44),Z3671⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5665,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u96 Z1638 96),Z6799,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2482,Z4332⟩,⟨⟨(R u7 Z707 7),(R (R Z5802 u51 51) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R Z7250 u28 28),Z1818,Z1818⟩,(R u126 Z2815 126),(R Z4824 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5019,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1049 u23 23) u53 53),Z6260,(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,(R u71 Z2021 71),Z3353⟩,⟨⟨Z295,Z5454,Z295,Z295⟩,⟨(R Z1364 u28 28),Z6576,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2310,Z3776⟩,⟨⟨Z500,(R Z5700 u51 51),Z500,Z500⟩,⟨(R u1 Z1666 1),(R Z6843 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2542 121),(R (R Z4575 u53 53) u117 117)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5843 u51 51) u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1835 44),Z7308,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u121 Z2956 121),(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5045,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1100,Z6337,Z1100,Z1100⟩,(R Z2081 u120 120),Z3443⟩,⟨⟨(R u71 Z330 71),Z5492,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1424 90),Z6661,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u62 Z2360 62),Z3866⟩,⟨⟨Z605,(R (R Z5728 u53 53) u117 117),Z605,Z605⟩,⟨Z1726,Z6912,Z1726,Z1726⟩,Z2643,(R Z4676 u51 51)⟩,⟨⟨(R u1 Z817 1),Z5980,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1867,(R Z7446 u28 28),Z1867,Z1867⟩,(R u63 (R u57 Z3030 57) 63),(R (R (R Z4885 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5258,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),Z6416,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u74 Z2171 74),Z3579⟩,⟨⟨(R u71 Z362 71),(R Z5552 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1497 u94 94),(R Z6754 u28 28),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2402,(R Z4004 u76 76)⟩,⟨⟨Z647,Z5768,Z647,Z647⟩,⟨Z1758,Z7020,Z1758,Z1758⟩,(R u56 (R u20 Z2685 20) 56),(R Z4772 u76 76)⟩,⟨⟨(R u20 Z877 20),Z6056,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1924,(R Z7590 u28 28),Z1924,Z1924⟩,(R u126 (R u121 Z3157 121) 126),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5004,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z977 20),Z6212,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1969,(R Z7766 u28 28),Z1969,Z1969⟩,Z3318⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5299 u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),Z6512,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u44 Z2254 44),Z3691⟩,⟨⟨(R u65 Z431 65),(R Z5673 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1642 96),Z6810,(R u96 Z1642 96),(R u96 Z1642 96)⟩,Z2495,(R (R Z4354 u53 53) u117 117)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,Z7263,Z1822,Z1822⟩,(R u56 (R u55 Z2884 55) 56),(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5024 u51 51) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,Z6284,Z1070,Z1070⟩,(R Z2052 u39 39),Z3376⟩,⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),(R Z5464 u107 107),(R (R (R u7 Z317 7) u23 23) u39 39),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨Z1375,Z6592,Z1375,Z1375⟩,Z2332,Z3823⟩,⟨⟨Z518,Z5710,Z518,Z518⟩,⟨(R u1 Z1678 1),Z6860,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2581,(R (R Z4602 u51 51) u107 107)⟩,⟨⟨Z771,(R (R Z5858 u53 53) u117 117),Z771,Z771⟩,⟨Z1845,(R Z7333 u28 28),Z1845,Z1845⟩,(R u121 Z2960 121),(R (R Z4868 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5218 u53 53) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z6356,Z1105,Z1105⟩,(R u57 Z2089 57),Z3470⟩,⟨⟨Z334,(R (R Z5504 u53 53) u117 117),Z334,Z334⟩,⟨Z1450,Z6680,Z1450,Z1450⟩,(R u62 Z2367 62),Z3875⟩,⟨⟨Z618,Z5736,Z618,Z618⟩,⟨Z1739,Z6921,Z1739,Z1739⟩,(R Z2661 u119 119),(R Z4704 u51 51)⟩,⟨⟨(R u65 Z840 65),Z5996,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1876,Z7490,Z1876,Z1876⟩,(R u121 Z3048 121),(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5268 u107 107),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1169 71),Z6432,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u44 Z2194 44),Z3596⟩,⟨⟨(R u71 Z366 71),(R Z5561 u51 51),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1520 62),Z6762,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2429,(R Z4022 u76 76)⟩,⟨⟨Z652,(R (R Z5775 u53 53) u117 117),Z652,Z652⟩,⟨Z1765,Z7183,Z1765,Z1765⟩,Z2706,(R Z4777 u76 76)⟩,⟨⟨(R u90 Z907 90),Z6072,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1928,Z7641,Z1928,Z1928⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z4958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5008 u53 53) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z986 20),Z6228,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1974,Z7810,Z1974,Z1974⟩,Z3322⟩,⟨⟨Z268,(R Z5422 u107 107),Z268,Z268⟩,⟨(R u90 (R u74 Z1317 74) 90),Z6528,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,(R u44 Z2258 44),Z3718⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z5683 u53 53) u117 117),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u96 Z1652 96),Z6824,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2503 u108 108),(R (R Z4405 u53 53) u117 117)⟩,⟨⟨(R u71 Z736 71),Z5821,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u44 Z1826 44),Z7273,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u57 Z2939 57),(R (R Z4850 u76 76) u107 107)⟩⟩,⟨⟨⟨Z35,(R (R Z5032 u53 53) u117 117),Z35,Z35⟩,⟨(R Z1075 u117 117),Z6308,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2067,Z3386⟩,⟨⟨(R u71 Z321 71),(R (R Z5476 u51 51) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1387,Z6632,Z1387,Z1387⟩,Z2345,Z3833⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5715,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1695 65),Z6867,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2598,(R Z4614 u107 107)⟩,⟨⟨(R Z783 u32 32),Z5898,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1851,Z7381,Z1851,Z1851⟩,(R (R u121 Z2964 121) u122 122),(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨Z88,Z5227,Z88,Z88⟩,⟨Z1114,Z6372,Z1114,Z1114⟩,(R u121 Z2115 121),Z3512⟩,⟨⟨(R u7 Z338 7),Z5534,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1464,Z6719,Z1464,Z1464⟩,(R u126 Z2382 126),Z3879⟩,⟨⟨Z625,(R (R Z5748 u53 53) u117 117),Z625,Z625⟩,⟨Z1744,(R Z6961 u28 28),Z1744,Z1744⟩,(R Z2665 u119 119),(R Z4737 u76 76)⟩,⟨⟨(R u65 Z849 65),Z6012,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1897 u39 39) u53 53),(R Z7512 u28 28),(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,(R (R Z3093 u28 28) u64 64),Z4926⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5273 u53 53) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z6456 u28 28),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,Z2215,Z3632⟩,⟨⟨(R u71 Z370 71),(R (R Z5573 u53 53) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1574 u23 23) u32 32),Z6782,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,(R Z2451 u127 127),(R (R (R Z4036 u53 53) u76 76) u117 117)⟩,⟨⟨(R Z677 u10 10),(R Z5790 u107 107),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R (R Z1791 u39 39) u51 51),(R Z7205 u28 28),(R (R Z1791 u39 39) u51 51),(R (R Z1791 u39 39) u51 51)⟩,(R (R Z2718 u84 84) u120 120),(R Z4803 u76 76)⟩,⟨⟨(R Z913 u84 84),Z6089,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1942,Z7705,Z1942,Z1942⟩,(R u126 Z3201 126),Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5014,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z6245,Z1023,Z1023⟩,(R u71 Z2010 71),Z3335⟩,⟨⟨Z289,Z5429,Z289,Z289⟩,⟨Z1341,(R Z6552 u28 28),Z1341,Z1341⟩,(R u44 Z2262 44),Z3756⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5693 u51 51),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6834,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R u57 Z2515 57),Z4486⟩,⟨⟨(R u71 Z745 71),(R (R Z5833 u53 53) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1830,Z7284,Z1830,Z1830⟩,(R u57 Z2947 57),(R (R (R Z4855 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5038 u53 53) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1080,Z6324,Z1080,Z1080⟩,(R Z2077 u120 120),Z3405⟩,⟨⟨(R u71 Z326 71),(R (R Z5484 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,Z6644,Z1391,Z1391⟩,(R u62 Z2351 62),Z3860⟩,⟨⟨(R u44 Z553 44),(R (R Z5720 u51 51) u107 107),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u65 Z1703 65),Z6903,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2607 u122 122),Z4641⟩,⟨⟨(R u96 Z800 96),Z5964,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1860,Z7398,Z1860,Z1860⟩,Z3018,(R (R (R Z4879 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5233,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),Z6392,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u121 Z2128 121),Z3531⟩,⟨⟨(R u7 Z342 7),(R Z5542 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1484,Z6726,Z1484,Z1484⟩,(R u126 Z2390 126),Z3883⟩,⟨⟨Z635,(R Z5759 u107 107),Z635,Z635⟩,⟨Z1752,(R Z6995 u28 28),Z1752,Z1752⟩,(R u56 (R u20 Z2679 20) 56),(R Z4744 u76 76)⟩,⟨⟨(R u65 Z856 65),Z6036,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z7539,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z3120 u108 108) u122 122),Z4930⟩⟩,⟨⟨⟨Z194,(R (R (R Z5281 u53 53) u107 107) u117 117),Z194,Z194⟩,⟨(R u57 Z1248 57),Z6472,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u44 Z2246 44),Z3647⟩,⟨⟨(R u1 Z401 1),(R Z5654 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 Z1584 96),Z6794,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u44 Z2459 44),(R (R Z4108 u53 53) u117 117)⟩,⟨⟨(R u74 Z689 74),(R Z5796 u107 107),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1814,Z7225,Z1814,Z1814⟩,(R u62 (R u56 Z2787 56) 62),(R Z4816 u76 76)⟩,⟨⟨(R Z964 u84 84),Z6180,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1951,(R Z7743 u28 28),Z1951,Z1951⟩,(R u63 (R u55 Z3228 55) 63),Z4971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4998 u53 53) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z973 20),Z6200,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1962,(R Z7757 u28 28),Z1962,Z1962⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5294 u53 53) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6500,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u44 Z2251 44),Z3677⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5668 u53 53) u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u96 Z1639 96),Z6804,(R u96 Z1639 96),(R u96 Z1639 96)⟩,Z2484,Z4337⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5803 u53 53) u107 107) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,(R Z7252 u28 28),Z1819,Z1819⟩,(R u126 Z2816 126),(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5021 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,Z6264,Z1051,Z1051⟩,Z2030,Z3372⟩,⟨⟨Z296,Z5456,Z296,Z296⟩,⟨(R Z1366 u28 28),Z6580,(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2313,Z3778⟩,⟨⟨Z503,(R (R Z5703 u53 53) u117 117),Z503,Z503⟩,⟨(R u1 Z1672 1),(R Z6846 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2547 121),(R Z4590 u107 107)⟩,⟨⟨Z754,(R (R Z5848 u53 53) u117 117),Z754,Z754⟩,⟨(R u44 Z1836 44),Z7309,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u121 Z2957 121),(R (R Z4863 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5047 u51 51) u53 53) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1101,Z6340,Z1101,Z1101⟩,(R Z2082 u120 120),Z3446⟩,⟨⟨(R u71 Z331 71),(R Z5494 u51 51),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1427 96),Z6664,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u62 Z2362 62),Z3868⟩,⟨⟨Z606,Z5730,Z606,Z606⟩,⟨Z1729,Z6915,Z1729,Z1729⟩,Z2649,(R (R Z4680 u53 53) u117 117)⟩,⟨⟨(R u1 Z823 1),Z5984,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1868 u108 108),(R Z7448 u28 28),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4887 u76 76)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z5260,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u71 Z1161 71),Z6420,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u74 Z2180 74),Z3589⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5555 u53 53) u107 107) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1498 u94 94),Z6757,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u63 Z2404 63),(R Z4012 u76 76)⟩,⟨⟨Z649,(R Z5769 u51 51),Z649,Z649⟩,⟨Z1760,Z7028,Z1760,Z1760⟩,Z2694,(R Z4773 u76 76)⟩,⟨⟨(R u90 Z895 90),Z6060,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1925,(R Z7595 u28 28),Z1925,Z1925⟩,(R u62 Z3191 62),Z4952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5005,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z980 20),Z6213,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1971,Z7798,Z1971,Z1971⟩,Z3319⟩,⟨⟨Z247,Z5301,Z247,Z247⟩,⟨(R u121 Z1277 121),Z6516,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u44 Z2255 44),Z3707⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z5674 u107 107),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u96 Z1649 96),Z6811,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2500,(R (R Z4356 u53 53) u117 117)⟩,⟨⟨(R u7 Z722 7),Z5817,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1823 44),Z7266,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u56 (R u55 Z2888 55) 56),(R (R (R Z4845 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),Z6296,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2057,Z3382⟩,⟨⟨(R u71 Z318 71),(R (R Z5469 u53 53) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1378,Z6596,Z1378,Z1378⟩,Z2339,Z3828⟩,⟨⟨Z519,Z5711,Z519,Z519⟩,⟨(R u65 Z1689 65),Z6861,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2582,(R (R Z4604 u51 51) u107 107)⟩,⟨⟨Z773,(R (R (R Z5864 u51 51) u53 53) u117 117),Z773,Z773⟩,⟨Z1847,(R Z7343 u28 28),Z1847,Z1847⟩,(R u121 Z2961 121),(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5224,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1106,Z6360,Z1106,Z1106⟩,(R u57 Z2095 57),Z3471⟩,⟨⟨(R u7 Z335 7),Z5521,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1455,Z6716,Z1455,Z1455⟩,(R u62 Z2368 62),Z3876⟩,⟨⟨Z620,(R Z5738 u51 51),Z620,Z620⟩,⟨Z1740,(R Z6922 u28 28),Z1740,Z1740⟩,(R Z2662 u119 119),(R (R Z4714 u53 53) u117 117)⟩,⟨⟨(R u65 Z843 65),Z6000,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u39 39),(R Z7491 u28 28),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u121 Z3059 121),(R (R (R (R Z4894 u51 51) u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨Z163,Z5269,Z163,Z163⟩,⟨(R u71 Z1172 71),Z6440,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u44 Z2196 44),Z3610⟩,⟨⟨(R u71 Z367 71),(R (R Z5562 u53 53) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1553,Z6776,Z1553,Z1553⟩,Z2431,(R Z4024 u76 76)⟩,⟨⟨Z654,Z5777,Z654,Z654⟩,⟨(R Z1787 u39 39),Z7186,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R Z2714 u84 84) u120 120),(R (R (R Z4780 u53 53) u76 76) u117 117)⟩,⟨⟨(R u90 Z908 90),Z6076,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1931,(R Z7650 u28 28),Z1931,Z1931⟩,(R u126 Z3195 126),Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5010,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z989 20),Z6236,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1975,Z7818,Z1975,Z1975⟩,Z3324⟩,⟨⟨Z269,Z5423,Z269,Z269⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z6536 u28 28),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,(R u44 Z2259 44),Z3733⟩,⟨⟨(R u74 Z484 74),Z5685,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6829 u28 28),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,Z2504,(R (R Z4406 u53 53) u117 117)⟩,⟨⟨(R u71 Z739 71),(R (R Z5824 u53 53) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u44 Z1827 44),Z7275,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u57 Z2941 57),(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5034,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z6312 u28 28),Z1076,Z1076⟩,Z2069,Z3388⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5477 u53 53) u107 107) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1388,Z6633,Z1388,Z1388⟩,Z2346,Z3854⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5717 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1698 65),Z6875,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2599,Z4624⟩,⟨⟨(R u96 Z787 96),Z5918,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1854,Z7383,Z1854,Z1854⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5229,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,Z6376,Z1115,Z1115⟩,(R u121 Z2117 121),Z3519⟩,⟨⟨(R u7 Z339 7),(R Z5537 u51 51),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1469 u61 61),Z6720,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u126 Z2384 126),Z3880⟩,⟨⟨Z628,(R Z5754 u107 107),Z628,Z628⟩,⟨Z1746,Z6980,Z1746,Z1746⟩,Z2666,(R Z4740 u76 76)⟩,⟨⟨(R u65 Z851 65),Z6017,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z7520,Z1899,Z1899⟩,Z3115,Z4927⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5275,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u96 Z1210 96),Z6460,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u44 Z2243 44),Z3642⟩,⟨⟨Z386,Z5575,Z386,Z386⟩,⟨(R u96 Z1580 96),(R Z6783 u28 28),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R (R Z2452 u107 107) u127 127),(R Z4042 u76 76)⟩,⟨⟨(R u74 Z679 74),(R (R Z5791 u51 51) u107 107),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1794,Z7213,Z1794,Z1794⟩,Z2772,(R (R Z4804 u76 76) u107 107)⟩,⟨⟨Z917,Z6092,Z917,Z917⟩,⟨Z1945,Z7713,Z1945,Z1945⟩,(R u126 Z3202 126),Z4968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5015,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1044 u23 23),Z6248,(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R u71 Z2012 71),Z3339⟩,⟨⟨Z292,Z5443,Z292,Z292⟩,⟨Z1358,(R Z6560 u28 28),Z1358,Z1358⟩,Z2295,Z3759⟩,⟨⟨Z493,(R (R Z5694 u53 53) u117 117),Z493,Z493⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6837,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,(R u57 Z2516 57),Z4524⟩,⟨⟨(R u71 Z746 71),(R Z5838 u51 51),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z7285,Z1831,Z1831⟩,(R (R u57 Z2948 57) u61 61),(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5040,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,Z6328,Z1082,Z1082⟩,Z2078,Z3422⟩,⟨⟨(R u71 Z327 71),Z5486,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1392,Z6648,Z1392,Z1392⟩,(R u62 Z2354 62),Z3861⟩,⟨⟨(R u44 Z555 44),(R Z5723 u107 107),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u65 Z1704 65),(R Z6907 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2608 u122 122),(R (R Z4658 u53 53) u117 117)⟩,⟨⟨(R u96 Z804 96),Z5968,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1863,Z7400,Z1863,Z1863⟩,(R u63 (R u57 Z3019 57) 63),(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5252,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),Z6404,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2136,Z3572⟩,⟨⟨(R u7 Z343 7),Z5544,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1487,Z6750,Z1487,Z1487⟩,(R u126 Z2391 126),Z3907⟩,⟨⟨Z641,Z5762,Z641,Z641⟩,⟨Z1754,(R Z6996 u28 28),Z1754,Z1754⟩,(R u20 Z2681 20),(R (R (R Z4747 u53 53) u76 76) u117 117)⟩,⟨⟨Z859,Z6044,Z859,Z859⟩,⟨(R Z1921 u117 117),Z7547,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R Z3121 u108 108) u122 122),Z4931⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5283 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1253 57),Z6476,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u44 Z2247 44),Z3663⟩,⟨⟨(R Z410 u10 10),Z5655,(R Z410 u10 10),(R Z410 u10 10)⟩,⟨(R u96 Z1585 96),Z6795,(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2463,(R Z4218 u107 107)⟩,⟨⟨(R u74 Z696 74),(R (R Z5797 u51 51) u107 107),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R Z1815 u107 107),(R Z7238 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u62 Z2789 62),(R (R Z4817 u76 76) u107 107)⟩,⟨⟨(R Z966 u84 84),Z6184,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,(R Z7746 u28 28),Z1954,Z1954⟩,(R u63 (R u55 Z3229 55) 63),Z4973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5000,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z974 20),Z6204,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1963,(R Z7760 u28 28),Z1963,Z1963⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5296,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6504,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u44 Z2252 44),Z3689⟩,⟨⟨(R u65 Z424 65),Z5670,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1640 96),Z6807,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2488,Z4340⟩,⟨⟨(R u7 Z716 7),(R Z5805 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u44 Z1820 44),(R Z7254 u28 28),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u126 Z2818 126),(R (R Z4840 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5022 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,Z6273,Z1054,Z1054⟩,(R u56 Z2042 56),Z3373⟩,⟨⟨Z297,Z5457,Z297,Z297⟩,⟨Z1372,Z6581,Z1372,Z1372⟩,(R Z2316 u61 61),Z3780⟩,⟨⟨Z514,(R Z5708 u107 107),Z514,Z514⟩,⟨(R u1 Z1675 1),Z6856,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 Z2548 121),(R Z4592 u107 107)⟩,⟨⟨Z758,(R (R (R Z5853 u51 51) u53 53) u117 117),Z758,Z758⟩,⟨Z1837,(R Z7322 u28 28),Z1837,Z1837⟩,(R u121 Z2958 121),(R (R (R Z4864 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5052 u53 53) u117 117),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1102,Z6344,Z1102,Z1102⟩,Z2083,Z3456⟩,⟨⟨(R u71 Z332 71),Z5497,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6668,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R u62 Z2364 62),Z3873⟩,⟨⟨Z609,(R Z5733 u51 51),Z609,Z609⟩,⟨Z1734,Z6918,Z1734,Z1734⟩,Z2655,Z4688⟩,⟨⟨(R u1 Z828 1),Z5988,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1870 u108 108),(R Z7451 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u57 Z3034 57),(R (R Z4889 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5264 u53 53) u117 117),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1163 71),Z6424,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2183 u108 108) u122 122),Z3591⟩,⟨⟨(R u71 Z364 71),(R Z5557 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1509 62),Z6759,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u63 Z2407 63),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z650,(R (R Z5770 u53 53) u117 117),Z650,Z650⟩,⟨Z1761,Z7029,Z1761,Z1761⟩,Z2695,(R Z4774 u76 76)⟩,⟨⟨Z897,(R Z6064 u28 28),Z897,Z897⟩,⟨Z1926,Z7605,Z1926,Z1926⟩,(R u62 Z3192 62),Z4955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5006,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z982 20),Z6216,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1972,Z7800,Z1972,Z1972⟩,Z3320⟩,⟨⟨Z265,(R (R (R Z5303 u51 51) u53 53) u117 117),Z265,Z265⟩,⟨(R u121 Z1279 121),Z6521,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u44 Z2256 44),Z3708⟩,⟨⟨(R u74 Z473 74),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u96 Z1650 96),Z6816,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2501 u108 108),Z4380⟩,⟨⟨(R u7 Z723 7),(R Z5818 u51 51),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1824,Z7267,Z1824,Z1824⟩,(R (R u56 Z2904 56) u64 64),(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5027 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1073 u117 117),Z6300,(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2058,Z3384⟩,⟨⟨(R u71 Z319 71),Z5471,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1381,Z6604,Z1381,Z1381⟩,Z2342,Z3829⟩,⟨⟨(R Z540 u76 76),(R Z5712 u51 51),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1692 65),Z6864,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2586,(R (R (R Z4606 u53 53) u107 107) u117 117)⟩,⟨⟨(R Z779 u32 32),Z5878,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1848,Z7378,Z1848,Z1848⟩,(R u121 Z2962 121),(R (R Z4870 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5225,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1108,(R Z6364 u28 28),Z1108,Z1108⟩,(R u57 Z2097 57),Z3472⟩,⟨⟨(R u7 Z336 7),(R (R Z5528 u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1459,Z6717,Z1459,Z1459⟩,(R u126 Z2377 126),Z3877⟩,⟨⟨Z621,(R (R Z5739 u53 53) u117 117),Z621,Z621⟩,⟨Z1741,Z6944,Z1741,Z1741⟩,Z2663,(R (R Z4716 u53 53) u117 117)⟩,⟨⟨(R u65 Z845 65),Z6004,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1894 u39 39) u53 53),Z7499,(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,(R (R Z3069 u107 107) u127 127),(R (R (R Z4899 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5270,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1177 u119 119),Z6444,(R Z1177 u119 119),(R Z1177 u119 119)⟩,(R u44 Z2198 44),Z3613⟩,⟨⟨(R u71 Z368 71),Z5564,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u63 Z1566 63),Z6779,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2448 u107 107) u127 127),(R (R Z4030 u51 51) u76 76)⟩,⟨⟨Z656,(R (R (R Z5779 u51 51) u53 53) u117 117),Z656,Z656⟩,⟨(R (R Z1788 u39 39) u51 51),(R Z7192 u28 28),(R (R Z1788 u39 39) u51 51),(R (R Z1788 u39 39) u51 51)⟩,(R (R Z2715 u84 84) u120 120),(R Z4782 u76 76)⟩,⟨⟨Z909,Z6080,Z909,Z909⟩,⟨Z1937,(R Z7690 u28 28),Z1937,Z1937⟩,(R u126 Z3197 126),(R Z4961 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5012 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z6240,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1976,Z7824,Z1976,Z1976⟩,Z3325⟩,⟨⟨Z270,(R Z5426 u51 51),Z270,Z270⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z6544 u28 28),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,(R u44 Z2260 44),Z3735⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z5689 u53 53) u117 117),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6831,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,(R Z2505 u108 108),(R (R Z4408 u53 53) u117 117)⟩,⟨⟨(R u71 Z740 71),Z5826,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1828,Z7276,Z1828,Z1828⟩,(R u57 Z2945 57),(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5036,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z6316,Z1077,Z1077⟩,Z2071,Z3390⟩,⟨⟨(R u71 Z324 71),(R Z5479 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1389,Z6636,Z1389,Z1389⟩,Z2347,Z3858⟩,⟨⟨(R Z545 u107 107),(R Z5718 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1700 65),Z6876,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2602,(R (R Z4633 u53 53) u117 117)⟩,⟨⟨(R u96 Z794 96),Z5942,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1856,Z7389,Z1856,Z1856⟩,(R u62 (R u57 Z2970 57) 62),(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5230 u51 51),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,Z6380,Z1118,Z1118⟩,(R u121 Z2119 121),Z3524⟩,⟨⟨(R u7 Z340 7),(R (R Z5538 u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1470 u61 61),Z6723,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u126 Z2386 126),Z3881⟩,⟨⟨Z629,(R (R Z5756 u51 51) u107 107),Z629,Z629⟩,⟨Z1749,Z6990,Z1749,Z1749⟩,(R u56 Z2677 56),(R Z4741 u76 76)⟩,⟨⟨(R u65 Z853 65),Z6020,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,(R Z7522 u28 28),Z1902,Z1902⟩,(R (R Z3118 u108 108) u122 122),(R Z4928 u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5278 u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u96 Z1222 96),Z6464,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u44 Z2244 44),Z3644⟩,⟨⟨Z387,(R (R (R Z5577 u51 51) u53 53) u117 117),Z387,Z387⟩,⟨(R u96 Z1581 96),Z6791,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R Z2453 u107 107) u127 127),Z4064⟩,⟨⟨Z680,(R (R (R Z5792 u53 53) u107 107) u117 117),Z680,Z680⟩,⟨Z1797,(R Z7217 u28 28),Z1797,Z1797⟩,(R u62 (R u56 Z2783 56) 62),(R (R (R Z4809 u53 53) u76 76) u117 117)⟩,⟨⟨(R (R Z943 u23 23) u51 51),Z6172,(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨Z1948,(R Z7738 u28 28),Z1948,Z1948⟩,(R u126 Z3207 126),Z4969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5016 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1046 u23 23) u53 53),Z6252,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,(R u71 Z2016 71),Z3341⟩,⟨⟨Z293,(R (R Z5450 u53 53) u117 117),Z293,Z293⟩,⟨(R Z1362 u28 28),(R Z6564 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2299,Z3763⟩,⟨⟨Z496,Z5696,Z496,Z496⟩,⟨Z1659,(R Z6840 u28 28),Z1659,Z1659⟩,(R u121 Z2535 121),Z4564⟩,⟨⟨(R u71 Z748 71),(R (R Z5839 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1833 44),(R Z7297 u28 28),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u121 Z2954 121),(R (R Z4859 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5042 u51 51),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1086,Z6329,Z1086,Z1086⟩,(R Z2079 u120 120),Z3425⟩,⟨⟨(R u71 Z328 71),(R Z5489 u51 51),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1393,Z6653,Z1393,Z1393⟩,(R u62 Z2356 62),Z3862⟩,⟨⟨(R u44 Z564 44),Z5726,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1706,Z6909,Z1706,Z1706⟩,(R Z2610 u122 122),(R (R Z4660 u53 53) u117 117)⟩,⟨⟨(R Z806 u76 76),Z5972,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1865 u108 108),Z7412,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u57 Z3021 57),(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5254 u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),Z6408,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u44 Z2147 44),Z3574⟩,⟨⟨(R u7 Z344 7),(R (R Z5547 u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1495 u94 94),Z6751,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u126 Z2394 126),(R Z3982 u76 76)⟩,⟨⟨Z644,(R (R Z5764 u53 53) u117 117),Z644,Z644⟩,⟨Z1755,(R Z6999 u28 28),Z1755,Z1755⟩,(R u56 Z2683 56),(R Z4749 u76 76)⟩,⟨⟨Z864,Z6048,Z864,Z864⟩,⟨(R Z1922 u117 117),(R Z7578 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z3123 u108 108) u122 122),(R Z4932 u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5285,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1254 57),Z6484,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u44 Z2248 44),Z3666⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5659 u53 53) u117 117),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1605 u127 127),(R Z6796 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u44 Z2472 44),(R (R Z4240 u53 53) u117 117)⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5798 u53 53) u107 107) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1816 u107 107),Z7241,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u62 Z2790 62),(R Z4819 u76 76)⟩,⟨⟨(R Z967 u84 84),Z6188,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1956,(R Z7749 u28 28),Z1956,Z1956⟩,(R u63 (R u55 Z3231 55) 63),(R Z4974 u51 51)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21422 ok21422)
