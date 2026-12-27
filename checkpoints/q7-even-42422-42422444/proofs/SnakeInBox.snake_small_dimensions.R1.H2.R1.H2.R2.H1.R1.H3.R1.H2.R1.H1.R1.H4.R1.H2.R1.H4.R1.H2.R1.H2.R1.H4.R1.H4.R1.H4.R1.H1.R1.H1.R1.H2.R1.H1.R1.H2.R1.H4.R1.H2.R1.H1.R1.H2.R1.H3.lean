import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s39089 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424627) (lf 7969741118750436147220) (lf 155653)) (node (lf 1368103) (lf 85769020981276) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 8486466144289054965814) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108012517094375590) (lf 1130511268005314572) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 109960357789828) (lf 6040125447) (lf 828755801064947750) (lf 109960357789828)) (node (lf 7449468971) (lf 1008900880973791272) (lf 7449468971) (lf 7449468971)) (node (lf 1008919579920498832) (lf 1117018059967332410) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 974935) (lf 1130507971483648042) (lf 974935) (lf 974935))) (node (node (lf 10403094675) (lf 105559156588555) (lf 8191327255104513048646) (lf 10403094675)) (node (lf 136352328261814) (lf 125351037190184) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348809) (lf 8265105225299742343240) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 6051207670890045292552) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230797) (lf 1035951068658057312) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412161093) (lf 8486457131592242069548) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690034775) (lf 8412724221582542372950) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293511) (lf 7305577262904345001996) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138823) (lf 3441021) (lf 7969876226739257507860) (lf 1138823)) (node (lf 26940786663461) (lf 8265042150715703230492) (lf 26940786663461) (lf 26940786663461)) (node (lf 927853687049044106) (lf 1116992771199942710) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 58830516477995) (lf 137998642298900) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000834017453136398098442) (lf 918828891312324652) (lf 7969903258232626429990) (lf 81000834017453136398098442)) (node (lf 11215908654132547092496) (lf 109955995090984) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 102762974726248130400632900) (lf 8412634137495366893632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 206716307144792) (lf 138001461477438) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14295474325) (lf 1008916276754251848) (lf 14295474325) (lf 14295474325)) (node (lf 4362575917) (lf 7527091331768779194412) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509781) (lf 1117002666804592712) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260711) (lf 7231862342004387381256) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 774704900767809564) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 8486529189186280128556) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690051161) (lf 126450951569498) (lf 53332690051161) (lf 53332690051161)) (node (lf 3375445) (lf 7305604284502109274124) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 864776899422322716) (lf 972859988790083606) (lf 2483134469)) (node (lf 96218878664867) (lf 8412670146501176623132) (lf 96218878664867) (lf 96218878664867)) (node (lf 13758980237) (lf 1026930672914726970) (lf 13758980237) (lf 13758980237)) (node (lf 7449927727) (lf 1130496975293464602) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187979) (lf 100064618561590) (lf 122058139484208) (lf 1187979)) (node (lf 101167016476820) (lf 1026926274868150312) (lf 101167016476820) (lf 101167016476820)) (node (lf 990910679573102740) (lf 9150548936441364922432) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 210014640652350) (lf 1130522267014070342) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 188437) (lf 112157300195339) (lf 188437) (lf 188437)) (node (lf 105015575691422) (lf 94565114003500) (lf 105015575691422) (lf 105015575691422)) (node (lf 52233044189211) (lf 8486511192379956658252) (lf 52233044189211) (lf 52233044189211)) (node (lf 3522861) (lf 101164196954120) (lf 3522861) (lf 3522861))) (node (node (lf 794641) (lf 7084324429206577840156) (lf 794641) (lf 794641)) (node (lf 98531217785703672605851654) (lf 7379562420672666271798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 138000118751274) (lf 15369789603) (lf 15369789603)) (node (lf 3211615) (lf 765688909849247756) (lf 3211615) (lf 3211615)))) (node (node (node (lf 73735) (lf 85769020735495) (lf 909828290133966874) (lf 73735)) (node (lf 90673421238059478307651596) (lf 1008892085552283676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198023) (lf 1117009263874179130) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 1130512369127571492) (lf 2056419) (lf 2056419))) (node (node (lf 1140957193) (lf 9328869434) (lf 972885284000301124) (lf 1140957193)) (node (lf 135802505339063) (lf 1026932871938015272) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 7822338331533634011208) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 7305541231908302716936) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897410068490) (lf 117654858416139) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 8412616112101741101100) (lf 5033746499) (lf 5033746499)) (node (lf 6241869853) (lf 1035944469373599828) (lf 6241869853) (lf 6241869853)) (node (lf 3506491) (lf 7453376393276635529224) (lf 3506491) (lf 3506491))) (node (node (lf 15235080355) (lf 7896026204447548293148) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 900819988146356278) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 1130511267736879112) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 828744804740546580) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 155659) (lf 3375481) (lf 882786895388868628) (lf 155659)) (node (lf 56628540153895) (lf 7822284264148849655836) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646729) (lf 1026920777310224438) (lf 1646729) (lf 1646729)) (node (lf 1892553) (lf 137998105427980) (lf 1892553) (lf 1892553))) (node (node (lf 221195) (lf 126452897726504) (lf 855785095410728998) (lf 221195)) (node (lf 11745452199) (lf 1116987273641295912) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 7822320312737077985344) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 972870985852846122) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1035933474257109003) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 1026943867054456872) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401673) (lf 9150548940839411433544) (lf 5973401673) (lf 5973401673)) (node (lf 3375389) (lf 828744803935240200) (lf 3375389) (lf 3375389))) (node (node (lf 120956816408716) (lf 123152416636939) (lf 120956816408716) (lf 120956816408716)) (node (lf 55530236715013) (lf 8265105209906579554348) (lf 55530236715013) (lf 55530236715013)) (node (lf 6376087639) (lf 8486529212276024311894) (lf 6376087639) (lf 6376087639)) (node (lf 3490121) (lf 666609718046916620) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1204363) (lf 3359103) (lf 7969903248337021779988) (lf 1204363)) (node (lf 1333091880732508196) (lf 9150485866255372320796) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1679437) (lf 963875879145439290) (lf 1679437) (lf 1679437)) (node (lf 13355938164155175485482) (lf 1130496975025029142) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552966797) (lf 1026915282100977708) (lf 855777391849898026) (lf 112711552966797)) (node (lf 3691405331) (lf 6040272936) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400518164) (lf 7896161332227578953792) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958525) (lf 16845832302) (lf 958525) (lf 958525))) (node (node (lf 3691175955) (lf 1035937874518523976) (lf 3691175955) (lf 3691175955)) (node (lf 35738356244535) (lf 8412535047308448284716) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930391) (lf 8486457149184428113996) (lf 136904298930391) (lf 136904298930391)) (node (lf 3408169) (lf 828753600028393480) (lf 3408169) (lf 3408169))) (node (node (lf 14966579355) (lf 900805692213231644) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 1116987273641803820) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348696) (lf 1026943867457142880) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490133) (lf 693631315811188748) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9463472261) (lf 918820094950866972) (lf 972878684648833046) (lf 9463472261)) (node (lf 95668988559498) (lf 963856088204754972) (lf 95668988559498) (lf 95668988559498)) (node (lf 14832738445) (lf 112156226453562) (lf 14832738445) (lf 14832738445)) (node (lf 958515) (lf 1130511268944838682) (lf 958515) (lf 958515))) (node (node (lf 1695889) (lf 1026920777309929483) (lf 891820483057057840) (lf 1695889)) (node (lf 34638307680295) (lf 918844280247222312) (lf 34638307680295) (lf 34638307680295)) (node (lf 47834326425623) (lf 105560230543424) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 1130525565817438282) (lf 3195139) (lf 3195139))) (node (node (lf 729111) (lf 116557561413716) (lf 729111) (lf 729111)) (node (lf 4362592305) (lf 7822284272944942678060) (lf 4362592305) (lf 4362592305)) (node (lf 52232909905947) (lf 1026932872340865100) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260721) (lf 882806691161735176) (lf 3260721) (lf 3260721))) (node (node (lf 2617548835) (lf 7895981168451274506268) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 864791190053584950) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 138003608412254) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 891813890684928012) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 1116978477548142603) (lf 7969885237237047148570) (lf 1122439)) (node (lf 95119165653132) (lf 9150611967044938924060) (lf 95119165653132) (lf 95119165653132)) (node (lf 1695949) (lf 1117010363385823290) (lf 1695949) (lf 1695949)) (node (lf 1859763) (lf 1130496976098770982) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 7114014731) (lf 108864000081990) (lf 3288473609)) (node (lf 105015642742935) (lf 116554273030184) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 8412634141893413404744) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 6051198663690790535176) (lf 3195149) (lf 3195149))) (node (node (lf 86871821664394) (lf 123151745499147) (lf 86871821664394) (lf 86871821664394)) (node (lf 13356277955) (lf 7822338316140471222316) (lf 13356277955) (lf 13356277955)) (node (lf 6241820749) (lf 8486511196778003169364) (lf 6241820749) (lf 6241820749)) (node (lf 3309887) (lf 7969903241739952013320) (lf 3309887) (lf 3309887))) (node (node (lf 1351717) (lf 8486322014807327686684) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 8265060179407863906358) (lf 13490512069) (lf 13490512069)) (node (lf 65427854647335) (lf 1130522262853320712) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359083) (lf 7969669061156398088212) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 882806691967041556) (lf 548883)) (node (lf 88859811120685952352403462) (lf 8412580074508629049372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 8412724203990356328502) (lf 58829979623499) (lf 58829979623499)) (node (lf 16711983305) (lf 1130494775867523092) (lf 16711983305) (lf 16711983305))) (node (node (lf 1269899) (lf 7113867275) (lf 972878685722574886) (lf 1269899)) (node (lf 35737416622121) (lf 954863182198259752) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916739) (lf 8412616123096857378880) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 16845832240) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1116998268757737483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455804051498) (lf 1035953265466703912) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510288981) (lf 1117002666804461640) (lf 6510288981) (lf 6510288981)) (node (lf 3244321) (lf 7453160220494521352200) (lf 3244321) (lf 3244321))) (node (node (lf 253979) (lf 125351439925259) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 1008900880974168108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025162911) (lf 1117010363385987158) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260747) (lf 675616913140924428) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597587) (lf 3473791) (lf 738672805482364950) (lf 1597587)) (node (lf 1400875) (lf 8265060165114212745244) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 1035933474257109050) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 1130511268676403222) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046286980976582794) (lf 1116987273641295883) (lf 999900283755282474) (lf 7527046286980976582794)) (node (lf 12282388643) (lf 7114014760) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237829) (lf 8486457142587358347328) (lf 121510599237829) (lf 121510599237829)) (node (lf 1711431637323710524) (lf 1130522266477199422) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 84023517546408279781031942) (lf 1117002668079775816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96111964126363120197550110) (lf 900814488306401324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136903762026697) (lf 963882477557563468) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195179) (lf 7453232278088559411208) (lf 3195179) (lf 3195179))) (node (node (lf 999903581552459926) (lf 85767947091996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670170696942895236) (lf 954863182198292534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709958095064) (lf 1117015860944126048) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490135) (lf 7453232280287582666764) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 954848888546885643) (lf 7969885235038023893014) (lf 10000375941)) (node (lf 24741897609229) (lf 9150548916650155622428) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 112157300195386) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 1130525562596212762) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 1116992771199516683) (lf 999917870841004080) (lf 1302663)) (node (lf 11437512784544503578662) (lf 1008916274136809512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151126) (lf 1008911876761583680) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3285391) (lf 5460866824533992112136) (lf 3285391) (lf 3285391))) (node (node (lf 5972860937) (lf 116555346771979) (lf 5972860937) (lf 5972860937)) (node (lf 12953567416) (lf 8412580083304722071596) (lf 12953567416) (lf 12953567416)) (node (lf 12765570287955625000986) (lf 963886874530332756) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3424567) (lf 101164197462024) (lf 3424567) (lf 3424567))) (node (node (lf 3422904355) (lf 8486276978811053899804) (lf 3422904355) (lf 3422904355)) (node (lf 8486430125394151096454) (lf 864791191127326774) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134604253569890156580) (lf 1130485978969063432) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375461) (lf 7969849200743446724620) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 94560953106443) (lf 7969759141945038684196) (lf 1122313)) (node (lf 11611177100) (lf 819749693805658152) (lf 11611177100) (lf 11611177100)) (node (lf 1679561) (lf 7114276922) (lf 1679561) (lf 1679561)) (node (lf 958565) (lf 1130511269750145062) (lf 958565) (lf 958565))) (node (node (lf 1187977) (lf 136348770959418) (lf 7305793463174249873470) (lf 1187977)) (node (lf 9076653869361651925142) (lf 116555346772008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 7896161336625625464904) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 7010429355525432049672) (lf 3211535) (lf 3211535))) (node (node (lf 6241361947) (lf 126450683035659) (lf 6241361947) (lf 6241361947)) (node (lf 13624729795) (lf 8412634126500250615852) (lf 13624729795) (lf 13624729795)) (node (lf 15101305045) (lf 9150611997831264501844) (lf 15101305045) (lf 15101305045)) (node (lf 3440961) (lf 5682263784414951669772) (lf 3440961) (lf 3440961))) (node (node (lf 11611185315) (lf 900805692213379100) (lf 11611185315) (lf 11611185315)) (node (lf 1646791) (lf 8265096208204882935862) (lf 1646791) (lf 1646791)) (node (lf 13208400242012120989734) (lf 1130485979237498892) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506539) (lf 7010456383720266088468) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7969849205141493235732) (lf 1138821)) (node (lf 1035923583015338118) (lf 7527172387765978988572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 8486529194683838267446) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084331) (lf 1130507970007253012) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 42334217805837) (lf 136348770959400) (lf 7969849215037097885734) (lf 42334217805837)) (node (lf 91880723694654925561987088) (lf 1035927976698888232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 963886882651390098) (lf 7822338327135587500096) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2039929) (lf 138002265882672) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 963880280480464968) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834533905444192282) (lf 136347495776296) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526963769417) (lf 9150593976835685220424) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195173) (lf 828747002958528520) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 1117019159478976523) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 1116987273641672748) (lf 125908377182403) (lf 125908377182403)) (node (lf 123160269275294) (lf 1117015860944044122) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440973) (lf 6272586616372495335436) (lf 3440973) (lf 3440973)))) (node (node (node (lf 872488965) (lf 774704900767711239) (lf 7969741119849947774998) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 9150503880653881835548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 954873077803057210) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076833871) (lf 1130525562327777302) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385055) (lf 864791193341919286) (lf 8191327239711350259754) (lf 385055)) (node (lf 12013838485) (lf 954868679756480552) (lf 12013838485) (lf 12013838485)) (node (lf 990910679573217476) (lf 8265105220901695832128) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986864191) (lf 1130512371275055172) (lf 7986864191) (lf 7986864191))) (node (node (lf 963857191810515078) (lf 1008918475777507404) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105565935550638) (lf 94564040261676) (lf 105565935550638) (lf 105565935550638)) (node (lf 1117012018962530504) (lf 1035940071327088716) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3375405) (lf 765686706665242632) (lf 3375405) (lf 3375405))) (node (node (lf 794653) (lf 85769020833820) (lf 794653) (lf 794653)) (node (lf 56629748359235) (lf 1026920777309962294) (lf 56629748359235) (lf 56629748359235)) (node (lf 6778806339) (lf 137997837049864) (lf 6778806339) (lf 6778806339)) (node (lf 3473755) (lf 7305676342096147333132) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 1008892087766876188) (lf 828753601236353050) (lf 13221666949)) (node (lf 59926672416805) (lf 85769021243420) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 1008922871206674490) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 90167805607972) (lf 2056439) (lf 2056439))) (node (node (lf 1695903) (lf 116557292929082) (lf 909831590682116158) (lf 1695903)) (node (lf 101717107957927) (lf 1117002666804314152) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653084887) (lf 9150611986836148224064) (lf 135804653084887) (lf 135804653084887)) (node (lf 3416479) (lf 6124949611188743929864) (lf 3416479) (lf 3416479))) (node (node (lf 50031738740763) (lf 1008923973335646294) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 7527172396562072010796) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 963886875604074580) (lf 1810525) (lf 1810525)) (node (lf 3359035) (lf 8191210127429340741640) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 7084369465202851627036) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 7896107283534492270646) (lf 1646665) (lf 1646665)) (node (lf 15369789605) (lf 1130496974085505032) (lf 15369789605) (lf 15369789605)) (node (lf 3506533) (lf 909804097925365772) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79791760605864921497911300) (lf 105562176487464) (lf 855785095276511268) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 918828887084204072) (lf 4228259887) (lf 4228259887)) (node (lf 1843401) (lf 123152416636986) (lf 1843401) (lf 1843401)) (node (lf 8121147495) (lf 1130525563401519142) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 954868679756480523) (lf 8191246189211708604484) (lf 3422724115)) (node (lf 12953526455) (lf 1035945568885194792) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 8486457146985404858440) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 7969660047360073564168) (lf 3326223) (lf 3326223))) (node (node (lf 6241361933) (lf 136347495645195) (lf 6241361933) (lf 6241361933)) (node (lf 15235375299) (lf 7896161321232462676012) (lf 15235375299) (lf 15235375299)) (node (lf 14832803997) (lf 1026938369496268886) (lf 14832803997) (lf 14832803997)) (node (lf 3227973) (lf 666609713886167052) (lf 3227973) (lf 3227973))) (node (node (lf 15369347237) (lf 85767947239452) (lf 15369347237) (lf 15369347237)) (node (lf 14564270277) (lf 9150539923744552026166) (lf 14564270277) (lf 14564270277)) (node (lf 16577781927) (lf 1130496974353940492) (lf 16577781927) (lf 16577781927)) (node (lf 3342703) (lf 693635713857699860) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286725) (lf 3473779) (lf 747678909386244116) (lf 286725)) (node (lf 30239321546787) (lf 1116978477548388380) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490495625) (lf 963870382929657910) (lf 13490495625) (lf 13490495625)) (node (lf 1892581) (lf 1130512367516958732) (lf 1892581) (lf 1892581))) (node (node (lf 109960827576454) (lf 9060433960) (lf 101166210220070) (lf 109960827576454)) (node (lf 4228243495) (lf 1026915279751708712) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1117019159478976570) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 1130511270018580522) (lf 974903) (lf 974903))) (node (node (lf 12013707411) (lf 105562445135936) (lf 972886378545872966) (lf 12013707411)) (node (lf 34638710399019) (lf 126450683035688) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526963769431) (lf 8412679177889687191624) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 6124994647185017716744) (lf 3244315) (lf 3244315))) (node (node (lf 121506572181645) (lf 1035951066443415563) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530505183301) (lf 954857686116761644) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338139) (lf 8486511197877514797142) (lf 6510338139) (lf 6510338139)) (node (lf 3342663) (lf 7453151215494289850380) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204359) (lf 3473789) (lf 882786898207604756) (lf 1204359)) (node (lf 22542605918217) (lf 8412616103305648078876) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263389532298) (lf 900825483422728250) (lf 113263389532298) (lf 113263389532298)) (node (lf 13355938164705535475786) (lf 1130488178931875862) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 95118293082253) (lf 94564040146951) (lf 8191327237512327004198) (lf 95118293082253)) (node (lf 1466419) (lf 112155286781992) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 8486421113790339317824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130745) (lf 138001998348358) (lf 16712130745) (lf 16712130745))) (node (node (lf 14295408773) (lf 1008916277022687304) (lf 14295408773) (lf 14295408773)) (node (lf 4362575901) (lf 7822239236948668891180) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764553) (lf 954875277229064268) (lf 119311441764553) (lf 119311441764553)) (node (lf 3309863) (lf 7305649318299359805448) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 819740897712603164) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 1026915280154820652) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338141) (lf 1117019159478976602) (lf 6510338141) (lf 6510338141)) (node (lf 3391829) (lf 7453178237092054122508) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 864776894657298443) (lf 855785094336987158) (lf 4630618117)) (node (lf 783720904639398026) (lf 8486457122796149047324) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 1035937872303685690) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503516619794991923246) (lf 137999044444186) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 100061598367755) (lf 12348932144) (lf 1187975)) (node (lf 11946721428) (lf 1035933474257109032) (lf 11946721428) (lf 11946721428)) (node (lf 1761367) (lf 1008911876090445888) (lf 1761367) (lf 1761367)) (node (lf 210014640521278) (lf 1130525565549002822) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1543675913) (lf 112159515033676) (lf 1543675913) (lf 1543675913)) (node (lf 1581121) (lf 1116987273641410604) (lf 1581121) (lf 1581121)) (node (lf 51133398278171) (lf 1008918473831350348) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178801) (lf 891787497708060680) (lf 3178801) (lf 3178801))) (node (node (lf 794689) (lf 7379472334386467536924) (lf 794689) (lf 794689)) (node (lf 98531217821735768226848774) (lf 7527136373262611120182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007363) (lf 16845283376) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 972854491231944716) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 85769020735499) (lf 999900282681540634) (lf 188423)) (node (lf 90673421238057828838834188) (lf 9150593952646429409308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972619) (lf 1008923970718318650) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 1130514568150859812) (lf 2056403) (lf 2056403))) (node (node (lf 139277) (lf 125351036928011) (lf 107764488454212) (lf 139277)) (node (lf 101717107859607) (lf 1035940071326973992) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 7896125307828606435400) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178761) (lf 7969624018563054534664) (lf 3178761) (lf 3178761))) (node (node (lf 711654513434574986) (lf 1117010364392734806) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570617411) (lf 8486403088396713525292) (lf 5570617411) (lf 5570617411)) (node (lf 6510321749) (lf 116555346821204) (lf 6510321749) (lf 6510321749)) (node (lf 3522875) (lf 7969885227341442498568) (lf 3522875) (lf 3522875))) (node (node (lf 12013887651) (lf 819740900128636956) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061188665412) (lf 9150485880549023481910) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 61029808365607) (lf 1130512367248523272) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457383) (lf 7010438369321756573716) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3408249) (lf 891794094777827348) (lf 286731)) (node (lf 88858040197222780681601030) (lf 7896071240443822080028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270217) (lf 1035927976699183158) (lf 14564270217) (lf 14564270217)) (node (lf 16711999689) (lf 1130485979774369812) (lf 16711999689) (lf 16711999689))) (node (node (lf 352267) (lf 126450682626059) (lf 882806693175001126) (lf 352267)) (node (lf 12819226795) (lf 100059450884136) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 7896107289032050409536) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 1130522265135022122) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 105560230330379) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115739) (lf 1035951066443415592) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901719) (lf 1008916274136957000) (lf 8120901719) (lf 8120901719)) (node (lf 3490077) (lf 7010438362724686807048) (lf 3490077) (lf 3490077))) (node (node (lf 990878240020267148) (lf 1117015861950873696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 8412679162496524402732) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376087631) (lf 9150611998930776129622) (lf 6376087631) (lf 6376087631)) (node (lf 3162443) (lf 5682272791614206427148) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335435) (lf 3383707) (lf 8191327227616722354196) (lf 1335435)) (node (lf 1333088032240467976) (lf 7822338307344378200092) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 51132458688581) (lf 105559156588602) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742821) (lf 137998776008726) (lf 7315742821) (lf 7315742821))) (node (node (lf 6346382602072256233604) (lf 1026915279751708683) (lf 972870983906361386) (lf 6346382602072256233604)) (node (lf 1499315) (lf 123151745237032) (lf 1499315) (lf 1499315)) (node (lf 119311307530437) (lf 954868680159297600) (lf 119311307530437) (lf 119311307530437)) (node (lf 893021) (lf 1130511271360757822) (lf 893021) (lf 893021))) (node (node (lf 3691241495) (lf 1035937872303685643) (lf 3691241495) (lf 3691241495)) (node (lf 4362592315) (lf 819749697295401004) (lf 4362592315) (lf 4362592315)) (node (lf 136903762043081) (lf 954875278302806092) (lf 136903762043081) (lf 136903762043081)) (node (lf 3424553) (lf 7010510420318724866056) (lf 3424553) (lf 3424553))) (node (node (lf 12819095703) (lf 918820090991149084) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167502018) (lf 864791188308705334) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321437) (lf 9150612004428334268512) (lf 15101321437) (lf 15101321437)) (node (lf 3539285) (lf 7969732107153134878732) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000343173) (lf 918820090991050763) (lf 999900282413105174) (lf 10000343173)) (node (lf 1417261) (lf 8265105201110486532124) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 1008918473160097850) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 1130512368456482842) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 1035927976698888203) (lf 972885277557686320) (lf 1302667)) (node (lf 30239992635415) (lf 954873077803057192) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907527) (lf 1116998268757950528) (lf 65427317907527) (lf 65427317907527)) (node (lf 3219847) (lf 138002266177610) (lf 3219847) (lf 3219847))) (node (node (lf 5972877321) (lf 1008922873824018516) (lf 5972877321) (lf 5972877321)) (node (lf 4362575921) (lf 7896071249239915102252) (lf 4362575921) (lf 4362575921)) (node (lf 52232909840411) (lf 9150611993433217990732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 891813890416492552) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 774704903854850076) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 8265006136212335362102) (lf 127008023044291) (lf 127008023044291)) (node (lf 59930162520133) (lf 16845283438) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440993) (lf 909828289194442764) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 1116978478823964700) (lf 828753601907441700) (lf 1237127)) (node (lf 11611226276) (lf 1035913683316555804) (lf 11611226276) (lf 11611226276)) (node (lf 1695945) (lf 123151745499194) (lf 1695945) (lf 1695945)) (node (lf 1728691) (lf 137999849750566) (lf 1728691) (lf 1728691))) (node (node (lf 401425) (lf 9329000506) (lf 999910180299456586) (lf 401425)) (node (lf 135802505322647) (lf 1008922871206674472) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571270) (lf 8486421118188385828936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 6124985639985762959368) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 123154631229530) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 7896125292435443646508) (lf 13624713411) (lf 13624713411)) (node (lf 6241820701) (lf 1008922871877861460) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 8191327221019652587528) (lf 3350935) (lf 3350935))) (node (node (lf 55528357437477) (lf 819740901202378780) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125765) (lf 8412634131997808754742) (lf 119310502125765) (lf 119310502125765)) (node (lf 13208400242012121219142) (lf 1130525561388253192) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391851) (lf 8191029990041315360788) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 891813891221798932) (lf 548899)) (node (lf 127005875298467) (lf 8486367050803601473564) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 8486511180285328752694) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040009) (lf 1130496974890811412) (lf 2040009) (lf 2040009))) (node (node (lf 1400971) (lf 9329000488) (lf 999900283486847014) (lf 1400971)) (node (lf 35737416605737) (lf 100061598367784) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 8486403099391829803072) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 138001460478000) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1116998270033264704) (lf 1220629) (lf 1220629)) (node (lf 11584834534455804051482) (lf 125351439925288) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526426865737) (lf 8412724213885960978504) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 7969669054559328321544) (lf 3277089) (lf 3277089))) (node (node (lf 253975) (lf 1117018059967332363) (lf 253975) (lf 253975)) (node (lf 117111478853827) (lf 1026915279752085548) (lf 117111478853827) (lf 117111478853827)) (node (lf 123160269340878) (lf 1026943867054456922) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293515) (lf 7453160222693544607756) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597603) (lf 3506559) (lf 7969732112650693017622) (lf 1597603)) (node (lf 58827831877675) (lf 8412634117704157593628) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132458639373) (lf 105560230330426) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693613) (lf 1130512368188047382) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046286980775231620) (lf 1116987274916986924) (lf 101166479163434) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 136347495383080) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 954868681233039424) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056413) (lf 999903578733396030) (lf 2056413) (lf 2056413))) (node (node (lf 118209782145171) (lf 954875280517398604) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691372719) (lf 918828887084318764) (lf 106115691372719) (lf 106115691372719)) (node (lf 136904298930377) (lf 9150548943038434689100) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244331) (lf 7969741112153366380552) (lf 3244331) (lf 3244331))) (node (node (lf 253981) (lf 1008892084880736284) (lf 253981) (lf 253981)) (node (lf 8412670172895966150788) (lf 963870381587251254) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859683) (lf 9150621013826612281444) (lf 1859683) (lf 1859683)) (node (lf 3359067) (lf 7969741114352389636108) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 85767946993675) (lf 8191246163922941165590) (lf 11074117765)) (node (lf 59926403964965) (lf 1008892084881145884) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731147) (lf 1117004865827602490) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 137999044952090) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 1116992772475125814) (lf 118754638495792) (lf 1433735)) (node (lf 11437512784544503578646) (lf 1026930672914726952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441748167) (lf 9150593972437638709312) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 5534653800828964536328) (lf 3318163) (lf 3318163))) (node (node (lf 729097) (lf 1117009264881107028) (lf 729097) (lf 729097)) (node (lf 12953567416) (lf 8486367059599694495788) (lf 12953567416) (lf 12953567416)) (node (lf 12765570287955624935450) (lf 8265105231896812109908) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3473719) (lf 7231979435594699227144) (lf 3473719) (lf 3473719))) (node (node (lf 6644129827) (lf 774704904928591900) (lf 6644129827) (lf 6644129827)) (node (lf 8486466154191170060422) (lf 9150449851752004452406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 1130488177992351752) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391845) (lf 7969876222341210996748) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4899020805) (lf 94567328481320) (lf 101166076002340) (lf 4899020805)) (node (lf 1433647) (lf 94561892663336) (lf 1433647) (lf 1433647)) (node (lf 1843405) (lf 136347495645242) (lf 1843405) (lf 1843405)) (node (lf 958549) (lf 1130512369261789222) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 900825487650652224) (lf 7969876249829001691198) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1117009263874179112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 954873078205808712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244303) (lf 7231790284410349322248) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 7114276875) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 8486421102795223040044) (lf 14161600707) (lf 14161600707)) (node (lf 15101305037) (lf 9150621005030519259220) (lf 15101305037) (lf 15101305037)) (node (lf 3522881) (lf 6051198665889813790732) (lf 3522881) (lf 3522881))) (node (node (lf 125905692565667) (lf 918820090991296540) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512009) (lf 8412670160794827784246) (lf 13490512009) (lf 13490512009)) (node (lf 15504007367) (lf 1130488178260787212) (lf 15504007367) (lf 15504007367)) (node (lf 3539307) (lf 7231817312605183361044) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 8191210134026410508308) (lf 1204357)) (node (lf 1035927981061849222) (lf 7822320292945868685340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385855918090) (lf 1026920777712959542) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930564976683) (lf 1130512368053829652) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 80999653353768227677749252) (lf 864785690750451723) (lf 7305793449980110340134) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 100062672109608) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 7896125303430559924288) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 138003205521456) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295408787) (lf 963880280748900424) (lf 14295408787) (lf 14295408787)) (node (lf 4362575931) (lf 819749694074175532) (lf 4362575931) (lf 4362575931)) (node (lf 6510288969) (lf 8486529204579442917448) (lf 6510288969) (lf 6510288969)) (node (lf 3162407) (lf 6272631650169745866760) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 1117019160754192486) (lf 4228112411) (lf 4228112411)) (node (lf 117111747322053) (lf 8412724198492798189612) (lf 117111747322053) (lf 117111747322053)) (node (lf 1008928926440472734) (lf 1035953265466703962) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457357) (lf 828747003226963980) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 774704900767711243) (lf 8191102048734865047574) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 7896161312436369653788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285601103884) (lf 963880277192015930) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449960527) (lf 137998776516630) (lf 7449960527) (lf 7449960527))) (node (node (lf 647199) (lf 900819990092513334) (lf 104465953177648) (lf 647199)) (node (lf 12416491669) (lf 963875879145439272) (lf 12416491669) (lf 12416491669)) (node (lf 990910679573217428) (lf 8412679173491640680512) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986733119) (lf 1130525565414785092) (lf 7986733119) (lf 7986733119))) (node (node (lf 963870385950048390) (lf 1008918476045942860) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565935550622) (lf 1008900880973905964) (lf 105565935550622) (lf 105565935550622)) (node (lf 1117015867454570696) (lf 112157300310092) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3391789) (lf 828755799051681800) (lf 3391789) (lf 3391789))) (node (node (lf 6509797393) (lf 1116978477548240924) (lf 6509797393) (lf 6509797393)) (node (lf 56630151028807) (lf 1035927976698921014) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181492323) (lf 137998105485324) (lf 7181492323) (lf 7181492323)) (node (lf 3490139) (lf 7453250294686092181516) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 1026906486007955484) (lf 828755800259641370) (lf 13221798021)) (node (lf 33538393350157) (lf 1116978477548650524) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695947) (lf 1026937269984591930) (lf 1695947) (lf 1695947)) (node (lf 2023651) (lf 137999715532836) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 117653516009483) (lf 972881985465417790) (lf 1695919)) (node (lf 101717107957911) (lf 954875276826345512) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881943) (lf 1035933474525855808) (lf 122610110881943) (lf 122610110881943)) (node (lf 3449251) (lf 6272523563778688778248) (lf 3449251) (lf 3449251))) (node (node (lf 85231410240267290920763402) (lf 1035945571099918422) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 7822320301741961707564) (lf 4765294659) (lf 4765294659)) (node (lf 6510321755) (lf 9150548947436481200212) (lf 6510321755) (lf 6510321755)) (node (lf 3391803) (lf 7305793433487435923464) (lf 3391803) (lf 3391803))) (node (node (lf 15235063971) (lf 7379517370382741323804) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 900819987072614454) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 137997836484616) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539301) (lf 8191327223218675843084) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79174032212100) (lf 109960223064104) (lf 7969849213937586257956) (lf 79174032212100)) (node (lf 7449485359) (lf 954857684640038952) (lf 7449485359) (lf 7449485359)) (node (lf 15101141137) (lf 1117015860944044090) (lf 15101141137) (lf 15101141137)) (node (lf 8121147479) (lf 137999850258470) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 963875882433953856) (lf 8191327254005001420868) (lf 1812127763)) (node (lf 16711622839) (lf 117654858416168) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 954873079279550536) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211543) (lf 8191020976244990836744) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663780156267462668) (lf 136348770959450) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8338874188302428700867) (lf 954857685043019820) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832738461) (lf 1035945568885227606) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 828743704692031500) (lf 3162439) (lf 3162439))) (node (node (lf 125905692565637) (lf 1008892084880883740) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646789) (lf 963870381855916086) (lf 1646789) (lf 1646789)) (node (lf 15503777959) (lf 76973666074636) (lf 15503777959) (lf 15503777959)) (node (lf 3482023) (lf 828753600833699860) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 7010528441314304147476) (lf 548869)) (node (lf 56627600613411) (lf 7379562406379015110684) (lf 56627600613411) (lf 56627600613411)) (node (lf 1777865) (lf 9150548930943806783542) (lf 1777865) (lf 1777865)) (node (lf 15504023753) (lf 1130514566540247052) (lf 15504023753) (lf 15504023753))) (node (node (lf 1138699) (lf 123154362794024) (lf 891803990382477350) (lf 1138699)) (node (lf 7449468967) (lf 1035922479140667432) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 136347495776314) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 1130512369530224682) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1008911876090232843) (lf 8191327257303536304202) (lf 14161191059)) (node (lf 34638710399003) (lf 7114276904) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288983) (lf 8486466154184659615816) (lf 6510288983) (lf 6510288983)) (node (lf 3277083) (lf 6272568599774962565128) (lf 3277083) (lf 3277083))) (node (node (lf 86321998758028) (lf 123152416636935) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042054213) (lf 9150539918246993887276) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338135) (lf 1008923971389489238) (lf 6510338135) (lf 6510338135)) (node (lf 3408201) (lf 7969660049559096819724) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335431) (lf 3506557) (lf 7969885233938512265236) (lf 1335431)) (node (lf 26940786663433) (lf 8486403079600620503068) (lf 26940786663433) (lf 26940786663433)) (node (lf 112163810721930) (lf 918839882200645690) (lf 112163810721930) (lf 112163810721930)) (node (lf 13355938164705535475754) (lf 1130493676490096662) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 95118293049477) (lf 94567328858156) (lf 972868786359828518) (lf 95118293049477)) (node (lf 3959873587) (lf 116553870164008) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 918839884214009920) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16711884985) (lf 138003206307928) (lf 16711884985) (lf 16711884985))) (node (node (lf 954848892909928580) (lf 1026930672914726919) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094009373) (lf 819749696221659180) (lf 4094009373) (lf 4094009373)) (node (lf 136903762043093) (lf 8265096220299510841420) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326247) (lf 7969732104954111623176) (lf 3326247) (lf 3326247))) (node (node (lf 10671579287) (lf 85765799608348) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 9150611975841031946284) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338137) (lf 136347495776346) (lf 6510338137) (lf 6510338137)) (node (lf 3424597) (lf 7969687071156861091852) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630683653) (lf 900805696441352220) (lf 882806692101259286) (lf 4630683653)) (node (lf 95669055742090) (lf 954848890023739420) (lf 95669055742090) (lf 95669055742090)) (node (lf 14832738501) (lf 109958276907066) (lf 14832738501) (lf 14832738501)) (node (lf 958563) (lf 138001058578458) (lf 958563) (lf 958563))) (node (node (lf 1302673) (lf 1008906381149601846) (lf 882809985133166640) (lf 1302673)) (node (lf 12349374612) (lf 105560230330408) (lf 12349374612) (lf 12349374612)) (node (lf 48934106488855) (lf 1026926274868363328) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014103650366) (lf 138001997742150) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5972877333) (lf 1117004867103031372) (lf 5972877333) (lf 5972877333)) (node (lf 35738356260913) (lf 7379562415175108132908) (lf 35738356260913) (lf 35738356260913)) (node (lf 51133398212635) (lf 9150593979034708475980) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211569) (lf 972852292208689160) (lf 3211569) (lf 3211569))) (node (node (lf 10625756967207314882576) (lf 7527046286976412385308) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 98531217821735768159698950) (lf 7822284278442500816950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 138001460928574) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 855785093665898508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 1116978477548142599) (lf 7453340374375221149722) (lf 319495)) (node (lf 90673421238059478307602444) (lf 8486529180390187106332) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972615) (lf 1026938369496236090) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 1130525563267301412) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 126450682773515) (lf 972886383511928902) (lf 3288473613)) (node (lf 105015642841255) (lf 112157300195368) (lf 105015642841255) (lf 105015642841255)) (node (lf 118211661586583) (lf 918844281186779208) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 5534689829625983565832) (lf 3227913) (lf 3227913))) (node (node (lf 86871888846986) (lf 1117010363385823243) (lf 86871888846986) (lf 86871888846986)) (node (lf 5570650179) (lf 900814490588217388) (lf 5570650179) (lf 5570650179)) (node (lf 6510321741) (lf 1117009263874228308) (lf 6510321741) (lf 6510321741)) (node (lf 3244351) (lf 8191246156226359771144) (lf 3244351) (lf 3244351))) (node (node (lf 15235113123) (lf 8264961085922410414108) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061188665352) (lf 7822338321638029361206) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 65428391780391) (lf 909801899371872264) (lf 65428391780391) (lf 65428391780391)) (node (lf 3506535) (lf 7231799298206673846292) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 548875) (lf 3424633) (lf 972858889278455828) (lf 548875)) (node (lf 88859811084653856798556166) (lf 864776896402423836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 100062672404534) (lf 1663051) (lf 1663051)) (node (lf 2040037) (lf 1130488178797658132) (lf 2040037) (lf 2040037))) (node (node (lf 614411) (lf 7113867271) (lf 891813892429758502) (lf 614411)) (node (lf 12819226791) (lf 864791188308672552) (lf 12819226791) (lf 12819226791)) (node (lf 102157552558725185994768402) (lf 900825484630753344) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 1130525563669954602) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 105562445267008) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 123152416636968) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 1026930672914874440) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522845) (lf 7231799291609604079624) (lf 3522845) (lf 3522845))) (node (node (lf 120956816359564) (lf 1117015860944044043) (lf 120956816359564) (lf 120956816359564)) (node (lf 97926090784102505085681668) (lf 8486466138791496826924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376087583) (lf 1035945569153761366) (lf 6376087583) (lf 6376087583)) (node (lf 3195211) (lf 6051207673089068548108) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 3408255) (lf 828747003898052630) (lf 1597579)) (node (lf 1333091880732508168) (lf 7896125283639350624284) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 59928551710789) (lf 1008911876090232890) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742797) (lf 138001058545686) (lf 7315742797) (lf 7315742797))) (node (node (lf 7526974222789667537028) (lf 94567328989228) (lf 855785095679164458) (lf 7526974222789667537028)) (node (lf 1466531) (lf 125351036928040) (lf 1466531) (lf 1466531)) (node (lf 121510330785941) (lf 8265096213702441074752) (lf 121510330785941) (lf 121510330785941)) (node (lf 892989) (lf 1130512370872401982) (lf 892989) (lf 892989))) (node (node (lf 5838725143) (lf 109960491778120) (lf 5838725143) (lf 5838725143)) (node (lf 4362592311) (lf 9150404810258172526636) (lf 4362592311) (lf 4362592311)) (node (lf 123709622493385) (lf 9150539935839179931724) (lf 123709622493385) (lf 123709622493385)) (node (lf 3457321) (lf 7231871349203642138632) (lf 3457321) (lf 3457321))) (node (node (lf 14966579351) (lf 954848888546983964) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 900819985864540214) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321433) (lf 1035951066711900256) (lf 15101321433) (lf 15101321433)) (node (lf 3359063) (lf 6272640659568023879692) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 918820095219302428) (lf 7969849206241004863510) (lf 11074084997)) (node (lf 26941055131685) (lf 8486466129995403804700) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1026932871938015290) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1130514567479771162) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 100064618692662) (lf 972886377069330480) (lf 1433739)) (node (lf 34638307581975) (lf 963880277192015912) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 8412724209487914467392) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 138003205701720) (lf 3227907) (lf 3227907))) (node (node (lf 172041) (lf 1026937269984591883) (lf 172041) (lf 172041)) (node (lf 1441187619047702576) (lf 864785692495446060) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 50033349713947) (lf 9150621000632472748108) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359031) (lf 972878683709308936) (lf 3359031) (lf 3359031))) (node (node (lf 6644080675) (lf 8264916049926136627228) (lf 6644080675) (lf 6644080675)) (node (lf 127008023109831) (lf 8412580088802280210486) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134604257418382426180) (lf 1130480481410842632) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490145) (lf 101164465897484) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 94560953106439) (lf 7305658340891777351716) (lf 1368199)) (node (lf 11611226252) (lf 9150620974244193681436) (lf 11611226252) (lf 11611226252)) (node (lf 1843407) (lf 125351037190202) (lf 1843407) (lf 1843407)) (node (lf 1126035161941164210) (lf 138001058676774) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 9731940489) (lf 136348502523962) (lf 999917876880851032) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1026937269984591912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 918844282260521032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293453) (lf 666607514862911496) (lf 3293453) (lf 3293453))) (node (node (lf 1946378261) (lf 125351037190155) (lf 1946378261) (lf 1946378261)) (node (lf 14161584323) (lf 918828888023990316) (lf 14161584323) (lf 14161584323)) (node (lf 6241755165) (lf 9150593983432754987092) (lf 6241755165) (lf 6241755165)) (node (lf 3375425) (lf 972852293685411848) (lf 3375425) (lf 3375425))) (node (node (lf 55528088969221) (lf 9150404801462079504412) (lf 55528088969221) (lf 55528088969221)) (node (lf 13490512069) (lf 9150503894947532996662) (lf 13490512069) (lf 13490512069)) (node (lf 13208400242012121219110) (lf 137997836992520) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441003) (lf 6125012668180596998164) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 972878684514615316) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 864776897476165660) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979607107) (lf 1008906379203444790) (lf 58829979607107) (lf 58829979607107)) (node (lf 136354878750920) (lf 137998641790996) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1663115) (lf 136348502523944) (lf 101166210727974) (lf 1663115)) (node (lf 26941055115281) (lf 1008906378532012072) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134467) (lf 900825485704495168) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 138001863180336) (lf 16577650871) (lf 16577650871))) (node (node (lf 5704491029) (lf 954873081225707592) (lf 5704491029) (lf 5704491029)) (node (lf 11584834534455803985946) (lf 1117018059967332392) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 5973385289) (lf 8486511190180933402696) (lf 5973385289) (lf 5973385289)) (node (lf 3293473) (lf 8191029983444245594120) (lf 3293473) (lf 3293473))) (node (node (lf 516127) (lf 1117018061242564708) (lf 516127) (lf 516127)) (node (lf 117111747289283) (lf 1035922479141044268) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926440472734) (lf 1035951066443415642) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375437) (lf 7969669056758351577100) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 747680004737122326) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 8486421093999130017820) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124504285601153092) (lf 1116998268757737530) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315497005) (lf 1130514567211335702) (lf 7315497005) (lf 7315497005))) (node (node (lf 253969) (lf 100059450884107) (lf 7969849217236121141290) (lf 253969)) (node (lf 12416606373) (lf 900825483422728232) (lf 12416606373) (lf 12416606373)) (node (lf 119311307415701) (lf 9150539929242110165056) (lf 119311307415701) (lf 119311307415701)) (node (lf 2048220) (lf 1130525565012131902) (lf 2048220) (lf 2048220))) (node (node (lf 118209782210711) (lf 112156226453515) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691372703) (lf 954857684640153644) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008925627905638600) (lf 1008918473160212556) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3309867) (lf 8191102041038283653128) (lf 3309867) (lf 3309867))) (node (node (lf 532511) (lf 1026906483658653724) (lf 532511) (lf 532511)) (node (lf 8412670172896167501956) (lf 100061598400566) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 1117018059967381604) (lf 6913040483) (lf 6913040483)) (node (lf 3391835) (lf 828755799320117260) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 85771235835932) (lf 8191327228716233981974) (lf 13221601413)) (node (lf 33538393350181) (lf 1026906483659063324) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989319) (lf 963886874261880890) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 1130494776941264932) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 105557411708939) (lf 882809992917844030) (lf 1695879)) (node (lf 11437512780695877238806) (lf 1035937872303685672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748119) (lf 8486529200181396406336) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326211) (lf 5682227753418909384712) (lf 3326211) (lf 3326211))) (node (node (lf 1269787) (lf 1117009263874179083) (lf 1269787) (lf 1269787)) (node (lf 1581246) (lf 864785693569187884) (lf 1581246) (lf 1581246)) (node (lf 12765561280206010400794) (lf 8412679184486756958292) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3506487) (lf 7305766411889671651336) (lf 3506487) (lf 3506487))) (node (node (lf 11208532131) (lf 9150359765465805717532) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093574) (lf 7527172402059630149686) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13134604257418382180388) (lf 1130493675550572552) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3424613) (lf 7453376395475658784780) (lf 3424613) (lf 3424613)))) (node (node (node (lf 40134925950981) (lf 100064618266664) (lf 891802890870849572) (lf 40134925950981)) (node (lf 3288719403) (lf 864785690750451752) (lf 3288719403) (lf 3288719403)) (node (lf 15101173905) (lf 1026943867054456890) (lf 15101173905) (lf 15101173905)) (node (lf 2023543) (lf 1130514568285077542) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 900825487919087680) (lf 7969885257028256448574) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1008923970718318632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 8265096218100487585864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 7305577260705321746440) (lf 3260687) (lf 3260687))) (node (node (lf 33537051025421) (lf 9329000538) (lf 33537051025421) (lf 33537051025421)) (node (lf 15235342531) (lf 918828889097732140) (lf 15235342531) (lf 15235342531)) (node (lf 15101304989) (lf 1117009263874359380) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 6124985642184786214924) (lf 3547567) (lf 3547567))) (node (node (lf 15369281699) (lf 954848888547131420) (lf 15369281699) (lf 15369281699)) (node (lf 14564270279) (lf 8486457137089800208438) (lf 14564270279) (lf 14564270279)) (node (lf 15504007335) (lf 1130493675819008012) (lf 15504007335) (lf 15504007335)) (node (lf 3285391) (lf 7305604288900155785236) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 7305793440084505690132) (lf 1335429)) (node (lf 1035927981531652230) (lf 7896107269240841109532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 9150611981338590085174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 1130514567077117972) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000833945388945089052676) (lf 900814492534374444) (lf 7969876236634862157862) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 1116992771199516712) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51132995625029) (lf 918839883140268096) (lf 51132995625029) (lf 51132995625029)) (node (lf 206716307161204) (lf 138003608223792) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10537312389) (lf 109960223211592) (lf 10537312389) (lf 10537312389)) (node (lf 4094124077) (lf 7084369473998944649260) (lf 4094124077) (lf 4094124077)) (node (lf 8120967257) (lf 1026930673317609544) (lf 8120967257) (lf 8120967257)) (node (lf 3211559) (lf 738665108900970504) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 136347495776263) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 1008900881645305900) (lf 125907840344261) (lf 125907840344261)) (node (lf 122609909481630) (lf 125351439925338) (lf 122609909481630) (lf 122609909481630)) (node (lf 3490125) (lf 7010456379322219577356) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 85765799510027) (lf 765694403246637078) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 954848888949997596) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13758980293) (lf 109957203165242) (lf 13758980293) (lf 13758980293)) (node (lf 7449960495) (lf 1130493676758532122) (lf 7449960495) (lf 7449960495))) (node (node (lf 647215) (lf 954863185621057590) (lf 107764488110128) (lf 647215)) (node (lf 12349489316) (lf 105559156588584) (lf 12349489316) (lf 12349489316)) (node (lf 972894631594852500) (lf 8486466149786613104704) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7449862207) (lf 138001863524420) (lf 7449862207) (lf 7449862207))) (node (node (lf 963870386419851398) (lf 1026932871938015243) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565935485086) (lf 1026915279751823404) (lf 105565935485086) (lf 105565935485086)) (node (lf 1117015867454554312) (lf 1117004865827717196) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3440941) (lf 7231889363602151653384) (lf 3440941) (lf 3440941))) (node (node (lf 6510092317) (lf 6715389547731715719196) (lf 6510092317) (lf 6510092317)) (node (lf 56630687899719) (lf 100062672142390) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023779) (lf 137998776573974) (lf 15504023779) (lf 15504023779)) (node (lf 3539291) (lf 7969759128750899150860) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7231862348606289805445) (lf 1035913685262712860) (lf 101165404913690) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 8412724189696705167388) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695943) (lf 1035944469373550650) (lf 1695943) (lf 1695943)) (node (lf 2023635) (lf 138001058660388) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581133446) (lf 9060433978) (lf 104465953570878) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 112156226453544) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 9150620994035402981440) (lf 135804250415303) (lf 135804250415303)) (node (lf 3514795) (lf 630578717843881992) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 1035945568885194763) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 7896107278036934131756) (lf 5033730115) (lf 5033730115)) (node (lf 6241869909) (lf 1008922871206723668) (lf 6241869909) (lf 6241869909)) (node (lf 3440955) (lf 7969876220142187741192) (lf 3440955) (lf 3440955))) (node (node (lf 11476983971) (lf 7527091322972686172188) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 8265042165009354391606) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 138001058430984) (lf 15369543845) (lf 15369543845)) (node (lf 3359079) (lf 6124994653782087483412) (lf 3359079) (lf 3359079)))) (node (node (node (lf 900799099506311300) (lf 116557292929064) (lf 7969876235535350530084) (lf 900799099506311300)) (node (lf 3154468903) (lf 963864884028997672) (lf 3154468903) (lf 3154468903)) (node (lf 1646737) (lf 1035953265466703930) (lf 1646737) (lf 1646737)) (node (lf 8121147447) (lf 138000118186026) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 963875879145439243) (lf 972885279034245188) (lf 5570256915)) (node (lf 136902151184567) (lf 1117010363385823272) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 9150539933640156676168) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 666607519023661064) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 1026943869403299936) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 1008927826794610844) (lf 117654858448982) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211591) (lf 7010429357724455305228) (lf 3211591) (lf 3211591))) (node (node (lf 15369281669) (lf 1026906483658801180) (lf 15369281669) (lf 15369281669)) (node (lf 13490495625) (lf 8265105215404137693238) (lf 13490495625) (lf 13490495625)) (node (lf 127008828350631) (lf 137998104920076) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359091) (lf 7231871355800711905300) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548871) (lf 3252619) (lf 7231889370199221420052) (lf 548871)) (node (lf 56628003282983) (lf 7527136358968959959068) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564270217) (lf 1008906378532306998) (lf 14564270217) (lf 14564270217)) (node (lf 2040039) (lf 1130525561656688652) (lf 2040039) (lf 2040039))) (node (node (lf 106507) (lf 125351036780551) (lf 972868784883105830) (lf 106507)) (node (lf 7449600047) (lf 94565113888808) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 7527172407557188288576) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 1130514568553513002) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 1026926274868150283) (lf 972888577569128522) (lf 10403111059)) (node (lf 33539064422427) (lf 136347495645224) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426882121) (lf 963880278534307912) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293467) (lf 675614714117668872) (lf 3293467) (lf 3293467))) (node (node (lf 120956816408724) (lf 123154362876000) (lf 120956816408724) (lf 120956816408724)) (node (lf 46734143692805) (lf 963864884297777196) (lf 46734143692805) (lf 46734143692805)) (node (lf 6510338127) (lf 9150593984532266614870) (lf 6510338127) (lf 6510338127)) (node (lf 3457353) (lf 8191020978444014092300) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597575) (lf 3539325) (lf 8191246162823429537812) (lf 1597575)) (node (lf 26940786647049) (lf 900805694495195164) (lf 26940786647049) (lf 26940786647049)) (node (lf 113263322349706) (lf 954868679756480570) (lf 113263322349706) (lf 113263322349706)) (node (lf 13355929156955920744490) (lf 1130494776001740822) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 112710479093893) (lf 1008900883591462956) (lf 101166478655530) (lf 112710479093893)) (node (lf 3691405347) (lf 117653516009512) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726246480931749908) (lf 9150503900445091135552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905708208312) (lf 138003608961118) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1237015) (lf 1026930672914726923) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8264961094718503436332) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 8412670172889455689804) (lf 123709622509769) (lf 123709622509769)) (node (lf 3375401) (lf 6272640657369000624136) (lf 3375401) (lf 3375401))) (node (node (lf 12819095707) (lf 864776894657396764) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 9150620983040286703660) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510321753) (lf 8486529217773582450784) (lf 6510321753) (lf 6510321753)) (node (lf 3473749) (lf 8191048000041778364428) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630814725) (lf 918820090991050759) (lf 891813891356016662) (lf 4630814725)) (node (lf 94569476931722) (lf 9150539909450900865052) (lf 94569476931722) (lf 94569476931722)) (node (lf 13758931085) (lf 1117002666804314170) (lf 13758931085) (lf 13758931085)) (node (lf 958547) (lf 1130507970409906202) (lf 958547) (lf 958547))) (node (node (lf 1433745) (lf 1008906378532012043) (lf 972881979022753840) (lf 1433745)) (node (lf 1499191) (lf 1116998268757737512) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 1035933474257322048) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 1130522267282505802) (lf 3187075) (lf 3187075))) (node (node (lf 188425) (lf 116554273030155) (lf 188425) (lf 188425)) (node (lf 4362592317) (lf 7527136367765052981292) (lf 4362592317) (lf 4362592317)) (node (lf 52232909905995) (lf 8486529206778466173004) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244337) (lf 855785093397463048) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 7822194192156302082076) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 7896071254737473241142) (lf 118210990497987) (lf 118210990497987)) (node (lf 1035953273856082082) (lf 138002266234954) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342687) (lf 882806691430170636) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 1116978478555529244) (lf 7969849208440028119066) (lf 581639)) (node (lf 95119232770189) (lf 1026906484061798428) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101190349) (lf 1035945568885194810) (lf 15101190349) (lf 15101190349)) (node (lf 1859795) (lf 137999716040740) (lf 1859795) (lf 1859795))) (node (node (lf 139273) (lf 7114014727) (lf 999907981276201030) (lf 139273)) (node (lf 105015642841239) (lf 1117004865827602472) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 8265060189303468556360) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 5682263782215928414216) (lf 3178765) (lf 3178765))) (node (node (lf 85772310036618) (lf 1117010364661170262) (lf 85772310036618) (lf 85772310036618)) (node (lf 6644392003) (lf 9150485875051465343020) (lf 6644392003) (lf 6644392003)) (node (lf 6510321693) (lf 8412724220483030745172) (lf 6510321693) (lf 6510321693)) (node (lf 3277119) (lf 891787500392595464) (lf 3277119) (lf 3277119))) (node (node (lf 8338730055520019054755) (lf 8412535038512355262492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477229061188648968) (lf 918834385582129206) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 61029808136231) (lf 1130514566271811592) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539303) (lf 7305586274501646270484) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 855785094202769428) (lf 286739)) (node (lf 88859811120685952419553286) (lf 8265006121918684200988) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50033081294923) (lf 1116992771199811638) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876169) (lf 1130493676355878932) (lf 1876169) (lf 1876169))) (node (node (lf 1155211) (lf 9060565032) (lf 909828290939273254) (lf 1155211)) (node (lf 104465350082726) (lf 900819985864507432) (lf 104465350082726) (lf 104465350082726)) (node (lf 14430150867) (lf 8265042170506912530496) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 138000118693930) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 1117015860944044072) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769429) (lf 109958277054536) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 7305586267904576503816) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 1035953265466703883) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 9150548925446248644652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 105784551419033653416149022) (lf 9150621006130030886998) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244363) (lf 6272568601973985820684) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335443) (lf 3441023) (lf 6272631657866327261206) (lf 1335443)) (node (lf 1333091880732491784) (lf 918820091930968092) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 42336231399437) (lf 1026926274868150330) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 1130507970141470742) (lf 7315742765) (lf 7315742765))) (node (node (lf 7527046280383705464964) (lf 1116987274648551468) (lf 972878685991010346) (lf 7527046280383705464964)) (node (lf 1466515) (lf 126450682773544) (lf 1466515) (lf 1466515)) (node (lf 117112149942421) (lf 8412670166292385923136) (lf 117112149942421) (lf 117112149942421)) (node (lf 761917) (lf 1130514569895690302) (lf 761917) (lf 761917))) (node (node (lf 5838921751) (lf 1117002667811340360) (lf 5838921751) (lf 5838921751)) (node (lf 4228341815) (lf 864785690750566444) (lf 4228341815) (lf 4228341815)) (node (lf 136904298930389) (lf 8265105227498765598796) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522857) (lf 7305658325498614562824) (lf 3522857) (lf 3522857))) (node (node (lf 14966841503) (lf 963856087935942684) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 918834384642457654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305049) (lf 9150621011627589025888) (lf 15101305049) (lf 15101305049)) (node (lf 3424599) (lf 828753600296828940) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 954848891969896476) (lf 7969876227838769135638) (lf 13221568645)) (node (lf 26941055131661) (lf 963856089278496796) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1035940071326974010) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 1130522264061280282) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 1116992772206690358) (lf 972888576092618800) (lf 1695883)) (node (lf 11437260579116744491030) (lf 109957203165224) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038939215151174) (lf 8486511185782886891584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3252619) (lf 138003608354910) (lf 3252619) (lf 3252619))) (node (node (lf 729109) (lf 1035944469373550603) (lf 729109) (lf 729109)) (node (lf 12953567416) (lf 8265006130714777223212) (lf 12953567416) (lf 12953567416)) (node (lf 12765570287955625001034) (lf 1117004865827848268) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3408183) (lf 999900281473581064) (lf 3408183) (lf 3408183))) (node (node (lf 2886000675) (lf 8412490002516081475612) (lf 2886000675) (lf 2886000675)) (node (lf 7896134315035445444742) (lf 8486367065097252634678) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13134604257418382426148) (lf 1130484879457419272) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3514795) (lf 7453340366678639755276) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 94567060045864) (lf 7969741127546529169444) (lf 1630343)) (node (lf 95119165653132) (lf 1116978477548781596) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101173961) (lf 126450683035706) (lf 15101173961) (lf 15101173961)) (node (lf 991349) (lf 1130507971215212582) (lf 991349) (lf 991349))) (node (node (lf 1187981) (lf 136347495383051) (lf 122058139615326) (lf 1187981)) (node (lf 9076653869361651925158) (lf 1035944469373550632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 9150503904843137646664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 828743704423596040) (lf 3162383) (lf 3162383))) (node (node (lf 1946378253) (lf 126452897726554) (lf 1946378253) (lf 1946378253)) (node (lf 15235326147) (lf 8265060173910305767468) (lf 15235326147) (lf 15235326147)) (node (lf 105180088500219139439820828) (lf 8486529211176512684116) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3408193) (lf 5534689831825006821388) (lf 3408193) (lf 3408193))) (node (node (lf 10773096719422698307588) (lf 864776894657544220) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564270279) (lf 954863182601158710) (lf 14564270279) (lf 14564270279)) (node (lf 13208400238163494748198) (lf 1130484879725854732) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457387) (lf 828747003763834900) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 7453340371076686266388) (lf 1106053)) (node (lf 819750800901554310) (lf 9150449837458353291292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 9150593966940080570422) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084363) (lf 138001058529300) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1155085) (lf 136347495235595) (lf 7231979452087373643814) (lf 1155085)) (node (lf 35737416572945) (lf 1026920777309929512) (lf 35737416572945) (lf 35737416572945)) (node (lf 14430134419) (lf 9150485886046581620800) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 138001997414448) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10537312403) (lf 954873081494143048) (lf 10537312403) (lf 10537312403)) (node (lf 11584825526706189451290) (lf 1117019159478976552) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8120901717) (lf 1008916274808094792) (lf 8120901717) (lf 8120901717)) (node (lf 3178789) (lf 675614718278418440) (lf 3178789) (lf 3178789))) (node (node (lf 778271) (lf 126450951569419) (lf 778271) (lf 778271)) (node (lf 125907840311491) (lf 94565114265644) (lf 125907840311491) (lf 125907840311491)) (node (lf 123160269340830) (lf 123152416637018) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391821) (lf 6125012663782550487052) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1089541) (lf 85770966990876) (lf 828753600967917590) (lf 1089541)) (node (lf 58827831861283) (lf 918820093004709916) (lf 58827831861283) (lf 58827831861283)) (node (lf 12249124504285601153036) (lf 918844280247222330) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449960551) (lf 1130522263792844822) (lf 7449960551) (lf 7449960551))) (node (node (lf 253963) (lf 864791188308672523) (lf 7969876238833885413418) (lf 253963)) (node (lf 12416606357) (lf 918839882200645672) (lf 12416606357) (lf 12416606357)) (node (lf 121510330671253) (lf 963875879414054976) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986864223) (lf 138001460871230) (lf 7986864223) (lf 7986864223))) (node (node (lf 819742003734659206) (lf 112159514902604) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864796144030826654) (lf 963864884029112364) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1117015867454570708) (lf 1026932871938129996) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326251) (lf 747672312316477448) (lf 3326251) (lf 3326251))) (node (node (lf 532509) (lf 1035913683047612444) (lf 532509) (lf 532509)) (node (lf 1630279) (lf 1008906378532044854) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 1117019159479009382) (lf 7181475939) (lf 7181475939)) (node (lf 3440987) (lf 7010528436916257636364) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 1008892084880637963) (lf 6272631660065350516762) (lf 11074183301)) (node (lf 26941055082509) (lf 1035913683048022044) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 116554273030202) (lf 7449731143) (lf 7449731143)) (node (lf 13651122103079349665842) (lf 1130496975964553252) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1433759) (lf 109960491499578) (lf 891817192172601406) (lf 1433759)) (node (lf 11437512784544503480342) (lf 109958276907048) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610110881991) (lf 1026926275271098432) (lf 122610110881991) (lf 122610110881991)) (node (lf 3350935) (lf 6051162634893771505672) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 117656804606038) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581240) (lf 9150449846254446313516) (lf 1581240) (lf 1581240)) (node (lf 12765570287405265141786) (lf 8486466160781729382484) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522871) (lf 7969849198544423469064) (lf 3522871) (lf 3522871))) (node (node (lf 11476967587) (lf 819740897981153308) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 7822320307239519846454) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789637) (lf 1130494775062216712) (lf 15369789637) (lf 15369789637)) (node (lf 3457381) (lf 7969885229540465754124) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4899282953) (lf 9060171816) (lf 972867685371478052) (lf 4899282953)) (node (lf 3288719399) (lf 900814488306286632) (lf 3288719399) (lf 3288719399)) (node (lf 1679505) (lf 1035951066443415610) (lf 1679505) (lf 1679505)) (node (lf 991351) (lf 1130522264866586662) (lf 991351) (lf 991351))) (node (node (lf 1812111379) (lf 954868683179196480) (lf 7969885260326791331908) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 1026938369496236072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 8412670170690432434248) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 7453151213295266594824) (lf 3293455) (lf 3293455))) (node (node (lf 1946329101) (lf 136348502523994) (lf 1946329101) (lf 1946329101)) (node (lf 14161633475) (lf 9150503889449974857772) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 1008923970718351446) (lf 14832804045) (lf 14832804045)) (node (lf 3178821) (lf 6272559594774731063308) (lf 3178821) (lf 3178821))) (node (node (lf 11611185285) (lf 963856087936090140) (lf 11611185285) (lf 11611185285)) (node (lf 13490512009) (lf 954863183674900534) (lf 13490512009) (lf 13490512009)) (node (lf 16577781959) (lf 1130494775330652172) (lf 16577781959) (lf 16577781959)) (node (lf 3309935) (lf 7969687075554907602964) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 7453367392674450538516) (lf 1597573)) (node (lf 8486322024707295297670) (lf 900805693421453340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 9150620988537844842550) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076604459) (lf 1130522263658627092) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 900814492802809900) (lf 7969885243834116915238) (lf 81000834017446539126980612)) (node (lf 11215908654132681310224) (lf 105557411708968) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 46734814781461) (lf 8265060184905422045248) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583256) (lf 16845226032) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108525670533) (lf 109957203165195) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124061) (lf 7379517379178834346028) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 9150611991234194735176) (lf 8120901705) (lf 8120901705)) (node (lf 3227943) (lf 828752500516749320) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 136348770959466) (lf 4228112407) (lf 4228112407)) (node (lf 125908377215173) (lf 9150593961442522431532) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 1117018059967332442) (lf 1843297) (lf 1843297)) (node (lf 3342675) (lf 7231817308207136849932) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409392645) (lf 864776894657298439) (lf 7010528442413815775254) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 8265096193911231774748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738507) (lf 1008916274136809530) (lf 14832738507) (lf 14832738507)) (node (lf 7449927759) (lf 1130494776270176282) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723245044590002182) (lf 963870384875814966) (lf 108863999754288) (lf 81605370723245044590002182)) (node (lf 12349489300) (lf 1008911876090232872) (lf 12349489300) (lf 12349489300)) (node (lf 990909030104334484) (lf 963875880487796800) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 210014640652382) (lf 1130514570432561222) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7896026205551422750854) (lf 1035940071326973963) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864796144030826654) (lf 1035922479140782124) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52233044189259) (lf 8412724216084984234060) (lf 52233044189259) (lf 52233044189259)) (node (lf 3457325) (lf 7969759126551875895304) (lf 3457325) (lf 3457325))) (node (node (lf 532497) (lf 774704901707366428) (lf 532497) (lf 532497)) (node (lf 98530627489893313900199942) (lf 1116992771199549494) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789635) (lf 137999716098084) (lf 15369789635) (lf 15369789635)) (node (lf 3195229) (lf 8191120057635816423436) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1105927) (lf 1035913683047514123) (lf 855785094605422618) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 8486511165991677591580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1827023) (lf 116555346772026) (lf 1827023) (lf 1827023)) (node (lf 2023603) (lf 1130507971080994852) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 6040272907) (lf 891820490707484740) (lf 1187857)) (node (lf 105015777091735) (lf 1008918473160097832) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 1116998268758081600) (lf 119311441649815) (lf 119311441649815)) (node (lf 3547567) (lf 828739306377019400) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897477251082) (lf 117656804737110) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5570601027) (lf 8265042159511796252716) (lf 5570601027) (lf 5570601027)) (node (lf 6241869901) (lf 1026937269984641108) (lf 6241869901) (lf 6241869901)) (node (lf 3473723) (lf 8191237149027105013768) (lf 3473723) (lf 3473723))) (node (node (lf 12013854883) (lf 7822239228152575868956) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 8412616117599299239990) (lf 48933166964745) (lf 48933166964745)) (node (lf 125909249589412) (lf 1130507969201946632) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408231) (lf 675621311187435540) (lf 3408231) (lf 3408231)))) (node (node (node (lf 900799099506311300) (lf 117656804573224) (lf 8191327236412815376420) (lf 900799099506311300)) (node (lf 4228243499) (lf 94564040146984) (lf 4228243499) (lf 4228243499)) (node (lf 1843345) (lf 125351439925306) (lf 1843345) (lf 1843345)) (node (lf 974951) (lf 138001058709546) (lf 974951) (lf 974951))) (node (node (lf 10134659219) (lf 105562176700480) (lf 7969903275824812474438) (lf 10134659219)) (node (lf 16711688377) (lf 123151745499176) (lf 16711688377) (lf 16711688377)) (node (lf 5973401685) (lf 963880277460566088) (lf 5973401685) (lf 5973401685)) (node (lf 3277079) (lf 5682272789415183171592) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230805) (lf 1026943867054456843) (lf 121506572230805) (lf 121506572230805)) (node (lf 55530505150531) (lf 8412670155297269645356) (lf 55530505150531) (lf 55530505150531)) (node (lf 1826911) (lf 1117010363385856086) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 7231790286609372577804) (lf 3227975) (lf 3227975))) (node (node (lf 1026915284114751620) (lf 1035913683047759900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 8412679167994082541622) (lf 14564270277) (lf 14564270277)) (node (lf 135805189808295) (lf 1130507969470382092) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391859) (lf 7305658332095684329492) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p39089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x388403d814d1bd908d619d88a51d520be46e58341046a031c8aa48a58676476419e433b867622928ecc235018e034c8aac28d1cf63a7c11282211bda399c026807a914b22948f386630cb203140d781ab034e3b3c71d8e5301f64764765916b1d8a13d42668b8690df20ac3fe4749812647aa370c44108451b1604a91548bd71b4c391433b8d66198c32c80c5019603640d781ab034e3b3c72985890a96475c765916b084613d44e48441031108d6331865914fe1b8411a81af034e3b3c72985890a9629f4765916b09e908d65438a7310e647ac7478235046e17ac19d862b0b6e21b4437887114fe479c193874906720cf416380c7051a39ec74f820b0e3e1b3c37986c5017e03940748e091bda47c6024807a8d8b475420986c50c46478641687eb903e1faa3a4c343150e29cc43991eb1d1e08d4436887114fe479c74f80eb23be11348ea84130e923b3c765859908ea108a370ca7310e621bc53f86b30356478472981571342061c07f86e106ae47be16f8136a3db1c8c05f86d30ded1b863708338a3d70a2c12251e9880202028f3c18f0322064c7298e3b23cb02448f051e3839e082a457c6e11c7517ae2f58dcb115d47860838168a3bf0a648eec0bf0e86476e40b86ee8e9303ac14c87430e921b1c36886ef0e2602fc8ea8ecf0b32167c0e2816b23ae059472951d99ca6475c8ea80890d66152c4e5815d0312061c3828051015e1b442148791082e0d742238ebca3af05ac0b6816f1c42382402880aaa3ab115422891ad9d8a45ac7654dcb81a2034c1a048af915e17ac8e98dcb064e47541468e7b1d3e46b488e8a88a35b08948d68deca3ab17ac8e98341035638ec8d681471bd946b68d6807aa3a703140638340a3a301b414691cf83aa085a457c5eb06720bfc754408180d202022f5c8af0bd61a9475451cd80da0a340ea8218915f183c8e68b67115e37b48e5c077151122be45791caa39b17ac27b83271151472e8d68080a393031c8e2c357067946b6330804d009e177a454c6770d82446c34d45eb915246b42f58ba8a35b19648d646db80de0da48c945eb9152183c7668b670c062e9c33f85bb238a20bc36d87e10bd60f7c1ed8ded1d7a471e02783fca38b0c9c36051c381da01fa8e0c09102d122a619388a8a23b19dc88e51938cc619641e883d308ca13ba19dc32706762e94454c67723811d5e16e8ea88dc30b7c754433b86761d5c5c98dcb064e22a43628829105e1b8436d87a10f5e464c27b85290a5e2e2c5bf8681091213440a0855d0945464e19d86590d4e3b3416f81491c7522a65c986630cb215fc2c48b8b0a521a9c16f84ee86771d5c8e1833b17491d5e5c98b9b0b063b3c0d7875701b6166219dcb930d660cec1a081af1d9e16c42c4852917150cee59480c7051a39ec74f91931cf622a43058a83044a020c6f643398676035c19c51c396520c9c34191c18d8220a437088091b961a728dfc0d9067946f61cd918f8aee12e23abc1af231e0d0236fc6df0ead46ee29286a6a36f077c0f0866ca353128c3d4869f0dbb1b74409518fa31e2e945cd851d0cde46dc8d451b98cf21a6a8dbc3270afe46d640486e1105246ce33b86c2a30f461c3ac518fa31e164a8d8c2ab057d463e8c791af8d1e46b617d86a6a3571a3c17e86a6a31f0c9c5cd857f0c0e2e84155918f23561e8437088290cfe1b0a8d5c52516fe158c33984f70946121c5c9518f8226463a8d4c6770d3d469e0ec8034a34b1b84414919ea347075c02981fea343123c292919aa33f1a0c361519d891e15e48cdc12109751db63b6919990561d328cbc5a90f46207c3e4519587960dea89cc66f2271464e5d082091505464609782d2a31f0bec15f48019002195a3d2c80f0f493cee7a38f3b061a3c628c6c2bf00ae07fa8c5c7bb0f9e1d823d9c82b0f6546263d99187905620228c2c6db0ea20b4a3d6c82b0f59460e01780310b8d4606344850522ff04bc268517d8512090a3e5c69b0b52203440787caa2f71a0c19682d0a2f319cc27d8485094145de00d8031075945d67e98257219545ce04981d722e30a2c121516f80d245b62058080883f0dc420f516b812a11841b88426a2d30a6c8b3c71b102e1d0a8b2c0c5019216628b1c3d122c317cc2fb866ca2bf033c06a8034a2bb19c42ea915b8d621f54407882083b307640ed866ca2b301bc23083cea2af02546f5915588c6109a8a9c68d0b254546203807ca29f041424c514d8cb6199c277514b81fe0492279c069081201fa20fc09508c2107a276c4f30cba13b28a4c5ab0d69451e6f3854b1bd544fe04a836b227d451622e859780de0fa41b483d08b27165c06c8592a287117c2cc514180d211741f983d087fb01a407883fd00f944fe21e845b083d44f6358834d103a207c3b7513b83fa07d401a51398cfa147434f51378af61ad289ac55f082218b4899c54f0d621ecc898c82b103544be337869d0b9e44b640587d3903e1f4a895c25f22531ac439f87fb1045449e33191258ae61ad2891c55f08221552890c66b023a0afa88fc55b0aa1447634e86c12237202488cc82b1051445e337867b0a161a7a88ac66f0cfa1a7a889c491092600d2888c2a50652443e18d8310843f0774144821ea21b156c2c084890a9d442e88585030a0e323a885cc8b0a3232e2884ccc119a6140464b4229841208a234dc66f0d35) (ReplayFast.packedGroup 6 0x296405f854b0dde39e436385990e1e167c0e25219810a02240458e3f1cd2069c90c51f181be03a46eb806923e145b60038e27028e05040a48dd71c2239dc034804b22d9497e30f8e74a4bb03b403d525b858e0ce41a1829ea4b3114c22b8e7522d639ca90ac063017e485409851f181d203946eb91f11bed495e4158758a4ab03a407286e11b99494e06c8340a4a302548b584230882380a6fac24d1be9493e73a85e71d7d47ee8fd809e8dd3206437451dda3ba0a6a926ce3f1c9a179c8b58e4aa263195c35891310ff9492e36192498d6244c44145241a2321f4291cce032422381a437c5cf0cae21bc3e85237811a48e403281ab24223a340ce9237017e477c37983430d9e0ce438f82c7041d48e603580df01d203946ec92411bf148de0d592111d1a152c0ce808d00ca47941259247017e037c07480e51bb237e491c83f3246d491e125808d00ca1bc437986cb0d9e1c043c6871f041e0834163800f0026474c1a0815d082e03340b58429013202c46fc52458e3a490e40c8730a48301241f9807ca427484c38f523f80ca487a908c465242145a673a8de7243e03a48b4523d832205bc05f809d24771bbc40b86e6a473023c02480aaa46f01ac03e92358d660124025818a8dc3116c370523388a6115c75f46d78f0602fc36b86f8a3eb1c6c39186c70da61b8c3c091f4a4631b3c917c6f3017d48b605f86ef0de61b1c36786e30efe47d68fa8078a45702fc1e086f32453201c3bf522784ce0912912c7230f8a1e02911c06500ce39ca910c1c70491487e0e7820ca43b3a5c90dc5e706c20f12370c08f0dc148668e0828b005e092290bc28b04914846273859ca41f114c22b920d9d3245ac74b520ba2d63b0a36cc0f301f622947204007846a001c36c828d00da0d5c19c833d05d20314716920f028201ec0258e16a40f01342794e0f80f6012c0268e0ea407026c14c91fb8dd220643a251c5809601ea36cd1f70e920a3403686b305ba0ce48e98341042e0d0c06580d9031e06bc0d3801d0066071c0ea8189084e1b648e28e431bfa396c73e8e9d1d3205bc2a582511395471603191c523f6482c126824f1be947ee0318e63241a47ea8e2c6b3031237e472b8e411d0e3a3412b816f0a96272a36cc1ab01961d249038e28800f0a34036800703aa1b64003828d240647140d5921100a601b403d52158dfa484e40386f2a42338b4907c1471bb9471614691c4a41302fc37b829d0e971b4c3a55205a40a39440d08e22a40b06640ce8e38a3eb00141e051f38112022c7204e919c8206647144007800e0a340368665240a085a390c4cd02611b6616e8216800f0a3404791f504d608d400e802f0066229436c8e91018a03640c781af015e02ac213842902d6001c0d58720800f00bc45281c7003a01b404582812412018c003920d1c863a7474c80fb08b2152c30f841b23e60572906c227049a482c03d8de6a4170a0404584530c3e08ec39886cb0de203ac05f40079cb638f47328e6301f603ac0034e91851a01b41a082dd240601ec72e8e91044e3772904c28d23ea09ac903834105ba0ba47165207805e229401980d9035e06ac2138e2b1c4a388c71a8e39049a187c2a58b968e431c8471446d9846a199436c920585ba0af2901c0c5238947fe1198637155d228e543863715091b6601788a500660074146808f23ea09ac10083270672474c1a08343015e02ac06c818f035e06ac214816b084e1b647158e291c7238947118e3504f6022c07584590a96093445191de8db309ac031872123f6187c36c8a9aa3f70a040458e991cc63b2412680eb08b2477a36cc61f150e2ac4582831d054a1a0c168874f0db21d6c189854b1cca093474e47219cfa39047468e8701d609ec04480fb000f11642a58006846b08d48fd808f0e424764146826b23eb077412451e785ba0ce28ecc7211cce47ec8fa8e7b23b2088c8ff51d9a3ce4762900c2c70686459a8ecd1d91d3d47fe6f6804909e547663908e671cf607248fd808f046a092c135828b049200bc4528e53011247640758756a3b30a2c8fd808f049200948fa844d23aa03740d78ece8eaf09dc03280bf23be1bcc1a186cf06721c7c163820a8e4347ec8fa82350496099c0298e8f1d3e022c13a872101a2063c0d781ab1d9e38ec8ea806301d602fc37986cf0e3e1d5c73d91d923be478c1a182c706714766112807b1bd91d5e036828d03aa1d5c10b48af851a0bca390d1d901a61c848ff8dec8e4347640698721028e22ba8ffd1fb00a647d403d51678532459c10551fd902e1c6a8ecd1fb00a647d419e835723b213cc6f651fba3ee08d28fcc8190e0147de136827101260a2c3c851f5846a030406380ef04da3aa6138879183ae09223bdc8170ef51c1638086d190321bc2003c15d0e021c1436586d10de21e4405f8007082d08d611a8ea8a3e71c143fa8790a3b702fc8ed870ea3d702440b251d7a3ae05bc0478e08a3b347640d59154a3b30d0416f9155828e38ea452c1a723811c860a681471c4238ec37fc0ff026d0cee37f87f50e4108d611a80d3114908d619d82f9046a1d2474786b3067a031406581a71d3e09341278e671c120aec02981870155229619d82df1c7608d43a48e8f018e3a7c126824f1cce382415d80531c4201ec0a18dec867708d43a48e8f23a6372c74f824d049e399c70482bb00a6)) (q (ReplayFast.packedGroup 6 0x21b61e484f48e671ccc941928b101b0c9c1aa47598cde121c28b855d23511b7636e87a88e671ccc466880d23a61d644478e5d24e6229400d807b10da051c0c981410d963bb2448c6650585223e0b28891051a223c4304891a3a6303446686590cc649dc1a08e23035e39442c4858318063054277852701064a02406cea10d3e22444064afb8cee1a72448c2bb11211cce3998758911f390c1128dd322ae1b2a399cafb05761ccc448869e8e672bec6e5888f0e6521864308e6a8e670aec3994afb8cca0af41618113101a49cc6e58afb03261b2c721480d8cca0af41618e47012204048e080d11019224e41687b5903e1ed2447ce5d114a474c00d807b10da04ac0a386cb1bb521b657d814d1ba11cce7238e0d028205347118dd3009a1cca406c113101a391c8e98afb028e47146e9480d820249cc0b391c10d3e0474062807b028e377a3acc665251e3a823a6c80f10191aa637b80be8d3f391c72e8e2e82cb2ac40b2832706560cbc5628a9b06970be41a941658eb20d2c44788930d66223457d8113029a053c34f82df1c4637440d388a502ca006c8e1469f911a2ac454d8339054a1a0c169874d0e9e20ac40f88090eb60c4c354869f10d92bee57d81ab1cba0b7c09b80ff1c192bee71192731c1522367168e5d1c8920a63d887cf10651d661a58b050eb20d0c19c81c3029205044468b0d1c3e4a4c57d86810b121b0c414882b1012445c17d8b189c3f393c9398e1ea52714a42908b1915e24a4633786770d3e121c2ae880b09461e8e40f87a28eb30d2c56287590cca4a3e15f92731c8922360a08e4524e6385a3acd28f111a1d64436528f9562223c18e831f150e26e48fb80a3014a01ec0a381411ba649cc6e747598cee19bc3ac882b1012052434f488d956221c417c8a9a8697391c72e8e2f06aa3a4c562834b04964794740824f251e37fa1a5ce93069603ac7238e5d1c5e064c543888d04da4a3e451889182823862446cab104620c5475b87630eea20d43de8b05111a116422986c30c9a155a446c27b112222348ee528584923a02941c343250a4a0a946cb4106562d52945d28518654a2672992878d7a3942942c32f06562f42941c32d17794a060a38dd2a4ff1a042c286c2a4fb3abc2298eb6a3cb02441238245005e035c8e04e5d834a4792451c091020205f40b34871854a0cbc189486d85fe2c620acce13028638a205bc7490cca198432c80b7046a001c13d8e5d14e629fc543887110da228c31d860122d6056493c927ba4e60afa0acc15901d6477293cce410c3e393272ec007016e39b411082251cba377490391c9818a47228a3d1471ba51c860ac858d1ca11b660318e8d1d0a1b640d08720816f02dc430527783560b7c1a05273820222926f9d2731bde05b46f9527382ee05bc706526d8282373a8f7c06b035647ba935c1410576373a05bc6cb016e455c0c791c10202006c048816500d21acc8e1d25d0319455e034818f22ae006c8f79274a2af01a48ab473380d21cca8abd2750e670b7c8e9807a816f1b2c05b818f04ee01943a491c3172e2a1c5a08225243205642c68dd91ba6073c8e0823b005e006c01880f302021ccc0ff91571b9e201c2ee8de70d9a37841ae80450029470e365818f046a1d24936927324ea024493580db23860d0293ac1930322388a939c2350e921b2c936861f031e47940c882010cc219646e98e4d044a45ac30088a2a4db063c0c881931c824794714526b84ee080403286610cb2187c9358225114617848b4c60122d645a2935c18f1ba2379c0cc84271ba600c48e04e57847602fc36887309beb395c6fa8df8a3870be419e46cb8da61b2a3abc04d22dd1b4e03480f10812020a367c45708a611340349251246638141f9804923851b2e11a886123e249ac365845308ae45b2365c23510c247c493580eb00ca09ec3ab8dd9011602fc36386f10dee1b2c36987310f1a1fdc93686cf049e373404792728d9f019411a827b011602fc37986cf0e3e1bc43658731039e08ec30f916d0bce0844163920906860ce2939d219011609ec02986e11bce187c32185e10bce378c03780ef08ba0fc405783d108520d6420c526d839e022c13d824b23ee08ec30f86e11bcd1d5e049828b048a092412591f704ce00bc0e39219114a1d5c0448dd2a4d703ac112926b01260a2c122824923ee00940178033114a49b4934808924e3051c711526d889a114c22c84271d9203bc0d780dca4d749b4935845308ae49c40a38e34a4e345ac0a38e32a4df3a1c8b58e84a4db022c92d526b844a03ac363925b828e38a2363c06504f602fc37986cf0e3e1bbc363874324b549a6049828b048a092412581c70ead496e92d91e2a4cf108c928842900720272932c1cf0bce0842931c06523c6083c2f38e84a4c3201c38f5219844208946ea4e5784ae093c72b51f183560b7c8e98341019a036c145806b23e204dc00d80ff00f6384c0a68dd88dcb201c37251f1a3e247940358137003603fc03d8e0d029a374a8f8d1e500d61acc09b813d003600c407f807b084e061c8f88dcf1c3a089430f8ab1160a055c4dc51f182da05340a78de71bd2187c26d914714b145b66f3916b1bc5218611a827b000e47c490c916d00d606ac16f833906820d0c06680db051639a409b91e51c7e064492c86b3006203fc2138e11030e39d40b6861f10c2) (q (ReplayFast.packedGroup 6 0x223e030922c83631af4746418f911e01d494d91f3031e035c06880610362001c1aa91d51c16092c135826d03aa1b8410c85fb231a48241a48147239d46369198ec5089e3b2a705c88f00ea4a6c8f9818f00c2051c0a68153239e475c8c6824d1c15475e9518e28a39f3ad40d68e2ea31b0d24700928d241218ec7294ea78dde02fa705c0751c1606b473291cf1d4d38b63708eae9c17051c0a68e251c160aec7164e0186920c3459741b1a56615fc4478075253647cc0c780d701a2018400381b123aa380411391d70692482412592af0cca075410c82170c060b8c8c651d7a3ae397a700c0bf0dde205c3a1929b1c024adc0ea821705c63a828ebcea1239f0b8c8e751d5a57e09e47404e01817e477437788170e864adc740824d1cbd0d9e8f98e41039e36f203ac367035601d431cc639050a0a1c73746399cf60a0c75b407581ce0d9c0d58639111e063c06b80cb00c201d473d8e531d6e3b3c8ea8089017e1bbc40b87171c023a3c1248245038e075c1258e67044638c601d81ee9c03223c7298089031e01848ea80bf0de22064398870101b20314065830d039e08e412591d702b6057c000854b1d96108c214923d0d6f1b84704407581ce0d9c0d58639111e01d473c8eb51ca21adc746830d1c02114c22b8e03a4163b22700c6b71d1a073c4478e510112063c06c80cb00c202fc37886f31032201c398877f047e187c764916b084e3b0c1ac836b0bce4ad475d46b7911e3944044818f01b2035c06880cb00c2092401981c703ae109c7328ec9044600ec2298dbd017e17842f386ef1d86205c187407581ce0d9c0d580750d6e4b2c06b8e01044a088c3c84e0188b2063c0308089017e1bbc40b874303561af406b80cb1d023a4c1228dc584960a6a35bc3670356223c35e8e4680eb0d9c0d58459111e063c04580751c7e391c721822506924aa2187c6e325a901d622c80e7031e018404480bf0de6201c38f877f0de220643c687310e021bbc40b86e706ce06ac06c80cb061e45ac211842708520d641b586e10d6e01d4701816f24cd1ade0448e711bee00f40b7809c80eb022403085e7243e0f0403a83dd247a38021b2c5e725690c3e0448459031e1af473792851b8a3abc2a5861f18e208ec20d841d060e0c3c35b83648ecb187c63843678c72051c447818f01ae032c0308e231c4e38e40448765254e0d9c71482490066075c71282231c760a147188dbd01d238aa718c0d901a2196433185e10bce38cc1eb83d107ea13ba6ded1ed04190d9e0a38e3b028e389c13e86391c724a9c3b2888f1c4602246de818f00c238c471a854b0c3e31c435b8307061e039c05f86f110321c04398878d0476106c20e83658c6a00441b28367226205c40ae4e31911e388c044818f01b2032c030916b084e38cc1ac836b0bce38c41ee83c10efe201c379871b81ce02fa31cc147035a389c31c82251c5518e60a381ad035e38bc31c83491c5518e60a381ad1c4e1d940d78e2f0506199432c82f700c21c6c1068e2b111e388c0448e2f031e0d549458e3b0c724aa23b2c0d70196071c0e782491c511c6e0308147035a06bc717888f1c46389c073876505061c6c40b8743053e4a923b2c283031e035c06592210e361c7c40b88070e861d94198830d1c52091412582991c554b661258244a5af187c74052a9850a018407492a8a5ab0f441ec8078a5a7048425f47ff903e1ffc32b52d186562a2a967c32d17654ac619692b0a59b2f241978c2aa5971af473752c9861a0cc2963c6e50e8d4a1606b80cb038e073c94252c58116021c04692c39bf24b063708e86a57f09fc95ec2751d254aee15d8352911f051c44752b9850e3a3a95bc349053d473e06b80d1239d4ad61ee83c0911f39740d48e39034e223c717522181ae032c8f1820b244238a2959c45923a9484e909820ea5630cac5da52af8d7a399a956c6bd1d1d4aae19788d4a55302fc37788170e860a7a953c45108aa38d48b58e32a54b3a4c1668e2a9cb74a0c61946d1802a02fc36886c88e6b1f1439a47919cb639f40498790a547384c7458e8d01fe01ac0d684db02711c1e0cd80890e0d1de64038778a54303fc8f747838ed61e0a383c33102b61da43e28706a47748ec05f529f8de202fa382c30d017e1c140ad5275831e47ac93a529d9cfa0c34749529b8126470a601cc0d1805385e0a18e168dd71b943755299861a08e294bc55b091216042a85295811608e26e5cdcb017d2bee3378afa9c2b38540a18e2aa4f70c6c195834c82cb1ccc0b282f924f54a4e416875b903e1d6a940d1c102023974940527b9c1a397439986650cb249ec1785281828e053470541659c1a397439986650cb2059417882f32353069c146833c82cb38340b28e5d235249c60a38e2aa353089c0a681471c160aec7124e0d8e6605947218e0d1ba608947228e3f05c649c2706d1a91c1a01a402591c581e201ea376c7350f8a1bb28d4d2811c7a46a4089814d1ba601a48e2804d24ba01ec6f980c7018a2854500833d0656391a947c74d0ee14a06089866523b707a416151c580d21acc0c5923524b946a608991a90e65470e0ee8289049146a633282f9057d455e34e8e4f8d62202c40f881c8e5b1fec3964e37803601240c681669c3f476c0e24dcb8fea1bd2606c14902a63742601ce37028e37a2466c0c501a24712447c6bd1c75) (ReplayFast.packedGroup 6 0x201c3bf80751d0e39a47328e85242211943918e289ccb01d403083611c5b179c1e284c3111f117c2ce46c781c201d476586c7231a48448aa46c79d1e024c8e18e7b064e18e40cd808900ea018405f86ef0de6205c40386e30efe3a7c11286c71d8a48442328e3b0e47167407d82cd0e43130c90a46c780ea0d8436383df1d9a1bde22f85ad0b311b1e049807500c20efc03c84c3007200ec2ce8e091cce036c91345e39d16052c714436584f20a0c73542e98b5a3a2a12cc0fb059a4852070c2e904b245ac761836501c2179475a81911d9e178c1408457011201840e785e70d8e36f22f2c0e10112066c2f240e181c24af22f2cecf050245ac7618457012a018405f86ef102e1b9c74e86e108b63a0c703436585d23b3c12c916b1d86115c04a80891d1a470c73c82850bce0d941a28eb5033617921b2c2e906c9179604a91c31cf217948b58ec3111e1b1e1128e9c8bcb45ac76183dd227e3aea12cc2e904b20d960748e9c84b30ba47678ec908a6096475a83451d1a187c1b285e3800e39e21b2c2e91d9e0d14746808902aa3a7411286c70e422ac21a2c08900ea018404991c3051639e41248341050a071c0eb82c71cca088c10587230f8a1bdc187c191017d09661748ecf08a60224030819b050e02fc37888190e021cc43c6825925363a3430f830d244208fc007815a84b30ba476784530112066c0308287017e1bc440c87311cf20964746861f061a073c11f425985d239e476784530112066c03085450a9a3a74112825885931874898425981260a1c05f86f3100e1c7c37788170e86372414f91dd068a092c12381c703ae36f41058e650bca178c164825922610ba607382e9061e0d949168eb705020254959819d0112018405f86ef102e1b9c0038e931d2a38b2741c24f1d0548b60ce808925721af4959827f00c202fc37788170dce3a7c04a86b71d2b093c22d8e83a45a4a9a38dc03b00f10d9618792e9061e0ba438d92711d6e025406d842706d60d64139916b256606740448061017e1bcc403877f06ca3a0c74a85e724b50d9675b806124f239bc1b28eaaa4e3025406d842706d60d64139916b25660674044806124e202fc95cc0e10d7a1ada938c6bd0de6201c3bf92b300c23b1475e83dd0b120efa38dc71b061d496e4308e6c8e3701d438d4e839d6e3ab473992ef1d2d1c6e22d92ca85d301d438d8e8325363a04146834105d2496a741c71b1d6e0c3c04a92b3033a0224741927101b609cc145842724f239bc749836b0bce03a411292e51d5549c67419271061d49de13d82851cd549c604a8249006648c622d84269d6f08d475b4e838e360c3c8b592b3033a02240308e8f1cd23a041428e8325aa48c436c4e839d1e39a4142830f012a036c213836b25cd1b6637e807506820b1c36c8e2924ee39fa38dc30f012a4acc0ce808900c21c6c06d82730846109c2148033003e0d641b592ed253649c47418e7d007a0f7407492b9017e025c377826d102e1b9c3bb809f071e37d42e481fea5db0c3c38d80db04e64bb4974c6e125d14bb6187916b012a109c1b592b3033a022403080bf0dde205c37186bd255b018473d8ec51d3e3af4112803d07ba01e238dc30f25aa1c6c94d92aca5ab025403a80df01c24ae4124802508b6037238dc3270c720c3c959819d0112018405f86ef102e1b9c35e871aa54f00e404f471b812a022474782450492092c01981d7084a399c21484410076027c704430f8a964acc0ce80891d960c3c38d8e87254e3abc14680e725e14a9e2a592ea9cc7130c09e471b861e152c731430f8a963b2c1878e8705024acc0ce808900c21c6c2a58ecb061e3a1c14080750de6201c38f92eb1d5e0d0416392ed25aa39d2187c54b1d964acc0ce808925e64a9c18752f381d23a62978ce751d324bbe11286c69cc73b2c14586bd1d5d0c3e03080932386092473a80250066071c0eb82851cc602fc111803b0dde36f440b85e1061e493a976c06123c6089474c52eb8d7a3b2a953c0d5019e152c76592b3033a022403a80612386092473a802f038e075c1428e63017e088c37988070e3e082c163813706824a9c1668eaea5ab0ba496a4e9580c211549188e94a5d303a40708dfc9d2b01843bf871f07820f747388e95039e089410652e78a9606740448061257239f49378e691d06038401c8455044a0f74372c6e5017d4b961ee888ea5970254213802725954b060498249004a4b02971ce0504da4b861278e00a59702549658422a583024c122824901ba075c96052df877e4b762618138a5b7093405b52d5828e4a9a965c47701b94b0607782708dcb1bcc3728078a57b1b847034e2d9d6a37fc2a58e2ca5733a346fc854b258101d60738074a56b38ec75b80fb061a0582957d18d02de4942954ce2f1c6a105420e41b183623a0237cc6f9017d48862b0830d0c3e152c2a68415047a08fc20c8dc90d720c9491052a79c72152c71a52a3828e38ec2298e34a50b49bc2298e8ea4cf063c93352799d5a3ad48b5854b1d5d49c6937854b1d19499e95e8e80836306c47475233896a14f2916c429084548860e981d10c6a44c2905c16523db49e472951d79c0a38242a5841d8c3e10728e7c30b060a44c20c7c27f257101d603a818f239e001c749441584fe0c34008801302c2105411f51cf831e3a7c35e8e9d035a49c2705c6bd1d39)))) (q (q (ReplayFast.packedGroup 6 0x18e405f86f3100e1c7c37888190e621c0437788170dc61bdc1db823d1cca0c347378eb7044a179c90f4e658cb2198430080e1011231c4470816102be31bc00780f702d618dc11c8e21255a092c12780591c12398e07780aa847b18e40c886f70112018411e8e6f1d023adc11280930bce39566de8e2f838e091c12591dc847b064404480610c7202fc37988070efe1bdc7178e7b1cd238c411e8e709c63036c72a4e2f81c2196433083b70c02064404480610c7202fc37988070e3e1bbc40b87430dee0894717809323ba0a7c12592b1048e0b1c0e3820a9c5f0edc74792630bce0cbc6374791849209140e3824b1cc91bde07080750dee3a7c3c88e97241a11747058e7d0c3e2c141f880771a1d382e14592c08f23001c7358e9f0cc219641db85e70c0236846378b0304461e44118861f04663a645ca86e104d91e4673e828b0f211bde37b8e9708ba3a4c7058e9e8def3a4c0cd808900c23a7c14380bf0de6201c3bf86f110321e3403a8e63253639f47188e2f07be179437b8e9a9cc73a7c731845f047900de112925a800b130c26f82591c7500060448061017e1bc440c878d0e02038401b80050002000c01c841702ba3994704842902d6092c0594e718d7a39e2732c08900c202fc37988070e3e038411291df04160b1c9584e0b9c1601d42ce84e709ae3a52731ce931cc3382c74f4e318112018495f80bf0de6201c3bf86f110321c0411880e100ea4a7446e816101e6004407d83bf25ba38aa717ce930d7a3a7a712c63924ee47626e3c0db019e092412281c70496459a6ddc45f1b7636fc6e2c6bd0ec936fe22e8eac9b77117476245e39d0a139c26b85e28ecb3b0c7468ecf22d60c343b28ec88bcb03840448ecf1d1a1794764897586c21072375cd970b0a35f2211c66f22390d161a28e8c882b484c05f440f81264b5c4ba430f889a01d42cc80e102aa1acc8c6809508461b8489f85ad08de062475c92af1d820f8450f41d3812a108a0c7c061017e1bbc40b86e300f2000c6de40e181ce0384003840e81c30c3c070807503a616642ce8071031e103c2d684152422300a20ac6590cc639cc74b84f123e23a8a0c7c18f1d6d103e18780e100ea074c2ce818f1d5a484426b8e2f02963ac2187c0e100ea074c2cc818f061e001c0a9840e861f074c0c780e10112018475b8457047a49dc187440f8b5a3ac2187c77f100e1bcc187423d88ae0edc03a859d09861664030823d06b20d84174924f082a0f0a174c095084d08f622b80750b3a130c2cc8061077e0f141ef85e71cc9063e073818e83a31c04398878d03a1063e0c780e108c601d42cc809508c611cc211418f81c201d411e844d0b3a0ba40c78ebf2422135c3758e34831f03840c7823d00ea11342cc830d081e104c2398c508e2f0d2461942e9876e463211ec18f04fe066c070808900ea018405f86f110321c04398878d047a0ba40e88ebf2422119471a859d09ae1bae0a58ec685d308f4070807505d2167476286c709ae052c76646c79d8a484471d42598336022412c42e988ca3b1211ec18f04fe02240cd8061017e1bcc403877f0de220643c687310e020c34070857f00ea0ba40e88dc703a616742cc84c3082a08f41df441587be16b4763423d8e621c04044801100260d8c0ad823f0472158419286192265074e22f80e083a30c3413f819b011215342a284150c3e106411f88eb047a10a431a800f0396074c0e8824b0d72056c0b58325013244c46dd8dbf00a602ca174c2e91d951ade41686be85d3063c13f80890336018405f86f3100e1dfc37888190e621c04070841500ea018422f859d0b32130c1df83df0b5a3b320c7c19b01c20224363840d012a45ac2318423084e10a4019836b031e0ba48e1824704961adc8d68e731d2e3ae4112803d24a247ec71846b7a2d6115c75e86b7255a00f4375809e85d3103493784571d1d063e03a84630b3a130c04a842706d60d64013916b064e01840c791c30c7202fc37786f3102e201c371877f255a0ba47308e7285d301841df83c507ba179c738418f88c602542138359081a018493782e90efe201c379818f017d1b1e07080750d8e463490892a28d8f1b1c143819b01c2022403a8061017e1bcc403877f0e2e4a6c7438dc51d0a48442328e290b3a135c0a58e8a9b8b4a6c1b0845f05d301d4030859d0b32130c1df83df05d11c5e36380e10e46398c070819b01121c5c38dc0751ce648442328e270b3a135c0a58e768e2f024c1438061017e1bbc40b874300ea1c5c06980db0b3a398490884d71d2a089438d8dc5048d1c6e37988070e3e1bbc40b86e300c200cc0e381d7041a082c2f082cd232638941ec871a9d2b3a6c0a58e2a9cc3024c37988070e3e1bbc40b8743050e01d40308e97044a38c41258247005e071c10582c7059a04dc7194e31850e0a6a38bc09300ea0914124824b038e075c38b846525811c5e37788170e2e3a5c73082251c61398e04982870112066c03080bf0de6201c38f877f00ea0edc74a8e75249e3a64112820d041e071c00982c7059a09241e28e3501a6398a74ac08900c202fc37988070efe01d41b08e2d1cd6395406d859d0b32130c1df83df1ccb16b473b4e5581261bbc40b8717048a092412581c703ae395401d822703dd38b61b08061017e1bcc403877f00ea38b2391c2870112066c03080bf0de6) (q (ReplayFast.packedGroup 6 0x5620afce5d01ee051c0cb8e3882b303dc05a80b901e6000403a80611c7e390c112841d01261d24145824904960cf41a081c7240103de36c807501e6039c0ac86d901ee45ac079800100c2198432c8e3f1c96390c1128277046a180422b85e706ce222c93440f781e603dc0af927301e601d4146834105ba385c0798075051a0d0416e80011119057e07980f700ea0566146834105ba000472240f781ce1b6407983270002390c7268e3f01ee114c75b40f7844a0004726808d01e649a420e40f3800203cc34f8e47012201d42f140f381e60564036929b24ce06548b58095081a000403a80f7235a392c0b48031084e118c20d40f7812a01d40ce815f000201d40308e431c4647cc72980e908ae02fc37988070efe03dc174835906d639241ee83bf098613342ce8e50833b000403a80611cba390c8f98e5301d2115c05f86f3100e1dfc07b82e900620d641b58e4907ba4b7a0acc19501e645ac04a800100ea05647258e5d02d20404207415981e6025403a815902bf05a4018923082b30d94206800100c2394c7218e3f249a115c074822501ee0ba41b58e4907ba063c8fa800b041903de231815e81e703cc94d841d012201d40b481011cba0674079929b083a024403a8169020239740008165253603da079c195068a18e4105809100ea05a40808e5d033a18e41a2820b000205940ac8231047a00dc229841301e508f68f2809100ea05a408080e71cba385437b808d0e3505660ac823c8417000403a8e53083a390c7268e4b1c7e0234229820b033e02f49088e228417089407480930002018405f86f3100e1c7c3808e23059a38bc1054701800201d49089286868b1c0494d841d0473024403a8169020239741a240f7861e03dc30f8238861f0c3c71d47219d3239f430f8e9e8e0318e436c87008e37092c112806123b91c061db918d0002394c7268e3f032a02340008e4301d238b49434547859a04c229fc5470a7e44c237bce270286384236cc075250117962088ace8bc705a408081431c310566048807502d2040472e800102ca187c0ac423d812201d40b481011cba08f220ec0012415106e35e8e02881f38cc0a18e1a868b00040b28159047a187c0ce430f8c3e38a211ece3b0473050c710419d9c6a050c70e415f80024a2207bc1431c2503863bd86e2817b067c0d18e391cba3942000c0e701c201d4000844d017a057c11a8007006e115c92c8e0b250a089407b415f800203840af8037033a0c341aa81b1869230aa0cec001256649f475b8eb522d6115c1874161a5624b320afc00101c201d43328659256600dc079845708a64a1404991c31c060c3c1aa916b24220bdc7578349259903ce75b8e8f0126470c73d8355044a0d2455e4037a41e3a7a000c0e10dee000411a80071c4a03cc01b80f780c201c4330865915522c1431b82330c3e45a458140f38002001c71282350dee0384044815500ea0184330865901e6382c7348225160a18dc5818601076e49bc91b8e91017e491c8ee40f38002001c71282350112018422f80f3017e06741a240f380ea000406d8341058e0cf41a186f708ba117c0038e250de6201c36c8e31000b01841128dc680031bdc070808900ea01840c880012536475405f86f110321c04398878d000a03cc07b8eb71d5a45ac757840f0c3e107420d8011002610a40ae823b02d6092c1278dff01de02c207bcdbb23aa0644044830d18e223840b0815f001e03dc07d816b0472092c127824d24a206c495486bd0c3e1d949088ebe81e700140c8808900c21bdc000929b23aa02fc37888190f1a1bbc40b86e701c203cc75b89751d5e0254370845b1d0637fa079c0050322022403086f700024a6c8ea80bf0de6201c3bf86f110321e34398870101c201d41868c7111c205840af8011001e03dc0b582390496093c12680f303621af431b85e5078a130c2ce41b19c42382473380571cc503ce070830d11c20224064845f08b617948eb86bd0156388402b8e66800b000494d80e100ea3a3c7408e7f000a36ec079859d1b8903ce74780e10bc63712002c00500024a6c74081910dee4754070807501e64ac41aa92cc81e74a6c04482c705c606c4714859d01f61c82002c00125363a0474781910112018437b91d5017e1bc440c878d08be1af42f2400183221bdc070808900c218e405f86ef0de21bcc40b8819100e1d0c38087310f1a1c7c11e8001000a3ab47378eb722d60894757921f083a17841ae91451d55001607082311b7618e40c88089061a31c40b0800f0472093c928800524be39ea002c19101120384186816101e6237403a8061044a478c90f82c7000a04dc95a4001847a064404480610c7202fc37a87f50f861bc440c878d0dde205c37186f701c201d40008ead1b7e39bc740806f22d64b041128eaf018e1c6c8a28eab007a0d7403c841707b20f8421483d51d62120426184d70b3e163c75a471b8126178472a4001847a000473d871b1ce1000611e81910112018431c80bf0dde205c3a186f701c2089439180930f22399406980db0bc20004002c63718e20cac14f40018dee08940448061017e1bbc40b86e3235a3b14000914500f23af41ec83e107aa00147664723847a0384747926f081a1c8c6e24e65812602fc37788170e8610546de82c7038e4ac4123824b05311e4604987910ded08f60c8808900c2) (ReplayFast.packedGroup 6 0x376c6dc88a30202373413691c1049e4a345a681a9165e186c31080751bd501ee002800100f6058601b8dde816b00dc6f3407b800a3974332865905ee0d540b0803782ca02d403486b300f64974062803682cb040446691c082c339740008dd71bb637441668349151a49ac90c40bf8002377205ac04b01221acc71b4037831a47aa002c0372536001401b929b00da000405a8ddf1d5e3a4c7408eb70c3e03c405f807f00960134024923504d637d46f989d2817f00042048dde816b0d5401b929b00da000405a8de71d323a1c1b38349061a01240768c331d9618dc1fe8c30816b00dc1aa8161016a0c340b2806d238902e60ea81fe816b03c41aa929b24ce01b473e8e8f069202fc1f980b91b821acc0c480b51bf102fe94d8e7d06921af4746845f01d6114c078819b23e601b432c86631d0a019c05f86ef102e1c3c0b4808f009208e42c98599035a4544278416988a647cc0cd8e7d01d6019c05f86f3100e1dfc1b083490d7a3a3435981891bf208f40b7859f142a164c31b84c307890596359804b009248d40278df3089627e4500841113e5058694d8001083a376a0afc3c909e100de01b8e3f00ca39340468e4706ca390c0ca80eb1ca6114c05f86ef102e1d0c95b80011ba603c411092071c7900de01b8eaf0112064493e8e9301d639bc0328277017e1bc440c87311d6e00046ef806901e210240b0807f1d0200640af416184ee00046ef8069039e187c11d824d049e397c6ff804d24b9057e07880690812481c03f801d009209c4123415980d2013403f407d8002056201bc36503360224332865906aa00dc06580d700fa39d474c8ecb00ca0d2407592eb1d9206b417b8e3525160b345d5830d0c763a1c96c920880fb00dc06280d701960d5403e857f035a057c122824903a2092c332865905ee05841b2819b011205941a480eb2516104c0b48e2700c648220b4c06524110596332865905ee05842a68e6b1b863a7c9528165068e4a0c89a832b175e02a431b841b02d105960b085450a9a0594945415f8cca196417b835506ca057c0b085450a9a066c044834901d64a2c209830f00c602fc37a87f50ece06c430f861d0c2e370473482cd04b22eac34091ce8363066c73d8e8f059a4b220afc721253a396a03ec15f1cc100de1aa83650336022400080371bce39d474c8ecb00ca0d24075807d01264bac76481b1012e117c2cc82390e261fd437a86cf017d06c674c80eb01121acc702818903a205bc06d8a150b3218ec2cf8e1e80fb3a641a480011bce01a41aa828f1d0e0d9c186808f009203b4164807c806f0d540d8803702be0c2410541658c3a185c0b28baa8613024c1b2819b011200041a480eb061239ec6eb925908be166411c87130fea1bd405f806324464844713430981d60d24049819b011201941848453017e1bbc40b870f068a117c11c8598868b066c04480eb00ca114c05f86f3100e1dfc000845f0b3a130c12c8dd12422486c6f1430980ca03ac1a48093033602240008ded08be16642ce84c304721c4438988070fea1bf437a80bf089e1b1c07d85468473167c076804900d207140b583450159082e2bf83650d6606240e880db0b3216742cf84c3033602241a480eb041637dc0b7883f0471082e0cd808900ca08e40b78e0908a6096405f8df10de648e440383610bce1dfc1e2415f841606740af420b86aa1acc0c4834904161af46e48e07016b05bc50689ef016a2852105cecf1c12152c0b78a0c806f0d9473580371d3e1af474e830900ca066c0448dfd01c602fc37988070efe074406d859d098609647159211243907460498ea9048906c61aa828f03a2082c20e80690362023c07682c988be03720d8c35503a21acc13681890592103c105835506ca117c2cc859f03610b2613683651d1e37047348df900ca0d240b7823d141a27044f78a150ab61534317831d06161ae4164441d800237b46ec861f061a1c5a0e8c3650cca19643908e6b1cfa4a7401b8e9f11ce31c461986bd065a07449418e9d10320bdc38e921124ca3a5a20dc025003a00041fe8dda881f4b846fb43fd8c1201fa03ecc2b0002379c03486b31d9216242c18c29185a01f42d843679d0e4b8c74c434588de01fa184c001033a376a0d8c0650d6609b40c4823d06120d1418681b10d660d247008c331bea10440268c2507fa112a1a2c00125c23732184c30d00ca02240008ddb1bfa01a407880e302de26fc50089f904a21044209923d007e383a11ec19b011239f46fc816f01ca0d2411cc1c5142a283438984131b9508d637a80be84170d54105819d0d6609b40c48235061a08e40d8854b25c2381a11ccdfd1d3a05bc2a589f8846b39f46fc8e8d02de0d242a58a0c841700046ec8ddb228e0c340d8419d809201a492e407d8a4e01f20b4cbbb1816055c4f4416586160c1435c913082bf00046f681598d7a37aa07bd23b013d03ce4eb832d13dd02e6024807e816b0c2c182854d0a8a1ae430e8617226101d635d8303061214fa002d1ed1c190006000800701e5000603a8159012a00040b48031084e118c0af400182b2025407b80b5017203cc00080751c7e390c0b28e4105160cf41a0824906860b1c0198005084d05960008e431c7e08940ac916b081a03cc0b286610cb208d4300924d23fe2a1437091f682b303cc03a8159012205a401792170472))) (q (ReplayFast.packedGroup 6 0x234241848f12e225746e2c5890aad1c263848dc510161ed46ec89831b7e380c49f86b5011202346fe8971074637fa703c32b0629380e701855f12e1380e6e2880b0f6a37644c18dbf0ec61c2404680871be210e41be8dfd0d6938060fc82c29bfb02240468663097e37f26ffc975129d37666e2880b0f6a37626fec94f1bef25d44b84dd9811202346ec855b12e1379e1d184be9b8b371449586771bce260c28c869a9beb1a5427a4ded8d2a0bc26e2c6771b8a379c4c187090cee1a6c2878503129e25741cf8deb891e12f26f3c7091bce37b46fa8deb073e13026fac6771b8937c631689969bdb15c46f5c94f0a2e1a826f3c6771256379c34d4de98d721c043134de78e1213dc2898507129e25742b88de3891e12ea6f0c2ab05811c2638489709bbf202c3504ddd8746177a384c7090ac215746ee4709822602240438ddf0d5a1c240bd8de08e131c2492b8ddf0d5a02240458971011a1ecc2aa8655062e23926efcde31bbe217c18f88e49bc725c4089866f0112023404386bb0d921ecc385897502f637726f0c85f1bbf25c40898121129e145c6e94ddd90be04844a74ddb8242217a6ecc9711baf160c2a94dd590261a6a6e9c089011a25d424387b71ba31e942514dcf85160cf26e6c80b0d35372e08f84be9b9317042df80349b8f143c2518113031925d62ae89749b8b13dc34d4dc383d2370609082c29b7f022404685590ae225c44ba894e9b7b393c34d4dbb932e263c6dcc08d01162b3a605c74d0fd92e1e22f847f01b92b3e2db8626950b0a94197831892eb121c2aa48e780ca1e0491485eb245e002c10648e180aa02b2446c6e90ef903861e080e100f10cc60bb809a80eb09e41a486a900ea0cc2445c5750319218641f90cd07c2432241fc3dd07be432a415cfd90bce3f52413c1a5020e058a412c10d02c5208e0d28136904307fc15682be880f101c041481f8b8e19b240ec5790d69206e1ba83730cd91c16045827f0e09206622e83d0902f123c25c480f85560af2403c1ad026d1db63b6834c900b156c34f480381b61202400c5770d691ff6092810305791fee291848f23791fe61ad83be8fef130c09c47f58c861bbc39247ef827200c41e747e986da0ec2175c5690d610b9e17582e70cd91f8e3e686b48fc3441c22c91048fbb15dc25d47d788ba0f3a3eac45d09011f3e06380c506791f360778183089202b23e3c2f906811f1601983ae8f8707640ff470f8e1e07123dfc2c724291eee0d581d08f6302bc2bd81868f5f456c2e947a98bba0ec23cfc0ef088e02ba1b6c36f06da19b23cec04b09e51e6e364871f0b511e5e13b822101ca010412b879685eb04e434a82ee85db0bb432f82f48f2f021c90140f7810e03da3c8c0651b79105603284148f1b038c91e478b80de458a3c4c06723e91e1e04592988eff019c932477ba21644223bac001228d1dce003886080f3018403c45d18ce217422e9c6710ba5056e044815a813f021c04f423b811608ea0aec08902b90f0603383c08137021c04d4419811a10621dfc067077d0f1603383c48787019c1e1421180ca0842106c0650419083e032820e8263018c0984417811a105a04ec0870139028604380a0894b19cc25244a98ce612a2253c673094d128e33984a2847f022c11f469d8cde1a72350c66f0d41128633984a08bab19c42ea45cd8ce217322e7c6710b9d1dae40788008ed3203c3f04767901e1eba3a8c80f0ea11cae407872a8ecb203c3ea46c7903e1b1a3b1c81f0f2d1cee40f873a8c37201c30d4741902e3a9a39fc8170f151cc63ba87728e5f1dd43b147238eea1d02390c7750e5d1c363ba870c8e3f1f3c3e6471b8f9e1eea38cc7cf0f611c5e3e787a88e271f3c3ce47118f9e1e22385c7cf0e151c063fd87ee8dff1fec3f146fd8ff61e6a37bc7fb0f0d1bd63fd87d68c3b20ac30e46f390561fa2378c82b0fb912363b5848c8ddf1dac3fc46d98ed61f1a36ac7c50fed1b3e3fa87c28adf20642b746179032185a366c8190e311ac641386b08d93209435846c7903a1ac235dc81b0d611ae641186b08d3f20843584657900a195a310c8030cad18763fe86568adf1efc2b7448d8f3e123200ac6d50029186e36680148c2f1b2400a45e3a5064a2a2a6c5792341151e34691ba8a8b024c8be453f812645c2059c08f016502be04780ae842f01b410b4421812a1082212c0950849086e036821a843301b410c421d80da0872124c0930491090e0498242848b024c12242478126091a1e8c06f07a104de0358136827b01ac09e413f80d604fa041c069010502b604780ac8157023c05540b1811e02c209dc06b027504e6035813880ff01a403f41638122058a0b3c09102cd0f4e03783d287ab01bc1ea43cf80de0f3a05ec19b0179109e000916c883b0dc48ac421f80da087a20dc0011bd9104e0008dea881f00046f443fd8002379a1f9c0011bc50f5e0008de086cf00046ed434580023762187c0011bad0c260008dd4859300046e8429f8002373a12cc0011b9908f60008dd2847300046ef420b800236e20e8c06b0dfd06c63fd873e82d30d2413c829e82cb01340b0c069238902d603783d680eb1f143b440378b0a2e1a002c00500ea00dc05f407b810e039412b8041013501d6002800102c2001400080b500f64a6c1aa8005006e39740008ddb1ba20d2493680011bb2) (q (ReplayFast.packedGroup 6 0x43b4873904b07be13143098918a3ab47540a991d500d641260a39048a3ab01ac03491cf9e9a052478450c1a37643028e2c33b1dde01ac0348fe182823c2219dc147029a3f82098c211067604c28ddc0d501a21662860c6a523760d5c43c91c5044a43028e2c0691e9d470e03580691e2a46f60a08efaa37701b403580691e6a051c81d51ad865a467c8d0c34d0e6220d28cdc921038623ca3aac7190ea9411e037806b00d2411c0a38f4aa0e708941119072a32707e470882bca32301b403582ab05e521e644281c310f1463613b87908f131e241065185839245f6142820c81db01240765171809e47a28b6c01f004e00b4019911309791e3e3bc878ea2d3457c1e8516786d610828b1c27b01ca48ba3c9c4190c861b543c94e1b84ea386a8acc19901f604c2755c3790cd903b6076807e852b019c2f3808d0c3e073c14a87f504190a5614a86ef84761cdc3778642852b0a5475586428f731c043dc515582720bda8a8c80b0fa617328a3c48f22671a5433651058c62441288ec04b0101446e24883aea2170e14884c5b70b9944161c185cca1d30e146fe449f8ca2127c2e950c98e261f62801c2af02360b0a7f8c55b0b06153a7f7c0a904d93f66319832103d60a4c1324fd5a1c63d441ee90e89fa33ca484583dd21193b3e31b85ec9d2315ac08a8e909d9b158c3398ebe9d9707ac2ea4e878c5a3a1a764c52b1cc93b1e1b086d09d8b19ac15f4ec38a5239926dec67b1b793b06405869c9d7f0a9472a4ebda2321b0272ac32f1ca93aee32b87170941250e31a89429d733fbc0b78f7a915b1ac439788709143228431688ac9d6f15b42b089369d6b023c0498e809d6314b425c4eaf811e02442bc81210315057e348815e9b7b13f46de4ead8ae214846f14eab8daa1aa2754c66f065e4472753c0cd01963a7a751c5b70b9d3a7e1a083549d3b1a7c74cc74d0d41250e31789429d2f10443114e95890e128a749c68923213a4624284ff09453a3e014801902493a2e243851109453a1e2db82330822189a742c08f012609ba3afc7010ebd3a0e35c86f50b993a060fc826e9cfb0b4c735869c9cf749243604e77811e024c1364e55863a38ea724ce491ca939c633e8e709ceb40640b98fd09ce746144174e7185a61a6c735c6df102939a638b88132229399e2c185508dbb1b742514e658d1a1a9a731c029019604da730c76b105d37466e8869e9cbf383c2504e5b8cde36f272acff102ee3e72724c16d02de3df2723c28903ba0862722c1d50c0607fa721caed15b60e0c5654e3d8c5e18dc363882d1c6538ee31782330d76495c18841e583c607943364e3983aa086271bc45306c2179c1e24e35844607240f74e338cfe1b02718d12d0d390b5e03582d69c5f15d42908e2d891e466a715c5b70ba538a602d87e89c4f19bc88a83211c9d388e3d287ec9c433e140a58f6e9127224c2a84e1f8aea1ad216bc06f09d90b3e167864f05ad387613b827b2005105e2a584169c37093c04d86ed2529056e0cc80fb02b53866049828b01b9385e1468216821b04348e04e1580b600d2705c5c31c131a4c336413f834a041c09f485f88c2217a19bc1a705160cda703c32f222a37de88d86c29be315ec054818c9bb3446435f4dbb841242224ccc9f50646309a4c1c5b50b9d25c624284f90945257637887d090df16d4437494f8e3e20ca495c7a5105d24262b886b4919715c425c47098cee1d621dac8cb076a1c24309899891cb196435a48cb92e21c244cc8089011a23944848dbb1306156c2c18dd70f6e1c6c3b388331256253c292895d091249fc8c0832711960bf41a9492b8b0613dc2ad808d0112375c3db87670f4a1c244cc84871ba612846ec895d0a5638244954dd989ee1a046dfc14109a136ee384899912e223944848089011a14a4297895d129e1a042c489750e3620cc36182ff131f0c9c1a948e58e122664044808d0386260c294852f12ba253c340858912ea1c6c41986c30656239249fc31b1c0d217e1b883d0876b3764089892b01120234043898f13060ed42ac8dbf129e15dc2bc893f10be25c46eb87b90f7a1bf438684370d5a05ea6dcc6630d69265e17f8356931f24ac6dc83b59c2a263c35a83b51256198c4cb84b9070a253a6dcc5711b7e253a1dac3b51b76253c1d1898f06fa265e4cb862b0b6e36e42e68ddb8eca1fb26ddc92b12e202240468e0b12e91e5670784a8876b376449f83b50f2a15b46ed4795927e0ed46f8837d011a021c21c87950de637dc1cc8dba9bef376402c8e15075d0ed649f837d011a021c4a78569076a37c421c43b5811202343ca87b31bed0eae1d5801f07693856384860d1331384e07780ae9c1b0154221836b075937664958dd9129e02240468e0d1bed384633485de9c1f1c5c3644e0d9bb2253c4b88e0b8e122664704855d090e1edc3d28515094136fe2ac8e0b130636fc2b985750f6e24fc4b8885f0f4a0e042438115094d382e044808d1bee25c43db87a50a1a15643848999090e1284704c3851c11376638489990112023404389711bb215642bb8571127e260c6eb87b90dfa10dc3188e098c1a263a6ecc9710976120c2478dd912ba1edc34085890ece1424268865d0e1226643538709133204bc17d88ca8e131c24701c80b15f51c26384898f0fd6265c6ffc62b1b7137f63d187d30b9a19442504dd98112) (ReplayFast.packedGroup 6 0xbf47f583d906fa090c034845500d63b94873843d088e068477b8ed100d201b4775805f1dfa3bb471b922922c5439e043808d1da2110c77b50df84664442852c06f00d6199c32d84f49fd722fc7f585af204701bc03483f30d693fae1ec806f00d20fcc45f80d5018612043d48feaa03b01a405f86b507b2009c00b88bf096211141d64f5f9ebe3d2c1f090de9ebf0f7c1ed8f48917f3d7c1ec80270046005c45f85730aea15c41d6901d024a429280ec023002e0494037806920463bd41f0901ca0470f7c1ed8ef2917f3d7c17e857f05ae0f6406a80c30902111481188bf214b01bc0348ef9204a0f7481050239ebe1acc1ec80d50186484c2404f5f80d23d7c05f86b49ebf0bf42bf80d501a201ac034802700461ad417491c1240a387600289598d960d9a41fc06900da3bac0378ef5004e005c23983af1dfa180c41f48c587b222fa41fc5e712b50bf61ec8e1d05fa231441f895907ba0f7c8118f5f0b5643ea811c361107d407e0e78790a01709f491f4959907e0bf470e88c512b216ac1b0495980020f64037910107c243e44ac86b49ffb46d457d4f5f804e005c25b8dd98ae60eb241fc2fd1c3a23146ec883e8e8b1b343a24dd99bb24522774c2212319376606a80d100de01ac331865909e216724c3c06906cd20fe1ec806f00d23dac7b283db1ebe20fc4acc027002e111425b83ac918b0bf42d685af107f01a420986b48f5312d47fe45e9a5b60d12262c55d1d2912962d786b486c3000435a42fd86c20bf470e91ed07b2483a1b0d00b06c2387406a80d1094a1ea41ef85e9130213142cd806d243e43b22f4c06d0bd2429431b89868f531294805836101aa034403680691dd23dac79985e9130213142cd45e985fa262c2f485e709931a6c6ec8808894b0d8417e898b00da01a44a585130f523ccc2528f5d070a20fc4be44a580da0d8417e898b1296144c03487a91e6601ac789900b00de0df4350880b10121e8c88c84a509061934264895909e21a5446286c2907f180c87389808f530d8417e898b1296144c80583d9107e1ea40369216907f0f74036909d204620fa805c36105fa262c037806d00d2402c4a5851323e23d8c84f90232199402e70e900b203e0f6406a80d1018601bc7749101090215dc25c848f0b29487e15d9217a012221280fd217088a407a774c36105fa3ba290bc3d901aa030c2404e1d9c3a3fae03780691dea01ac77dc1471fcd387670e83611df63faa811c22511093fae03b8884918b0b344624efb9c3a0f7c0358efb1fd3051c7f54efb80d616b4773c1471fd13876034921f1c3a0bf42948ef907b6408c7738ef29c3b487c0348efb06c201a470e83db1de6408c7738ee98a3e262a773c069053e0f6402f8027002e3ab489f87a9075a3bdc7748429088e47d4046844f1da2485c7734e1d80d23be42d680691c39487e0348efb07b2487c17e88bf0a763be290fc06900d63b940a485ad1df1408e034806d1dd60a1477e436180d2167c1b082fd243e408c70ecef907b20354061848100d201b4775806b1dca01bc77a805f0a7a14ec2bb84c3091e12fc21e844703263bdc768808d089e038c7768efd1c3a1b5c71b50238b3e408a90fc59f05fa0354068806f00d613dc28c850112c648762cc84eca0470f648f680d50186408c240521b8b6e18ac2e7521780821e32909c5771ff94846333865b09e1483e29e920d89661ad2811c8011ffb008c00b913702490d861ec836120463ff2905c0890f19408e17e853d201712cc80f4ffd9ffa0f7c80586a110261c7c2d48559203f47b435a50118b6a1732805cffd07be0d8480882fd00da0aec44a9009a012088c1139086a01341bc7ffc22520ed3ff628d91ed05fa01bc036909f1ffa4332262c69109890d861ec91ed05fa0354061836109023ffc27b85190a1a14044a98963200f15dc6f14fff80da01bc7ff900b1ffb089444a86a110261c7c2d487938ab21ad21b0c3d923da0f74121c0d501861204036920d1ffa408c80480e9044a090c905901e848701b47fe85e7050a115c0358fe501aa030c240842901a6034402f8023004a02341b087930c3e401c121824b23ba1ad40cc857b02c63fca905c43f0d69404e0c98f6ea0230f648f680d5018601bc905901309020f74808920d888a1ad2905c3d905fa01ac28d904707ba412429e84b5208b051c82247a9804e005c3d44fa182ee05b47d052038d4216dc31591509bcf123c2bb8de6a40319dc35f51f187b247c28ffc32b236547ee2bc92d2a3eb0344011913702c547c617e853ca3db035406880690b32104a8f4c0e11da205bc77340e182ee05b476a40038026000c0704ecb8c663b2a8e2c06b00d247128f1c55b2495477e1c28f48911b223404e51d9828e41428ebc4850941421634782fb232141b68368227210946ee11082231e89439e03780691eda179c7b1429ba58e0a6a17ed1bb05f9430681981471e4940ee036806b00d23ccc81cc147207122fe45f89590a36246245fc5050a122482262c06f00d6123c27842fda18222fc035905505fa051c2624889877a222245fd0c105fa054c262c06f00d601a47b58f15098a3d9217ed0c121ce40ec035806f09da475c17e887f117e0824303895aa3af01ac860806f09da23ec0e18958a07701ac036806921463cd40a5903aa1cf01a48dd8f4f218246ec035806f09da))))) (q (q (q (ReplayFast.packedGroup 6 0x33b2979c45b03a54bc62ae85631b2d4bbe318838b1cbd4bb62ae856314a54b7622d92dca5d71d943b852e980b60ec2973c6370cfe1afa972c4871cbd4b8e1c58dfca5c307ac89752df8aba15a42b18d34a5bb11cc0e952db8c5e2d42951d2a30fb14b662b486b8a5af16d433c912ea5ab1a4c1794e5f8ce6397a969c691079213aa864c43921924422966c6790d394b2e02980b29d570ddc75552c98d721c0496052c789fa143c6c052bd8c564af2960c5bb0c6e188a725c7651c954afe95f86330c622dd295fcba30c6a352295ec62f0c5a2dc295cd12904c54ade3898438a56b017c45d52b380a602b2958ca470ada34b2957c62d0c5634fa956c62d0c56352a954c0ef01594a9e89686a0a54b18b43158a32a5471c5c254529d9bfa377a7fccff902de3e2294cc38b252b18c417e44f99b5613e46c5528d8b6e18ac945d15b0b9d4a263488600a50f055c51152858b12153a941c6810b12492a940c45b05d149f60dc8a10a4f3147c68952778b123612938c5851af1372e2bb83a51b9524be02f892e91e7017c4794317a3160c5a937c0d9026d49b601780310492036c174526381ae0364931526b8c6e366a934c49500692b3e3158acea4cf1a0c19686c09b8f15ec40587a31b8d499634684eaa46b462c4ba4de98e2e1f62322cde90c8a191c31387b90aa937a635d8de90f6648d2931c24924bf00cc174525da3e220ba92dc6670cb613aa916c677245a1fb2707ce0f094d496611085ec9aa3160c2c28d50a4a3140c28c8cf09fe3121c7f85189890e3fc433b9188a49f125c336524d8b12360a923ca17248e284a924c497026637d2923c637115148fe2c18ffca47b04543ac5189a3121a7291dc50f0951009601280d3049146d68da869a8c5316ec31b8628a4630cac64051f383f6177a8f8c74d15f5458e3638e02a21719dc897484580be211248ac05f1229394e3388e529df7143428784f91a113ac631b8c769d174a4c3604e538c5616dc6f4429584ea0a52703c6831c0d1c160cd87049c37039470d4e4d810e458a725c62b23e139060328efa9c7f15747454e358c56442a198c03b1c6900fe01f83309b8b12246e24dd78ab6375a3c3c27f0f0d05a607581688eff0a043bf42d98ae23ac20efc1df05b138ae0d49022911300fc4444dd38c5638aa4c3c32d233d25c62b189709047041c411483f8aba374a3dfc089011a39348b58e4b0116390494d8e3f1ca6198432c92308333059c01891eb01b20ba40d38004804f00940698249004603448e091f300d601a4164823d01f601bc1f9802701aa0ba41fe844f130e01b41878277107e104c2ce84c30332001407587bf068148e60d4810e8f9b01443e652378bce000a91ac6510aa948c62f38601076948b63a6869ca44f0df446552218a4612e290fc1eb0c66260a90ec22b13061f4c39442d985b2086a90bc1d50435484e33582f28f1303bc058400380061e22907c1af0b3126664cc831b063e28228fac31b063e282a833c55d20cd47c61c58e2aa0cf15ac2b48a2e9ceb39d483351ed8ae212ea8bec6950d260f4a8a8c38b070a2b2287ccd7307163532877c9c5139e0e2c4e350eb8b8a00d2264c677099141b61b487d68a8b07742a2410f821e470245fd06d044a22fa811c4630b313bfe08391ee918b03fc16d81368fc70154055478d8c62173217ec6790b6a454434e42438bce45f202fc05f20460bf4121814d00d601a416483d91e260f6c78688c50fc61ad202fc243029a43bc1ec80d501861204121902300d601a487c8ed3007e021c0368f0305920bf4069805f004a10a4875843f23ea3c4477f844f0f1a09241b050f9a04643bc034806b05920f6406a80c31bb21202877d0230b5e43ae035806905921ad2873c2ab058542c62bb84bea0eb157424384a09dd307247744fa582ee05b47d248c5918a411e06a80d100de01ac90e50238282090a80ec65d0cd60bda6ead0ef21d6187c85842fd8486053417e47198cf6133c38c8dd49fd71ba404d4dd988921ad245fc22320e922260bb80e301391f8e01380170ae237623d4c667097d0bf6121806900de01ac0a08f0e84870f64037806905fa22fc3d4824311121f8c80e83f31fd63bd280ec3d9107e035406184810d4a3fac7eac53d0a763c262bb848f097d1f8e12187a905fa01bc036806b00d2017c00b80bf1dde3d2c7948f091e9211540d084cd06b63f547a085e7078a1e0c77d87e31dbd3bee043827701ca1be2444c8bf0b5e408c45f85af11110d8613b836091130bf435a883f8afe0354068806f00d601a401380230cc6196416482e9238213d4266877512ad0d8613e8f38848722fc12185af06c1090e1ec8243117e411c037806b203a3bea121c24308e620fa121c3dd00021ea445f83d911123fac121501d80023fae352920e84870004121488980d6411241fc001117e0f6406a80c3094a12023d4c3d9004e005c3d483af1fd6439c41f860300ee222443f483f917e407435283d921ce14ec00b80270f5201a41d684b51fd60bf40358ee5099a20fa873c2fd0afe01bc03588bf07b2009c00b87a9075a12ac27a865f096a0ebc77bc5dd05851ea680e88bf05fa15fc1ec806f00d63bdc25a86a50a721ea4331865909e91ea645f87a91def3bdc2b98069053e1ad277bc069053e3fac1ec837d05fa01ac77b84cd04863b9277bc069053e) (q (ReplayFast.packedGroup 6 0x512e6078bed17f22f8c8cb8c16a8931d444175447a862202c19587a3176241d45da41038206041433654018cee5002449cc2b112630a2a22c57b0895510e8e08184a8830a948bdc20922f550fe6538ccb196a465c64b543d821213c2a1dcb0f041236baa1cc55f250550de2c8813509e950d61958422a86707e42ef525da4ba4802a18c32d115132a66548515286132a66548509191150aea158cb4a85b145ca16543189fe322aa17c6771c61509628b9424a85b142c654541ba836145427f8d08a85713fc66054298a2e147c5ad54278a2e147c67d54258a163562a11d4230a2613f4683542399f6141c6ac54219912141c654541f870a4eb2a0ec4870aba4e12a0dcd5b0a1233f299cc689091210442af858928124ce42a7480789e2201c27554198b6e4412a09c2312825505e2089106a82b19fc6c75413881a189aa08c36907a5188e2db8622a81f1044699540d82424f1aa04c58928113a8e33b8ea2a81707a4a015409891245faa03c37d05f94fee1c593faa7df044c9f75175a2ea41f2a02c5750a5216c29c2d3850d75500e18082bca8031a043418c0491271a042c4848911261afa9ffc0c90b394ff69fe855d0abe34b29fecd650ad234f29fdc38519dd11d61c5838519c9119e23a846701b949e62858d810ff649e29fcc55d1b254fde2bc84baa7eb142c6c047b98f72448a9f9c5bb0c494fc62818d54a7df025c0c653ed97e21574603526fa71a49ba9f5c55f1a854d362af934ca7d31a4433690eb8b8643aa9f3c51716f94f962c48b88a7c719f49ec53e1872a12fa9efc05b075e00cc0ff48298d0204bc4c3882909a14f7632a8550a7b74db494b4ea38c5607ac75153d98b6e18ac97051b58cee46d2953d2a70b9d4f5e2b18ae89d3349fc74c882ea7ab12fc1be85d4a6fb0c849be53d38c563a8a9e8cdd308221f443d98552a79f148c6f153a989124ea29e6c05b0f854f2e39d876ea79312542e1930ea34b18cc3158ba89bd346943d0473f9bd241d2373c73f0dcd1b7636e86a09c9719c47254ea38d3644b475153b78fa61e8c75193b709454ea6344812f27514f1e18082bea75316049d453c589124ea69d48550a7730bec9dc46cf865a0d3211ac2350d9e163a9e1c6810912162444986c2a68310449a053c195be157c57f53bf857606329dec0770fb23b2a9ddc5251bc54ee609082bea76f044c8ed53b586fa112a2e9c37d0ba54ece2b18b7a806f160c01b53478b064d1a9d8c63716a54ebe2db8624a75b456c88453ab8ac6156c6af52bf8a224afa2f6c2090bd94ea699c84d0a74f33141908b92a74b25d43dc8622a6e700cc24c52bfa7024dca21ac4110869392e725869e8fb31f6438883e6a57b4af495f533d89124cf29d1cb4d03d62af299ec581267a4a5a946c67125194e8608984f709454e7e27784f108ca16629cec51b0a0a33c29cdc57f1ff94e6628a84ff1a014e5e28d8cfca72b03642405393892a44ea9c8c10b02754e3e99c910c9d7b3af43d0538d88c6074a9c5c07707cd4e2624a866ca70f0bec8d853858f6615429c1c11d03fa0b0a8cbc3810a1a465c83a53818f6e1e9483a5181891216048c0537f86fa41d29bec29323591ade36386b6a6f70e048bc536d82aa061a383c2870e0d4b7e96f936c8f4f121c208850d0702128421a86fd0f4d4de61c092e4a6ef0e0483a5375a6ea18d43168b82a6eb34ac3178b68a6e7121c88f5371803a00cc1d6536f991a0e0464e536da6da15942ad8d22a6db34942af8d5c9c1316f47045189882246229a4d3490c5a18bc5b64e67890e399a9b5d36b0c5a18bc5b7536b9a8618d45ce5369a2d613aa9b3c5110a2a34629b2cc170a1a2f8a9b0c5630aba36629aed35d19594d7e149834ca6bb1464644535b97e2144c5ee52518ac615746614efba6ba3bec928935aa477158c91d535da6c24d7c9ae53638ab635929b0cd531ada141c67a535f89fa144c680535d9a3213ec6c3535b9ab6140467e53598a7612e29abc505171d4d562828d7ea6a7142c28f8d00a6a303242ca534f8cfa19ec5e3526fa2d6074c93784f4a5034a04225534d8d761ecc89151678746459a9a5d34b0c5a18bc5bb534b975218d46a75349972e18d469d53478b0a32da8d0d1a10d814d162c2850309914d0e0aa8554a6831224942533f8ac6156c6b1533d8f6e1d9c8c0533b86d61092932c48f24c94ce63b387b6a66f15942ad8d3aa66b159c2ad8a58a4e3160c93853338aca156c69b52658a4a4992998d3310abe156c6a253319b32159469e532f8d261714336532d9b3e156c6d5532b8b12160c6c35329a65236642b08a62a653156c2b38a5aa63f199c32e931ea64f34fc2af8d92a64b156c4d853238c5e2e4a990ca0d0ab6283a98fc2130c014c762c48d80a6370df47185319a25a1a6a98bc36b262b01641d75313a45a4b02988c66f1d394c3e348866ca5b718ac96d530da61a28e42b28a62a61b15b42b38d448b4f169c19691151012168c8d25307a60e15942b38a32a6174c2c64f856d141d4c2e2b28567140d4c262b689b2a60f34fc2b68a5ca60b1fb43b485eca607016c02b84bea6030cb489e52ff852644f297ecd610abe34a28f0c637258247847194b7b96f6156c5be52fba5f6156c2b08a3ea5f735742b38a3c9c6318ac7189108a5f34b048f092e6a5ef18cc36352ed8ad64bb297ac38b070a) (ReplayFast.packedGroup 6 0xa742ba9028853b001c14e8579205102de3a480b7049e0d12867c5e906cd40a635a8661205244ac2ef429d800e0a74867912aa32f075c123512b8312063493992baa20f0c748b150cf8af60a74003835706aa0aec17c8185034e200c1a050b5846644aa744ce8918b1200e0638802a14335fca078d90a05742847b48225219d0a76003829d0d6a19842ef9029804e06240c68091294e04049398059000a3bde1b580349c1b4dac7128e0c853b001c1ab82f90a7a15ec71d855904e2180c14e9367290219bc57d9427101618bc363831d1dcf3a2461f851318b13a2628790b4853b0a749b58e0d1c4a36c46a28daf1b32104431b91069c4b19bc3508e9d10161e8c18e8b7d16de2d7c9bb8b909c1b312c6358eb1282e31e214ecee7053a38341aa87491dee38942c186731d12513c1198d749def31cc6d28d651d9a303a773c66f06aa0c9c4548ffd0b064d24a518e9d063a31c431b8c6e9c7710942df836b0bbd38367068583289e0cbca254e0d98e60cbc60747c7a0563b9c77c41c595d608246b44007800e38343e38575038a014c0fc949e9c1b15e409086b50cc6199477b84be8f8f001c0768e0d03f2014c3e386b50a7a103c05f86b50576053c14f47c78af602bc06380c506ae1f1c1aa4e0d800e07143018007068603b42bd818305860b14335865f0cd20abc15581df0bbe14f402a8e0d075a1e7c1b4824b100e3bec2c9813b205640a4812844f1c7540ae0a0814d1e2540867ae900d829a408271dd001201a40a4815806504ee065c075808d241138969a5829d0b06513c18e924b0c9e19fc71d8db68e2b09ac1aa86db8516092214ecb7717322e14a359196838b180c1a180ed02d61ad433080bf0612177c706800506ce03aca548187047a4a840c886db0b3e071438a874b0bd2092c135829d1c8e38922f4c7490bd11b6e32c86632466103c77d86db09e152a67068005114a529c8bb80a9048e17a2a53c033005e470445280d9294b0ba4002402586ee1082003c025000e15e409084bf0982198c2478e1f0a754de617982ef035604e29adcb9f06424de228cd35b0a3251ea9c9d39322654de696f8d451a3235b46cc863526f14e4ea469392a32f465c5b3535f86424d7aa26c6c3233e5132003c02501da001c70f86610bbe529415d80bea94b0a7c2ba81871cba050416453ff818a4ffa2a4c75b0ffe152418954a3972e18dc5ca54158d025052a4fc4731c25126624c8105057d527614682189eb311941e84007800e3d640fa8247293e15ec07684410d6a527480d549f9eb2014c0038e128f4f0a4c5798b190f4e2c3a7accf59004a023c2ef86690b824e0ca4f54a1863621c2899c2ab2265491618e8870a09b3d5c0a3904c85eb0bd41764f598066001c07692451eb215ec1238441293b1ad41a2841b07fa187ca1393669eb3001c7ac549b8cde509c3179162a48b001c0768f590af61ad480dc53d081d3d6600f8e128eff2f242c18bca814b3d640a6901a800f009430180ed049602a4a4d80a51c3e19842ef842504ce0ff4002834506ce106c19c800704ea206430f82c7061e0fcc0e7877f248a08ea052d49b014a023ca4e86690b8207e4a4fc2c3022e466c01a549d804a50caa4dc0250b7e50caa4cd0d30692108a3d3cb0715b21e9c573547b97ae2f742878be2a8b3516480c5471a2765224a38545b8d2651fc3365453a8a6516aa38c117057d51be1958baca8af31ec2c28c68a8a30da48b452d1a8f64b445465447a8de51c2839d44728a13c7ea2b8f1f20e641aa9a9c51d26a551969ae832b292e519463d50b58a3230e283dd0c720f6093485a5497996a0cac63054959ac618dc6b0549398ae0cac655549185e6523e085866ca91b1a54927548b822e00d2012c0250f3d522615682af006937de33b86a1064e37daa3fc2b128fd1e7e02a879ea90f2d9c5cf850d1709521606c83d0a907138426a866ca7634ec45aa5481a8524d9aa35cb9f0b062e62a2bd46b28ad51fe1598034a8fb117c240402583f20092a3dc32d065e2a7a8b3c05f10f5028e28b851d19e9009602a808f004a38341b5916701aa028a989c62d2625028e0909474804b028c1cc802504d5516e61a832f17a5009602a808f02420094a3a40a380aa02a41d6803304d6028c1248e1f05160012051c05501520eb401980a328f54e5e2c28d7e9aa33544a2d5367a6ce4e5c6b6547b84d6200c124547999a218dc667547786560c6c3619293062951d680182c3055a00d2a38c4c91ffa51cc1979470a8e72f4431b8bcea8e330cc31b8c30a8df2bec7fe880906560cb488c8bbd25ce2eea758ceb118f151b62509075090a35da3d3c62d0f4d51ae11382211e5150b609082c4a337017c8cd542ba85a50aaa34c695092e0acc33654678af2444c01a8119097551962868c46a87f4b7ca1f8cd2a8c70b1416182ab060151860fc8270a8bf499c1958bb70b062ed2745c32b06363a2c18a52cf86564b3a9b2d36517f14d769ae8c97196a1434669535da6ba144c2878c8ea89b19fc60f54478d42511c454543fa89a50faa28d4510d42202c3d1907517923aa4615545d8a2630eaa2cd4592099443e195910ea8b7354c2c48d5ca8b3050c7ab539d8a224e72a2bd08320e63d02a2acc27065e2f12a29c32d06562efaa28cbc51d52309aa27cc6118e6314c63d9197188d5136665858319a5))) (q (ReplayFast.packedGroup 6 0x5b47cd51cf85760d5a824d1cf02a641229d7d3af02a6051c82053afa9b23c1a780cf0102a64ebaa6cc1491e893c0679281491e0102de8e38097227e2424002836723ee02daa6bc02d075d4f462af93d0a9ab104451354d3832a46d2772c1491dc953460d391eaa99f0dbc1d754cb8bea19b2836c19904790fa61f4906ca713006ca654fdf854a0c4a776cfdf27123bb2a66c08b01123e62a65c031075d101e0788406a993297c0e18a12a98f28842c18a1ea98b06b48a1428993ca26cc1048a5e83bb07741448216a98703fc4668136a983031c279512b820e44aa230c46106e202d2a5fc0b90f230aac17c8057057d003600680130f2152f62c281c30372282aa5dc06300ca0b52a5cc0ff02750a6e0d5813c80f303a414d80789d33140c74c54b78ad6045425446dd890a13f436e54b5824246c235fc6790c6e1afa730ce610d8552ce335865f09dd52c65c28511173d4f9e28e93e682bb163c0ae91f90f814ee615593b8a95f31d41978c10a95b444c25c54ab8dfe20c2a54c49709e1528e17c91b0a93f0c7c36354998cde0c7c2b69162a92b0be44074e9d8cde15b41918e9ca6d31b149b4549380b63ac28c5d18b0aa139ce3418e73233d52366da86311a9d521e0be81628dcb01843725481a36e086a439c093011e09a44394fdf829a051c7ef54458f461e129d7c1472065470e07480788ef31de41c74fe980d6470c0a68fe8a52f1a04739927ea09717ac108448b8aca1b1a07ac0f5091613427a7d04b028e3d3a912d0dd0bce435a8adc157252d262e15282d092af030c2c2858312ad26068ad878c92fb01b403586690cb60bca4a5c56b1cb5248679485e71e952216151861c81872214061898b00be184c4904939854a0ca416848a78c561f4c3f58983288a4892061c05f124211c402f89210c1e25f449c8631114e4ebc4c085b50cf2009c061801705fa44bc1c581e912961ad41388579015951160f492e1846209aa453d3af1302017c490860f12fa16d433c88a70c664b829d7c05f0c1224828c8c69323214bee17c82eca5db02a4a2246238c56188a912c62b275d442697692fa81c718ac884403f81c600fa71bd16b000901d60ca8074841f179c71b9225041d4bde33892f6929f16a44a786c2a8f319c4363547182aa04840c3546b8abe1a7aa32c05922ee0492a2fc04b00fd513e29685b0a3b347647b1537b8ad24dea1d6c0590759512e15782bea88f07a42ea54438b06467aa1fc05500b20612a10c08f012a112aa0bc13309e23d64277541582660bcaa07d47f29194ec6048808f03094e5e2ae8569126d4b962ae92e4a72b324c31b8c94a71305340a08f069247147428f8922a70719dca0a5381890e129a9bbc57f0b614d960d7833c8a33116c240429d8a324d92003c00728c20a729b7c081017d4d6e6e781a703114d5e2128004a6934cac9cb8d98a49f42241118f46a32f074c00250aba57616627f8c69527113f0e2c2879a9f7b07f4a384faba7023fc2744c18d0312045c7e146498556382a14ed0ab1f563ef423993671f56192414e800726ba2bec405875b1d113ef67d580071f7a4d9c70f866527064bcc04090fd00093ef67d58007249e387c332800127064bcca1380811f7a00141fe8259232e106c30f80b71e71493e7d5829d249d3a260c481552902145ca138e89268f08cc49f524fa6ba4b7c33794810a2e0c848b186352477147469251078466097a7f0d42109fa144c6454eefa6ae2e7a19dc33b1fc23bba7d5cfab08e63eac14e80071c3e4bcc7de80050f9e056487ec367016e09627dece1f0cc2177c7de8e1ea1f708c40aa8314a1a318d42b492fe9f573eac855c6490242001c0c650738732124425f50718c6a18bc628464f8c9e1b0a80dc6350c5e32927edc691249d3f0e04880348eff1dfc8794fbda38e17a27d5c6491f561ad40b2901a9f5719247d586650d693eae324853d0586447477bc40f0d693ac604a8ef69cb339648558fc304a241da72cce59049a095c7de4e599f56093c8384e25a0fe3f6c12b90d09c1b0cb41958b1a91270cac18945e986ce00142f483088f4f117c2cd477fa1f61af487e404f809e0202324c29d0aea15ec2bc85590c924d743018eb126cd19262bd829d0aea15e4324943f26b615e42ba857b038650fa324c6030c9215d42bd85d9053a15e42ac86b3000e1e9c3bf853d29311dfe45484c90d42202c3da87a311e648ec0898185012205543bf82ab2726224c9a38e248eff22a426494550efe41cc197936f1cce30b23d3c5750af64bcc2bc85590f4e14f40e18e0c8f4f1a84409871f0cde4ec4a3c85a90b064d248838c2a8c930a7400386031cb215e42ba935d0af615647589487269651943d386489d633ac41958ee69d6319bc2118ffd0b4a4dac758831b22c539662ba857b0af24ddca1f81c326b51926190834d227a1dbc33986491cb237ec3ad8c6104a20c429bbc5750af64bcc2bc85590d42202c3d1937705560b0c29e8113281e4e5291dd23b1c4a30b291dc5832476524aa07c6a110261c7c40587a31c1a16a42c186bd2926526491dd36f24754e562118ffd1c1a160ca4a923b03864dba9bbc5750d42202488c857b0af20ce4a2393770d7a517c83994550efe4dbc197858318594dde2ba85790a7a0c0486d52bb818a4e52895c1a5027140a615794429c4b4dac712429d800e) (q (ReplayFast.packedGroup 6 0x3e1a083cf7902d23dd413b80eb020e3e22229c45f0da63b4422983d907ba54aca8e848088a73de40b48f7504ee1b4c768822501d648dc7c443f79f121b4c7688f7902d23dd47b78277044a03ac108923708ae041c1ef84c3099a3e147c385ad0f4d0b361f88f80850f0ad470a41698da63b44005821102d109ce166914082d33dec0b4952c848746dc10c423f84f648ba0cdc00b2a8105a6171953280270f7c1f08f81228a3dfa005c00b1ede006c0098ed1029245bc7c241078bce547c006c8e7001a0f1205acf7d1c323dda009d53300173e247bc800b1eea3dec084810b005e0b8ca65821a8017547c075819b0016036c0838f71011209cc01880b51f0e11640098ed1047e3e040b485e107ee0f420b4c06501d61aa43a5901f1eee0a2c0b4423f81d6179c77481651ee5004e0cd8065020e3dc40448273245e48a435485eb042208fc7c085e70486105400982c7078a130c09e423f8336041c7b8808904e6002c06d810b021200c46f7818f07b21e2a0c7c18f0dca178401e9538816b00c405a84571f02139c99740b580ca03ac0cd800b020e3dc4044810b021209cc01886a90e9617ac05a816982d23df205ac0db05163ddc0e78243016a3e020cdc1072a3502d66f784e722c202d2005c00b1efa08441a082df1ef5002e011802904223e2400580df01ba117ca8c400b9f12041c7b8819b050e3dd40328273006200bc1248f77039e0c34005823f0c3e3e0c3629518801702241399243253e115c229800b1f010a1ea9182868bff17f42ff866ca99737bc108813d0d22532a143c02f042d09ceaa18273005e085caa18f89050e5482aa1cf7504fa3ddc139802f049155061088138aa7f04e47b7532f87e21f5a98fc2b1263e4cba0cfcf7d033e3dbc0cd8f71020e08448e0553d88ae179c1e051c3844a470aa9dc0f1010554e62cb8f7e842308447688409018a020a108c2111f1154de0f28248aa4354847be55358bf60862a99c1471edd54c60a98f848423051c7b781ab1efa06b4a8c413188ae11642298f811f0e3e0c1f784d6801745ac7c14009833e018c1668009245e4854930800f04210026004800b0261463604581cf1dd246347b9822502b23b42a47c109291d54be0a38ed0aa5b051c8a0c1371edd05860b09140aa570f7c2d68f84aa53065413c8740aa4f022c13f922e9c2b0db470a5525835a04e2a91c2e31ef51bbe14086eeaa430b747bd501f8116407aa8fc221044a3dcc0b28ed0aa3b10f47bf551b83223dc20b0c01f02c1546635e8f86aa2f179c1ad845707894d9e9b380a38a3e028aa8ac2bd2362544e02b8124aa2328cc0db8ca0aa1f145c28e8d669f2f33342878cae9d733e5c75c5231a4623362a86cbcf179a0cbc6174bcf865a0cac5dc4bbb979e0cb41958bbaaa171374269866c9c1b383458e832f165d52c65e5832f18593e462da85ee849b52c4128824d1f2152c67c6824f20614f9e9f394b0aa1351fc6f655078d2a13ba822d0451e91541681b81471e5151f60d491ea889303bc224947ca417010c905546f86560cb45db5421a842070c0dc89a6a8432afc0db89b2a72f086417b4a3ba72e28ec28a8a1ca72f142427f8a1a81c30544070534d865a51ba8c3c323063627c20bcc1791fb13fde1908323138524ae49590749feb007401983b09f4b15ac2b68d289f3318b49a64eb7891e4c3a744c48509fa128a4b5c487022a128a475d115230e444242cc233012a023c049809101323eec7cc841102ae23aa426cfa51fed0086010808f005a0064015855912d63a2442a855f0ab62134239885892d7159c2b08eb708e625aa7d0c5770746508249dc39f244124de7d0893b0ab624da7d0c55f0aca25aa4a4c52d23d924ce9cb89490abe24ca79bc14720853c760a1900e9d8f113c763433d819a032c19e4edd8912154276dcfa11fe93b5e76d8f1d1dae093476e4f1d849e094478e4f279e4e187c79b4f39891e14842784f1b896a0ec276dcedb1e36095c79c55038cbe0af22e9c4830ca2174ca6c47a98aee0e8c3d48ddcaa0318b42b686c6a9ff53fc4fd856313e953fe2b3856b18b14c6698c80e2a9fb291c2b18a62a7d74fac635856713f14fae2b0855b13f54c8699085670ac2330a99bc5650ada27ea6cbd33727d6365a8f9c3a923e553ee2e081f31bb94cd699a8a610ac2365aa7cc3250ace1b1a896d12d0ba153de2f782cf091b1b7c3f34015891a0052a7ac5b51d054eb631593aca9e714746b454f18d260bda2f6c6870bd94b869709110a9df0ca418d913ca87b50f440354ed83d6486a26bc4d70839524617782f3035652448a38138a20f0c748834dfd9bfa3732172c66d0c0246dc17247c5803a1f12172c28d05ca085aa56c0510165503e15682bc931715dc1d184b88f1f503c01a4745865e19f40f78e6b15f507be104898a81d309ac2f4403b81d209d40e5803b049a089c14c874503dd058e2ba8162883315e4a56438f86ba10643c7838ea9d710bc1288b74a9d352941b58004a9cf38d42899318a9cb3ab42b8852129c7016425c54e1865e0a9418854d98af212fa910c48f24413e5e0bb94d882db05dc0b68f96979f30c41978bcea46f115c91b54df88ba0f52a6ec5770981536e339856b0d8d3e7e0b681771f3d3fd67fa8f809fdb3fb47ba4ff79f0a05bc7fb4ff382de3fca7fac16f1fe93fb60b78feca9b3) (ReplayFast.packedGroup 6 0x44dc5ac838b1e5a054c84e5393963e29dc3038b6304121e4c35286a3223a0adc44f889d04360c3c9c98117023a00d47be881b100d4e4e3c982ff26c74d8c5a24793857a29dc3c98b5d223a02fc34686070cd6520478f4793963e2cc4152935916b6044c93f84850d120af4332865f0d4e13dc306860716c22d8c2da86570e2e1e4c251537f85f6203a9b1c1b713854d6609089c326b214bc9b081b716894d8617f9304a6b304844e181b916bd4c1615e92b98cbe1a9a942c663095b12b435a527f8ce22d84337860d16cd49ae2da8d5c918b123c6f184b900b20ebc018836f06d60da427584f1035a47bc09b88c5000a451a934c2ab2725490e1978b42a46f0a943ff51fd8ed217b28e1c2ff1d9146de19593110b4646d28c6c51d0d4145fe31b93f2a2df0cac93f5141831249cc0c6503d828e0524771502f85760bca80fc62b283d404e8d9882d0eb61ed49ee831293df27bc4e0831b137d27be190831d13dd3e061928323169d1fde192831f1685118e23187f68f2b19cc3ca4e439f02390c570500b812e0934817825720793e2640d83ce9f0f007401781249c87390c7c0838115a53e1608e811721d53e0e02c87e89f0345447214f7f88aa13341e2479b87e21f52216c42d0f35105e22884169d8f02347634f7d820a49a2246c1ef091a17b23afc6250ebe0c427bdcdc928653de602892a89eef01440564f75855e04ea229c4531c220b0a7b9d489294a19b27b8d2cf178d3dbe31a863117253bee2878e5a9da300bc00d81fe9d8301340404e21863e396a709c6310c5634ea6f7d26b1b393606a4482c29abb0e2c3c643a5874a42c23c8c79129292c9e08e82c293170aac15e8ded03ee04cc01a48e783d618cc14985cf254e1f6c3908153045d1fde1b582e88feb30ac18f8a0c8f830c8c18d89f88f6315ac50f47a78a2e53ca3a5cd7b0b0a3652383d2c10b764c12371c0d704311a2e7b58f6d0d7a3d5a005c06d001518161be93188943123c4c5445387320ea425b947485b70c9431a80990ada4ae2166c39b29b903d607a86910d16197416681210af2197425d83ff29b10b362bc8121059903d607a84a105b6181422986e28c0b1a443458efb09fa18146b346e385b6180c6c944a185b61a443018d8085b719d476080f50dc617ac07a86e30d220b6c250875b17121c1c34880f5065e0a940b586750a2e1a8473891b511522024095812908b2163c8cc815d0f820b4418c9243039e09f411d94e70c123402383c7a30aba121c28b907509460e2c0898df11a5d1b8e34880f509421a443718c628dcb18ac9db46e38a2e1a8407a86e30b1231aa371c48510121eb433a917e8bd70cbc152812f0a1639c216dc0f50d220b6c25044d784660a94197831d062112866a98d5d0a16114e33a86a110121eb4a0442db85b6114c97b875b01ea157463594e104664bc2229c4fd0d4203d418e8c6b10121eb433a940885b71a4416d831d18c50b6e34892f70aba35da107c32d26bd03d63498afb10161f4c16d8c11041e2c9c31980f50cbe197409094d9082b0b0c139c37d288d03d634982db1822083c5938afb10121eb488c880b0d222ff40b5867517e2121427e87b50f46301c9f685891d2a4bdc2a89201236603d418e83210e0d083e34982db18222bec40587b50f461a445fe841517e213f41078be90d262fc4139937f180d09ce349869117fa2fc4242827325d9105632e841506fa47ea20ac69305b6304433a8e3118290fde2bc935885b71a2c11f42cd8a7612ea139cc0727da1034942423f8c0a001a108c7b10309083e242838b0ad212820cfc32125ed066e0fb81230585063ea7e856b0ace35b20b4d36126c635b2098c0ef015504b62bc80a7074a112a083c673283902ee334865b05dd02d60809486802703ac11f400d8882384c00f84248007000c7b786d32a5d002e0ea8e148007066c0018f8109be3e1436981531da1000e3698ed11ef2002c7ba819b0986000c7c384db2a61000e13b86d31da2089422a81970006037c229800c8017002c1089523026d00261b483ce8007041c0018f8100121784a6f8013016a065c7c340b589ce404a004c0091f063e240018f8108ba08440378013033e38647bb861f02d23dd405d8f7904ee1b4c76882250fea402a009c0091f0602340018f8108ba02ec0378f7902d23dd413b86d31da2089407582110026407c09680b480273de40b48f7504ee03ac0048f83011a1b4c76880bb00063e0422e8225031e041c2f094df00263e1426f9532825b02ec7bc81691eea09dc3698ed1044a03ac0058211082a0b1c139410780060b32004c0031f02041c0018f810bc20fc40968f7d00063e0420e80bb1ef203ac0b48f7504ee130c0048f6f09ca0dc422e8def0f16002c108813705b63dea096c0031f020dc422e80bb00de1b4c7688f7902d23dd411280eb042238647bb83f1265e217c2f0913f201646347bf91fd007a1b8c8e183e11f0a137c26b8f6f03423e1a083c3f110bd02ee3698ed1017638840988f888177000c7c0800b042204e42738f8708b23e22001c00b0422000c05d81068007002c1088003058e45040c983f680070fdc3698ed11ef203ac0b48f7504ee08942298f8900060f747bf812d041e44fc7c1412d80160844261812d2a7d0fde0058211020f0fdc3fb810688a7179c7c44107820e113c22a8f8308a6)))) (q (q (ReplayFast.packedGroup 6 0x40ee0db919b1c3e211243cc01700d601a483b887920630aec3e34879a0ee21e403490311e4a36ec7a25031a07621e41129030a07740ec83bc01700d601a483b82bb1dc941de43c806d00d601a4823d3af02a60524780903584423c0a818c87900da40c40a590770446421a818c06d00d640c41119034a08b3b5c72c814b04993b1617b866b09e13a2633584be802b150c00a4dbf8242376a43cd16708f221e26ddc06d00d2089c1108f329303089c1108f2a925319ac6e0490f815209c22a7c6310a9d034e31885b51301008e037806d00d6484c6fa40179082034c0118017238923fe2ba88fb804e1ad2011c023108201ac03490490a5a034e0e180c28047008c42080d306fa23ec19f81b7108923ee48a91c5022624bc02f85170d42202c3d184c512390cfe0908ec529b1034e01180d3238a25f4035806d2426009c0349049067e12d48998538867f01ac034904481a7017c45d884101a603440358069067e0cb479b487b90fe20dc43e856b1d11008e842884101a60344309833f0046181c196805f00da24a46dd887a8047184c95a4017804e008c00b8e1f024923de2c28f4e91e7089c7994841ab02030c420858311fd21064798613121e030c33b88411b7e23ec82384f70a4623dc2b187ca9b7f030c06a80d1098616142cd8dbf11ee04842c28fe8a08f411cac0c47911e5210642088f308f206e4061557f863a0c7c4ea482180b62082abecb1b064a275a6edc5790981188e0718ddb0c4555ee5298589149555e66cf85831b553fae7f58ec0aaef28140ab8c8c89f73f8466084fb19693e8e043808d1f4555d652d858914a155ce0ab93c2aae3115c1e1556f8d2a13c490886630cd61e3a7f5c1d50c123faaab6ccc10b12332aab5c6710ce635c2ab4c52d2acf15c42605565a22612fa915c31b22ad19261ad86488f1f3fc43c7464980ce115c9154107863e041a1bbc3770c9154be333952ea9834a6c1364dbd945628e451690671b793fae02694c08efb3fac3be54c1a9820862984c565261108ee0e7827d0475558e78e8f46a2af19bc8ab553999d634a41c28d46a29b54e48a655618ada15a450d52b1a56215ac2b48a38aabf0c9459a555d914a0612aadd1b1067109d60458275245d556626193530a0a34627dcc08b010e3ee2aabc56907164a8c6ae5445a6a6342428d8d86a34b46946a5863517494696319863116ed45e68d28ba50c5e36d21f1c4fb22f251141f155558b6a4412aa9cf890c01554633f85830d850c5611883148edb0ca43b69440aa9f19c49d64dd18eb61ed41898655223d041e2438157020e16946e8554d93ba18c44f3554b94421584685554986d23d62aa3c50f0989535e00c94d6aa8b160ca8c55438b06404aaa0c329054a0504738464f8f7a1c6c39788330c9d54fe28b851f14353f8e778814b1fc53b960a9814f1dc94a3e9478afa822304cc08855399eb24842a99c56b02ae121c8c5d18b1fbd404e0ab85612025542620f802509e122be066947f115d03ce079832b2a6522be34a88af2a1154ce19789d8aa63123c46545978be6165aa97c11121d5193e3278892aa5b312c2b389f2aa570ca47ef5523a23238caa90c669113948ee28b923a81ef18ac6b540e581ca03daa8fc6690c0154766588637196537f60e181b713f50a0e8078141208509fe141827f210129866fe8cd1036e2982a8dca0503862882a8cc32b236953f632f86650cd654da267c4890b12133aa72c32f233d4b8e31892e292d715744b54ecf8cfe3b3a883c62f220d4db62b8936ca347099c8d144498b5611229f0c57727c143f68fb90fca99b021ca66544d891e53926dec6731b793aee3398ebaa86f46cca264e4b8c62392a03ac0eb00e950263409408a6ab14749aa429588ae0a52449c31b1125506e34a943699e333c4a0d53b38b3e4eca733c55d1ccd53ce1b48373097d539e67f85851a15469e02b91a6888701541b58443075d1e5e7998f251dc61e5c7a254d3834e3862909c65d2425047e08f811921d5532e146821ca3b7476c2ea4dfd8372070c50a454f8aca0e2c2878dfc885b1b24972871b085a153aa43d28f2319231629288c50a8d253e2c2894ea88f0ca474954338ea20b420f7c68703dd507e2c2832f24954fb609793eca83b15e491047d9a20a0e0c3ec53f3841208b26dfc4850cf6143c2b1869b101620243d187ad1b7e3a229f6c32f054a4a5a9eec0070c29079e10981e6a76f15c446253858ca60b42749c2a51d254db629784ba9d2b15840ab93848aa3121c74a855102264db2971c56925c54e761e48691091e13aa8b1c66f22c5430e2ba85b0a1671cc43674fcda1663f3412790c29e6f3cdc7a353998c5618cc5aa4ecf8b763b3a9c9c19729a544a619280990ada44a413253598ce219cc67b530f8b8a092293fc1f928c5402e307800699e3147c285851719e1354e9ce939919ea14246a94e578116395a78dc0591e350936805824d1f1d41062de930ea06713c407f88069ee7082409782d48f274dfc3c9489d85e20bcc14682428f274d6458f8793223a29dc5ad86a5113a2d74a5c84ff025e40cc7898227208122763068b610c0e2d8c2da8b1f0d0e4d6453b82090f261a94351911d05fe2d6c93f889f113a4e4c00e802f00663e1c1d893b7043a078406b80db051a04dc1e88f7309da2cc470684830afe0a9473053b7861e) (q (ReplayFast.packedGroup 6 0x16048758e2f231916065e0858128f62f74aa28bda8b032f045f08bd70cde16049b9c47317a94a5e0979296a3c7160c8f15359825e16247394755988e344464b81210af22f8c3ed84bb09ee1d546848e2f2687070c68c4755865e50243aa8e92915b055c2b088aca5f71f6c25d50eb824215e487552b59c5e30ea875c4f71bc643aa94cc2a50d06347c67e9359090e157489892878b6e3482934c56922c5484e28b8cf6a3af145c50d51d58a2e30e28e2c51717ad3b9e27b82ed1dcd0a7627b829d05db0bb47fe418b8af6062a8cdd2871a19195e32b919b1435469e61c831b1911466e2b5856119e546469a68bc1269a0cbc611518d97c62f045d68bdb17b21624a8c431784660c5a8c3c12f1599459e0f282469d0719c4741513b90361e2a89cc1eb25ad1ee60ab84890f710c5e208848902ae0c5c2aa512380b6220a88dc81d10f11ee63dc8e86a2272f742ad8bdaa1d72f8c2858bd8849b09340a58ed6a14b055c9d45055891e255a7fbc88309753fa6514851d14413ef668f851d1a253e162b0856d19c93df62af8a189ef7276c2b08bda9e9f12fc7448493092207dc0f8803490f3461c43c8c229d6315e40c64e69897e39a46ed4e9783e2220a734c48f0a7538662bc81212076376c8f6805b223538562858ce29bef34442858cfe9bbf52140e84dcda256061a06ac0d518460c8459847db82421f6a6e4c6670cd6554a3edc66b278d1c867c382c2845307ac90f82930fb61c841144017802e55926c0c0172add2e1e00b952e8f1f005c3c7498f802e469a457c017115d047e00b811e9317005ca69497d802e36024bbc0171ef5258e00b898a92bf005c7be495b802e43aa4abc01727d1254e00b8f8488a7005c229492f802e3852143c017050d247600b94929233005ca2d4915802e372220cc017083123fe00b8eb091f7005c7de48f7802e49a2476c01728cd237600b948888cf005c23348d9802e51d2467c01728fd230600b8e189177005c5c34895802e44ea06ec01701b900d600b80349107005c88945ed8fbe17b22f2c5e515ad21fe7fb8a05064a2d1243ec38b143121ee18e8e5a90f30c6c18f8a0490ef18c43158cec90eb15ac2b48a1890cf15ac2b18a2085370b7c14d45cb8cf6121472d869b10161e8c91b85cb23ad212672f864d1cb521161558f88906f4b8c6e642d78a2e0b5a3d8cee7188d062e05492ed031610349a146ed8c6618ac5b246578aba1ec2311d1af27424e1a137c0a904dd188633e91568b37104431145958b6e104431086570e021c6c5678307224516061c5856906364eb21c6c02f26e50b5e9718dde81ab0c7418d8b4481a333f49fd8d1e81870e2c644406daab25112035c395231d010602082510396026c376878680d3005c08e948a80bf03fc09c4023a91e04e200bc01700460bfc02f402786b60e32011c0270046225403488750cfa0b5c089806b109221f2035c0c3024206e441b4069804e030c011801701aa0344035806905f201b42cd88f710fd009e23c802685af0b5c011889522ce165443e88ff0b01165603580691d5a14b443f850b0f8d1606011883705ae22548b380170936145c08a88452946149c43a8e6910f50b5e0118895018616542c0887505ae44e2424c7591105165601188950186147400b94a310ea44e440487ad0b29211603580690f8d165643f94091105160600b82f900d90b5e4418809223221d4a21832f10ed01be318946a80db25f44a9405f86ae005a013d16700470b5c49782d700be008c45d8027122a145c88a880b0f4601b4061891500be23fc422896b123901b616b8027122a145c2cf853d10cd009e03682d70186009c40e81b9108901b6013890880470b5c011805f1232142c00b806d00d64bec02f8327236a162448e402385ae008c037806b091e1a542788df509ee15fc6fb806b002e01b497d4023802e01b403589150b024bec28b8017064e46d42bf82f90045160629c801700d601a417c904885db15fc86142d790920b5c26182ed11f611e406180d501a201ac4678505025e25dc2ca858120aa14dc2598fe885af11e442480c301aa03442cc896305ae148c1768878917b18b474b484985da23ec23c80c312b623b48c6880b0f46030c28e80d501a216647f488bd0966212245ec1131182551c45e8e0711b123064608e0711b923b623c80c305da23b44ab495b85da11e4061895b12be23b62bf8583214a23b4460495f88f2030c00b851d131e46d24adc0d501a201ac034859b12ae3d3a176c4790186005c013806d00d60be490982ed12fa4644899832712be258c28e895a92bf034423c80d5002e0be44be802700d601b490991330b36030c03488f692b7256c454863712bd421624292369d133a2416150778242370433594d8a07704846e0866b097536ee83f8f6b0446428a4b7c31f2a65254e00b802700da01ac17c9213226504ae09581a31ce115462b185830aa123b62c188dd00de01b43a2928912dd21e64a988790b0625da43cc8cf0d063fa408989771c7e1e8488c86c3065e23b2433c84923a9210642082c290bb19e48ab485b8cee15b48ab484f824a0b0a424c06b00d21f1c15d93af1b763c02420c66b23d9005e00b860920ed005e00b88790d4a2104013903b0c2a06dc0e180c30a5a387c892884f10ce217442d9299109140ee42080270c1e40ea83bc841004e) (ReplayFast.packedGroup 6 0x7069bb924a825303d468f81c1192e311c18d867117c604a451488ad1a2107063158d20825303d464b8c4717c634843aa8d1f0c560c6c94c8d1081eb03d409481c10476160423a85cb101a3ef42c7851d1a15163e18f832f0cde055c2c788ad0c6218ac67387331001203628e8c3e8b9711d407a8129038208ec2c0867d0b960cbc406889327360bb46fb4893863e0cbc33790130b1222b42bf863105da11cc671480d865e34342b0831f233634349e190131a061f2e2bf82ec8b9713dc6208571188a1ad433192271c6111d607a8129038208ec2c089f11fd20cbc9cd84748b031a84405875b0b961f2c1978e07063e3f7c2bf81570bd633fc17681b90b010bb62b882ec8f971a84404911918821f2c61f8c3d101a510a3e5c6a110121eb440587d3187a311431585b72812173461d87b186fa1cde29095308b9727c4703857f298e11d62b885eb143a0bb629085b08477070407a823b23ae4754176832f08ea33d4679858f863e550a23ac50f1a160c7c0ab87b085db475c8ea92130a2e33cc18f866f115a18c42398ce08477070407a86a110160bb423a823b0b96163a36cc8670ace33d22e5c2a50d4220248cc867d065e0b44405875b063e53840e7887102ae22a41428e0708b239c40d094bb0cae342c710829d0c5606ec72b458f8eb60c7c8cd887084771a84405875b063e53844388157054a20248cc867d065e0b4470388a908b239c40d0859f23360c7c33e866f0cae33cc710829d0b9618ac11d858f0db21cda23ac0f503820bb4350880b0f4611d461c4605864a4bda23ac96b18790bb633e8a1b144627c470394c708e620dc50c40b7816e05ea0e0c0f50cde380c4ed8bad17be3deca4f812b8c562f82094c0f5232204ac23a812903820bb428e8c8e85db06dc176458182ae342a176ca210b4a3ff20e0c8790d4246d4176880b0eb63f7ca638157191a06f4685412988ea4644094857109ee4e6c2d8412990f21a84405875b03823f7c8cd95770ae206dc094447593b606dc5e0412b81ea04ac23a936710f2160430287cb08e6224c67086312ac2458a449c4730ad6458c31887b102ae33923e5d19b0f6321c43b1d1f10eb9181650d8a2308e6286443a84068b0321e46208c3913e215ac8b1863108e630da23ac12b01ea21e45ef89db17ae51ec2b5847317aa101e318916285db308c4f881bd187d04ae07a812b10f24644350880b0eb607044389577036e4fec50d41c1984606dc4f8412b97be2eb44ed8bc117ae19dc2b58e21037a18c49b98bdc81eb160409580f5038213dc176851d187e15e40908de311250bb628e8bdc8383101c17681c10c0a0cbc35088092232510c40586770cde11d468746058d4219dc405866f1a2e11d62db9237090615e40908605097d0bb6176840797ba19dc5ed91130407160c3e540f582564d9c2c0812b040603d420341c1865e1a8440491190ec503d619788a9054a39c40938e070afe1a84404911910161e8c29e87b1038215642bd93a101ea510c6798475028212a20e0c53d1c0e0cbc45484590d4220248cc867d054a0b441428e71034252ec88c880b068633dca2185a3123e0a740e092091d361ad267bccf51a1605043ac40f58cfa19bc68b85b70c6e48dc68a848301ea13ba449c5eb1a011ec619787639a26510c68644078b0204ac10182ed86aa0c9c61f86a110124464a218c3c840704ac2c0880d04050a7618e92f6840751ec5ee91b50b062f6a095c58102560a74406820309ee11cc70c42038d4220248cc880b0cfa46d4454857f08b2430c239852105da0a9416982d1054a1484236875b0aea04840c381d3080e461c0aa87450406491418c86ef0c3e0ff440e42ed988a30dc61d933918790a762c0812b06aa0c9c87591b50afe430c2908bd90b122f6a095c581053a1d8c197812b09ee0bb2095c12b065e0a9433e8e070d4215fc4058809218611cc3e9919907560b4420387b11596224c67d47b18aea1ec441b8ced1127486c11083671c3d1ec68a883d70d6904ae67b82a50a2e381c2bf812b2186101c1aa8e1f12b20d5a3b1cc41101a30e477385750d42202c3b187a308e630dc318838b0ad210ec9f784a8853b16045ef880d0cee2f5c14e883726e516062c087b1256a446c4498c8f0a3a4f1a449ce2d11254e86a7385830b123402716c4f70af238b40364893854a15e488a880b0eb651c4449511b8b024ad48c887b122364e842f58e2f19154e862bc816b274204a427b815d82421f6c8f641298b3e0a9433791151c0e50c4738880b0e9a15fc09584590bd604a43ad85b108e6224c2908ce300de05729d0c5eb1c5e340a88dd11b0cca503295ad1910b021ec419c8c41256a30fc28e93aca56b15e49d093a90a164ad29d4c66f222a1d342398c370c6251ac61e53a18d5a4e8406a47b18b0246443d893a927d2511467a8ffd0b0633caa22c16b26ce4fee152867d222a381ca188e71101611640cb8141038617ac094875b0eb2057444953e9a6ba323c9e3ce070b0632329d4c3390aea1ad496e80048c7b19f428b85eb1c0e50c4aa0819708b218f40df875904691ec619c91910b0231049d487b1187e4eb68da858318794ea62ba867d188a18ac9d08b3127b22a829d0cc450d6a19643308005047210348b591e11886180494d8feb04d54636054857b031116065ef8bc10b02070c5ee4581975a))) (q (ReplayFast.packedGroup 6 0x1d6c3ff83130622150c1198b24874b0ab443a83a511b92de65a48b35288e2de299fcb7b267e4bc41198de2a67f4cfc11995a198ae156c62c552ba756359a99fd33f1ad55116a228a590abe28daa22c5610ada34ea4a4c3a1072621d4441894882e35114a95832902e23a4c4e4559f87921a4424790331bd52a9e5458aa923022a9a4d7c9b3135e46044d85467a8ce26941928a7283170df40c5559dab3a27f41928b3cab3b0c7418f89ceab3356644fe8323185d566e24292371015566618d831f142154be2b89588a7eb14749fa519b8af2466a8c3d18715d6159456d52d38afe4b4aa45c39b1e9d5226090907729b207f4a97547f8c6e50c274ac4890b123a529cec52327394936a45856d28fd489e28e924c9b7b419c6de856d1a47158469151518ab628c27d2d4891f4a489a695cd2b148a15a451b4d2b8ad615b46954dbd8d5e419c8a88dbcab2f26d42b68ae0a8b70c7c45654178a162ffa0a5d04302963d1a9ccc5231bd549c670f83011d41475693891d496a74abc6d44b3f96a60c8418d8b3e9fdb13bc1f584f482db05b47f652c7a82e2fca6b0d45b1ac147c69cc91f09f0b4b1c7c255418cf25502926c51717e11d2e3a585832499466e09093ce8e671ccc8cd8d3ea3e347c452054899f4a290a93bd27729122842acad59513a20c7c59f5595864a0c744ff547ba8f6269c19089a0ab27304c2878bf4ab23268c1928a70ab1f26ac31689b8909f00cc018801f03fe213aac6c121067e0afcac5c3a107262372ac4c6910792148c2479033279d561e2b48bc2ab0b56145f4856917e156162b2856317c9560e0188495100d50f6335943cab030af4162811d11b955de0d781ab09d955be06380c51d3d5596ab2832106362c6aab2cbab063a2c72aa9d5530ace15b45f4556193b215ac5e25309a6122b7c2b389aaa73315ac2b48a32a1674e645a44c1ba22a42cc40a4b2b98362ca43158b2a983718bc3198c1aa733309c26b8cb2a5b74e6496d8cd6aa270af4a8982beaab3142c63155139da2544a390c2ad0e41554e4ee856513c94f1e9e38be50ada277a9e3c56b0ad227729e1d3c70ad64f0aaa3cca10ada2842aa2cae50ada26e2aa1c9b70ada2b8aaa0c67b0cfa3002a99c55f0aca3652964d2c904d554c676080beaa5f07d444155258af20484839903b0976124c44a4b6196c22d643168b6496c318bc31a8cec8ddb1bb45b0862f1a3954661cc82ad10e9539e2c882eca9c703bc95954d3a1fa0d52a4fc56d0ac22f9a67fcead19fe0f2c8195493979a523e0e18c10a91729542af8a32a9130c945a8547f8ac234daa3dc325064629d2a3ad2d10d810c5e1528316a8e32c3455889b908ea2c12a33c31f063a2682a2dc31b06422cf2a26c3392a1a436aa22c23311d5505e2ae8c08a81303fca9253fb897a005c9d9c5710a752dee9d98b7b0aba2e429f8ce4704d5040e0818124a7df125c9a850138732404a9f4c883097130c66188d410ad235a29e3cadb0ada26b29e1c5691355460e2df9182a6ef196c33486610cce227407f813901ae06ac9bb50138b7a0ea480953ad8ac215b469c53a9a1fa00129cfc03715014e6e0d7939ea6ef170410c80baa6e731542818c58a6a31a54a0b5339836e5322964d2b304d94ad634a848f22354a667a6814d20294a1e44a85bf11ed460e2e08874a29b16fc8a64d49a306040a5b8d2bd1a8e2dc46a486370b7618941198c4c9aab142c28b8d54a4ef0c8419189cea48b0cac94152278ad228d2909c62d08224b226b0cb51063a30ba694c55b0ac63582618c5630aca34a25a9cb53063a30c270cc1130e1123b61c988ec93df27bc70c831f064a2cba900c033003e07fa8f8c56d1a4d475e24784f4a3ab4c746c9519b8ad2359a8c3c5630ad22b7a8a8c55f147944a606293509d2f066c74b511b8cda1acc25d5113864627da7ccc1571f3143ae93b86eaa027220c48c4fbd864654027c2d3f11acd3df6145930e9ef735449004ee780b20b0a74dc1f7058638b602882709b87142c28f8c3a90eb048c43a48779b8621dc68e4e19864627ba6fbc1c31a25378e2ae856318d53746a80946b1479370e43b862d19d133fea268cfe9b03538c25d42038cee156c1014d0ba89a148467fc3af2a6133de22e8f8899cb04040b34ce38b1247fa5ebc2f92969247e0998d80912718d48944875823600d2433c29324f520362b095728eab15ac2ae8a548e6715942b18d26866b03fc17940dd866a037236cc9db0ada2f522e9c32329b5172e24a89568b2b219c36c8a1a8b1f3e147be8a1e8b0321d4ab08ce084770c848b1412981ea2f8c6238129145208ec68c8d1108eb0c7c19794430b06055c6e8882c8477347c623823b1452344418f832f0ac2055c43887610e1602dc9e18d08816f3ab42909531022602da11dca2919fa344418f82a50ce21a0c0ab848710e21d74943876a825303d468f8be3188e04a468c8d11047633f469085b70c5604841528671065e1a0ca218583105a39843e9881d0ba619946e1423b854a0cbc68886710d06160c24392871cc104a609480f5188e347c1ab857517c608ec67e81211c5e222c0c38d09027e03b409782c91c3d08ee2ba8d210b6e0a943388683047611d43ae876b090e344223acd2110e253840aa82310466061c5b382bb04d508ee6908671063a2d9c1aa91f71a2202a4243859519dd) (q (ReplayFast.packedGroup 6 0x5447586e50ffa208412a4a13934e2afc3018a12957f082476742558cfa1a6c408872d10161a641808abf184a14f430182550372323c6568077022a3d3488e901484ab19f450789c1140a2824509862f00ee08249f98efb04aa08aa612cc250cfa1a6c4058abf10221cb4713862f064a576464780771c5a4c2c9884e2dab9207a4301822b0412333a713c1b9169d309634c860301e6491a55fc66f134e2afca7c8a7496f3083c4e647fd9d6a07e493f9193057a54643fe493987322372475c0150d32001c372c60f002b1b9434c8015060223acacc89390ab215cc310862d2a2124e635a83392a1a3a823fed4631c5a1ff2475c0150dca49f2410c57112125754aed8ea48dcb1a641808171002a127434c86e48fb7070c6c946e586025134202853c8c3b089485d449d8d320c042bc8121281a0cfc3ed84bb2ab60a8c8b8950d1e8e3c747384237a85a0484410833e82e3387caeb8665017e1d5ca0140158cfa18ac00a8237093a445498c93d3101627bc31081710c3a11cc9e181eb21de174c74e8b688c3b1874a7f41718dca11e42398015046e19f424e89ef222a20248cc880b0eb618ac310931906fa1b9439b81710fa603d4a0c81b713e51b96315849d002a08dc33e93d313de18849f5861da22a20543988809233219f41948939069a0884a1045a783d62cca24ec237002a19f434d880b0fa6486c31589ef093a4c442b093a2893b27040f589a6846f005433e86990602127488a93d3101607a43ad9463057a4b84332823704e23ddc8928dfc893b0054315867d0d320c0434d880b10121f4c8cc921b03d2518c15e8665054609c40ce80510ffa2424990833922ae2cbcaee835f837203ca11bc0c729fa09aa00ac62b0cfa1a64180861d222a4c649e9880906fa07a419f94030cd61994151865f0cd20abc6128015224a0d7c93788eb0cfa4c641be833f27a607a431595c3046e188449991952b010d7e88a88092332202c3ad867d27a618ac3728621093a2de486f81eb1549005634c867d0c3a4f4c0f494030cca197c3358c2522ce4c6488a880b0cde16dc15187ff06be518c089830106fa0cfc3d188090c5642bc2618015093a1314713862106362ce200ad11510161fac6ff867d26324f4c02385b70c56570c31085a7002a3162475c837093a23ac31050af8c561a6418085370dca42bc99f8620984b1a6433e93d303d2500c332946304e2060c35a461d8cfa1a64180869b0c3a202c3e9875b0f46486c0f494630226486c0f4942d216613149d1461d8d320c0433e95af0b6e18ac34d880b0fa61fac90d80e303d20df4a01826f0cca0a8c70f8271033a0ce433e869b10124664aee861d106e0cbc61255dd85a6051c7a355afab5e50b2aedd171017d57662b393108817102c05f55d79d4a387aaeac9090cc602fc25f82d92239574e1378bc2aba306dc5334a6b836e29aaadad5b514cd35266a48124ab9f070c6b554bb8c5a2d1aa3fc65f287923ae18d8321166508de88a880b0eb651fc5c090df18b903f69268620802b4454404919910161d6c33e866f054a52844758237246e52ec07e801499ff1a44247852119fd21261c08848ab9b07a41be826e827f04fca5c818693af0c8c18d89d698cb0c8c19089bc97172e2c86f8c64a9f318bca7c46059696282c65d86050ac232daae4cddd1f425722ae5d071168157268c187a8a2a34544517558dab9227624bbd00312ee177c334819aa4fb572c0db927d19990e9633583a4a29b16f48a640f58d3203d2267c681099d52267579488aad73abcac655259d5e549281dc57920753e8e0448fa2aa5319bcab540498d660124025818c9b8f158c6e3448d8d0e1232462c68d11893b1e0338ec68e0f18dc3834efb8ac63beaa8ac2ab2a29504e07595289c9715a472549779d6a25da47dc8fb2b0109be137941325d9572e50881c314b957260e189e4ab8f01643fe555fab8e0c7caaf55c793ea0c744e3544ba972512c09d5113a2260c9418e8a00a3eb0c7c4de511396820c7c4e94885a3ea444c44255c58a2e147c64455c3ab862d2418e8c26ab870c8418d8b34a10b27641928b1c9f033e045074bb38636070c63c4bab97560c7c4ec4b2f941e0c7c6164885a3ea30a2372cbb30d3620248cc880b2aca27bc357866f26324f4c2db837d03d241dc4428b2f063a309c3728c28965f19bc5bc8b4b210a2cba442c9ef17664c641be93d303d241dc2db869b1012466440595650d5e19bc190831b16f22cdc372c485110a1b92619d5c116aa0c7461955c186420c6c5a055bfab7e281c1928b46ab7f0c8419189c4ab7b56f45aa8325142956f6190832313a556ee28b850b18a94d3e191831b0a1627da5d9c67b0cfa4d3c18d8bb2ab6f56dc612831f140d56e6adc8c33063e28526e4c65d1b9156e6191831b140156de191831b13e556d651b8837148956a60db8a36a7c31a4433495a911b94cce33582b727c14c9e9999326ab671a441e4848f0a46201a1d6c66d06da12bc1d655b192920b6230ed455038651ba139c273067d127633785b71c62127430e55af83d24f4aad6ceaf2b5741dcac58dc0ab530f2c30053d583d20aec9ea55a7836e03caad2c00508c745ac23184f4ab47156c2b38a5497df2fbc2b5855d13c52fbe5f7856113bd511e33593e1a7c20e92592cbf30ac630422a1c62118210c4e337869b1016) (ReplayFast.packedGroup 6 0x467464f8f812a02283a07ec40b01fa005428b849d0cfa1a74405839d0626178a1cec0150d3219bc50495c51332540464c839d0c7b0c048c9440b802a102c18980fd0a2e12742f1c1b713e9102e07e80150a2e13dc34c95c52856102c65740fd8bc6005427b869901fa07e475a884112ee5464a0140fd802a147c07a863d036e03f2050c62b0b6e028489782a3281503f633e863d0d3a202c3e980150626178c285849d0f6227dc39b87fb06fa4a9407180fc8f6319f431e869d10161f4c00a83130bc612743d8873706fa038c4fe47b18c7a005424e934e8c7b005428f849d0cfa19bc34e880b0f6207e4ae4863d190e281443c95008f63005428f80f50cfa127400a850b0bc605c434e880b0fa619bc3d895010ffa1cdc3fd837d01c632823fec5e3002a142c33e8cbb01420a9461447b182e21a7440587d3063e30a439b837d01c630ba0b8ca0b02e228422f1c0150a3a145c24e85e3195a1b9628b851d0d9f06dc51f45e3802a147428f850b093a19f433785e306261a7440586cf03f2572431e8ce71f7a2882367c6cf036e2882367c67d0d9e318c3fd92af0c421564983931b24411b3e19189fa8bc7005428e851f0a16127433e8cb90bc6323a31ec1f9073e25da2f1c7fb2616327c3168b2f22ad127634c900b0cfa127400a83130a2e147c34e880922321a6427b83370252499c31b860918b9127634c801509ee0cdca1595c50a2e102c3078cae881719f434e880b0cde16dc6139455246e3aa47fe848325a6547219bc57902424bea194c62d22c50c4e33e869d10124664152832902920b4a139ccb91276323a0b8c7b11c61028634e880b0cde16dc71887ff06fa18f200ac01501422f440b881b713d505c600a80a117a21a64180831303863052050c67d0d3620543988015014209ccade8171066e0ca42054337836e0d344dc829313a509ce050867d002a1a6418081710ffa09cc19b81b708e656d2205c1b714010cde00a8a6084e71a641808015014209ca0b8c0a10cfa1a6c40587a3002a1a641808a1502e209ce4108a6082e332cc4b58cc88143005434c830104e602840b88337081619f434d88150e62178c9af81c3065231e219bc6990816252a0b8c6990602005433e869b101620543988273014205c4ae08339066e127470f8c1b0526178e0e18b9c893b178c750433788e6252a0b8c23702e20cdc5898ba326be0ca463f4337893a4b8c5ba8c5106524d7a0b8caf117064d7c1948c5e814309cc33e869b10161e8c3ad80150d320c040508eb50dca07e493f919311f64b84089837d072e317c62885690951028600a824b04e605ac33e869b102a1cc440491190d320c0418988eb02e222e4318890d0af602a44a581c313122614196898728621b3c22c8291052e06d494f8fef03121ba419b80a11f89252e0e18b0c9173070c6d4417182e223ac34c8301002a0c4c33e88b925e2396a45cc0152b9e09ca24ecaf125c62b920b8c6990602005418982731d5e22e424e81710c6224360e18d4291d71a64180801506262ecc13943139c3e178c19c8ea082e319f434d880b0fa61a641808171093909ce33e80150d320c041398c330d32402c189440b9c3e001c2058ea48627335c96d8312846f1b9411b4273802a1a64139900b19ad09ce00a8699060209cc00a890d0cfa1a6c34c8301062618c465280a9117232cc4758dc708e63342475c487199122e6090944728190c4e34d880b0fa605c465991630aba3322139c67d0d36202c3e986ad0d5e05c465992e321d232942388c9482e309cca16401591721a8440a8731002a05c41898699060223ac4a595a726bd252e00a81710626252c45c48eb8d42202c6328a710c5e23ac41089a2929706dc4de48b9802a05c418989d9210a2c7431795d917961a64180931110425582189c171002a1a6418088b912961a64189900b16550c4e34c900b046e0c4c1908ea3258e4c42189cb290b6e4a9c0f4956516360af49888e0d054619dc189494b8d3229c4190862f2622402c11b8a910aba2a4a45cc171002a2a3458e86991d46402c5e641718d320c040b887fd002a05c445c89d712962fbc988862b036e279a4a5c8b902e2005434c83011042252a4d1ca910ba6268a4a5c1b72b1923ae54a95d9134522e600a81710d320c043fe8bcd0c5622e44108bef17564c4245cc0150d320c040b887fd179a18ac4ec8bcb175657620b8c699201605c241dc471000d05c641d80150d320c040b886a110161f4c45c88eb0c56523a475c8eb164a4c4418d8bb891d71a8440587eb0fa616dc95380e303d20df4137958526220c6c5d892e3175d22e6a1681e92436524a41dc0150d320c0445c86a11076202c5e687a30dca49fc8c988fb178a044c1be83972b0e12a241dc5b70c561a6418086a1254e202c0f487d30fd6518ca1680e302262f141be95572ba520e6760911d28c51c3ea09870e8dcb0cfc757839911f518f624182d884ab03b488e818c802b1a64180801511d6095437281b70cfa1a6c405875b0d321ff44a588150e62083c34c87fd0b3e20ec41c8821138e18f44df494b9342437c4d246e584aa06dc47582550d320c0400a87fd0cfa1a6c40a87312842070c5bc42558cfa1a6c40587a30d320c0400a88eb0ffa204437f8a1304aa1b9431789ef0cfa1a6c405875b129642ca372cb4912d62d3212ac6990602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c84a4a8a95223a020c17f82c3018a14e46788825048e0d544268e59064e27544de89c9137e19f434d8e6b1d2529c670b835491e723cc8dd8fff1e4923ce84388f320dd1e5e58f8b6716c61d14598429b85860abc5d541b38f2e1464a4a872106aa385c1ab829b05fe14e4678840f0d6a30bc1238a710bbe06cc33485bf05862f543e68e5914ee2d948048b7094e31114a3287c68367180ca6f853919e2103c35a94950686177c5d785b30cd216fc1618bd50f9a39640d98a8914fa29cc5388a7b0cde5504acd869a8f2f0d5c1aa829b05fe14e46788c2f0f2e309415b87c68f2f0d5c17f86150a32525439083551c2e1e5c32f951e8f2f0d5c17f8519292a04a46178721048e0d5470b853919e2103c35a83430586213c3e68797183701641d847979cb2103c5ea8baf18aa06ce03b8c1b03661e5a62aca83150e26845098a7a97df519c5f78a83203e29ea617c5190e421c5228ccec10a3130963eb845d07aa180c4274c1b80ee40ac7a28f3f1eda0a547b145198a32473c17f853919e20d5414d87c6982b1b6c1368c139bb24aa25d5c13b0f8d14668e78bab067510fe21f851897f711141d54b8ba9be2e2c99741638332069c0b186b497df51c454d4bd58d6a10fc2124baf975e3cca5e8d0bf217a0f747a04bcbaa82396a5e1c31f1d292ece018801f024921864308225175f42741ee909e9757512c15589e48bef17dc5cec81b22be3e225c5c5f710352de648e836b03ea0ec25b8cf3f1eda187c7b44b4f9e4e3cc2595c05900b60b12592c50915f92c7617c8ea696374474760804f1d112c362b883990752177435a88d9096a103a578cd8b0b12367a050c4b5072a028228dc51b0a12361a46cc2f91d4e236254ad11d1d820b12546d11d1d82013c535c2c30cd612f2527c875057d29160978c1c942b2b9c2088b0693c327848704a138ad60454504c385254638d24fdcd87037229424fbc0db24a527ae338901e93cb0af415f805722951b9615d86e493c33d341ee90e493b3464c0fc95c70589275e1c586d887c70ef41f146578a3e195a4d1d0ad21b2187c86e47a993461ea24e3d5331a72156c6a049b98aca157c2b68a5293473e841d1857720e64a04029801729f604c2302c6af0c0a348c51549858c5643224bec97d0ada157c4e5497d938a15845b6494b929615b42af89f8929731242b089f28bc7178c64e8561140d25264d8855d13591d563aa8d5f0ac2290247dc5610abe28c2475ca5f0ac2365245cc9b30ac22bfa42dce0b12b62462410c51d0a2e32b23fed49f13ba157c4f147b193ae2eaa372c1f5002d10ee0bb843a8db31f4c3d185cd0ca2129a0c5c4c520ea044c0c546218b6e38c4ae6921a8c0b18b46e840c38706030a2f1c56d0abe28322cdc6ab1b79150e33482af055a177c1cb83a700691286a9593ab27f112763168b32881741cc74483a911b10e966c9856114b90cde61c850718a90ca60768270862707c44be42739ef209c20aed569129207c442040a1874a0afa00ac0a1002a145c0ae8273196606dc522427382ba09cc00a851d0a3e02841898a61065206dc51343298e6e0df42b887fb2a5e24ecad48a6b252a5742189c0a1192a33443fd952f0ae21cdc6528cdb12760df4189415d8142005428b815d0a3e33ec28e84791ad50c4e94a8cd684e7005428b850b01421a6465f8d5904e606dc527427389ee0cda07ec32310b5028605080150a3e145c13980fd178a4714189862b0c1e2fca189c9df06462fbc8b140fd84e6005428e851f0a16028427b80fd0626102c250849d0ae224ec4ed86d917aa0c8c194449d894227945ee955317d20c8c1cf862d2b3e455c33c8c128817147c285860f17b10c4e5e38bc1179615c449d40fd84e6005428e851f0a16028427b8313081603f439b837d093a50bc5ef449d8e6e0df433787fb0cee1a74718880b13ce3ef45f540fd982227945ee80fd0c560c8c2ac954f22ae0df433c959f1825102e28589e1081615845fd440b8646505c1cec62b22c50c4e5e38bc117962f3439b87fb2a5e0df45e194730b362f22139c0150a3e02840ae91c50142005423c922681fb30445fe8bdd0c56562491094071825028605080150a3e145c24e80fd06261b9423c8c3882e31a643078cf081fb005428b80a101fa19f434e880b0eb642ca0aec01509ee1a6419b40a181fa19f400a84f70d32142c28f851d014205c418982730ae20e74250893b16c2057443f858f22ad0e7600a81710626370c30780a084e713dc63184a126d630fc1cf893b283a15643108323064227320cfc39d149505c605080150a3a147c28580fd0cfa05c42b8819f12762d1434e880b0eb6135c611419f8c1e322a0b8cb4f04e618bc2ac85791f02455a050c0150a3e03f433e84f70d3219bc34e880b0fa60cdc0cf80a10e6e0df407180f524ee1fec95e924d0d8d028600a867d02e21a7440583130a1603f420580a11b85102e3ad8b8a81431a640cf867d0141067e34c801509ee0cdc33e81710d3a202c28e851f0a1603f4205819f036e3fa20cfc7fb257a067c93b93070a85067e33e869d101638c41be92210ab2067c31083231399102e00a8b8927ea292c0cf839d8ac235da0b8c0150a3a147c28580fd0cfa13dc34c866f0d3a202c3e987eb073a0cdc0b886050e6e0df40719277192254043fd952f16e10e766478cb90ff6) (ReplayFast.packedGroup 6 0x197c8a2943c8683180ca7382ed081624241cc81d11eb2196479c420d836611cc0d98341041a11161618665094908360d9834105f2083439082b706aa27dc38a884f084217a4252434185f205d422282c30cbe50f4157820d07561c840d98b1d05fe18542fd93e100ba0d548f794b30b220d04063871501611c76a14871c80773d74865907d007642da222c20d07560bfc17c81750c2a1a44222866307ae0c241b390331c8608842fd830e888b0bfc106872105f20d5470b844511e61b6c38a81290a3e01dc38e94ad1dad1c7628a8b84888b083472186b50ab20bfc3908715257a519c8b189bb162a2c1c5448ae7163202642088984841b06cc23981b302ea0be417f8cff0c2906ce17f81b3041a572429e9367081e1ad417f95c90a7a0be40ba8603054211142ef42a18cce19a432d85bf229a0b0c6ef9032841b0bfc0d98b1d041a0b0c99982f9055a29c433286b506aa4d9c29e82a088a700c41d8420d86aa0bfc106853d26ce0be43908a71081e06cc35a82a191e6103ca9481290ab2376413887491cb22fba106c1b306aa4a841aa880124ea25620d9c2ff03662c74150853d041a102e229840a841b06cc16182ff054214f43328c6505fe06cc16182f9055a29c4334865f02ea185438e805d041a03bc3cd471d85862c749f046cda3de1f1a150c17503660b0c15783550cbe19ac8f7939b296506ce17c83550d9a0bfc150853d0246400c0ba848f06aa0adc58e81b285430d5417c82a10e4229c417f936728ca4a840ba8703229a177a381c8f31c86413c0a38f5c85430d5417c82a10d9b474c7bb42a18246400c0ba848f06aa0adc58e82ff036743f44ab86150d6a12dc1504175836605d488e808101da006caae8354898319d41d594d70f8a048481d912309750a6e81e8f94836706cc14d899702ea14e429d81211116001c02a84c1014304842bc81871d5e20041ca80a11be2529c0ff88d8898304842bc8187000e4e244528354853706cc0ba84c1053519d62bc857b0755130617f86a70c1a196432f9137057e10fe09083aa853706cc0ba843f000e0a6c090903b0cea12ea21fc1b302ea15e42bd8007075506ce21f81b3132e05d429c81211b72536221fc357087e06cc0ba82ff0576376c14d443f836605d483b9361053733c477b41b382ea15e42ba8535036605d4306800683670d5c17c81750af615d495d813d03660aec2bc8d530f8d06cea4a81750af215d46a981b305350c1e16193610c2a0b942bd85790bf623cc721902085cb19a432f866b0d660b941aa41b3a6c252540ba818304e2044c2bc85751aa615ec2ac835525e604a43a48e5916e229ec5418a09150d05d60d9835705fe05d454693b3163505d61ab8b1d05fe06cc0ba82bb087e0c1c27b806d0ae247b426086758cc6124402d85f990020eba21fc1f50bba07f4612430786ae05d415d82ff05f206cc21f85f9060e1ad4207853b08e6186e99d800523ee474c959430783660d5c17f8b1d02ea10fc02d86151da248049ef80b912b6200432c83068bf315dc25885f7a7122eaa21fc1b306ae05d415d843f1b7212fa256d11327a6567221fc35702ea0aec0d982ff0ae214ec17c84bd0663124c5d54307a65e18020bac35705fe0be40d99003027605d40368571181a1ad20bac3310366400c1ab8b1d05fe05d41d48399161a00d429d840f060d05d60ba835705fe0be4094433182ea0d5c58e82ff05f206cc09482a184a230ba0bac1b306ae0bfc17c8175054201b45278571066209ac35a836703ba4864187433180da15c435a85e908e64cea150c17503660a8425a82c30cca327a183c01d00662e3c46c42a1881e1ad41ab81b302ea0be4801813b096e1f1a106ca710c0105d61ab82ff036605d427b806d0ae22f520bac1b306ae05d400e803311b20bfc17c820d0a7612cc23982a104e21ad42128f7723a60012150c1b306ae05d400e803311b2083425982ff0a7611cc35a84250bd108360ba8251003a103c1068c1304e109462e085de841b05d400e81b3081e0d5c01988d9055a0be417f84ad0c2a171420788010972232c33685590cea17e44798355064e0834587894f15f9083695e869b10121eb48b191b52b2226bc192939e82eb0d5c58e82ff0366317c0ba84f7119601b20bac71506ae0bfc0d98b1d185e18542f08c5f05f2400c09d834302ea14ec25e84b9231e103c09182b710ea02cc2fb895b06b20dec3368593087e17e406f88f3175e43040e4820d0e3a1c9493086cd0f061d1c150825123b10a8619882a11e8909468ba8e2507ba3dfc789417586ae0bfc0d98b1d185e400c17c85711d12048c43a8473016605d4484830907ae0964123834504a22ddc1c18ba482eb19dc1ac813b257a02cc48481990f7e08f418483d704b20b2412380fb008e018c1a28251039625f430d8e5b0e060c1c0ba815a985f177c33485bf185d336e5648a7715b226a42b68cd1864a458a106d185041a09dc8694b7180ee3d7479f8b711ed23b8ca758f24993f06cc632c4b10d69317e3358491185f21d41614c2591064fea5eacdb911950d468e68350971f12dc35a451ba6522e645968b43173e2e3c85289d480db146c0364b25a31e3e844414a4f8a3e2c9246ec8dd149d146e9a9851a93c33d7c4f04a739e5e0f6c79648259d82020ca4a956e8a333be40bb8ee2836714640d980ed04e2)) (q (ReplayFast.packedGroup 6 0x18c43584b0da8de52c2546c79b1466070c5314a77a5ce18dc453882c94e33dbc69b494389ee13b467847d98fb2250c5ab4a4f8ce253d24a1c7d9128528ce3cd8a169447348467784111a21288618d86b10e5e4b824e3d2d7138d286e2b492ee942b054c0a48f0a9413280c0db8c3493ef12d44e849dd853638324d7ccdf064629ba14dc29b2182095c9d749a1935e2682052d3a1014921f650d887d144527465d98c1a902f13dc40b806c9273048c9f446cd927227443664939a1e23d4c1ef90f287530ea449c49d187c20f6c7aa47498a721d224e2cc8104662e92057c18d015e03148e049af863a0c8461a49a196860c6c5ab47959aea18dc6b9449f8d721e5472f86f5093d261634186c1286620ba4accf71065e4b3c614494386462752427c9430c6218cc5b44825904a213c6b8494396fe18d469348d9a8aa0cac1968bb09143250c450486d8c6618c44e28b3316422dbc23a8b6c909f0e041c28d4a904b0e0c1c28d2c8fef22cc11988f08297052c86d47d9864a0c8450b479b837206dc66947979b5e16146c7474999e2436a381c5671a691b5e338928a8d9b3d5c1ee90f48b9714dc2c985ca8c3731fc18e8ba28b974d2487645918a16147469745198cbe19ac43644e78cca118e760911d0585009641280248893206c27844218d060824383441faac6410a205d57f0fee280a183ca691b3e3204a2d8c1c8543177430a4175895a396a050c69112b61802012c357054211cc01240458322064c11e8e5d059100961508025008a0bfc0ba83070a7a048433194d91b960bfc00380a0860f46749b3840e8543009402282ff05f205d41838e2f060e198c32c82a1000a0d9c003812907560f5c20585ad0826065c365440b8d66103c2d883db07e61b2c273819305910c1e3318659054200144fb91d3090100960229137008a009417f8006804b011401286750d69009617f8045004a05d41728e1f0a790b9624791fa807722940c34025808a387c1aa8025008a0bfc0ba86b50c2a00ec2fd879b0be603bc17282b505763f6caae42e582ea01148ce82ff26ce4aec17c830703a21c0a01dc04505f205d4172803b05764744944921124b6208c2248184807705d4022919d05fe4d9c17c834305861f341388749025200ec5b88e42804b0bfc17c817508b6009430a86910842107c0188806868345ac403803126d10a86937803108490a2625a9464849f07ac5b3420d946628dc4e28a3927c627720d9c68704121b5a0b1ca15163103868608223207101160d982f902c607f40fc804506aa534c8e980aa808b058c07082ff02ea2c740d982b503fa07d415082f90576379c89293670bba07e41aa92171faa37648b980450d9a00c440c957723d621341068a211452080c50f420d909a2ebc4308289049e080c4d8416382c606640b6c23d06ce0d540c886ca82c70bfc1aa80e1224a20049b3853d03660aec366802f0036305476840e182ea2c740d982b502c607f40fa81f90166534c15082f9041a0d548e882bb05fe17748b992f329a60d54756846d094a4524205882323de00c440c846306821e5c2c8851901c23b6c0b680031ff2179c04c8cea8b2321348158a1929aa287a231c74708c6145428f8a4688c71d1c022902110c2118a205c4ed07a200c40b387c70816054c8f485199436145c51444d987c247a20b1c1b3041a0d5426c81b3259608340b194d30949058e0d9820d06aa058c26cc1f108fe1b6c964416383660d5415d85cb03664b2c10683551da247bc0ba82ff05763ab417c91d102c604a4205c51f071e145420591e9148d0e3e28a8af2854316f42224295839e1bba127cad90e8e26ea106c2ff041a186a022cf5d1df23d147998ee30a323cfc02281cf049e386c4e889a113aa1d144de420d836616440fc81fd016617742ec81f50b920aec15a8b1d05fe0be40ba84c3091e005c6f586b32a160d54538866d22e6136427092f3041a0d0420582951e5a3cd47988ed9169e3bac0228451085e0e3a106c20d05411b5e208870685430a541508f02852b0a8478a819705290a860c982a08b230bfc2c8861b8a7a4d9c207857d0d69172e76886cc8b2305d417f86150d2206cc15a8b1d05f216449c493df0f8a186c497459182ea123c17c81b305fe0d548e886150d220aec15a84bf0d663adc2f992bb0b22006c8f7914323ad0a567878f071e223c5c14a8f048b23123c25f86150d663adc2f985b30d220764979859109ee0d5419385e103d2130c1a181ff1826092ca688fa30b9621dc3ec816d1db647a407386d70372346236bc065236a108c9c984552ae20a1436b47d994464a9c51445cb8e8e172c03b87d90d422044396822b045e03ac42747d994d21f6451c484f80ca1a848da842310220a1422c872d045e4e4c90447479db647a41ee87259f3e3fcc00145cb936a563c95389ba8b2312f488d805b299d118e4d68381135511167ed85cb0069102e0a68eed028e08947ee434194ee336c31a8ac885433bb41a081411e2a3c3c7818f0d1e2e3b4c22a82a08683000c7758efd1de63bd422b82a1aa2e1e0c720420d829a051c7f283dd1fcd06ce0ba81b3041a0a8489295c90cc6196433086650e42177c16183a7024a03fc23180050db603a2150c20d03660a840ba84450a4251942ef866109490a8610681b3163a0be40ba86030542177c1a094650586) (q (ReplayFast.packedGroup 6 0x572c838849c816705d425680b3081654a48d292b10d921c5c2cd840b234a063a2cdca0318c23a4463440b3895a05d405982ad0cd6166c01295b1234a102c0c78a03037231ea2cdc4ad02ea4694205818f141112b60ba84ad13fa0ce418094530c1e1d22256c0b30cd20ea42ef4307950618d457042d5a49e41e20bac107002a05d418b92bd05aa0c1c7d293c3278e4b5c3a281eb17610c1e33b91572abe169c63142d5ab3a47c46aa9310841b1d14590417582ea0c5c00a41758166041c00a80250cd60ab4ad8958b055e04ec10d82d5056e08340ba8c632b3a519caca92d7041207ac81b812f0e8a2cda0bac67702e9083643693f504190b5633b8e89097a156427b820d26225674a3395950d364b5c40481eb0f5a26f2106c67710da1a6c34491d5101646d470387b50d0a52ba0bac9c722ad041e4fe80148167041c256820d003600bc16180ff280600944fe859b0c1202cc18392b10d2e086c16a81751a920c2418781eb1a4d166e466879d018e3a7a106c4ad0586500c4fe81130b3619dc10645a7a8ce565417e92d70e8a0e2c2d344ada006041a106c69d10164af48ab955f2b3a519c4eb820c890b4cdca964307977e280c6408c691686314c559812f03d602647c6418f9756063c5348a5b13da294451c8671065e50e20c7d401060e19c435d9199031e301474a8c0e831f0a9419788ad031e0b4a183c307183a367c5788647065e055c8c54107820e500c18bc609004905d657e8af3156613fc2424107820e371c0ba89c9171212b43dc850526aa29446348475180905d695e89c7062e19dc43d869b10121eb40ba8ce6820f371c16181131ba227f42c98339002a4d2ca2993491d66041a6e8c12328062454012839f0bbd371e33e94029b870a4c8544dbd9da202be0c3818d00a602ba42ec85d262129d653a862f158935ae1b6881e90e7023c479887283c3078448a80cd043121ce72c8872938f4c2498389c703d625f242ec85d0f4d356e629841118e511ee23d911c95eb2bd4777485980424c4442c4d2b82ee34aa6acd4a328c527264e48afd0a0a2c3a69bc9bb15ce02645444d2f917e3cbc1108f429a57179ca644d299a96367c2088db484bf0c8412f93cb26bd349e5d382091659348e6538cdf0822332a66dc9ad036e2ae240fc1d9103d121654e8ae7162a2bf45798b19054a0e2c2424c9f9d5e04847a783a107260c4c01a4aa797420c7463e4aa3a43e4f9a543ca8718212a2e5758517193d2a1e5f8883717d12a06768900290f7272434d880b10121ed43d68a8b10f62a1c5408a7914fe1044551487b90f6336c9e04a8b954e2aaa33ec4790049153e5458aad0cfa153a551ca7d221a29fa2a7caa51556153c5514b7196e24c4267fd2ad29192dc65b8915699d719f41528e7c98c755f418e91f498bf08246374c1584420b425d5cbab14b6157c51c4bab8ada158469e4b878a3a5562525c669170d08361068325063e2cca522c1eb0dad05d60ba81eb137927f6307802493b30c044ec48a78436485ca0745ed8b6e229c2f6468998ea06e44fe451b8a3a1a2227cc4f91ae10b5628d8d71162a29a46d98d8b183a08241528e91148a1e848cc82d481a70e2c069494583360af40f888dc8d13142c5254685aa9a2eac5dc451b8a3630143428c1e8a371a1c3448d8e895b30546cf8c8102ae29a218bc51b128a0c5c0f584ac9713318c9fa81eb15eb14742858b88939314742858af4937b317c0dc89cb137a46044e44ce7ab3a4c1c9884cdb8ab6159456e49499b5629a40de8cd8928b102c92689448ad725242b0856b15d111ee23d84f2862f102c18b8a88993f2c2456f883715d50c5e58389bb0ac22c1c58c89bb15fa2a74559831715cd31fe9ba86350c5e41d469d47b98f722e7a631d3f50a3a2f2c90d87d10de616442858b8918c63a1c6bb4bcb8a163612256d2bd138e12b4205851b128a1ee463f8bcb193e1f4490d4c9fa332327c6078da318e635fc15286871ee5327e37987ad193e3a1c5f691811a65327e5df918118d12f2e6428d91184229bc8528da48f73361c63d8d991b62298c3dc8d44895b4af4aa084ad17950e96ad183a498ff2c1c57e8a9d1376429455949c7a61a271c9834c5f967638844e64c2f9ada0e2c6a24c25824641525b4c18d16d2061a606d0032b6525c66128a17063e30d2242c689090a16dc75d418f825e35fa083c107184a25c461a4107831e1a7c35881070d9125c60c78c5f142d041e3d2871b0e5e30344b88c7f020e30bc64f4971948e29444b88a62820f31fc64f810702ae528460b4c9f9afe25c46cc4c7f9ab635948ad8d6c981b3184634897118f52e967f58c0d00fd20966ad8d73077a33f2068c82501a11ebe33887ae938b27146da49459a9636d46408a69183a367c5d283171b1521664cf886b11e222cc4a2885912f529165228d8a98cb14f49b387c698bf332c65a8c2f820e334a612c3230636280a60acdab1b3e362c99e8c1c98270adc1d6495f806a257c07f84ee82634a0402881308cf3181433c8fa48c0b19bc72d869b1a56419c405874d0c0930363e782ee97ff0cac2f149398236048c01a836d12712c760e18b1c97df4bf42ae85691a712f5632586d6976326fc2b58b34975730248ad8bfe96ff4dcc27e850f18c52dc633c867d2b252da602a80ae969f34a46ca855d1ad12c760db89cc9637) (ReplayFast.packedGroup 6 0x18b4242d59922c5101e05984072b6e101c2b78485016627bc442911710161facadc826b04622b3c20887c08adf101c24286ad016627bc442911710161facadc85b704d608c431384110fe9121620380b3090a168c2b7484786fa50ba2d1c48f06460c6cadc86771c6222fc6fe4485890a168c2b780b3113a101c15582c3091e1a544f78b2f2b721474350880b0fa6038c1be92210c8f1acc13585e383ca04122d1c407016615bc39b837d285e56e22b7c40701660b5c4cc4485880e02cc2428879165e56e428e83832405121644e8695101e028c2428521276d121620386af0d5a02cc06195c5253a2662215c38b094d101e05984070856191c8b1930b090a2bec404911923fe168c0db8a308857191c21584070166458c2b781b70bc515be57d88150e62202488c86770b3e126c503884b146e211c4f98e31065649ec1be8423036a06fc13d87370c764a7c5168ce30add191e3158407016656a4652442b880e2274059842b0c8e06dc64c46478cee06dc91e8c9c88570aac51582c31c3228ba203c0b3080e157c2b6863115f6202c3e99445119a191ca0c842b23c2163c3048a5691f702647ec48cda85e511245fc37d07060b644f848ad8ada127244ec0b3002921ee1c18cf88db3044c36c486d8ae2513a42cc9b922a10e8e1d18b24862700741894849855651fa41bc03127dd079e2e281e68ffb156c47d47b983f225da035c49100d51d26340941e8e670c6c8db470786864ce227dc3d909f51bde340894e8a9f19fc38344fd8a3a080a0b6c51d179502ce0598271004a10242a784fd057a0b0c0c1817d02da1ad22a7c27101de02b400e871489fb0ab438a44ad8c12299224ecbd522ad02cea4a80250c1202ca183c38b0ba908361db84ec8167083434c80251d4e56ac059420d8cfa19dc051820d151614740518307230e2bec405849d053a153a24eca79106e29ea183c0a3230e1274541831d0a9d083657d880b0fa619f40518699041a543c55187a6841b19f457d880b060e08343e984ad17023174618829c895b487c59187451669083657d880b25c61f4c1068c3116e60a74627420da43e083459943078cfa028c3998677060e2dc457d88110dfe2a9c256831d17722afc30d44ad96521d1459e430795f620248cc80a314e2080ca5784ad150e07bc6d342fd85fa0c1a19bc33709fa517234dc5690a26212234bc13311391a266228c9519c6343a342d01b29762d5232bc6610bbd181606d91be8b4f0ef445f8d2f1e450ac633386612a41079e15881e68b37147c70a459598d641d462c44a9865e510a111c95923220ef45dd40a38d32402c05141318d2a19b427882df0009028e34c81310556028c75a86690bbe0ea4307802513b104c6051813104e2111c2ef86611bb1078683f90a31ed6088ca104131814609cc161410791e65082082c27104d63ddc06382488147028c34c900a8147180c3078107292a27bc0f080a3284e50a4317865722c5028e34c81050bbe028c0f08107026212a4239853d229a1a2488e880f05c623ca254c699020a04c42ef80a303c2041ca4a85390d1244749bb8473095223cc2c982dd00ee1a2a254c9ef0b2a458c254862f0ad72d144e181bd16bd12a65138c95075b06f468b4131820e52540f089ef0d321a8440587a30cee18142548b6126ea0e046ac8113098a2db43178d3a820b0eb4083949503c21a640988397074e1a24092810526a211cc29e41318d3204c2254cc7f26ea41d45b6862d172d0eb6083949513de1a64027837d03c214e4678840f075a1a240898f87048e449435088092232202c3d185932212458c2548d511ef642e430c8a60875b1a64a4a8131a8ca518a051c60f03c2041ca4a89ef0146509ca14862f0ad6458a051c1e1020e525405185df0b7e0eb4a4a8685026215cca1043ad8cee27bc9e186971cb5028e0f08107292a0eb4051856b13de19dc72d837d14ea1aac350880b0f4627bc33785a70656336c83a8b05160638f453f43ada92a27bc9e18748814711cc05141e18c06183c08382ab075a0b0c091811b2b92525434c85df122a0784450873713de248c42c43ad820e0e7c02795c9292a0aac34c859b0d2616f499d85e90759166e083949513de0e7cae48afb102a1cc434d86f70b36147c5b046f78d362bec40a8731020e52544f795c90dee166e2cd91628def1a6c1cf837d2b922d8457d88110dee4e2a34dcafb10124464083949513de572434d87498d2e458a34dd5432a8a18dc3238e328d2f29d40db958e8b37178c323859a8d13041c342d4950d32518a323cbff12950786155865b122a0784065833d22a90eb61d694628b4f2a945508aa9031f144c83a40b38166041c0c742fd8c6218cc53c418f802a19dc17e802515f620248cc85a70c8e318c342818f065e0a9434883c91ffa33ac168857f024e080427a86670c011a1657d880b0fa61a14aaf86891666145c9714689864a3b2c1c589f28d0b1ab457d880b0fa600942478c0d2b2a487c80889bf06fa0b640dc8b3a8c8f169c33b92bd22ae252c3fe867722ae156457d880b0eb61f4c19788711ffa1504833897d27b23b2c1be92211ac5169e33b959d249a4af48ab42fda8ce127401286ab0ab24f0cacb922106fa303417e95428b374d7c4be44ad989a18d459e449d8cee2bec8ab880b060e4bdc3188a78831f318c3a2959482eb)))) (q (q (ReplayFast.packedGroup 6 0xc04070911d009e0a6a070c02506021a940f08b2f049a29ac07085f706621f72070c1e1049a29ac0708025165e09cc3ee8493028909ce9c4814582760512126c1e1171e0784012830110023de4a5c94df01c209cc3519285290212c48b38b250499051619c81450a122562126c509049a29f20f0c0e1004a2cbc0f0913716aa0eac1f18d530a6a537c95d813d0d6a1f1c09e818304e212c619c89dd0d990f8e70f81e1aa7607841f18535004a0b0c157843f82762c0a1f1c02506021a940f080e1165e009489283ab05fb537c59a41e1804a44747c3821b03c2354c29a810683c3009418086a5004a0c040708b2f03c244947c3821b17664474a5c82b70d461ad42ac914f0cda16cc258843f28f6390c17e83e3065a3a0c54b44b1887e51ec72182fd167628249258e831602162457b443f964a23ca0f0c27302a3376413840e182a203841618b37004a0abc09d833923220c0435281df828a5162070c1df02a21ad459794b9223a038489b86751c3e060c6a985350b264e841348dbb09fd03860ef872104364474a5c802506022cbc35280e11aa6164c9d081e081c31c8410d89d1223a009489284ff23220ce450a80e11ead077e01286b503be013c25b84b123220ce421f41df804a0c040ef829b8d4a29aa0efc151004a0c0435a8579100209ac94286a30bc5054659780250602077c0a891370d4a13020a8c29b03be2cbc012830102a2114c09d86a5004a013c58141518536077c01283392322013c18086a5087d05167f18151028a3c2a21fc841014b164c052429b83be2cbc14d9137087d0a6e0ef82b7165e009418089f713a212dc40087c50d4624e20efc02506021a94597829b226e2d5483b879305860abc0ef813b09fe387c6a988f28f270a6c83b8b55004a0c0489b8b2f29721e4c27f8b231aa623cc01281dd2996464483d44ff95962a3c5668e43025e13fc8274b239c3e0a6e14d8a6b05860abc09d86d3004a2c0a14dc02506021e4ca5c8b2f16460a6c6a98593274241fca1081eb24f90a6e88e9125295a0a6a5c0c9a9036e2ad2591c793100252b488e829b96460a6a5b8c5791e9d09a60ee826896ab44740ce80830586031481444538036114a4ffc9ff15812cee338867315d92cde0ce8270966b0ce436680f3177623644ac83bd022a14548124b2f804a18341804b2580ee05247809035275d2c8e0a981491e024ebc12b8ed2964338040fc8e1096071f1c65481b714752bf60e18ab495c3546c0dc81b7191d2b7e7e48edf07ba3f1a553c883002e100425d4aa3a11a11548494a8b8126226448988f111661fdc1958dc28fef1fdc4cf4a8789e63fac8e482ee8d2f46c402b81f50d2e23da541cdcf04d929ee64b8cef14f328a45b38a758526224a532c1f9101d281e91895731901196e155868f066a46c408d8a07101d09f632d82b0839f073c13e8e568a6314c48d543e395862ae41f18aba94931c9442683db1db5233e46780350f1e066408846978cce19842df8696919b160c46646978d2a233c34b8034948b07640f249e98d2a27a251bccfd0ad233ba088c2b302210e9e8678308872f0e5c1d388ce946301dc67e49c782363092371c693138d0d4630483508c9f0cac2c1892302ae193a19ac2ab0dc646c419a81f1101d28b65168aeb0aba2bfa516c55b27ad282633f868115f1127e338849e93ff2ae41c28ab48dc70aac4ff86e305823b44503d379239a38e417880d7027127fe155880f2362047408b80b926f127cea5e85a88dc73e1c19ac6e3293a0cd49bc46e385e20bbc371805e85cf135417349e9856650524ecceab0849275e5cf81b913a927269c186c2937336bc2b28d4c81a719c42b480d290f71f741d784bc90df1724a9c838b10f507960f2826a90b3055c623470393721c0a3fec67110dd140e2b3855b0a062922381c8590ffa1c0a4e3d2d501fe4de245fd251117d044624b811092c71a5415582bd03e246c45d989e512c6270e8e682f281770cf42fa80ba85eb38e417a49bf870a0e0c64c48ed8cca387a20cc8ed083126f63d3801493333f54a6e48bf9956156c65647a7804a11e407a88bf09ee1e9c2bc81211b7212ea3d3c8bf004a227405981e9247618c496b86090f4d22fe44e80b303d219dc9e988bf0c62384c1018d42917f227401280b303d219dc9e98afb10161f4c4c188be92fb40c482449778af63abc090948a929f0e6c6df451d8a3a145c62c494b8c662912491c1571ccd03d607a801491730e6c89382d881eb03d444ec4710049221618f8b3889fb22e42b39324895312a42ad8561139912a65c88567139503d600a80250c12172444280f51246101c90b802506ae0aec254894b09fa1474203889d040634e227ec4fd145d252e27e8be692472b7c28e820315b9227610494e3080a3ecc0bb900089532fa46a08745189503d6442889d1246101c0f4863125ae2bec40588090fa644642ea838301ea252c30481b90951252e597831b1bf9248e20381e90c6226e424e48cd8b0a292244ec885113922fe3048da109fa36b244ec0250c1218c420381e915f64b5c40491190952526463b84fd18dd12a652f89e914ae12a44ff48858cfa00523fac9832a461f42203c0b30146101c24295108adf050416944858ade028c20380b3249a12122b7c56f080e028c31695d08b4749dc8b1456f880e02cc051954719ae) (q (ReplayFast.packedGroup 6 0x92c3b5929b0f2e07cc2ee82670db6112c31c840d22d60594213922307ae41b41b382590836115c021819101c91e5e33085df088e09c23b5c1f904d5187e306883a869f498c8e043198c220092130c57902423d3a129cc83162e1e5c1298a6d0f322e9c0f5876a84a70d3c30f876f0e76094c6a68b170632337418d82930c6a026413082331b6d187e58b831919ba219c0de8ba70c3e36ba129c253069f23845d342538f2e07a458b831919ba0c6c43381eb0ede36cc3ad95c91ae6536c129834f127d238618c8cdd0c3e06f46d747978f2e1e6630f8daf0632070c66e4797962e0c6466e8ba710ce0a4c3b7873b220e36da3b5d00b1b65187e23f847908e614c630a800728c23ddc4708b208873465c35a4319990627f421c8a491ae636dc6d9860b183e0a94298875d105e1a0c19786c30d82187c18c854b1b4510e65248d731b6636dc31587970a621e643f68acf046209b404b861508e211e46a690f9137210e2298c5b70ce2182c60f82a50d0614c43b54a498c16307c1528da30cfa36bc012832f08ea4a5c536919b1b1d2726341832f23c51e5e641867d1b5e1e5c536860b183e11d46d147978cfa36bc5d3860b183e00946db8c831d9a0cbc26b8d730e5e466c41a8797139124ae49594429477156c364871b27b5182e17c8356869f055c6d141d785f252540eb86db069d14c62438da281c30cac070433585f61a3c0128a3b0c1614c419a4a3ba38600923f0c57f08a21f8250ec32d151d2856337860f15f62d8472746e78bba0eaa20bcd651a7a0e04688409d86ba10bc20b86e701390f0e06c8e1f09010846a1f8210842f1fe41e190e30bce422a03ec01f0066020403e8a15061e198432c840d22d6109c37090fd0836180411c85e706aa2eea03ece17042e08e4002845b01ae4bcc20d84730b3201f250ac00513bb009419c48598c1a34440038a2910b22772504c02500292776330829920d924e60128bc092371624422488f8d060b44a24919e90fb07e40514845908a341443e86371a0d21f64228025111e0c9c19c887d1236108c32d8d088feb18dc31587f4911f223c422887d1236196c30a488f923600946458acd108a34145ec8209065a229c844487d923600946458acd108a341443e8a65114e2f64104832d0672422243ecb5d10fa00946458acd108a34149af87710c1a1d34447487d804a21f248dc0251916029417d891b036e001c50e491b908a029417d861492330bec052488fa59a3422446c32f03dd1d7e197875e90fb322c1958c3a908b341c3038acd1a1221145ae867727b2180c6814845804a005457d88150e62202488c880b0fa6223443e8844911b07a40fc8d032436341a422c2ab0586211494d826a908b44741558693004a322c48d94f100be03fc61d8e9b01b2256c19586010472211243ec2ab057a00946458327236630ec93d81c3032e06dc68086cb1c3e2872420c62d258109de8a490aa80f3435484490d71e8e42ec01e827707ba089403c47c7a4862cb23c9c02506011926563832b15650a660b291c70bbd0a0604582810c91095e34a8ec480f703ac12b807b036e0a62383c36d131d17de68981c31921178e7608b5489ff459427644b1a9921c1c0dc8cce8927053c0a98ef08923137c09d43f7973606f45a843c586424bfa1cac2fb1bc10dee4de86930259015602d805504e10dde2bc93f71bb6124c5b4412d824204b44de85790b921a64a5194631b7a1a6409089bd2946518c0f482ab296a3abc09685c903e22dc40cd888306fa4fdc27b83770cda16cc1bd43778af2198499d8609000a0ebc8f394f30c0104b609686670cc219a46e58eaf023e37c41bb437ba25a1a821bbc5c90f863702096c5e10d3204b42398471078a0ddc1bd8eaf1b9624644de437b872a0dec1e583f686ef04b434c85e1078a11a4174837713790f162388dcb08ee01fc2348473085205ac20d83670922103489f86e105d2495421383f707ae09641ac84570986010c44683c48923001487e844723f504b6248848f0cd6198c2388cf708d20ba409684b11d5e220a258d31f1379118e6d18c0f04122c1a21fc527218510ce2af921287c719cc96c439f873e5222132c6710c6a1f4c39d86c71d9610cc13243d386361ae2198c1eb15390bf619c8004859b14b41664287a9ae4e243e2828685371a542ce42739dca1f1a12fc6130149093650a904c83c3411c47940e18526097a052c0250602181c01280a50cca118c19c8005081a08e41118426814b009418086a5014a03849d882bb1d5e0064040802b0436024c4398e1f1aa5038601283010d4a029401283010032020407080cb03c215c444785b083c3009418080a5003202040708801019e077e060848081c300a409d8019024a1a9458140a5814a2074070413d8af236f2070c02506021a9407080a5226e0aec7608e1f2576354c09e87c6828b3d5c84c8225218d029601283010d4a038415d82b51d8200941808b2f014a051440093890f8a1a8c497414588a610fa052c0e105763b040128145100212f48b6956709260f4c0b380a529c6292419c80f30d9902968c883390149051607082bb1d8200940a28d5305fa464419c8f57029a40620a2c0e105763b040128b2f224a0bf48c8833903be208c09e80c5256605147248a3a83bf464419c81de828b43cc73a887c81c3078440e81e1004a) (ReplayFast.packedGroup 6 0xf0e1e18ad887d315b431a869e878733bc5b38a29192e02641498dfb14f10ece30e8f4686930cac33b869908461a7440a887d0e62402c301847306920e44317886715c90e465ba863716e50d263168635036e274a198cb4306562d5a185c33118390ac61e4869109ea14643318667088909fe104800e842f0cf454542018d6a4cec42c83f307fa0ef485041e3817e24220c5c48703150716a9e85e720961e020d2c81b09d505be366868b0efe0f7488086bd220503de2fc92e8813b03dc04e82ab05f60af40f4816e813b2fc40d281c5013a03dc17f80f1914e003a050cec1166d027607b86071ad2078c6b380f116fa02840f4809c83c7183407b416f82de069630380f682df03dc309816f034a02746568aeb01ee33d4760807703c60bec00741e381ee473462c832b05f63d1a0b7c09d01ee080417d80f70c2603dc34786a70eae35a45758cf50a6a01dc0b789211ea105be3ab80bf09be134c1589132813b2fc490b81c501e22df40fc81f702de2bac6b3800f01ee33d404080770d4a027479941a5804a05be30980f781ee359c6b680b5137903de6b680f110fa2df205acd6d0c1632b40788b7d01ee316405a816922c603c45be86311a4a0c5436740f790fa359a03ac5bb0c6e01d2078c16915d603dc6b3863303d603c46b6849d063a3162078c0f1132e32b207bc0f113fa32b2078c0f101ee18cc6b3860f000e1b3a07bcd6d064205a48b140f195d60c840b4860d0c0e359c6b480df8b6a252a050ccad0cfe02846b68c5902d20c6c8ab81b70c6228fc13880a91a4902d618d8c5881434dfc6568bf10ce205a407b8a2118b1027e1908293065a468204ec4f715d64d9c67a86071ad246bc2da8bf104121a1c11587290e4e1f4c37885d107b63e4203dc5730aea101a03ac62f04660a943af4071805200bc48f405f9aea045453740418faa387c056403f88ba01ea01cc16f0139009e8af85988023027c30a400f801e1b4c794400f80e205340a995051ff6424407f8011001e137c24881390dc603641f783d4801f004403881532122017c849814d1ff654148468aa3014200e400789e5093612d48458fd10356422482c80ff057a07a41ad803d0112065c0738061210609e4a09922f0eee48a40138391077e0f0431884c3098e132c09d87fd058e0c2c03a400f8356035c0658aa32126065c07f80e700c239b40b582bd024200fc02084d509c21c1c0074041827614dc34782ee807f05ac84490590112167c84183490e1d003e0388fd12116422482c8aa3211a018473684c309aa138401f8faf2a6e003a01cc0a100e2054c848805f154600448498197029a3feca8280ff01ce0184736841b02721a5426184d5290600e47d7808f00a22454047908d1cda0af40ec91a3125e4204841908b1fa2010413a40399cda03fc09c948309aa1a5482c909301ce00e40b780b5012e416415e811d296a037c0c4802d012a15ec847809d0bb20ecc84540df9cda07644c7892f06f2422c04e908e816b01c44f29093096a1cdc2918fd1298d028603881532122017c5518011029a3feca8280e7034a02d47d780a102d6209a050d12b09aa208c07f80710072130c34a8091211a39b415e81d900ae4a1c49787c321163f44125877d0ff100461558010808348a43fc401180223ebc038814d1ff65414073841b0f76208c06b905902de416484482b920d60104a7e9080807f4224043806101be1fe2008c6690cbe01c40a9909100be424c0cb814d1ff6541407f80e700c200fc7368051014206ac0d29059055652e42488011015a0ae40818ddd096a148c9328fd102510046551908d098602248448051011e05ac00781e3006a0d6400883bf01bf48a491782792105004601f8e6d07b23f4422383c2801f4234044908104fe1c14a9386a90022003c91487350f0e0efc125879f1fa10286155841a813f177478f405f80be3ca204dc3f509ba134c89d403fa12a03c4794809b212200fc849805faa0a053426d94091ff500fe04d9091007e420c0788f2900c203bc7d780c508b2065c7269229080a017c7e880f101920314a8284df0fdd017e7949505029a3fec02f84c309be085c846409b81e2054c794407b87e21e2a01fc0f11e52112c1f4908d08ae420c13d80f11e5201840778faf010e037c1fc809b01424a7c374807b00b600e42ee84a12402092c04f803f08523fec25a86e680f7021c79480610e821d0c94f86e921063c7c03d906a8143065c84985ad2251026e04d81970326424c26d903681370fa48468457210609ec0788f2900c203bc7d7808701be03140608e6d253e1d04374874301360534a82841b00f63fec26a84e1026641ac0ec82b9125d026e1fc80f11e5203bc7d7803901be030478f85dd00b6128401892010142092c30a809b007e3fec23b852502d65192250c3af1e3610a44448ffa87d303c41f484a109be5412250c0f11e52112e0a9909088373ca4a82814d03a23fea0b4c639083622fc0b48a2d0c0e18342258b4f0942219c357d2eb243d05a6516816915f620543988639117e106c433844a8837106c31cc89d25bd106e96f841b02d22dec88486af117e112c18acafb0656202c3ad918d02aa0c547f7441b96f6106c225cde32b41106e88485590d6a22fc332832b1d36039419c82390c26178a072c6650cb20bec9bf8a87017d010e359861f0852))) (q (ReplayFast.packedGroup 6 0x31d40c7c60b0f4d05ee19283e882eb229c13f4125824a31d40a9c60f02a504960b98c7b024a07a46fe81532b5a027416b8174824b05cc63d8afb024a202a0bac471189505ce309815382e6054c0128c2d000e37f20b9c60d02a731d40ba817302a505d661f8025185a31d463d851f0d42202c0ba817b06fa0e0c6258999024237f20bdcc7b0cee38c463c41758a3e1e8c63a809d070a16520b9c025185a0bec0b994b51bf905ce17d8c3f155631d404e838500ee14540b981671e921d5c88e839482cf0bec34782ab009e02fc0b3417385f61a3c15590e11d4a059e59587e882c746643e84153937a31ec0a98613187d054e55583d9176e26f463d8025185a054c3038c7682c3400c403415380e631e2092c7d3243631e207cc30b165903369c79180816316dc3d740618852121202fc3012ad500ee1cd85770a4656b409080b91da242c46e6803b203900e60f495ac802f11cc307801700be028c0568061288a03344fe81f90072508c20d9311069205d201cc473015a017c051860f002e17640308039019a27f40fc878903fa0054a2283b701624924a1381252622228434288f7069206646f98a00819b00940fc95bc80c303e4056847300be028c2ee8039076e005c30186d30c1e00940fc878913de054c0308a15019a0244747874682a71aac33c40cd88e6183c00b805f014617640568025002a0aac0fc878903ea07f401c83b70162018406692490f1e04940b38df2819b11cc02f860f004a028c0fc80ad01f227bc50a80610cde00e433b86a1019a202c72d83bd2a0218bc5b540f981f202c427b85b10ab21acc239805f014602b4a7185d903d2005c306860f004a07e419e801513de23dc1e184fb066e0d248b140f9816213dc2d880ad00be028c307835503f227bc22540cd80be180c23991570c5a313c1a48ca2815b1834805406180be005c301860d08e6402c0308a2b1486033451e40618c1a402c239805f0072180c30780610e2e204c57d4061814607a403080ad0702287c51280cd88224c4a056c35b0cde019c4258677145e28644d58a350c6e121c28983bb23720e1c1ee85bb098a22a4264880b1022068c3ff872d0dfe03e47678207040a1b44075822e80c302b40308a2f031e2862056ca25031e295a030c62d0b7618dc0308a1f0a261a6c8dc88a910161fac312830313f10186208806080bf005c301860d0c1e11cc12993fd2016017c5378a391452291c52d81610702018642087f10e26018202fc60f0c1a402c2398603002e094c05680cd02a605cc0b18d750ce634841c08da5090e4ff402f8e0e82e700944d7416382c6183400b84730c1e180c12980ad019a054c6ba8d21070236942438c2127fa1ab4218805f094e1e843d591190e1a05ec2a59437130e0c9c1aa8cde82c71834239860f0c06005c12980ad019a054c6908d750702369424393fd00be129c3d087b30aaa055c642405f8c1a11cc3078603002e094c05680cd02a6402c02f41538c5a054c6b28af303662fe20a9c62d27fa054c20b838108222b642108be282a718b40a981e308c6303c2a78073004a348a0a9c62d0c6e16ec0b18b0710824e940a987f102e64ada066c0ad002e11cc30693fd0c06094c30780cd15e62b645838b190702078e08a8152819b02b430686030072005c369860f08e60094066415388224e047118840819b03340db8cde819b094c0668d23192e332c65a88410fda1e9428a896a819b0c8c9fe8253055603346b28cfd104a104421986950416276403b8de4819b18b431b867f0ce60f8c73d87010656356c42040ad8c1a183c2398025036e329a039c637157e52ac93340618c5a10d201cc0390c1e180c42f80170c1a1b4c058847308fe537c1fa88190bb2007c80580ad2752129442f93a9092a2ecc0308ff10cda1e4c274833a80c32ecca5982b5104e3ae494c803daa7e033201cc0170c061834369860f016211cc2e481e30b624b742ba820101461774a71825702a6039c01e851f00e643dc7eb91010072051c834882720a100f60a9808d00c20a3487b8fd72202440c866803d06ba10bc0cb87e10ef2004a146c517284e33cc2088ce084af3d847b18f5b1dc2147c28b842f19c108061008f611ec63d9c51185150f2908060a98a2300ee058a0a9c15321fd078e36983f3094903060129462802f080400b85df0cc2242200bc1fd25ba1b4c00b808f2752242200bc0170da6078c10085710dc9005e10080b10ae20bb4301860d0c1e030412885df122a046c00b4201816215c4301860f05da537c30686d308e61774051820104a505865378a5b082228e2066ca290a2a291a060c0cd0056086401680cf079e030400c807f0146266c4b388990b4e24c2058c0b1019e03043078473271a16ac35a860d0cc200140038299035e43f422b87888163183c01285ab08da11cc05881af087102c645d860d08da11fc23985ab0c1e001c301853101624e340b08257051a10e20b0c60302c24ea435a42578c1a11cc2d5860f000e22ec236859d08fe180c29880b10b5a4e3423b829b0da6095c87e86b484af0014147825709c6459a23bc47308da0ce421c44578872230496440e184660382225c5710ab2526ca1444238c5e458a20dc68522c50f0e805860f0786160450a43f5903245141fa4405a1b6435c1ef8f4687f319fc8d043f586ea177a1f7c5bf0bbd) (q (ReplayFast.packedGroup 6 0xaac4a281f1009e4ea415d80a9119d011e023919b008e0684a4a85230ff60aac24781af097236041c9880f03960724742811e83971a54082826b26760904002936505be3fb20e4c04305561a5424781e5228d06be02381a10ff61a5424786468343148c02182ab0d2a123c9e7848527324ad49fb86b307420e5c742905503c9011e15582c30556066c1558047228e06847428043092a21d42e2861483430aac0239147008612542e18614808f126c19481af0e6e0b1c261830907ae0b24023806303420d6413888a30f7e08f48ac80fb0df6185c0e481cb061e4a6c1a241a183421b14002845f241d068616480bf0d2a123c27a841322d6068470e41af9d0a010c1558695091e12d4278950706d211947ac83af023e5294135828b241e06bc233411f891e451c42d811f04850dae250836b26d1128605f91ef0009126e155819b02663a14021849505561a54407861505c647bc4ad9055000a45ac3004043855638041558043228e07e474291828087198435991f312764dbc359893b0cc247cc0218005010201161b380450d95010e02181f91c7501fe05f91c900fd07962e3881f03c9125629291ae890b0e4c9cc43978266125c12181110d2a51f47f64243848604cc34a839707da52a21cbc3ff04850ba65638289937606f45874243803600a4017824305d227dc1448397057654c2174c243106e1a5409994a905763b0415942438062090c08d8c1a8567125c15989e9017e17fa121c01b0102125c09982b300621a5417488af13d202fc820824285d3006c040849702660acc0188029005e1a5443a9177090a52a44af883708ca38241748491808617a2242c2fb002e48ca23fcfeb017d0e5e1cb85db0f1d11eea418dec87471e9ca8741dd83ba09aa084c10908f64e243e283a283f7357432883bc8213123c40384f1021207ea1d1c3a328a107ee24b8031003607ec6f5447b891e37ac278954909dd11de13580aa8833177471443a38036007ca42813684ab1c9426c884c83f7446c2eb887a83eb1acc12a840e80930c3c024808083e72ebc53983e107be426a0cfcd8b140e367a0b8c0f52a1905b65a992af0c62350a035c06b09ee1a640b881f302da067c9fa952510fa146c57a862f19a107ce0f9816d82da067e28f8479033d07ce315817109ee07cc9a981f515f6202c3e983e283eb07cc315806b22c6146c18f8b8683e750bc23c8473033e0e0c2cd417180d650940b88d550c56458ca1281711aaa16dc31589bd0d32442c0f4949528560c6cadd419f8a162112035c50b00d6147c23c884480d701ac9a98169033e13dc2858d770abe253c2c8419f8d32156c9aa406b80d6140c0cf85072a96497499a863703e501ae2d0806b03e907ce30488ea80d70e8c0b484f70d3201ac49b847723aa028c0f981fb083201b223bc06b1b2e05a435584f70b6e442c0f4903a80d70e8c2d081690ab213dc30f80a900d6142c93c9281108e36121d1ce030b4211dc1d181250eb6142c0b48d771b0a150426b934717fa2f5c65c43a38b4207d6381819f0a0e11c49d04037806e12a4350880b0fa64cd438181690d3213f4a7691d50f52028c307812303ea14ec1d140378cde1a8440580372af611dc19293110c5e43aa23bd3e5172100de46685850b0600dca7c8d7c850b246c68841c5850a071222bc1f90579112e3ab911d1bc11126247903288730bec3098525014910d617d86130a520292219cb1d1c4e2702218cb290f4e2cb2217c5011f850986757826088571a3415b836d1f06200498a4179864218cc39d817928f10d4615582f9004a52543498ed106a24de2210c6310fa615a41c586d923b5106e357935e882f07e49bf4415a3ce38da070c62f01c1100e2c18caa87eb14bc1f4936d119615c435389191826175c46243e98cba123c48c86a687c756b4ab58dbf02420ad420a43cf85f6196a1e1c6970b7a23da0aec52d02b9027e341809e80e3006c0384269a42e09a21dec56908550eee2bc8c9e873715749c0431380560c4a1cac1a702190e1e0268ba486bb024c439404b809611ea1a4c40306510c2e24a84488607198c6e4429b902e4d9a14cc51514250a461ec871c851f016c5bc427f8a46567a117d2970caa20a203ac31d00e908162888d5d07161cfa07ec025156a03f41958aa081fb09fc012822f01fa2a8410293b9103a095e19c828c840b009455a831b04ae078c13f8ac9040a07a45658e4b15ad0a3603e935684ff03f4102822f004a44dc76080bf04720bec19c4205804a2ad411780fd26fe287410291370672224488e8238840b095c0f18ac90c622b5c07e8025156a4dfc50e85e523c2081212bc60d01f908be0128b80840f18340f142058c0e2b5207ecad9040a2b240128ab515ae18b410380fd1351081e56b8ad9040e07a457d880b0fa6486c00381e2840f081456b8ad90146078c33b8e3106fa41dc7214205804a2bf42398ad0840318ac31041fd9a3228a40de8c9683c731044928927004a2b4c648832b0636078c68f866f0cee1a74a1a8ffd102a1d3422c81971bee1cc4239927b19d20a5c14886a90daa343430a946b0bc218b432141e38c0e0094648832b03c62f7c5698d1b28821b7c41a8e330c6e34720f1c02505f6181c32d8ec30bed06cea1d8c16834716ec45e41738f461ed40c54153a43e257455f4125824a30b40b98c7b02a6) (ReplayFast.packedGroup 6 0x3140e38089010e3e9c0f28fa8818b071c044808722a6043406280d9035206b47d1918d030a3e2c2c995090a56517c0a38ed4821b071c8119153011a021c7028fa32382043491c802f0cda1664043808d01163eec06d8465261e076c1da41e58d7a3e720efc08701163f047df86bd1f6d076e41582191f61072e47e832b11b5071e0e387bf103a05a405481db03961e840ef89351202237c4a3831b0ce61aec318860d12d9077e044808d1bae160c38d88330386235447c94e5090e188c45b41db81120234045890512d2049404e9235127d072e044808b24ae072c0ecc901127e237a0e5c7b3011202346eb41c78302071a0d7c575035e071e35a81c5811a021c04587bf038a37e40d28e04838b1efca5380a9258a1b6c124800501b6074a0d7c08d010e022c70f87bf23ca4b0a0d2d26d069d06360cc87be819b19f40c68997004a03344b281a512aa466c0dc8868834b06344cb8979011202346eb871b10661edc3d285830ab6121c28884a30226528c46894e511dd03360c6899712f202240468dd70f6e1d9c2c185050912033434081b909a22344434814105f252d441f8954831b265c4c6418385f212c20afc0a70c2a057c23c94b50961057e23c80a704a60d4c193874b1ff904d60148031128a3b42053c65b235e1a3c309844b017e151c155880f026a09f4053913713c9029e34791af0c26112c05f880f014e04d6155847b05ce270a053c80f2362015c8d7868f0c26112c05f85471d860cd4155866704fa1f0c07f813513ca1ad40c1880315060bd202fc0f50f4e1a6402f403b86360492013c1a500761e9c5eb80a700761e9c57d880b0fa606940af863304961724337840703d24b5c2ea837d004a528c17c82ab297e063401386e2831b565451a848b14bd029e01d87a7058e19dc0d2815f0c66092c2e480a7292a0094a5182f90f220aac0f494bf03fe0f643fd92d7225e1b8c00781c70a36293452f86510b724d142c281c50e31029e01d87a717ae069201dc1a50c66092c34c81af03962bec40587d303b215e42e4812128c607a40c685d5014e0df46df803b1cd107660d281af0af2092c2e48699024236f4a3141cb835e06941258699060208da0d7c6330cee092c4f7915726422bec404911902be18cc0d789b3134a072639985a123fd06be57d88150e62219c9f541a5835e1e9c12585c9292a528c17c81e9297e044c15581a502d218cc33b8afb22c644bc96b880b063a19443d18b7f09461b8c62e41a582d218cc12585c9137a1a540d79495004a528c3c881e9297e044c0ff81db034a4b5c18e851d0d424a9c40586510f46128c62e83c90c0106be0d283211042069418e8321153e06bc0d286a110161f4c125921f0c122cfa0d7c1690c661a640d7823b26b906be0b486330d42202c14e81a5064206bc7518c23101605a431990e9196506be07e90e91571069633b81690c66455a0afc63302be07ac192916302d613f20afc16b01ea0c94319824b0b9212740af85670556069401294a305f252fc88581690ab203d496b864b0d3a202c3e985d506fa488437188ea82bf03d41928633093a52540af41a5864a18cc24e815f95f6202c27e81792641018603081e902be18c40d781a5064a22b20d2c1af00c207a40af81a51366283c190829315f6099440541a580c207a43188565034906be0af8631035e273433b856513de455a0d7c63100c207a42b681a593de12720afc15f07ee273a0afc63508524c1c2d140dd866603720acc01708e601e60af804300f24c5c0ac800105fa242203cc119000201e20d0ca39194e06f46a24171805e00a400d803111b901e639b807882bf3ab40acc119000201e208fc0430049046609081190af2061a08cc1210086009400080430af24eec1808823031a03b419d4079951a03d493e40479b5206e4533404387f6148c000824b0e6e4e64a0e827f00860ae473b8119008e0c043dc88a7128a0f1c08f833900f205c4a29411fa40e530c27f4119a732473c021404785763b22021d22127321f341384001891e1a541558043008e00043fd8523004e0e4c08c86612236109400281590d2a4734817805b0d2a047a0acc05b0d2a057c08fc13306d60b7c5434119808e0aac0218001004e1a5424781d90a4635ac0af813300b60e4c8af939d026a24242cc40278a461a54247873724424e64359805703b2009c40f81a5298a0c2a013c523091e057c9ce8e0b026604d401340018086000424a861481f70e1c05f4001808e07dc07d8159000227a415d804680030aac00091470d2a047c0ac80fb02660bdc08c802929a2292a08cc1191be1056600082ab1cee415208fc48f055600047058695008e010c1d7811f02b212fa08fc48f0556000470580470d2a047c0acc11b1cee263a08fc0010d2a0aac2bc848f1c16010c68580fb008e076408f905522be077a08fc69502660444a6882f681f7000415585f5228d0006023848f0d66000476080bf023e03ec15d84be823f011c24786b31d8202fc08f82bb05ba53a425f411f8002198434a860081f7198434a80c902b202fc30082dd05c65692000c0010d66011c163848f09860edc1e583cd22d6529408f8737097e12e4907927309be1efc76092050592109c05f8413047a0b7422880fb27520c3c133836106ce03ac90a411f9cee123c02386b32606010c1d7916b0cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x9419e818d103254ec3eb81df0556014402e8069034e026c08081e5005e2292080c0251505026e22e81d900d2262c012833d00ba063440c82fb03ce00d4080946280d306340ec8051004a0cf440c87d70136041c15d806903ce373c9ad857b0aea4aea083c1112ab9026e0c6845d2a76077c083845d004a0cf40c6805d103254ec3eb81df22fa0aac04d89c70be6040a02ec18d08ba54ec0ef805d0d69041e155818081370b7c139405d804a06340ec82ab08ba01443eb881905ba0b7c0ed81852a76077c17d860300ba230454191610136123c08382bb04e5041e08390450521041e4798e5918a901761558185003a0b7c16e8025067a54ec17d823b00ba09c44e3853f03c215cc29e9367020d078613892bb080e12940f09045151108eea9d82bb04764aec252827284770bec784857318c9061608e818483b7006c45240518fae014422e953b03be0aac0ed88a483cb11142de81fe80a31174012833d103254ec3eb81df0556079411d8051057601a42228f7d08ed08ee17d80250fae079419e8111006a014ca3141e588ba54ec0ef801d1bb201020efc04529490766a9d845d01de076487e94a483b7125c01f41d983b220643eb82ab004a1f3ca7884e5007d07662fd8818831b07648be88190fae54ec05f818d004a0cf415982ab042617f42ff80351d6e4484a8a41d9a2fa20643eb953b017e0634012833d05660aac96a84e503b2263c15e41d9804a556a0c6c2ab1bda063417741cba42e07720e3c52f07d2232a0e2c1b9036e330a0d7d537071a09220d6c19b110506a617f860701e106961b883790c01063627285fe8303117404d8b8a82ff35c428a81e2823f005c67f40198086006423c93488033055c0218019023e164c9ff815d0f3a08f4484411f82ae418c728831f0ac205ac02181b9023e0be443689fb182e1224197918a823f24243cd40198c1e024406580cf1d5e23c4435897b063e055c2b080190086259c2ce85891dba1ef4397887111a6418c17c81b7122500664ca88990032024c0158091116607fc0f587f720ad043e33982ea821b0c5c12940cd8642037a062c1730f9216a2046c60904a5022e012860901be094a044c11f00f1021e5188af2810b18bc8bf400d86fa0982001c087000602140018e03001a0224045875b021d021e00680871322005c4c481bd015a218a043c003245a000c04383b5011a192c329869d10161d6c301800d0116443c471408d8006021c1da808d0116189c31786031156380c0628089011a1ed44b689751bae2534484897e810f02340458628801b003457d8002801b00344fe880b0eb6000c04387a71192033447140878112021c04582f92946075c7da88a320b50336044808b150903160e2818c801b003400b89070006242c042cafb181637fa006c905000602240468afb10161ed4042400382fe000c08680cd036e2412001c10d01120234045800d0fe61fc4397871b034a005c062856112ea000c19186451ca618b4239893c8007000c0c680cd121223e2062c0cd0112022c0ec400d801a060406281a5811202344b9856112ea37142a989510f962582062c08d011603120c0c00d011a022c38d80170302031631480c48303000c0c680cd121625cc4c883230ac219c43648631224a2502086c00302fe215c086800310a60634044808d12ea2424428417f8006022404681b910a6375c086c7bd0e5e04320bec6711635043e49f88e8821b000c0668089011620f449f8842801b03344888003036e21a2001c003011a022408687390f6625e4087800312f2043439c87b3011a02244ba89551c5e0032086c003021a22c400680cd1222021c00b89931fb2225a086c00311de04343b0871b12f2003400180cd011202344ba895502b2043e6e28964821b03344888089011624fa006c003131a03340e18910800703340d7800305f6000c0068089011a021c7e5817f20c1000e00680030112023404382fd0672043408788b5065a41940c08fce821f000c006810d067202240468087065641947e7817d202e0224045893f0ec21c6c046810f118e375c461410f8112022c49f875d0ea20cac34182a50add0436044808d1136235448288b7063a21c43b0871b010b375c480400d80060224087857f001a043444d88d5116e0c74438929329c90036006810f1c561a3c3df80850112021c9c3811705f60aac9bf8f9b1d5622548d1400d821e38ac006410d8386022c044810f0afe0434092410f810e022c0d681a5021e3a347df818183021ad2086c10d28ed043e08780c482ff05f49c3410f835a043c0be817f03964e1c0e3417f835a043c0be81a501164e1c19c90051046050481f410f835a06940bf868d0bc2021c04581a91f6e0ce40d3810f1f6a3bfc2778df50a56217a0d4c1cb0352071a0e5c32d2555071e45b832b116906a6043808b05f63ed20bfc1a902fe022404585850cfe236c74588fc8353178423081a5035a06a4043808b1f72179c7d681c723523eda0e3c0870116072c266912b1f1d06960d281ad80060034122824701b6497a0d4c45b088203bc3098480801b5334001800c82ff02240458905024a3a2c086c67f018b181c1da4003838e031404680871f4639747c98e050d6a05fc0a08002818b04340e394cd010e022c6fc80c506720e547f7868f13b103160e380c503bd04369318dcf034a) (q (ReplayFast.packedGroup 6 0xb7c4be40298016002427383f307ae00a41ed840e80531acc331801f003a0bec0058009004a0f5c2d68413005214e425f82bb024200bc016c473080d00a61f9841308aa019c32c86632836492427a91c109420b7c171823d0dc24bcc11c825908520d94905401f803a0bec0058025003e198c359802d0a7614f41728001097e0aec014402d8016007417d801f0d660a6ca9d840e803f007417d80250016007c01682bb009e016c02c8a8d29ba1a840b488091026446438f805d13e602740348b210c06060c53080370d7d01a60128a8d0d42204c38f89f310161e8c93e838528d901760278025003a0bec00f802d151a0024155807100ba185401593c903e207dc73b803480bb007c0048071003a009400582fb005a0aec02d8ec1250e032c067833d0b3205ba02dc06d1bd64d9a02cc01f0012002c00e802d1d820094401804f29c60aeca1080590c0638e40f988611dc63d8c7b68d2b1df1016600e802d05f600940278a8d0d42202c3e981e924fa486c530404f803e007417d800b1b7e4d9c004802d1d8225f4a6282df02dd00b600f801d05f6002c012802d26ce013c2f1946300b244dc00386b501a21f348ba8f5d04e2472a02cc01f0012007402785e305f60094a31811305562c9c02e8071005a4d9c0b480a30c2a1ad402c87cd0af6120c138805a809f007417d804e80bb007417d804f000e164c004800b003a0bec00f802d26ce54ec027802528c6045c1558b270c2a1a4c02c86670c020b740b7405b8d42202c3d184a3109e570c98840598d260aac336885b0bea0d72027c025151a00a40a88406805b007417d800b004a41dc5468801080d007e00e82fb00160aac012853b0a7a0b940009147003e00a654680a30059007e012853b0a7a0b942ec802c803b007405f800b001246c400f8adf0f9a1ad200fc00b003a002405f89e1094a46c400f81210016002400e89e10a7a00863068607014d007e0058009003a278427b80bf101e009400f9421005229942198bd104b60a4c12e860d146614ec9888021078500a600f91b10016002400e89e1017e0aac35a84b31d1e14d429e95130c0e258a00fc00b001200744f080bf09490076760880e8037005c30a400b803a180c00e8693009e002c00482ab004a006c00f80bf1bc2016407f8f83095e19b405d885a803f0024005801d00360aac34982e300520db400f82ab0012002c00e801b0d260b8c0148b8f0585007e60d82c280371a4c00d82e300521a4c155836d003d006e02d8693009e0aac05f836d083204d498f801b006900beab681b72ae90076012801d0bba18340174051a79a0b0a00fc05b01ed007630a82fb02ce151c32d400b804a002c17d801d003e1854017c0a3002e001c546401f803a002c17d800905560094349801f28c60144a7882130c063a14017827108860012017c36d005d014617d802528c61a4c15582dd004a0cf430186010cc217141b7802f90ea3e0a00fc01f003a014408b82ab1b820164349804f005e180c7c1402f8556198c1d3802f29e10146027802500a2180c4e8405180b21a4c155811b095e00bc17b833d074e216a017c6930556084c2a285f511fe03a4336402d951a00ae219802724f9007e873801d80160bec00e86930541007600582fb0542016c02782ab0bba007422983ab0fd20a3c22393a8803b1774004801f03e2007448e843d2711007e02d80b903fe1714300401d8016177400d82bb009e0aac01281f1003a4e2449786b3000a4ea445287cf030e4aca00ec2ab035a002400e82dd003e00a63308600803f0bec00080690fb9007617d80010fba14ec00291248037016c0158e7703fd002e155802500361a4c96a82f1067a0af41098693009e02fc155800b08320aac809813480370aac00d82f10d1e0a84a81401b809e0aac00d86150542005c16092332091006e155868f05e647349bf4009805e007400f804f06d245f4155802500a2002400d833d125e3b9c01a401b803e0da401282ab22fa0074017801b0052017200dc00906d2013c028917d055600945ce805b005900261b4917d0556009400d800901b61814a9a82f680370da48be82ab004a006c014c0db0c0a0f349cb401b86d2013c0289469003600a415583d10b7a114c00081e5200501468be82ab004a02fc20a82f70c0a077a017c01f06d245f41558025005e0144099810b00121074336860500090146027836922fa026c272913309be0daa017c01f005e17cca08402f803e007409985970cc20da48be82ab004a033c028915e803b007c1b4801d0b8a206200ec02f009e0da48be82ab003a026c27284df06d619b204dc00901b204e200ec02f005600741b4917d0556009404d80c926e20ec444a880f05f614e4a85916b092103260178369095612d48b5866d062600149d488a50f9e08443f1409b803a0da48be82ab2092300c13982fb0cda0aec2578721000e0ec2034d1250a750146497802d80b24dfca31401f80a200c41ba801f055600b4019837100d200143c7837310b60f5406c81390192020c40d868f0c2a005c2ef853b00da25f2034c05106ea0dcc00f8031005a00cc1558025010201a403f878f10b618141ea406986e200cc15582e105be206c16486db01d20aec0a0829e80bb0f44a52805c80a3063422e87d7103254ec0ef805100bb0aac8b084e50bf653c2028c1d908ba) (ReplayFast.packedGroup 6 0x1824005402f87320fba016c60f0015004e0f581e90ce22c7c0128bc100261994151934d175a0c6c35a855904d608c4188872f02561ac2009c025178207ac58f81e9269a2eb418d81dd03d20b0c88e8981004a2f0433f91a10c6e2f82001c003002500a600182348047000c368402180061be200fc003253d007600191dc8037000c904400b804a002400582fb003e21140109117101620243e99119003621f40f186150d26007401181e924361a22011c0a110fa078c035807b0d6a103c29c812d0059007600582fb0042006c43e86150012078c00f802500d6211433d82ab003a18ac9e981e90586044c01193110dba21e41bd91a68047006c00582fb004221f4004802503c618543498169025a2b8200ecc950386345a00dc0090016009401082fb003600a400e81e28037002c17d801b003e0094010806b0012005c0f186ed004600bc9b1801f004a0084035800901fa3a8c0f5803d192900be1bd91370a7207d2011c0090dda078c01280d5003e2114010911710161f4c03580fd00460dec0178ea300b63b2a011c02100160bec01b84068043007c004800b05f634840128c97268621140128c97188e0c6c00b8d11050a078c2448671226a11cc677401f8012002c17d802303c6015c01082bb003e34840e18d171d5a013a00fc057004207a4004802303c6486c37a85b70c56002c15d867105f603f4012910b003e311c00083d3036e28dc6f88a2880af002401181e300160bec07e8025192e325457d86770c56202c9ec8e310fa61fac5a280011912030c643820110f2536c502402180160bec011800903c600846908c4503860cac68b8ffd0afe0bb4027c47319f60b5c676402180160bec011800903c603f431585b700ae0a4c0108c471662442c00080a104d608841138c3925360b5c28b8f33186e11cc027402180160bec011800903c603f401281b70386008400f8a291a320004050890f1c3e0eac06883d68043000c00481b5063603f402b82970526009401181e30b6e18ac01085e1286a442c33b91630c763ba4718855906fa0164172848f0972148457040598012078c315816908e61604017953b04d6387c94d830e80af002400582fb0556015c0db927b188e27c46e082c31872044c3848c3c80af009400582fb0012008c0f185b70c5603f43b787710fa61fac3a685cd15f60df400f800119fa03442e9826f1451008e30180218012002c17d80250c2a006c00ec00715c1002e15582bd0016015c8d8400b804607540048021004a016430a82191c8e006c00381f9018e07f40558afb102a1cc42b5800b003a3f3202cc0090046075402e8feb017e016415586930bea19b44418499004a01a4011821526ca1a4c1558feb017e3aac00481d500ba17d4336888303d2016401086db1c8a0afc532811303c601b41428dd51a4101b6422867b00d64f4c67d92911a1d01a634982ab00463fac05f800903aa01742fa866d11061a4c15582f100463fac05f8419042a17ec2f080590042002401282bf022601c405f8e5d035e01a40364071992e32347f09291191101b66238c3d18720cdc94840699e760cac856905f21ba435c86a819101ce0a0202ec0250126025419e88d711ea0cac4d1892c80b3008400482ab004a1a5402e82bd296a03ec20c80690126023c04a88d711ea24c402c89171d024bb418d86770a2e21dc4998e5a80d3008c155805d057a0754012869501f646c408b811d00421e3c94385f50c29017634a8023004246c402e8a650002203c30a81f71fd617d405f810280bb46c401180090556016402e880f00ae07548e6807f03c9017600480592362008c1558ded0266447405f82bd00ae4a1c05c405981fa00940488093067a235c47a889f05260162011c2ab057e008c01282ab00ba1a54177833d13d2008488e80bf2a2a52444e38123122a1852011c0250556017434a82ef067a0bcc4f4802300420af48d8811d01f64a1c30a87c312a61394944405d80ba01a48d8405d8556008402e801b0d260bbc011800901fa009430287cf010602fc78f83031c1211cc01b405da3620174034c02105561b8c9ee405d80120094570402380420aac01282bf14ca203c02b861503e21a4c96a82ef01fe0cf403f81ab006a256c9e4802280b74bd467d4059a0ba429c18690ba809f14ec000853c807b002407e8afb2216202c2db8b6502f2289a01bc00903c619c4376802510fe07a407e8037093a29ea01bc0090b1d00be5ac926916b500a60138b5f03862d1200fc24f192e34845b380e1188d00769ca8637075a289a005c00901fa00946218c9310ce2d8a004c01f001216bc01486b48013007417d80251072007400582fb003e00a4017803700123d7401e814f1de500f615d8f211c3e005c48484071ef20e3c0bf827103d60a42004c037005e002c014801f003a0bec00482bb1c3e24242038f79010e09c403b85151a6e3f4a004c01d05f60094a31801f0016559c01b802f001200a400e82fb08da1ad413b857529c6013c01e8943104e0952027c00b201900de239801e805f007c239801d00160bec00f8009005200bc01b95670182005c35a8e430aea538c03b8f631dc23bd40bb803c805f00a400f801d05f600bc01bc2bb08e6005c35a890900f60342017c3db07ba007c00e82fb018211cc00e800b001200a400f846d04ee3db47b586bd0d9a))) (q (ReplayFast.packedGroup 6 0x39a07ed3ad14ad03ee0db8cc481ef039c43e80d901ea302463680c7004a03ec3b194e101ee458c92688b90ea903ee7548c0881ef18646ce40e790fa092c33b80d901ce03d46048c6d14aa2c041d28d93018e0a941978745004a3a646bc80431abe143c71091151c0e22a440588090b0e1d6c8cc94e105a2186414a40e781ce0d0c0e280e98386294a073c60b141a06e466140e18be217bc35e938481b70c5c6cd40d981c21f04073831f155230ac06c8c73066a06a43038c5f17690366073831f01c231b43e08c2b01b603d4a4a80d918e1039e3e080e1141a29540738a5b01ea2beca4a880b03d21f4c90d8a5881cf26c407083350352181c4f1820914ad03863e080e110fa039c18f8a0d0632296a073cc2b063231ca070c0db110a272a06dc31d064a27e206ccafb10161f4c0f4921b18da21f459c40d5863a108a068c0cb019f01b40678c090c1633140e184791b25033e75486091bdd0336238806c819719dc34e880b0fa626f490d80cb019a07a4a4a80cf01a228340e1847314a503464de86770d3a202c3e9921b03d2525431587eb00da0804ad693a30636458c2398168819f26f433b869d10161f4c90d81e9292a0334718862b00da101cad680d10716033c64e40d1807a033e18d943522c618dc3048bee819b26f433b869d10161f4c90d81e905561e8c03680cd080e56b41618113189207ec62b40cd937a19dc34e880b0fa6486c0f494950b6e1fac066820116724e8c4738aa8819b27e4065c6770d3a202c3e9921b03d201b40b58471080d018603095be819329c47b7863316d9031e1638014818b03ac0cb801c8187067c53440c19c3e4bcc1fe40bb804a017456340b988562462055cf8509f1029e1c5849e8147514c19c927080ff144403f409b88f2334c04d81b9142d026e4898121013614b40ae82cd06ed026e8cd8cc10d0256b409085791226334c2c2809b194e159405181f103ee2a9c282818702aa332c2c993c5028e46f2051c09b2b5a04842bc860f1b79026e669919b198204842bc860f19b219c44bb89a116ae332c3198a3a80f7004c0058a9500ee514c19c8f4680d3436c2028f4707c2451486a401380d2181c03d80250026324c0db8a24812b07ac53a408f8cc60d0417e407b8016009403d8e1f23220ce42f1823880ff160c062407b80f6004c0128c9303863452024c6710c660f12009c0250092002c04a87df01fa01fc55f801313b60c8c5e0407f8092023a009c0690c1a078c04a882d01fa1f7c005807f0c6e4a3455f8e33064e004a04ac04910f201a430681e30ce2012403f86c70c56023e51381b7192901260058069012a2f6c024857f0b0616245ee940510890126034808f0092183453b81e2812b012431b8069011e03f430685ed03c5012603485e1011e03f430681e30b6a072c5f08d0f0412012470f9137103a345c676820519f5024e3188e7a811f01a430680fd00fe078c04780cd00162c7c0398b64811f009404781e3168a01fc07e80d501bd023e306806880ff156403f808f004a002c58f919101230ce435a866504723a6c040408f858e156401286b52322021e19c808389ce08e203fc07f01fa01a430681e30106106c005934c8107002c49c407f81fa01a4103921f04521f448cc888d004a308a03dc60700d101c60f580e080db0094005801480d3002c504806d00d22d9a036cd11004a002c07e8c9717c604a49be80170b063462034c011001604a202ec017015a0a2202dc583024900460fc860f0c1a27f40088e850a86002c18084568023183c005860d13fa0c0400b86030c1e017402d834900210176401821c8023183c30680070c1e1834301805b0022028c00b860d13fa0ba202dc60d13fa18f202bc05b00ba36240fc887d04a64fc402b8cbd082e30041968af900d2246454a833905a901a602e8d8900b621f4308825280bb01743158d8c80bb015c65e867100d2002c02c805d04a6319c404874d0636446434f81c908f2360a034c67100ae32f46008683065a0054129806d105a01a46c18d7b23c60c6c633406980ae32f4600832d00d20ce430989191d4101b602b801504a632f4600832d00b6261c3a5806d149a387c47683391d36184c040823880db30046bd867128b6319a034c057197a387c4848a4d0ba6355a02ecafb00b2094a02dc05b171a015c65e805915f23004107876f0fa62e3402e8d8929da363202dc253171a4a3c02d405d971a1834129801700b6521c6c1405b95f2015c65e886718cd015e4cb825300ae36243d38afb10161f4ca4a81e92436363202bc057002e360a02bc05713fa362202bc25300ae355c28789bd2946044c9488d7a80af26f42e482f902bd00f602b809d0806016c65a803d2a3a497202dc057013a100c01e8cb1157201645e28209184e2364152888e80b3184c0054057802e32bc02b8cb508f2013a02bcab900ae005c657803d1962184c644807700b214a434680a100162f14104805b243a07a402e885f10320bf40198369224a086c4df8f2c80bb002cac18849058640cc60d866303e61ad43e6826880b718ac65940599572184c00b803d19620f3c05281751789015e00b8b49195e00f46588ab9243e1f448cc805700162f144468c2680af005c02b86131969015e6578b490c6600f465891391571013e00589bc807b181c01e8603195d00f665a89bd006f) (q (ReplayFast.packedGroup 6 0x15a02acabb04121784163804904be03c2027c059178d01266608699009e2bec40580551976012401e942b25c6326c61480070aba0a740b98b4a809301540248cba80ab02b40274049809e01b4ad681e915f6202c3e98048809f01b45058471080e326c57d880b0fa61d340f4866f02f62d2c43e8cbb0093486c65f4039824a539460840318cd606b200ec0eb003900a6101800680134b4479b4007800e18340148009198a2af402a803900620df4024403180fa00240148bc9009e004c55e8055007232dc0978509006215e49de8b4d0142207409f82c880ab013c00980770052002401e83850a2a0f9c3c287d301c63322024c0090052013c00980070062246455e8a95067e01dc8ef803c8073001c2a680308053013c012400980aa001c306807d00120d0c003803118120cb4014824b0092070c01c40298012366c580807d18120d0c5c993a705261db46364009801200a45da807d80b2001a039c18921f609b2027c613000d0026003804f00520f6400480730386301a039c3d90012001c1958343009200c2014c031000e00a41a182c7065a01240e18afe805300a4018832d058e01f42f082090396003c0398e1f0ee639ba039c029058e00c403e85e10396001c03982090106358c2a6881d0b261bac73c4083800e01f40148209058e178401881cb065a17241a186130026024433a80a1070a01dc796407d80aa001c19682c7068600c402481c31b2901262ba804880ab181c003404f8c26004a014c0290ab2001c19682c70686012635a83390c26020a014c1c3000e0cb434186710062013c19086330092492c980869f1cf62bfc44081bf036a15fc13d87a508b215d423984790b6200a456e80130a5e4dec574404f94fe2e5c003860700e62e5201ccb910022364a003c0550116005401c800701960152003c039009e0154018808f01aa01f400b8007073e05a203ec04f0496015403e8afa811f00c48058c6c809f013c01c805510fa032c02a80d118d9013e59c808b169a00e402a8afb10124464018831b286a47fc31b8b95011e1694399823f009d023e02a80391722005c06840398072015457d88150e62022c6648c71172e219c582407d902a1cc404580c68073023c6ce803908e2002a01cc0b900aa00c41bd8afb10161f4c01c8d3b1b42555403e4039819200c405c811900aa2bec404911910161f4c01c8c7122de35f201cc05500620dec69a8d950c62555496b80390025032605c805500620dec0458cc7193a003494a40b998e2023c02a803101720c6c18a800b0c1211e418d805502d2217406486310fb503260e18d348173022c66440a580ce17ba045c055031e022c0568030811f21f402a408b98da033c02a4087870601f623c801280ab01f40188055010e4cc49fe8121046e38bc1bb852d0119021e02a8b9918e60c740438d9f160e023c149808b1995023e02a8b9918e60c740438d9f160e07ac03e8d3d0c6219c485a8da4811b002c052405581722c1c046802500a90236047808c8173023c01b8252811f31cc583807d1a7a021c6cf863112f600c404781e903e2260c3e891192332223460782ab001602e408c8bd7035a56c46bf8ccb22de366205ccb0718e601f469e80871b3e18c404781e913061f448cc888d181e1bd433893fd07a6182c665408f960e01f469e80871b3e18c43388031011e1f4437a9199111a303c15594951b82332c9fe83d2811f021c6cf85b500fa34f4018910524d6004cad68d64810f402c018407d806201f48058d9e80fb01f46398087181e0cbc0188da5011e2e6403a810c811f15ec35a80a904e247dc0b28238810f1724018857b0d6a23940438b99015247dc238846929820014a5281a50c29021e018857b00fa369435a8c730466075c17c8e7e80fb11cc6cc81c3199501a61c28012809f1aac1ce93228063013c3098030809f013c0348d990372296a034c4790063013c005802500622c1c02ac79300f500d6338863102fa44f4741915d0dbe194c60a4031804a032401880fb14a900c60188025002600d4506803d0532332201ac00b006a06dc4f14035806200940058013065a06dc51e80350ab2021c35a403581b227ac52c4031804a002c064803108720294351808f006a002c052873701723ab2018c60700620094005801301922a5402a81c70a5e11cc3e293df0672086c0348f1f25a101560128035838a00940748a0c806300940188903036e2152018c00b019200d40f8803110ea01f490680c9006a00c415d8ec10016151ca5c90488063032401a805503ee07c44418ec1006212ec25e86b301b61a8c14340dba5720afa018c00b0872149446e803102760cea02ac1f703e2220c02a94470fba10e415f4055801621d403e8800806b00d415e866510020af41568105058900d68018025001610e405286a307d2201c047880100aa00d4535405582460adc4ab8a45103645a201ad0030f8a0da402a803481930044027860d17322c1c3078013001600946078ccb041e0a4c3b8872b0c06118c03b822c818f2c046368b9310ce3312027c0c7001611c402740c781ea03240738c0918da031c3a280da81cf183c03640c981ea039c3378aa914fe2a4c58082a5002e13f472a8b04809f032420381e901ee1c0c00b924d25ae013c30480fc81ef032406c9162819301b4073860f0191039e07b800b08f2) (ReplayFast.packedGroup 6 0x11e00689ec80730034579402b801a291a014c00d005627f4041802914de001440e8d75226e353c1c5804b1b62001c3058c2100aa14444954029801a009401484791b6100a60068c85000e11d4014402b93fa003458c8c851752020c18b8253243e1f448cc888d0053182c61040278aca14440534015963200360738015004e03040068046804f03040068015004e297457d880b0cde049418f95011a7e00ac036800d0c163334a1a8637005100ae2388a08804f06e457d88110dfe0054013800d005628244f38abf095900ae00a800d0c16070c508401581820052014c6091b4d005603684710052005401580b315f6202c3da87a3001a070cad68f9700be001a014c0150056049448780292b5a05a2014c00d0cee02cc0b6922b19990056015800d004e00543058039024a333418d831502da00a499393108073009c01580150c16001c57d880b0f6a1e8c0f881f7005200e40e1805f8ab6003401e8cd70316462465040399d5e09842bc812107fe3fda014c00d09ee01ac8ce950e802b005405a83a3002a001c753800d0d42202488c9199005252bc6088125007233ac0f7857f263a049c6d381f103ee0ac2015c06d0056017c00a806d001a009c03095ad0155018602f801500da00340138061015705a4a8791630d42186c40886ff0c12003434c80ab063a10c43a28ba081572ee455f8c7c80c33b442bc812108e202ba02fc06d00be15e4ad6812108e236f202fc05f15f6202c006866f02d21b1c3058d6080bf01b4015c4712579009e073802b00be00344da81b9004d017e036800d155a009c8cd8af7038617ac5608bd7152d00ae00680e715da009c2878028804f0304036800d0c1e2c22006c18f15f6202c3e980cd001a101c0f4921b0e9a001c030866f2b7201ba006c00d03d2017a006c06115f600ac013880b0fa618c400685d480bf017c494802a80bf00ac055805f141102ae03086310056033401385c915f6000440587d300da0aac05b840703d2173c4c185b3017a46c40af869301561b8a05ec02b00c218c457d880b0fa601b405b860b019a101c0f485d506fa0b642e785b313060aac9ea86b30cda1a4c25840b78af256b49ea94b4815711fc336406180c200ac0668027015604641bd80b51936328c57d88092232329400385890d7d02d6002881c815703d4066840703d22bec40587d3243601843058ca480c30d0c57d88092232202c3e980cd0056172434c802700f203040308d311a8645bc628406181c6486c1be81e904c2101a015c9bd15f6202c3e9806103d200ac05b806d2436182c0668ca508f22432015c06d0c161a6401e847900550186036860b05560b0c23c8113000e1a6457d880b0f461f4c3a680cd0cde018431881fb28d600f405a8347247d018657d880b0f461a6491d84c5007a00ae0e180b4804f009c01587a70b9201b40308b4101562e0c5eb847113a64af4a4c8b74815700ac3d394a3022619dc064406180561e9c57d880b0fa6486c0f49494805700ac036847100da02ac70180610b9219bc95e80bd0d8d009e0608026815703341bd80c30156001a061c5c90186009a055c5c9257a2bec3a680610cde02ac03780cb16660e44a1a40cf8af237040908dbc81971724036801515f60aac40587d3011600f42108ab7168e53b465240c380da022e757808a805703042e4802a81572014a358b6e80c30184ae180ab15f6202c15586770fa6030c161811301931d6400340c383d2486c61940ab81565592030c5c900da11c406180612b5a048409e40c38cee01b4296806d0d5a1a7440587d307c627ba060c47900d902f623c8168816f18c418340ab858e26f2045c52d014101161f884ec80370e040094005800a09c40ce808a800b00143598355033a4502002c0bf0686011411c8005081a109c033824b06ce09e492a80ab03a64e3422680bd003502ae35980a9277d012e055819d0096222a055c5750d6a022e1ab804506a9020e0458007162a020c66c8025190202ac5348561063e055c06085270c163074341832f054a3f7c3ae87610ea21c2c44682d3016e094c0938d71079213b42bf896e818302ac53481b91b5502ae0418cd901560304abc40ab81063364012808b2336030c17c8c1d0cfa3204152832f000e35c40558daa8187020c1ab8cd8815739cc0a08de91c7d022e640808319b22bc40458c1d29460be43c880c914d2030c5eb80ab0b950326003816b02ae339483193ff281213cc81681471e31022e64082a5065e362c9ac80068107022c0db8a690686020a063c0330625020e0418c80818719f466c40c1804a15fc21f8af08173156c2c191e30d7619343d9911e814304846df903b27ee0ddc260958b1d2d024624385630859020e0038575010605542398d29018206740c440839b6a336418d809108e6020c6a5811f1a52157c32240918d063074047c4790015020e041855f265a11cc6a5408399b2020c045c1c31b55020e23c8083138a08c466c832b0636022c6c580c32506387c13680ed0415020e4e282311b6a1aac9568fef1292030c041808b938a001c0ac952904623364195800b183a0ce413680ed0472387c8928a69023e516a041cdb519b20cac18d81590a4e35c4a9484870aba11bc6a5811f1f3207042ba8a6880fb02a40908eb080ab30841978c84809f0b5400440498092013c02480550c0e)))) (q (q (ReplayFast.packedGroup 6 0x10c01f8001004a054419c8301285a2a547a38077020e06dc02f404d9e8e3cdc0a681d1201d00be021803f005e00043c9804d0da60cea026c02f1bce3ab4021803f00024aec3c98171026d00be0268051008600fc000802f223a00940d1402f805e010c01f8251004a03ac43a40b980860092028c001008600fc3c982bd00a20004731951880a338440008e6300a2123c25c86572306520a028c001096e014402685df07de17047318874809b010c01f804c80a3010c259914d096e177c25982bb152a4122026c2bb004a01ec05d40438c1e182401f80430a4646740b2803f0a46467406e800d030216d4238804302be0144741803f0a464674021837d0e6e01340f5817a809b0134083408981ba1eba028c03f0a46467406e800d030216d4238804302be1b5a026c1b901a900fe3098525132e0004303868d009a112442f82fd091e151c15b881b007d01360288607009901469dd86b30a4a37ac306868d0002123c02183ed279a0582026c525200e37ac306868d0212000601686950002123c1558051024602e40269495001a0004005919b091e1a540288123017205bc24780010d2a0aac028800b0246046c0268523017211c40af818901120f249ce895b271a04c44074089830219c48cd80dd0d3e1d94044922106fa4042026c7c30576013405f40b981ca1f0c9bf40518d2a000424782ab00164f3c9cc86b300a101be003857b0aea15e40bb806f017200f4086812d0ce602462888090817305dc2ba80070af215ec03781c3021602743398487017101be0bb8575000e15e42bd858302160274056806f001905de2ba803b02ee070c0974177834e15ec18d810d0af200f42ba803b000e0e2c2888fab0822005201dc03b0259053e0a7812f02af070c092414f86360c1495f812c80df001c243806f14361e94069c14f077902e689a8014811306040bb81810ab205cc0698007017218c4044838b149d02e60c58573021a06dc082408982e619c4318808902fe041c01c81570ae202e406a4089811215c401581a9836e00f2044c631085205cc2ac857d149e030404d80df0c6210a433885c90cfe0cac8f1924b019a022409f40d38302029c06985730351034e0538173017a034c0598571035306e409241778b6a1564003857b0aea15e40d48141024a08140594141835218c40a0812d02ee0c6c52741418b6a06ac1028140835719fc318867123c6554418d882d007a1f4c93541a98216070c08641a7a01600320d2c0b7013202f20d1c301209212d419d41a18a0a1614196822e833f156c2af810a80bb183402e417587b20f020aec3d9077d004e1f28012827b0ee4009411f87ba004a088c3df002503fe1f0801280ef01dc00940fd8712004a07dc515002503d61ed801281e3142400940ef8a1a004a026c65900990286a9280a08117183c045404181de0102076c31b0ed901be338806e81d73ad40c4404d809a2a1a074c00b02a1037609e847302e903263398c19174233546a38321065a4342060c3830025017602e805e80fb004400640798c120602002c025002a11c423e8005259218240c0847908d601f4204800725e601e41aa920f0182262c3ba86b4800b18240c0847908d611f403e8005000e1ad403c80c1830227f4006862b01821f444c181e904e21c543e680c68183060437986370bda068c094407d9cee03741a5407981aa27f4006858314ed00a62178012802b005400880290222005407580c900fa03fa014c02901d60054214807901d20034318867101da03fc0038bc3018103b600a80eb005203c409080ed01ea057407bc00b014503b601481c301f9005600a80ff019300a40db80fc802b0324805800d02d619c400380c1002a156c2af80f508e6044200ac02901fa0c84363876f10ce0052075c007005203f407581c301e903ae07580ed002e05aa076c02901fa03ac064832101f6157433986c70ede005443380c081d7030407d855d0ce603ac04780f681d7092c01480fd01da020c239811e81070a94341832b06361b1c35d924b29de1d3c92b858d0b1603ac16881cf22210036006808280f7003403d40bb801a02ea051c00d0145026e006809a80bb003402e411f801a047a00cc00d00310676006945683230034174418f801a068207cc00d01f1063600681b2831700345464189801a085a0c2c00d0661060e00687c683030034129417f801a19220bdc00d13ad05e60068cfe82ef00346174175801a2eaa0b9c00d12e105be00687d882db00343ca416b801a45e20b3c00d13410596006840a82bf00348d24151801a514a0a0c00d292d04fe006932a827b00349944139801a219209ac00d18d104ce0068d86825f003461a412d801a334a095c00d1a5904a60068bec823b00345bb4117801a34ca088c00d1a9d04360068ca6821700346a24107801a26ea082c00d1471040e0068a62820300344ea40ff801a29ba07ec00d19bd03ee0068d7481ef003461040f5801a36c2078c00d133d03b6006899c81d300346c840e7801a2f4a06cc00d17f103560068b0e81a300345c240cd801a2e7a065c00d16ad03260068ba88187003460b40c1801a321205ec00d18a502de0068b42816b00345df40b3801a3182057c00d165902ae0068a16814f0034501406d801a2aca035c00d15cd01860068a8880bf00345634055801a2a72025c00d14a1) (q (ReplayFast.packedGroup 6 0x5201fc0110032092c11b8001006b00d4046403b846e00de000808c806b0044ad68ed10069006606e800d0ce200140088001007600fc0b98019026a02f403e86bb0f66001c9a08014803300ec0028011000200640868117020a0cac4068006803300fc00280dd001a19c4008800100fa010c04d8019009600dc0034019808600fc008802b000e24240cc8018808700fc002800d0ce203740b9807d0d76446435c86f502fa1cbc12580110002030401c800b2802404492586c11d06553c2ea84550ca607343778310807f00bc0028185005e001401f80ab0656029a01fc02f0076001401f810d065a04a4002808f031d00fe01d815f000a05bc06e800d0ce2026435c86fd086e0034338800502de037401d815f007e021c35c81b10dea0dfc060802f089e00140338671032a064447d921f03d604b40ba82db112606ec9148274807f00140b780dd001a553c00a402f807600fc0af800502de037400686710022000401780492506001a017c15f01ba0034338802e807f001406581b7020100ee002802d0076032c08081bd08e6033201dc02d02d6005400685b7000a05bc06e86711296014402f4039800a03a2016c02d000a0044238857700160ce435a86650472066c040402d800a11c4074402b800a062a013c0110002045c08581290e9202f2002c01100020094238860f001a009ca4a82f9296a07a4002835102be06042da8165007d009e002802508f200940088001062e00b401a860f2802003401381b9005500d6008860f08e256b41dd956b056a033a016c011004a183c0028a80804f0044000802d0205004601383570021009e008802505f2009c01c8035002e003406c8011000a034430480b30302487c0b1888c806b004401c800501a200940b480b3063a183c00680df00f1009e0138011000a0be401280150cfa033409280c300ea01e2015c181019a0494061818d01aa0cbc15282d102c6487a013c015002200942388011000a158c339805b004e003400386030b06060497c867f0c6e104435b80bd063a0472013c0110056044c00285630ce60be401285c9004e07a407c82c3054618240c0863700763afc19780e500c1009e008800505f2016c01a81810076009c0c187f4807702d405b815300d900d618b8010804f158c3398ebf063a009c094402d808e012c9f680a6805700440128609000e06042c18e3f0f4244649738014802300b4008800d2a5200ac059812f006a03740b980a7007601a41c58471017900ee02d86c90e2e1ae437e80b3037a04940038473073610ec05e4035805a00ac05980112a52016c01a8169000e00d4092803b00fe02f201dc035024a0044006838b008600ec00580bb0169010e2c1814f012100ee1c58609030240449209550806b023c051402b8056002c23c8034806f0c6c9224035806a001c0168011006e06040b4805b00de54a4006803b0d761b243d992570e2e010c195807301520502021c03d025a14442a8403b830205a4006803b063600f403f8140806f00dc01540358056002c23c818a805700b40088007006a05cca94805b001a092c02180d928b600aa021c4870086039c0db804680870374152945b0d0602ac09c91310b6e020a01ac02d02a2001c0089529001a028c01a803d025a039c2438583054a1a0c0218e60806b05a402d806f02a20c6c35d86c924ae1c5c03980a9006a121c0e1810b01a6286a01ac05b01b2272404e402d805a11cc01a405180a20cac0db80a680a30374017c3c5036e041a016c02f005a070c066402d805e00b40e180d4805b00bc0b4805b00a219cca948055005a036202ac09f0c0605b2028c3c50656055a017c16700b6032c01e8673005e003400b81690d761bcc3018181002a0214119812e805f017c01e80cb02ce016c0f580150b6e00bc06e808901be0142017c03502ce005402a8097019604bc119805f03d600f402d857b005e1574003402f802a394c017840d27690156065805f03d600f402d812f0466098c39e8765243e374c028c051030100d602d8055006a03740b78071001a54a404a80af021a01ac06540af80e254a401a816f01ba015402d86c70ede06dc0808867014d02b635887230d8e1dbc43381a51fb1025609580d1007a02540154071806a005c0c54035815a015400680712a52003402d80af058e0544341816700aa03ac36386b10ede1cbc076935f023a0e2c01a40ed825e032c26b8014815f02bc0569528815f059c02a80ad001a01c407580ae80e303440598071007903ae02a81690ad2005c08e810d017a0034038c071002902be057812f016a002c0e18479024902be02d86c70ede03ac05780cb0016070c23c80cc81d7016c02a8867021a069c035c1eb071600ba02ac05b00be00e4030806b0642043c397806d01d6015400581c308f20352075d0df00290396104898480fb18c403e40bb81de24aa02dc05b01730034315801480bb1d3c2a4800680b7005c056860f004a002c0088603000e060402e805b025a04bc055847501cd016e0a880b926be1dbc02d87b50186036402389230169016e149937d01da016a05cc0d1016e0334327810080a3182403440438b6e005201fc0dd0dad00be0588014800302e401f802f000204640c5402f8002010c01f802502b1000602881e9007e00bc0068043000200943c9823701ba05bc946801480a3) (ReplayFast.packedGroup 6 0xc00e80111625007e196803104990076107820905261dc4395822d001a01da001c637000601e431b800306360cb416385e1001a072c4ee86d31562082403b8f2a80070044001401380ee0092001c6410c7e18dc001867f0026082401882c70bc2003401786d30002007459e8c5b01f601dc0e58f32803b0cb40f7874f0eb653841188ba3058e00344ee86d3047200bc00080310d6a09b49708bfb00a637640208028802700c4006832d058e00bc4ee86d3000200445568aed110e0a9407d80591eae051c169400380620cb431b863f0c8219fc33885b50006004c006801f00c6049c0428059003a00842bf876f0ffe0b2c070820d005d007e2da832d0cfe007c02c82d3054a2ac2010c32d0fce1bfc3988831069a03144c3401f80ca007a009c5b5065a19fc104801300c6007e03394f68027000c104832d00420b3c00c81270ce216d402d82a505520a9c10480310c7e190433f801f0bde1f9437f87111062261c2bf814702920114009401f824e00c41db84ed0afe001c8d6898703260a5c416882f036e051c00f87b50e5608ac8fc81ed02b63b1c2ab40218ce216d4001805b05520a9c104832d058e18dc31f86410cfe17843a787530dbe1d443e986ff106a1dc47c88987069a0a5c0cb80211cae1e0c00c84c3010e04f401181ed01fa1742043c15d08120fec1ad85d1044e3cb410f8f3c80b719fc3ff874f22f5000e2da805b00620cb431f86410cfe120c32a8087041245ec44787530ea215fc0cb86ff0ee23e441a683b700ce0d8c263800309d648a40ae802e810f1954196867f010e0b4c3a980590dfe01940524087801a120c02d803100c6049c042857f09de00ba00ec01d069902168d6801d8326007202cc6df0ea220d43b886c3018a0d32004c059001101fe03f800880b7016c0044083802e2772040c00b1485016602c808c80df0184034806e80a300f4034801b00a1009e01380c8800b0fd4002407f886a001203ec02713fd01ee01387b080f3009c6194075804e51d2039c02725a101c601380f280df009ca86406d804e2eea035c0272841018601388d880bf009ca39405b8d46001202cc68d000901560138cce807b009c01e4051804e3282027c027134d013601383388097009c5624049804e3352023c0271799010e0138ac2807f0aec004403b800a18345f9862b17ed00e60058a40806f002c4d640358016277a018c0050d4a0022017c08d001100b601389dd01f60eac96890f2804b03ec7ab401980120034046401780b20012007c0050c1a2bb2005c027035100260028059000a184c00286070032087400789dd002e1b4c012800900160ecc561802b83862c2a004c019002e178410e800f001a277400494df2449002600280170032178410e800f001a27749128e6509be1b4c01283b30011006600280190c26277200cc0d7002e1b4c0264017800a265c0028059000a18340028017001a1b4c05f950d25a2002c58680190002236403480771e920eac89b835e8033178400694df0031005e3038bba801700143098005002e009c047800b1d861b4c4ac92d1017e03c403b8f4d0a5e2364008950d00d23d2489286e6802f009c00b4029805200ac7aa80ff21e900ae07a811f1ead00a68798f53022243c2013c9970009005e0478339011e00147618017057e3dd41414017800a3b0ca5c86d31e6d002e002800b0a664c12005c0050c0e002a00ac6070009002e002800b004a0ce43698ec3002e14bc00a94df02960066369800b004a4b4411180771e95005e00286d300160094761801711b24b4411180771e9650447a480690c1a543200bc005004a1b4c00583391d86005ca5c88a7009d005e16082af0276107a00ac01529724e4425d4015800a184c0028015006e1a9c32e84bd00021a3ca5c911d2091005600280011232001425b80da80231834002400d8c2600160088001000a003475a860f0f720ea40468456801b001400b802b00220014307803a800b0014013802f02ce02e40038029002a00b400c800d0ce20044000808b0242067c1bb86bb09ee070c3d684cf026500be01380b9005200b40068671000a03740b7802f065605fc0c280ad014d00be0178027802a009c23c802a804f00540168011011600447578001000e04fc2c98579002a00b400c812104c202841f58401204e37347b2814320a5005601a800b000a05cc06e8031005200b400680150c6204140de810a802b00c4016800d0ce21ae401386f50182038c00a4035802200c401680011d5e14ec0504031802215c40168005007100a60088005001a19c40008049005a0434318803501ba05cc0188029025a15c401cc00b04ae1ad201ac011006a00b4045800500220004046807b00bd00d6002802d021a00440008049025a1594018877b00721bda018c00501360042016c02d00620044238800d0ce20014000800b011a54ec01c83391e8e01dc030805f0c660142018c01108e200047578121288e023415f4019803200440008031006a08da018c03f00220064006800504c20df401884712b5a022c04d81e90636001c00a8179033e02c2018c0190022048475780c700624fdc000853b0032001407b403f807e00640068005016e010c00580a30022048475780c700624fdc000853a80870044130837d024215e400084712b5a022c05e81e9033a061c0aa800727a2))) (q (ReplayFast.packedGroup 5 0x11cc035400981060022003c0110da6005c00e80070062002a003c01700d2001c07d81b700e2003e89b803103e9001e2da801d000619fc04186d3002e08e43609137105a20bc03d87d30ed20fe492c85d0800b020c3698017007e08e40089137006a006401b80070006004a000c017000200140088021001e007c020802b0b6a1a1c001878d248201d2010c017007e19fc00186c1003a20b4011802700761f4c0609010800b00043698017002200f4002807300a201dc07d801b80623d72002c011007a020c3698017000a006c0348f53006200a440c90c50066089410d90968037007401e80830da6005c5f5807700363d4a002c011002e0104018802c8003005c036800500422a645578ae3002219cc0008683063615a40498b10800b005c03680830da600e40088077000a00f40248f528073005c03680830da6004401e803900ee3d4a01cc01b0089006600c803880a30064037404d8032014201dc019007500d600c8034801f0064007402d803200b201bc019006d012e00c807c80930064437404780322742022c0192a71010600c8e42807f0064030403d80320eaa017c019007900ae00c8ada804f00645f2402580320202003c019000d008e00c8bf280430064577401f80322a4200ec00304120cb49338985105e194c8fe40138b6a1232002c0191add000600a8021000600140128003002a003401789dd0da600040368013003a00f40e1809c802700ac021400580262c44024832d000a369c0d08057000200346b789dd00131b4c00e400596220034239800913ba009c14680051add004e00c801f162201246b7832d004601fc00689dd0da6004a011c0490386369a00fc02500460134036800d00321b4c01881c3003e010a012c01900fe00344ee86d300da08e48928e1f10de0204009802c8047049402a801903960134011401980020062011cb0b065a19c40b48023144200fc369849300620512011c62b1b5900860018015009a2a640368031001a00bc369800100262fd2001c00d0c6e000c00b802100ee2a6a010c0170062000c00680210da600bc4ee807300023d5c07d8a9080431b4c00680170062000c31b85e100be00bc4ee8001177a2fdc19580128017011c01789dd00022f3c0098bf2800f002c4fa40038c6e000c0068031002200bc36982c713ba012c000803d058e1784104802100de01dc07d8f5d000e3cca010c001003f004c01e401d80ee03ec0188f56800f3fd410d4003801a000c00e8321005e00040108633003e2a9407d806925ca001a00fc2a5004216d40088003003a00bc0008b3b065a1b4c16389dd064219fc00f812705a6017473940218c6e) (q (ReplayFast.packedGroup 2 0x43ca001c02f01f6005400280110012013c021804b296e19fc0018ebc800b0044369801700e6014407d8077003600f40078071008e04540188ef88003005404186d3002e0004002806d0472001c89b8024800f020c3698017000200140368239226e00240db89b6800b001404186d3002e001c0398239226e) (ReplayFast.packedGroup 0 0xd0002020c369802f000a08e400880fb000644dc01e804d0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39089 : (runProg 6 (evenMask 217) (s39089,get4 s39089 0) p39089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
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
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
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
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h63 h64 h76 h80 h84 h90 h93 h94 h104 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39089 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,Z7103,(R u1 Z5 1)⟩,⟨Z917,(R (R Z4975 u93 93) u117 117),Z917,Z917⟩,⟨Z1859,Z5476,Z1859,Z1859⟩,⟨(R Z2665 u119 119),Z6072,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4157 u84 84) u109 109),(R Z7568 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5066 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2078 104),(R Z5575 u93 93),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6460,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4439 u109 109),Z7827,(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5166 u84 84) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2247,Z5673,Z2247,Z2247⟩,⟨Z3443,Z6750,Z3443,Z3443⟩⟩,⟨⟨Z687,Z4654,Z687,Z687⟩,⟨Z1723,Z5272,Z1723,Z1723⟩,⟨Z2402,Z5796,Z2402,Z2402⟩,⟨Z3649,Z6894,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3876,Z7148,(R u65 Z24 65)⟩,⟨Z971,Z4995,Z971,Z971⟩,⟨(R Z1920 u117 117),(R Z5504 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2738,(R Z6168 u119 119),Z2738,Z2738⟩⟩,⟨⟨Z271,Z4212,Z7619,Z271⟩,⟨(R Z1208 u56 56),(R (R Z5103 u84 84) u93 93),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2157,Z5602,Z2157,Z2157⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6536 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),Z4486,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1515 62),Z5211,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2269,(R Z5703 u117 117),Z2269,Z2269⟩,⟨Z3503,Z6798,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R Z4904 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,Z5298,Z1753,Z1753⟩,⟨Z2455,(R (R Z5828 u109 109) u117 117),Z2455,Z2455⟩,⟨Z3707,Z6925,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4070,(R Z7244 u88 88),(R u1 Z41 1)⟩,⟨Z1050,Z5015,Z1050,Z1050⟩,⟨(R u104 Z1954 104),(R Z5526 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 Z2843 63),Z6248,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4338 u109 109),(R (R Z7694 u28 28) u88 88),(R u71 Z318 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5121 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2188 u122 122),Z5623,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6640,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z4539 u117 117),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5231 u93 93) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2299,Z5733,Z2299,Z2299⟩,⟨Z3534,(R (R Z6829 u28 28) u88 88),Z3534,Z3534⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),Z4924,(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1788,Z5431,Z1788,Z1788⟩,⟨(R u121 Z2542 121),Z5906,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3752,(R Z6981 u119 119),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4105 u117 117),(R Z7356 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1100,(R Z5038 u117 117),Z1100,Z1100⟩,⟨(R u71 Z2016 71),(R Z5549 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),Z6376,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4392 u93 93) u109 109),(R Z7744 u28 28),(R u7 Z335 7)⟩,⟨Z1374,(R Z5142 u84 84),Z1374,Z1374⟩,⟨Z2225,Z5653,Z2225,Z2225⟩,⟨Z3341,Z6724,Z3341,Z3341⟩⟩,⟨⟨Z625,(R Z4607 u117 117),Z625,Z625⟩,⟨(R u1 Z1672 1),Z5252,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2358 62),(R Z5763 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3595,Z6863,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z853 65),Z4957,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R Z5450 u117 117),Z1833,Z1833⟩,⟨Z2613,Z6000,Z2613,Z2613⟩,⟨Z3787,(R Z7043 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R Z7120 u88 88),(R u1 Z12 1)⟩,⟨Z926,Z4981,Z926,Z926⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z5482 u109 109),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6100 u119 119),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4170 u84 84),(R Z7588 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5071 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z5588,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z6477,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4451,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1458,(R Z5172 u84 84),Z1458,Z1458⟩,⟨(R u12 Z2251 12),Z5678,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3451,(R Z6754 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4659 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1728,Z5278,Z1728,Z1728⟩,⟨(R u63 Z2413 63),Z5802,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3658,(R Z6900 u119 119),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,Z7159,(R u65 Z28 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5000,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1924,(R Z5512 u93 93),Z1924,Z1924⟩,⟨(R Z2745 u61 61),Z6188,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z293,Z4230,(R Z7634 u88 88),Z293⟩,⟨(R u57 Z1251 57),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2162,Z5608,Z2162,Z2162⟩,⟨(R u62 Z3190 62),(R (R Z6568 u28 28) u119 119),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u12 Z496 12),Z4494,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1554,Z5216,Z1554,Z1554⟩,⟨Z2274,Z5712,Z2274,Z2274⟩,⟨Z3509,(R Z6808 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z746 71),(R Z4909 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R Z5308 u117 117),Z1758,Z1758⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5839 u117 117),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3713,(R Z6931 u119 119),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4078,(R Z7253 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5021 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 Z1965 104),(R (R Z5534 u93 93) u109 109),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2937 57),Z6264,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4347,(R Z7705 u88 88),(R u71 Z322 71)⟩,⟨Z1352,(R Z5127 u84 84),Z1352,Z1352⟩,⟨Z2204,(R (R Z5628 u109 109) u117 117),Z2204,Z2204⟩,⟨Z3319,Z6664,Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R Z4560 u109 109),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨(R u16 Z1614 16),Z5237,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2308,(R Z5739 u117 117),Z2308,Z2308⟩,⟨Z3548,(R Z6840 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z814 1),Z4928,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,(R Z5435 u109 109),Z1799,Z1799⟩,⟨Z2560,Z5942,Z2560,Z2560⟩,⟨Z3759,(R Z6994 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4115,Z7379,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5045,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5557 u93 93),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2962 121),Z6404,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4407 u93 93) u117 117),(R (R Z7753 u28 28) u119 119),(R u7 Z340 7)⟩,⟨Z1384,(R (R Z5149 u84 84) u109 109),Z1384,Z1384⟩,⟨Z2235,Z5657,Z2235,Z2235⟩,⟨Z3373,Z6734,Z3373,Z3373⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4623 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1689 65),Z5258,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2365 62),Z5769,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3611,Z6870,Z3611,Z3611⟩⟩,⟨⟨Z864,Z4961,Z864,Z864⟩,⟨(R u104 Z1845 104),Z5457,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2633,Z6016,Z2633,Z2633⟩,⟨Z3801,Z7049,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R Z7129 u28 28),(R u1 Z16 1)⟩,⟨Z943,Z4985,Z943,Z943⟩,⟨Z1879,Z5488,Z1879,Z1879⟩,⟨(R u116 Z2706 116),Z6120,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4175 u84 84) u117 117),(R Z7593 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1187,(R Z5092 u84 84),Z1187,Z1187⟩,⟨(R u121 Z2117 121),Z5592,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),(R (R Z6496 u28 28) u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,Z4463,Z436,Z436⟩,⟨(R Z1469 u61 61),(R Z5178 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u12 Z2255 12),(R Z5685 u109 109),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3471,Z6758,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4679 u117 117),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1736,(R Z5285 u109 109),Z1736,Z1736⟩,⟨Z2434,(R Z5812 u117 117),Z2434,Z2434⟩,⟨Z3666,(R Z6906 u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R Z7204 u88 88),(R u65 Z32 65)⟩,⟨Z1023,Z5005,Z1023,Z1023⟩,⟨Z1934,(R Z5516 u93 93),Z1934,Z1934⟩,⟨(R u62 Z2789 62),Z6204,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z297,Z4247,(R Z7649 u28 28),Z297⟩,⟨(R u121 Z1276 121),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2173,Z5612,Z2173,Z2173⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6588,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z519,Z4508,Z519,Z519⟩,⟨Z1574,(R Z5223 u93 93),Z1574,Z1574⟩,⟨Z2282,(R Z5721 u117 117),Z2282,Z2282⟩,⟨Z3519,Z6812,Z3519,Z3519⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4913 u84 84) u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1762,(R Z5421 u93 93),Z1762,Z1762⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5848 u117 117),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3722,Z6965,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4083,Z7274,(R u65 Z66 65)⟩,⟨Z1082,Z5027,Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R (R Z5538 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6284,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4363,(R Z7727 u88 88),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R Z5131 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2212,(R Z5634 u117 117),Z2212,Z2212⟩,⟨Z3324,Z6713,Z3324,Z3324⟩⟩,⟨⟨(R u12 Z561 12),(R Z4575 u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z5241,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R Z2318 u61 61),(R Z5753 u109 109),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3575,(R (R Z6847 u28 28) u119 119),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z828 1),Z4932,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1814,(R Z5439 u117 117),Z1814,Z1814⟩,⟨(R Z2584 u52 52),Z5964,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3775,Z7005,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,(R Z4123 u84 84),Z7508,Z141⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5058 u84 84),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6420,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4416 u93 93),Z7769,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1390,(R (R Z5153 u84 84) u117 117),Z1390,Z1390⟩,⟨Z2239,Z5663,Z2239,Z2239⟩,⟨Z3384,Z6739,Z3384,Z3384⟩⟩,⟨⟨(R u16 Z656 16),(R Z4631 u109 109),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R u65 Z1698 65),Z5262,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2386 126),Z5777,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3616,Z6885,Z3616,Z3616⟩⟩,⟨⟨(R u90 Z895 90),(R Z4967 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5466,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R Z2638 u52 52),Z6036,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3808,Z7059,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7141,(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z4991,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,Z5494,Z1894,Z1894⟩,⟨Z2723,Z6136,Z2723,Z2723⟩⟩,⟨⟨Z267,(R Z4184 u84 84),Z7601,Z267⟩,⟨Z1203,(R Z5097 u84 84),Z1203,Z1203⟩,⟨(R Z2131 u109 109),Z5598,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3071,(R Z6512 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z473,Z4478,Z473,Z473⟩,⟨(R Z1473 u61 61),(R (R Z5188 u84 84) u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2259,Z5691,Z2259,Z2259⟩,⟨Z3489,(R Z6769 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),Z4703,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,(R Z5290 u109 109),Z1746,Z1746⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5821 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3674,Z6920,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4053,Z7223,(R u1 Z36 1)⟩,⟨Z1044,Z5010,Z1044,Z1044⟩,⟨Z1949,(R Z5522 u93 93),Z1949,Z1949⟩,⟨Z2837,Z6224,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z314 7),Z4320,Z7682,(R u7 Z314 7)⟩,⟨(R u90 Z1322 90),(R Z5117 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2183 u122 122),Z5618,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 Z3229 63),Z6604,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z541 u76 76),Z4526,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5227 u93 93) u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2292 u76 76),(R Z5727 u109 109),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3527,(R Z6818 u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z4917 u84 84) u117 117),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1768,(R Z5425 u93 93),Z1768,Z1768⟩,⟨(R u57 Z2515 57),Z5874,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3738,Z6975,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4096,(R Z7322 u28 28),(R u65 Z70 65)⟩,⟨Z1089,(R (R Z5032 u109 109) u117 117),Z1089,Z1089⟩,⟨(R u7 Z1997 7),(R Z5544 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),(R Z6357 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4382 u93 93),(R Z7735 u28 28),(R u71 Z331 71)⟩,⟨Z1369,(R Z5136 u84 84),Z1369,Z1369⟩,⟨Z2221,Z5641,Z2221,Z2221⟩,⟨Z3331,Z6718,Z3331,Z3331⟩⟩,⟨⟨Z615,Z4594,Z615,Z615⟩,⟨Z1659,Z5247,Z1659,Z1659⟩,⟨Z2348,(R Z5757 u117 117),Z2348,Z2348⟩,⟨Z3589,Z6853,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),Z4953,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5445,Z1818,Z1818⟩,⟨(R u116 Z2590 116),Z5984,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3782,(R Z7026 u119 119),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z164,(R Z4138 u84 84),(R Z7522 u28 28),Z164⟩,⟨(R u7 Z1137 7),(R Z5062 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5568 u93 93) u117 117),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3020 57),Z6440,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4431,Z7800,(R u1 Z395 1)⟩,⟨(R u90 Z1421 90),(R Z5160 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2243,Z5667,Z2243,Z2243⟩,⟨Z3390,Z6744,Z3390,Z3390⟩⟩,⟨⟨(R u16 Z667 16),(R Z4643 u109 109),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R u65 Z1704 65),Z5268,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2393 126),(R Z5790 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3635,(R Z6890 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4971 u93 93) u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u104 Z1855 104),Z5471,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u116 Z2648 116),Z6056,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3825,(R Z7067 u119 119),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3839,(R Z7106 u119 119),(R u1 Z6 1)⟩,⟨Z919,(R Z4977 u93 93),Z919,Z919⟩,⟨(R u116 Z1860 116),(R Z5477 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6076,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4158 u84 84) u109 109),(R (R Z7578 u28 28) u88 88),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5067 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z5579 u93 93),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6464,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4440 u109 109),(R Z7829 u119 119),(R u65 Z421 65)⟩,⟨Z1449,(R (R Z5167 u84 84) u109 109),Z1449,Z1449⟩,⟨Z2248,Z5674,Z2248,Z2248⟩,⟨Z3445,Z6751,Z3445,Z3445⟩⟩,⟨⟨Z696,Z4655,Z696,Z696⟩,⟨Z1724,(R Z5273 u117 117),Z1724,Z1724⟩,⟨(R u63 Z2404 63),Z5797,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3651,Z6895,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,(R Z7151 u119 119),(R u65 Z25 65)⟩,⟨Z973,Z4996,Z973,Z973⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5509 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2740 u61 61),Z6172,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z287,(R Z4221 u109 109),Z7627,Z287⟩,⟨Z1235,(R (R Z5104 u84 84) u93 93),Z1235,Z1235⟩,⟨Z2159,Z5603,Z2159,Z2159⟩,⟨(R u116 Z3106 116),(R Z6544 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u90 Z486 90),Z4488,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1516 62),Z5212,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2270,(R Z5709 u109 109),Z2270,Z2270⟩,⟨Z3505,Z6799,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R Z4906 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,(R Z5299 u117 117),Z1755,Z1755⟩,⟨(R u16 Z2458 16),(R Z5830 u109 109),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3708,Z6926,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4071,(R Z7248 u28 28),(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),Z5016,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1957,(R Z5527 u93 93),Z1957,Z1957⟩,⟨(R Z2848 u56 56),(R Z6252 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4339 u109 109),(R (R (R Z7696 u28 28) u88 88) u119 119),(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5122 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2189,(R Z5625 u109 109),Z2189,Z2189⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6644,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4540 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1606,(R Z5233 u93 93),Z1606,Z1606⟩,⟨Z2302,(R Z5734 u117 117),Z2302,Z2302⟩,⟨Z3545,(R Z6832 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z4925,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1790,Z5432,Z1790,Z1790⟩,⟨(R u121 Z2547 121),(R Z5910 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,(R Z6988 u88 88),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4107 u117 117),(R Z7359 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1101,Z5040,Z1101,Z1101⟩,⟨(R u71 Z2018 71),(R Z5552 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z6380,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4399 u93 93),(R (R Z7747 u28 28) u119 119),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1375,(R Z5143 u84 84),Z1375,Z1375⟩,⟨Z2228,Z5654,Z2228,Z2228⟩,⟨Z3351,Z6727,Z3351,Z3351⟩⟩,⟨⟨(R Z646 u93 93),Z4614,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1674 1),Z5253,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2360 62),(R (R Z5764 u109 109) u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3596,Z6865,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z854 65),(R Z4958 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5452,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2626,Z6004,Z2626,Z2626⟩,⟨Z3789,Z7044,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R Z7121 u88 88),(R u1 Z13 1)⟩,⟨Z938,Z4982,Z938,Z938⟩,⟨(R u116 Z1864 116),(R Z5483 u109 109),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2700 116),Z6104,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4171 u84 84),(R Z7589 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5088 u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),Z5589,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),Z6480,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4455 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1459,(R Z5173 u84 84),Z1459,Z1459⟩,⟨(R u12 Z2252 12),(R Z5680 u109 109),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3456,Z6755,Z3456,Z3456⟩⟩,⟨⟨(R Z703 u94 94),Z4666,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,Z5279,Z1729,Z1729⟩,⟨(R u63 Z2415 63),Z5805,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3661,Z6901,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,Z7167,(R u65 Z29 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5002,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1929,(R (R Z5513 u93 93) u109 109),Z1929,Z1929⟩,⟨(R u62 Z2777 62),(R Z6192 u88 88),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z294,Z4231,(R Z7639 u88 88),Z294⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5108 u84 84) u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2164,(R Z5609 u109 109),Z2164,Z2164⟩,⟨(R u62 Z3191 62),Z6572,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z499 12),Z4495,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u63 Z1557 63),(R Z5218 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2276,(R Z5713 u117 117),Z2276,Z2276⟩,⟨Z3510,Z6809,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z748 71),(R Z4910 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1759,(R Z5418 u93 93),Z1759,Z1759⟩,⟨(R u104 Z2482 104),Z5841,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3715,Z6955,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4079,(R Z7254 u28 28),(R u65 Z63 65)⟩,⟨Z1076,Z5022,Z1076,Z1076⟩,⟨(R Z1975 u118 118),(R Z5535 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2939 57),Z6268,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4351,(R Z7708 u88 88),(R u71 Z324 71)⟩,⟨Z1355,(R Z5128 u84 84),Z1355,Z1355⟩,⟨Z2206,(R Z5630 u109 109),Z2206,Z2206⟩,⟨Z3320,(R Z6672 u119 119),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z555 12),Z4562,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u16 Z1620 16),Z5238,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2310,Z5741,Z2310,Z2310⟩,⟨Z3550,(R Z6841 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R Z4929 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,Z5436,Z1805,Z1805⟩,⟨Z2566,(R Z5950 u119 119),Z2566,Z2566⟩,⟨Z3760,(R Z6995 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4116,(R Z7491 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5047 u117 117),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5559 u93 93) u109 109),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2963 121),(R Z6408 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4408 u93 93) u117 117),(R Z7756 u28 28),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1386,(R Z5150 u84 84),Z1386,Z1386⟩,⟨Z2236,Z5658,Z2236,Z2236⟩,⟨Z3375,Z6735,Z3375,Z3375⟩⟩,⟨⟨Z652,(R Z4624 u109 109),Z652,Z652⟩,⟨(R u65 Z1692 65),Z5259,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2367 62),(R Z5770 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3613,Z6878,Z3613,Z3613⟩⟩,⟨⟨Z877,(R Z4962 u117 117),Z877,Z877⟩,⟨Z1846,Z5458,Z1846,Z1846⟩,⟨(R Z2634 u52 52),Z6020,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3803,Z7050,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R Z7130 u28 28),(R u1 Z17 1)⟩,⟨Z958,Z4986,Z958,Z958⟩,⟨Z1885,Z5489,Z1885,Z1885⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6124,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4176 u84 84) u117 117),(R Z7594 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1193,(R (R Z5094 u84 84) u109 109),Z1193,Z1193⟩,⟨(R u121 Z2119 121),Z5593,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R Z6500 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z4464,Z440,Z440⟩,⟨(R Z1470 u61 61),(R (R Z5179 u84 84) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2256,Z5687,Z2256,Z2256⟩,⟨Z3472,Z6760,Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4687,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1740,(R Z5286 u109 109),Z1740,Z1740⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5817 u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3668,Z6911,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,Z7211,(R u65 Z33 65)⟩,⟨Z1032,Z5006,Z1032,Z1032⟩,⟨Z1942,(R (R Z5517 u93 93) u117 117),Z1942,Z1942⟩,⟨(R u62 Z2790 62),Z6208,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z298,Z4248,(R (R Z7651 u28 28) u119 119),Z298⟩,⟨(R u121 Z1277 121),(R (R Z5113 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2175,(R Z5613 u117 117),Z2175,Z2175⟩,⟨(R u126 Z3198 126),Z6589,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z535,Z4516,Z535,Z535⟩,⟨Z1584,(R Z5224 u93 93),Z1584,Z1584⟩,⟨Z2285,Z5723,Z2285,Z2285⟩,⟨Z3521,Z6814,Z3521,Z3521⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R Z4914 u84 84),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨Z1763,(R Z5422 u93 93),Z1763,Z1763⟩,⟨Z2507,Z5855,Z2507,Z2507⟩,⟨Z3733,Z6967,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4091 u109 109),Z7275,(R u65 Z67 65)⟩,⟨Z1083,(R Z5029 u109 109),Z1083,Z1083⟩,⟨(R u7 Z1993 7),(R Z5540 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),(R Z6292 u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4364,(R (R Z7729 u88 88) u119 119),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R Z5132 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2217,Z5636,Z2217,Z2217⟩,⟨Z3326,Z6714,Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),Z4582,(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5242,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2319 u61 61),Z5754,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3577,Z6848,Z3577,Z3577⟩⟩,⟨⟨(R u1 Z830 1),(R Z4933 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1815,Z5441,Z1815,Z1815⟩,⟨Z2585,Z5968,Z2585,Z2585⟩,⟨Z3776,Z7012,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4124 u84 84),(R (R Z7512 u28 28) u88 88),(R u12 Z156 12)⟩,⟨Z1129,(R (R Z5059 u84 84) u93 93),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5564 u93 93) u109 109),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6424,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,Z4422,Z7772,Z387⟩,⟨Z1391,(R Z5155 u84 84),Z1391,Z1391⟩,⟨Z2240,(R Z5664 u109 109),Z2240,Z2240⟩,⟨Z3385,Z6740,Z3385,Z3385⟩⟩,⟨⟨Z657,(R (R Z4635 u109 109) u117 117),Z657,Z657⟩,⟨(R u65 Z1700 65),Z5263,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2388 126),Z5781,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3619,Z6887,Z3619,Z3619⟩⟩,⟨⟨Z897,(R Z4968 u93 93),Z897,Z897⟩,⟨(R u104 Z1851 104),Z5467,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u116 Z2642 116),Z6040,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3809,Z7060,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,Z7142,(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z4992,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1895,(R Z5495 u117 117),Z1895,Z1895⟩,⟨Z2729,Z6144,Z2729,Z2729⟩⟩,⟨⟨Z268,Z4203,Z7605,Z268⟩,⟨(R Z1205 u56 56),(R (R Z5098 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2136,Z5599,Z2136,Z2136⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6520 u88 88),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),Z4480,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1504 62),(R Z5208 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u12 Z2260 12),Z5693,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3498,Z6794,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),Z4704,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1749,Z5292,Z1749,Z1749⟩,⟨(R Z2452 u127 127),(R Z5823 u109 109),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3675,(R Z6922 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4055,Z7224,(R u1 Z38 1)⟩,⟨Z1046,Z5012,Z1046,Z1046⟩,⟨(R Z1950 u40 40),(R Z5523 u93 93),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2839 63),(R Z6232 u119 119),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4322,(R (R Z7688 u28 28) u88 88),(R u7 Z315 7)⟩,⟨(R u90 Z1328 90),(R Z5118 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2185 u122 122),Z5619,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 Z3230 63),Z6620,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z543 u76 76),Z4528,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5228 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2293 u76 76),(R (R Z5728 u109 109) u117 117),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3528,(R Z6819 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u16 Z773 16),(R Z4919 u84 84),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1771,(R Z5426 u93 93),Z1771,Z1771⟩,⟨(R u57 Z2518 57),Z5878,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3739,Z6976,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4098,(R Z7333 u28 28),(R u65 Z71 65)⟩,⟨Z1090,(R Z5034 u109 109),Z1090,Z1090⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5545 u93 93),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2955 121),(R Z6360 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4387 u93 93),(R Z7737 u28 28),(R u71 Z332 71)⟩,⟨Z1370,(R Z5138 u84 84),Z1370,Z1370⟩,⟨Z2222,(R Z5643 u117 117),Z2222,Z2222⟩,⟨Z3333,Z6719,Z3333,Z3333⟩⟩,⟨⟨Z620,Z4602,Z620,Z620⟩,⟨(R u1 Z1663 1),Z5248,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2351 62),Z5759,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3591,Z6856,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z847 65),Z4954,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z5446 u109 109),Z1820,Z1820⟩,⟨Z2596,(R Z5988 u88 88),Z2596,Z2596⟩,⟨Z3783,Z7031,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4142 u84 84),Z7535,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5063 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2074 104),(R Z5570 u93 93),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3021 57),(R Z6448 u119 119),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4434,Z7812,(R u1 Z398 1)⟩,⟨(R u90 Z1424 90),(R (R Z5161 u84 84) u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2244,(R Z5668 u117 117),Z2244,Z2244⟩,⟨Z3424,Z6745,Z3424,Z3424⟩⟩,⟨⟨Z677,(R Z4644 u109 109),Z677,Z677⟩,⟨Z1706,(R Z5269 u109 109),Z1706,Z1706⟩,⟨(R u126 Z2394 126),(R Z5791 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3642,(R Z6891 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z909,(R Z4972 u93 93),Z909,Z909⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z5473 u109 109),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u116 Z2649 116),(R Z6057 u88 88),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3830,(R Z7097 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,Z7109,(R u1 Z7 1)⟩,⟨Z921,Z4979,Z921,Z921⟩,⟨(R u116 (R u104 Z1861 104) 116),Z5479,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u116 Z2695 116),Z6080,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z194,(R Z4162 u84 84),(R Z7581 u88 88),Z194⟩,⟨(R u7 Z1148 7),(R Z5068 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R (R Z5582 u93 93) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6468,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4443,Z7837,(R u65 Z422 65)⟩,⟨Z1450,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1450,Z1450⟩,⟨(R u12 Z2249 12),Z5675,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3446,Z6752,Z3446,Z3446⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4657 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1726,Z5275,Z1726,Z1726⟩,⟨(R u63 Z2407 63),(R Z5798 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3653,Z6897,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,Z7154,(R u65 Z26 65)⟩,⟨Z976,Z4997,Z976,Z976⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5510 u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2741 u61 61),Z6180,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z290,(R Z4224 u109 109),(R Z7629 u119 119),Z290⟩,⟨(R u57 Z1248 57),(R (R Z5105 u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,(R Z5604 u117 117),Z2160,Z2160⟩,⟨(R u116 Z3117 116),(R Z6556 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z488 u76 76),Z4489,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1520 62),(R Z5214 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2271,Z5710,Z2271,Z2271⟩,⟨Z3506,Z6802,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4907 u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z5301,Z1756,Z1756⟩,⟨(R u16 Z2461 16),(R (R Z5833 u109 109) u117 117),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3710,Z6928,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R Z7249 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5017 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z1961 104),(R (R Z5528 u93 93) u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2935 57),(R Z6256 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4342,(R Z7697 u88 88),(R u71 Z320 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5123 u84 84) u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2198,(R Z5626 u109 109),Z2198,Z2198⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6652 u119 119),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z550 12),Z4548,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1608,Z5235,Z1608,Z1608⟩,⟨Z2304,Z5736,Z2304,Z2304⟩,⟨Z3546,(R Z6835 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u16 Z782 16),Z4926,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1791,Z5433,Z1791,Z1791⟩,⟨(R u121 Z2548 121),Z5918,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R Z6992 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4113,Z7364,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1102,Z5042,Z1102,Z1102⟩,⟨(R u71 Z2021 71),(R Z5553 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),Z6392,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4403 u93 93),(R Z7750 u28 28),(R u7 Z337 7)⟩,⟨Z1378,(R (R Z5144 u84 84) u117 117),Z1378,Z1378⟩,⟨Z2230,(R Z5655 u109 109),Z2230,Z2230⟩,⟨Z3353,Z6731,Z3353,Z3353⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4615,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1677 1),(R Z5254 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2362 62),(R Z5766 u109 109),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3609,Z6866,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z856 65),Z4959,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5454,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2631,Z6005,Z2631,Z2631⟩,⟨Z3791,Z7045,Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R Z7124 u88 88),(R u1 Z14 1)⟩,⟨Z940,(R Z4983 u109 109),Z940,Z940⟩,⟨Z1871,(R (R Z5484 u109 109) u117 117),Z1871,Z1871⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6108,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4173 u84 84) u117 117),(R Z7590 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5089 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2105,(R Z5590 u109 109),Z2105,Z2105⟩,⟨(R u121 Z3047 121),Z6484,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4456 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R (R Z5174 u84 84) u117 117),Z1461,Z1461⟩,⟨Z2253,(R Z5681 u109 109),Z2253,Z2253⟩,⟨Z3458,Z6756,Z3458,Z3458⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4667,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1734,Z5280,Z1734,Z1734⟩,⟨(R u63 Z2417 63),(R Z5807 u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3663,Z6903,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R Z7178 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5003,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1930,(R Z5514 u93 93),Z1930,Z1930⟩,⟨(R u62 Z2780 62),(R Z6196 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z295,(R Z4240 u117 117),(R Z7643 u28 28),Z295⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5109 u84 84) u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2169,Z5610,Z2169,Z2169⟩,⟨(R u62 Z3192 62),Z6576,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4500 u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u63 Z1560 63),Z5220,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2279,Z5715,Z2279,Z2279⟩,⟨Z3512,Z6810,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z749 71),(R Z4911 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1760,(R Z5419 u93 93),Z1760,Z1760⟩,⟨(R u104 Z2485 104),(R Z5843 u117 117),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3716,Z6959,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,Z7261,(R u65 Z64 65)⟩,⟨Z1077,Z5024,Z1077,Z1077⟩,⟨Z1977,(R Z5536 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6272,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4354 u117 117),(R Z7714 u88 88),(R u71 Z325 71)⟩,⟨Z1358,(R Z5129 u84 84),Z1358,Z1358⟩,⟨Z2207,Z5632,Z2207,Z2207⟩,⟨Z3321,(R Z6700 u119 119),Z3321,Z3321⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z4567,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5239 u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2313,Z5745,Z2313,Z2313⟩,⟨Z3572,(R Z6844 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z821 1),Z4930,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1808,Z5437,Z1808,Z1808⟩,⟨(R Z2581 u52 52),Z5956,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3762,(R (R Z7000 u28 28) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4121 u84 84),Z7494,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5049,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5560 u93 93) u109 109),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6412 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4414 u93 93),(R Z7763 u28 28),(R u71 Z361 71)⟩,⟨Z1388,(R Z5151 u84 84),Z1388,Z1388⟩,⟨Z2237,(R Z5659 u117 117),Z2237,Z2237⟩,⟨Z3378,(R Z6737 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u16 Z653 16),(R Z4627 u109 109),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u65 Z1694 65),(R Z5260 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2368 62),Z5772,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3614,(R Z6880 u119 119),Z3614,Z3614⟩⟩,⟨⟨Z880,Z4964,Z880,Z880⟩,⟨(R u116 Z1847 116),Z5462,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2635 u52 52),(R Z6028 u119 119),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3805,Z7055,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R Z7133 u28 28),(R u1 Z18 1)⟩,⟨Z961,(R Z4987 u117 117),Z961,Z961⟩,⟨Z1888,(R Z5490 u117 117),Z1888,Z1888⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6128 u88 88),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4182 u84 84),(R (R Z7596 u28 28) u119 119),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1194,(R Z5095 u84 84),Z1194,Z1194⟩,⟨(R u121 Z2123 121),(R Z5594 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),(R Z6504 u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4474,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1471 u61 61),(R Z5181 u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u12 Z2257 12),Z5688,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3473,Z6761,Z3473,Z3473⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4688,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1743,(R Z5287 u109 109),Z1743,Z1743⟩,⟨(R Z2449 u109 109),(R Z5818 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3671,Z6913,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R Z7216 u88 88),(R u65 Z34 65)⟩,⟨Z1038,Z5007,Z1038,Z1038⟩,⟨(R Z1945 u40 40),(R Z5519 u93 93),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2792 62),Z6212,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4315 u93 93),Z7656,(R u7 Z304 7)⟩,⟨(R u90 Z1316 90),(R Z5115 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2177,Z5615,Z2177,Z2177⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6592,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z538,(R Z4523 u109 109),Z538,Z538⟩,⟨Z1585,(R Z5225 u93 93),Z1585,Z1585⟩,⟨(R Z2290 u76 76),(R Z5725 u109 109),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3524,Z6815,Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),(R Z4915 u84 84),(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1764,(R (R Z5423 u93 93) u109 109),Z1764,Z1764⟩,⟨(R u57 Z2509 57),(R Z5858 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3735,(R Z6972 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4092 u109 109),Z7287,(R u65 Z68 65)⟩,⟨Z1087,(R Z5030 u109 109),Z1087,Z1087⟩,⟨(R u7 Z1995 7),(R Z5542 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6352,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4371 u93 93),(R Z7733 u28 28),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R Z5133 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2219,Z5638,Z2219,Z2219⟩,⟨Z3327,Z6715,Z3327,Z3327⟩⟩,⟨⟨Z599,Z4583,Z599,Z599⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R Z5243 u117 117),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R Z2320 u61 61),Z5755,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3578,Z6849,Z3578,Z3578⟩⟩,⟨⟨(R u65 Z840 65),Z4935,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1816,Z5443,Z1816,Z1816⟩,⟨(R Z2586 u52 52),Z5976,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3778,Z7016,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z157,(R Z4130 u84 84),(R Z7515 u88 88),Z157⟩,⟨(R u7 Z1132 7),(R Z5060 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2071 104),(R Z5566 u93 93),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),Z4424,Z7778,(R u1 Z389 1)⟩,⟨Z1392,(R Z5158 u84 84),Z1392,Z1392⟩,⟨Z2241,Z5665,Z2241,Z2241⟩,⟨Z3386,Z6741,Z3386,Z3386⟩⟩,⟨⟨Z660,(R (R Z4636 u109 109) u117 117),Z660,Z660⟩,⟨(R u65 Z1701 65),(R Z5264 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2390 126),(R Z5784 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,Z6888,Z3620,Z3620⟩⟩,⟨⟨(R u90 Z899 90),(R Z4969 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u116 Z1852 116),Z5468,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2643 116),Z6048,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3823,Z7061,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,Z7145,(R u65 Z22 65)⟩,⟨(R Z968 u84 84),Z4993,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1897,Z5497,Z1897,Z1897⟩,⟨Z2731,Z6148,Z2731,Z2731⟩⟩,⟨⟨Z269,Z4206,Z7608,Z269⟩,⟨(R Z1206 u56 56),(R Z5100 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2141,(R Z5600 u109 109),Z2141,Z2141⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6524 u88 88),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4482 u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1509 62),Z5209,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2261 12),(R Z5694 u117 117),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3500,(R Z6795 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R Z4713 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R Z5294 u117 117),Z1750,Z1750⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5824 u109 109) u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3677,Z6923,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4067 u93 93),(R Z7227 u88 88),(R u1 Z39 1)⟩,⟨Z1047,(R Z5013 u109 109),Z1047,Z1047⟩,⟨(R u104 Z1951 104),(R (R Z5524 u93 93) u109 109),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 Z2840 63),Z6240,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4330,(R (R Z7689 u28 28) u88 88),(R u7 Z316 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5119 u84 84) u109 109),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z5620,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 Z3231 63),(R Z6628 u119 119),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z544 u76 76),Z4531,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5229 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2294 u76 76),(R Z5730 u109 109),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3530,Z6821,Z3530,Z3530⟩⟩,⟨⟨(R u16 Z774 16),Z4922,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1773,(R (R Z5427 u93 93) u117 117),Z1773,Z1773⟩,⟨(R u121 Z2535 121),Z5886,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3741,Z6978,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z87,Z4102,(R (R Z7343 u28 28) u88 88),Z87⟩,⟨Z1092,Z5036,Z1092,Z1092⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5546 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2956 121),(R Z6364 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4390 u93 93) u109 109),(R (R Z7740 u28 28) u119 119),(R u71 Z333 71)⟩,⟨Z1372,(R (R Z5140 u84 84) u109 109),Z1372,Z1372⟩,⟨Z2223,Z5645,Z2223,Z2223⟩,⟨Z3337,(R Z6720 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z621,Z4603,Z621,Z621⟩,⟨(R u1 Z1666 1),Z5249,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2354 62),(R Z5761 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3593,Z6859,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z849 65),Z4955,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5447,Z1822,Z1822⟩,⟨(R u116 Z2602 116),(R Z5992 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3784,Z7040,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4150 u84 84),Z7542,(R Z189 u76 76)⟩,⟨(R u7 Z1141 7),(R Z5064 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5572 u93 93),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 Z3022 57),(R Z6452 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4435,(R Z7814 u119 119),(R u1 Z405 1)⟩,⟨Z1427,(R Z5163 u84 84),Z1427,Z1427⟩,⟨Z2245,Z5670,Z2245,Z2245⟩,⟨Z3425,(R Z6747 u119 119),Z3425,Z3425⟩⟩,⟨⟨Z683,Z4650,Z683,Z683⟩,⟨Z1712,Z5270,Z1712,Z1712⟩,⟨(R Z2396 u109 109),(R (R Z5792 u109 109) u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3644,Z6892,Z3644,Z3644⟩⟩,⟨⟨(R u90 Z910 90),(R Z4973 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u104 Z1857 104),Z5474,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2655,(R Z6060 u88 88),Z2655,Z2655⟩,⟨Z3833,Z7099,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3854,Z7110,(R u1 Z11 1)⟩,⟨Z924,Z4980,Z924,Z924⟩,⟨(R u104 Z1862 104),(R Z5481 u109 109),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6092,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4165 u84 84),(R Z7584 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5069 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z5587,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6472,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4447,(R Z7839 u119 119),(R u65 Z424 65)⟩,⟨Z1455,(R (R Z5170 u84 84) u109 109),Z1455,Z1455⟩,⟨Z2250,(R Z5676 u117 117),Z2250,Z2250⟩,⟨Z3447,(R Z6753 u88 88),Z3447,Z3447⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4658 u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1727,(R Z5277 u109 109),Z1727,Z1727⟩,⟨(R u63 Z2409 63),Z5800,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3656,Z6898,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,Z7155,(R u65 Z27 65)⟩,⟨Z982,(R Z4998 u117 117),Z982,Z982⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5511 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z2744 u61 61),Z6184,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z291,Z4226,(R (R Z7633 u28 28) u88 88),Z291⟩,⟨(R u57 Z1250 57),(R (R Z5106 u84 84) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2161,Z5606,Z2161,Z2161⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6560 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z493,Z4491,Z493,Z493⟩,⟨Z1553,Z5215,Z1553,Z1553⟩,⟨Z2273,Z5711,Z2273,Z2273⟩,⟨Z3508,Z6806,Z3508,Z3508⟩⟩,⟨⟨(R u71 Z745 71),(R Z4908 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z5305,Z1757,Z1757⟩,⟨(R u16 Z2467 16),Z5838,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3712,Z6929,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4077,(R Z7250 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5019,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 Z1963 104),(R Z5530 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2936 57),Z6260,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4343,(R Z7701 u88 88),(R u71 Z321 71)⟩,⟨Z1341,(R Z5125 u84 84),Z1341,Z1341⟩,⟨Z2200,(R Z5627 u109 109),Z2200,Z2200⟩,⟨Z3318,Z6660,Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z4559 u109 109),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R u16 Z1609 16),Z5236,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2306,Z5738,Z2306,Z2306⟩,⟨Z3547,(R Z6839 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z811,Z4927,Z811,Z811⟩,⟨Z1793,Z5434,Z1793,Z1793⟩,⟨(R Z2556 u117 117),Z5930,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3757,(R Z6993 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4114,Z7366,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5043 u117 117),Z1108,Z1108⟩,⟨(R u104 Z2058 104),(R Z5554 u93 93),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2961 121),(R Z6400 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4405 u93 93) u117 117),(R Z7751 u28 28),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1379,(R Z5146 u84 84),Z1379,Z1379⟩,⟨Z2233,Z5656,Z2233,Z2233⟩,⟨Z3372,Z6732,Z3372,Z3372⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4616,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1678 1),Z5256,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2364 62),Z5768,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3610,(R Z6868 u119 119),Z3610,Z3610⟩⟩,⟨⟨Z859,Z4960,Z859,Z859⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5456 u109 109),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2632,Z6008,Z2632,Z2632⟩,⟨Z3792,Z7046,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R Z7128 u28 28),(R u1 Z15 1)⟩,⟨Z942,Z4984,Z942,Z942⟩,⟨Z1873,(R Z5486 u109 109),Z1873,Z1873⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6116,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4174 u84 84) u117 117),(R Z7591 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z5090 u84 84),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u121 Z2112 121),Z5591,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),(R Z6492 u119 119),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4462,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,(R Z5176 u84 84),Z1464,Z1464⟩,⟨Z2254,(R (R Z5683 u109 109) u117 117),Z2254,Z2254⟩,⟨Z3469,Z6757,Z3469,Z3469⟩⟩,⟨⟨Z705,Z4675,Z705,Z705⟩,⟨Z1735,Z5283,Z1735,Z1735⟩,⟨Z2423,Z5809,Z2423,Z2423⟩,⟨Z3665,Z6905,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,Z7203,(R u65 Z31 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5004 u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1931,(R Z5515 u93 93),Z1931,Z1931⟩,⟨(R u62 Z2781 62),Z6200,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z296,Z4246,(R Z7648 u28 28),Z296⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5110 u84 84) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2171,Z5611,Z2171,Z2171⟩,⟨(R u62 Z3193 62),Z6580,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u12 Z503 12),Z4506,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u63 Z1566 63),(R Z5222 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2280,Z5718,Z2280,Z2280⟩,⟨Z3515,Z6811,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z751 71),(R Z4912 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1761,(R Z5420 u93 93),Z1761,Z1761⟩,⟨(R u104 Z2491 104),Z5845,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3719,(R Z6961 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,Z7268,(R u65 Z65 65)⟩,⟨Z1079,(R Z5025 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z5537 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z6280,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4362,(R Z7719 u88 88),(R u71 Z326 71)⟩,⟨(R Z1362 u28 28),(R (R Z5130 u84 84) u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2210,Z5633,Z2210,Z2210⟩,⟨Z3322,(R Z6708 u119 119),Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),Z4571,(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z5240,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R Z2316 u61 61),(R Z5748 u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3574,(R Z6845 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z823 1),Z4931,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1813,Z5438,Z1813,Z1813⟩,⟨(R Z2582 u52 52),Z5960,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3763,Z7003,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4122 u84 84),Z7497,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5052 u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u104 Z2067 104),(R (R Z5561 u93 93) u109 109),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6416,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4415 u93 93),(R (R Z7767 u28 28) u119 119),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1389,(R Z5152 u84 84),Z1389,Z1389⟩,⟨Z2238,Z5661,Z2238,Z2238⟩,⟨Z3382,(R Z6738 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u16 Z654 16),(R Z4630 u109 109),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u65 Z1695 65),Z5261,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2370,Z5774,Z2370,Z2370⟩,⟨Z3615,Z6884,Z3615,Z3615⟩⟩,⟨⟨(R Z885 u26 26),(R Z4966 u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z1849 104),(R Z5465 u109 109),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2637 u52 52),Z6032,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3806,(R Z7058 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7139,(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z4989,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,Z5492,Z1893,Z1893⟩,⟨Z2722,(R Z6132 u28 28),Z2722,Z2722⟩⟩,⟨⟨Z247,(R Z4183 u84 84),Z7597,Z247⟩,⟨Z1199,(R Z5096 u84 84),Z1199,Z1199⟩,⟨(R u121 Z2125 121),Z5596,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),(R Z6508 u88 88),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 Z472 90),Z4476,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1472 u61 61),(R Z5185 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u12 Z2258 12),(R Z5689 u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3488,(R Z6763 u119 119),Z3488,Z3488⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4695 u117 117),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1744,(R (R Z5288 u109 109) u117 117),Z1744,Z1744⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z5819 u109 109) u117 117),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3672,Z6919,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z35,(R Z4050 u84 84),(R Z7217 u28 28),Z35⟩,⟨Z1041,(R Z5008 u117 117),Z1041,Z1041⟩,⟨(R Z1948 u40 40),(R Z5521 u93 93),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2836 63),Z6220,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4319,Z7663,(R u7 Z308 7)⟩,⟨(R u90 Z1317 90),(R Z5116 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2180,(R Z5617 u109 109),Z2180,Z2180⟩,⟨(R u63 Z3228 63),(R Z6600 u119 119),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4524 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1600 u93 93),(R Z5226 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2291 u76 76),(R Z5726 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3525,(R Z6817 u119 119),Z3525,Z3525⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z4916 u84 84),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1765,(R Z5424 u93 93),Z1765,Z1765⟩,⟨(R u57 Z2512 57),(R Z5864 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3737,Z6973,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4095,Z7308,(R u65 Z69 65)⟩,⟨Z1088,(R Z5031 u109 109),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R (R Z5543 u93 93) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6356,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4376 u93 93),(R Z7734 u28 28),(R u71 Z330 71)⟩,⟨(R Z1366 u28 28),(R (R Z5134 u84 84) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2220,(R Z5639 u117 117),Z2220,Z2220⟩,⟨Z3328,Z6717,Z3328,Z3328⟩⟩,⟨⟨Z609,(R Z4590 u109 109),Z609,Z609⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),Z5245,(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R Z2321 u61 61),Z5756,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3579,Z6852,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z843 65),(R Z4952 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,Z5444,Z1817,Z1817⟩,⟨(R u116 Z2589 116),Z5980,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3780,Z7018,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4134 u84 84) u93 93),(R Z7518 u88 88),(R u12 Z161 12)⟩,⟨(R u7 Z1135 7),(R Z5061 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5567 u93 93),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6436,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4430,Z7799,(R u1 Z392 1)⟩,⟨Z1393,(R Z5159 u84 84),Z1393,Z1393⟩,⟨Z2242,Z5666,Z2242,Z2242⟩,⟨Z3388,Z6742,Z3388,Z3388⟩⟩,⟨⟨(R u16 Z663 16),(R Z4642 u109 109),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u65 Z1703 65),Z5266,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2391 126),(R Z5789 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3632,Z6889,Z3632,Z3632⟩⟩,⟨⟨(R u90 Z907 90),(R Z4970 u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u116 Z1854 116),(R Z5469 u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2647 116),Z6052,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3824,Z7064,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,Z7146,(R u65 Z23 65)⟩,⟨Z969,(R Z4994 u109 109),Z969,Z969⟩,⟨(R Z1919 u109 109),Z5501,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2735,Z6156,Z2735,Z2735⟩⟩,⟨⟨Z270,Z4208,Z7614,Z270⟩,⟨(R Z1207 u56 56),(R (R Z5102 u84 84) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2145,Z5601,Z2145,Z2145⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6532 u88 88) u119 119),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z484,(R Z4483 u109 109),Z484,Z484⟩,⟨(R u62 Z1510 62),Z5210,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2262 12),Z5696,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3501,(R Z6796 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R Z4716 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1752,Z5296,Z1752,Z1752⟩,⟨Z2454,(R Z5826 u109 109),Z2454,Z2454⟩,⟨Z3706,Z6924,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4069,Z7229,(R u1 Z40 1)⟩,⟨Z1049,Z5014,Z1049,Z1049⟩,⟨(R u104 Z1952 104),(R Z5525 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u63 Z2842 63),Z6244,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4334,(R (R Z7690 u28 28) u88 88),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5120 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),(R Z5621 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6632,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z545,Z4535,Z545,Z545⟩,⟨(R Z1604 u127 127),(R Z5230 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2297,Z5732,Z2297,Z2297⟩,⟨Z3531,Z6825,Z3531,Z3531⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z4923 u93 93),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1787,(R Z5429 u93 93),Z1787,Z1787⟩,⟨(R u121 Z2541 121),Z5898,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3743,Z6979,Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z88,Z4103,(R Z7353 u28 28),Z88⟩,⟨Z1098,Z5037,Z1098,Z1098⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5547 u93 93) u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2957 121),Z6368,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R (R Z4391 u93 93) u109 109),(R Z7741 u28 28),Z334⟩,⟨Z1373,(R Z5141 u84 84),Z1373,Z1373⟩,⟨Z2224,(R Z5648 u117 117),Z2224,Z2224⟩,⟨Z3339,(R Z6721 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z623,(R Z4606 u117 117),Z623,Z623⟩,⟨(R u1 Z1668 1),Z5251,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2356 62),(R Z5762 u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3594,Z6860,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z851 65),Z4956,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,Z5448,Z1827,Z1827⟩,⟨(R (R Z2611 u118 118) u122 122),Z5996,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3786,(R Z7042 u88 88),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4154 u84 84),Z7561,(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5065 u84 84) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z5573 u93 93) u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6456 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4438 u109 109),Z7819,(R u65 Z415 65)⟩,⟨(R u90 Z1433 90),(R (R Z5165 u84 84) u109 109),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u12 Z2246 12),(R Z5672 u109 109),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3427,Z6748,Z3427,Z3427⟩⟩,⟨⟨Z685,Z4651,Z685,Z685⟩,⟨Z1718,Z5271,Z1718,Z1718⟩,⟨Z2401,(R Z5794 u109 109),Z2401,Z2401⟩,⟨Z3645,Z6893,Z3645,Z3645⟩⟩,⟨⟨(R Z913 u84 84),(R Z4974 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1858 116),Z5475,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2659,Z6068,Z2659,Z2659⟩,⟨Z3835,Z7100,Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39089 ok39089)
