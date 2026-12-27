import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s27608 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7896107269240841109532) (lf 548869) (lf 548869)) (node (lf 34638576050203) (lf 918844280247222330) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287955625001034) (lf 138002668584986) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3457325) (lf 972886377069330494) (lf 3457325) (lf 3457325))) (node (node (lf 385041) (lf 126450682773544) (lf 385041) (lf 385041)) (node (lf 8412634141899923931268) (lf 1035944469373550656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 7674476113383164837896) (lf 15906676933) (lf 15906676933)) (lf 3408225)) (node (node (lf 15235063971) (lf 94564040261676) (lf 15235063971) (lf 15235063971)) (node (lf 59928551710789) (lf 8265105227498765598796) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105553) (lf 891789696731136012) (lf 2105553) (lf 2105553)) (lf 85769020735499)) (node (node (lf 97318390292645) (lf 1035927976698921014) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 9150621011627589025888) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056413) (lf 828759099465662500) (lf 2056413) (lf 2056413)) (lf 1026943867054456843))) (node (node (node (lf 4630585349) (lf 8486457122796149047324) (lf 4630585349) (lf 4630585349)) (node (lf 34638576148527) (lf 116554273030202) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305045) (lf 1130514568285077542) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 972888576495386698) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 1008916274136809512) (lf 1220629) (lf 1220629)) (node (lf 126458200121538) (lf 123152416636992) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407143297191) (lf 7305649318299359805448) (lf 131407143297191) (lf 131407143297191)) (lf 3359083)) (node (node (lf 15369281669) (lf 7527172396562072010796) (lf 15369281669) (lf 15369281669)) (node (lf 8707854109071898132620) (lf 1117004865827848268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 972878683977744396) (lf 2023651) (lf 2023651)) (lf 963864884028997643)) (node (node (lf 7449468971) (lf 900819987072614454) (lf 7449468971) (lf 7449468971)) (node (lf 118761685926086) (lf 1130500272620437512) (lf 118761685926086) (lf 118761685926086)) (node (lf 3293443) (lf 882806693175001126) (lf 3293443) (lf 3293443)) (lf 85767947091996))) (node (node (node (lf 73735) (lf 9150593952646429409308) (lf 73735) (lf 73735)) (node (lf 13624713411) (lf 136347495645242) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1130522265537675312) (lf 53332690018385) (lf 53332690018385)) (lf 3408201)) (node (node (lf 5972860937) (lf 1035944469373550632) (lf 5972860937) (lf 5972860937)) (node (lf 13490512069) (lf 7896161336625625464904) (lf 13490512069) (lf 13490512069)) (node (lf 13355938164705535279146) (lf 7969786148149640167432) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3408249)) (node (node (lf 26940786663461) (lf 7896161321232462676012) (lf 26940786663461) (lf 26940786663461)) (node (lf 101553310987325458780586000) (lf 8486529211176512684116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 891794096388620308) (lf 8121147447) (lf 8121147447)) (lf 109955995140107)) (node (node (lf 1466531) (lf 8486457137089800208438) (lf 1466531) (lf 1466531)) (node (lf 53332287332425) (lf 137998105034764) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 792726997066711082) (lf 3244303) (lf 3244303)) (lf 819740897981153308))) (node (node (node (lf 352267) (lf 100059853537320) (lf 352267) (lf 352267)) (node (lf 97926681079912863791333380) (lf 1026930672914726976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806307) (lf 1130517868967493702) (lf 6778806307) (lf 6778806307)) (lf 3473749)) (node (node (lf 10537312397) (lf 1117018059967332392) (lf 10537312397) (lf 10537312397)) (node (lf 58829979639883) (lf 8412724213885960978504) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 7674737322161552801800) (lf 1957999) (lf 1957999)) (lf 3383707)) (node (node (lf 1409195) (lf 8412724198492798189612) (lf 1409195) (lf 1409195)) (node (lf 14295916691) (lf 1035945569153761366) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 936857579513495574) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1035940071326973963)) (node (node (lf 65424633159703) (lf 9150593966940080570422) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622493385) (lf 138000520839190) (lf 123709622493385) (lf 123709622493385)) (node (lf 3490077) (lf 114361557975102) (lf 3490077) (lf 3490077)) (lf 1008892084880883740)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805694495195164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11584834534455803985946) (lf 1008916274136809530) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765570287405265141786) (lf 1130500274499485732) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3408183) (lf 1071975465952673854) (lf 3408183) (lf 3408183))) (node (node (lf 5435957261) (lf 112155286831144) (lf 5435957261) (lf 5435957261)) (node (lf 47833655337027) (lf 1008923970718318656) (lf 47833655337027) (lf 47833655337027)) (node (lf 1892455) (lf 7674512142180183867400) (lf 1892455) (lf 1892455)) (lf 3539297)) (node (node (lf 12013887651) (lf 94565114003500) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114947140) (lf 1008918473160212556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153052362329948336) (lf 7969732107153134878732) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 112155286634507)) (node (node (lf 130304007577741) (lf 918834384642506806) (lf 130304007577741) (lf 130304007577741)) (node (lf 972894631594852500) (lf 1117019159479009382) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140754267504860) (lf 936849888569327652) (lf 140754267504860) (lf 140754267504860)) (lf 1035953265466703883))) (node (node (node (lf 4630683653) (lf 8265105201110486532124) (lf 4630683653) (lf 4630683653)) (node (lf 1441187619047702576) (lf 116555346772026) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832803997) (lf 1130511270018580522) (lf 14832803997) (lf 14832803997)) (lf 3473729)) (node (node (lf 14295408787) (lf 1117002666804314152) (lf 14295408787) (lf 14295408787)) (node (lf 40136939708425) (lf 1117018059967332416) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040039) (lf 747672309095251976) (lf 2040039) (lf 2040039)) (lf 3506539)) (node (node (lf 30239724216359) (lf 8265042159511796252716) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465223) (lf 8486466160781729382484) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 972854491634925580) (lf 2056403) (lf 2056403)) (lf 1116987273641295883)) (node (node (lf 1450033) (lf 900819988146356278) (lf 1450033) (lf 1450033)) (node (lf 135254360342726) (lf 1130512367248523272) (lf 135254360342726) (lf 135254360342726)) (node (lf 3514795) (lf 972878685722574886) (lf 3514795) (lf 3514795)) (lf 1116978477548240924))) (node (node (node (lf 1122313) (lf 9150620974244193681436) (lf 1122313) (lf 1122313)) (node (lf 14161600707) (lf 1117015860944044090) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401323098192) (lf 138003206307928) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3293515)) (node (node (lf 153937533632520) (lf 1035945568885194792) (lf 153937533632520) (lf 153937533632520)) (node (lf 13490512009) (lf 8486457146985404858440) (lf 13490512009) (lf 13490512009)) (node (lf 7315742821) (lf 936849886690279432) (lf 7315742821) (lf 7315742821)) (lf 3506553)) (node (node (lf 1333091880732508196) (lf 8486457131592242069548) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 123709085556937) (lf 1117009263874359380) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798679) (lf 792723697592205334) (lf 7986798679) (lf 7986798679)) (lf 123151745286155)) (node (node (lf 12416606373) (lf 8265105215404137693238) (lf 12416606373) (lf 12416606373)) (node (lf 5973385289) (lf 137998105296908) (lf 5973385289) (lf 5973385289)) (node (lf 3162391) (lf 101166881423408) (lf 3162391) (lf 3162391)) (lf 7822239228152575868956))) (node (node (node (lf 80999653353768227677749252) (lf 100061598367784) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125907840311491) (lf 954875276826345536) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 1130534361910591562) (lf 15369789603) (lf 15369789603)) (lf 3408215)) (node (node (lf 120956816359564) (lf 819749694476828716) (lf 120956816359564) (lf 120956816359564)) (node (lf 99740291233317385855918090) (lf 8486529204579442917448) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 936823495592640520) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506559)) (node (node (lf 26941055131685) (lf 1026915280154820652) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 123152416637018) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 101166210138138) (lf 16712130745) (lf 16712130745)) (lf 1035944469373550603)) (node (node (lf 101717107957927) (lf 1035927976967716918) (lf 101717107957927) (lf 101717107957927)) (node (lf 9150593986187843240136) (lf 138002668584982) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3309863) (lf 891820490707484740) (lf 3309863) (lf 3309863)) (lf 900805692213428252)))) (node (node (node (node (lf 1335443) (lf 918820091930968092) (lf 1335443) (lf 1335443)) (node (lf 4094124061) (lf 1117002666804314170) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 1130514568150859812) (lf 6241869901) (lf 6241869901)) (node (lf 3359035) (lf 7969930296323065118788) (lf 3359035) (lf 3359035))) (node (node (lf 1543675923) (lf 125351036977192) (lf 1543675923) (lf 1543675923)) (node (lf 98531217821735768159698950) (lf 1117010363385823296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400238163494748198) (lf 891787497707847688) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457381)) (node (node (lf 55528357437477) (lf 954857684640202796) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082829) (lf 1117004865827717196) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 7453250294686092181516) (lf 974947) (lf 974947)) (lf 126450682626059)) (node (node (lf 1062944631225090188) (lf 1008906378532094006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775721031) (lf 16845283422) (lf 52232775721031) (lf 52232775721031)) (node (lf 210014640652382) (lf 7674737337554715590692) (lf 210014640652382) (lf 210014640652382)) (lf 1117019159478976523))) (node (node (node (lf 11074084997) (lf 1008892084881145884) (lf 11074084997) (lf 11074084997)) (node (lf 1597507) (lf 1026938369496236090) (lf 1597507) (lf 1597507)) (node (lf 6510338139) (lf 138000118562858) (lf 6510338139) (lf 6510338139)) (lf 3178821)) (node (node (lf 14295408773) (lf 1026932871938015272) (lf 14295408773) (lf 14295408773)) (node (lf 48933703852101) (lf 7822338331533634011208) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876169) (lf 7969741112153366380552) (lf 1876169) (lf 1876169)) (lf 3342703)) (node (node (lf 88859811120685952419553286) (lf 9150485875051465343020) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 1026937269984641108) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 101165002375188) (lf 1728691) (lf 1728691)) (lf 4295442443)) (node (node (lf 35737416572945) (lf 8265060179407863906358) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426882133) (lf 137997836861448) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 936839987327385638) (lf 3227913) (lf 3227913)) (lf 7379472334386467536924))) (node (node (node (lf 79791760605864921497911300) (lf 94562295316520) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8338874188302428700867) (lf 126450951569466) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345441489) (lf 114357061681214) (lf 141302345441489) (lf 141302345441489)) (lf 3178833)) (node (node (lf 10404369013426366930954) (lf 126450683035688) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 13490495625) (lf 8265105225299742343240) (lf 13490495625) (lf 13490495625)) (node (lf 7315693613) (lf 936823494652968968) (lf 7315693613) (lf 7315693613)) (lf 3375485)) (node (node (lf 1400875) (lf 8412679162496524402732) (lf 1400875) (lf 1400875)) (node (lf 123159329734856) (lf 117654858448982) (lf 123159329734856) (lf 123159329734856)) (node (lf 16712130775) (lf 792726996127137814) (lf 16712130775) (lf 16712130775)) (lf 7114063879)) (node (node (lf 12349489316) (lf 9150548930943806783542) (lf 12349489316) (lf 12349489316)) (node (lf 8120967257) (lf 1130496974890811412) (lf 8120967257) (lf 8120967257)) (node (lf 3490073) (lf 7305793455477668479024) (lf 3490073) (lf 3490073)) (lf 8412535038512355262492))) (node (node (node (lf 112710479093893) (lf 1116992771199516712) (lf 112710479093893) (lf 112710479093893)) (node (lf 125908377215173) (lf 1026932871938015296) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 138004682096734) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 2885984291) (lf 8412535047308448284716) (lf 2885984291) (lf 2885984291)) (node (lf 1671371) (lf 1117002666804592712) (lf 1671371) (lf 1671371)) (node (lf 2105583) (lf 76967558955020) (lf 2105583) (lf 2105583)) (lf 85765799510027)) (node (node (lf 59926403964965) (lf 100059853570102) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974726248130400632900) (lf 1117018059967332442) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16711884985) (lf 111055640969242) (lf 16711884985) (lf 16711884985)) (lf 1035945568885194763)) (node (node (lf 135252279746738) (lf 116553870213178) (lf 135252279746738) (lf 135252279746738)) (node (lf 1117015867454570696) (lf 137999849668634) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3457321) (lf 972886383511928902) (lf 3457321) (lf 3457321)) (lf 85767947288604)))) (node (node (node (node (lf 1089541) (lf 9150503880653881835548) (lf 1089541) (lf 1089541)) (node (lf 35738356244535) (lf 1026932871938015290) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321693) (lf 1130500274633703462) (lf 6510321693) (lf 6510321693)) (node (lf 3522875) (lf 7969930297422576746566) (lf 3522875) (lf 3522875))) (node (node (lf 5570256915) (lf 918844280247222312) (lf 5570256915) (lf 5570256915)) (node (lf 117661167575234) (lf 7114276928) (lf 117661167575234) (lf 117661167575234)) (node (lf 16040911047) (lf 6272631650169745866760) (lf 16040911047) (lf 16040911047)) (lf 3408231)) (node (node (lf 15369281699) (lf 1026915279751872556) (lf 15369281699) (lf 15369281699)) (node (lf 114912724033677) (lf 8486529206778466173004) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 7305703363693911605260) (lf 811059) (lf 811059)) (lf 94561892663303)) (node (node (lf 4228259887) (lf 1116992771199598646) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151126) (lf 137997836304392) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018081) (lf 828759099599880230) (lf 17249018081) (lf 17249018081)) (lf 85766202261532))) (node (node (node (lf 13221601413) (lf 1116978477548650524) (lf 13221601413) (lf 13221601413)) (node (lf 5033746499) (lf 123151745499194) (lf 5033746499) (lf 5033746499)) (node (lf 6376087631) (lf 1130512369932877872) (lf 6376087631) (lf 6376087631)) (lf 3211591)) (node (node (lf 10256777044238822162438) (lf 963886874261880872) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12101460469257547055112) (lf 8412634141893413404744) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61030211084331) (lf 792708305369038856) (lf 61030211084331) (lf 61030211084331)) (lf 3473779)) (node (node (lf 15436406946) (lf 8412634126500250615852) (lf 15436406946) (lf 15436406946)) (node (lf 7449862223) (lf 8412724220483030745172) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 7305793440084505690132) (lf 958549) (lf 958549)) (lf 126450682773515)) (node (node (lf 1450156) (lf 7896161326730020814902) (lf 1450156) (lf 1450156)) (node (lf 6510288983) (lf 1130493675819008012) (lf 6510288983) (lf 6510288983)) (node (lf 3293453) (lf 7969876236634862157862) (lf 3293453) (lf 3293453)) (lf 8264916049926136627228))) (node (node (node (lf 13422895236) (lf 94564040146984) (lf 13422895236) (lf 13422895236)) (node (lf 55531042054213) (lf 954873077803057216) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214430691536) (lf 138004682096702) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3342675)) (node (node (lf 10478164998020038606868) (lf 123152416636968) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14564270217) (lf 1008916274136957000) (lf 14564270217) (lf 14564270217)) (node (lf 1941677) (lf 7674728314962298044424) (lf 1941677) (lf 1941677)) (lf 3473789)) (node (node (lf 90068884478223274941366282) (lf 1026915279752085548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1008923971389489238) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 118753161887766) (lf 16577650871) (lf 16577650871)) (lf 954873077803057163)) (node (node (lf 12349374612) (lf 1116992771199811638) (lf 12349374612) (lf 12349374612)) (node (lf 136903762043093) (lf 16844537878) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293467) (lf 7969930285327948841008) (lf 3293467) (lf 3293467)) (lf 918820090991296540))) (node (node (node (lf 112160656171140) (lf 116553870164008) (lf 112160656171140) (lf 112160656171140)) (node (lf 125907840311429) (lf 963886874261880896) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 6493884492663606050824) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539291)) (node (node (lf 6644129827) (lf 900814488306401324) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921925) (lf 8412670172889455689804) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040730801) (lf 747674506507796492) (lf 16040730801) (lf 16040730801)) (lf 85767946993675)) (node (node (lf 90673421238059478307651620) (lf 963870381587251254) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510330785941) (lf 8486529217773582450784) (lf 121510330785941) (lf 121510330785941)) (node (lf 761917) (lf 7231871364596804927524) (lf 761917) (lf 761917)) (lf 125351037190155)) (node (node (lf 16711622839) (lf 125351036977210) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278171) (lf 16844832794) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326251) (lf 891820483057057854) (lf 3326251) (lf 3326251)) (lf 85769021030428))))) (node (node (node (node (node (lf 286739) (lf 900805693421453340) (lf 286739) (lf 286739)) (node (lf 32439015923739) (lf 954873077803057210) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765570287955625000986) (lf 16845094938) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3522861) (lf 972891874627551294) (lf 3522861) (lf 3522861))) (node (node (lf 9961593105863934033926) (lf 7114014760) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 8412670170696942895236) (lf 116555346772032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 666607515802435592) (lf 15906676901) (lf 15906676901)) (lf 3440993)) (node (node (lf 11476983971) (lf 1008900880973905964) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 8412679180088710447180) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105521) (lf 909804095509053452) (lf 2105521) (lf 2105521)) (lf 1116978477548142603)) (node (node (lf 97318390292621) (lf 100062672142390) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 1117015860944126048) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105581) (lf 792723698531827748) (lf 2105581) (lf 2105581)) (lf 1035951066443415563))) (node (node (node (lf 1409392645) (lf 954848890023739420) (lf 1409392645) (lf 1409392645)) (node (lf 4228341815) (lf 1008922871206674490) (lf 4228341815) (lf 4228341815)) (node (lf 15101305037) (lf 137999850127398) (lf 15101305037) (lf 15101305037)) (node (lf 3375425) (lf 8781623067663315697738) (lf 3375425) (lf 3375425))) (node (node (lf 5704491029) (lf 1026930672914726952) (lf 5704491029) (lf 5704491029)) (node (lf 1646665) (lf 1117015860944044096) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 7674584199774221926408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391851)) (node (node (lf 1026915284114751620) (lf 7822320301741961707564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 963886874530332756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 936825693676224524) (lf 2023635) (lf 2023635)) (lf 94564040146955)) (node (node (lf 4228243495) (lf 8265042165009354391606) (lf 4228243495) (lf 4228243495)) (node (lf 135254427492562) (lf 138001058430984) (lf 135254427492562) (lf 135254427492562)) (node (lf 3318163) (lf 891813892429758502) (lf 3318163) (lf 3318163)) (lf 1008892084880736284))) (node (node (node (lf 188423) (lf 1026906484061798428) (lf 188423) (lf 188423)) (node (lf 14161584323) (lf 1026943867054456890) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517712) (lf 138000521216048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457353)) (node (node (lf 153933104447496) (lf 116555346772008) (lf 153933104447496) (lf 153933104447496)) (node (lf 119311039013063) (lf 954873078205808712) (lf 119311039013063) (lf 119311039013063)) (node (lf 13355929156955920744490) (lf 101164197068808) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3424633)) (node (node (lf 22542605918217) (lf 954857685043019820) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396576851988690042896) (lf 1026937270387376212) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974951) (lf 7969930269934786052116) (lf 974951) (lf 974951)) (lf 116553870213131)) (node (node (lf 1466515) (lf 954863183674900534) (lf 1466515) (lf 1466515)) (node (lf 66526963769429) (lf 1130511268005314572) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 7969786166841337839658) (lf 3260687) (lf 3260687)) (lf 819740898383806492))) (node (node (node (lf 614411) (lf 900819985864507432) (lf 614411) (lf 614411)) (node (lf 112713432342723) (lf 1035937872303685696) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181492323) (lf 138001997611078) (lf 7181492323) (lf 7181492323)) (lf 3490133)) (node (node (lf 14832345237) (lf 1117019159478976552) (lf 14832345237) (lf 14832345237)) (node (lf 58829979607107) (lf 8486511190180933402696) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960551) (lf 7969885227341442498568) (lf 7449960551) (lf 7449960551)) (lf 3408255)) (node (node (lf 11544125602) (lf 1008900881645305900) (lf 11544125602) (lf 11544125602)) (node (lf 14430134467) (lf 1117010363385987158) (lf 14430134467) (lf 14430134467)) (node (lf 206716307144792) (lf 108857959956502) (lf 206716307144792) (lf 206716307144792)) (lf 112157300195339)) (node (node (lf 11437512784544503578662) (lf 8486529194683838267446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 16844832790) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522845) (lf 118759604551742) (lf 3522845) (lf 3522845)) (lf 1026906483658801180)))) (node (node (node (node (lf 1204357) (lf 9150485866255372320796) (lf 1204357) (lf 1204357)) (node (lf 11584825526706189451290) (lf 1026930672914726970) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1810525) (lf 137999715647524) (lf 1810525) (lf 1810525)) (node (lf 3424567) (lf 7674737355146901635140) (lf 3424567) (lf 3424567))) (node (node (lf 3288473609) (lf 116553870213160) (lf 3288473609) (lf 3288473609)) (node (lf 56630687899719) (lf 1026938369496236096) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 7969660047360073564168) (lf 61029808136231) (lf 61029808136231)) (lf 3375461)) (node (node (lf 15235113123) (lf 1116987273641410604) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114947084) (lf 1026932871938129996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974965) (lf 828753600296828940) (lf 974965) (lf 974965)) (lf 6040125451)) (node (node (lf 130303739076749) (lf 954863182198341686) (lf 130303739076749) (lf 130303739076749)) (node (lf 990909030104334484) (lf 137997837049864) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986864223) (lf 936838887815757860) (lf 7986864223) (lf 7986864223)) (lf 125351439925259))) (node (node (node (lf 4630814725) (lf 8486466129995403804700) (lf 4630814725) (lf 4630814725)) (node (lf 1441187619047702576) (lf 1117009263874179130) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 1130512369530224682) (lf 14832738461) (lf 14832738461)) (lf 3506497)) (node (node (lf 10537312389) (lf 954875276826345512) (lf 10537312389) (lf 10537312389)) (node (lf 48933703852103) (lf 126450951569472) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892553) (lf 7231871349203642138632) (lf 1892553) (lf 1892553)) (lf 3539307)) (node (node (lf 56628540153895) (lf 8412616112101741101100) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 963886875604074580) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 81368021385236) (lf 2056371) (lf 2056371)) (lf 100059450884107)) (node (node (lf 35737416622121) (lf 9150485880549023481910) (lf 35737416622121) (lf 35737416622121)) (node (lf 1777753) (lf 1130514566271811592) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 101166210596902) (lf 3547567) (lf 3547567)) (lf 6715389547731715719196))) (node (node (node (lf 2751602697) (lf 1116978477548781596) (lf 2751602697) (lf 2751602697)) (node (lf 15235342531) (lf 1035953265466703930) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961617) (lf 138001863180350) (lf 123709890961617) (lf 123709890961617)) (lf 3375437)) (node (node (lf 50031738724379) (lf 1117010363385823272) (lf 50031738724379) (lf 50031738724379)) (node (lf 114912455598217) (lf 954873079279550536) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742797) (lf 972878683709308936) (lf 7315742797) (lf 7315742797)) (lf 3539321)) (node (node (lf 1333088032240467976) (lf 954857686116761644) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14027432137) (lf 1008923970718351446) (lf 14027432137) (lf 14027432137)) (node (lf 7986798647) (lf 101166210138134) (lf 7986798647) (lf 7986798647)) (lf 125351036977159)) (node (node (lf 12416606357) (lf 8412679167994082541622) (lf 12416606357) (lf 12416606357)) (node (lf 8120901717) (lf 1130534357749841932) (lf 8120901717) (lf 8120901717)) (node (lf 3227927) (lf 972878686393663536) (lf 3227927) (lf 3227927)) (lf 7896026204447548293148))) (node (node (node (lf 81000833945388945089052676) (lf 1008906378532012072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125908377182403) (lf 963882476215304256) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 138002668699728) (lf 15504007363) (lf 15504007363)) (lf 3424599)) (node (node (lf 1843357) (lf 7379517379178834346028) (lf 1843357) (lf 1843357)) (node (lf 99740291233317385788735498) (lf 1026930673317609544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958118) (lf 8781587002582412951560) (lf 1958118) (lf 1958118)) (lf 3539327)) (node (node (lf 26941055131661) (lf 9150611975841031946284) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995625029) (lf 1117015860944044122) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018073) (lf 882798990016725018) (lf 17249018073) (lf 17249018073)) (lf 116555346771979)) (node (node (lf 135802102669479) (lf 1116992771199942710) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905638600) (lf 16845094934) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3375401) (lf 936856486981271620) (lf 3375401) (lf 3375401)) (lf 918820090991345692)))) (node (node (node (node (lf 1597587) (lf 8265060165114212745244) (lf 1597587) (lf 1597587)) (node (lf 4362575917) (lf 954875276826345530) (lf 4362575917) (lf 4362575917)) (node (lf 6241869853) (lf 137999715909668) (lf 6241869853) (lf 6241869853)) (node (lf 3391803) (lf 936856480941473860) (lf 3391803) (lf 3391803))) (node (node (lf 1812111379) (lf 126450682822696) (lf 1812111379) (lf 1812111379)) (node (lf 118210990497987) (lf 123151745499200) (lf 118210990497987) (lf 118210990497987)) (node (lf 13208400242012120989734) (lf 936823494652641288) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3506533)) (node (node (lf 55528357404677) (lf 963864884029161516) (lf 55528357404677) (lf 55528357404677)) (node (lf 130305886871749) (lf 8412724216084984234060) (lf 130305886871749) (lf 130305886871749)) (node (lf 974931) (lf 7969759128750899150860) (lf 974931) (lf 974931)) (lf 7113867275)) (node (node (lf 1062946280693858444) (lf 1026920777310011446) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775720983) (lf 1130480481410842632) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640652350) (lf 7969930278730879074340) (lf 210014640652350) (lf 210014640652350)) (lf 774704900767809564))) (node (node (node (lf 13221568645) (lf 1026906483659063324) (lf 13221568645) (lf 13221568645)) (node (lf 4765294659) (lf 1035945568885194810) (lf 4765294659) (lf 4765294659)) (node (lf 6510338135) (lf 1130534359763107882) (lf 6510338135) (lf 6510338135)) (lf 3195205)) (node (node (lf 954848892909928580) (lf 1035940071326973992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 44535120437257) (lf 7896125307828606435400) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711983305) (lf 6494019600652427411464) (lf 16711983305) (lf 16711983305)) (lf 3482023)) (node (node (lf 88859811120685952352403462) (lf 7822338316140471222316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1035944469373599828) (lf 7449731147) (lf 7449731147)) (node (lf 1126035161941164210) (lf 936849887495585812) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 116553870163979)) (node (node (lf 91880723694654925561987088) (lf 8412634131997808754742) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5973401685) (lf 1130534357481406472) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 972868784883220518) (lf 3326217) (lf 3326217)) (lf 7527046286976412385308))) (node (node (node (lf 1122436) (lf 900814488306286632) (lf 1122436) (lf 1122436)) (node (lf 1613893) (lf 1117019159478976570) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 138002668585022) (lf 15101272273) (lf 15101272273)) (lf 3211601)) (node (node (lf 10404369013426299748362) (lf 7114276904) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 14564335817) (lf 8412679177889687191624) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 972852292208803848) (lf 7315497005) (lf 7315497005)) (lf 3391869)) (node (node (lf 58827831877675) (lf 8486466138791496826924) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 1117010363385856086) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 12348538902) (lf 16712130743) (lf 16712130743)) (lf 7114063883)) (node (node (lf 12349489300) (lf 1008906378532306998) (lf 12349489300) (lf 12349489300)) (node (lf 8120901705) (lf 1130500273425743892) (lf 8120901705) (lf 8120901705)) (node (lf 3522841) (lf 7674728336952530599984) (lf 3522841) (lf 3522841)) (lf 9150404801462079504412))) (node (node (node (lf 112711552835717) (lf 4295442472) (lf 112711552835717) (lf 112711552835717)) (node (lf 117111478853765) (lf 1035940071326974016) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134604257418382426180) (lf 630578716367486984) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440987)) (node (node (lf 6644080675) (lf 819749697295401004) (lf 6644080675) (lf 6644080675)) (node (lf 13691871426) (lf 7896161338824648720460) (lf 13691871426) (lf 13691871426)) (node (lf 1958097) (lf 738667307118805004) (lf 1958097) (lf 1958097)) (lf 85766202163211)) (node (node (lf 26941055082509) (lf 900819985864540214) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632852) (lf 126450951569498) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410315055288) (lf 114354578505754) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 117654858416139)) (node (node (lf 1107986675685277862) (lf 117653516058682) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1117015867454554312) (lf 138000118136858) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522857) (lf 972891881070067792) (lf 3522857) (lf 3522857)) (lf 1008892084880932892)))) (node (node (node (node (lf 872488965) (lf 954848888949997596) (lf 872488965) (lf 872488965)) (node (lf 4362592315) (lf 112157300195386) (lf 4362592315) (lf 4362592315)) (node (lf 6241820749) (lf 138001058676774) (lf 6241820749) (lf 6241820749)) (node (lf 3244351) (lf 936857580453101638) (lf 3244351) (lf 3244351))) (node (node (lf 12013707411) (lf 954873077803057192) (lf 12013707411) (lf 12013707411)) (node (lf 126457260597442) (lf 136347495645248) (lf 126457260597442) (lf 126457260597442)) (node (lf 16040911015) (lf 6493992579054663139336) (lf 16040911015) (lf 16040911015)) (lf 3424615)) (node (node (lf 11611185285) (lf 1035922479140831276) (lf 11611185285) (lf 11611185285)) (node (lf 121510062301325) (lf 1026932872340865100) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 7453277316283856453644) (lf 679987) (lf 679987)) (lf 94562295316491)) (node (node (lf 7449485359) (lf 7527172402059630149686) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748167) (lf 1130493675550572552) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105569) (lf 792724798043455526) (lf 2105569) (lf 2105569)) (lf 900805692213231644))) (node (node (node (lf 11074183301) (lf 8412724189696705167388) (lf 11074183301) (lf 11074183301)) (node (lf 5570650179) (lf 125351037190202) (lf 5570650179) (lf 5570650179)) (node (lf 12913153249393756520526) (lf 1130514568956166192) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3227975)) (node (node (lf 1543675913) (lf 116554273030184) (lf 1543675913) (lf 1543675913)) (node (lf 12101460473106039078920) (lf 8486421118188385828936) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 61030076604459) (lf 7231916385199915925512) (lf 61030076604459) (lf 61030076604459)) (lf 3506547)) (node (node (lf 126456052375714) (lf 8486421102795223040044) (lf 126456052375714) (lf 126456052375714)) (node (lf 1712209) (lf 8486511196778003169364) (lf 1712209) (lf 1712209)) (node (lf 991351) (lf 7674728321559367811092) (lf 991351) (lf 991351)) (lf 7114014731)) (node (node (lf 1466419) (lf 954863182601158710) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1130496974353940492) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 7969885243834116915238) (lf 3326221) (lf 3326221)) (lf 8412490002516081475612))) (node (node (node (lf 1638537) (lf 1035922479140667432) (lf 1638537) (lf 1638537)) (node (lf 55531042086981) (lf 963880277192015936) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 138001863393348) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 10478164998020038606860) (lf 1117015860944044072) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7969930299079227113608) (lf 1035937872303833160) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676941) (lf 7969876220142187741192) (lf 15906676941) (lf 15906676941)) (lf 3506557)) (node (node (lf 90068884532267570048622602) (lf 1035922479141044268) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102157552558725185994768402) (lf 9150593984532266614870) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 891820483057057814) (lf 2039929) (lf 2039929)) (lf 1035937872303685643)) (node (node (lf 1499191) (lf 8412724203990356328502) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 137999715434518) (lf 123709622509769) (lf 123709622509769)) (node (lf 3375389) (lf 972874282844225584) (lf 3375389) (lf 3375389)) (lf 954848888547131420))) (node (node (node (lf 112161729912964) (lf 6040272936) (lf 112161729912964) (lf 112161729912964)) (node (lf 125908377182341) (lf 116554273030208) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418382180388) (lf 7231754255613330292744) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3211615)) (node (node (lf 11208532131) (lf 918828887084318764) (lf 11208532131) (lf 11208532131)) (node (lf 59928820162635) (lf 8486457149184428113996) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941713) (lf 765688905285713932) (lf 1941713) (lf 1941713)) (lf 1008892084880637963)) (node (node (lf 90673421238059478307651596) (lf 100061598400566) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117112149942421) (lf 1026943867457142880) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711431637323710524) (lf 7969741127546529169444) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 126450683035659)) (node (node (lf 16644513974) (lf 126450682822714) (lf 16644513974) (lf 16644513974)) (node (lf 51133398212635) (lf 138001863180314) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375405) (lf 936856480001851454) (lf 3375405) (lf 3375405)) (lf 1116978477548437532))))) (node (node (node (node (node (lf 548883) (lf 8265042150715703230492) (lf 548883) (lf 548883)) (node (lf 11584834534455804051498) (lf 963880277192015930) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12765570287955624935450) (lf 138004682096666) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178801) (lf 114355518177342) (lf 3178801) (lf 3178801))) (node (node (lf 1140957193) (lf 136347495383080) (lf 1140957193) (lf 1140957193)) (node (lf 8412670172896167501956) (lf 1117009263874179136) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369543845) (lf 7231790284410349322248) (lf 15369543845) (lf 15369543845)) (lf 3490145)) (node (node (lf 12013854883) (lf 1026915279751823404) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 963882477557563468) (lf 44535388872717) (lf 44535388872717)) (node (lf 1712305) (lf 972854491231764492) (lf 1712305) (lf 1712305)) (lf 100059182333963)) (node (node (lf 130303739125901) (lf 1116992771199549494) (lf 130303739125901) (lf 130303739125901)) (node (lf 990910679573217476) (lf 9150621013826612281444) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2105565) (lf 7969786163542802956324) (lf 2105565) (lf 2105565)) (lf 123152416636939))) (node (node (node (lf 2483134469) (lf 9150539909450900865052) (lf 2483134469) (lf 2483134469)) (node (lf 11732417495893935570990) (lf 1026937269984591930) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15101304989) (lf 1130500274902138922) (lf 15101304989) (lf 15101304989)) (node (lf 3408193) (lf 8781623070961850581072) (lf 3408193) (lf 3408193))) (node (node (lf 10537312403) (lf 1035937872303685672) (lf 10537312403) (lf 10537312403)) (node (lf 44535120453701) (lf 1035953265466703936) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 7969732104954111623176) (lf 1892581) (lf 1892581)) (lf 3441003)) (node (node (lf 1368103) (lf 7896107278036934131756) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 8265105231896812109908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 972854491232059404) (lf 2023603) (lf 2023603)) (lf 1008900880973791243)) (node (node (lf 7449468967) (lf 8412616117599299239990) (lf 7449468967) (lf 7449468967)) (node (lf 1108004270019068102) (lf 137997836599304) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326211) (lf 909828290939273254) (lf 3326211) (lf 3326211)) (lf 1035913683047612444))) (node (node (node (lf 319495) (lf 9150611967044938924060) (lf 319495) (lf 319495)) (node (lf 15235326147) (lf 1035951066443415610) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457348696) (lf 1130534360165761072) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490121)) (node (node (lf 153937533648916) (lf 1117009263874179112) (lf 153937533648916) (lf 153937533648916)) (node (lf 14027399367) (lf 8265096218100487585864) (lf 14027399367) (lf 14027399367)) (node (lf 13355938164155175485482) (lf 882806691161735176) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3449251)) (node (node (lf 26940786663433) (lf 8265096202707324796972) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396644407632502292496) (lf 9150611997831264501844) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974935) (lf 8781623037976501747732) (lf 974935) (lf 974935)) (lf 117653516058635)) (node (node (lf 12282388643) (lf 9150539923744552026166) (lf 12282388643) (lf 12282388643)) (node (lf 6510288981) (lf 1130512367516958732) (lf 6510288981) (lf 6510288981)) (node (lf 3293455) (lf 972878685991010346) (lf 3293455) (lf 3293455)) (lf 7379517370382741323804))) (node (node (node (lf 1155085) (lf 918834384642424872) (lf 1155085) (lf 1155085)) (node (lf 117111478853827) (lf 109958276907072) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 1130534361642156102) (lf 15504023779) (lf 15504023779)) (lf 3539285)) (node (node (lf 14832345229) (lf 136347495776296) (lf 14832345229) (lf 14832345229)) (node (lf 99739700883462732043010058) (lf 1008916274808094792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927759) (lf 891787499318853640) (lf 7449927759) (lf 7449927759)) (lf 3441023)) (node (node (lf 1400994) (lf 9150593961442522431532) (lf 1400994) (lf 1400994)) (node (lf 14430134419) (lf 1026943867054456922) (lf 14430134419) (lf 14430134419)) (node (lf 17249018103) (lf 972891874627551254) (lf 17249018103) (lf 17249018103)) (lf 116554273030155)) (node (node (lf 11437512784544503578646) (lf 1026920777712959542) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 138001997414422) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162407) (lf 12348801086) (lf 3162407) (lf 3162407)) (lf 85769020981276)))) (node (node (node (node (lf 1335429) (lf 7822338307344378200092) (lf 1335429) (lf 1335429)) (node (lf 4362575931) (lf 1035937872303685690) (lf 4362575931) (lf 4362575931)) (node (lf 6510321755) (lf 1130511269615927332) (lf 6510321755) (lf 6510321755)) (node (lf 3506487) (lf 7969885260326791331908) (lf 3506487) (lf 3506487))) (node (node (lf 5435957257) (lf 117653516058664) (lf 5435957257) (lf 5435957257)) (node (lf 98530627489893313900199942) (lf 1035945568885194816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219142) (lf 74770951618568) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391845)) (node (node (lf 1351717) (lf 900814488306450476) (lf 1351717) (lf 1351717)) (node (lf 100344827939107644646129676) (lf 1035940071327088716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958563) (lf 7453232280287582666764) (lf 958563) (lf 958563)) (lf 125351036780551)) (node (node (lf 1062946280693907620) (lf 963870381587300406) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990910679573102740) (lf 137998105485324) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986864191) (lf 7305793448880598712356) (lf 7986864191) (lf 7986864191)) (lf 1117018059967332363))) (node (node (node (lf 9463472261) (lf 963856089278496796) (lf 9463472261) (lf 9463472261)) (node (lf 175926223028284) (lf 117653784674362) (lf 175926223028284) (lf 175926223028284)) (node (lf 1008927826794610844) (lf 1130514568553513002) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3522881)) (node (node (lf 117108525670533) (lf 112156226453544) (lf 117108525670533) (lf 117108525670533)) (node (lf 44535120453641) (lf 1117019159478976576) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999689) (lf 7305658325498614562824) (lf 16711999689) (lf 16711999689)) (lf 3285391)) (node (node (lf 88858040197222780681601030) (lf 8486403088396713525292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 9150548947436481200212) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 909808493555564564) (lf 1859795) (lf 1859795)) (lf 100059853537291)) (node (node (lf 35737416605737) (lf 7822338321638029361206) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 1130517864806744072) (lf 53332287348821) (lf 53332287348821)) (node (lf 3383707) (lf 1071957877524906022) (lf 3383707) (lf 3383707)) (lf 774704901707366428))) (node (node (node (lf 4899086345) (lf 819749693805658152) (lf 4899086345) (lf 4899086345)) (node (lf 14161633475) (lf 125351439925306) (lf 14161633475) (lf 14161633475)) (node (lf 15101305049) (lf 138001997414462) (lf 15101305049) (lf 15101305049)) (lf 3457357)) (node (node (lf 10404224881745549475850) (lf 123151745499176) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14564270277) (lf 9150539933640156676168) (lf 14564270277) (lf 14564270277)) (node (lf 7315742765) (lf 882780298319216648) (lf 7315742765) (lf 7315742765)) (lf 3187075)) (node (node (lf 1333091880732508168) (lf 9150539918246993887276) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 15101206733) (lf 1026938369496268886) (lf 15101206733) (lf 15101206733)) (node (lf 7986667575) (lf 882796790993436694) (lf 7986667575) (lf 7986667575)) (lf 125351036977163)) (node (node (lf 12013838485) (lf 8486466144289054965814) (lf 12013838485) (lf 12013838485)) (node (lf 66526963769417) (lf 137998641578004) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 882802288551772208) (lf 3293463) (lf 3293463)) (lf 819740900128636956))) (node (node (node (lf 81000834017446539126980612) (lf 1035927976698888232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 117111747322053) (lf 112156226453568) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 1130534362313244752) (lf 15504007331) (lf 15504007331)) (lf 3490135)) (node (node (lf 1835164) (lf 7822239236948668891180) (lf 1835164) (lf 1835164)) (node (lf 13691871426) (lf 9150611991234194735176) (lf 13691871426) (lf 13691871426)) (node (lf 1958125) (lf 972852292611670024) (lf 1958125) (lf 1958125)) (lf 85764591550475)) (node (node (lf 59926672416811) (lf 9150620983040286703660) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133264076869) (lf 1035953265466703962) (lf 51133264076869) (lf 51133264076869)) (node (lf 17249018041) (lf 972870983906312218) (lf 17249018041) (lf 17249018041)) (lf 1117009263874179083)) (node (node (lf 101167352135846) (lf 109955995140154) (lf 101167352135846) (lf 101167352135846)) (node (lf 1117015867454570708) (lf 138004682096662) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3408169) (lf 972885284000301124) (lf 3408169) (lf 3408169)) (lf 954848888547180572)))) (node (node (node (node (lf 1597603) (lf 8412634117704157593628) (lf 1597603) (lf 1597603)) (node (lf 4362575901) (lf 112156226453562) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 1130534359360454692) (lf 6510321749) (lf 6510321749)) (node (lf 3440955) (lf 972885277960503364) (lf 3440955) (lf 3440955))) (node (node (lf 1812127763) (lf 7114063912) (lf 1812127763) (lf 1812127763)) (node (lf 127008023060679) (lf 125351037190208) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007367) (lf 765686706262458376) (lf 15504007367) (lf 15504007367)) (lf 3539301)) (node (node (lf 11611185315) (lf 94564040310828) (lf 11611185315) (lf 11611185315)) (node (lf 112713566560397) (lf 1008918473831350348) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 792710504392294412) (lf 974899) (lf 974899)) (lf 136347495235595)) (node (node (lf 3288719403) (lf 1035927976698970166) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 1130484879457419272) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640521278) (lf 972867685774458916) (lf 210014640521278) (lf 210014640521278)) (lf 819740897712603164))) (node (node (node (lf 10000375941) (lf 1035913683048022044) (lf 10000375941) (lf 10000375941)) (node (lf 5033730115) (lf 117654858416186) (lf 5033730115) (lf 5033730115)) (node (lf 6510338127) (lf 138000520953904) (lf 6510338127) (lf 6510338127)) (lf 3227973)) (node (node (lf 3691175955) (lf 112157300195368) (lf 3691175955) (lf 3691175955)) (node (lf 48933166948361) (lf 918844281186779208) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040009) (lf 8781415865796572561416) (lf 2040009) (lf 2040009)) (lf 3359091)) (node (node (lf 127005875298467) (lf 918828888023990316) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 116555346821204) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 936830091722735636) (lf 991349) (lf 991349)) (lf 6040272903)) (node (node (lf 11215841098488869093392) (lf 918834386655871030) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348809) (lf 137998104707084) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 7305793449980110340134) (lf 3178765) (lf 3178765)) (lf 7822194192156302082076))) (node (node (node (lf 13422895236) (lf 954857684640038952) (lf 13422895236) (lf 13422895236)) (node (lf 46734412161093) (lf 136347495776314) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821465) (lf 138003205521470) (lf 17248821465) (lf 17248821465)) (lf 3244369)) (node (node (lf 1286173) (lf 136347495645224) (lf 1286173) (lf 1286173)) (node (lf 119311039013001) (lf 8486466154184659615816) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941733) (lf 74773099429896) (lf 1941733) (lf 1941733)) (lf 3416479)) (node (node (lf 58827831861283) (lf 9150548925446248644652) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839167571) (lf 8412724221582542372950) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 114361557975062) (lf 16577781975) (lf 16577781975)) (lf 136347495432203)) (node (node (lf 101167016476820) (lf 1026920777310224438) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709622509781) (lf 137998642167828) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162395) (lf 7969876242132420296752) (lf 3162395) (lf 3162395)) (lf 85766202408988))) (node (node (node (lf 112711552966797) (lf 109955995090984) (lf 112711552966797) (lf 112711552966797)) (node (lf 125908377247941) (lf 112157300195392) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382426148) (lf 6051162634893771505672) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3473755)) (node (node (lf 2886000675) (lf 9150404810258172526636) (lf 2886000675) (lf 2886000675)) (node (lf 1663170) (lf 954875277229064268) (lf 1663170) (lf 1663170)) (node (lf 1958065) (lf 765688905285681164) (lf 1958065) (lf 1958065)) (lf 954848888546885643)) (node (node (lf 33538124849165) (lf 918834384642457654) (lf 33538124849165) (lf 33538124849165)) (node (lf 102762974726246480931749908) (lf 1117019159478976602) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 972888576092618778) (lf 893021) (lf 893021)) (lf 1117010363385823243)) (node (node (lf 135252279746726) (lf 6040322106) (lf 135252279746726) (lf 135252279746726)) (node (lf 52233044189259) (lf 138000520839194) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195179) (lf 1071971072872398928) (lf 3195179) (lf 3195179)) (lf 1026906483658850332)))) (node (node (node (node (lf 1409359877) (lf 8265096193911231774748) (lf 1409359877) (lf 1409359877)) (node (lf 4362592311) (lf 1117004865827602490) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 137999849865254) (lf 6241820701) (lf 6241820701)) (node (lf 3277119) (lf 972886377472131142) (lf 3277119) (lf 3277119))) (node (node (lf 14161191059) (lf 963880277192015912) (lf 14161191059) (lf 14161191059)) (node (lf 1035945575462789314) (lf 1026943867054456896) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 828752500516749320) (lf 16577781959) (lf 16577781959)) (lf 3457383)) (node (node (lf 15369347237) (lf 94565114052652) (lf 15369347237) (lf 15369347237)) (node (lf 130306155323533) (lf 9150611993433217990732) (lf 130306155323533) (lf 130306155323533)) (node (lf 13651122103079349665842) (lf 7674638245168773726220) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 900814488306286603)) (node (node (lf 3154468903) (lf 7822320307239519846454) (lf 3154468903) (lf 3154468903)) (node (lf 135804250415303) (lf 1130494775062216712) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 7969786164642314584102) (lf 3195139) (lf 3195139)) (lf 918820090991149084))) (node (node (node (lf 13221666949) (lf 8486511165991677591580) (lf 13221666949) (lf 13221666949)) (node (lf 6644392003) (lf 126450683035706) (lf 6644392003) (lf 6644392003)) (node (lf 1843297) (lf 1130517867491098672) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 5972877333) (lf 1008922871206674472) (lf 5972877333) (lf 5972877333)) (node (lf 114912455614661) (lf 918844282260521032) (lf 114912455614661) (lf 114912455614661)) (node (lf 13355938164705535475786) (lf 7305703361494888349704) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3252619)) (node (node (lf 15436529831) (lf 918828889097732140) (lf 15436529831) (lf 15436529831)) (node (lf 53331750395977) (lf 1008922871877861460) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 7674737328758622568468) (lf 8121147495) (lf 8121147495)) (lf 136347495383047)) (node (node (lf 3959873587) (lf 8265096208204882935862) (lf 3959873587) (lf 3959873587)) (node (lf 5973401673) (lf 792710508083281932) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 7969930279830390702118) (lf 3162383) (lf 3162383)) (lf 774704904928591900))) (node (node (node (lf 106507) (lf 1116987273641295912) (lf 106507) (lf 106507)) (node (lf 55531042021381) (lf 109957203165248) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 1130534361507938372) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 85837127663780156267462668) (lf 1035953265466703912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663051) (lf 109958277054536) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 882780300064096264) (lf 15906676909) (lf 15906676909)) (lf 3539325)) (node (node (lf 90068884532267569981440010) (lf 94565114265644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 8486529212276024311894) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264583256) (lf 936856480001851414) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 112156226453515)) (node (node (lf 30239992635415) (lf 8486511180285328752694) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930391) (lf 137999849668630) (lf 136904298930391) (lf 136904298930391)) (node (lf 3391773) (lf 107764488110142) (lf 3391773) (lf 3391773)) (lf 963856087936090140))) (node (node (node (lf 112161730035853) (lf 123151745237032) (lf 112161730035853) (lf 112161730035853)) (node (lf 8412670172896167502018) (lf 1008922871206674496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789637) (lf 7305541231908302716936) (lf 15369789637) (lf 15369789637)) (lf 3318163)) (node (node (lf 11476967587) (lf 954857684640153644) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 954875278302806092) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941681) (lf 792710503452590092) (lf 1941681) (lf 1941681)) (lf 1026906483658555403)) (node (node (lf 90673421238057828838834188) (lf 1008906378532044854) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510599237829) (lf 9150612004428334268512) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105595) (lf 765702100767555620) (lf 2105595) (lf 2105595)) (lf 7114276875)) (node (node (lf 34638710399003) (lf 7114063930) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909840411) (lf 138001997414426) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 972885277557686334) (lf 3391789) (lf 3391789)) (lf 7527172387765978988572))))) (node (node (node (node (node (lf 548899) (lf 8486403079600620503068) (lf 548899) (lf 548899)) (node (lf 11584834534455804051482) (lf 109957203165242) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12765561280206010400794) (lf 1130496975964553252) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3359031) (lf 118753564753982) (lf 3359031) (lf 3359031))) (node (node (lf 3288473613) (lf 109955995140136) (lf 3288473613) (lf 3288473613)) (node (lf 1630279) (lf 117653784674368) (lf 1630279) (lf 1630279)) (node (lf 1062975421309026468) (lf 7305577260705321746440) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3514795)) (node (node (lf 15235080355) (lf 1035922479140782124) (lf 15235080355) (lf 15235080355)) (node (lf 51132458639373) (lf 9150548943038434689100) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248690353) (lf 738667308863750156) (lf 17248690353) (lf 17248690353)) (lf 4295294987)) (node (node (lf 97318390243469) (lf 900819985864589366) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679573217428) (lf 1117018059967381604) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1941725) (lf 101166076117028) (lf 1941725) (lf 1941725)) (lf 1117015860944044043))) (node (node (node (lf 4630618117) (lf 963856088204754972) (lf 4630618117) (lf 4630618117)) (node (lf 35738356260913) (lf 1035944469373550650) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832804045) (lf 138000118300714) (lf 14832804045) (lf 14832804045)) (node (lf 3440961) (lf 1071975465952723032) (lf 3440961) (lf 3440961))) (node (node (lf 117108525670547) (lf 109958276907048) (lf 117108525670547) (lf 117108525670547)) (node (lf 48933166964805) (lf 125351439925312) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504023753) (lf 828753600028393480) (lf 15504023753) (lf 15504023753)) (lf 3457387)) (node (node (lf 30239321546787) (lf 900814489514475564) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465227) (lf 8412679184486756958292) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 7969885229540465754124) (lf 2056419) (lf 2056419)) (lf 1035922479140667403)) (node (node (lf 7449600047) (lf 8486403093894271664182) (lf 7449600047) (lf 7449600047)) (node (lf 135254427492550) (lf 1130511267736879112) (lf 135254427492550) (lf 135254427492550)) (node (lf 3449251) (lf 936849888703545382) (lf 3449251) (lf 3449251)) (lf 85769020833820))) (node (node (node (lf 581639) (lf 1035913683316555804) (lf 581639) (lf 581639)) (node (lf 13624729795) (lf 123152416636986) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457348688) (lf 16845832254) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195211)) (node (node (lf 153937533648904) (lf 1008923970718318632) (lf 153937533648904) (lf 153937533648904)) (node (lf 14564270279) (lf 8412670170690432434248) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 891813890416492552) (lf 1941613) (lf 1941613)) (lf 3473785)) (node (node (lf 26940786647049) (lf 8412670155297269645356) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396644407632502259728) (lf 9150621005030519259220) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974903) (lf 765702099425329174) (lf 974903) (lf 974903)) (lf 6040322059)) (node (node (lf 12282388627) (lf 963870381855916086) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 1130514566540247052) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 972870984309342250) (lf 3326223) (lf 3326223)) (lf 7527091322972686172188))) (node (node (node (lf 42334217805837) (lf 954863182198259752) (lf 42334217805837) (lf 42334217805837)) (node (lf 117111747289283) (lf 1117002666804314176) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 138002266046538) (lf 15369789635) (lf 15369789635)) (lf 3359063)) (node (node (lf 121506572181645) (lf 819749694074175532) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291179273090748661770) (lf 9150593976835685220424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927727) (lf 7969930263337716285448) (lf 7449927727) (lf 7449927727)) (lf 3473791)) (node (node (lf 1417261) (lf 8486529189186280128556) (lf 1417261) (lf 1417261)) (node (lf 963886882651390098) (lf 1035951066443415642) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130777) (lf 1071975465952673814) (lf 16712130777) (lf 16712130777)) (lf 1026937269984591883)) (node (node (lf 11437512780695877238806) (lf 9150611981338590085174) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 138002265882646) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227943) (lf 130854232637502) (lf 3227943) (lf 3227943)) (lf 1116978477548388380)))) (node (node (node (node (lf 1597573) (lf 7896125283639350624284) (lf 1597573) (lf 1597573)) (node (lf 4094124077) (lf 109958276907066) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 1130512369127571492) (lf 6241869909) (lf 6241869909)) (node (lf 3522871) (lf 891820484667686980) (lf 3522871) (lf 3522871))) (node (node (lf 5436219409) (lf 6040322088) (lf 5436219409) (lf 5436219409)) (node (lf 98531217785703672605851654) (lf 117654858416192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219110) (lf 882780298318888968) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424613)) (node (node (lf 55528357404707) (lf 918828887084367916) (lf 55528357404707) (lf 55528357404707)) (node (lf 100344827939109294114897932) (lf 112157300310092) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 958515) (lf 765688906628022284) (lf 958515) (lf 958515)) (lf 125351036780555)) (node (node (lf 1062946280693907596) (lf 100061598449718) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 16845283390) (lf 1761367) (lf 1761367)) (node (lf 7449862207) (lf 7674728330355460833316) (lf 7449862207) (lf 7449862207)) (lf 126450951569419))) (node (node (node (lf 10000343173) (lf 9150548916650155622428) (lf 10000343173) (lf 10000343173)) (node (lf 175926223011888) (lf 1008923970718318650) (lf 175926223011888) (lf 175926223011888)) (node (lf 53332690034775) (lf 1130517867088445482) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 14295474325) (lf 1008918473160097832) (lf 14295474325) (lf 14295474325)) (node (lf 48933166964745) (lf 136347495776320) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040037) (lf 7674593206973476683784) (lf 2040037) (lf 2040037)) (lf 3309935)) (node (node (lf 88859811084653856798556166) (lf 900814490588217388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 1008922871206723668) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 828753600833699860) (lf 1859763) (lf 1859763)) (lf 1035927976698888203)) (node (node (lf 35737416605713) (lf 918834385582129206) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106603593) (lf 1130522262853320712) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 882796790993633318) (lf 3178761) (lf 3178761)) (lf 774704902110019612))) (node (node (node (lf 4899282953) (lf 94561892663336) (lf 4899282953) (lf 4899282953)) (node (lf 15235375299) (lf 1117018059967332410) (lf 15235375299) (lf 15235375299)) (node (lf 15101305041) (lf 138002265882686) (lf 15101305041) (lf 15101305041)) (lf 3490125)) (node (node (lf 10404368996933625331722) (lf 125351037190184) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 119310502109321) (lf 963880277460566088) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693645) (lf 891787497708175368) (lf 7315693645) (lf 7315693645)) (lf 3219847)) (node (node (lf 1333091880732491784) (lf 8265105209906579554348) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 15101206729) (lf 1035945568885227606) (lf 15101206729) (lf 15101206729)) (node (lf 16712130791) (lf 972868784883023894) (lf 16712130791) (lf 16712130791)) (lf 126450682822667)) (node (node (lf 12416491669) (lf 963870382929657910) (lf 12416491669) (lf 12416491669)) (node (lf 6510288969) (lf 137998641610772) (lf 6510288969) (lf 6510288969)) (node (lf 3424537) (lf 972874282441359408) (lf 3424537) (lf 3424537)) (lf 8264961085922410414108))) (node (node (node (lf 95118293049477) (lf 100062672109608) (lf 95118293049477) (lf 95118293049477)) (node (lf 125907840344261) (lf 1008918473160097856) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 1130534362850115672) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359067)) (node (node (lf 1335331) (lf 819749696221659180) (lf 1335331) (lf 1335331)) (node (lf 13691871426) (lf 1035937872572366920) (lf 13691871426) (lf 13691871426)) (node (lf 16040960177) (lf 8781623031379431981064) (lf 16040960177) (lf 16040960177)) (lf 774704900767711243)) (node (node (lf 24741897609229) (lf 1116987273641803820) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 125351439925338) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956054201) (lf 111063023042586) (lf 141303956054201) (lf 141303956054201)) (lf 1008923970718318603)) (node (node (lf 1107986675685277862) (lf 112155286831162) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1117012018962530504) (lf 137999715434522) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3424553) (lf 936857586492899398) (lf 3424553) (lf 3424553)) (lf 963856087936139292)))) (node (node (node (node (lf 106663500726404) (lf 918820093004709916) (lf 106663500726404) (lf 106663500726404)) (node (lf 4094009373) (lf 1008918473160097850) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 1130496976098770982) (lf 6510321741) (lf 6510321741)) (node (lf 3506491) (lf 8781623064364780814404) (lf 3506491) (lf 3506491))) (node (node (lf 5570224147) (lf 136347495432232) (lf 5570224147) (lf 5570224147)) (node (lf 127008023044291) (lf 126450683035712) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007335) (lf 909801896485797896) (lf 15504007335) (lf 15504007335)) (lf 3359079)) (node (node (lf 125905692565667) (lf 1008900880973955116) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871693) (lf 9150593979034708475980) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 7231916387398939181068) (lf 811091) (lf 811091)) (lf 819749693805658123)) (node (node (lf 3288719399) (lf 100062672191542) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 137997836271624) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105593) (lf 828755801064947750) (lf 2105593) (lf 2105593)) (lf 85765799608348))) (node (node (node (lf 11074117765) (lf 85769021243420) (lf 11074117765) (lf 11074117765)) (node (lf 5570601027) (lf 1117010363385823290) (lf 5570601027) (lf 5570601027)) (node (lf 6376087639) (lf 1130511270421233712) (lf 6376087639) (lf 6376087639)) (lf 3162439)) (node (node (lf 5838921751) (lf 1117004865827602472) (lf 5838921751) (lf 5838921751)) (node (lf 48933703852041) (lf 8265060189303468556360) (lf 48933703852041) (lf 48933703852041)) (node (lf 136354878750920) (lf 828759097586614280) (lf 136354878750920) (lf 136354878750920)) (lf 3391859)) (node (node (lf 12215181474) (lf 8265060173910305767468) (lf 12215181474) (lf 12215181474)) (node (lf 7449731143) (lf 1117009263874228308) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 972858889278570516) (lf 958565) (lf 958565)) (lf 6040272907)) (node (node (lf 11215908654132681310224) (lf 9150503894947532996662) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769431) (lf 137998104739852) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 7674728331454972461094) (lf 3244301) (lf 3244301)) (lf 774704903854850076))) (node (node (node (lf 13422895236) (lf 963864884028997672) (lf 13422895236) (lf 13422895236)) (node (lf 55530505183301) (lf 918844280247222336) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248821457) (lf 16845094974) (lf 17248821457) (lf 17248821457)) (lf 3342673)) (node (node (lf 15944730714125) (lf 1035951066443415592) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399305) (lf 9150548940839411433544) (lf 14027399305) (lf 14027399305)) (node (lf 1941709) (lf 7305793433487435923464) (lf 1941709) (lf 1941709)) (lf 3441021)) (node (node (lf 90067113590792198824411146) (lf 1008900880974168108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 8486511197877514797142) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 114354578505750) (lf 16577781943) (lf 16577781943)) (lf 918844280247222283)) (node (node (lf 11946721428) (lf 1035927976699183158) (lf 11946721428) (lf 11946721428)) (node (lf 119311441764553) (lf 1130534358286712852) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195163) (lf 7674737344151785357360) (lf 3195163) (lf 3195163)) (lf 900805692213379100))) (node (node (node (lf 94568470126724) (lf 112155286781992) (lf 94568470126724) (lf 94568470126724)) (node (lf 117111747289221) (lf 1117004865827602496) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604253569890156580) (lf 6272523563778688778248) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3490139)) (node (node (lf 3422904355) (lf 94562295431212) (lf 3422904355) (lf 3422904355)) (node (lf 1679437) (lf 8265096220299510841420) (lf 1679437) (lf 1679437)) (node (lf 17248936113) (lf 792710503452557324) (lf 17248936113) (lf 17248936113)) (lf 963856087935844363)) (node (node (lf 90671650296583557193433100) (lf 954863182198292534) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 102762974726248130400518164) (lf 136347495776346) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 892989) (lf 828753601907441700) (lf 892989) (lf 892989)) (lf 123151745499147)) (node (node (lf 135252212596902) (lf 123151745286202) (lf 135252212596902) (lf 135252212596902)) (node (lf 52233044189211) (lf 16845832218) (lf 52233044189211) (lf 52233044189211)) (node (lf 3309867) (lf 118759604600920) (lf 3309867) (lf 3309867)) (lf 1035913683047809052)))) (node (node (node (node (lf 2483101701) (lf 8412670146501176623132) (lf 2483101701) (lf 2483101701)) (node (lf 4362592303) (lf 963886874261880890) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 1130512369261789222) (lf 6241755165) (lf 6241755165)) (node (lf 3309887) (lf 8781623065464292442182) (lf 3309887) (lf 3309887))) (node (node (lf 115460667506835) (lf 109957203165224) (lf 115460667506835) (lf 115460667506835)) (node (lf 126458200129735) (lf 1035951066443415616) (lf 126458200129735) (lf 126458200129735)) (node (lf 15503777959) (lf 7231862342004387381256) (lf 15503777959) (lf 15503777959)) (lf 3539303)) (node (node (lf 125905692565637) (lf 1116987273641459756) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854109071898132676) (lf 9150621000632472748108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056439) (lf 7969786150348663422988) (lf 2056439) (lf 2056439)) (lf 954857684640038923)) (node (node (lf 4228243499) (lf 7896107283534492270646) (lf 4228243499) (lf 4228243499)) (node (lf 1108004270019068102) (lf 1130496974085505032) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3227907) (lf 101166210334758) (lf 3227907) (lf 3227907)) (lf 954848888546983964))) (node (node (node (lf 13221798021) (lf 1008892085552283676) (lf 13221798021) (lf 13221798021)) (node (lf 13356277955) (lf 7114276922) (lf 13356277955) (lf 13356277955)) (node (lf 53332690051161) (lf 972874284387729456) (lf 53332690051161) (lf 53332690051161)) (lf 3342663)) (node (node (lf 5972877321) (lf 1026937269984591912) (lf 5972877321) (lf 5972877321)) (node (lf 119310502125765) (lf 9150503904843137646664) (lf 119310502125765) (lf 119310502125765)) (node (lf 13355938164705535475754) (lf 7674638242969750470664) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3375481)) (node (node (lf 126456052375714) (lf 9150503889449974857772) (lf 126456052375714) (lf 126456052375714)) (node (lf 12396644407632502292552) (lf 9150593983432754987092) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121147479) (lf 7969885233938512265236) (lf 8121147479) (lf 8121147479)) (lf 136347495383051)) (node (node (lf 1499315) (lf 8412670160794827784246) (lf 1499315) (lf 1499315)) (node (lf 8120901719) (lf 1130500272888872972) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 972868785286086694) (lf 3211535) (lf 3211535)) (lf 9150359765465805717532))) (node (node (node (lf 221195) (lf 100059450884136) (lf 221195) (lf 221195)) (node (lf 97926090784102505085681668) (lf 1008916274136809536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 1130514570432561222) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 10478164998020038557708) (lf 125351439925288) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 58829979623499) (lf 1117002666804461640) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 8781532959386884407304) (lf 15906480301) (lf 15906480301)) (lf 3359103)) (node (node (lf 11544125602) (lf 1116987273641672748) (lf 11544125602) (lf 11544125602)) (node (lf 14295916739) (lf 9150611998930776129622) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161204) (lf 972885277557686294) (lf 206716307161204) (lf 206716307161204)) (lf 1026932871938015243)) (node (node (lf 34638307581975) (lf 1008906379203444790) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043081) (lf 138000118136854) (lf 136903762043081) (lf 136903762043081)) (node (lf 3440925) (lf 108863999754302) (lf 3440925) (lf 3440925)) (lf 85767947239452))) (node (node (node (lf 918828892453707908) (lf 125351036928040) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7822338331541218279556) (lf 1026937269984591936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789605) (lf 7453115184498247565320) (lf 15369789605) (lf 15369789605)) (lf 3375457)) (node (node (lf 12013838499) (lf 963864884029112364) (lf 12013838499) (lf 12013838499)) (node (lf 51132458688581) (lf 9150539935839179931724) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906513073) (lf 882782497342177292) (lf 15906513073) (lf 15906513073)) (lf 1035913683047514123)) (node (node (lf 90673421238059478307602444) (lf 1026920777309962294) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510599237781) (lf 1035951066711900256) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056429) (lf 7969759141945038684196) (lf 2056429) (lf 2056429)) (lf 136347495645195)) (node (node (lf 33539064422427) (lf 136347495432250) (lf 33539064422427) (lf 33539064422427)) (node (lf 50033349713947) (lf 138002265882650) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440941) (lf 936857579513495614) (lf 3440941) (lf 3440941)) (lf 7822320292945868685340))))))
set_option maxRecDepth 524288 in
private def p27608 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14a410089f507fa10dc6108ee113e53d7625484ea9ddb006400d802117823bb46254f2381de03d47914eed863201e20cac19f032a30d2608c32f0666318c63884a1894213aa607c1a7186530360208049182239ec17a8c0f046209041ca8c0d051904fe6278e7b05ea313400a8231072a3bb409f4ecd83b63b327adc2a9051d3d6624481389eaf126c2754f5586723b427a9c21b12f53d462c78c329e9f060461385810afe3ccc27a850518b212ec62782f11dab3b5417a4f4d810616f43668605036d3d0e0b381b89e6b060c5da4f2b86620cd45f38e7b17c9187e61a81df17c117de2e281570cfa17da30dc0f50c360894100858f09ea301230dc61b0c3e1af433e85e70b8a04cc0418489067213ac7684f299e5230120c0c0fd03013ca61008c328c6b1af431a463f8c4218fa0c1c18302c13c2e78580829e4b30941008c34830306040b14f218a6a3caa5fbc213035a08ba5e7c20d043608aa51ac57f0c2705940c845cb8daa184a025cf43179e3cd40258bf51e862f3c794814717ed012e7a18bcf1df22e64794804b17f2010479281b902ce172a2ddc6570c4216ea2e5cbd90a3e14a47778c0317e63bcc0cf85cb17fa0ea41ca8a8f043628d22e5cf2103b639ec5ff8331010616fc2e086cf0d7a17d432385cb02b2001c00182eb086e02e22dcc67d0b713d2e0468f4a9e67061c0dc4bf79e662fda7a5c50518013d160c38f0c9e873d0c5f78f4517323d2601880529e8f1b0c3134f4581762f627a1c0a10a563d0608681d69e7f17dc004867d0b413cf65f5858f17d93cee2af8f398af61b0436a86d28be31acc2f84f378062075a79acef917313cce0e78bee9e6312641d445618a6a0d5c1e5840f0ac116a62d486629e432fe477fcf211dfd3cbe74284449e5b14ac0eb4f2b8a76157a760c6e30ce31b5433846119e3618443708ec09e53220c44a821b17f13ad675a8e448d871b143614f278cda1a1c374465d8daa1972791c165184d3c867918f209dff3c8c4fe4ed9808a3b640968eff17e53c965f88bf90a56147c5ec81f703be260c791c2230436265a757c22b1d5e1842790c21d13053c7e1a685089e3b151421985949e3706f411182069e332fcc25d8bfe9ccb39945cc4ee582b2301e0418ee50be92ee66038bb917750166018805885af0b5c02d4f17985a39ec6154b9b828205145cd4c0782e605ac60345b18d7a16c278acbab1cf62ea277ac04301063bd405c4f138dc2184276ac24106492f1673d82f1178a0c446304bb982d22ee262fcc210916317a0daced50369395e28e857b1cae1ad2788c5950dbf15ec72b86de9e1f38f43454f0d806e01da785c5bd0d9a16d2784c581005a00bc0744f0786660cdc62f4f058b82020a781c6bd0c753c060228047183d3bfe07781649dfb08e41ca82909df739ec6314e6b806239aa77cc02f00a53bde35e85ca9deb172c35e85c09de7017c0308bf29de3038476945c98d9a1722606cc0d17360aa46074eef82060592776c48905213bae76b8ed118e13ba636785d69dcf03f40b246378d9a18da772c6cf0b7d3b8e18882f09dc339ec1d44edf805a014a76ec6e31db71b5435145a38bd2020c2d185c49db303d40964ed783663b5604186050d9a16f2769c03500ed3b4619a83311d9f319473d8c689d9b3054765c0fb026d3b2629d85931c7e1572720c53b1c813b1e136860f884e0e122d5c5ab0c1d3b161ec8572820f041408385328ac30dcc33185610b5316a43644ec388321112760c62304593afe06580d88b5b1afc2d686df1d7b14ec2ca4e8d9d1a184275dc54905160e5a75cc1bf03a53ade2a981f90ae53ad628985949d671a142d48eb18c5608b2757c5ad0c453ab631185ad0dbe3aa2755c35d07b23a92754c5470b293a9e1ae84291d4b02bc1c34ea3845a15e42224ea1845a079474fc6230c0f1b843034e9d88863a6e32e86d50d013a6614b82509d2f02dc0f245df8bbe197e362865e8cdf19bc37085da8ba316a42e84e958076048a749c6770d0e185a748c6e10cdd3a3e3378e8d8dc21afa2d3c5a70c160792745c65b0ccf1b843334e8989da1622743c0b707313a1636186c50d053a0e2a3821d03c53a06005801304fd39fe21080ec80b30b6402c4e7d884603b2176c24705d939ee12382f49cf3179436686049cef0a6c2aa8298892b0a6c24a849d0a6504062bd868f0d8a1b5a07fc0ff020214ca73ac57107e50b5616a805486cf02741b34e7388460c82738c5210a5a0e8a223c431088d39be16780549cdb108c1924e6b85ae015a734c4df0b11399e1688056874f18dc366865087430e9c29183a088af115c22785889ccb2eac1fe8bb09cc70e8c1d08555057b0af4730c23f05350b2e16580549cbf15ec11586d30daa189272ec1210232005a72dc42b0b11396620882df099610042bd866f1caf1b8436844c189960b7c2604e558a6a157c23a8e538d821a3636a868c9ca305e4727c57b0c021acc36c4e4d89be392e21185889c9310e420483330b21391e20882df080d391620684029c8714d429d84a309c239062af85931c7f1afc71ec6e10dbd38ee29a853f077e158271cc535079a158a71bc5350a82158271ac35f06c2005a719c1bd043208341024e31881a10bc717c359080138b671683b70776297a716ca5b079a2a22715ca9115460ed45334e29825605222aec5350ab9) (q (ReplayFast.packedGroup 6 0x17d41548233051e122409c80ef1e86055a171cbeb17aa2f2404a80d7019903e607c80f7044b134c72b41b380023bbc025c04b1e3230120d2c4bb05d506560cf8c0e82db170435e863b0462005402082a91eb20a3a09fc1e1066e0cd46384131826204fc61a4005833e0804002800701a60b8c0ae413f826200047ab8c450b1e310a098c0011eae00047778ef3008206540988bf9171e31646138c5703662f8c04180950b7e04fc36784bb07fa175c2fa864701a6033c17482eb040607fc20f858b000e08f411d85b902b104c609880011dde06540d2816d03670ccc1fd416d80023bbc0ca8131034a3bcc02080830b7a170c36686ad0c0a18742c78c031862080411281db1d9605b460941a580023bbc779804118663ca46388ed1010616f42e186cd0d5a181430e82251d9a05b60a38169036504c60008eef032a3bcc02081a5026230147948bed18e2025476880830b7e170436786bd0bae18ec06983fd18d239ec17a8c65046209041ca828d05523172098c04100023bbc0ca81a51de605b411384bb07f6020c2e086bd0c760fec2c784e30082319c73d82f518c608c4120813087f70ce42ec416d9de6012c0b682278b1e30c20b6c227040216342c7816d07f617d436785bf0106176619b81968b8b39ec63343fb82b606b4441416d947e0ccc1fd83ff010616fc36785d70bea191c0ae815b000e000c07c80f702ce05ac0b682e7019a395c17b80d500fa2e320d2ceef1de62fe45c78c59184e315c0d28be3010602542df86cf0bae17d4323813f09760ff4175823b019e0ba400380d3047a085420f858b02b2080c2dcc16d1cad04fe0d280830b821af431d8c4f027e39ec0ed8c4d072a3bd22d1cf0718ca0cbc63442918b7a020a114cee3189d07867ab8000832b06540cc8c26836f13d45fa41a586620cd46278e7b1899065e77d8c6682633d6c62d412d87fa30ea075c4bb147d0006000804117b22f745f5805f01d63cac0968bdf02ca005407e8bdb0286065c5f681a5036e04c404580851e6a2f820dbc51f0a5212242458be505420a6c16383a2832f00045ec8beb025a2f7c0b28bdd01fa2f6c0a18f2b01d6017c02084eb0912065c09881a317c504c62d1812e825b00045f58f2b17ba03ac5ec805f008206740968bed09d61224098812f0bd219f42e28083032f022c0468be109f22fa2098c14509ea2f82096c00117d6163c5f140eb81de03d40b28bde800314ac28f8c1f0002065c0ef81f701d606dc11481df052202540ef81a3008207841008439026204b424480ef09d605947a844398bd219f42e680b9086e3d7a148cc431ebe16e44b84229983e00040cb81df0a56147c0fb80eb036e068c020808b04520a44638805f034610e4618820110bd10e60b28161002a059c17a8ed70666319a148c0410346077c075808b045206dc02f81e10b1e3bac794816702c108a62758489045204c20dbc1a318063b642f286cd0c0a163c60284f517ea022c0db40eb83be068c0208145028603ac6018bf517de06047a5872d0c362fca075c1df03463d4c0f08f5f019610c43e180eb1321078621c897a832f307c62b8bf900be07845fc8c1f1e4614ac28f81f718ae000402088650522316427a861f0116065a148cbf900be3c8c02081a50672176430f85e7025e17a433e85c50c7a020c1488085189e2f041fe8183153212ec61345e78916313473d8c4f07fa223a2ecc1a50082022c7a64197832e13ac244812f045339e40db40019dc22fe402f8ee1183e315c00081e1828a050c0208f23186a302c0dc81811e6613d47a78167184e2f0462c819d010a0ce477240019dc2315c60f85810a56147c2bf81f710ca00040cb819d034a187c6138c5902ca060c00a8bc109f20bd46298321189e0bf41fe88ac80033c8c04a805f00820784629808d0656020c2de85bf0b821b3436786bd0b5e16742eb86470bce04bc24484eb18b2122c6268e7b189e0ff406780d5045208c4000829b05460142114c04100120b9400c801b05ee01e45e041e190ca311c0f081dd1e46025402085d9025e17a433e863d0522313c19883fd04510a4673d82f5189a08c41ca8335052117662c0851f0a5212242758c590916313416282bd053e0e8c22980ed1cea1686057838a84532e3c02f80410b8a16842ec8083019e022c06a82151dda08a40048625047608f435bc6d50d6e1472432cf23012a017c0208865025a17a433e85c50b9a02e405f839518aa313473d8c4f06620ff4041808d0866314c22989d290cb16042bf8197033a069461a8c2718b205940c18015178213e417a8c530642313c17e88649dc3307c295851f03be07dc7708c031ea63d922dcc05f0346010410080cb186205940b0818301de059c5e4812d010a006c03485b90bd13d9610d885e9ea7017c0d18041028a050c6218c130372060479984f502ce14146188bc918e231ac07a8201010a0cb460381569e63059c0ab4ee183be3d4c0d1851f0a523b842c7821b086e30144bc8f3109d53b867a9821b0873025402f851f0a5210e421884371dea25f44bc83a307b601344b94c1f8a56147c2948bf103ee30746118ee11ec20ff46108e7b05ea307c1d48015072a059460b82011ec708744bc4f61843a3d4a770cc23183a14ac28f81f717e23b8460b8165002a0bd461083fd1ebf263c11189f49dc3308c60e8bf10a3e) (ReplayFast.packedGroup 6 0x15416582d51d8e2f4c61b8c4106de28820d1c5810afe063c19081a3040207840db8c3d18d605ac1fe890083c315fc0c78bbf17920ff40c18900836f0bf447d8a1502d60ff462141a38afe063c6128bbb186230bc1fe82fd126a060e7a48bb881a303445fc8183180a163c6014183835206da068c0d100022e94099c52b00a63be479b40d189ea0204295851f03ee13d406882870266059427c83fe8267186c100823b130625ec25d85b881f3077c04a81a3008a080407a897b026610dc11e85e881a3017c78084f50b4603446278c1d18b23134791823909162f8c04a81830976309c07c818118160094004859d0d9e18e477e8c56830713d40f083fd18ad0346282851f09ea149c251852b01a230846348c5f03ee2f9c0ef898104362652068c52b0a3e07dc27a8f0100be03441fd8181030605840b282e902ce03bc04a82eb07fa069227cc00d0592015a1ffc00117660cde2c78bb085d731ac6318c13179208e401282fd011201b400483370b6d0ba62bf8581064217045f48bb505fa285411189ae85c73c2c036423d8cfa173405c423b834a0ff42e081df184508a63e0821d0fa90346100852b0a3e07dc0d283fd01a231c20cbc52b0a3e07dc0008b9d172e2e94732819681a312ec068422790a2086c427422585be227a101c49b0271001604180050b79078660e8c590a4e147c2518c4d09162dca0d9c16b120106967b08f5e832f08040ef897a8263020c09885be832b2da42198b5082b714d472041578c7204c63678646825b0cac193819681f32f040c18c2681e31a8c36a80eb8dc61642069c19903463062068cc2318e2149c28f8c630946122c5284007803601b2002c6cd0ca20d0a001c165002a0bd2000c00301160214046800117ea2edc6008ee309f206ca000c003011a02140458001000a2f1400380d101a603c462b8c6718e2080407540f181a6001c0018085011a00145e280f1147e03e42c7822681f3001c07880010006022c046800501a22fb463680f9145a0e4c2198c6f08a628e207cc001000e000c045808d000a03446368c650a3e14a41d182c3009a281a078c0010006022c04680d30402314c77785051e49034e00080030116023400280d11dde0fea068c4a1187213e46304007800602140468005178a022c00082e3000e16e40ad83fd00060234635808b0a0a310a003c4a1000e3182002c003011a02140008eef0a3e14a414383a903c200141fd80d3040228fc51680f10976034404040f198e20e545f640d38a52147c14383a918ae2f8c62c8c5317820e54771822716a100160f08003011a021404580f101a202041fe800518850346068858f17923b8c63540d197963b8c636408182b631a2002c0011dde000c042808d01a203c410080d3012a07840408ef304720ff46388bc9097600147998c1281e3315c6298bc107fa08a2069c5c1176a3b8c5f440d198622eec61783fd1dc630b2003c4f9177e310c771812c800b010400f80f11e7e0572001c001000600145fe8e7b094206ca002c003026200047778ef3008203e40ca82eb010616fc36785d70bea191c2c684a1000a033c0688156800b163473d83fb07fe001404a80d3042208041018b8f18ae313c25d81a505d2001c11d823d083e162c112815887ff2fb41ff8c588b1b2f946158c4d07ff025410080d281a3033c068809504022f8a002cbe317ce00140d243fb8c36309a09fc5c7010503e6001813100023bbc779804105c6065409f82eb0402020c2df86cf0bae17d432381e107f639ec2dc85c101f2025406640f981f2056e2c78c6681f3104c10084bb07fa0ffc002815b02ba0b9c5c8858d042e03e22e0cbeb07fa2f9a2dccc7107fa3b3a1fdcc650b1e318a0cac195033e068462684a118b106567778c27185612840ca43378d7a167a0b6c19502d90bae1758f5518c630442e242eb894213e4631832b18c10b8e6268c571cf60ff4627413f9e2e0ff4618400380023bbc779804103c204fc0018c0517e6179c0d08082844f12ec6274157812a2f7a001c00303c20a1c0008eef0a3e14a462b8c2718b2055c5f183a9072a313c25d83fd16a105b661381a118b1055e0008eef1de604fc020800303c2316461381a101060bd40b682411895000e09f81e100023bbc7798041032a020c2df86cf0bae17d42f382eb05c6089c066861b0006024c04a8157179a059c3028ef117b605bc5da422780023bbc11342eb9de6089c06980951e79089e7948201044d0b8e06a80011dde3bcc09f804103c2065404185e7066e170435e863b0b7e1b3c2fa85d70262032c30d82eb07f616e417185d902ce055c30f80f117b517662c0857f00ee01f400780390b870bd418f45b99e8a0b8e171858f17950fee03280d705c6163c5eb42eb80023bbc7798131027e07840ca80410106179c30d82eb066e170435e863b0b7e1b3c2fa85810afe181430e85b90bb2170c30f81671da62f0c1fd83208c3f00047778ef302ae056c0788c15182612ec606461d80023bbc302857f00ca06440dc81308c37089c61946058a56147c76581cf03e1179e09f81e1000206cc17a816d04822fea2f2c38107e517665ef8bb517b63b4c0788f308b870bc403c8bc707fa2f222dcc0011dde07840ca813f02623bcc01e803517760bac5e143fb84820bd219bc50502610bae02080830b821af431d85bf0d9e))) (q (q (ReplayFast.packedGroup 6 0x14ec5cc8783079a15725d1c55907512e7e2ac81f08daf14ec36b8b990f06082c29d855d07860edc3b4877104e22e761ae83889733082c5cc8b9f17462e74138838c974714ec36b4ba189961e3a5cfc421173b1da41e58562973314ec3ad8b990ab92e6e2ce85e709852e6610583ab078e0eec3b4877108422e5e1ae838683ab06fc0ea420b84161dea5c9c6c10ac5294613a84868417082c209840f1725082e050805f00ba29442bb820b01ba2e5a105c5db1e2629442bb805f00c21dec0318e91080e146c105873894a32e6452886ff04221ce25ccc77b014214d402f806300ba167c2d28e910bc21ab406e8b92972f1bfc528c77b014202bc3b483cb14a12e561d5845897271bfc05787689723166c2c44b8f8bc216925c6c0af0dfd2e2e3bd840588621012358c6b10d05294602f80630d5a0d5c339865f06e5194e2dc865290cb1b042ae485f815a0e2a388c46908ce005a370c4190d691b7619d84428db70f0c1b88253064a0cec22446ad881e1ab236ccf4704591b5e1d5855c8dab0434369c0af03ad1b4602f8063081610843bd86ad0ed11b3e78985da8d9b3ce42ae40fd81fa057a362c78f0f121af603180610d5d1aee0be81110e211ae636186a48d6b017c02e86b3842a036a358c6c30ab91abe22f84c28d5b0d5c20346a7847e0afc14c46a3807201e2350c08d010a022c68e45c98b9216d234ec4df06451a6e0198e668d2f048c0e081d28d230224013830500d913be27785888d1f11bc2994457885216220cfc24b049214ca0c4cef101c2062422b408380c2067c10080828d0f108c18f445788ae03b2342c35d070919f60df81d08cef0b0414d466d8a061622335ce9f0455141e206858c89ff141c27f85888cc7109c2c4409b8166026c0e8465987ae0d74763465784660a32328c2430505140628084fb0b11062e0c585888c9f0054140464d81fe048a099c2910265191e30e857a8c8b08fc16082828c87040423c463d8af6091630e822c8487091412185328c77169430d844283eb0b2401841ed83da14940fa42e380ba0b8a319c4291cfd18be7168e2a800f017400340518082014223bc53708ed11e629b8478819b017c066406d80ba01b20acc06102b1033e02f80ce851f011c147406980ba01a2173c06305cd0a36023828c8173010c05c42e580c60b92035c05d00d50dde29c837686eb14e41ba43738a720dca2afc5350abd158e29a856286e314e41b8447b8a6e11ea239c53708e511d629b84748c5b1b1434d46218d8a19aa305c6c50c1517be36285ee8b9f1b142e7461f8d8a1a3a2d1c6d50b4517f636a85fc8bbb1b542ee44a18d7a1282148c6cd05211876317862c8c3318bc30c46038c5e180a2f9c62f0be5178e31785e28ba718bc2e9461b8d0e1a12302c6870ced1806343866c8bef1a1c33145f58d0e193a2f4c6870c89178634385e08bcf1acc35345d98d661a722ebc6b30c99175635986428b9b1acc34844f98dc213e22e3c6e10d411716370869686b718841ad45c18c421ac22dfc6210cad16f633e86ae8b731b3c319457b8dba15ea2d2c6db0af5168e369857a8b3f1b442bd459d8db215ea2c6c6d70af5147635d851c8b171ae428e44f98d6a14721adc65906b500262d280088943167c004443988523aaa1ffc5511d890fee16e8018825b0ca4096434580023c5219bc24705310c0e0198e6e85d700045d942e980022eba170c00117590b560008baa859700045d4423d80022e9a11dc001173d080e0008b9c83c300045cb41df80022e520dbc001172506ce0008b98834b00045d241a380022e2a0cbc6b30c01057626f831e826719441a2412f88a603b2077c44d08aa162206bc34b063d020636685d4809700045d1401981023bbc06b8bff009612845fe8047065e03bc5fa8bf900022e647778bf3033e3bcc7a4805317de0064016803302d22edc5fd808706060b8a077c0d701023bbc27a804a81af035c040800101de2e9206bc13301ae080409780811dde00042bf8ba107fe057443d89f5035a24040c6818381f6080a0aec0011cc9035e0408eef025e00045cf8c2d184a16042bf8f4900a60634017802d1e1200cc5e88bbb177230a419180d706061eca097c08109ea0ffc077c053001a04e4255805a81a703ec09140d1852a0e92041cc0702b9020604080d117f22fc45fa8001173215fc7a480ef17de2fcc0c6814102d2089a040c0d10102313c60e8c5707fa30d40008ba51e92302c0a080ef186a302c2bf8c27031a05a442c40318062015a040c0d30102034c000812f0106163c5d880ef9e9203bc029412f8a56147c63883fd03ee069207cc001066d03be006802d146a058a041c0d301063b7c1ff40d38afe034407c816102ca03f40c980ef01a614ac28f84eb03ee12240c181e100022e747328bb117362e5c0228f61025e02540ef84388307003400081b3174103e6295851f09d612240c18c21185a07dc5f380f918cd060e2758083030607840cb4183800207845cf408381a2060c0418197036e068a0c1c57f031e14ac28f81f700022e7c6128c1718622f7c1fe81df030623ba0f0c02d036712ac02b408384020344069805f0afe063c0d981e102d6021c480871912120ff41708c23010603d42fb41b3800239940d98b92836f0804000857f0a522e8462183fd1e920634604890102de2efc016807b1de2) (ReplayFast.packedGroup 6 0x109c1c54e41854a33a2716c40f06ae0dc23c1c783089138ae30d862a9c43148c29881f688a3114422585889be7086c643431b863614026f5c52d071537a61f983f1084e0d741c54c93854a324a036c17300d936260a98e329b0314c429283a89a7334e466382b51bd134e615782a71989347629f855c9a2b0ab46f94d07856e37ba643c5ad1e4132160b981b498e305ac1714c6f87f60b525f2c40f17c931b60a18d888e9f15743a786be98d7117c264847498d311742394c67855237aa632c53b0b21318e26f80750649318610d8ebc8b4310a42d042e584720b9262fcc53198d317620a8444981f13446074c5b855a0acc69c4c59990e0a946424c57881a3c4262ac2591989314e15682b31bd116be2d786370519313e26e8588989b05040a18cc0989708747548c458456183630e86ea8c0318043064c43828a050c6c04c4189ba04745db81d08c930b6402d45f99d3e08b22dec233054e0a32274c02d00ad0b9e17384e90b7a19222e0c0950171093e127853282b305642fc85c109d130f636c85629877197c3134c398b3a179c25e46758bce19d261bc6c10d1a11ca337c66f01b530d61ae8c338ab214ca615c4cf185500be017805498630d7c1404c2f84b230b622f84729857095c23940f181e212f2614c25917150c3e10b84d300ce16742eb830e984f15641cf4c25838602a40eb4c21881a10c42004c1f89be01d40c74c1989a2084c08881ad02fd305e10e8bc0982b00e403f4c1389c6123a608c41d01462f8230ac61f0c29303e088847a981b14c40e94c0b8f061112604c3dd17a11b3629f86cc980f02cc0e94c059c7a164a601c5f706e13006215832097fb15ec30c8f1a97f70f841c240d18aaa0342366c3b10d992fd621083d5172d2fc629a82231c812fbe0b781691a292fb6683816b1b052fae22f847497d31634361856297cf0b7c2004be586ae0dca5f1c54d1d2d2f861aa83b306e52f7e16f84c297bb16742e684728dbf1b7c2c94bd98a822f625edc5cb0c11169e2d386e497b307942ae8bd78b561b2a5eac43108052f4e1068541037a086475045a98b520dca5e8c5510ae52ed65da8370979b14d43664bcb917e22ac12b889a9793133427185a30dc62f12084c109021614ca5e3c0fb027119de11f8676978b150c2c94bc39ca6157a5e0c21304592efe21283d517770d747524bb988be11e25d9c03f0ca12e6629a8e3704263ce23c8cec108051e3e1fe82e48f13187433c47838c36169218ec31d09b201ea3bdc03f002d1dc623587698aae14ca3b0c48709b6137403f475b844638dc71f85948e9f38f42c847398fb608544f8472f88ba11d2393c4450dff186c37446d78cbe1b92368c5990d8b10842c446bd88420e122efc53b0ac10376051835501ba177c1b946bb8bba1a02142c26d0719082e35d8285041612d43c846bb8ef61d3c105879100be018c35d878307ba0f8c3b887690a8a10dc35686050dd2165410d87388d770eac02f8063081a10c4202864b8ce21a042224209841a0822142c20b0f22165c1424621848e0a6a142c62101421d6c02f806300ba1aec3c1828508161b443b4842708521d8437f877b067a101433a86790bae178c185857701b90a16142864b0e4e1cbc3b483850a522e82325c6bd050a1cbc3b483850c9614a42c484d50f111af6310875b17321b143b446bb8d7a1c9c35d86d68d7b1d6c3c782850d7a1e2426e85890d8a14a41c287688d7b1d6c3c786bd174313642c446d78eb61e3c142862101422ee43c486bd0c962e843b4464b870a1b5c33a81970c952e862688537176609645da83c906ed1af6142875b0a521af41c282590ed11e3e21086d10ed10a16142872f0ed209d43c482530d7b1e3c264845f0d7a11cc5c6c61f0d491cbe3ad86c58ef6017c031872f0d591aee10787388c97134402e80610d750a163108761050a192c20f8b8c8c971d841428ba104a6018c02e830d0c96171c5dd826b0d892eee310803d17720a025ccc21717190a163b0825300c601743b4841b050a2e84186428580be018c3258e91173109f613e800f05092ee610584af0f212ebe2cb85888c431d6c310876900be018c5d78b98976f14bc2434bb58bee16925d9c41b0ec2135c1058791176316642c44baf8c421da43bd872f84161e44397840f06ae19cc32f83c906e11b462058baf0f061b4421184250ce61d843bd86ff0cbe09541ab80a306e92ebe02f806317321dec339865f0782102c105879106ae0dc4397c2590e5d1886105879100be018c02e877b0c42102c21384210ec21e0c19e84050cea175c18584cf0e5f12bc3c446218ef6018c02e838d070e0d4c1ae86d70ee219cc3388545086e188434083bd07321cbc3c1840d08863884694833d062a1d82397c52304161e442cc857304161e4405b81f90e5d2eb6218840d0889082e1058bab8d823c82105c20b0f123b6c3c78ba589921af25c5c65d0d1a11cc28b83708daf017c031835306ba1dec3b88409886e1022105cb8b0f06166c10586d70d8219c45c587830da22eac3b08ba5174f13542c44ba580be018c5d2877b04ea2e9a104c21b04112eae5d584110ef52eae36b86c30a6a2e842c6874f041a1ce25d4c11d03ad2e9602f80630a520e2c5d24ba78d5a1da25c5c6d70d8219c45c54ba58ed22e66356877a9717017c0318b8b081a1dea36bc6d70eb6)) (q (ReplayFast.packedGroup 6 0x93417a46758cea12f27bcc673202130be2e786268d2730bc2c645e98d2617a415d4f779eee3de2819c9150222223a7a8c5371ea140c605083ab06e540be1e783b9158140b61e483b315a140ae61d8376a0530f3c566502786c63972602cc050cb5409610990239f0a15ea810c3630a65407e16e8253063d40760fc8eb8a0373a442015019815604840eb4e9d84aa0cf41e08e9d1c5919ce339865f1c594026807803901d13e4e2a18ad4989706b462540eb8b4603aa330cf9320110c261ab82df0782095419e83710612175c330501784aa2ed280ac2551c59404e80984d30996252a809cafd099a24ca808c3571c89403e03d80e8a01b0d5c723500b801a005413f5009a012105c2068af4a0132bdc2088b2e8ed311943b44fef9fde132c266893497ab0d5c5ea5007a00e132c2668936a00f2c542698962a00b39ec1cf4eeb8856136c0388eeaa0030f141e48ae69fff10542078b6a9e4b3c9453e4ffd835a08aa792c3cd14b10ebe20a840f15250eb61d783ad1e4a3ff21d7d0011ffe0eba801c40d166d40065928b3f07762b127ffc3b1078e2b421d7cae7075e2d6a7fecb2d076a2b327fdc3b912a93fe61dc8b529fef0efc1e98ad09feb150429f898c9fe70bd41914ff19fe2132c266893e9fe325bc2698b209fdf25742698b0e9fdb13545d74c45988a164a7f5c35307093fa621b8c649e9b0d647a64fe78b4618941174fe5882a103459a4e1b88663b0a709c24105e533a67098e1b055233a27f1c417081a2c3a7f0c419081a20da7efc84309a21ef27a1c4311e853f767ee8411081a2c5a7eecb6b082e2c4235dc6bb01bd3f6e2ab846d0a653f665b8840d16f93f5e21b843116b53f567ea8b6b082621027eac40d083220e27e9c04f01913f2e29685231f953f46213807104ee0c927e7c40d0f413f363f8840d0fe53f2e09a84a29f9310dc5aa4fc784a62f0a7e2ce530ab93f0e1208fc1807a0a027dfcaa308321fea7dec53517d13eee2aa85329f73132426687ba9f1f13247c74eb18bc23ac27dbc21d1e7a10fc756cead045920ee41d841708322052589cb1314de107c3f94b13882e10643f5483b9626107c41d4fb5843a397a7d9c1ad1cbd3ec6599841115f53b762718f7b1dba2f127d7c4cb09922be27d6c943081a25127d5cfab081a104c40e4fab965e106440d4fa7899a3e9a7d4c4e1035214225e1c4c9178630b27d3cf7b1dba3e6a7d2c4d10b45300e60186929f3f10747cf4fa3881e106c5854fa1881e10545b44f9f881e10544184f9d8c3e189a7cdc4e30a8616425dac35717693e6612d8b8a9f2f044472a4f958696318a7c9c40f083610545844f91869a0bc27bfc59b08463dfa7c7c4cd12313e362118f7c9ebf3d7c3494137801a04da7c5c41b0b393e2622e853d1ca93c0623184e31e013e1e2ab81f29f0b18745fb4bb58a722ed27c1c6650ba603227c0c25300ca0c927bfc34d17293df61a68458849f14f42af424d849a093a7bbc4c91eed3dee23184e3097930be30f8c2e9ef33de426884cf12793de64b484d316353dde26684cb127117d6727817c861b019c2d285f506193dd624384b104fd3dce01b80789ee3209420f8afe9edf08741164f6d835206327b5c4cb09922c4a7b4c4cb09922c727b3ce530ac53d8626584c910293d7e2fb83769eb72e2c5c94f5980ca064a7abc4cf186d3d5610e89ba9ea714ec2a18b849ea3117c2648f4f820211d261cc45f099230e27a6c43708013d2e2a284371e212b861e98ae08d631ac42224f4388662d3242fc42704ee217a79fc2191de93cf610e8ef49c5738ac1174f3784de318a79ac363002d1abe26486ae9e670cec6314f318a8e08742c946db88561b04364865d0c361b6a749ce930d593bb62fb86929db33bb437246a58a763b643524f2b8282123a794c43108662c8a792c3b7079a2b02610c35718413a3e1ab8c210a763a3a791c3650a653c6621b8b569e2f2e0c2188b769e2b023c0024f0b81461582747ce8f0abd3c1e74285628b5b16b42ae4f0185161232262c46309c6131277ec21b149d3bee1a483e708b13bd636c8e369de709e408f84869ddb1b0c7904eeb84f20c9275fc5a3175539e629d8e54866714dc19943ad87820f0c1d68ad69737138c52243338992117c5cd42e786660b9a187c41f061d2fbe1e88c3c8eb7151c3ad4bed97de2fb2617c4c91d7d01b61088e78804b00940364bfb899230ba204c359081110162068404888f103422341e988422fea082c10503d1318e2158c62977313245dc4bff843a3aa2003c085000d2fce02f806317fe01840018bf28b7b125c2de4c098b3230220c2c317030a01ec006815e9dc7017c0318353080e1dda770c3e108b13b66361855e9daf0f8c2b94ed187ae0e12767c11109a21cba766c14b0e5e3b2e34685ec83d307a409d4ec581f604ea39cc739041a08443f64ec1841a08443f74ebd881e3af275fc25b17713af620e841b10213aae21083869d4b096c12c88989d432d1c12d8b1e9d2f1ecc3dd825b0f6939e62098ebe9ceb11b400b474f8a761d3a329c4990535040e081815e8c7310942cd8ba08b7b1484293852d0b73041c09c434185620c140138089065208cc32985bd0c723c0c2dc865504be0f141a0465385620c14013808907660ee412f8653068139be2678472986f14f422e8c370abd399e0df81d69ccb) (ReplayFast.packedGroup 6 0xb8411e8425087a0fbc03d812d071e0bdc18f82dd068a08cc152828d074e0cfa643c95d09c6256a25dc34d00f5080676c8c870232058c6a2842b040243d427484d51ace0c4428084bb2209359e21585c29a8b321c01b8ed900f5321e10090f509aa121c2978c3388d2406487d4c27841a086c1164441841a3c6a1d6c1bf1865080600a8ed909aa43d42338487021a1294274820107560eb41b191010856058c25d862106220e7c613851f1cb613c4792806521e607ec80082131e42357486e8e3f0d8213346fa85fd02fa11040a98b9a897740f418f850104760bac16a84bb1aba4002100ced909d2433c2158201220a1402100c4d509d23b6487a8015094a433c215910702c60c7c16e86211ace381c74780e122060fa417482011cb613c46a242019e421b04338874f190e33b470e8e151b8e43941548201080a2972703c91f21862abc7d38aac9acf10ac18f862109d2038488183e905d2396c2788d451c0e389c88490da9a8b35142c78d369a8b351467780bb1acd44267038ced1c3a38546ed8df304360aa40d68874a20f140c2c4910587e60ba2881c3f30741440676c90cf801e01ea71fc53b1e4238fc8674dd7997e374c1548dd6a1df0bcc00c4ed9a1de01bc76c852f08d2047487dd0f903ad3b6626a90f51db143be87a84d508ce3b6286dc21b21b50c2646a88a9061222da6acc99d13460f0c4d54d379ab234da86fce5d21ee437a873c55721e214ca864d0c921cd437e05281d2a18f086c4b950bf8a7243ea7b2d0ef1eca218265bd0dd21bd327685f90c6988732dc64e8c431aed3fde1e88ff6a1ff0f3450150fd950a086c51550fb84362f22791c5591e4543e60528016a1eb121487a50f78382070c00b50f581c2434a6f9cdf30e9d43a613590e8a1e30714878503d89e200642c44df3a07a37cc48384e3121140f681e891ca1e7428480050d992ca10c44af4cb7a1b232da878c1c7002d43be10e822310e543b61e583d1158943ae529821b155943a605790e2a053105c81450e793fe088c4cc5029867a1122794c43316a52cbe7948b2ea00340048148b3ea1cb2a842718a9ea1c730940eb81c1002d437e3a78c8721c2088c86f50e1932e138c4ca50df93fa138c4fd50dd9e42321c35f821b043a38f44c18f9b13012e6e5cd8a46a1b729542718a529beb37d42c78de08613132c18450d9828e05046534ef58432083477a50d7815e0762854c21b041a2fba852d0a92149433e2c990cf0b2143562148e35002e029c1c34b91884a2e4285dc66121762a8a869c1d903ae06fc0fd50d1823a064a867cf31043625f4218897a980301d46004f6384363d8a792cf2514ce2a141e08aa29e4b3c941e383c314bd42fe2b190bf1d9142ee86190baa18f431c2b186c10cba38b44c78bf113e935668678d58965f2c9421b8b2ea19f02ec669502f878a40ba65bcd99188632da862c03d218a09fa866c0e50b11432e4f882231315432610e821b1309431e4c58bf113e143160df8242a1872a6c2188aa2a183182c37250bfa1621b0410d865d12ee38b44bd50bd884a2ec2842c53b21091a76215869c9d0706f40958e82a17729dc54d8a851d3a299a85cc21b178942ce19e90b2a16f236c0958b809d1f27dc4fa8e8f13e142d610d815aa16709541e08e109db304742434c659db23192858c21d1d9142be85883c9215d42c653c83bd14b142968528a84a1530f2c85450a78796429a857c3b314b542b629d8bc2a15714ec29b8bc306da3afa6adc3cb1ab542a61df8a78a14f0efc5914b2d965a0f241d98ad6a14b0ecc54850a38b323ada850c3cb07a6248a6aec3cb07a62b2a6adc3bf16552cb659683bd1599323e6ae8c8f055a356a84fc45f18554276212826d06920e3484e858301c20c9284ec42508b142660a890989c470b7c711509b9df20b6a84cc2dd0985425e11f829c897b117c25e5095896a07ea849c2df160d42460578bc09d0f10dc7434beb8a762faa847c10d210d42361ab8355150d3a1e1ac8e86986f094c61b4b5584b62d52845c425207d406e80d859ea11340d40bf508783f60742842c5450a8e2742841d083081e104457f5083966e106c5884b5584b22afa570c3bf16aa19645705081881e2d9283fc429070d41f61df8b54a0f7118c25f507988222c5283bc5550a6639d62358e7481af135c13680d6a0eb10dc4a74feb84a63faa839c267071541c601f828120df00540914f278a8a02dc5ff83999e4e0e625f5c4c902222faa7cbc45f09923e5a2d6c53b0b593d9e7b38474a0db105445d506b8716094c23d4c4b8426312a834c4c917d5419e1eb8b96a0cb00fc326506389ae0c92830c5fd0c49417e1b1846b1f75417626884c912dd3bb67768e2ca09f197482745a98b52158a82dc08f033606d2349c5370d25416626884c912952fae2ae8e5317d5412e346865d17d6412c1b94bc183f6074a323c2130c8e2f02826c1f92099415e10e822a8f2315141ac84370f22165282ac2df1e9922be45784111199414e0d688bc8bd3013c2f48c0ea0a30f645cb504f84b638b2393c7270b29413605781d2a09702847a050499d3638b2823c42b207d41161298322a087084c1175041882a3eb281fc4d7175d40f6271891aa077117c25f5039820230b281bc17d206b180c34a4689882a103459845d38ba61a227bcc3c51ef14046095848e849b)))) (q (q (q (ReplayFast.packedGroup 6 0x18dc318431986321a8a882c45d17b940e626490388db3150436c51038aae07da808c54b20213db610682191c6608ac0a88f6ca203086487fc20d1cbd43ee0888c6a9b83083c6e050f597162192327c00d0c9d01fe01a807ea1e707040e84dd585663752878c42704ea0e126edcddb002d2f5e11185411f3e2f5c7904f9f82563e7a021c0410086011c64843998a8a0e642ca50e988524062016c02d00f543966e382410031437e01e8384a1bb088c0de820497cf0d645f350db88520e2a768c35d1da11a1e1a68686932b27ec1118994a1b302140284eaf9c66086475750cf884e0e32862c539083a168a067c095019d430e084815ea167002c85950bb837a081a85cc06100be33ea859c0130501424e196817320b541364028431100540f612382a0978f02d421d45bd8b7a2f1c24341e7808601140f34f8388420d3c2cd8ee08b531074051837687630d541d885a89edf02bc75c45918a7a138c2c84ee99f060dda33dc2151edd10ee21d80cf1dd219ea81dc1bf209940862138324a03338d41c241ef824a07ba373c5d90dcd405e1b283a49ff708442d14be98a6a107c10a8be89fe300fc7474fab970e133c5904107820e04ea146c32f04720a322d3c5450b4e3c727d2c4170b45025e6f3848b1bbd024604b809106e53e7e0de81e2820304047374f7d882a0f0c3584f29883a2f32791c1bb09f13bee2118efa8d3b01d434e44bd899212f2779c4c92075035e21380d69dd73e7c7d54ed589be3bca616c4c91859294626d8a50804b021c0124e819cf6006237fc5371f49110e22186ff0b2939ce208858c9c4f00f474080b284ff00f413f4e17821a11ea36cc6d90abd37d62188ea89bb743c47914bb5881e2ed264eca6309c629920efc52f0a4207c20b1c1df02c6327408e84d5032610ac70b8e26993b077c0b1811d1bb632746fa8e6b84f643a264ec1df02c604746ed84d5085211f464e86129cbb08745f74e2788560c8400c84fe9c473f5c7948b6a9c2b367c0a18cc29beb376c26a819308fa140c64e8a350b1137ce2348c9c9bb713540c8848708d2059268fc559204119ce219863a8cc3048486f43a78ce630820b1cd1f02c60eac1d386611c46166c7be466182c613543309001172235f617880188cc335f433081629b87054c10446619e4a198429a90f30796084c75f84d315ef0f4457b4dc182a605e26bfcffb12c9058e26a816303be35fc1a68e6d1ce609a417a4d7f82c635f61788d7c8573013c15c4d7d89aa00645c84d4589a6106c7d9416382c6347e1d380af03be03a265bc3611cb930fe135835f071530ce71e850b0b2919b626984cd14350c2628a859482c712941d381df09aa058c18483250a02149c68f8486861319b41848d7c82c7058c13483a703be135417a8c32861332dc7f890bb1a8a06e418481ad07e630fc812416383be19b46be848508fa32740b181b907e634226bec90b123e25bc4b6821b0a86138c694c5931a271bac687c61d184d32de65b8b3f082e2bfa65bc41508362c5a64ec4d51be9321e70a8dfc9737134c19e84170f0519b60ef83a707e61354689866d090a0c8c252903d0ac61b2430d8f4905d214043308b9b1c4e1112336cd13074e077c26a866d18670c8400c85008cdb129433681df09aa30cc29781c1037e121c0b18cb704a63274643858f17db2fb46e08d0f02e635f2619c4d5094a344c33681df20320fcc0eb81d103f60064694848708ce30ca694c0a104a643142ac85630d8219743308c8706ee2cbc6944d13874e077c26a82f11a26121419285011a3f39ac8824d1385e20e9c26a8d130a5614bc0e081c30a02121c7758e8e9a270bc41d381df09aa0fcc0eb802f05d2140476a4c878ac61b0432e8df3190e405c48a4d099a12370c68f816f1b093426684816902e6344a684cd0902d635fa694cd951a5205cc6ed5027843a086c4734c878ac61afc71e86c10cba37cc80b890112b6321c85c50179c5a10c44a250158436081a7fec877083621e27f7c415089119b61d381df09aa385c00c866c9c2f135428282f505e209a41924e159c2a163c70b4fa789aa19b21d3c429084a388c1d34f7582a60812711cf2520023c84365861d21e60f2c5fb88bd079a226a1d3ce23084a10ac214840b03723fc485d8d4506120e9c0d68f7507e630fa711c4a50b0a102c2148425085606e426a82f10ac61b2430d83f309d6388a019c03300a93dd621484250856102c81290ba9d3b06b40a74c3389aa30cc7ba4e5182a63942713c53508623fbc7138e9d041e2fa276ccb5321262d8a74ec943124e42cc49a4e8f8482005a711c509067611245cdd0071c462e6a71fce3f14120f1c5114e3f878643fa711c5350ac62fa4360865d041e251449b8929202a255a5cdca1714722e6c7118a469c4f285451f8a07147a0cf42718e249c0f0bcc2338241090d37d600680151ee9372e45e812b16750e9e49f895f129a43641d34309918a0c244724dc785ea00620efc4d521ea077c21480af07160e34294835d17220fc26b3c52d090d35164b282131a8912ee25d83ac9a8b198458b8ae7167e2dac269901689773c8c81343a79d3a24c21b7c2131ff908066658dcb028a36a20efd0f509d2135476c82011722149c29584872032046425d81630476077c0e7804a83bf0b8411e81df074e0ba4158836f14062b2c0a98922874f) (ReplayFast.packedGroup 6 0x41025eac40f17a9335e11f824907152b3e567843315b132160438c8498bf317c70882af05560a9c66c4c5f98be335c15a82b119c1335e70582b719ad317e6718e0c815b317c6f740a7815a029c73a4f418b363e32783cf4108f53b0e20b825b078643d25dac3d11e0e3b0a180c5a5176a18141808400a31f3d1c8b4517387b245ca221c4330885463626c8456a317086488051898c16078a8c3c4331c9d3e7e2a58f9ea30b0b1c3294ee981463ba2797c43304463c4268ecf2f1a39460e2148ed0a303058c25b4c5d878a31728bcc42122e545ae28c81e2a20306f45f1460d8a8a086c5e7860d0b2940be1f18386a037104c065901a9f33106c7cc502d852a15541cfc35d073d3afe29a8ebea023187482b4fbb88ba4042493c9270d793b9620e80a30761398e8b58e3a9c9f2ffc306867a99c7338c70c4d9b8d1a197423a857517c1360e26484d11239304e2318c129af3085c033841f1c9e05fa6a7c5370a722b1a6a6c11d21a5351e258816295830f4c1df83cb15812c96817902d158a0ef45924cf580c23b9263bc03d18ed05a66a3816919e9249e73184588b1711947dd454da2fe249c475854d10a6248c2b884a9125a04ac2c58925076602dc09e8d4e8b1712bc49584a9125a23ac4938853025615342b8802f1246162c006801522520a0c09e8203208e248412d8cab1b7202fc6a6458b91d6214c254892d025615342b88569005e072c09d82030b16029405580171e6a32e60cf83a48b17249c2a68569039612bc4758853095224b4095802f04063a94495890d124603b472581b9124232e412d8d79028e32aa2a6c1d111d6249c429854d124a00bc0258551095e24ac4918c091252105425488f922f214c40838c43035224bc48684c92201153647588f9037a165c4938923014245e41aa854d03a214ac2928573075612bc254892b125a11742c5851d0b9a17dc8a983731242102c81f4cb991d608746cd8cb90286360a8bfc1f90cf9249e05787b10142165c8be83e31d6e23ac493890d11f21b3e0658211043201b436790baa2fb02bc076517b83a214942b943798a520de42c451798a6e24ac29a84af126145de2b58588a2eb11748a9517386ba2e5c1c2803d050208fc1cf44bb837e12ea74fce9f03c545c60de86b6a2df18b4808516d8ac645ae68786caa2d30f442b1507b89c641ea8b3cbf710fd354610d8f1c89ef06fc29944ef89ee13ba3eac7d50f5e08343d647d58426083c3ea4bcb842e085448b48b1842e0844485463b8c762f2c4584d4780ca05a46a381731aa10a660cf8298a253003400880b297972f2c31d825511453a9601e86508c773a945e5430185f20c0431d478f86621e3a2d7d129065216ba01dc03b006e03a279ac09d1e690d6e7cf835b20214596388811d22752e3e1088b8f00d9458e01a8078a27f067c14e4bb78b0e44fc5db81d6a2c343dc6e38532a2bf3d8c4c6464b89a6133c4ac4403881a10c43258402a2bb00440058122a113422423a515b884e40fa725c4d70b36392a8acc4cf09922c3a8abc2190db1455687b81d6a2a7096c737427784ee39928a8c5850649453e116861d083e15ea8a6c563018a17443644f858222134423a8f850d29452e4fa82110fe1452610a820d0fbd451e20e8802a28b0d247364d559aaa34cc05d8cc8a2872d3c2198b66a283148c29881f099df33b4677858f19a5338e70882b319c543c61ae90f0a27f09ac13d838321c50c3610b84d3061917d610b84d300ce107c2fa513d84da433a89dc4dd090d412e264904aa273088c0de80b7077e2f6289bc153037a088c1078204a26b08741b7513383ae385e1298e16a263094c7ca512f84261bfa801c11b0162075a7ffcfff20062cfa191c42900e209dc1914c0189be3002896c3151c250bbe03d800f05dd44ae24c829ea2530ab40284fdb847e44a27e5c04f029d0b161628298838b07147e58fda8caf0a9432b4eaf841a3aba3bdc42107150d1e121877a80a3023402841a1811e0d1a09bc13700ad05660d08158a2530b043294e11a252336c1568e10a2530a941548ce6a0034004876c3d321d9449e1e583d11671449677e8aa8a04f26544c9822313f1265610e821b12fd26064ca821d043626026a4c39d073614ca67bd02711d2088c47b4cf39322088c4fb416f88ba12420b4ccf302de05a467b4cf399e605ac6a451238ab20e8a148c339052116ee2dd8342a2430904141511f889e0d4288ec21b043a25f288dc5431a51431e10e90c6a233085410687d69f2715147c94e2b899e2482222ce2b0889445e10982150f611b5e36b8e2ca22b003400a8282a227065c0bd511186ae443e05183729d1b38dc7468e328d8b166c3624d3184e23b42659c3e11d55326e687857a8ceb0b7c2658675080130e629b8c389933137c72d4c75817634c21f2c3e5193231d40b48c78993305ac0b78c9a98ef0e0414143e598ee32640b98cb2850b0f941424deb8a4a07425d7c4d9175d09d621382751bd62942886c4cb083e168a885d10b0fc210543ed510b883210745114fc59f8a30b283cd0790826103c3ed50798fbe10745104fe39fc628e420c87de9fc7104c20687e09f9b3f3420c841315252da67f1907916d1442603c81909fc33f8441f841316d134a610d8d28a20f085c20c85a29ca7096c61646379ca611da1adc5ab0d3d00261ad80088c63)) (q (ReplayFast.packedGroup 6 0x133c20f8ffa95a318f42678f4114012b1e2678ebe933b3cf48d6443ba2323cf44f64137841e1bfa05ac99d016a04dc5638ad114be0f4421d4ad1972645b2567cacf086210dc5684b93875610a45dd828c958f267409b80b5158e44e45df8a5a958f45b41d5875b815e2f047554137a40a267405a813714120f44721413793da10a409b8f3d077e47e209bc59b0aee04dc8ea40b5933a356405a875b200245b23adcf2514be10ee3ad843114b902d66ac9205133a2b1c5c9843d037a150406a8b9514b229941e59139099238dc3ad8ec917b22f343608339016a103c2e5843b21752e565ca8acb099245b41d58ead227210f42a085351e822ac46948bd30c2218f42088339178d2e568b68e871ab92e4e212859b0a8214d4903820d23aa2e8400c8a6514ba3e4422f835722e22e545c94ac7958e46f45304d59a40a26745058d5923ba2824721c5ad0862281a6acc4250b36150450784c9026e23e47cb8874826f283c26c85890a3e149c00c81a505ba39ec76e8a0d026e390a4cec9a512e6261c4ce8b97a152268a4cec973133a2e5c5df9202933b261c4ce8d591346464c4d0499d930e26a4264899d041a14ec29a920920722f347bf899a8b4f02dc2d34c578862315a300ca1115be299c057842913562f041c383ab0c022b5c5df8ae7220310c475646018446382c300910097fb032c2098bfca4172f041c34b97815e10a45cb51f9977e28125cbc3ab172e47e272bc1bd0a8e2bb45668d4f06ae103c72b845f15e140c61e5899c958740c456187fea413267420789a0a40f280c1068a58958710742098ac2a40b431c4c390c7044627b2901c9ab130e25cc4d0899f086e42aa5eec53717b912560cf8494a403134481251ff82223e228fec03f1c6934761db8d1ca3f719bc2034ef382a63bca8fcc9ab077e267a8fbc35d20ed2ad6209841f15691ff620887fca3eb027c13b8016a3cb1f5c2098a0686c30e2c8e3836106be046c08a8016a23344648f289ec87fb10a4074415787fa055a8f8c38b23e20e328f9c1151c6947c61ae83f0986310a40578d95071a3aac01f8c3095a72bb41df8ad295670efc55951ef843217e488051ed82a63aba8ead1d513da084c47c4bc1815e2f028cec52d0a6246728f5c17310a52f062988bc09c5344a40eb45f382223b3c0d686950be638a28f4cedb0d31479e10a822e844b0894453514f842a453a68ec42f1a39445e88b87e9042e24328f2c20d04221fa2715c4d11c55478e26784c91579478620e841b0ff9477e0868c6a9d87107420a88049807106c12d8ec30a22144c6018e6e90cb3e644324f3384a63ccc22451d78796475a8eece3f1421451e26884c9125d40c62079146a03b3adc818901ca3b7137c03a8190a3b3150479d4f75841e3dd25c6c2df171940e612d841b041a40e28ebcf9917254756107820d12192d565668b5515d9468612d8a58851b0a348d04eb39d6611228e9c4d71cd9183e133860ea1f302ac87c51d180ea10ac074425f8466097a8e7c4cf1ce547361aa9170a38f471c0eb4dbf815e1b4c29890da9b2b02bc3698531070d33b66ca8ced028636fa110c54704461c9a094c1bd025208840f143e587ca075a684c53b083e3cea1f2c5311d5505a61f28d09017e05a28e5c59b174d47262688646a38f14c41c5400987f200228e2c0af0719470e0a381411951470629886d2a37f01d426f81929d87133c7614101899e117408051bd879645b2606c0af181a436a8ddc59b069e1422770c4211dc146e62108458a36f104c7fd51b5828e32c28d9c20f04221efa34bc03f0d2d0e36214838c971b30b45c684bca36304443018dc0a35f2dc42188b7ca35b1fa40658a5c9a0701740318d028f23032c3c851ab8a6e14e45a251a987c2376e210838c9a3f347c6ed51a786b229ea407c4df22891b364068819101e3af436651a5843a085431e51a38b320f7422c509b869e426a7b8cc7519853cee29a8f3a95f72aec57d825916313c5620f841b0ffd35567b8841d083620624dcc9b907660f2c4e849b993720efc4e2432d865a3c52172cd551e920762146c38f1fee0ee4573415785ca055c1465089842613440d6811121113d7e20d825b1ebe454a8d0cff715ae0f3c5ad519fa33e2c74269896aa33f1344267893ea0bb41744b584cd170d467614c84a2a337150c21885949d3f3a7c116432585ae0c92335c2190cd63a0a87ad0f517b63a0a8ccc5372071465e2e58671040e146c7224611843218427e9c3cf1fa52b66402841315b13ac6758806ca32b086c8c85193886242aa171c08905c50c2633c86050c321ba41844d2b81422fd2641cc83017e34aa8c8c22d1e8f3d1c7904645807e12143224ead843a3ab2114c2290436088c3e142e385fa0b8a193c35d0d790b8e19382e2a223106431e430986122cb287ac21921752bde1e58af6a1b3132459e50b99502138c54150ab843616b21cbc359086e0e5a84ec2231d513e662678f98a0e7103c8884c138a86304a6e0c4cd1b812f9e2088be6a0b70f8484e42e5865e0b92817c421205d195e1948656a083109c8394285884e0a12343c4d70d0d405600d90d89df7166477d4ff981c2458a7c6c05d21713a1e26490aa8d9b14e436641f3838e07ca708c4d90c253836196905a8d27133c3494e0b8a8a3a1a6f7c3d11ff12cb6106901495832b045964ce3887a) (ReplayFast.packedGroup 6 0x83487a43978a8a0e5a735ce6b2161464e1a691d29b2b10a46ca4d0380be340a8b9c535235541061af90408db7105436d435b8a960d6a8abc55122e542661069156861b107c186432d83360cb22d7c2ad0b5d19d620886748d27106c34946618cc248da34ed1db21321a72760c03d013523fe760919311fd412e1e583d314b13cce7998911041e27c2799c213041a23f2791c7c3042e23a25e5cbcb0fe5300e10685790aee291c92e8c0317163ccc50d497192e208443e149798fe608444fb48ff9d8227ca1aac9790aba1afc30386c124661f542bc85351f8a41a422f8253021a36fc47f8f23041e27c41aa89f29e4714d44a08913239a23da47fc7d512f23f141299069021a36fc22f855d0d7e181c36092330af214d4109820d128223fc1aac3551e46412a934d267123a083c4fe52678426083448452659222085c3f65263a4c61fac10b890ea4c7084c10a87b2a4c3498448e82170ff1498610982150f79497e1e583bf143d3fd610a820d077e1f724bcc53f0a823fd41068978a4bb28a41068a82a4b349644f782110fd5496e3f289fd04221fe28cec52323391f9610a820d0fc9496610a820d0fb1495e26c86c4a4ab098c8a24817902e19ec4da427f8a66090c1bd827ea4a732cc0f44fdf9fbe243a642c05d1909385e70b8c0c86d714d422f8bc306d613e2928cdbf0aaa1b4a835c10d039e41aa8c5d18b083a103c3e6518b9376104c3e442778a62410413b4fe5937e10544ed43f9a3b2276a103c5350aba1b042e586b7040e08141fc815311dd09de0e08e4304ee43da4a0c91111fa462c4a04fa199c63f947d081531e293f967f28153249f28842068a22a34f1a2459c4fe59fca2cf253cd1a714f1493692688370822205a926c413083e2c3a659c27304ca390c71a8cb2a497492c3f1821513f1492e10682110fe941f61e8907ca43710a490d5229877e2bca90ec26d06c142c60578dbf21b60484914418789c642c203dc18700f5406e1ac84372035486690e841f2431450e1e891428d9b3af4366841f248f104c57a51dda3ba491c3ce5249881a204a923c4110f41477620f841311592bf657e88230836205a57ec41d083e2bf2366c5791d7a47743664bfd84222ff24e5c3bf139549166a980bf19853d0e1eb8b9c96cb18e40fd8c4693f73d0c5b2490793f6084c10689069f473e8c57c841116613eb67d689bea42b289420d8a18a3cb48548f24947937e2d0c4a38d8914fd450e1e589bc9e33450c2188f18a43702bc83347bb8f76486c3fa5243815e3034920c1d30aab09cc13290f6873f155414a83d7073d48fe20d8988a47b48f44d8841b137948f620b8415135948ee1b183a4a47314c41d2523783a2076405590f6a46b43e487b81d2a46748cc109820d11cd48ce4b8820f11d11f1e3e38419083e26c2918c7c3083a262a7dbc5791f6d48be9178910a02338dc80886ca91e748c447884c911e548c626684d113c948be4f8913715053f7e4f7913714e93e3e6c18f8f154d3ee67dc8fdea41f0efc5174e29838238a23e3c7c7082e1f3a82cd059128e13345a1520da41e1074906522d94e2107c3fa522b916a107c3d347a58f4a107c4594f739ee60632914c1191c6932de21480af187e365465b8386a44f489c49084cb125d489e26684d31579451e8a3892b099a2baa912c4df0cc5488e13581c11c85488648c8aa7226e27e290fc99313b642a44bf521d9066104440a521b842e246290cc4131615485e7b28592a42b08341098904a427409c6f1521182a63a327d6c40f13a9338e6718fad081e255a907c8ab083e1e7a906c41b0f39434626e90d0a3e7119c8f952098826107c586520395de133449651f986ba0f548914f739ee6063a8d6c55906ba46b28f9c4691c852c6e7bb8b1912722c6c2718463097e054c50c4b27877e0f2c59347bb842608543dd51e59232083c4fc50d5881a105459949fb9236083c4fd503984ca43527d2c4cf1f491f563ea90390422085c47b51e3802a003c0914fc986ba0ea25b2cfc916c94786207841b11594776208881aa37b400c8f951ad8a6616041c35193842a1f72890c2152219437e006811b03ae415e01a8e10a09b0efc1e98a049c8702c47214ec39d86478c5755039842a1f5278ac40f082a28e2764d10d1ce6206a761d1e309962ae2743d0df070d395e21b8c609a3b103468e4d7989a635e2721c0a9002d35660d68bce97a7104c3c84bc7883a103c4194bbb843610cc3934b979e623ea482b4b958f8a107c4cd4ab5869a46fc6008c63007e4482401c21521891ffe1b190768b5b3b0c2d687fe8f631ec420f89208ffb2ad43fe88029563478478a8ab08503214c21d879a80df01bc1404b9384263afa568c211044637d421880cb232e1b8a300c0b515da2b445338a11041a14dc4d5860110162ff456f4ad189922bc2300c0b514ce284410689ab15e2180457684c9041a395c56f492786ba1084493499d84a60c9e1ea8326924f0f5449345ad9d861064562443b842e1bfa05ac0b5240a44645c9899d087646441e88a5e887744642b185ad08761b0436585cb0c3a42ec82680cb184e29724cecb932232481429a899d07562b448c88a610fd23d0452b84cf17fa2972568d11913da282c8f28ad0933b44642b186c10b9610ec4ce90ba972726944b987c5130e2e5c8b683ab184e14d43128f411336))) (q (q (ReplayFast.packedGroup 6 0x21a2048c00906aa1ffc3e085630d921744360865d0bba059c49c918b1f7a132426587d1137e028c772914d0192037c04880b90b92001a49cc4d906aa156c0fd825101d921ae43388030f29219643592730f291ffe00483550ab607ec26c809b132613243ff8251231625c47de47ff8012156c0fd83550136264c26487c3132225c493943558ab6351c1aa47f79e6e058a3a5c16306963cda1aac74b0012156c0fd84d906aa158c360868d0fee1ffc2bb84c913b6409c5f747ff8ffe3f947de820d12fd1ffe2b186c11db61a3422f8f67185a0434129869d247a3ef410689771f3225d23fbd0d7021a31ac90f474b8012156c0fd85630e961b044c9865d054235346208661131602841298269247e0dda3a5c45f0992156c0fd85631ece1b04086868d1db6434c86b8c2d0142262c1298f5f1d1916be87b81d087db04746a68c41244607421c5c031005e434a150cc0d04d61982010c35303d1002615091cd00420a842ad81fb0012026c1c585410aba1b2c30e8ef517ee1eb21c5c5410aba1b2c30e8c170f250a862a0855d0d8219742ad81fb0012008404d86c70bb20a841c583ed099a1f542a0855d0d82172c794922e87db244483989148717156c0fd8009004203b426a8250866f0f5419390f1182a3f7c0338d2085431e6414984a50fed0a4e0958c12813704746a68c4103a2488c04d423184d643da010c0090ab6058c25880098a8200242ae86c10d96172c30e802124424264118409ba1a638a482b809a82ab085461e4021801200840aa85410aba1b2c30e924b204e08b20aac4d90a82156c2ae86c10cba07ec3fa815504a229fc8398a9484a31084362838b24ea31220aac74b0e9a22443fa85410ab61574364861b0ba21afc30386c103f614d454e8bb508321124195924b13f244340948a71011a028405181d304ee29fa046c0c91fa6023400240218a82156c004855d0d82172c0fd815500420dac12882930a560a846244293a3ca2e4472584c723b248549088947083624e2128c5410aba1b2c30e91e524da08c68b389048043156c0fd802124de0cdc31c40218012055418185410ab61574365861d0d8219742e581fb10ca0fb4118842b004216ba118c0090a82156c2ae815506061b042e5865d0d96187443283ed023604540fd823103a60bc429785250a62156c91a8251247249ac14b84b684a3156c1f98293059a09422d7c1d30a4a14c490983f3058e0ea2118c5410ab615741f686c10cba0284010840b04622f9477a8a3a84633ebc512820d23b100860e680a5071e046c08a84d903f6484c813923507e6311c11887ff059a0b1c16c82d30b123b146ee8ddf198637842818d9f004216bc499c1451b910fb62ad81fb07da484a432c4d921a63db40508a2517ca28ea34bcc631d1e3002181c55b03f610a40579091181a2f041c381bb0606409c6618c7517b105562a080090aba1b042e5815524410dae86b80af0d2e30320aac55b03f613640aa8355972249bc19bc52b0543012c02c908682ab00242ad81fb02aa22444fc855b24262f5c1f9823789562a920aac89121ae490c0188a61204e013c66140098a8213240048155046e38dc7e290690d821b2c1298edb0c3a1f548ec82a1066e166c1aa84d7069a1a1c16e84bd09c214240d4822e86ab48340888e9710062fa449943379dea442a150c55b03f615047e2825306aa0c9c15080b5066e0daa150c32723520f840f4909b06be12ac150436b8012055411b87d51c6e1b0479f868d016a427c8e687d886ab132411b800902aa1f548ec8ef51fc508de0aa8009046d0cde8c9834d0d0e3b7c19b80ad054a0aa466442378a821574360868d18d613243ea82371f7a104c81942378f5e04443cc415589b200242a0855b03f61574360868d18d6043486981d10a560704708803501361b140764009899215042ad81fb24f238dc7e290690d7e094c0868c0d210e14c429581bb0a5e49dc0048e4b046e0bc443285411f8a094c6069069021a055474c9236846f38dc35f86070d82172c2a0906909920d548ec836b1282362408888788013156c2a0927920d20434843852b0a4a14c493b90c31f8a38dc360853508be06ec35b823721a602840fd8253181a197435f84c91b8a0e3c004836b17ca2e648ec820d1201002671b86c11db62e942a08fc520d200ac22f84c91e6647647db800914452196432836b03ce47626e2c4c90ab607ec1f683551b8a3e848ec52798a82156c0fd855d24ee1b0434685cb0cba31ac08690d3014231ac08690d7245e2f9481952778ab615042ae86c10d1a31ac086908721a607040708e10a4eb0c0c025527388323ef2938c2d9009549be624863887171b14294804b071607a40174e8d8d3a2622423c67b108d2e5e1a68b969807300c52649ef94d20b7c53d44418a4a48e20f3c20d042623ea0c3c90f041e27ba0aace370d82172c0c389491b12289a04cd21923b1002671b86bf0c0e1b042e585410a6a06f42208e8d02aa45c40f38099001149b6908821917de2582935c52524720a4c87b525d821a094c34e5249842a084c3da47c1842a08343e047ab842a084c3d5495192a2362451851ef899a441a528c9130fde2a2c21d8413150d09d613a8a50a3a719b44844275a3e609d2408d2491021473610a8f3ca2cb30948b2913b0a5e400a8d5c20d23dd02d62ad80b4a1eb) (ReplayFast.packedGroup 6 0x43c48038a0904e234c48c1840b23b2085410987b881230554414408d804200241e883d3077e02642a0808d08420244698890d0abe1b042e5913713d902462588a5a811b245c04884cd081610a45e58f3a804300241e980990a820eac2ad85350abe1b043468129040e00841938253185a02d43dd86591eee48642d1402180121504046855f0d8242641df80990432008482642198b962542010c55b040e150401042078ab600241d581290a8202342af86cb0c3a1b041e883d3077e02641038219182e24a210cc6591eee08643dd883b07f108662a0855f0d822f0c1298ed1081644bc8ec82150f71081e004894f20fa20a4897815588262d2a046c00907a20f4c1df80990a820eac2ad85350abe1b043468edb02aa04a40468a51064e094c61687bb14c2443432c839f1635055652f8a890cb23a9c5378bcb221a1fca04cc155013200241e582070a82157c3608303213215042af86cb0c3a0862181c0090ab614d43f6904b0e724434534826f054307ec62041558012055484c85410abe1b2c30e80990796081c10cc67b0fb5055604c800907960eac2ad904b214a055453f4099843200241d5855b013204741f291652446421a04cc00907a602d42a082a10abe1b2c30e867b01310086264845f004239540dd908e81331504150855f0d821a34004909904320efc10383030fba0c9c32c82531ec230b404c43038a820a842af86c10d1a426410c820706060c9c1298c2d0fc50c0e1508009040e3fd2150c00907a6081c2a085350abe1b04150811d04ea08ac52b87e922324432150c00907a602d42a0820700120efc10c808d0abe1b0434685350542443418183270cb2094c6168a708607086400483bf0a822a2c01081bd13e50a86046855f0d821a3410889f3064e094c61689f8811b1fbc04687f4843300241e883cb040e086453e83cb07a22074128c215043a1b6210cc00907a20f4c1df82070a8214d410c90990abe1b04128811d04ea08ac55b9121100909462a0855f0d961874128867b100909462a08251145e19647b591d9081620ec7e38ed084a308543f0421980120f441e983bf040e1504544821914bd08ae08e827122c9086632c8b1314de132c4bc8f3a83eb18e40fd85290a3e14ac02583a503ea0742103c55b1a8e081a055c11d21a602ac84342078a82081c004909907960f4c2af86bf1c7a156c1d581290c023cc427184ab144d02ae055926a840f156c00483ab0252429482583cb02aa12c453f41558a82157c360853508be27c48b88bf106a6034485c4129885202bc905409b89963afa048ca891a62297a046c99d178500862af86c10a6a117c5e186b704a60082004c009011a265c8b68982811b15042ae86cb0c3a0024048808d24c2026c0aa821902522fdc484415582aa08ac3d381ad0f79026e04880090a821574360865d0ff2026c128800913fa023448e80910ff215042ae86c10b96156c0fd82a1066e081a150c09101d90946004808d123a02443fc889524c215042ae86c10cba1a345538f8f181e0444939847504a62a8428b8251064e2a0c20e910e84a300244fe8207a2722a3a046c091011a00243f28f3c82534264441408d812215042ae86c10cba00242ad81fb0ff2496c4fe809b0ab602341f68aa6811b15042ae86bf0c0e225409485410aba1fe43a98751112a1b2430d85d109b209445508419176a49cc22484cf065629d404680a104ee074a04dca8320e62a62048c0090ab607ec04d8091040e0a842a0855d0d9618745fb8ef512110a86933855b110608641b58bef11b1081e2ad81fb001215042ae86c10d96187404d80910542499c35f8e3d09ae0c0c1038b91202206b448490a912c50c0e26b86db0b362e5a150c35505420c0c46f896906de0864526430386063e6449e8a1b04320dba150c8c312960dbc10c8a288123026c2a0855d0d961874360865d0b9600242ad81fb01221374150811d1a9a31043308f6d0142094c1348a291436106c1bb40918136024479e46db9cba2362181c8c31f3222d2048c55b03f60024181809b0a821574364861b0d8215dc106809118050c0e31c82079dfe311a048c5410aba1b04346855b03f60244181409b8a8200242ad81fb013649a42ad8d47040d0dae26a8b9102c649c46244207954e3e3c103435585420daa04dc0090ab6026c6a38aa6813700242ad81fb0136136400485410aba1b0432e855b03f6081c2ba84cf14ea01d41aa8a830f2a0dc436d825323262a823cac35715310d5605782772121081e2ae86c10d1a02445418ebf081e2a6204dc5410aba1b0434685770af202445418f9918522e2c53a913114c9024670b90d68013081c2b186cb0c3a0024048809b0ab607ec1aa87ab0f2a06b41b791e704511e56004809101361e5410347ab89aa158c36087ab109a1334432825110d50d562b186cb0c3a23cc1aa8795035a2fac8f387d08f2b1eac67b8c3c86ab1eac3ca42078012024404d87c31e46218447484cd24e626442ad81fb17d6264c7de84d504a248c204dc0910012156c0fd809b06aa156c1038d4711e5081e2ad8d4706d6081c1098beb1f5a3ef2103c8f108be3d9c086923311ce07447de8cf7037614ec10343558ab6213410984cd1f7a351c1b58867081e21a204dc09100122184474855b17d6351c4c940918ab607ec1aa809b01211e567de87950826)) (q (ReplayFast.packedGroup 6 0x247a584cb4909c62d1a0f3c5110dbd039e0c880e70b11061e0f381869607151c2c991890dc92ae68af82231ec627ca495ce2b1572134c4954b0196022c0c5a24805900a2cdc20988248f8307d43e04977a196086c10e89769607095412c8b1c9603095c12c8afe958749249324abba48a378a55bc5990ae52aae7018cd3055a3802550c4191611272e4e58cd294f314dc7a74a6f99a60aa47004a51970610cc5b14a2f879648a24fece231bed27e65a383c5170127a61df83d11601279629589df806200bc0eb49dda46e045408d923493b73dc46a948b1a36622c43f34951890a12da24ec2a91b210ac624e8951028a33241588cc4893b12744ed82b5056e374a4edccbf056232ea24ec49d198116861ae85a092eb14dc4ba49cf822224c24e5ce03056637f24a5c9cb12960aa41598dfe939737ec66682ad1bf1272662d8d3b055234f24e3c335065633824dcc2b3055a37424dacc5919110a0e0098282840f2edc10349b189aa121a1c3c99d04fa193c0578d9523fa0e1a4cec429085609f24cbc0af04f9264626a8469090d262610b8ebe92eb04446bc443b883e10ea4a5cccf054a334240ec81d1295251e4a38ca6908f323c423897492ff1214838497599263242411c48b15750a36411828c907b0f4c41e480da1ee2032411cff7104525c66d480bf1a951fe669c87f892c732b41538caa92a3254465782b51b6d254615b82b11955252e6f88d151995251e6d182ad1b4d250666e8e4119c924e649c8c4d194a05146c249399b3a46d46bd491d807a0a0a24ecdd51bb10b1614f849d058923ce24288f291cf239c65848f3a0de0a0a478c211203523a6009800f0165239e6dc82a91b75127624e819e91b33fc41208119050521ae6508ca3054a327a432cc7b19020a9463e486199760a9465e484785660aa46b0483f807a00fc0ec483d877a232a416c2e1047a0a9416547ff96be10dc5b840ad815a1ffc6338cc890470f3c1de8b5a903b207466482ab198d20761578d06902f00bc01881d89027075c2988388901b390c0e947f98ff237b2402c41d081e20e23ffcc53054a33123fccccb055237c23fbcc41023a3b040ec45d38ba603223f6c3d315851f9617a86868fbb105c208841f106115062bc8541248e20321c8c46309c63e6c1c8848c8fa30efc58147cf8f9e107c20887b68f9f1ecc20989348f971f2c20f84110fbd1f2e50a84130fb10fb61f68a6d08261faa3e3c901081e23f23e1c7a1081e1e7a3e0c7ed082629ea25ec68d1db630b480f84bc8f7b2f1c5988413103d1eae209841110251e5641e841316cd1dc63d1841311991d6e3b88e7521cd1d461e883cb14f90f361e690291d0a38e236dc7c112e11b66346865d08e6145c1ba46cd87863fba344cbe5014247420fac41d03e9198622f8bc324ba31aa2a0c4cb1d910fe62658a7087eb095c8d043ed883e10443f8436b9de2464a19bc5750d990c0e2658a18838714bc0e181c1090e09a413c801685b7469c344908084a3132c47d4207987e471c13d90e283eb103c3f841559d5614a43624129a07a0b6a055d08d14f1026e08a9154811b117c2398feb09f100868d48cb3022a0f92004c009004202341df83d307960f444e789a91386277c32c8421064e0e7c4da8d3104a627a47ab89e4811b008400483cb011a026c54182511045026e046809b00120f441e980210a8202ac2af86cb0c3a04a40aa867b101105561938253084215042af86cb0c3a19641cf8d31102e211c7ab867b108504a62a0855f0d96187433d883e815700845328aa10cb20e7c210832714ea2aac69882530155023600483cb00420234541821d0db2008400483cb011a2a0c04d83d1167a0eac2ad821303ea252a055cf57154d026e00483cb077e00842a0855b151e2cac2af86cb0c3a026c33d882c81370eac0944099842a3422010c02100120f4c1e580990136262c81880ab099212c44df40ab8f9208548c58ebe8137026400483d107a60efc01083ab0156055410390f10606108469887c5172a266c10a809a860743c43e789a30f8e26c410a84cb0605081e1e983bf0962267a0aac98d130e26442108d308157026400483d107a60efc01083ab0156081c0aa832704a60cdc85689a4866f0c9c12985350cb214ec2af8bc30d821f4489089b282ab276c3e789a302aa132410a840b06073cec29e902d13b9081e1df87cb040e104c4e34207842a272c2648ebe815726344c3899113260c9c32c839f04a626248708b8d131d026600483cb07a60efc01083ab0ab6026404689b9228640c410380ab0606133426588ed135a0d3c3fb43039d7e0c0c25389c086073c8435f8e3d0d823b6c2718f7b1f36056c1fa8f548157084c05588ec840f00842ad80091372450c29d83ab137e07d44768f9710cd05564ed89c9134613241cf8ed1186e277204cc98d130e262c8c1853b04a609c45e189928043008404c854100120f2c0aa855f0d7e38f410383030a82157c365861d182d0c0e8508f3109c6129c4a442198ab612c456042078012150404c80210796055484c88fd144a3e5c43c415580120f2c01080990a82157c36085cb245d02d61d58cb6811b00241d5855b0251008604c854100120eac2ad83bf07a60f44010808d213202d4210815521e234c4913875b222e1ff479d41558012023484c904d0962008205ac3ab145e) (ReplayFast.packedGroup 6 0x94c85647cb86ba0854106925b0a763c845e186c910f2186c3f083d1175a45222d6c5ad0f96172400482ff037e075c058835d0ab21f544bc925b07a2158c360868d185a094c76885870b02442451cc1091237458c30947cb85fe17241938253215a496a2e4c2ff23ae1ce22d6c0ed0012156403b85ad07aa45e22d6c2ff0af215dc1fa904b1eb61ce21f6c4370b590dd612d837485ff0bfc75f83ed0f96464217fc4c905fe29d48ca8a1a8b8317242e047fd822205f217fcac70822107c2678f210d821a34926891b0f96427c17f8edd0ffa12ac41a499180ce306248dd0ad249921e6129825703d21f5a43bc41f0a21204612b8ac88db3028436c47f78fba204204dc00d01351eae20687aa8fdb04748b2460f86be183a3f2d04123e91e961088eb08e9f15147974675882647ea336ccb71861110e2a284428b5b0d6433a454187a23132290c0a301bd14462888f3a878f096c23d436b850e0e82190c41115e50c561458d26853b359c35e427b941e299472b8adc84d30d74891425187a62aca113ca391c5a288a04ecab9240a0a2c4c040778ab6351c2ad809d037e01dc297913b04621fda04ec07703ae156c13d82750962437c00480b3013a094403b81d721be09ec13a8009016638a470884a5027212c40178227227614840fb42279e421b0432e809d001202842ad8253062a09a42f28eeb22460ddc597822684f701dc0eb84dd053a44a44c884b1005e384c13d80ec853b458c708427b98de1b1213ccff9032509a66378e4a84a30eac8918ac080ef01dc2ad8d4680ef12942588076844f1d3c2b186c70bb214ec85c90ab1452287c5018f01144d01de3ea825100ee357485084cd0fda3afa03bc55b00ee26c4233825104d2089c3f283f31ce1089e2b186cb0c3a156c03b82691362119c113825107de0a7443b802f06d609e44a7804f19dd09e629d87d50b5a3afc9018279099a138c47c8d29121909e65078c2714c909a612887d50ab6158c360865d0a7615041e392272026095486980a117ca24d42668b0e80ef0c8400482510ab609ec134827910ee02cc04e912300ee0fca1e3cc53202638b449a84cb12b90c862ad803304a20fbc56082e904f60ae672580ec84f7156c71390d280ef108c13c84d5069a01dc17a8320844f12c412887d5044e357485084cd0f863afa113c25104f61f544d884670ac61b0426a822705721f0c7de42b98a6a32bc43b8afd084645b464442278a761f549068227179909ee128827b05720eac7a090ec85731f0c3ea853b179a094c65785750ac61b0432e87d50a6a21e410d8ac31c5a234c4688bc910b109ee3ea920d1d7e489c80983c7044d094600481bf04a2075c05880a90e2226c2128c00904e209d40df855b04a2155c2328e13003232ea128c7d504e209d479086cb0c3a1e94128827b07a6489a128c7a51e421b2c30e87d504ea094413dc66d1d7d09463d2800904e209ec1298275037e094415c891b184a1c4248dcc350bab384c00c42b99e421b1c2ea916d05711e9679086cb0c3a1afc71e87d504ea1e9475f8caf184e09423d2c7a52456138c3e58bc4844f1f546578227187919b61f687cb0cd90ae65f484d31226246c15c890c97d329cc53582b914ad21de2ad90d28f972fa43e54227844e134c43b821b111132ee13f90d285730a2c15c487990f221d443d83c71c591f3e2188bb48cdb0dbc3e74251a3a619b41284cb38772386a4e8ce151b0d20be4178a3715a22742657c851099a2252656c24301fd253e2798c5e864b253c6bf42d19dbe12dc1688324918f231c46583b911b532963d488b700ce2172651c215222105e6109817920c20dba561cac3187a222a07fc0ff0d1d00ee01d900e98b702bc1b0827304ca22be04d801683ff19c476d85a303fe403203dc03700f5130662d88ae83ff07fc2604611841a1842650cf691f552dbe7858b6e993f083410a87969927324c41c84111031324e20f8413162132461e8920e840308040e48938991f044453c4c89909e21f444191ef0f2d1fde0fd87f698fb04ec76290f290530f44414410184b6040263ad00303a204544064829877e20a2633ca3b1d062a524a7c3d1077e253a463c3d1077e231a62dc40d082e22b23e1c7c30826107445d4c59819643d2629d01309a613347168b0e989b0efc5ac4c41967e096c58b4c15909610645c149b9982a1fec10889fe90c3375c4dc8860971f104c5c74b5583523d62580cb0116a9190e29b8642987f0f5c1ae924107112cf659e8b86986f08347594c17929a2bfc033882488f311e45dc845d1711305610a820d0fcd300e0e5827e97e33cd41d14afd9da63fca2a0c535179a157457e8ebd0d821b0c2a04be984360fb23d9c4d10f652b4e2ad83d315a52e2e05480b1002e090c5c549438b8a167a3dacfb1081e106c58645118a2229e2247c45d091d0c7e3da841d0826250a094c129063d1ed63da840f0f6d2f6686a8b67081e2cea5ebc4cf0af52f2e88e8cf29617192c5854bc7899e13444874bc18a6e44125dbc4d706962e661369020972f08342d1857b0c4a18647b6480f80ea098c4074b1b87022e52589cb1b16252e56474891c8d0b0eac342828c971702c480c4a6f972a2e2c5374b959bf233341578dfc846309ec1184b8d88a62aea5c5c2b5054e333a59eca4f02a625aa58dc20f042627fa589c90b041a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86c5024a3989522b5c79086cb0c3a28146138a5a90bf132c7bd463794ce14be10d8a1089ef221c727879a89e3225c10d8884893712c426a80310d36121a197c04700c60cbc782438d8b0645421afc4b5005d0c8e1098fb283ab07e40ea42998012155c0534039807e00e43094267885240241c640a7815e029c214855b21a600ec2ad80af0012434c08681bf014e045467490031c6a094c83f83ab0baa14cc22d8298826b13c474440a7826a14b4293852f10be029c8e88266853318dc2b1426788e219343694135826a0a641338018853304d427b800884cf217c13384ab0936015407cc2eb01f20692133ce7b08e2128c00184f505ea307c13391e31b7d04d629485310532002412680d709ae3f4471a813506ba14a472d84f123390a661af835d0a6214a426b834b05320bd41918e35001213cc0e249cb96ea276409588d48403272c1008f64932f0e342d083f08bcf132429b91991ea21674129810d0bce1a7203ec07d177924ae29c8f8a860f09c4858417f8a6e134c34685fd0b46303c183817e91ff08342ce482381962fe2347c11110e113fe1a6859b0846135c47f850883170f8489e4123806e062c09143eb8c3a309c43a43e5896a0412155cccf055633420bcc1ad02f105a622584fe820b07ec25481050a56277c00c82dd034a02741a2410583f6165c08281cf07ca411c0b4918d06fb10a401d416983f615c408281fb07ca411c65f827d039200c41be8cbf240a04140fd83e5208e09f40e480311d8a15a489f8169164a32ec6fe8cd31b6638040a28dcf00f6141427a8d251c063824182882287cb07ec2b88105039207ec65f83e51906456c859864f0ad20d1a1f2c105039e0f946ed80ec87cb04140e780310d1e48141b3410583f6165c08283e5208e36fc057918d085240221f2c0ed07ca0414210850087cb07ec2cb810508420f8c22c4105820a07ec65f83e5208e016c13e899707d60d444954997997e0f940fd904704fa016c0828571084a1404495c29f18bd0f9602d80ed03f615c41f28105197e392c13e868f853e33021f2c0ed03f615c40fd8105197e2e54725802f03960df666e8379a23e1402082c10500b648140fd857106cf265c69b410586f207ec2cb8105174232fc0178367208e267431c8b2507d62b3c09e8ced15610d9e1bc81cb03f632fc2b48e2911d20d9c347437983f6165c0828ba108520de41c1837d07c90de60fd83790ae2204a1bcc10503f6165c5d08429244a1364058910906f215a451c4105997e07ec082892b208e15c41c3492b820a32fc4958c83857209f2495c92b03f615c41f249979906030405e8c8c87cb0f94076492b820a32fc0fd892b208e265a495c105039632fc0fd8b1b172a0e0c8ad864f0ad22e2a082c1fb0ae204120b4c597217a10940b44105820a36fc02d81fb208e32fc558892b164a04f40dc89389563226c431889d0c7602dc1d98d5e9257041421281fb217a165c0b4c4fb08b104160fd8569197e33cc40981d7020a03b40eb85311a9e392c495805b156206e403e8cf5218605a44294cf5a22e06e467a893912460ecc4924cf383f6153465f8cf301da38a409d8d4f005e392c558892b1a0e1e6c43191a5110d341e4958ab11a9e445c67ac1b91272408c8574cf38b2e03b42108501237133a6214836099c31664726428380160a0a597cb2f1121337662f8569227d0e2671a8388998329bc114898112ee2ae414580a3079234fa65fc4af03f532f65d4811d0a5e44ea65dc863110e21d48d5889c956f154c55b40f5808a03d241ec8c5112e2214471885d217e239218ac8a911c6232c652883d062932be0d68d78991f047433e4c89a24a1e44527419d8aa6272207ac0f5033a33d24a0cce912820ab41598e0e88d313742348117090d31365d68e9b17c907ce2ac81f297d3071c5f44c018aa6313225fd1e9097d2eee7458be49747225c10a87a8918f236c44b8c011746231c4658bbb1109314e29b8fa48613086c2188ac301960c22600c8db08321ea21d3cc631802094c16e83a6989b166476b4c3d987a22f420788cc987b10348364c319f321a048144ba38a8615144644b2f9116096444349c9837e07c24dac9c913692a868a08ba2904f2e0420b8b1e820314dc20d8100902336346c782ad10d51fde2388afb04b62042084c1092211100e1ac84028fbb032c50847ab8fba1eaa1dbc419081a0edc41347ab8fee1eac55043af875e2cba318c63104bd2fa61b2809e8d2f029434b4a6984b2095c5344bd58a562e425e6d03921d12f262818c9896ab37a48674b2f94f6103453e4b0f885602bc90e4afd84da4712169c2cd05a6318a579c3d10796288a563c4d1191d2b0e0658bd4956707ec63a497986923b8247fc4e109791f2e7c1831e8ee31dc420c8fce8f6f1edc20684130f711ede4ab84190f6d172603b82ff0b5a29c440a8215232a28622d6c5c900ee0bfc90c85ac8b9300240df85c905fe01dc2bb84c70aea132c7bb88431e42075c36086cb0142177430e91e716aa037a357c7bb1d7d172617f8077245a2a9c26585ada4963afa17fc2ff24b20bfc00481bf03ae172405887cb0b5a1f5447f8e3b0d823b6c92d84d92212054435782df22911f2e17f8009037e075c2e480b10b5a15dc3ea88ff1c761b0476d925b08be1364884815109860b7c8a545ad85fe16b43e585c890f3) (ReplayFast.packedGroup 6 0x1a9c48e8e7705360e6c2329160804b342c6b48dab1b46064c19d89471a960e540ab8da5000e36846538971017634bc1c08d9f004a306c02881a101c613ba0d0c8e905e9064e003869b1b41055e17e815680a3163c6d64025800e368434d8ca712e2352c02880d5000e368434d8ca7017634bc1c08d0b194e006c19d82cd0342368c4a38329032609f417b80248343329c0208d9900ba3f6c3228dad1aee310c84941939b32342c24284811aee310c0c991ea80a3001c6d0869b194e0144166897080a3001c6d0869b194e25c40038da10d36329c0288c43090a2c6c1a08d2e80a336ac19580071b421a6c65380411b32342c044805d067601444a38fdb1b5a066c076843d1c1a321409981671aee0bdc4bf4051803601442d985bf034201ae21e80ec804b02242dd806a800f001c15182b300b6329a003cd0b05b2001c1d7830501120d0c2df8d9f194e010402e813f034e13d46d6400785b2329c6858d99000e18d416c8ca71b32342c1308007860a16dc003802502ce05ac07ec0fd1aed09866cc8ca700820c14013805d1e0616c480a8c43028e0d0469782611b46010460d8971058e0cb46d691852256092c0e68d4884c308cc194828f04be195c130854908ba366c34c832d091d0d0605d8d4a85b3342c02d82d9059236a41a08da2875f0cac6d5439d890a310a178c2c7073a0e6c24a40fd81fa365a16dc2f1075e11fc61e84a9095e11645ec82db1ab212ee7ce8ece89330d2c34b42f185e211fe7ff8579075e465422c4479979246fa234c4690966402a178cce305e2116678a924e85e3102c5d783af04360b460d284b500b5079e0fc8053009506460c881e7022e05920f3c1910a56149c28f852908fe1a6c0018c6e8323149c76a817109ba04740c88761225a00620b8c4af0e9504d621480af06c103de52988e303ce05c442480f712da044409a40f7955a03dc13ac625184d03de0b8884904ea2e141688537155a08342d180f71702209c20a82f1168d0b462648b8884eb05c46a3884882e309d416886250bfa05c458f88e3155a08340d684d300ce05ec0a98b8885a3309c556417182e209d622c896c82e3079c08688e3155a08346ac81110c4a2e142e58275168e43140b884990411079e4718aad03ce0b444248459955a03dc5c0820d0436309c3128b750862032c8cb42d185a203dc6a38b8105a22e1422c84cf163e0bc45a391d1014212ea22ccb8505a22e045568b8908b22d1c0578ce904a611e4687869488b32e14556820d082a3d42178cb0f096d0b464718aad03cf25b46ac81ad0c4a17f46e08b88826b351c5c240f7a1d604d407b82d109ea06ca09ac13510920bc45a3841d03cd0bc62cd84d908420b4428a41e789622e141b48537155a04d4424821501ee13841688b1f1d42133c0f38bdc85a32dd409a88490b3639344118a52826b351c21280f709b204d400c81a505a20bc207bc59b09b203dc284834f069a06ce25b816321a2458c3518cbc81ef294c556821b0b36136407b8849084a2e445ea90df034a371c28a880f00ad03de5298aad03522dd42cd816701ee032c58f834d084611647268649036514566be858881ef2f3c3118e3d0c4a19c42e5821b041a032c1048b2d0a1e146c28a80f7221a311472481588a5f1b5c6fa44bb96ea27e4626442f885e1034605449981962dd20bcc21b02f1100e1dc840288ff121c2bf853286c7002486442b1843a218a0c1c4e10b3611640c182ab056212a475b9205084a44641b18a5d110e1fa453189ed130e032c5588bdb21750d8e2128363100e446c3eb4363842a0d8c902822c86c7188c71e8f31134e48145e242b18306307c155859b08b22b7c8dc8acd14ce109440580a3142214bc3d242ab895613aa100cf4900b63be425a90d28307166c8dc8f410546060c02d82a304fa0d8c24c41838546307c2cd8459084a161c8dc8f410306016c25782a304023f6c1558e2703ad0aae0df90c915561f7415542018546121c4a784670ca5060e1518c1f0b361164212840b0b0246e47a08031023a04845fc88b111e613d40c1847f094a253c89584bb180e072410082b11079301e151894f0ca6004c0fd8425180d307e2cd8459084a16048dc8f410ab6172460f8f410b36116421284f50b0e320c7b9840b0faa32347bb8ebe991b14d42588f21244e3ce2641c59b08b210947a08ee70b91307e1518031093211fc242894f225612ec0044499854609f425b8499129d2fe61b18be3890a09f21b1c94f2256194c2a8836307452c9620c84488fbb0adc1578dfe85d712c41f840f9801e015c1758019001e004c00a8e7b1d1e20b427980f885d7002400780570936180425487dd1352269c2718f5d05d51f760078057002a04ec10187dd044606923eec97310ea04ac506449b895e2b7c0b1880b0fba149c24d81b295af10dc4004ad588621c9a52dc5f917c528e62a381e321823aa2502c3c51899267e6898d50924b07e4600489d823a01da400c89d14722494400819d096d22764008a5b113a28e44cf8ad4924b200452d889d14722b544928c8f133f31f44cf812b043a367a492c925140a296c44e8a3915aa0dbc31384af0d862c92400ca5b14723e4c44e810503f22b5c2af86cb0c3a2fe403b811d124a06b48f3816310012fe651c810503f212da5dec1f902092c961278ad69563088c7cf4a0594b6)) (q (ReplayFast.packedGroup 6 0x264851879b110e02641ee880118220fac332427f84fe0b5411a84c9114d0b56257809884ff043413f80ec858f12bc11a427f813209fc140c4a9114909fe0228235110e1cbc1f58694813322a413f8899110e229c265828101321e6a140c8a711520a040868f210d821a34635816304690a0613f88a7115201dc11a853b1786094c6df863a84ff22a413f88a1058e1e6c16a8f210d82011411a82810826227a16ac2c70f3622a429a8f210d82227411a8875113e229c26491b6858f22a41638171046a01d429d827f1142464c1298bc3114d0b1e44388a910a6084c8ca887484ff10f445488a107a245a4364861b175a227a11dc4c90cc108d65058a610436083411a919115d908d62548a61043609844d288a315d23a0c2d586eb178a138c5754227a16e27820eac65d0d1105562658bde824309b41a489791de20e32045c08b01d900a601489f680b3085c163403398fa0552014c02900b22922014c0090052290c2588032805321f402c8a491e421b2c30e86c90ba21b0432e81bf006600a408681111206075c05081210fc20bfc8f3814701922bcc32c8c90824300cc928814b05b62bcc8eb812106ed00a602c8a491e4200a4360412184a63e5450b4059896a00ce43e81d51492016471f8121148a14f42ae86cb0c3a00cc03b811d13ee2fdc4814121894a00ca08ccd330ae2350a02cc1d51492282443e80590232291429e855d0d8e17c4019889d00ee27dc481810d035a3f2a08cc22703aa292443e8059006601dc08685630d8e17c444e81bf024204644fb89031c6a06b43b48001029d089e0ea823a80b3016452481d5895e00ca02cc3d3141100ce02c803304690166504887d009e290c52483d30ac61b0436480590ba207541298257142e2d5405080c883ab292429d8bc3148d01661e9865d1486052c12c8226806707e40198f6f01d900ce0fc8a0910fa290c0a58259009e0f2416a8033198a016401781d4806707e42a981bf0066012c13f42d583f2154c0df8ded189209fe41f8650846b21f44be8009149227dc11a84a9148908ee0048a48846b04cc52340298d1a31ac5234023804600a463d41b7846a23d20d9c45f0c85060e17b85ac830309b492880af01a638847324179869239b476f812882db12bc6a3413389c60a4c3738f3080ff150c27182d4808b13542cd807f095e12c402284230b12058c0c8827e808b135403f859b008a113c22681830a1204740dc412d82a605e203dc4cd1d7d011626a81b3008a12942cd84d509d61422022c07f096200c424284a509aa166c21e818109ea16f403d8ba702da08f4170823b036e080c182812d00c20224022813280ff12bc03f42d99bc6377c1578cc285ab118c26584bf091907b62a18c4483bf119c243407f80fe13542cd90d31a8e077c0dc81ed089a03bc0c8851483db13542cd8f41237237cc48d41df89aa06ce2cd834d089e145203fc4b102c6166c26a82d50a12114c1a6807705ae12c425284d5036622c40ef81fb037e01fc6f98d55027220f449c81f70ab22b0203fd1f900fd077e03b82d9037e077c0f68b9f090e04e403f900a85b343245c642d5894a13aa163c41f09a6163214ec93319850a4649e84e312750a2e485821b123d09fe1a684851e1a418a138cf9b0dce304a11ac68f13cd07ae8238fed04f90556095800680ff12940aa82350cfa45fc73581bf040e30940588711136209c41c180330702425c174827f03d601fc26e85890b36140c49c88c680ff0ba403f83151f4e24e211ac23504c307e40ce423582aa08d40e78119024238d424283890ef60baa11ac4d5096200c402586c507e227f20aac3ab09aa12bc258828d02aa12bc258828d084200bc11a81cf0096472a11ac4af075612c41468421005e1354252829d01ee0a7c8e58e1309360b2c16a828b1db1069e2118bb0834329bc6778c87055238742c78e1e829706240a581bf03f2074408681a682d731f4003414b831212a411a8b39034225140b5810d029508d62578188834f069c2548188834f062425a814b14fa22f45628031009e0624511821b03f2330a0a5c9bd1d8a372c0d08945023a046c0d388bd1672001c0c48ac500aa013c2b8814b1961069e25a8189967e062453e41a194fa068459f82131e421b2c30e9053045d068645e821305b612bc2548b391676064e22e8ac682d729f40b58b3f0313288c0b9c20d232905ae8bf8a7d137a136429b82db21b22e5c5114157842606b410e8c4482970eac45e9001158a12a42cb8b3b1d6e11744de812b0a96052c2f685eb0d1a171423b82a702dd04c621184250b9103f65a480a3109503961e2897680f30c741a88b9100f1014622885890b2e0fa2013c59717a1009625b85050739006e32b8027060a18c2003c051194e25c40038da708a603b406a80251a160144653801b010a010402e80071b4e13cc2828dad1b32066c07280690b6a0a446d540e582ce05ac0b980fc8117265c1f94051800e0b5c6d34025804a03940038da718361402012cedf194e01040038da70632368460d8d691b56367c6a5805f017634bc0c48ff91b320bdc188808b0332369411a833102621e3a003c025000e3b7c6a580071836329c4b880bb08aa34bc7fc8e4d1de10096076800701c234bc0128341194d009676f8007800e36846a58193194e25c405d8d2f007a0e04012823f057e) (ReplayFast.packedGroup 6 0x6048f842c1849e060c14bc42902ce156c057803b21a509ce0c1824f02ce156c0fd83548307134429d81670faa3cec7e68f210d7e38f40c182730f461e5c8b6843f18c109ce79086cb0c3a35647f1424f849e084c3a8824f041e084c4398273049e158c360868d02ce3b3c255890684e70b6c268855b04e62e4c792427385b613442b186c1026e093c109827317d627b436082db09a230a45414273813230a4445424f8a760b6c2688f3a830713440c18111042e3afc06a87708307035410b84d10a223c84365861d0ee22fdc7e6417f8306043412784cf052e05fc10b887682ff0a5c0c1810d049e09cc3d187f3042606b4790817f0d8109ce0c1810d099e105c1394297849e133c14b87b90a76105c3ea8f3a852f133c0c1810d083e09ce3ea8510849f09cc4b08919079a08d41278c271209093e31386c3049e12ac4b3427389a60bdc41d86ae84d3135c78f4265808a0f547a081f383e600341668fc30322006492b41f397ea0646076806f86ba02bc21480e900ea003421c800b03f606440378cd71b02074a0c8c42920a200340b14109a44a0034627915681ff2dec5da8842801b0034005811501fe09947219095187d003607f827304ca438c006800b01fe0f5c1ae82c1074a15440fd40ff8c663b42006c3d7016249ac0e8400b837e0644005800d0cb203fc13290ef001606fc0c8800d01fe15641ae83d701a232b207fc3d70ab20d747688581073e32e407f400d8322003413484b6801b06fc2ac81f7001a06fc24b8c34801b00342ac8fc8801b0a5c6e3400b864a486c19281f307ae19640df835d001a0e1474382650baa002c32c8191037e15641ae8c3509b20422006c32503e619642ac835d0b0e160400641f387ae19640c881bf0ab20d7483381f31e8646b483f85870b0209cc0e391f7021101be03790da864b06fc0eb81bf064a30d419b819104d2390c23684b6866f06fc1928c35032209a423584b6864b15641ae8e810751002e1ae800b0eb50036006891a859b04d41664321902221ac159849c859b0c9c0764191837e2ea40df819123e630d20c8c0190322137408e8e0684d30f64134410988de03fc006c00d021107ce1328f42838f2fa4005c00b0ab2071c1609016838f0b340054011912e1ea465188da8017004c00580a91239002e005805506ca071c2ac801103e6012c2c585b88023002c008855917e207e402285e4862b2cdc1e28b6a8623454c28b8314851b0d741d1426f890a2eca128c33115c60f1456442198a02317a0bcc05b05d105c61018f0900ad047e70c8e25091636f208bc8e712c60ad41578db4816b28c410d8a8a81232d7c6448b70811b02341d5855b0122045c08f80b520fa32dc44e8829064a13344c440b5816a024208fc11f0121045e0488117023f150405ac3d31f0602d208bc4c901220eac08b8ff7023e3c84360868d0549047e08b84c9011a3afc41482111921045e04890ad07563e0c7a080b504ae0942048c08d1ab6086459384c91d7e156c852820d24bd023608f8091011a10440b883ab022e0efc5828879238902d61df8800812305c41d58091022e02d482d8cb715a502d60b883ab022e32dc04684110fa1023605a83ab022e14ec2af86c10d1a1afc0b8840b0a6a05e40468c6b03761b520bcc3bf16a102d60b88117016a0efc5a64171a14e104451781710122102c1d5855b164e2b0426d826f094e05e20b8cd5b02e20db48564171823e0efc1908b22823f3dfc048411781220eac08b855b1e820cda08bc3bf01220f4c7c18800812302447fb82db022e0eac1df8b4b08222bf44f441178ab610346f74091822e0edc04883bb15b231947f084e3023d045e21f81171fc2024429d83bb0abe2b3c36386bf0bb238f4188811f89561e5208bc39d05b60eac2ad817113f601dc08b811f179a0a320b8c17116d20b6c2ba83ab08be39e40868d9482e30e7421f82db08160eac0b8807509be183c1df8ae11fe621e45ac439d975610fc1ce80290b960efc5a58b5907ee370c544439da0ea255a1cdcad715bd0e566368cc8872304740e8438d819618421c4c1f9096a0f64082438383f212d41ee810487030ed433942438aa2072c1218ea522b63f02043c6a1011e021c6404377899e1a3420d825b0db23c1a1bac4bb06dd0d0e08e917e86831334096433b886229ea198c3cf0792052a196c59907c60cac81786bd084215cc5de8c0308fa455a195c52306ba2ef42b9431d896a0f8c33691dc854b494492191c5015e0724899402187c200820e1c4db0385055e2a3815680370a9400d43198146281218ac41b06e9008e2148c5a803b0074011408d89920232188c54307210bfe0b88ab485fb1a1480042d5807e23ca140c03f11b109fe2d3851b1e4d08961e2915304b63bb204cc8870132086c43a4099850209fc04c8875044a40ec15882ea844b221c10682d5046a0a0444c8225021a226c34988a685d7165c21c918d020a0d52158c0f921dd0a0604c822504fe411c01881a4844b221c13f809922fe0ac411290471e5a00bc0d2422585aa08d444c84cf114e0264443917f0562089476e828084ff0bac431827f22fe0262175c2eb114213dc218889e85d7221c3cd821505fa200417588630562296c0de887485d70bac44d892501310bf6175889b0132166449342eb8f36221c051889f05d6218c367887485d7))) (q (q (ReplayFast.packedGroup 6 0xc433e40a9808a12da052c0a9095e0292069d06503ad02a613084b6807b07bc0fc803d096e0296022803f82c603b201ec0d3007e02a405281bf0da600f42ab81f1094a3a920f8c1bf0a5207c2054c03d037e12945ca80a906f607c6872875a81a7399c01fc1ef03f200fc2ab8950807f00fc0df848501a60a0c32882810031034e24281ef039e06fc069811502f607c404f8ff081a700fc0df80d303ed07c60f78485039e06fc08a81f1216600641a341f1837e05ec3f241ef837e07bc2ab81f083df06fc0f8855312a237aa009c1ef0026092c00781bf002a091c00c8d1f04921d6c14f41ef853606fc24f910283d716641f1832b0d7906168ac872f030a095c586418597721cbc5b941839fce2a6a0bdd0031c6905de43688c911ae02dc2d384330a360e620b0c2f1058905260228ca082130f6c7a040dd8426064a03fc1d5074e1a0436e4063895603da030c5cd1ca5017e266907a80bb094c09a402d80c600b403f802d1756017402f80610b960822031c02d00ba018c79086c10bba1e2c02287850dc205b43804063805a1a9401680dd0416017c0318061021212943af8f2109961b0426186710a2e391c3bc4109805a037410584a517562fcc26b805f00c619c43bc86ad080a1d9c362878081bb018c03084c480bb0174022874d005a1d4c03fcf210d722e9202ec749005a017c0318f210d8219c4139402d80be018c02e8109005a037438d821700fe1d2420c82c080ff01fc06e870702121c6c0168045029212a43a6820b030640d4767414981ba042438d807f09a20a2206ec149021200b410a805f00ba037438b867b0c4a177406d84130e45037601681090292085403f805f00ba07e40b0872518022adc604871f07561c8420e80dc82c304240a4802d00be018c37085db1d221014391414982c200b410a805f00ba052406d84130e1505262f0862b02c20524382867b00590586016821500be017403081ad02c205ec2ba80db0bc218ac5fb4161832e18a45fb4149829204348bf807e829301fc2a9802d042a017403081f9037e12bc254820b0292134422e903708e9052602e80610e1e06b40bb85ff0bde07bc0a4402d805a1bb437981090dde01fc02e84af09521bf4105845d211104260c2807f00be018c0b081090eee104c0f5814b0422176c74884091dc61dbc2a883d9074508460c2810902c21ddc20986b50e9107ae3bb8749042a017c031805d06ae19d2084c16100be018c02e82110d561aa42f186190c0a07ac20986ad08121acc03f859917e61d0c084874483d7017c03081ea842301fc2cc8211050e017c031877d0d5a10243b589270ee50a1e0318061050d084603f806300c218140228211050f1314143421197e61d4c3be878b042a104c29b85a5099e392c3b14161805a061437d816100fe166401686f917e6017c03186ad08121bd437b8109884204220c2c02d00be018c0c286f9080a058633c861902c106160c28211042a1cc20c2c41900be018c02e818505831d1c3378404830b1b840c285da851312bc3a6424f8a6e2f5a104c2090e750586016805f00c21bc410486f280ff1d54016870302c21e1c37085db1d2201fc3bf41618efe166c3aa802d0e06085402f805d082619bc01687030826017c03186ad080e1db41ac89270ee900b6016806300be093c2fd8e910efe0a24016877f049e17ec748806300be1ab43b68bbf02c1093e016824f0e5205843aa805d008a1e3460c8714849f00b439f824f0c2e18143bf8161005a017c03186ad0eda0994144c4090ee9093e3aa805f00c208220b0c02d0efe00b43c381610e52017c03184050862100c33887750d0201bc62e876c82c300b43c3875500be018c3bf8715035a10143c49042805b00b412781f902c2017c0318d6e849f0584127805f00c60a24160872b043a35c2160c24f02c20a2402f8063043635c2144c05f00c61c6c39887490e5a083c78d86170c0a09ce202874682c3093c0b08597049e09ca143c4a9041509ce7c68bf3219a0c5c177424f849e340c0018f8d049f2fcc2cb918d05b601d412781850cb619fc139875d0e8e1cdc3b2820d0a72167c26784af0ef109ce2cb805f00c6101421886050dd209cc3988743213a0d5c80e872c84e7017c03184050cf21864218806104123174399424f80be018c03087490eee00a40a58e930411061602f80611e2606140f5c74704121cda0c2ce9100ff017c0318404805b10940168bf3175d00b65f990bd096a135c0f58425005a0f745de803b03b100b60f590bd098e017c030866d051209cc03f802d049e06146b68d6b056a325203fd0bd098e19b41448273084a018402d81b9058212a410c82cd04160a1c384807f0e2509ce240827c849f017c0318d75192e030469641eba17a09cc0f5824f01c20c4c68141eb84e602bc21281ea859b0b34027805d09f62192166c06300ba01841768d1118fe040c0a28d0c8583018c02e8d171a3631e415482ed1a310a2602e80610e821c7404c87590eae084c0d69113125509ce845827300b6017c02e8061051233ec6818cff18e6040c17681b919f2340467e82a9028a0262144d08b1ff109ce77d824f87ce3be47fc805f00ba341463980bf19e1060e02e8061042e1ff20c0c28905cd01c612784d102ce156c0c182731e421b0434682c1085211c405790d3021a03a423d807104a6) (ReplayFast.packedGroup 6 0xfe455340ef814e103c48a40ab814e07d40558370815b104c2d14087808a21c40b688d51746440446d4077886200a2012c11d096212bc01281c3003a07ec1c840258962007425781fb094a04f4043869b096212bc0b184b1008a01dc25784a5010e001c11380ad000e03dc0958025135626dc19e8394815b01dc02284af094a089c438889717463ab421889ca810f12bc1504055815a01545ae84dd023a227407b80ef0fda08ac0438231177a31d2077c0ad00aa2d7408e889d01ee03bc2348139151a0d0c4e6821d1192040c5de881713a1040e02a8b5d015a227425980f681df01545ae80ad023a22740e180f707220d0c1f2405580aa13245b04055951a015413080f702e628ca02ac537151a27342a3821d001203dc02a86e301de2d5c5a78c57041a28ca077ca8d139a087407784b5177a311a02ac00901ee2a344e6821d015a13645ff8f19020620ac31c8bd521be12d402a81a4820727345a7853717fa28ca077c0ad151a18e492b882b10062ca2056c0ad12a62a3413088c9139a44d4312868d12a603bc5ae90fb16c102b607b89531e8e02b2077c953095e03dc02280ad231e2d5a056c8c9151a356451940a78066052c19d80ad150a00cc3a880a7150202b4542803302960b6c2a186b0815b00cc0a5833b014e2a044458261131604ac4f88977037a28e2019c04514fe029c5408033150a02b426c8f210d823b6c077810d026202a41a78a83217213247bd84bd13dd03be0198a851e421b04346804514fe31ac5414033911602b40228a7f014e2a0425a8a59009e00cc1ee855100b600744c5812b01de3b3408681030c420a6c00c8015047e338409d8a691955040e00e923b0882075c48e813d022d03be2648a828067222c25a80a7150209840828033131502b6022891114fe029c540888b1d9e1a2c30380ad003a262c55889f0815b011405684b5150902b653f891109a2029c54091ff111502a600e8008814f12a45428009014b12ac00e408784d6077a028c4b1003900be088810d0a6e23ac4c3802f0a5606ec8638973041a13645d7840b00a2054410286190af613244d440518a8606340d48c4509c626a2017c987022223ac086848903ae00bc8638973034a08342cb8baf027a043408888eb03ae00bc0d291c30816261c29b8e5f099e266c64c8e7c805b481402a89da800b00b40024043805a04fa01fc02d094100f601681b480631f0c18f836f0f8100760df8013003a20040218e3b0d821afc3468e3d0062227411a803d0b3600fc0868c6b04f500fe26c88011c761b242e8808d03ae04c405085890002032201ec05103f2010c018889d096e004c11a801d011a200429f81bf007a1324834810d03ae028401f8fbd0762446414c9206807f00c402881f9008622740098235096e155c16d80a701d900f65328a0f21522b92018c01300a2010c0fc803d006200fc11a403d803a010c0098801008a08d48a3803d121a398c47c403d803a010c046801301322fac088803d14c9010e00e801300a207e45788a6710022844021899f15cd010e4008a671422010c0d4820d0c6e15140228adf073608d41ac85950a6e1b8c72c84ff157d010e5088a6710020e6c306401d802601440fc80a50086029400e810d0026021c11a8c6b0d2a187422f84c900a207e473c8c27142102960098087046a01440fc809914ce2994790853b09921b047cb8bc30d1a3b6c486800b14b20fd452b823b223243143f4401d80a207e4009801d00872bc40b98a0e803b01440fc8087002608d404c84c908be02940d481ad003a284447c8e791e421364005805b031a05040a386c114063bbc40191d7079632c43eb8a0105fe010a00ec01d184d0296009805103f206fc00e91e7179e28443eb86d303ae280c05085df140d007602881f90026021c11a845f0992026431286270d1a3b6c36184731e42094c00e800b159a2c04401869d1015021e25280a480a306fc0e8805101f604e42ab89c880a306fc0ce80511f0e02a2028c0ed033a06fc7c3918080870fc400583f2807b004c04c8f211cf21b2c22f861d17ee24ba018d1d500e224a448688f904362fba00ec9cf14ce2bc449883411421004e01881a10026112c05685008027068405680310b36010c02881f9007a004c018801d039e011425b80ad1c9606840df84ed038a021c2e48dbf07de417c87c4087807a004c0f7805103f200740e784d900620114190894b0516449408884f0803b02b40d08031003a03ba021c44d0b11007610481f103de02b4018803d0026160c2c3804509da140426c84fd038a26d44308123010e07dc0818043108e252c0cc801d1282163c05d820a83ef004c01e8031041201440fc84ed034207dc251852d0ef60ea41f7420b90ca271c66f8ceb196a0c14638420980a200c40fc80a883ef148c2ac877b07dd07c602881f921a507be02881f90715068602881f9071600f40098c5f00620d3401e801318be0de4056c03d00262794165823d015a0a9c17440ad806200f40098453105900c602881f9007a02b401e805103f200c42c082fd02f100c607681ef007a004c0d0803118be0d4421582188343004c01e805103f207bc0f8900100b6253c0d041f1807a36fc07641ef80a207e401e80ad87e20fcc2d080ec80a300f400981ef009602b43fc8eb908a604bc1a88aa109ae02bc071805083df)) (q (ReplayFast.packedGroup 6 0x187410c82db1d7e133c0d58c2700522884051808883571f7c854883081133c84365861d0d92186c36085dd003a0a8c29d8c2701be1cd443d8a21045e3df436680890356001206ccf210d92186c2e886c10cba17740ed8167043208ac16d87f11526029c1e18a93164a32cc05185a901b2037c06285c10d2108ae79086c90c36002c3f88a9319662a1a0c5c7cb0f6d0486090818a844f124c248858f22d508668a4914a80f7083c03d421783ee0822105cd5915290826104820d152908268ca8a948407309c54a41f78a76157c365861d099207dc101820904161fc48548bcf216a20c4108c1a90245082e29d855f0d821a34635810d09921b2c30e8edb015208ec9289033041a2f3c75f81a909fe0b6a104c53b0abe1b043468c6b021a080c5e184c901521724928820b04b60824536420b814e082610690b51d7e138c25587b48407002429d855f0d821a34635810d037e132432e80a90406172492881d7014228541888a20840714ec2af86c10d1a31ac22f8edb040608ec48090331f0a21ea101c7df03ef14ec2af86c10d1a31ac08686cb0c3a02a429a80d50b9207dc2058ebf1ff608544fa41f789ae0d2c25e84e309562a5c6138a3c83eb028c5a241f18f6620520f7c17f24c5077e585864b09a224d20e2c1db0011070e04888448377090c5de40438c7e010a0d3d0c916c906860c6801d00b643240d2863880ff0f1403f418d85a63d0208bc20d193501b603689b90ff63e0c5518fbf022e29dc213826d0cb22a445db8065031a247c1b080a10d7632ca0c6c11714ee1964548806d1f062a8c3fd84b1155214dc268910702631a04659411780da1fec2588aa90a6e225c08b891f022217d40a98aae822f12c45548f83154601b44dc8c530d021fec0068cb3152101b6057806d07c200840c5826680db490c92881c9015e01b408a802302f6027a036c06d01334944057837c80db2a8c90d8a91015e12c45548537161e44f4589891f07562a6c268842e80c300b400e8817009e4324661402f9bc60b6466182b7056a378415e8ddc805b045c254802d022e1664030806d102e012c2c4842118122004098801d005e298c40389a7023a2b22036c01d240a06842968117005a2ef4030855107ba04c40a386d1031a14e404c81a70376073c6019129090e08d4036891b08be15345328abd1012044465741bb834214c44ef8117005a2ef41ee836683430074902805b022e2ef4030802d0aa20f740a386d100da116c29981cb06cd01b608b802f031a01b42548a0c831b00bc08b84a9159101b609881a1022e00bc0c6806d014612a440341a1822e00bc2548ada80db14e41ab81bd0262151c28e84f90bc2188c0368c270fd10636098801d130e1f144d0817181461e920a3c529200a0062098c01d005a018408b8147217904766088c3b0cf500b600e802c80ff10c403f402d823a00bc0c68235005a1324577402d805e269c571818d046a298c0b88131043a14dc08b8ca3100e01bc0578135177a20fc0164131843a14dc2a3802f125a084c268813082e30b6c01789a714c60874571854715b6094456a413198ae2b6a078c53709a20c8a017c0f1003a05c434c809902620a4c01787c5042a261a098c1710c4a007407889a9101219ec532402f822e12bc11a817101321a6400e81311ea20a4c017417181e2446408b84af046a14dc00e81a1026212242d18ec3099226a45328099027a2b74095805b04063ab4670843115c903c600e8061022e05c44d080f1086210dc4d18801172210948d18f91003103c608b81711342070c27184af046a11740dd85770a8603c416f83fb208e266a0b8c1c3022e122404c8061027a04ac099817104e2297485e843114bd070e08b848903420264257823508ba018409e859713522b740958171217a411c8c68ae5157a089456541bb837626a42718463034204c408b84af046a268461c82df0bce266a0ddc061091204f404c8117025605c400390bd037629945728ead08622b720ddc489034204f404c812b02e204c408b84e3177a01bc2579047046a3b0c6a789431f75001621a8004836b133c36f41a1822e12bc04c8131046a068406e801d11d604cc49741a1831a08d44868131013247540c9418d895e045a098c40b022e04c40c6801d11d648140cec597174214ac0d290df00ad06360ed840b00c2045c2cb8589028f481409cc9e5034904c60988099022e12bc11a813906ea00748634139803a261a098c099022e0b1c76785f30d16181c55889ec823b12a408b406180c2045c2bf8587175d018604c8131046a47542c3857f022e40fc030890d14ae29944f68261022204740a989871772185486e40618b0e15fc08b903f026208d429b91d5098e04e4490892f11f2086c0a3892300c224aa0a3c11704c2161c2bf903f098e0bac3d8863c8273161c2bf8117207e026409882350a6e04440d68147141e2af46578261043604e4404841b05d62b2a0a3c099026208d408885870afe045c81f853723aa098409f8a01195e1a4c3eb82eb140504fe0888340827304c411a853723aa131c72f857b121a29948d889ec8263161c2bf8fed022d0476532845f05ee11c42c3811707ea455c40084a9193a0fb452e4117803a002408e81171261048e2cd84e104d1047656f801d0132299c4d58601189601142188ae6822f009400e86008207) (ReplayFast.packedGroup 6 0x3b74468413385a218e207cc12d002e08740ed80f9091204ac09e8133183a18e2099c12d03b6005c07c8489027a00e4099812b0b2e060c59a8439231a06546114183807203e4096812b03b6122400b813d043a11c425a802d033a267402d8259009e32aa07cc147025a00e410e81db002e12d401680f916ce06742158429161a2ccc1e08c3081f3109431c801901f2060c1794163896a30c40164147895200e2096c039028e2164096895c828f051c10e8163226a0444312868d081600e42548183007206140c5c4b50059058e0a3840b007208740b1818323c20c7445d418385a240fa0b1c1470072005c16d80af06aa10e426082851779051e10e80d910b2257401c812d895204cc4ad40d98a6e472203dc3cf005900e606c807b03ee00e203dc0d9028e00e400b818300f604b40228163060e0b6a096c14702ce00e40968f208307005c6a38a3a828f051c06c8039113a07dc01c82171475051e480891502e600e2096c6cb0c3a077a06cca3f007205cc54c40c784ae030e7c1802c8073030c00b8039018e3f7484180af06aa2efc13383e100c5031e01c895f11aa031c0d68a9a818f00e44af8a41041e031c5b888d50222030c58884cf0a6e39445bb4063803a041201cc12d11aa00e406c8062825b0364093c0a501ed036652088d501862c440638b71099e005c06c810d022a1cbc3458e3d0c0e2ac44ec81bf003a049c037817b24a62d4c54d8d5116d5049e52080c31622031c5b884cf01b2043439785cd0a6e049a06cc8d501862c440638b71099e14dc00b80d90d1617343038ab113b206fc36981279536420c47f40d9818e2dc422e80c31622005c6159175005a494459b40c79a8e005a061c0170186351c5b840c39482005c2158537018627642a381bd04462a6c10680c712be01d446a80d90912309c7568d291d3e189419c81270b9603a471980af02b2069c16d84c9022d036606189d914822a6c1068223037a151c4e58e9e818f290454d80c313b2031c89b8b76818f172c312913511a9030e54d80c3018e257c2688a4111aa2ddc088812c818f005c0c6801c8187290454d8537002e030c4af801d161e0b6c08b84c916ed030e5b58a9b1482005c06182db003a486c4cf8b52818713445208a9b043614dc19188d4811309640164017811212d400b408981122a6c04488d503162dc429b8839002e030c4af8111195e2c4406c8121100a031c07840d981122354061895f035a062c5b884d10a6e08647ea8182818702240618627184e2902061c0c30002036492b8089002e03640068b5316d6267c52040d98112030c000865f0c3e20e40c58b71166e028c18882b91621030e04480c3018f086c52040c38c3e02240c58b710186036486940c38432022441c822d0c4638f431285dd0c3a173c0c58b71002e028406180c90756031c0a381cf033e2d4c005880522520c5412780df1622019451a8e4a833f15141c98594828f187c33e80d9821a31ac5bb40c793b207ec05b8b5307420a5406c40178112007400b88d5007307ec030402f82223a7200bc017003a00b40c5802f007220cc4ea8a951662013c1e480a3019230bc33d4039802e00bc016804f00721fc43e080c7014d00e60168017005e013c00e80390f9a462c4dd80c784b20f247744039843a00b400b8219045a1894346803910362fec41b403984320874116861d002e00b401c83ab07920cc4063824f1e822bd2063cf41040500e610c821d045a189c2e7802d002e00bc02780c9018e028c05b8b230072102c16d91a307ba0b5c6694039805a005c017804f0432087411686270b9e03240518537234a132459a402f803a00b40c587a1119e223c45d87c310d209641e480a3205619ea00bc01d0316005c1c481050ad2051c076801d020a0c9c0dd8bf4802f12a42cb8017003a00b40c583ff102e03b40f583e3053e20741a685050c9e41c409d802f18863d9200bc4d9003a062c00b81150072390c07c819f06fe45da0cfc01d0316005c08a80391c8603e40e6819f0b0a15945c5419f9cfe162201cc18b002e046c08a8e35205e03b200bc01703b20744058852b0382203401c860f0ad6489201cc1d10382246c0ec4017984a00741c481050ad215b419583a5028e489401c8017102500e605881cb20ee067c14d4017984a193c11f8039002d062e012818a84073af457a841f1035062e04484af12be2354258802d003a276454d9135035a189c2f784a51396013c0a640d9939605aa044c009003a12c40048f210d961874360801d01b2022410c81df040601c437f812103161f0a101c901184e24520efc8cf1476082c4ac41ab896202a20c5c0d901120024790801d0d96062c30e8071024241e46ac87c081b303642e4810d03561eac02292191f1202a425582028357036410c8ebe81b302a404484b103bd022604480d909923c84365861d147e309c54c40898012007404482191d7e06ac7c190788357002410c8ebf0816036479086cb0c3a1b04346801d0112082425581aa841317248ef924c83570d3c26c8f83035613fc25e81a909c62f3c54b4203a41220d20d5c219106e431459a415d803a0d242ab81bf07c23b1c1368529049a057206cc89d041228ea044c009113a3c84365861d0112080c51d40899e421b2c30e86c90c360364044800b0356309c0148cb31459022606c8f210d96)))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c038861b0c3a02a40bf82a301de1c6447b884f11f614ec06b822f045a23f40cc81b107863fbc0028f7c81df00ac018843d00e2026407791950f5d03be0158031087a02a479086cb0c3a1b043388c270376035c0538ac3002500ae01581951756026429a81831b0603bc2d14183805606545d580990a6a060c2d191950f8d00ae0ca8f210d9618745d5868d013201c405482a3069e00ac0d1912f17ee46547fe402b80e213447258013005630b46078187118500ae17b8071087a134412991930d0e3b7c16e82e1068a0ca4119833f0caa3c0c31a828f0e5e00ac0c3825e832b067c14c8297002611c47bb8f210d86026429a8195239e068c47d8291216900ee21486d3015e00ea0ddc09900e2245c790890f18a61b020d1c4710152002479081bf0d821a340a380a706ee222448790fb14e906760a380a883071324268809908e23e3c8ca89088063068c04c80a90062035c0c1819d1e421b0429a80ad002506762388f76830702a401880d708e2060c26781f0830714d404c8f210d8600c405480d7037606743ce818304361f620ddcbc7033a1faa018c09908e2004c018841303763e3c75f41bb882602a479086c1013214d489780ad098e13240e18908806302a479086cb0c3a1b0404c81c500623afc37f84c703761eb2018d079043600c20e2c7c10dfe1eba0e1cf210d9618740ddd0b5179e13840d491ba834702640388917232a00a20cfc0d701510676739801283030d641cb8ebb030238ba0cac5071ce624da0c3c40f1d7d026604c8f33030e3c8436081bf0a761a340ca81d7014215840094195821a31ac934418b9c420eb20c3c1c52465026623880a901ae061c04c81ee830f14ec05483e1015215dc2af86c10d1a0a943ea4185869e02a20c1c1872322243c29d8f9714e9055626783c6828f0f840b1412784aa00b2048caa9028e0244422815512d6051c0938b7c828f02440a388448137005404d40918026060c5279125012207d43d241838306004c20980d516fa46bc727831913ce2d1400e80d7233e07cc0e141838026104c10a8183235e44940c24183830602460098413149e44940488d2b0f49060e009841322e6045c5274147a24a051c52741558306055458e806f05b645cc5a28a4f16fa309c08b86250c5619c430d8013235e0d5c20082fb088d0556037815516f90616116863d1866188a0c1cefd16fa2d7c2198f1d0dd61ba430e861b07723a8a0bdc6250c4619c471e8eb482d710342188c570b3e144c7488e4482c702bc8e28d9520fe099c1c385552379049e0938a4e82bb0d5c20a830082ab004c21e82db168a0c6403f8844828f004c554815d03422c740a4827508222e1c554820d1db6168c285850d028e05520aecb8711c225ac82e81ad06de0d048f68625021a279c2e581bf1eea1b4c2878b45081e43fa0a3cb3d028e10447ec8413163a068442241479552086c0a391af1a2616520a3cb3d02ba051c59e81511552086c10684d902c62d7c3ff81c31e96183431c81a9031e13a40d14147970e051c55441638b362cf426c801304ca2d14207917302a22e1c554821b041a00744f381630352063c27481a50c723934422814917f9058e62284b91f6905760ae84ab1ea5057626c834f0b36004c554815d16be1ffc30681a9055614220aecb87155209945a29173081e086c106863d028f12e469441279552086c470836f0c4638f40098df52336049c4f3413780ea02bc1fe4115822a38a2099c9eb0446295202cc0590266016409b84a900a904de446812b0912076c02c83e502d504ce130898c80b32a442ad80591e421b040a38a8b0266029c8528f9914d627cc009840f026e07544894133828e04cc545414782da0162099c059015249440868f210d821a3409940598fde016405381398a763c2c009405981521fbc06b85c914d63c84360868d0d86043429a805912262274545813398d62a3a094c5372401048677c8aba81af12d4094826d03d214c41f0860f01ae2acc090412981ae196409480091c4504a60fd83631bc9035e1a580d709be2e6476f826d0cb2109c099812907c2318c076413381ae109c1368c6302ba03b206bc13305ea035a099d0411de22eda096c55b1df23d2486940f9975a004a01cc53102f5005e2188013807212bc0b1803900262a54099898f025a00b407c80a704b20f2400b8a6d04fa0cf454989f5044637f41ee8146802f00e42cb812d002604cc4c7801709ae27d411181391cb503e6099812d0072005c07c80af05d62ef429581d282c7004c54a888f02c603e40c18253028d060e0998013131e04b4016888f0072165c0b180f9150e02dc1de80170bd2245402d81e12319058e096802d009e004c053825907920aec320868d185a2a620a3c013025a00b401c8017177a223c40b8c0d009e315405340f9807210e400b4013828e00e4257801301f2309c51d40f980262db409989d5119e189c3058c668027004c07c813312f5004e01c826101f2004c01c821b10d223bc1ba84a913ad04ce1308038825b12d401c40138072062c07c82a3002604cc4e9803910d2083410d8017009e0f3c613862518a626bc02d812d198615bc66941338072086c0998016825b04e464c40f9825a005c01c85970306326407c88ad09b2115c45d821d026623341e28162830700e400c82dd01f2087446984a90992) (ReplayFast.packedGroup 6 0xb40ea8009029e04e4077821305ee004c2a28413015a10dc2cf8f4b0cd203ac748821f0301002607780911a8e00040ea85370026039c099840d082204940c280d71efe3d041ea811b086e0d6400e8008841f0074096420b835a0012099c1390426168c3128d590009024600981330a7204e42078091022e039a048c091024a04cc207820f03aa07bc03f8091024a082c099420f81220494099816d04170c640a7414980a204b2048c091029201140ea41498272024407782130266103c29c85a301fb18940028d5901cd02460738133081e14e409c8091029e045c0d08148812304e410d80d501fa1e92000c0010121068600081a080c3000403041a78002069a104c001105d01b6000806c810f0004043414980020522101c001182d00460008010836f00040db40fd800203f20ffc001051503de00080f683ef000427841f5800232920f8c00114a107be0008ca083d7000462041e98002324a0f0c0011829077e00089b883b3000440241d780022c220eac00120b9072e0008b12838f000445841c58002467a0e1c00121f906ee0008f16836300047eb41ab80023f520d1c001146d067e0008b5a833b00044ff419580022a8a0c6c00115fd062e00089b68313000449f418780022c1a0c2c0011641060e0008a7682ff000458b417380021ea20b2c0011031056e000884082ab00043df414f8002212a09cc001155d04ce0008b48825b00044f5412580022e0a08dc00116c504560008998821700044e241098002236a081c001129903fe000896481f3000448f40ef800225ba074c00113c1039e0008a548187000450e40b78002242a05ac001130902ce0008a2a8157000439e40a980021fea04cc0010fcd0236000888480eb000445b407380022552038c001119501be000885c80bb000444b4033800221c2018c0010fa500ae00088c4801f00044124009800227ac09980b707310016472800183560002001c41300250006054800f000a0004004800301ae3ddc90c8ebe801f000400480030f750016000800900061eec004800500061ef475f4005800200247dc813920b100060048001000a000c5bd8013086203fa002c003000200145a18009108614ec5b7400581860a8c054400189b2003c004800101521724009853b0006035c00287e31e162892002c5c9069a004c2cd853b000600c40198f0b0fe9000600480032496004c002810d0152000490c8ebf00e200aa000c59b1e421afc71e86c70be2000c7258001029e06a413484e102b63fa408480b4801f003c01480a900062a7485a84e300b9003e00787cf0025003e00480030fc6000c85487f48013000c79086c11db6004c0378a4d0012286416f885f015212ac525400980de003c0098009031a02a2004cf210d86000c29a91e5001239cc0c38a19033e2892037c00f00de000c0098f210d8214d4054818d033a3e8c03885a3041a00cc5538a7103fe138c11b4071800605cc081406f8006004c8f2806f00e205cc7c740718152035c0c39195014d01be79086c3000614d47bb819d1ce6061c57c405d89562de2007c003001e00a40b98a9c80570c0c526400f80263c84364861b175a000c1d5808d1d4e449a004ca4d099a2412002c1ab000622440b9887e80073c84360868d000600142e4810d18d61b0c009802b0a6a496c8e74005800a0434004400580563c8400780050d821a34267805d08f5002600491c1001d0026004800f0056133c79086c10d1a02a403780030b92043423d825303d203b2037c42924a241ac7b7402b8056003c001800500e201bc14c8a6b14e63c8435f8e3d14ea004c21b859080e3000c2e4810d1e421b043468c6b14ea00ae79086bf1c7a1b043468003001e11c400281f300e200ac5828b151aa2286a038c003000a01c450d84d90b36061401840719e421b04346800f00060014015cc2d18d6094c08681350b91003e0048f210d821a34007810d0056055400280a918d61364364861b000629d41e580710b360d3c0188a1a80e3004c5d68b14805702a479086c10d1a003c0868c6b0d92186c002855b014e00ac0c483d101f100ae26c859b069e00c4514400f8152001400181bf03ae003c050801300563c84364861b0d8219742ad8af717ca2eb40c4402b8ab6001400185c9037e075c00784d90056028400980711e421b1c2ec86c10cba1a343618535099e0c4473980a70312083468e8073037e075c26c850301ce0594085818b143d01ce25581251452304c513407189b206fc13c81d6805715f42c08514801f172426c8b91025a31bc179801501c228d2001c009000a137c0548003001e00ac07692551e8a0aac8dd402b84c63e52007c00f002a035c0df81d7093223a2001c009037e001479086c10d1a000c635810d03ae3b6c264845f185a094c34e80a901ae0bd4050868705b6004c75f85df0e71000e05480750692108c00280d70012000c038807309be170c0098f210d7e38f4360865d000a094c015808d1c5a02ac5958e57145101d6002800301d901c605480d7000a137c0048003022a184c038914501d901c6002811b021a3c84365861d0d8219743468253005611dc23d808d0a2e15d41b88a29184e2a0a001c9dd00e2476c23c8003003101c603a842b039e03a2018cf210d9618745e78fa9216900ae0e380b3115d001604c8471005600c4790843d0d92)) (q (ReplayFast.packedGroup 6 0x32032c0450002041437f862500ca2fdc0fb4065820a18f202fc051001e02dc081804522e6006c074811680a3003c0e5801b05b6014408185390b461894069405185b6003c00d8051005614e40ad808c80a3003c16d801b204a14e48b9805f00a2042a02fc157094a075a007c1cb003603e40538539001e000402282db0b3e171c25280f7000a017c0a9819c801f017405380f90396006c088800508be0194082815d0326003a032c07503960014045806501f206740a9805d0222029c26b801b0856039c074c40f0025039e0028333001a0b74822408b81f2017408880a7003606740a9817d0bfe187c7678bb9001f003c07b407d8222003203bc57b0c06168c3128d590416306203ac077038e01d400d80e70206029c10181ad011606e403e40e780ee01d400d80e7030603e40548067015204140e385390b4a178429040e7820a071c29c85a30c4a022c069cc27016d022e082902280ef01dc0b6917280ef072c03a816d0002021c0458076810f040c0598087014d022e03a82db083601140c4818301860004043c13f000901de00d80750b46189403b80b717ee067203bc01b0b46189403b811701f101de00d80751ab2060c110811104b6003203ac02b0a72006c02e80750836045c0464041899e039a019c14f0a5d006e00d803180021324002401b808a05b4258801d004a129400980f7010e006c0ca819d01522b4408a401b86c6006c1b78625006619c4074810b00622b0c05a4033835a312c09b80768037040c05b80ff06120552007c4ab011100360d98004801700340c8800a801b0994005c00d021a003c0458001001607ec1aa8105038e3d44002400d80360034007800b06c607ec86b88171986058c6f183d501d9006e007808b00020034005801b06c607ec02d90d7198604140ef850509e60104027804d1b92379c019805d03363ab406c83390079006e007800b03f6006a045c0d301161214103408b801a003c0698bf501162e72069c04522f9006e1b18de0801b12c4255800f001a0f5c75381c7001e0f5c7538105000203dc22e853701ae00340e2800b023e06dc2bd858d0b4a178c316861b17ba003c1eb8ea7020a150c00680d706d20e3c1298327173a004c05080d3022204ac07f815502de111c00d80de81a70414069817282bb0414321411f801e0f5c7538105000203dc22e80d7001a071453c40d383ea037a058ce03023e2602007c3d90aa20a32005c0510ab2002c1ae80d301620574000800b003a486c1ae855901a602c40ae81c706ba002c2ac80d3003a02c40ae80d7038a0e7c07b8537243604142c6861f001e3b441298c6882bb079c326917e82b7086c32340d38ab2002c1ae81bf003a419c7a1858101a504261e2815c81bb037401483c50431037610681fd1ef20652007c0f703d603dc20581df01ba004c08484cf001e096c5e04109802603740ad8421084606340c1810902c9056e06e80130b0216142c3815b0cc605fc0c181650862309c10d80cb02f5056e07b801301ba05ac054815b0436344c8cd416b80260374065816b014e052c0e1843102f6309a0b5c319032a042610d8170801f077c29b84cf001e07dc0b9802b019610840b58108801f133c29b81f30842003c05381c3229d07ce26782f703be102c2168bc101de01b40c984cf05ee14dc23885430436315c78880ff03e606c206ec01301ee026406e8427084602cc18c802881bb0234205819d01ba02dc04c81df0a6e11c406184cf02021694059861b03e610840d18cb3005107ae22e840b002610ac2128429042e07ac0148225016507ae10b84cf044606540f5820d1781088e22e8223044a070a111c543099e14dc62b919b041a1b8c053868d22e9085e0c6817f0186060c218821b042e466a110cd47000108668248c5c842f1ba430d8c5c841f06547188058841702dc03380c2841308240cf41f1877210cc10e827e83d31034208817e810f12bc043402d855200b20f0c2ad00590766157802c83770acc016404d809a00b20d5c2b50059013e027802c830b0f240164181854e00b20b1c2b7005905861de802c829f0f040164149996e058a09cc4b1028d04de106866a82670b0c0b0412d8832085406f4125803a0d8a08dcbf700e904160f480030236076406b8173003a0414030411b83b206ac0f483d51e8103f629c89e312ce2a9458c8213043a3512077c2570059021e043805c81d70cf401640e7804a0002048c431044100861c0802c80130eac6054005800a00940048185000a02440108137029d0086009813901ce086c002809108261e4408d8265001604cc09640098122001417b81f30236000426785370012053c00988f101cd00260028091015e00240928021015b00740d340098272267c07340058012053c05683ab000a024406b801d025a3d040994005815a00240a780ef030a03f4092800500f502b6004814f01de02b40c2841f01fa0494075802d000b04e42588005000206b44ba40fd883e04e410980450002093c3018991000902b60568f410122035c0048149029d02b6004814f012202b40f080fd01ae05261078133827206ec72740fd82720494077821301220614075802d07ae07c4105844481d704e41098b9b067a14dc7598001043a0522056c009029e04e40778091008a0f841ea8001023602b40c2843b01f902b602280010a6e) (ReplayFast.packedGroup 6 0x44003835f05390046000800f23c604841f183e718ee016c0258e4b0021003e0008599001e0f9c8bd400f800212a4007402189520002007c00100b6302400783e3053e2aec00cc05b003a3d9404e804f198d003e000805b003a302400789771eca02740278cc7212e331404484af204d003e000805b0096007460489db014200640e890bd0a6214940e08c7d13a203840098e11001e430c27e8bec801f215c42a800f10990066000801900b6012c00e8c09225223a409d89d1089a16bc01a8baf0372057c5f688570f26214442a811d10990066000859922f5004631d8ddc801b120c2c44009895e0002002c4b5000300340058001000a12c43f6823100c60e42002c001008a03b4006800109620092000c0050032072c01880130056008400880010a6e00340058139015e07a40d882670b3e0eac0048667072e067a00cc0050062006401080010a6e04140e38023043607dc0ff80770131008e00281c7020a00c40098019000214dc006800b1e9601440394005806200640008537007204140ef863d0072000429b801903be00c4082859f1d22004c0118033086e2f9c0024039805600840068139001a002c00981b10056008400880af026a052415f82cf1a82339405d8d6280670064010821b018500ae01c801d03be0414019801900420004006800b0056133c0c3816502fe461c0c5402b8066008400085370b3a00ac2e680ef185a001201cc00d0066008400583f10291006e267801a8067166c00684210042002c00e812505622e84019806300b6004c661804f0076023200cc00d000214dc00580590042060c2678041020a00e40ef803f0032065421084d90b360074158858880830034020802102720034005806300c20172020c021030600340058059032a105c01f862f01d60494221403f801a01b40ce4039800200840c184cf001a002c02c8537033a072c01c8195082e01b400c4039807200840068147004900e607c80010042060c267800d020a071c01c805d018e01f201cc1c701520414267800d0016016429b81950b4604c2011c00d0016086c0d140218046008407640238046166c00680d7084e002c02d8e6900c6012a011c021001a035c00085370016071c031805b024a330c027806f00ba13440324021801a035c00580af04ee018c0e9401981d60082008c011001a002c011801906a9008e011800d0022000409a82530072035c928813900da04341068013000a07bc0f481b28073004400680af013600e483f800b07e202b40084023807e004405b8023003a069c00680af013600e483f800b07e1008e0068135015e026c01c80230aaa027a01fc00d0022059c1aa800b003300640314033801a00961aa800b00c50066006925122ba0062008c105000214dc006800b004a00440ef80330346030c020859f1d22004c82a800480670094006800b0066060c0c3816504362f4c00940338066000429b8011008200340368105022d00ce00880010a6e04140ef80410b3e38f42ce85cd049e18640b3800d001603bc092801d210a31a4788859317ba466423d83350a3203cc0ac8204802300440ff8011006602a410d8098806700940e281c7020a000429b8033030615ec30e811a8067004401281c5038e041402380010a6e003400580670066031c2ce857b0b3e175c30e8e91007e0c2c19480131e9a083c32b821f045e06bc021403f800214dc0e38105004a07140068033018e168c340857b0bc6019c17c80db0026111c06580288067004401281c5038e04140008067008e14dc2bd807d061e0c3430e85e3065208e406d80df012600cc089810f007e014c117805c80a70664047832e806714dc2ce85cd061e17d46bc86431772023c23080828023009401981c50021014608280d9000100ce0e280010a6e03e40c4914f02a900960198025038e04140008537001a002c0ea805101f201cc0aa8e5f0a8a328c0d486df024603fa028c02500660754008c0050002117c0e381050a6e2b1c008806500b90096019802480770034005807117a605ca012c00d01ae109c00e803b24ae14040288013004a10dc66a81e11c09014606b805a807714ac0d2900300ad00ce00680d7024900ae006800b030e05fc0c5874f01850096006800b0411006e0778bc08033003406b92510046490c0e4803a801f0ecc5dd8e0a801b006c0068025000245cc00780b3033a02ac00c810503be02642d1859f0b4a1a0474885e10bee00ac12d825d0186028c0b3801317ca0eac0198f41005100ce651812d1842087c17184468057006c2ce85cd0b46189463480f70cf6029405a4019801a003c059802522e6006c00c82db00260064014802b00fe030a015c01900520094000825b00a200ac00e80330169014621880dd021100ae12d84ab01ee31a4787919a8033009400084d90c7206845ea80c321be096c00c805305e6090411e400f801a003c0158639034235f2015c00f00260034012917300020b6c00d8117014e06541e2807f175a060c8278680801f00340129173003604140ef85a30c4a003c61380a8801f003401291730026077c00d81050b4618940078c27014d003e0518b8e801b017c028804522e6000403a800f0396006c009800d081e021c015400d800a0114000834d0846135c37f859f0b3a18942e38197001a02345e782111de500360888c191f02))) (q (q (ReplayFast.packedGroup 6 0x16c0058981034a2e4402380890072392c00c4011806600f4010801700220014024c01b00b6002c4c082db009200e405381291291012629b88811126216c268815a802f004446e8aa5043a005c5bc81f100aa002c0028b410053016c01c401791ba01040028f41000e03f4158800116810046006802911ba2a945a0821d002e0104002805b0021005e552821d001a2d042a382db16f20f1400b4029809200a44c08005001a0b6c2a3807b002f005c3934049801a00c4020800500b626040d28e4d17221fdc0238011003100a60148a9f00920036005800c809314dc16d811709922dfa01ec033004221b44c08035000a006c02d800b00222702019c00509c600cc009803d009e21ba01ec013006a00cc002803d00b6006c7b2800b19a60614433403d800a016c0028013006a00cc271848921c2006c00589831386086c00840379326006c0058995002226fa001c0030fb500ce2718033000a00d4004801b00b6225400580a703b61224095803d008a013c0c28cdb006e32c201ec00b0022029a01cc04f030a00d46694037a22a04ea019c00509c600cc01b80310426087402d81a50072134400d800b118602240808bc1116a107426b8e5b0f4d00e62718033006e002446f4037a26a04ac0d686270bde0534002804e8067138c019820d043a076c2448005027a016c441812b009e32a2019c0090065004602780108067138427384e509c600cc2a18039025600d40ed8489000a006c02d800b006e28940c2804f027a32c201bc21d026e3e7c0d486090c16172c31390dd02a225a4002805b034a00c426c818f0a123db401b831b00f100e601a8005043a006c02d800b001221fc45f870d037a06142fc81e319a6013407a803d1d5d00ce01a821d09c6150c29b845d006600e4002804b1d5a17e411680490c4a1adc0ee822706d6006a025c21d0a8617e40f281bd1105012610e80488073003422e812b043a150c01c84910093091434f4039806a0daa019c00506a600e401a83a30035001e01980068083010400340398072001a00fc163003d011e0018820804b0094023804f19b100ce0198062808f004c0228e0303563342022c9770112409a021c0a70112049c5384001865a0002020c383000100fe823800080770f7400040398ad20002019c551000100c62cb8000805b000425789bf0992270a015c003103d009e001879e8047000c3e4401f804e008c000802d05c200ac00381cf014210f416d84490d021a0c32e85cf018a03240188e0318a2110c6c5856f003e03b406a80e301c235cc2c48d23012a131c042878302ea01a42db85b51dee020405c80cd0122033a018c00105c2001c0e780a100263d944bb804f17c20dcc55c83530aa20f7c0688107006500b601580a1087a0b6c02485d3089100ae01c8007039e004c0158ef9006201ea011c0270402008c016803980260392011c001000e15c408c802301763592018c03119a100d60008571000d00ce0008013000e15c42568d931b7a050c0a080231bb20b2427a80b0806300046c581431b6212b409e402b80263d940158d56805b33440608d34805702f405f8d351df23342013c0050002004c003805b004e2f2c668804f0ae20092013c0010036016c00983dd004a013c0118cd1030a25da012c05b00263d946688e03017e355a011c001000e15c4673401b80c6001a00cc18504fa3d946fe4011830a334a001c003071e0036003800500c5000e001800d002200240098001137e12a45a0812b137e151c053821d042a3a7c0de8a24802709840004011801a003e00084af117d0036053821500d6052c00688b9001e0042006c06b0296004c00080a7001a07e425a84a9003227041c68a268033000402d800d03f225dc0d280a701e2085400d80191c9631645094019800200340fc859911da39344d64011800222ac25a84a900362302007c00107ba3d02003c00104c2000425a80010952003c02d8cc30022003409e80070032377c14f800b05b6008c6ee81ab03763784282829d1126220461b88d68047003c00c8e611bbd006609e8007001e016c6618011001a07640f08de10a0a0a74449888111ae08340bb800b05b63aca008c00f091204f4003800500220a7c00c80968023003c0028489027a001c008809700b6330c0118de1037619dc6ee40238002003c244813d000e00140088097004e165c257800b00b6012c15e850509f6377414e863b1cb604ba008c00f00b6330c24480191cc237740dd80108033003c02d8cc31bbe0784008c4f31bc1003e0008261000212bc000800f0002001402d804b204e3d9400685970022002c4bb8089009e331413e84d71cb603b2008c489000a0a7c00c400f89522602006c001096a00040068011001e30242cc805b15723d940258161009e332c1f189770012409c0448cc505aa39345f1401d803a008c66781ab1c01008e0c0802d19a500766fe8ccd03b237e2006c001001e30242cc800d1e92012c002801d07c6330c01181cd02d20b940dd81e11bba19146ef40238002159c661826f1bba00b40dd8ddf0266378200ec0010ae6153c6618de303b206ac6ef90971bb9004600085991d6e0f9c00e400d8002003c2cc8011004604841f3805b009611340064011801e008c000801102420f9c02d804b089a2eba008c00f0022008e7a489da802300040078e9501f6) (ReplayFast.packedGroup 4 0x2a003c013000e0054004801d001e006c026803d08ba152c0198e6f1e1e485a00ec0130096150c0198593002e1b8c017803b005a1a340778c68802b001c02d80130012011c00a8f65008a013c0c28019806a336a00ac009008e016c0098019003e02246668035003a37f40b180250a0a0a6c6e68015028a04ec6d7401f802e011c02d80131366013c0938ccc80330024009804d006a0062003c0131302001c00f886d110222cc00485390002151c106841b036a2372003c0131302016c0158009009e001c0238055199900ae009898100b60024023802b009e3332015c12700a10036006802a804b00340124045801a0112021c00d008500b6006802c80470034011400f801a003a00cc00d0031009e006802680af00345974055801a1fda029c00d172901460068afa809b003431d404b801a25da018c031193101260188e5a808f003413e4041801a029a01ec00d115500ee00689ac807300340234003801a000a017c00d137d007e00688c0803700344334017806604ac10e8f3116061b9428c916e8023303c765802e801711741ad40018066008400584d709b2000446e80fd000f00345a0400180160084019800509b2135c2bf80070036016c024800104fa00ec4c087f71bfa333427d801e8017008401e8033002e004402080050036)) (q (ReplayFast.packedGroup 3 0xd46fe4007808206140108003001200a43cc889300ae16a42a180331809000e004805b00263d940228185009e006402380030452014c05180351915000e006803e8003008402d8013000e000c4c081a5000200fc01c40018026001c0018981001200a443688810002151c69440038006016c00984d700163d942a18033034a485c02486eb193e0912005c00900b6004c00b800b006a00da005c4d700260224005804f030a004467b80e91dd208a4018800d806a05e2005c45d002e00cc2a1805b002606942c980490dc61b9436d868d0c5a07b479584768007016c009804b034a002426b80490046003401380030066) (ReplayFast.packedGroup 0 0x14000805b0082000c0d28009030a001c01f80470086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27608 : (runProg 6 (evenMask 217) (s27608,get4 s27608 0) p27608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h79 h80 h84 h90 h93 h94 h96 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27608 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4993,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1461,(R Z5521 u93 93),Z1461,Z1461⟩,⟨(R Z2316 u61 61),(R Z6276 u77 77),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3531,(R Z7778 u95 95),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5110 u84 84) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1761,(R Z5612 u96 96),Z1761,Z1761⟩,⟨(R u116 Z2598 116),Z6726,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3759⟩,⟨⟨(R u65 Z847 65),(R (R Z5227 u93 93) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1930,Z5718,Z1930,Z1930⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6925 u77 77),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,(R Z4107 u117 117)⟩,⟨⟨Z1103,(R Z5426 u93 93),Z1103,Z1103⟩,⟨Z2177,Z5845,Z2177,Z2177⟩,⟨(R u126 Z3198 126),(R Z7512 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5016,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1564,(R (R Z5543 u93 93) u109 109),Z1564,Z1564⟩,⟨(R u126 Z2386 126),Z6428,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,(R Z7837 u111 111),Z3613,Z3613⟩⟩,⟨⟨Z440,(R Z5131 u84 84),Z440,Z440⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5634 u96 96) u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2658,Z6799,Z2658,Z2658⟩,Z3801⟩,⟨⟨(R u90 Z910 90),Z5247,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1974,(R Z5748 u117 117),Z1974,Z1974⟩,⟨(R u121 Z2955 121),(R Z6997 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4219⟩,⟨⟨(R u7 Z1145 7),(R Z5446 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2237 u75 75) u111 111),Z5988,(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨Z3325,(R Z7589 u28 28),Z3325,Z3325⟩,(R (R Z4913 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5040,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z1692 65),(R (R Z5564 u93 93) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6520,Z2459,Z2459⟩,Z3653⟩,⟨⟨(R u12 Z561 12),(R Z5152 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u116 Z1847 116),Z5663,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2743 u61 61),Z6835,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3859⟩,⟨⟨Z971,Z5268,Z971,Z971⟩,⟨Z2052,Z5774,Z2052,Z2052⟩,⟨(R u57 Z3022 57),(R Z7155 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4423 u96 96)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z5468,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2253,(R Z6068 u95 95),Z2253,Z2253⟩,⟨Z3385,(R Z7634 u95 95),Z3385,Z3385⟩,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5089 u84 84) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1735,(R Z5592 u96 96),Z1735,Z1735⟩,⟨(R u57 Z2516 57),Z6636,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3712⟩,⟨⟨(R u80 Z689 80),(R Z5181 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1885,Z5687,Z1885,Z1885⟩,⟨Z2825,Z6864,Z2825,Z2825⟩,Z3881⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5292,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z5807 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7273 u75 75),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4535⟩,⟨⟨Z1361,Z5492,Z1361,Z1361⟩,⟨Z2279,(R Z6192 u75 75),Z2279,Z2279⟩,⟨Z3456,(R (R Z7736 u28 28) u95 95),Z3456,Z3456⟩,(R Z4972 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4998 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1471 u61 61),(R Z5525 u93 93),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2321 u61 61),Z6360,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3574,(R Z7793 u95 95),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5116 u84 84) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1767,(R Z5618 u96 96),Z1767,Z1767⟩,⟨Z2613,Z6743,Z2613,Z2613⟩,Z3764⟩,⟨⟨(R u65 Z854 65),(R (R Z5231 u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1945,(R Z5725 u109 109),Z1945,Z1945⟩,⟨(R u120 Z2928 120),Z6955,(R u120 Z2928 120),(R u120 Z2928 120)⟩,(R Z4147 u84 84)⟩,⟨⟨Z1118,(R Z5432 u96 96),Z1118,Z1118⟩,⟨(R Z2186 u122 122),(R Z5864 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7526 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,Z4675⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5022,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5547 u93 93) u117 117),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u126 Z2393 126),Z6464,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3617⟩,⟨⟨(R u90 Z476 90),(R Z5136 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1822,(R Z5641 u96 96),Z1822,Z1822⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6809 u95 95),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3808⟩,⟨⟨Z922,Z5251,Z922,Z922⟩,⟨(R u7 Z1984 7),Z5756,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),(R Z7031 u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4247⟩,⟨⟨Z1182,(R Z5450 u117 117),Z1182,Z1182⟩,⟨(R (R Z2241 u75 75) u111 111),Z6004,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3337,(R Z7593 u28 28),Z3337,Z3337⟩,(R Z4919 u84 84)⟩⟩,⟨⟨⟨Z141,Z5049,Z141,Z141⟩,⟨(R u65 Z1700 65),(R Z5570 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6556 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3668⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z5160 u84 84),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R u116 Z1854 116),Z5667,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2777 62),(R Z6843 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3863⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5272,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2067,(R Z5784 u117 117),Z2067,Z2067⟩,⟨(R u57 Z3032 57),(R Z7204 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4443 u96 96)⟩,⟨⟨(R u90 Z1316 90),Z5474,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u12 Z2257 12),(R Z6092 u111 111),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3422,(R (R Z7688 u28 28) u95 95),Z3422,Z3422⟩,Z4956⟩⟩,⟨⟨⟨Z268,(R (R Z5094 u84 84) u109 109),Z268,Z268⟩,⟨Z1744,(R Z5598 u96 96),Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z6672,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3718⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R Z5209 u96 96),(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨Z1895,Z5693,Z1895,Z1895⟩,⟨(R Z2848 u56 56),(R Z6875 u111 111),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3885⟩,⟨⟨Z1077,(R Z5299 u117 117),Z1077,Z1077⟩,⟨Z2136,(R (R Z5819 u109 109) u117 117),Z2136,Z2136⟩,⟨(R u116 Z3106 116),(R (R Z7322 u28 28) u77 77),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4571⟩,⟨⟨Z1369,(R Z5499 u117 117),Z1369,Z1369⟩,⟨Z2289,(R Z6216 u75 75),Z2289,Z2289⟩,⟨Z3505,(R Z7741 u28 28),Z3505,Z3505⟩,(R Z4979 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5004 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u62 Z1510 62),(R Z5530 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2356 62),Z6380,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3589,Z7808,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5121 u84 84) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1791,(R Z5623 u96 96),Z1791,Z1791⟩,⟨(R Z2637 u52 52),(R Z6757 u75 75),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3780⟩,⟨⟨Z877,(R Z5237 u96 96),Z877,Z877⟩,⟨Z1954,(R Z5730 u109 109),Z1954,Z1954⟩,⟨(R u57 Z2939 57),Z6976,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4171 u84 84)⟩,⟨⟨(R Z1127 u94 94),(R Z5436 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2194,(R Z5942 u111 111),Z2194,Z2194⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7547,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4703⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5029 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1659,(R Z5553 u93 93),Z1659,Z1659⟩,⟨(R u63 Z2404 63),(R Z6484 u111 111),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3632⟩,⟨⟨(R u90 Z486 90),(R Z5142 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1829,Z5653,Z1829,Z1829⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6814,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3825⟩,⟨⟨Z942,Z5256,Z942,Z942⟩,⟨(R u7 Z1992 7),(R Z5762 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R (R Z7128 u28 28) u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4371 u93 93) u96 96)⟩,⟨⟨Z1199,Z5457,Z1199,Z1199⟩,⟨Z2245,(R Z6020 u111 111),Z2245,Z2245⟩,⟨Z3353,(R Z7600 u95 95),Z3353,Z3353⟩,Z4925⟩⟩,⟨⟨⟨Z164,(R (R Z5060 u84 84) u96 96),Z164,Z164⟩,⟨Z1706,(R (R Z5577 u93 93) u117 117),Z1706,Z1706⟩,⟨Z2497,(R Z6581 u95 95),Z2497,Z2497⟩,Z3689⟩,⟨⟨(R Z623 u15 15),(R (R Z5167 u84 84) u109 109),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u116 Z1860 116),Z5673,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2790 62),(R Z6851 u95 95),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3873⟩,⟨⟨Z1023,Z5279,Z1023,Z1023⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5792 u109 109) u117 117),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u121 Z3047 121),(R Z7227 u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4453 u96 96) u117 117)⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5479,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u12 Z2261 12),Z6124,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3437,Z7705,Z3437,Z3437⟩,Z4960⟩⟩,⟨⟨⟨Z291,(R Z5100 u84 84),Z291,Z291⟩,⟨Z1752,(R Z5602 u96 96),Z1752,Z1752⟩,⟨Z2560,(R Z6708 u111 111),Z2560,Z2560⟩,Z3735⟩,⟨⟨(R u1 Z817 1),Z5216,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z5703 u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R (R Z6901 u75 75) u77 77),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R Z4067 u93 93)⟩,⟨⟨Z1083,(R (R Z5418 u93 93) u96 96),Z1083,Z1083⟩,⟨Z2157,(R Z5826 u109 109),Z2157,Z2157⟩,⟨(R u116 Z3117 116),(R (R Z7364 u77 77) u95 95),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4603⟩,⟨⟨(R (R Z1390 u75 75) u95 95),(R (R Z5511 u93 93) u96 96),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R Z2293 u76 76),(R Z6244 u77 77),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3512,(R Z7750 u28 28),Z3512,Z3512⟩,(R (R Z4983 u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5010,Z35,Z35⟩,⟨Z1554,(R Z5536 u93 93),Z1554,Z1554⟩,⟨(R u62 Z2364 62),Z6408,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3596,Z7823,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z405 1),(R Z5127 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R (R Z5628 u96 96) u109 109) u117 117),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u116 Z2645 116),Z6794,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3786⟩,⟨⟨(R u90 Z899 90),(R Z5241 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1963,Z5738,Z1963,Z1963⟩,⟨(R u57 Z2946 57),Z6985,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4197 u93 93)⟩,⟨⟨(R u7 Z1137 7),(R Z5441 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2212,(R Z5968 u77 77),Z2212,Z2212⟩,⟨(R u126 Z3302 126),(R Z7578 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4908 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5034 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z1672 1),(R (R Z5559 u93 93) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2415 63),Z6508,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3644⟩,⟨⟨(R Z519 u15 15),(R Z5148 u84 84),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1842 u52 52),Z5657,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2723,(R Z6830 u95 95),Z2723,Z2723⟩,Z3839⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5262,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1997 7),Z5768,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7145,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4403 u93 93)⟩,⟨⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z5464,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u12 Z2249 12),Z6048,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3378,Z7608,Z3378,Z3378⟩,Z4930⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5065 u84 84) u109 109),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1726,(R Z5588 u96 96),Z1726,Z1726⟩,⟨(R Z2501 u111 111),(R Z6600 u95 95),(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3706⟩,⟨⟨(R Z675 u16 16),(R (R Z5174 u84 84) u117 117),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u116 Z1864 116),(R Z5680 u109 109),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6858,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3877⟩,⟨⟨Z1046,(R Z5286 u109 109),Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R Z5798 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),(R (R Z7261 u75 75) u95 95),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4475⟩,⟨⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5486 u109 109),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2271,(R (R Z6172 u75 75) u77 77),Z2271,Z2271⟩,⟨Z3447,Z7723,Z3447,Z3447⟩,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5105 u84 84) u93 93),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1757,(R Z5608 u96 96),Z1757,Z1757⟩,⟨Z2585,Z6720,Z2585,Z2585⟩,Z3741⟩,⟨⟨(R u1 Z830 1),(R Z5223 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1925,Z5711,Z1925,Z1925⟩,⟨(R u120 Z2914 120),(R Z6919 u77 77),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4091 u109 109)⟩,⟨⟨Z1098,(R Z5422 u93 93),Z1098,Z1098⟩,⟨Z2169,Z5838,Z2169,Z2169⟩,⟨(R u62 Z3193 62),Z7493,(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R Z4627 u109 109)⟩,⟨⟨(R u90 Z1424 90),(R (R Z5515 u93 93) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2302,(R (R Z6260 u77 77) u95 95),Z2302,Z2302⟩,⟨Z3525,(R Z7769 u95 95),Z3525,Z3525⟩,(R (R Z4987 u96 96) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4994 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1464,(R Z5522 u93 93),Z1464,Z1464⟩,⟨(R Z2318 u61 61),(R (R Z6284 u77 77) u111 111),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3534,(R Z7787 u95 95),Z3534,Z3534⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1762,(R (R Z5613 u96 96) u117 117),Z1762,Z1762⟩,⟨(R u116 Z2599 116),(R Z6739 u95 95),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3760⟩,⟨⟨(R u65 Z849 65),(R Z5228 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z5719,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6926 u77 77),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z4115⟩,⟨⟨Z1105,(R (R Z5427 u93 93) u117 117),Z1105,Z1105⟩,⟨Z2180,(R Z5848 u117 117),Z2180,Z2180⟩,⟨(R u126 Z3201 126),(R Z7513 u95 95),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4655⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5017 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u63 Z1566 63),(R Z5544 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2388 126),(R Z6440 u111 111),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3614,Z7839,Z3614,Z3614⟩⟩,⟨⟨(R u12 Z453 12),(R Z5132 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1818,(R Z5636 u96 96),Z1818,Z1818⟩,⟨Z2665,Z6801,Z2665,Z2665⟩,Z3803⟩,⟨⟨(R Z913 u84 84),Z5248,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1975,(R Z5753 u109 109),Z1975,Z1975⟩,⟨(R u121 Z2956 121),(R Z7004 u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4223 u109 109)⟩,⟨⟨(R u7 Z1146 7),Z5447,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2238 u75 75) u111 111),(R Z5992 u28 28),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z3326,(R Z7590 u28 28),Z3326,Z3326⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5043 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z1694 65),(R Z5566 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2475 u64 64),(R Z6524 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3656⟩,⟨⟨(R (R (R u12 Z567 12) u16 16) u28 28),(R (R Z5153 u84 84) u117 117),(R (R (R u12 Z567 12) u16 16) u28 28),(R (R (R u12 Z567 12) u16 16) u28 28)⟩,⟨Z1849,(R Z5664 u109 109),Z1849,Z1849⟩,⟨(R Z2744 u61 61),(R (R Z6839 u28 28) u95 95),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3860⟩,⟨⟨Z973,(R Z5269 u109 109),Z973,Z973⟩,⟨(R Z2053 u56 56),(R Z5775 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7163,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4431 u96 96)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R Z5469 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2254,Z6072,Z2254,Z2254⟩,⟨Z3386,Z7639,Z3386,Z3386⟩,(R Z4953 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5090 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1739,(R Z5593 u96 96),Z1739,Z1739⟩,⟨(R u57 Z2518 57),(R Z6644 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩,⟨⟨(R u80 Z691 80),(R Z5185 u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1888,Z5688,Z1888,Z1888⟩,⟨(R u63 Z2836 63),Z6865,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3882⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5294 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2123 121),(R Z5812 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7275 u75 75) u111 111),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4539 u117 117)⟩,⟨⟨(R Z1363 u28 28),Z5494,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,(R (R Z6200 u75 75) u95 95),Z2280,Z2280⟩,⟨Z3458,(R (R Z7737 u28 28) u95 95),Z3458,Z3458⟩,(R Z4973 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5000,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1472 u61 61),(R Z5526 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2348,(R Z6368 u95 95),Z2348,Z2348⟩,⟨Z3575,Z7798,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5117 u84 84) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1773,(R Z5619 u96 96),Z1773,Z1773⟩,⟨Z2632,Z6744,Z2632,Z2632⟩,Z3775⟩,⟨⟨(R u65 Z856 65),(R Z5233 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1948,(R Z5726 u109 109),Z1948,Z1948⟩,⟨(R u57 Z2933 57),(R Z6961 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4159 u84 84) u109 109)⟩,⟨⟨Z1121,(R Z5433 u96 96),Z1121,Z1121⟩,⟨(R Z2187 u122 122),Z5874,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3228 63),(R Z7534 u95 95),(R u63 Z3228 63),(R u63 Z3228 63)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5024,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5549 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z6468,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3618⟩,⟨⟨(R u90 Z483 90),(R Z5138 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1823,(R (R Z5643 u96 96) u117 117),Z1823,Z1823⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6810,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3809⟩,⟨⟨Z926,Z5252,Z926,Z926⟩,⟨(R u7 Z1986 7),(R Z5757 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),(R (R Z7044 u75 75) u95 95),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4315 u93 93)⟩,⟨⟨Z1187,Z5452,Z1187,Z1187⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨Z3339,(R (R Z7594 u28 28) u111 111),Z3339,Z3339⟩,Z4922⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5052 u117 117),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u65 Z1701 65),(R Z5572 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2491,(R Z6572 u95 95),Z2491,Z2491⟩,Z3671⟩,⟨⟨Z609,(R Z5163 u84 84),Z609,Z609⟩,⟨Z1857,(R Z5668 u117 117),Z1857,Z1857⟩,⟨(R u62 Z2780 62),(R Z6844 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3864⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5273 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u120 Z2068 120),(R Z5789 u109 109),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3033 57),(R (R Z7217 u28 28) u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4445 u96 96)⟩,⟨⟨(R u90 Z1317 90),Z5475,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u12 Z2258 12),Z6100,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3425,(R Z7693 u28 28),Z3425,Z3425⟩,Z4957⟩⟩,⟨⟨⟨Z269,(R Z5095 u84 84),Z269,Z269⟩,⟨Z1746,(R Z5599 u96 96),Z1746,Z1746⟩,⟨(R u121 Z2547 121),(R Z6680 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3719⟩,⟨⟨(R u80 (R u79 Z788 79) 80),Z5210,(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨Z1897,(R Z5694 u117 117),Z1897,Z1897⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6877,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z3886⟩,⟨⟨Z1079,Z5301,Z1079,Z1079⟩,⟨Z2141,(R Z5821 u109 109),Z2141,Z2141⟩,⟨(R u116 Z3114 116),(R Z7335 u77 77),(R u116 Z3114 116),(R u116 Z3114 116)⟩,(R Z4575 u117 117)⟩,⟨⟨Z1376,(R Z5504 u117 117),Z1376,Z1376⟩,⟨(R Z2290 u76 76),(R (R Z6224 u75 75) u111 111),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3508,(R Z7743 u28 28),Z3508,Z3508⟩,(R Z4980 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5005,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u62 Z1515 62),(R Z5532 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2358 62),(R Z6392 u111 111),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3591,(R Z7809 u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5122 u84 84) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1793,(R (R Z5625 u96 96) u109 109),Z1793,Z1793⟩,⟨(R Z2638 u52 52),(R Z6759 u75 75),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3782⟩,⟨⟨Z883,(R Z5238 u96 96),Z883,Z883⟩,⟨Z1956,Z5732,Z1956,Z1956⟩,⟨(R u57 Z2940 57),Z6978,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R Z1128 u94 94),(R Z5437 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2196,Z5956,Z2196,Z2196⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7557,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5030 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z1663 1),(R Z5554 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2407 63),Z6492,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3633⟩,⟨⟨(R Z488 u76 76),(R Z5143 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1831,Z5654,Z1831,Z1831⟩,⟨(R u116 Z2706 116),Z6818,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3830⟩,⟨⟨Z943,Z5258,Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z5763 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7132 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4383 u93 93)⟩,⟨⟨Z1203,Z5458,Z1203,Z1203⟩,⟨(R u12 Z2246 12),Z6028,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3359,(R Z7601 u95 95),Z3359,Z3359⟩,Z4926⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z5061 u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1712,(R Z5579 u93 93),Z1712,Z1712⟩,⟨(R u80 Z2498 80),(R Z6584 u95 95),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3690⟩,⟨⟨(R Z625 u15 15),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u116 Z1861 116),Z5674,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u62 Z2792 62),(R Z6852 u95 95),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3874⟩,⟨⟨Z1032,Z5280,Z1032,Z1032⟩,⟨Z2083,(R Z5794 u109 109),Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R (R (R Z7248 u28 28) u75 75) u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4455 u96 96) u117 117)⟩,⟨⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5481 u109 109),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u12 Z2262 12),Z6128,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3439,Z7707,Z3439,Z3439⟩,Z4964⟩⟩,⟨⟨⟨Z292,(R (R (R Z5102 u84 84) u93 93) u96 96),Z292,Z292⟩,⟨Z1753,(R Z5603 u96 96),Z1753,Z1753⟩,⟨(R Z2581 u52 52),(R Z6715 u77 77),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3737⟩,⟨⟨(R u1 Z821 1),(R Z5218 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5708,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6903 u75 75),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4071 u96 96)⟩,⟨⟨Z1088,(R Z5419 u93 93),Z1088,Z1088⟩,⟨Z2159,(R (R Z5828 u109 109) u117 117),Z2159,Z2159⟩,⟨(R Z3120 u122 122),(R (R Z7365 u77 77) u95 95),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4607 u117 117)⟩,⟨⟨(R Z1391 u75 75),(R (R Z5512 u93 93) u96 96),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2294 u76 76),(R Z6248 u77 77),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3515,(R Z7759 u28 28),Z3515,Z3515⟩,(R Z4984 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5013 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u63 Z1557 63),(R (R Z5538 u93 93) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2365 62),(R Z6412 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3609,(R Z7824 u111 111),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z421 65),(R Z5128 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5630 u96 96) u109 109),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u116 Z2646 116),Z6795,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3787⟩,⟨⟨(R u90 Z907 90),(R Z5242 u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1965,(R Z5739 u117 117),Z1965,Z1965⟩,⟨(R u57 Z2947 57),Z6986,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4203 u96 96)⟩,⟨⟨(R u7 Z1139 7),Z5443,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2217,Z5976,Z2217,Z2217⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7579 u95 95),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5036,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z1677 1),(R (R Z5560 u93 93) u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2423 u15 15),Z6512,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3645⟩,⟨⟨(R u12 Z548 12),(R (R Z5149 u84 84) u109 109),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1844 u52 52),Z5658,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2735,Z6831,Z2735,Z2735⟩,Z3840⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5263,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2030,Z5769,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7147,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z1235,(R Z5465 u109 109),Z1235,Z1235⟩,⟨Z2250,Z6056,Z2250,Z2250⟩,⟨Z3380,Z7614,Z3380,Z3380⟩,Z4931⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z5068 u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1729,(R Z5589 u96 96),Z1729,Z1729⟩,⟨Z2507,(R Z6620 u111 111),Z2507,Z2507⟩,Z3707⟩,⟨⟨(R Z676 u16 16),(R Z5176 u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1866,(R Z5682 u109 109),Z1866,Z1866⟩,⟨(R u126 Z2815 126),Z6859,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3878⟩,⟨⟨Z1047,(R Z5287 u109 109),Z1047,Z1047⟩,⟨Z2105,Z5800,Z2105,Z2105⟩,⟨Z3071,(R Z7265 u75 75),Z3071,Z3071⟩,Z4495⟩,⟨⟨Z1341,Z5488,Z1341,Z1341⟩,⟨Z2273,(R Z6180 u75 75),Z2273,Z2273⟩,⟨Z3451,(R Z7727 u111 111),Z3451,Z3451⟩,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1758,(R (R Z5609 u96 96) u109 109),Z1758,Z1758⟩,⟨(R Z2586 u52 52),Z6723,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3752⟩,⟨⟨(R u65 Z840 65),(R Z5224 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1927,Z5712,Z1927,Z1927⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6920 u77 77),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z4095⟩,⟨⟨Z1100,(R (R Z5423 u93 93) u109 109),Z1100,Z1100⟩,⟨Z2171,(R Z5839 u117 117),Z2171,Z2171⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7497,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,(R Z4631 u109 109)⟩,⟨⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5516 u93 93) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2304,(R Z6264 u77 77),Z2304,Z2304⟩,⟨Z3527,(R Z7771 u95 95),Z3527,Z3527⟩,(R Z4989 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4995,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1469 u61 61),(R Z5523 u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2319 u61 61),(R Z6292 u77 77),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3545,(R (R Z7788 u95 95) u111 111),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5113 u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1764,(R Z5615 u96 96),Z1764,Z1764⟩,⟨(R u116 Z2602 116),Z6740,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3762⟩,⟨⟨(R u65 Z851 65),(R Z5229 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R Z5721 u117 117),Z1937,Z1937⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6928 u77 77),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4131 u84 84)⟩,⟨⟨Z1112,(R Z5429 u93 93),Z1112,Z1112⟩,⟨(R Z2183 u122 122),Z5855,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3202 126),Z7518,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5019,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1574 u15 15),(R Z5545 u93 93),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u126 Z2390 126),Z6452,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3615,Z7845,Z3615,Z3615⟩⟩,⟨⟨(R u90 Z472 90),(R Z5133 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1819,(R Z5638 u96 96),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6802,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3805⟩,⟨⟨Z917,Z5249,Z917,Z917⟩,⟨Z1976,Z5754,Z1976,Z1976⟩,⟨(R u121 Z2957 121),(R Z7005 u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4227⟩,⟨⟨(R u7 Z1148 7),Z5448,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2239 u75 75),(R Z5996 u95 95),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3327,(R Z7591 u28 28),Z3327,Z3327⟩,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5045,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z1695 65),(R Z5567 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6532,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3658⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z5155 u84 84),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R u116 Z1850 116),Z5665,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2745 u61 61),(R Z6840 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3861⟩,⟨⟨Z976,Z5270,Z976,Z976⟩,⟨(R Z2054 u56 56),Z5777,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7169,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4435 u96 96)⟩,⟨⟨(R u121 Z1276 121),Z5471,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2255 12),Z6076,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3388,(R Z7648 u28 28),Z3388,Z3388⟩,Z4954⟩⟩,⟨⟨⟨Z247,(R Z5091 u84 84),Z247,Z247⟩,⟨Z1740,(R (R Z5594 u96 96) u117 117),Z1740,Z1740⟩,⟨(R u121 Z2535 121),Z6652,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3715⟩,⟨⟨(R u80 Z693 80),(R (R Z5188 u84 84) u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1893,(R Z5689 u117 117),Z1893,Z1893⟩,⟨(R u63 Z2842 63),(R Z6866 u111 111),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3883⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5296,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2125 121),(R Z5817 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z3102 116),(R Z7283 u75 75),(R u116 Z3102 116),(R u116 Z3102 116)⟩,(R Z4559 u109 109)⟩,⟨⟨(R Z1364 u28 28),(R Z5495 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,(R Z6208 u75 75),Z2282,Z2282⟩,⟨Z3498,(R (R (R Z7738 u28 28) u95 95) u111 111),Z3498,Z3498⟩,(R (R Z4975 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5002,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u62 Z1504 62),(R Z5527 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2351 62),Z6372,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3578,Z7799,Z3578,Z3578⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5118 u84 84) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1787,(R Z5620 u96 96),Z1787,Z1787⟩,⟨(R Z2634 u52 52),(R (R Z6755 u75 75) u95 95),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3776⟩,⟨⟨Z864,(R Z5235 u96 96),Z864,Z864⟩,⟨Z1949,(R Z5727 u109 109),Z1949,Z1949⟩,⟨(R u57 Z2935 57),Z6965,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4165 u84 84)⟩,⟨⟨(R Z1124 u94 94),(R Z5434 u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2188 u122 122),Z5878,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 Z3229 63),Z7539,(R u63 Z3229 63),(R u63 Z3229 63)⟩,Z4687⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5025 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5551 u93 93) u109 109),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2396 u109 109),Z6472,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3619⟩,⟨⟨Z484,(R (R Z5140 u84 84) u109 109),Z484,Z484⟩,⟨Z1825,(R Z5645 u96 96),Z1825,Z1825⟩,⟨(R u116 Z2700 116),Z6811,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3823⟩,⟨⟨Z938,Z5253,Z938,Z938⟩,⟨(R u7 Z1987 7),Z5759,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z7062 u77 77),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4319 u96 96)⟩,⟨⟨Z1193,Z5454,Z1193,Z1193⟩,⟨Z2243,Z6012,Z2243,Z2243⟩,⟨Z3341,(R Z7596 u28 28),Z3341,Z3341⟩,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5058 u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u65 Z1703 65),(R (R Z5573 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2493 80),(R Z6576 u95 95),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3675⟩,⟨⟨(R Z620 u15 15),(R (R Z5165 u84 84) u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u116 Z1858 116),Z5670,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u62 Z2781 62),(R Z6848 u95 95),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3866⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5275,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u120 Z2070 120),(R Z5790 u109 109),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3034 57),(R Z7219 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4447 u96 96)⟩,⟨⟨(R u90 Z1322 90),Z5476,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2259,(R Z6104 u75 75),Z2259,Z2259⟩,⟨Z3428,(R Z7697 u95 95),Z3428,Z3428⟩,(R Z4958 u109 109)⟩⟩,⟨⟨⟨Z270,(R Z5097 u84 84),Z270,Z270⟩,⟨Z1749,(R (R Z5600 u96 96) u109 109),Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z6688,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3722⟩,⟨⟨(R (R u80 (R (R Z810 u72 72) u76 76) 80) u96 96),Z5212,(R (R u80 (R (R Z810 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z810 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z5696,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6878 u111 111),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z4051 u84 84)⟩,⟨⟨Z1080,Z5305,Z1080,Z1080⟩,⟨Z2147,(R Z5823 u109 109),Z2147,Z2147⟩,⟨(R u116 Z3115 116),(R Z7339 u77 77),(R u116 Z3115 116),(R u116 Z3115 116)⟩,Z4583⟩,⟨⟨(R (R Z1388 u75 75) u95 95),(R (R Z5509 u93 93) u96 96),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨(R Z2291 u76 76),(R Z6232 u75 75),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3509,(R Z7744 u28 28),Z3509,Z3509⟩,(R Z4981 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5006,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u62 Z1516 62),(R (R Z5534 u93 93) u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2360 62),Z6400,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3593,(R Z7812 u111 111),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1799,(R (R Z5626 u96 96) u109 109),Z1799,Z1799⟩,⟨(R u116 Z2642 116),(R Z6767 u77 77),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3783⟩,⟨⟨(R u90 Z895 90),(R (R Z5239 u96 96) u109 109),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1957,(R Z5734 u117 117),Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R Z6983 u95 95),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u7 Z1132 7),(R Z5438 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,Z5960,Z2207,Z2207⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7561 u111 111),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5031 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z1666 1),(R (R Z5555 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2409 63),(R Z6500 u95 95),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3635⟩,⟨⟨(R u12 Z496 12),(R (R Z5144 u84 84) u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1833,(R Z5655 u109 109),Z1833,Z1833⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6828,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3833⟩,⟨⟨Z958,(R Z5260 u109 109),Z958,Z958⟩,⟨(R u7 Z1995 7),(R (R Z5764 u109 109) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7140 u95 95),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4389 u93 93) u109 109)⟩,⟨⟨(R Z1205 u56 56),(R Z5460 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2247,(R Z6036 u75 75),Z2247,Z2247⟩,⟨Z3372,Z7605,Z3372,Z3372⟩,Z4927⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5063 u84 84),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1723,(R (R Z5582 u93 93) u117 117),Z1723,Z1723⟩,⟨(R u80 Z2499 80),(R Z6588 u95 95),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3691⟩,⟨⟨Z652,(R (R Z5170 u84 84) u109 109),Z652,Z652⟩,⟨Z1862,Z5675,Z1862,Z1862⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6853 u95 95) u111 111),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3875⟩,⟨⟨Z1041,Z5283,Z1041,Z1041⟩,⟨(R u57 Z2086 57),Z5796,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),(R (R Z7252 u28 28) u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4463 u96 96)⟩,⟨⟨(R (R u90 Z1338 90) u122 122),(R Z5482 u109 109),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2269,(R Z6160 u111 111),Z2269,Z2269⟩,⟨Z3441,Z7708,Z3441,Z3441⟩,(R (R Z4966 u93 93) u96 96)⟩⟩,⟨⟨⟨Z293,(R (R Z5103 u84 84) u93 93),Z293,Z293⟩,⟨Z1755,(R (R Z5604 u96 96) u117 117),Z1755,Z1755⟩,⟨(R Z2582 u52 52),Z6717,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3738⟩,⟨⟨(R u1 Z823 1),Z5220,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z5709 u109 109),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6905 u75 75),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4083⟩,⟨⟨Z1093,(R Z5420 u93 93),Z1093,Z1093⟩,⟨Z2161,(R Z5830 u109 109),Z2161,Z2161⟩,⟨(R u62 Z3191 62),(R Z7384 u77 77),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4615⟩,⟨⟨(R (R Z1392 u75 75) u95 95),(R (R (R Z5513 u93 93) u96 96) u109 109),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨Z2297,(R Z6252 u77 77),Z2297,Z2297⟩,⟨Z3519,(R Z7762 u28 28),Z3519,Z3519⟩,(R Z4985 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5014,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u63 Z1560 63),(R Z5540 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2367 62),(R Z6416 u95 95),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3610,(R Z7827 u111 111),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z422 65),(R Z5129 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1815 u67 67),(R Z5632 u96 96),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u116 Z2647 116),(R Z6796 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3789⟩,⟨⟨(R u90 Z908 90),(R (R Z5243 u96 96) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1966,Z5741,Z1966,Z1966⟩,⟨(R (R u57 Z2948 57) u61 61),Z6987,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4207⟩,⟨⟨(R u7 Z1141 7),Z5444,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2223,Z5980,Z2223,Z2223⟩,⟨Z3319,Z7584,Z3319,Z3319⟩,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5037,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z1678 1),(R (R Z5561 u93 93) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2454,Z6516,Z2454,Z2454⟩,Z3649⟩,⟨⟨(R u12 Z550 12),(R Z5150 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1845,(R Z5659 u117 117),Z1845,Z1845⟩,⟨(R Z2740 u61 61),Z6832,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3854⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5264 u117 117),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2041,(R Z5770 u117 117),Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z7153,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4413 u93 93)⟩,⟨⟨(R u57 Z1248 57),Z5466,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2251 12),Z6057,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3382,Z7623,Z3382,Z3382⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5071 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1732,(R (R Z5590 u96 96) u109 109),Z1732,Z1732⟩,⟨(R u57 Z2509 57),Z6628,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨Z677,(R Z5178 u84 84),Z677,Z677⟩,⟨Z1871,(R (R Z5683 u109 109) u117 117),Z1871,Z1871⟩,⟨(R u126 Z2816 126),(R Z6860 u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3879⟩,⟨⟨Z1049,(R (R Z5288 u109 109) u117 117),Z1049,Z1049⟩,⟨(R u121 Z2112 121),Z5802,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7267 u75 75),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4523 u109 109)⟩,⟨⟨Z1355,Z5489,Z1355,Z1355⟩,⟨Z2274,(R Z6184 u75 75),Z2274,Z2274⟩,⟨Z3452,(R (R Z7733 u28 28) u95 95),Z3452,Z3452⟩,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5108 u84 84) u93 93),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1759,(R Z5610 u96 96),Z1759,Z1759⟩,⟨(R u116 Z2589 116),Z6724,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3756⟩,⟨⟨(R u65 Z843 65),(R Z5225 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,(R Z5713 u117 117),Z1928,Z1928⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6921 u77 77),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z4099⟩,⟨⟨Z1101,(R Z5424 u93 93),Z1101,Z1101⟩,⟨Z2173,Z5841,Z2173,Z2173⟩,⟨(R u126 Z3195 126),(R Z7503 u95 95),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z1450,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1450,Z1450⟩,⟨Z2310,(R Z6268 u77 77),Z2310,Z2310⟩,⟨Z3528,(R Z7772 u95 95),Z3528,Z3528⟩,Z4991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4997,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1470 u61 61),(R (R Z5524 u93 93) u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2320 u61 61),Z6356,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3572,(R (R Z7791 u95 95) u111 111),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5115 u84 84) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1765,(R (R Z5617 u96 96) u109 109),Z1765,Z1765⟩,⟨(R Z2611 u122 122),Z6741,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3763⟩,⟨⟨(R u65 Z853 65),(R Z5230 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1942,Z5723,Z1942,Z1942⟩,⟨(R u120 Z2924 120),(R Z6950 u95 95),(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨Z1114,(R Z5431 u96 96),Z1114,Z1114⟩,⟨(R Z2185 u122 122),(R Z5858 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3207 126),(R (R Z7522 u28 28) u95 95),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4667⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5021 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1608,(R Z5546 u93 93),Z1608,Z1608⟩,⟨(R u126 Z2391 126),(R Z6460 u95 95),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3616,(R Z7850 u111 111),Z3616,Z3616⟩⟩,⟨⟨Z473,(R (R Z5134 u84 84) u117 117),Z473,Z473⟩,⟨Z1820,(R (R Z5639 u96 96) u117 117),Z1820,Z1820⟩,⟨(R u116 Z2695 116),(R Z6808 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3806⟩,⟨⟨Z919,(R Z5250 u109 109),Z919,Z919⟩,⟨(R u7 Z1981 7),Z5755,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),Z7018,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4235⟩,⟨⟨(R u7 Z1149 7),Z5449,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2240 u75 75) u111 111),Z6000,(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨Z3333,(R Z7592 u28 28),Z3333,Z3333⟩,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5047 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z1698 65),(R (R Z5568 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6536 u28 28) u95 95),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3663⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),(R Z5158 u84 84),(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨(R u116 Z1852 116),Z5666,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2772,(R Z6841 u28 28),Z2772,Z2772⟩,Z3862⟩,⟨⟨Z982,Z5271,Z982,Z982⟩,⟨(R Z2055 u56 56),Z5781,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7203 u75 75),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4439 u96 96) u109 109)⟩,⟨⟨(R u121 Z1277 121),(R Z5473 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,Z6080,Z2256,Z2256⟩,⟨Z3390,(R Z7682 u111 111),Z3390,Z3390⟩,Z4955⟩⟩,⟨⟨⟨Z267,(R Z5092 u84 84),Z267,Z267⟩,⟨Z1743,(R Z5596 u96 96),Z1743,Z1743⟩,⟨(R u121 Z2541 121),(R Z6664 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3716⟩,⟨⟨Z696,(R Z5208 u93 93),Z696,Z696⟩,⟨Z1894,Z5691,Z1894,Z1894⟩,⟨(R u63 Z2843 63),Z6874,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3884⟩,⟨⟨Z1076,Z5298,Z1076,Z1076⟩,⟨(R Z2131 u109 109),(R Z5818 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u116 Z3105 116),(R Z7289 u75 75),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4567⟩,⟨⟨(R Z1365 u28 28),Z5497,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,(R Z6212 u75 75),Z2285,Z2285⟩,⟨Z3501,(R (R Z7740 u28 28) u95 95),Z3501,Z3501⟩,(R Z4977 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5003,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u62 Z1509 62),(R (R Z5528 u93 93) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2354 62),Z6376,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3579,(R Z7800 u111 111),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5119 u84 84) u96 96) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1788,(R (R Z5621 u96 96) u117 117),Z1788,Z1788⟩,⟨(R Z2635 u52 52),(R Z6756 u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3778⟩,⟨⟨Z871,(R Z5236 u96 96),Z871,Z871⟩,⟨Z1950,(R (R Z5728 u109 109) u117 117),Z1950,Z1950⟩,⟨(R u57 Z2937 57),(R Z6973 u95 95),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4167 u84 84)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5435 u96 96) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,(R Z5918 u95 95),Z2189,Z2189⟩,⟨(R u63 Z3231 63),Z7541,(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5027,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5552 u93 93),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2402,Z6476,Z2402,Z2402⟩,Z3620⟩,⟨⟨(R u90 Z485 90),(R Z5141 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1827,(R (R Z5648 u96 96) u117 117),Z1827,Z1827⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6813,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3824⟩,⟨⟨Z940,(R Z5254 u117 117),Z940,Z940⟩,⟨(R u7 Z1990 7),(R Z5761 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z7097 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4351⟩,⟨⟨Z1196,(R Z5456 u109 109),Z1196,Z1196⟩,⟨Z2244,Z6016,Z2244,Z2244⟩,⟨Z3351,(R Z7597 u95 95),Z3351,Z3351⟩,(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5059 u84 84) u93 93),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u65 Z1704 65),(R Z5575 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2495 80),(R Z6580 u95 95),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3677⟩,⟨⟨(R Z621 u15 15),(R (R Z5166 u84 84) u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1859,(R Z5672 u109 109),Z1859,Z1859⟩,⟨(R u62 Z2789 62),(R Z6849 u95 95),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3868⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5278,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u120 Z2073 120),(R Z5791 u109 109),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3046 121),(R Z7223 u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4451 u96 96)⟩,⟨⟨(R u90 Z1328 90),(R Z5477 u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u12 Z2260 12),(R Z6108 u77 77),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3434,(R Z7701 u95 95),Z3434,Z3434⟩,Z4959⟩⟩,⟨⟨⟨Z290,(R (R Z5098 u84 84) u117 117),Z290,Z290⟩,⟨Z1750,(R Z5601 u96 96),Z1750,Z1750⟩,⟨(R Z2556 u117 117),Z6700,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3733⟩,⟨⟨Z811,(R Z5214 u109 109),Z811,Z811⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5698 u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u120 Z2908 120),Z6880,(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z4055⟩,⟨⟨Z1082,(R Z5308 u117 117),Z1082,Z1082⟩,⟨Z2151,(R (R Z5824 u109 109) u117 117),Z2151,Z2151⟩,⟨Z3116,(R (R Z7356 u28 28) u77 77),Z3116,Z3116⟩,Z4595⟩,⟨⟨(R Z1389 u95 95),(R (R Z5510 u93 93) u96 96),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2292 u76 76),(R Z6240 u77 77),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3510,(R Z7749 u28 28),Z3510,Z3510⟩,(R Z4982 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5008 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u62 Z1520 62),(R Z5535 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2362 62),Z6404,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3595,Z7814,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5125 u84 84) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1805,(R (R Z5627 u96 96) u109 109),Z1805,Z1805⟩,⟨(R u116 Z2643 116),(R Z6773 u77 77),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3784⟩,⟨⟨Z897,(R Z5240 u96 96),Z897,Z897⟩,⟨Z1960,Z5736,Z1960,Z1960⟩,⟨(R u57 Z2945 57),Z6984,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4195⟩,⟨⟨(R u7 Z1135 7),(R (R Z5439 u96 96) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,(R Z5964 u75 75),Z2210,Z2210⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7568 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5032 u109 109) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z1668 1),(R Z5557 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2413 63),Z6504,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3642⟩,⟨⟨(R u12 Z503 12),(R Z5146 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1836,Z5656,Z1836,Z1836⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6829 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3835⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5261,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1996 7),(R Z5766 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7141 u95 95),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨(R Z1207 u56 56),Z5462,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2248,(R Z6040 u77 77),Z2248,Z2248⟩,⟨Z3375,Z7607,Z3375,Z3375⟩,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5064 u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1724,(R Z5587 u96 96),Z1724,Z1724⟩,⟨(R u80 Z2500 80),(R (R Z6592 u95 95) u111 111),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3696⟩,⟨⟨Z657,(R Z5173 u84 84),Z657,Z657⟩,⟨(R u116 Z1863 116),Z5678,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6856,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3876⟩,⟨⟨Z1044,(R Z5285 u109 109),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z5797,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R (R Z7260 u75 75) u95 95),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4471⟩,⟨⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5483 u109 109),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2270,Z6168,Z2270,Z2270⟩,⟨Z3443,Z7713,Z3443,Z3443⟩,(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5104 u84 84) u93 93),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1756,(R Z5606 u96 96),Z1756,Z1756⟩,⟨(R Z2584 u52 52),Z6719,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3739⟩,⟨⟨(R u1 Z828 1),(R (R Z5222 u93 93) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1924,Z5710,Z1924,Z1924⟩,⟨(R u120 Z2913 120),(R Z6906 u75 75),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4087⟩,⟨⟨Z1097,(R Z5421 u93 93),Z1097,Z1097⟩,⟨Z2162,(R (R Z5833 u109 109) u117 117),Z2162,Z2162⟩,⟨(R u62 Z3192 62),(R Z7491 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R Z4623 u109 109)⟩,⟨⟨(R (R Z1393 u75 75) u95 95),(R (R Z5514 u93 93) u96 96),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨Z2299,(R (R Z6256 u28 28) u77 77),Z2299,Z2299⟩,⟨Z3524,(R (R Z7763 u28 28) u111 111),Z3524,Z3524⟩,(R Z4986 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5015,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u63 Z1562 63),(R Z5542 u93 93),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u62 Z2368 62),Z6424,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3611,Z7829,Z3611,Z3611⟩⟩,⟨⟨(R (R Z436 u75 75) u77 77),(R (R Z5130 u84 84) u109 109),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5633 u96 96),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u116 Z2649 116),Z6798,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3792⟩,⟨⟨Z909,(R Z5245 u96 96),Z909,Z909⟩,⟨Z1971,Z5745,Z1971,Z1971⟩,⟨(R u121 Z2954 121),Z6988,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4215⟩,⟨⟨(R u7 Z1143 7),Z5445,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2236 u111 111),Z5984,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3321,(R (R Z7588 u28 28) u95 95),Z3321,Z3321⟩,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5038 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z1689 65),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2455,Z6517,Z2455,Z2455⟩,Z3651⟩,⟨⟨(R u12 Z555 12),(R Z5151 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1846,Z5661,Z1846,Z1846⟩,⟨(R Z2741 u61 61),Z6834,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3858⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5266,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z2051 u56 56),Z5772,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z3021 57),Z7154,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4415 u93 93)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5467,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u12 Z2252 12),Z6060,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3384,(R Z7627 u111 111),Z3384,Z3384⟩,Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5088 u84 84) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1734,(R Z5591 u96 96),Z1734,Z1734⟩,⟨(R u57 Z2512 57),Z6632,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨(R Z678 u16 16),(R (R Z5179 u84 84) u117 117),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1879,(R Z5685 u109 109),Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z6862,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3880⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5290 u109 109),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2117 121),Z5805,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7268 u75 75),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4531⟩,⟨⟨Z1358,(R Z5490 u117 117),Z1358,Z1358⟩,⟨Z2276,(R Z6188 u75 75),Z2276,Z2276⟩,⟨Z3454,(R (R Z7734 u28 28) u95 95),Z3454,Z3454⟩,(R (R Z4971 u93 93) u109 109)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5109 u84 84) u93 93),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1760,(R Z5611 u96 96),Z1760,Z1760⟩,⟨(R u116 Z2590 116),Z6725,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3758⟩,⟨⟨(R u65 Z845 65),(R Z5226 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1929,Z5715,Z1929,Z1929⟩,⟨(R u120 Z2920 120),(R Z6924 u77 77),(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z4103⟩,⟨⟨Z1102,(R Z5425 u93 93),Z1102,Z1102⟩,⟨Z2175,(R Z5843 u117 117),Z2175,Z2175⟩,⟨(R u126 Z3197 126),Z7508,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4643 u109 109)⟩,⟨⟨Z1455,(R (R Z5519 u93 93) u96 96),Z1455,Z1455⟩,⟨Z2313,(R Z6272 u77 77),Z2313,Z2313⟩,⟨Z3530,(R Z7777 u95 95),Z3530,Z3530⟩,Z4992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27608 ok27608)
