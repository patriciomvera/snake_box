import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s28069 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 1035927981531652230) (lf 123155772080168) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634004080183119200394) (lf 8412724206189379584058) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407546245291) (lf 7231916391796985692180) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 109960357789828) (lf 119855827861544) (lf 109960357789828) (lf 109960357789828)) (node (lf 91882494649641645491159056) (lf 1053958871507091540) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080978823360118984) (lf 1117009269511618644) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1007715) (lf 7010483408616565243930) (lf 1007715) (lf 1007715))) (node (node (lf 1220629) (lf 981894678989979720) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 1080987063388209192) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 5534689829625983565832) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 8191291208715307974694) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 109955994943512) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 1053962171115716698) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181492323) (lf 7674701293364533772296) (lf 7181492323) (lf 7181492323)) (lf 3195205))) (node (node (node (lf 1138823) (lf 109960223064075) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 136350985846904) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510062301325) (lf 1053954475876499520) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726093) (lf 8191246162823429537812) (lf 15906726093) (lf 15906726093))) (node (node (lf 112710479093893) (lf 116559776374868) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466515) (lf 1117024659453182064) (lf 1466515) (lf 1466515)) (node (lf 1728707) (lf 1053968770332967014) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 828759099197227040) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256524826167014998022) (lf 125358016593927) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581121) (lf 864793394579767354) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 6124994647185017716744) (lf 15101304989) (lf 15101304989)) (node (lf 3424537) (lf 8781532981377116962864) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627843104918) (lf 136350985551896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027628456416746422278) (lf 918836590779252790) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134604257418382426180) (lf 7231790286609372577804) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244369))) (node (node (node (lf 2483134469) (lf 119855827861528) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 1008908581582143546) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 9150666030031676768320) (lf 6375989323) (lf 6375989323)) (node (lf 13503516619794991923246) (lf 7674566193072293806102) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433735) (lf 864791193341919286) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578646) (lf 1080963973643681832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295802005) (lf 9150593986731289870426) (lf 14295802005) (lf 14295802005)) (node (lf 14020074998952721350716) (lf 891803990382395428) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 50031738707987) (lf 1117009264881107028) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 1026926279700283456) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 7231844327605877866504) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 1071971072872398928) (lf 3162407) (lf 3162407))) (node (node (lf 123158188531870) (lf 900825483422728216) (lf 123158188531870) (lf 123158188531870)) (node (lf 44535120437257) (lf 1117004869988712502) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012120989734) (lf 936849886958714892) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3490145))) (node (node (node (lf 581639) (lf 116558702633044) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 1008916278163537992) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412361) (lf 8486484168583169130568) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792661942320) (lf 882806692101259286) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1204243) (lf 1053944576715079738) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 981894675969933352) (lf 16711688377) (lf 16711688377)) (node (lf 1843401) (lf 882796794684669990) (lf 1843401) (lf 1843401)) (node (lf 3482023) (lf 7674638259462424887334) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 1117024658043895920) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 123158993928288) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401323032608) (lf 7231889363602151653384) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522871) (lf 8191291228506517274698) (lf 3522871) (lf 3522871))) (node (node (lf 10773348921001831055364) (lf 131955086458904) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1712329) (lf 954875283671515194) (lf 1712329) (lf 1712329)) (node (lf 16712081637) (lf 828750302298767380) (lf 16712081637) (lf 16712081637)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 100067102130230) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082885) (lf 9150611983537613340730) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411765419) (lf 882806691967041556) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 221195) (lf 131950455947304) (lf 221195) (lf 221195)) (node (lf 132504104607917) (lf 1035947771532460122) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 1053962173263200346) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 7305793443383040573466) (lf 811059) (lf 811059))) (node (node (lf 10182981044251920580612) (lf 1035937874518523976) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11732417495893935505438) (lf 837769597792239670) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 990912328639266970) (lf 6493920521460625080328) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 7674737340853250474026) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 131948911853592) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 1053965469650600032) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181459491) (lf 8191237149027105013768) (lf 7181459491) (lf 7181459491)) (lf 3227975))) (node (node (node (lf 1204363) (lf 10470088728) (lf 1204363) (lf 1204363)) (node (lf 8633913991695816810634) (lf 112162401124406) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854109071898132676) (lf 8634031095177303195712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177901) (lf 8191291198819703324692) (lf 16175177901) (lf 16175177901))) (node (node (lf 918820095354028164) (lf 123156846174304) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12550824099) (lf 109962706092072) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 1117021364139524202) (lf 1744981) (lf 1744981)) (node (lf 206716307161204) (lf 882806692772347936) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12282159251) (lf 126457528238091) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047702560) (lf 981886984891613242) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 8265136760400524181660) (lf 7231799291609604079624) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244315) (lf 891817192172601406) (lf 3244315) (lf 3244315))) (node (node (lf 35736342700049) (lf 954863182198259736) (lf 35736342700049) (lf 35736342700049)) (node (lf 12027736546106338197510) (lf 8412580088802280210486) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676963) (lf 7231799293808627335180) (lf 15906676963) (lf 15906676963)) (lf 3424597))) (node (node (node (lf 4630814725) (lf 128651921014808) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 1116994972639232058) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1026932878649098312) (lf 7449862223) (lf 7449862223)) (node (lf 16175194319) (lf 936831191234150422) (lf 16175194319) (lf 16175194319))) (node (node (lf 1695919) (lf 954863185621057590) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 981886979388424232) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728711) (lf 8634103170363527299168) (lf 1728711) (lf 1728711)) (node (lf 1949918) (lf 936845484885409828) (lf 1949918) (lf 1949918))) (node (node (lf 120407194837147) (lf 1117012563415990362) (lf 120407194837147) (lf 120407194837147)) (node (lf 6644342851) (lf 1116998272247857216) (lf 6644342851) (lf 6644342851)) (node (lf 1827035) (lf 101164196855816) (lf 1827035) (lf 1827035)) (node (lf 3309863) (lf 7674737351848366751806) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 1053947873035026456) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 8486457137089800208438) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 828744804740546580) (lf 16040911015) (lf 16040911015)) (lf 3506533))) (node (node (node (lf 1630343) (lf 123155772399712) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 1080973872201597000) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 8486511190180933402696) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107185) (lf 1071957876451164182) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1812127763) (lf 112163072041024) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 119860458373160) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950549) (lf 5534653800828964536328) (lf 16711950549) (lf 16711950549)) (node (lf 3178761) (lf 891813892429758502) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 102265050841112) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042021443) (lf 131955086950512) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321377) (lf 7674638242969750470664) (lf 15101321377) (lf 15101321377)) (lf 3326269)) (node (node (lf 56628003282983) (lf 1026943867054456856) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 1035940076964331578) (lf 1663051) (lf 1663051)) (node (lf 1117024664420122824) (lf 8191075026037589147668) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3506545)))) (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (node (lf 10994520702000933650442) (lf 13691617436) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849541) (lf 8265042170506912530496) (lf 121509793849541) (lf 121509793849541)) (node (lf 1062978719843958954) (lf 7674701299961603538964) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1269899) (lf 105564659515399) (lf 1269899) (lf 1269899)) (node (lf 131954281685166) (lf 1053965468576858208) (lf 131954281685166) (lf 131954281685166)) (node (lf 6107586627) (lf 1035951073288568928) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 101165807468576) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 1117002667811340360) (lf 10537312389) (lf 10537312389)) (node (lf 12953575599) (lf 954863188104085558) (lf 12953575599) (lf 12953575599)) (node (lf 6241869909) (lf 7305577260705321746440) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 909828291610361904) (lf 3227925) (lf 3227925))) (node (node (lf 12819112095) (lf 109962706092056) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167502018) (lf 1080989266438127716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 8781541966586139164680) (lf 15369789603) (lf 15369789603)) (lf 3457353))) (node (node (node (lf 1597587) (lf 102263641554968) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 1026920781068402742) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 8634085138372831739968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855504637150434525356) (lf 7231817313704694988822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 647185) (lf 128654404042759) (lf 647185) (lf 647185)) (node (lf 12349489300) (lf 123156845821992) (lf 12349489300) (lf 12349489300)) (node (lf 12544308438262509879316) (lf 8634085149367948017748) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007707) (lf 1071957877122252832) (lf 1007707) (lf 1007707))) (node (node (lf 13745439023113) (lf 131955086647408) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389105) (lf 1053944578929672250) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 8191029983444245594120) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178785) (lf 936856486981271620) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164884619280) (lf 1035927976698888216) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503794375) (lf 8855337975369133785142) (lf 15503794375) (lf 15503794375)) (node (lf 129757741859012) (lf 7674566187574735667212) (lf 129757741859012) (lf 129757741859012)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 11544002699) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 1008911880117026880) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 1117004871196672072) (lf 16040730831) (lf 16040730831)) (node (lf 16040943791) (lf 7674593214670058078230) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473613) (lf 1080963975187660854) (lf 3288473613) (lf 3288473613)) (node (lf 855785096552530086) (lf 900825483422728232) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1630359) (lf 9150666049822886068324) (lf 1630359) (lf 1630359)) (node (lf 15973728446) (lf 891820483057057828) (lf 15973728446) (lf 15973728446))) (node (node (lf 120409073901723) (lf 1053965467167572064) (lf 120409073901723) (lf 120409073901723)) (node (lf 13356277955) (lf 1008916279237279816) (lf 13356277955) (lf 13356277955)) (node (lf 1827023) (lf 1071931485487136776) (lf 1827023) (lf 1827023)) (node (lf 3326251) (lf 8781541999571487998020) (lf 3326251) (lf 3326251))) (node (node (lf 12013854883) (lf 1008916274136809496) (lf 12013854883) (lf 12013854883)) (node (lf 114912455614601) (lf 8634085132875273601078) (lf 114912455614601) (lf 114912455614601)) (node (lf 127008828350631) (lf 8191029990041315360788) (lf 127008828350631) (lf 127008828350631)) (lf 3457383))) (node (node (node (lf 22541666230281) (lf 128653330538602) (lf 22541666230281) (lf 22541666230281)) (node (lf 62125695688745) (lf 123158993797216) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396716465226540187664) (lf 8855491107652069310536) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177905) (lf 7674728322658879438870) (lf 16175177905) (lf 16175177905))) (node (node (lf 10134659219) (lf 1053947875249963072) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 128656551526440) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 6493884492663606050824) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 1071957877524906022) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489084556) (lf 123155772080152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940559313576148996) (lf 1026937274816561236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709890896033) (lf 882806691161735176) (lf 123709890896033) (lf 123709890896033)) (lf 3375425)) (node (node (lf 88858040197222780681601030) (lf 1080992560946429976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175328519692063694858) (lf 8043735281518988918842) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136355549855944) (lf 936830091722522644) (lf 136355549855944) (lf 136355549855944)) (lf 3473779)))) (node (node (node (node (lf 1138821) (lf 9059893259) (lf 1138821) (lf 1138821)) (node (lf 102815948431523) (lf 125355869569124) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 981896881838440512) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742821) (lf 8191237155624174780436) (lf 7315742821) (lf 7315742821))) (node (node (lf 1206973497100812292) (lf 109962706640968) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3691405347) (lf 1117018062383415396) (lf 3691405347) (lf 3691405347)) (node (lf 14698586323) (lf 1035953272311824484) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 828753601639006240) (lf 958565) (lf 958565))) (node (node (lf 1237015) (lf 116561923891284) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 1035927981396901942) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 8781316786604770230280) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 7305766433879904206896) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 123156845821976) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172895966150788) (lf 1117019162968784998) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 8781587002582412951560) (lf 15772442819) (lf 15772442819)) (lf 3244363))) (node (node (node (lf 1409359877) (lf 109960223064088) (lf 1409359877) (lf 1409359877)) (node (lf 129754184655018) (lf 900822190525055034) (lf 129754184655018) (lf 129754184655018)) (node (lf 5436465223) (lf 9150611986836148224064) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929839) (lf 828750302432985110) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302667) (lf 131952939163760) (lf 1302667) (lf 1302667)) (node (lf 30239992635415) (lf 112162400288808) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916693) (lf 8855491114249139077204) (lf 14295916693) (lf 14295916693)) (node (lf 1007677) (lf 7674737335355692335136) (lf 1007677) (lf 1007677))) (node (node (lf 1261025489527685128) (lf 981901276059746388) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106115624272048) (lf 112163072344128) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321435) (lf 720650709586149384) (lf 15101321435) (lf 15101321435)) (node (lf 3178789) (lf 936857586492899398) (lf 3178789) (lf 3178789))) (node (node (lf 123708011454621) (lf 1008908577555300376) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 1026932877441138742) (lf 1646665) (lf 1646665)) (node (lf 65427854647335) (lf 7674593209172499939340) (lf 65427854647335) (lf 65427854647335)) (lf 3342687))) (node (node (node (lf 1105927) (lf 109961632866376) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 1116998271174115392) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 8634031099575349706824) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 7305703369191469744150) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 112162669387834) (lf 5435957257) (lf 5435957257)) (node (lf 855784546461073558) (lf 1008911876090232872) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122059885166742) (lf 936823497136144392) (lf 122059885166742) (lf 122059885166742)) (node (lf 3252619) (lf 999913472794427428) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539944263818) (lf 1035953267681312868) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624729795) (lf 1080973873275338824) (lf 13624729795) (lf 13624729795)) (node (lf 53332555735073) (lf 7674593206973476683784) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309873) (lf 7674755370644922777670) (lf 3309873) (lf 3309873))) (node (node (lf 1017911383730471075) (lf 123158993305624) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 114912455598217) (lf 8855491097756464660534) (lf 114912455598217) (lf 114912455598217)) (node (lf 15504023753) (lf 8191048004439824875540) (lf 15504023753) (lf 15504023753)) (lf 3285391))) (node (node (node (lf 79790579942186610048679940) (lf 100064618266664) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62126769446929) (lf 136353133330552) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085556937) (lf 1026937276964044884) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007735) (lf 8191246163922941165590) (lf 1007735) (lf 1007735))) (node (node (lf 10403111059) (lf 112163608395787) (lf 10403111059) (lf 10403111059)) (node (lf 102816283967642) (lf 1053958868151468072) (lf 102816283967642) (lf 102816283967642)) (node (lf 104576584825608357357961290) (lf 7305541231908302716936) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 8191237165519779430438) (lf 3244301) (lf 3244301))) (node (node (lf 2214846491) (lf 11543052312) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 1117009267364134996) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 999900281473581064) (lf 6913040483) (lf 6913040483)) (lf 3506497)) (node (node (lf 127005875298467) (lf 109961632350248) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 8265123232001670463546) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261609034) (lf 7231871355800711905300) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 128653330300968) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478226456714) (lf 8634085135074296856634) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130307900137643) (lf 7305703368091958116372) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 109960357789828) (lf 123154362794024) (lf 109960357789828) (lf 109960357789828)) (node (lf 106114751783085) (lf 1080980469271363668) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898670284) (lf 1008926176989413466) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007699) (lf 7674566195271317061658) (lf 1007699) (lf 1007699))) (node (node (lf 46730922074131) (lf 981894679258415176) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738356211759) (lf 1053967664244621352) (lf 35738356211759) (lf 35738356211759)) (node (lf 999920078253867210) (lf 5903624711100845686792) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 828759099868315690) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 13690535960) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 1080983768879988826) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024067) (lf 7305793433487435923464) (lf 6913024067) (lf 6913024067)) (lf 3342661))) (node (node (node (lf 1204359) (lf 116557292929035) (lf 1204359) (lf 1204359)) (node (lf 129205167022243) (lf 837769596718497846) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323533) (lf 1080976073640771648) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726061) (lf 8781541973183208931348) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552835717) (lf 116559776407636) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 100067101294632) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 1080990368097239142) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 7231916398394055458848) (lf 2039929) (lf 2039929))) (node (node (lf 10256632912558071889926) (lf 125358016880740) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35738356162593) (lf 900822191598796858) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832804045) (lf 6493929528659879837704) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 7674737344151785357360) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 864791188308672536) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 8412553067204515938358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604257418382426148) (lf 7305577262904345001996) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3342673))) (node (node (node (lf 4630618117) (lf 123154362794008) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 1026922980091658298) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 954875284611039304) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 747680004066017302) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695879) (lf 900819990092513334) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 864793387331960872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510330671253) (lf 8855464095949909688410) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 936839987327189028) (lf 1941725) (lf 1941725))) (node (node (lf 10404224882845061103626) (lf 1117009265149542484) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4765294659) (lf 1035933478955040832) (lf 4765294659) (lf 4765294659)) (node (lf 15101321423) (lf 7305631303900850290696) (lf 15101321423) (lf 15101321423)) (node (lf 3211559) (lf 7305793463174249873470) (lf 3211559) (lf 3211559))) (node (node (lf 123158188531868) (lf 112163071459352) (lf 123158188531868) (lf 123158188531868)) (node (lf 1477224663142154308) (lf 8043735279319965663286) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040911075) (lf 7305793435686459179020) (lf 16040911075) (lf 16040911075)) (lf 3514795))) (node (node (node (lf 1122439) (lf 116558702665812) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 1026930676673052744) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434569) (lf 8634058121173113978952) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792527724592) (lf 891813891356016662) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1543675923) (lf 1080966174210916410) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 1008916274136809512) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040033) (lf 936856482484977732) (lf 2040033) (lf 2040033)) (node (lf 3514795) (lf 8781442903887011250214) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230805) (lf 10469310488) (lf 121506572230805) (lf 121506572230805)) (node (lf 8338874188302428700867) (lf 125358017183844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321437) (lf 828759097586614280) (lf 15101321437) (lf 15101321437)) (lf 3359035)) (node (node (lf 10773348921001831055364) (lf 1026937269984591896) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399305) (lf 981896881435787322) (lf 14027399305) (lf 14027399305)) (node (lf 16175112393) (lf 7231844334202947633172) (lf 16175112393) (lf 16175112393)) (lf 3441009)))) (node (node (node (node (lf 286731) (lf 3391869) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 102266125385786) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 918844288031850560) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071986469458690250) (lf 891813891221798932) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 352267) (lf 136348502523944) (lf 352267) (lf 352267)) (node (lf 105564995961004) (lf 1053962170041974874) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107603027) (lf 1080983771027472474) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 7674728324857902694426) (lf 679987) (lf 679987))) (node (node (lf 1243039678052057092) (lf 1053952273028038728) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11732417495893667069982) (lf 864791195556511798) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999919527894007962) (lf 828743704423596040) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 855785096081817648) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 100067101294616) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 1080987067414872160) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 8781532959386884407304) (lf 15504023779) (lf 15504023779)) (lf 3260743))) (node (node (node (lf 1335435) (lf 9060024344) (lf 1335435) (lf 1335435)) (node (lf 8633913990596238000266) (lf 954863187030343734) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8117504253868195217548) (lf 8412697187890150195264) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 8781587009179482718228) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 125355869110283) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824083) (lf 13691617320) (lf 12550824083) (lf 12550824083)) (node (lf 51132995625029) (lf 1117024662674407536) (lf 51132995625029) (lf 51132995625029)) (node (lf 25233924212) (lf 891813892027105312) (lf 25233924212) (lf 25233924212))) (node (node (lf 12282224791) (lf 128656551764074) (lf 12282224791) (lf 12282224791)) (node (lf 11806208975238779502624) (lf 1008908582655885370) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1826911) (lf 7305586267904576503816) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 909831590682116158) (lf 3277083) (lf 3277083))) (node (node (lf 53328528744465) (lf 981884780365135896) (lf 53328528744465) (lf 53328528744465)) (node (lf 13490512067) (lf 9150449851752004452406) (lf 13490512067) (lf 13490512067)) (node (lf 15369789637) (lf 7305586270103599759372) (lf 15369789637) (lf 15369789637)) (lf 3473749))) (node (node (node (lf 9463472261) (lf 131950455947288) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 900825489059938368) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 1035940077903855688) (lf 14027448523) (lf 14027448523)) (node (lf 16175194287) (lf 828753600967917590) (lf 16175194287) (lf 16175194287))) (node (node (lf 927837191354269830) (lf 981884783385329718) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 101717107859607) (lf 1026922976333217832) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728663) (lf 8855464099248444571744) (lf 1728663) (lf 1728663)) (node (lf 1949886) (lf 104465953177636) (lf 1949886) (lf 1949886))) (node (node (lf 102814874558611) (lf 1026943869403299936) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 112163609215048) (lf 5033746499) (lf 5033746499)) (node (lf 14967070879) (lf 882780298319003656) (lf 14967070879) (lf 14967070879)) (node (lf 3162411) (lf 7453376426261984362564) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 1080969471201902616) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 8265123229802647207990) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 7231799298206673846292) (lf 15503777959) (lf 15503777959)) (lf 3359079))) (node (node (node (lf 1122313) (lf 123155772432480) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651750) (lf 1117002669220626504) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843385361) (lf 8634085142770878251080) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194321) (lf 7305766419586253045782) (lf 16175194321) (lf 16175194321))) (node (node (lf 3422740499) (lf 954868683179196480) (lf 3422740499) (lf 3422740499)) (node (lf 94905178124558541550665770) (lf 123158993305640) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711852233) (lf 5903588682303826657288) (lf 16711852233) (lf 16711852233)) (node (lf 3211529) (lf 909828290939273254) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 105563585773592) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042054213) (lf 136353133461624) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025113761) (lf 8191147077034557440008) (lf 123710025113761) (lf 123710025113761)) (lf 3277119)) (node (node (lf 56628540153895) (lf 1035953265466703896) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 1053954475473846330) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549855972) (lf 747678904554389524) (lf 136355549855972) (lf 136355549855972)) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 3506557) (lf 548899) (lf 548899)) (node (lf 10994736874783047434250) (lf 116559776546900) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130305886871749) (lf 8633977051981774651456) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071985919098699946) (lf 7305793440084505690132) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1400971) (lf 105564659515403) (lf 1400971) (lf 1400971)) (node (lf 131954281685164) (lf 1080987066341130336) (lf 131954281685164) (lf 131954281685164)) (node (lf 6107586579) (lf 1053965471798083680) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 882793492458536992) (lf 1728691) (lf 1728691))) (node (node (lf 14295474325) (lf 116561923440647) (lf 14295474325) (lf 14295474325)) (node (lf 12953575583) (lf 981884785868357686) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 7453151213295266594824) (lf 6510321749) (lf 6510321749)) (node (lf 3277077) (lf 936849889374634032) (lf 3277077) (lf 3277077))) (node (node (lf 14966595743) (lf 13691617304) (lf 14966595743) (lf 14966595743)) (node (lf 7822338331541218279556) (lf 1117018063457157220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 7674755336560062316552) (lf 15772475619) (lf 15772475619)) (lf 3490121))) (node (node (node (lf 1597603) (lf 105557411430407) (lf 1597603) (lf 1597603)) (node (lf 130303739125901) (lf 1053942378832674870) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 8486529200181396406336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 7305604289999667413014) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 128654404280426) (lf 647179) (lf 647179)) (node (lf 1458324) (lf 126455380754472) (lf 1458324) (lf 1458324)) (node (lf 12544308434414017740820) (lf 9150593983432754987092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007675) (lf 7305793446681575456800) (lf 1007675) (lf 1007675))) (node (node (lf 18143619768329) (lf 131955086680176) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389089) (lf 1080966176693944378) (lf 106115691389089) (lf 106115691389089)) (node (lf 1576312652513787934) (lf 7231817306008113594376) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3211553) (lf 999906881764573252) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972919787536) (lf 1080963973643681816) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503777987) (lf 954875283403079734) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 936825693676011532) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 13221601413) (lf 100066028216374) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 1026926278626541632) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 8043735289215570313288) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 8191102048734865047574) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 1080963975456096310) (lf 5435957261) (lf 5435957261)) (node (lf 855785096552530070) (lf 112163071459368) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14967005383) (lf 9150666053121420951658) (lf 14967005383) (lf 14967005383)) (node (lf 3162371) (lf 936856480001851428) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868947) (lf 1053965465221333003) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 1026930677746794568) (lf 13624713411) (lf 13624713411)) (node (lf 1826975) (lf 828753600028393480) (lf 1826975) (lf 1826975)) (node (lf 3178801) (lf 7674755369545411149892) (lf 3178801) (lf 3178801))) (node (node (lf 15235080355) (lf 1035937872303685656) (lf 15235080355) (lf 15235080355)) (node (lf 1646791) (lf 8634103147273783115830) (lf 1646791) (lf 1646791)) (node (lf 1071983720075411622) (lf 7231817312605183361044) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391851))) (node (node (node (lf 40133852274697) (lf 131951865421936) (lf 40133852274697) (lf 40133852274697)) (node (lf 62126769446959) (lf 125358017052772) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473473078771728) (lf 9150639012831959007304) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507057660081) (lf 8191237156723686408214) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403094675) (lf 1116998269764829248) (lf 10403094675) (lf 10403094675)) (node (lf 104466155454634) (lf 131955086458920) (lf 104466155454634) (lf 104466155454634)) (node (lf 51133398278171) (lf 828739306377019400) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326217) (lf 7305766428382346068006) (lf 3326217) (lf 3326217))) (node (node (lf 990878240020267148) (lf 125354795368472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910847266820) (lf 1035944474071318612) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15101206689) (lf 891813890416492552) (lf 15101206689) (lf 15101206689)) (lf 3408193)) (node (node (lf 88859811084653856798556166) (lf 11544002600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 8412670162993851039802) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549839560) (lf 999880487445233684) (lf 136355549839560) (lf 136355549839560)) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 10470088715) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 126455381196902) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301381) (lf 1008918479602712640) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194661) (lf 8781532965983954173972) (lf 7584194661) (lf 7584194661))) (node (node (lf 1206973497100812292) (lf 13691617415) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1499315) (lf 1117019161895043174) (lf 1499315) (lf 1499315)) (node (lf 14295916739) (lf 1053967670821339236) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 7231871362397781671968) (lf 958549) (lf 958549))) (node (node (lf 30238247673875) (lf 119860458741850) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819292335) (lf 1053942379906416694) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 5682272789415183171592) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 7305793455477668479024) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 125355869110296) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167501956) (lf 1080992564973011050) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 5903624713299868942348) (lf 15772442787) (lf 15772442787)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 109960491499544) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907596) (lf 112162669559866) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 9150620994035402981440) (lf 6376005711) (lf 6376005711)) (node (lf 62129856897103) (lf 7010483406417541988374) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433739) (lf 131952939196528) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 954863182198259752) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 9150639019429028773972) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 8191246169420499304480) (lf 893021) (lf 893021))) (node (node (lf 1261025489527668744) (lf 1008922873824018516) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115624272032) (lf 954868685662224448) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025195679) (lf 6125039683181291503624) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195173) (lf 999907981276201030) (lf 3195173) (lf 3195173))) (node (node (lf 105563922088092) (lf 1026922976333217816) (lf 105563922088092) (lf 105563922088092)) (node (lf 44535120453701) (lf 1035940076695896118) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219142) (lf 7305703363693911605260) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375457))) (node (node (node (lf 73735) (lf 109961632899144) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 112163609083976) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 8855392028460266979400) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 7674638250666331865110) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 112162669420602) (lf 3288604689) (lf 3288604689)) (node (lf 12953526455) (lf 1026926274868150312) (lf 12953526455) (lf 12953526455)) (node (lf 1843413) (lf 936823497538797576) (lf 1843413) (lf 1843413)) (node (lf 3318163) (lf 828755801064947750) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 1080989263955099748) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161600707) (lf 1117002670294368328) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457348688) (lf 8191102041038283653128) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359031) (lf 8191264204709729747014) (lf 3359031) (lf 3359031))) (node (node (lf 55528088969251) (lf 125358016593944) (lf 55528088969251) (lf 55528088969251)) (node (lf 1646789) (lf 918844287629197370) (lf 1646789) (lf 1646789)) (node (lf 16712081639) (lf 720657306655916052) (lf 16712081639) (lf 16712081639)) (lf 3309935))) (node (node (node (lf 79791760533807327459983364) (lf 109960223064104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11215908654132681310224) (lf 981901277469032532) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 132505178579145) (lf 1035944476218802260) (lf 132505178579145) (lf 132505178579145)) (node (lf 974947) (lf 7674755344256643710998) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 112163608944712) (lf 12013723795) (lf 12013723795)) (node (lf 4362575931) (lf 1080980466318344232) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608357357961242) (lf 7453115184498247565320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260685) (lf 7453376409769309945894) (lf 3260685) (lf 3260685))) (node (node (lf 2214846487) (lf 100059182333976) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 1008926174841929818) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 1071957875511640072) (lf 7181475939) (lf 7181475939)) (lf 3522881)) (node (node (lf 819750800901554310) (lf 13691486248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206375243971) (lf 8412697184591615311930) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288176133265261609002) (lf 7305658332095684329492) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3424633))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 131951865233448) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 8634103149472806371386) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962059) (lf 7453277320681902964756) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 13422895238) (lf 125353386082344) (lf 13422895238) (lf 13422895238)) (node (lf 132503030849709) (lf 1117009266290393172) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898670280) (lf 1026940575498928218) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1007667) (lf 828753601236353050) (lf 1007667) (lf 1007667))) (node (node (lf 46730922074117) (lf 1008916276754251848) (lf 46730922074117) (lf 46730922074117)) (node (lf 35738356211743) (lf 1080992560946429992) (lf 35738356211743) (lf 35738356211743)) (node (lf 999920078253867162) (lf 666607514057605128) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 891813892698193962) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 116553870016536) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 1117012565899018330) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913024035) (lf 7453367386077380771848) (lf 6913024035) (lf 6913024035)) (lf 3162439))) (node (node (node (lf 1335431) (lf 119855827861515) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 864791194482769974) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793800333) (lf 1117004870659801152) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177957) (lf 7674755343157132083220) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552966797) (lf 119858311290970) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 102266124582952) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1117019165116268646) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161204) (lf 7305703374689027883040) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256632915856673923078) (lf 125358016593931) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 35738221944865) (lf 112162669690938) (lf 35738221944865) (lf 35738221944865)) (node (lf 14832803997) (lf 828744803935240200) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 8191246178216592326704) (lf 3162395) (lf 3162395))) (node (node (lf 35736342749209) (lf 900819985864507416) (lf 35736342749209) (lf 35736342749209)) (node (lf 12027736542807803314182) (lf 918839889314185270) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134604253569890156580) (lf 7453151215494289850380) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342675))) (node (node (node (lf 2483200005) (lf 125353386082328) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 1053944577855930426) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 981896882375311432) (lf 6375989319) (lf 6375989319)) (node (lf 16175194347) (lf 101165136379926) (lf 16175194347) (lf 16175194347))) (node (node (lf 1433759) (lf 112162400952374) (lf 1433759) (lf 1433759)) (node (lf 105015777091763) (lf 112162668757032) (lf 105015777091763) (lf 105015777091763)) (node (lf 990909030104334484) (lf 9150612001129799385178) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1933532) (lf 101166881308708) (lf 1933532) (lf 1933532))) (node (node (lf 10404368998033136959498) (lf 1008926172358901850) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033730115) (lf 1053947877464555584) (lf 5033730115) (lf 5033730115)) (node (lf 15101321375) (lf 7674566185375712411656) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 7674728344649111994430) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 954868679756480536) (lf 1335331) (lf 1335331)) (node (lf 1477224663142137864) (lf 8265096208204882935862) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15504007367) (lf 7674728317161321299980) (lf 15504007367) (lf 15504007367)) (lf 3391845))) (node (node (node (lf 1237127) (lf 119857237516378) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 1035937875927810120) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192783) (lf 8855419050058031251528) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194349) (lf 909828289865531414) (lf 16175194349) (lf 16175194349))) (node (node (lf 1812111379) (lf 1116994971229945914) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 1053952271081603112) (lf 1531963) (lf 1531963)) (node (lf 2040009) (lf 936856482887630916) (lf 2040009) (lf 2040009)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567))) (node (node (lf 88521223348365) (lf 11544002584) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 126457528811622) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 7231916385199915925512) (lf 123710025212113) (lf 123710025212113)) (lf 3391803)) (node (node (lf 30239321546787) (lf 1035944469373550616) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027399305) (lf 1008918479200059450) (lf 14027399305) (lf 14027399305)) (node (lf 16711983305) (lf 7305631310497920057364) (lf 16711983305) (lf 16711983305)) (lf 3457393)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 58827831894059) (lf 105564660269120) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323595) (lf 7822320312737077985344) (lf 130306155323595) (lf 130306155323595)) (node (lf 1071986469458690218) (lf 936849887495585812) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 614411) (lf 100067101294603) (lf 614411) (lf 614411)) (node (lf 131953275027628) (lf 1117012564825276506) (lf 131953275027628) (lf 131953275027628)) (node (lf 5704933443) (lf 1117012568046501978) (lf 5704933443) (lf 5704933443)) (node (lf 111830139851395718072385586) (lf 747685501624156192) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537312403) (lf 1080973870792310856) (lf 10537312403) (lf 10537312403)) (node (lf 12953575611) (lf 900819992575541302) (lf 12953575611) (lf 12953575611)) (node (lf 1810525) (lf 7010429355525432049672) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 882806693846089776) (lf 3178773) (lf 3178773))) (node (node (lf 10805829787) (lf 102266124582936) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 1117015864433901664) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 7674737322161552801800) (lf 15772459235) (lf 15772459235)) (lf 3293511))) (node (node (node (lf 1597579) (lf 11543830552) (lf 1597579) (lf 1597579)) (node (lf 8633913991695749628042) (lf 981884784794615862) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707800064226900869260) (lf 8412724209487914467392) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 5903651740395191353366) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 126455381024870) (lf 253969) (lf 253969)) (node (lf 12416606357) (lf 116559775957032) (lf 12416606357) (lf 12416606357)) (node (lf 46734814781461) (lf 8634058127770183745620) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039993) (lf 936849888300892192) (lf 2039993) (lf 2039993))) (node (node (lf 819742003734659206) (lf 128656551526411) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047604256) (lf 1026922981165400122) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690034767) (lf 7453160220494521352200) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 936853188446388286) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293657) (lf 1008906378532012056) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007083520195) (lf 918844287360761910) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307497681093) (lf 7674521151578461880332) (lf 130307497681093) (lf 130307497681093)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 136348502523928) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 112163072213056) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 1053954476413370440) (lf 14027448519) (lf 14027448519)) (node (lf 16040943847) (lf 7231871356900223533078) (lf 16040943847) (lf 16040943847))) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 1053944574500093992) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827015) (lf 8855491120846208843872) (lf 1827015) (lf 1827015)) (node (lf 1818814) (lf 108863999754276) (lf 1818814) (lf 1818814))) (node (node (lf 120407060603027) (lf 1035951068658057312) (lf 120407060603027) (lf 120407060603027)) (node (lf 5570617411) (lf 954873083708735560) (lf 5570617411) (lf 5570617411)) (node (lf 14967070927) (lf 891787497707962376) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 7674737355146901635140) (lf 3195179) (lf 3195179))) (node (node (lf 6644097059) (lf 112163608395800) (lf 6644097059) (lf 6644097059)) (node (lf 14027399367) (lf 8412697182392592056374) (lf 14027399367) (lf 14027399367)) (node (lf 131407143526599) (lf 7305586274501646270484) (lf 131407143526599) (lf 131407143526599)) (lf 3408231))) (node (node (node (lf 22541666164741) (lf 126454307283046) (lf 22541666164741) (lf 22541666164741)) (node (lf 1450033) (lf 116561924030548) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 8855446071655795523656) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194289) (lf 7305793441184017317910) (lf 16175194289) (lf 16175194289))) (node (node (lf 5570224147) (lf 981890280943468608) (lf 5570224147) (lf 5570224147)) (node (lf 94905178124558541550665754) (lf 125358016593960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950537) (lf 630578717038575624) (lf 16711950537) (lf 16711950537)) (node (lf 3227913) (lf 936849888703545382) (lf 3227913) (lf 3227913))) (node (node (lf 720662262378037388) (lf 109961632350232) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021381) (lf 981901278542774356) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101305041) (lf 8781442887394336833544) (lf 15101305041) (lf 15101305041)) (lf 3309887)) (node (node (lf 56628003266595) (lf 1053967664244621336) (lf 56628003266595) (lf 56628003266595)) (node (lf 12175256455500754599946) (lf 1080976073238118458) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131956832239816) (lf 792714901499183124) (lf 131956832239816) (lf 131956832239816)) (lf 3391859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 119858311430234) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 8855337980866691924032) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 7453367392674450538516) (lf 1941613) (lf 1941613))) (node (node (lf 1663115) (lf 105564660129856) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 1117015863360159840) (lf 1466419) (lf 1466419)) (node (lf 12470404363979179180050) (lf 1080987069562355808) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 15168323762) (lf 891800691847495712) (lf 15168323762) (lf 15168323762))) (node (node (lf 14295408773) (lf 116561923858516) (lf 14295408773) (lf 14295408773)) (node (lf 12819325111) (lf 1008906383632629814) (lf 12819325111) (lf 12819325111)) (node (lf 15101305051) (lf 7674512142180183867400) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 999900284157935664) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 116559775957016) (lf 10671579287) (lf 10671579287)) (node (lf 8412634141899923931268) (lf 1053968768185483366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 8191264170624869285896) (lf 15504007363) (lf 15504007363)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 105562176487448) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1080963976596946998) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 8634103152771341254720) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 7674539171474529533974) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385055) (lf 128654404042763) (lf 385055) (lf 385055)) (node (lf 1507476) (lf 128654404042792) (lf 1507476) (lf 1507476)) (node (lf 12544308438262509764628) (lf 8855464092651374805076) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007725) (lf 7674728328156437577760) (lf 1007725) (lf 1007725))) (node (node (lf 18143619751945) (lf 136353133158520) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691323553) (lf 1116994973712973882) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321435) (lf 7305604282303086018568) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 1071964475802632260) (lf 3244321) (lf 3244321))) (node (node (lf 123705863954589) (lf 900822184887795736) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503843527) (lf 981896881167351862) (lf 15503843527) (lf 15503843527)) (node (lf 56631493189671) (lf 828753600296828940) (lf 56631493189671) (lf 56631493189671)) (lf 3277151))) (node (node (node (lf 13221666949) (lf 102265051471930) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 1053947876390813760) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 8265096218100487585864) (lf 14966972619) (lf 14966972619)) (node (lf 16040911023) (lf 7305676347593705472022) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731785) (lf 1116992772206690358) (lf 2214731785) (lf 2214731785)) (node (lf 828762948696850582) (lf 954868679756480552) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14967005335) (lf 666607519493423112) (lf 14967005335) (lf 14967005335)) (node (lf 3195139) (lf 936857579513495588) (lf 3195139) (lf 3195139))) (node (node (lf 6862900449933387776138) (lf 1080987064931844192) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161584323) (lf 1035937877001551944) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 7231871349203642138632) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 8191291225207982391364) (lf 3211569) (lf 3211569))) (node (node (lf 12013887651) (lf 1053952271081603096) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 8855464076158700388406) (lf 13490512009) (lf 13490512009)) (node (lf 16175128805) (lf 7305604288900155785236) (lf 16175128805) (lf 16175128805)) (lf 3441003))) (node (node (node (lf 40134926016521) (lf 136349911933048) (lf 40134926016521) (lf 40134926016521)) (node (lf 62126769446953) (lf 128656551936106) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573325) (lf 981901280690258004) (lf 123709085573325) (lf 123709085573325)) (node (lf 16174948529) (lf 7453376400973216923670) (lf 16174948529) (lf 16174948529))) (node (node (lf 12013707411) (lf 112163608395783) (lf 12013707411) (lf 12013707411)) (node (lf 104466155454618) (lf 136353133035560) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232909905995) (lf 7010393326728413020168) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178765) (lf 7305793449980110340134) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489035404) (lf 128653330300952) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 112713432342723) (lf 1053958872580833364) (lf 112713432342723) (lf 112713432342723)) (node (lf 1013431976714698912) (lf 909828288926007304) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440961)) (node (node (lf 88859811120685952419553286) (lf 100066027552808) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 8634031091878768312378) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 6494001592850987663380) (lf 1925227) (lf 1925227)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 9060024331) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 128654404452458) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 1026932878112227392) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177963) (lf 7453376399873705295892) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206973497100812292) (lf 13691617419) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1532083) (lf 1080992563899269226) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 1080989268585611364) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 7305658338692754096160) (lf 8121147495) (lf 8121147495))) (node (node (lf 30238650343447) (lf 119860458774618) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 1080963977670688822) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 5903633718300100444168) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 7674728336952530599984) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 128654404042776) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 1117021361992040554) (lf 56629748359235) (lf 56629748359235)) (node (lf 8634112179769926238370) (lf 6124985642184786214924) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 13691314200) (lf 4630585349) (lf 4630585349)) (node (lf 129753983303820) (lf 954865386053599290) (lf 129753983303820) (lf 129753983303820)) (node (lf 7449747535) (lf 8855491103254022799424) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 7231844335302459260950) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 136350985674872) (lf 1695883) (lf 1695883)) (node (lf 65424633159703) (lf 981884780365135912) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804037) (lf 9150666041026793046100) (lf 14832804037) (lf 14832804037)) (node (lf 892989) (lf 7674755349754201849888) (lf 892989) (lf 892989))) (node (node (lf 1269787) (lf 1035944471588290644) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 981890283426496576) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321423) (lf 6493974564656153624584) (lf 15101321423) (lf 15101321423)) (node (lf 3227941) (lf 1071965575314260038) (lf 3227941) (lf 3227941))) (node (node (lf 123156108132508) (lf 1053944574500093976) (lf 123156108132508) (lf 123156108132508)) (node (lf 40136939708425) (lf 1053954475205410870) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219110) (lf 7674638245168773726220) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408225))) (node (node (node (lf 188423) (lf 13691486343) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 954873082634993736) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 8265123239698251857992) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792662171728) (lf 8781442895090918227990) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5436088337) (lf 981886982408585274) (lf 5436088337) (lf 5436088337)) (node (lf 16711622839) (lf 1080969471201902632) (lf 16711622839) (lf 16711622839)) (node (lf 1745097) (lf 936830094205911060) (lf 1745097) (lf 1745097)) (node (lf 3326211) (lf 828759099599880230) (lf 3326211) (lf 3326211))) (node (node (lf 88521223397525) (lf 1080990363466727526) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 116561924161620) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457348640) (lf 6494019600652427411464) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408183) (lf 8191291226307494019142) (lf 3408183) (lf 3408183))) (node (node (lf 55528088969221) (lf 126457528238104) (lf 55528088969221) (lf 55528088969221)) (node (lf 13490495625) (lf 8043681238323460374586) (lf 13490495625) (lf 13490495625)) (node (lf 16175128777) (lf 6125039689778361270292) (lf 16175128777) (lf 16175128777)) (lf 3342703))) (node (node (node (lf 79791760605864921497911300) (lf 13691314216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11216124826914795094032) (lf 1008922875233304660) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353741) (lf 1053958874728317012) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 8191291199919214952470) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 954873081225707592) (lf 12013756563) (lf 12013756563)) (node (lf 173727132655674) (lf 1026943867054456872) (lf 173727132655674) (lf 173727132655674)) (node (lf 122610245066955) (lf 7674476113383164837896) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 7674737338654227218470) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 102258474024984) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 1026940573351444570) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806339) (lf 7231979435594699227144) (lf 6778806339) (lf 6778806339)) (lf 3547567)) (node (node (lf 1035923583015338118) (lf 116558702215208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 8634058113476532584506) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288167125515646877738) (lf 7674593213570546450452) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3449251))))) (node (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 26940786663433) (lf 136349911810088) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 8855464078357723643962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962027) (lf 7674638249566820237332) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 106507) (lf 126452897726504) (lf 106507) (lf 106507)) (node (lf 132504104607919) (lf 1008926173768187994) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898653896) (lf 1035947774753685594) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 811091) (lf 936849887898239002) (lf 811091) (lf 811091))) (node (node (lf 1243006692703223812) (lf 1026930675263766600) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638576148527) (lf 1117024657037197352) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253801626) (lf 6124985639985762959368) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260687) (lf 7305793452179133595690) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 123151745089560) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 1026943871886327904) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181459523) (lf 7674728314962298044424) (lf 7181459523) (lf 7181459523)) (lf 3211591))) (node (node (node (lf 1597575) (lf 123154362793995) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 900819991501799478) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 8412670166292385923136) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 8191264177221939052564) (lf 16175177933) (lf 16175177933))) (node (node (lf 774704907278172292) (lf 123156846141536) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 105564659515432) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1080992567120494698) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161204) (lf 855785095008075808) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256632915856606773254) (lf 126457528508518) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1441187619047702576) (lf 954865387127341114) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 7010438362724686807048) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 8781541988576371720240) (lf 3195163) (lf 3195163))) (node (node (lf 53328528793625) (lf 112162400288792) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736546106405347334) (lf 8265006136212335362102) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134604257418382180388) (lf 7674512144379207122956) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391829))) (node (node (node (lf 4630683653) (lf 126452897726488) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 1080966175620202554) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1008918480139583560) (lf 7449731143) (lf 7449731143)) (node (lf 16175194343) (lf 891795194289356822) (lf 16175194343) (lf 16175194343))) (node (node (lf 1695903) (lf 112162400985142) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 954865381221548072) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 8855491117547673960538) (lf 1827027) (lf 1827027)) (node (lf 16040845503) (lf 891809487940616228) (lf 16040845503) (lf 16040845503))) (node (node (lf 102815008792731) (lf 1080983766396960858) (lf 102815008792731) (lf 102815008792731)) (node (lf 5570601027) (lf 1080969475228827712) (lf 5570601027) (lf 5570601027)) (node (lf 14967070927) (lf 8191075019440519381000) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 8191237178713918963774) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 1008911876090232856) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 8412670160794827784246) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 7674737324360576057356) (lf 16040911047) (lf 16040911047)) (lf 3424613))) (node (node (node (lf 1368199) (lf 119857237549146) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 1053952274437324872) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 9150566955237920948296) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 936849887629803542) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3422724115) (lf 900825487650652224) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399019) (lf 116561923440680) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101239497) (lf 5460866824533992112136) (lf 15101239497) (lf 15101239497)) (node (lf 3383707) (lf 882806693175001126) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682645) (lf 100066027552792) (lf 121506840682645) (lf 121506840682645)) (node (lf 46734143692867) (lf 128656552067178) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101321425) (lf 7305703361494888349704) (lf 15101321425) (lf 15101321425)) (lf 3473723)) (node (node (lf 30239724216359) (lf 1053958868151468056) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646729) (lf 1026932877709574202) (lf 1646729) (lf 1646729)) (node (lf 16712081609) (lf 7674566191972782178324) (lf 16712081609) (lf 16712081609)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 58827831861283) (lf 109962706780232) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082829) (lf 8043681241621995257920) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986469458493610) (lf 7305766418486741418004) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1155211) (lf 100067101990966) (lf 1155211) (lf 1155211)) (node (lf 1080969475564880044) (lf 1026943870812586080) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5704933395) (lf 1026943874033811552) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 792721498568949792) (lf 1859795) (lf 1859795))) (node (node (lf 14295408787) (lf 1080973871060746312) (lf 14295408787) (lf 14295408787)) (node (lf 12953575607) (lf 112162401255478) (lf 12953575607) (lf 12953575607)) (node (lf 6510321755) (lf 7231790284410349322248) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 891813893100847152) (lf 3195157) (lf 3195157))) (node (node (lf 10805829783) (lf 105564659515416) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182341) (lf 1053967668673855588) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 8191246156226359771144) (lf 15369789635) (lf 15369789635)) (lf 3342663))) (node (node (node (lf 1335443) (lf 100064618266648) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 1008906382558887990) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 8486511185782886891584) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 7010456384819777716246) (lf 15906480301) (lf 15906480301))) (node (node (lf 385041) (lf 126455380754443) (lf 385041) (lf 385041)) (node (lf 1507506) (lf 119858310889512) (lf 1507506) (lf 1507506)) (node (lf 12544308438262509879364) (lf 9150566961834990714964) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007723) (lf 999900283084193824) (lf 1007723) (lf 1007723))) (node (node (lf 18143619768341) (lf 128656551796842) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187618913386528) (lf 1035930180420157498) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690034719) (lf 7674521149379438624776) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326235) (lf 891820490707484740) (lf 3326235) (lf 3326235))) (node (node (lf 10625612834976808763408) (lf 1026920777309929496) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13893181639) (lf 8043681236124437119030) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 7305631306099873546252) (lf 15906676933) (lf 15906676933)) (lf 3539285))) (node (node (node (lf 13221568645) (lf 10470088744) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 954868684588482624) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 1080976074177642568) (lf 14966989007) (lf 14966989007)) (node (lf 16040943823) (lf 7305658333195195957270) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214731789) (lf 1026920779659116598) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 1080966172666970152) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826967) (lf 9150639028225121796196) (lf 1826967) (lf 1826967)) (node (lf 15973728446) (lf 114361557975076) (lf 15973728446) (lf 15973728446))) (node (node (lf 120409073885339) (lf 1053965465221332999) (lf 120409073885339) (lf 120409073885339)) (node (lf 6644359235) (lf 981894681473007688) (lf 6644359235) (lf 6644359235)) (node (lf 14967070879) (lf 936823494652755976) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 8191246189211708604484) (lf 3309867) (lf 3309867))) (node (node (lf 11476983971) (lf 954873077803057176) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 8412724203990356328502) (lf 14027399367) (lf 14027399367)) (node (lf 131407143526567) (lf 7674521155976508391444) (lf 131407143526567) (lf 131407143526567)) (lf 3424615))) (node (node (node (lf 40133852209157) (lf 126454307012619) (lf 40133852209157) (lf 40133852209157)) (node (lf 35737416622121) (lf 119860458913882) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396644407632502259728) (lf 8634112164368642523208) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175177937) (lf 7453367393773962166294) (lf 16175177937) (lf 16175177937))) (node (node (lf 5570256915) (lf 1008911878707740736) (lf 5570256915) (lf 5570256915)) (node (lf 105015911276699) (lf 126457528238120) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354475966664) (lf 6124949611188743929864) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260681) (lf 999900283486847014) (lf 3260681) (lf 3260681))) (node (node (lf 990879889489084564) (lf 116558702215192) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953868501719538221060) (lf 1008922876307046484) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15101304993) (lf 855785093397463048) (lf 15101304993) (lf 15101304993)) (lf 3350935)) (node (node (lf 56628540137507) (lf 1080989262411497496) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175328513094792527882) (lf 1117004870257147962) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136354878750920) (lf 891794094777729044) (lf 136354878750920) (lf 136354878750920)) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 102816082665643) (lf 123156846313568) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849485) (lf 954875284074168384) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194667) (lf 7674728321559367811092) (lf 7584194667) (lf 7584194667))) (node (node (lf 1155085) (lf 109962706608200) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 1053967667600113764) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 1117015866581385312) (lf 1745107) (lf 1745107)) (node (lf 991349) (lf 6494001599448057430048) (lf 991349) (lf 991349))) (node (node (lf 954848892909928580) (lf 116561923440651) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325103) (lf 1026920782142144566) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 8191020976244990836744) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 1071957878195994672) (lf 3211543) (lf 3211543))) (node (node (lf 12819095707) (lf 119858310889496) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 1080990365949755494) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 8191291192222633558024) (lf 15504007331) (lf 15504007331)) (lf 3195211))) (node (node (node (lf 872488965) (lf 105557411430411) (lf 872488965) (lf 872488965)) (node (lf 96768634470540) (lf 1116992773615976502) (lf 96768634470540) (lf 96768634470540)) (node (lf 5436465227) (lf 8855464081656258527296) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929871) (lf 6125039690877872898070) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81605370723245044590002182) (lf 128654404313194) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 136350985551912) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 9150611997831264501844) (lf 14295916741) (lf 14295916741)) (node (lf 1007709) (lf 8191237162221244547104) (lf 1007709) (lf 1007709))) (node (node (lf 1261025489527685140) (lf 136353133191288) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115288670369) (lf 900825490133680192) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195727) (lf 7674539163777948139528) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 909835988728627270) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454623) (lf 112162668757016) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486430125394151096454) (lf 1008918478931623990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 7305658327697637818380) (lf 61029808136231) (lf 61029808136231)) (lf 3318163))) (node (node (node (lf 882786900221427845) (lf 105563586355264) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11879702699) (lf 1080969474155085888) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 8412670170690432434248) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 7231916392896497319958) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288473609) (lf 900822189115768890) (lf 3288473609) (lf 3288473609)) (node (lf 855785096552431766) (lf 981890277923356712) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14161600663) (lf 666607519896076296) (lf 14161600663) (lf 14161600663)) (node (lf 3227907) (lf 999907975236206628) (lf 3227907) (lf 3227907))) (node (node (lf 8043492070650799079562) (lf 1117015861950873696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 1053952275511066696) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 7305658325498614562824) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244337) (lf 8781587035567761784900) (lf 3244337) (lf 3244337))) (node (node (lf 15235113123) (lf 116561923440664) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 8855473083357955145782) (lf 14027399365) (lf 14027399365)) (node (lf 16711999717) (lf 7674539170375017906196) (lf 16711999717) (lf 16711999717)) (lf 3457387))) (node (node (node (lf 40134926082057) (lf 136349911965816) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695639569) (lf 131955086819440) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178595529) (lf 1008922878454530132) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919390896) (lf 7674737329858134196246) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161191059) (lf 112163608911944) (lf 14161191059) (lf 14161191059)) (node (lf 104466155389082) (lf 1026937269984591912) (lf 104466155389082) (lf 104466155389082)) (node (lf 52232909840411) (lf 7231754255613330292744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 7674728331454972461094) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 131951865233432) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 1080980470345105492) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 936849886690279432) (lf 1859683) (lf 1859683)) (lf 3473729)) (node (node (lf 88859811120685952352403462) (lf 105563585773608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 8855392020763685584954) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 828753600833699860) (lf 61030076604459) (lf 61030076604459)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 100064618266635) (lf 1597573) (lf 1597573)) (node (lf 102816082649251) (lf 131952939335792) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724033677) (lf 1035940077366984768) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726117) (lf 7674737328758622568468) (lf 15906726117) (lf 15906726117))) (node (node (lf 95118293049477) (lf 116559775956999) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466531) (lf 1117021360918298730) (lf 1466531) (lf 1466531)) (node (lf 1794259) (lf 1117018065604640868) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 7674593220167616217120) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 123158993625184) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7084410014100092207262) (lf 1116992774689718326) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305037) (lf 675614713312362504) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 8191237171017337569328) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 131952938975256) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 1117024660526923888) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 116557292929048) (lf 1409392645) (lf 1409392645)) (node (lf 129754184654988) (lf 981886983817871418) (lf 129754184654988) (lf 129754184654988)) (node (lf 5302214727) (lf 9150639008433912496192) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143398363182) (lf 7305631311597431685142) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302663) (lf 136350985707640) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 1026920777309929512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832803989) (lf 8634085152666482901082) (lf 14832803989) (lf 14832803989)) (node (lf 761917) (lf 101166210138148) (lf 761917) (lf 761917))) (node (node (lf 50031738740763) (lf 1080980467862077524) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115221553312) (lf 1008911881190768704) (lf 106115221553312) (lf 106115221553312)) (node (lf 1843423) (lf 828750301493461000) (lf 1843423) (lf 1843423)) (node (lf 3260709) (lf 999913478834339920) (lf 3260709) (lf 3260709))) (node (node (lf 1008911880453079196) (lf 1080966172666970136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535120453641) (lf 1080976072969682998) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400238163494748198) (lf 891813890684928012) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440993))) (node (node (node (lf 319495) (lf 13691486347) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 981894680399265864) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 8412697192288196706376) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171696) (lf 855785094336987158) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5436219409) (lf 1008908580172857402) (lf 5436219409) (lf 5436219409)) (node (lf 136902151184567) (lf 112163608395816) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040021) (lf 936830094608564244) (lf 2040021) (lf 2040021)) (node (lf 3350935) (lf 7305703377987562766374) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 1080992562489983082) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 119860459044954) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 828755799051681800) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424567) (lf 8781587036667273412678) (lf 3424567) (lf 3424567))) (node (node (lf 1315073083908046852) (lf 128656551526424) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 13490495625) (lf 8633977048683239768122) (lf 13490495625) (lf 13490495625)) (node (lf 16711999689) (lf 6493974571253223391252) (lf 16711999689) (lf 16711999689)) (lf 3375473))) (node (node (node (lf 9195012228) (lf 116557292929064) (lf 9195012228) (lf 9195012228)) (node (lf 11216124835161333678096) (lf 1035944472997576788) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008921229322191048) (lf 1080980472492589140) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974899) (lf 8781587010278994346006) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 954873081494143048) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1053965465221333032) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 8190984947447971807240) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 8191246172719034187814) (lf 3326221) (lf 3326221))) (node (node (lf 6375612447) (lf 105557411561496) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 1035947772606201946) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778806307) (lf 7305766411889671651336) (lf 6778806307) (lf 6778806307)) (lf 3178821)) (node (node (lf 1035927981061849222) (lf 119857237147688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 9150566947541339553850) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407546245323) (lf 8191102047635353419796) (lf 131407546245323) (lf 131407546245323)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p28069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b023d2c80f0d811a363f9868c8ed31fc434646dd8fd61a3224ac7a509290bf63b482fc802b1b7400a46d78dae005236ac6d500291b4e3698014a073035402d9038a0e705e4839502980ce40a27ddc0931f753ede0498fb69f73024c7dc43ff812a0ffa055c08f015507ee03381fa880302542004405812a10120ffc06703fd07f603381fc8403019c100422d812608b2112c0930449089e04982268453024c1144f7581263dd2115c09304550ede03483b6825b0194096408580c60212054c08f0151029e04780a682af02440ab415581220552041c04f010540e681c8078a0eb063c7f3c0651fcd41ce04480e5028540662cc80348e1f00e406b870f203141c606b9018a0df108c2b8506d811e02a40538f6f037941ae032818f025941a6317823880ff012c032807e864718bc214430986460c22833c5730909419683086cca0c715bc3625061832615a40de502f806e40ba82fc62304751db63db876c9ccb3bac15d8e648f371dbc3cd4725900a1c9204cc08701a2010404c505d81c604bc08f474d8e9a08527bbc0931eed1c1e0258f90816f1c1c05b505b889e032a389c7d90e25416619181aea0af1e143744703816e1e5c38141f583ea02da82ac7870f2f201c3cb50538126095c0654403812a100a203c095080d41461e0846ea09f060c044904e80070aec001504f81d20aec7fc409d806e0272826c43700b60d2c1df83a28e171c2c05b504b898213ba824c05b02660482823c6ed0f4140ce09990328e031c0405b4fdb9fb607ca7ffc11309891fb640687ed0d193fde33a82909fcb016c102803b00f11d5e37687568e930c84148400380b63fdc3db874903e2003c0018fe49fef016c378871d1ffd07d67fb81f48ed71f643b550458e321ca27f7c015016e3fbc36a474f8f6e1d3a821c66d1f11410607890228f1f1dbc3c7503f866219b4148500da01a02da81ec703016d3fc617480b71fe2050a387c70f020d40ee815832ea07340840d750378dda1be2108c2e9042140d604582108ecb20343b2503380b603540bd81af023e1c6439a50318f461dbc37f502f84260264816c74f0f6e1bf2815c7fb0ee91b7e36f87a2a05309640fd46a78d4e1b043fc880d10153f5605b8fd500f51aa634b848b0a221aa2371c6e30f591ece40687b2a04f09d419347fb8ffa1fea384c709016d1e9e08082b08ec720343d346e78dce1d8a812c1b906791c3e38788070dd5408e032819b059204b23a6c0b71fde1d323a5c8050e951d163fa8744a0431cd4376c7f50dd9406602f820720313fe602e80b71ff2049a80fc8170ec540762b981c0a03701340405019807201e237bc8070ded405e3a9827c9ef31a343608f790fd5400e045805f0396400c1098743202b201c3a64ff79fee1d12809c1b9067d40460bc900f816e026c806c701100a1bd2805c08f0096029a804c04b009a05ca803c78f0dbf02dc36f870a8e0b1c1405b5005816e0e8c38287898fea1e22801c1cb03e540061a583a89fff01e4000811e8eab026413d86f7100e1d527fec0950896032a7fdcff9016d1d663ac80b68e331fd438c4ff98e323fde3fa87048eb31c1c38d811e8db71b6c3ac47e5811e05943f24715900a1c527f4c05d1fd13fd602e803b01aa04cc7f9c079016e3f567ea86e88e571f643954741900a1d02393c8070e4d1e1640287849fe31c9c7f7c8070e053fb639881b09fd706bc05b8fd50e61056604881589fd303a436cc0b70e0a1b6438c81209fcf03c40964fe5823e01e47f1c715100a1ba27f0c1070e663f7e403870e9fb3024c7ec4f9b812a3e6a7eec6db0e911f4e40687d29fb71d2405b86db0e113f66130822882b7024407c815a9faf09ec3a9c0b70ea63f5640287008fcb014405346e18dc21f921ecc04f07b13f4e048815a8ec3191c36546e58dca1d827e8c1d103a61a52354c4b10f5a1aa4371c6e310013f3e34e86a49f873f0c3b14fcd84da0c9a3bcc29b05611dc63e086e30ef20ca2373c6e70ee13f2e3b8875b902e1d6a7e4c7a7101a1ef27e3c5190d893f160f582be8fdf1fbc34647a98ffa1ea2391c6e30e451ec640b87b09f87205c3fb4fc185ea0bdc15482269f7f167434a4287850e032a7dec6650d89167601780310b393eee0eb8263044d3ee6130822484f309e40d4832e9f6f097c11344938916124c1b780150efe20143694fb58c4214641fe84289f671a942ad8fb18ff61ff43df4faf803600c41c94fad861a0bd27d5c51f038606f40c883389f0b0d647c24fa9812a114c1ac84069f4f031c0de408180c602027d2c78b0e371f6438d4fa3876e171434a4fa1853a0aba7cfc0bd018600d27cec6c10f8e1ff44074f9b88aa101a7ccc6ad09dd3e5e22e80ca9f2b147c2174f93831e06f27c8c06300fd3e3e28f84329f1b18bc3624f8b8ad60f7e22784848107018c1ef80829f130cdc1484f8788de1e14402879c9f0b025422983fe8ae315c436245658aca1b127c1c09506a63e0a1ecc06307b202027c1c40908960ffa7c0c693055d3dfe3608327101620343b94f7d8c5e3dee29386c49ef3205c4044f7784c608a27bac1cf04493dce34b86a70b463dc63fc87c5901a1f127b7c62f1edb147c3624f6b8a1e13ea355c6970d553da634b869f0d513d9e52b82fb148d127624d849d00693d96359829706020bec17546a58d2e1a927b1c467192d) (q (ReplayFast.packedGroup 6 0xfb210ac25b0515001e22185f7049e034c04d86f50e961df41f783f1000e004c889813f042945de3e08808a2eb036421b86d8a2e7024c13080caa2e33ea47c286210c1945be13281faa2db15247e9516b81fa3f4a36cc05d0db145a62ca8694a2cf196c140439b88a60e6a7fdcdd1099a3732092c17b1ff604928b2c19705e2098418f516385e23ee28b0c5130cfa156a8afc4db09c20e4a8aec2350155456e19d81670d89456628e86c4a2af127c282515581e605528a9c61d0d890e6e1ac83b687230e4400f839aa2a3014c20a83530725453e34885b0a29b143c2ae51198c3244628a5c7630f8a168434384aea2930a741595147871213128a2c3890b61450e10e82f8a2831634305513f83720cea89ec51907fa140a89dc51b226d44e63de855aa26f053c28251359f621a92899c7ad10021a92898c7a9096144be3fc86a48cfb1ef43df87630ff612c433e86a4a25b06b42b0512b8b22163c01a5129896212bc080836502ea10cc0d1845f0ac1449e24c8502a24b0a1406546498c961924065502ba0560ca20dac1b50195448e08982b2a243195c88fc2690d99447630a86c4915f0874306486f915e21bc3624929853a0bca437c86f0a4e24a288dc2890ced4466046808b222922be494862f115d445e35287fb0fa944562bd85fc8f1b017c3c687891fba1c1400581f2a22702342218700a223023c065510f8a3214223b4c5bd0f961da2886c0530151442e37b87869b7b036406680d71b79442638a86f4a20f164c30551058a4205d2881d05700f5440602580a88a8f151c87fc49f0a0543f60ca80f902a943ee3178430a1f3065409650f7830e0aec08f50f5893e145429a8502a1e703cc0c6815d02a943c60698043013543be0aa815901fe140a876c28d01921202873c19321cd43ae0c783350381406626786cc9ec302940b8459b8b3640627adcf5b087611147ac4f5b9ec210e47ad50e98b9a1a52873c25d0195439619b87e502ca014411a80a9215a4282871c5250d890d6e1ae835b0d2942263f28051046a42223a6c08b049a1d34385801321c31e3c1d04ff1811609347f8474d81160934174874ca1bf147c2144f2b884205a40544e659cca3caa86ec25b06623fda86dc1690d89436622683b687cb0f9404250d78c921b2286ac29b055d434e1ea8080a1a30f9c04250cf8ad60702866c53f0d99432e01b83c1217142ae12e90aa8c2318843084fcb9f960c9a864c6211ef5431e32786c8a18b10f481e5089a1121b127f6c7151fd9430e30e90c18c8a183a85fc8170e2d42f612e866d051942ee21086c4a1733dac03d46738ce61b1285bc24f0e0942d6064847ea167097436550b18cea1212857c19f063d42b629186c4a1570a3c854c6270d89429e174818302854296314823ca147189c7bd4f97833e3e5a850c11701ea0aba84fc343074142760d8809b0dee1cca84dc357072d426616786949f2f09a47cb50979fbe042284ad04708dd424e81081b08e1b1c3408350919ed601e2847c0e5020d20468458810a11b113423f508b8cde1b12844c16b084202a2843c047020d4216380870b0dd21e3c03e800507411c3638a870ca1071c047f64fe19fc206c2822c121208a0512840c29d05f11ed605b87b50a6540be06b8243011640ba83fc6ed00f941f622d8351076d41ee18f82690d9103ee16480faa0f30d0c1d1507783363f9a3cec79d08dd41be31086c4a0db18ac7bd505d8aaa13ba828c0e902f21be437a86fb0e321c9439b811f028606bc15b82e506420c7a827c6e50d19412620f80aaa0230d441cb50038d821dec19441bf8a3e06fa1abc35706aa1a52800c6ad05c503ee81180fb05f23fd618f82691fb714fc3644fab809a3e427d1c24504061d5606880410ea93dae37588178dee026a40ac7470e36049a409c6ad0be12046242906f0901203e028816520d91d560438754901b021c807480b80be3f6a0fac05f03e9124e067901089231244249480780d23e8a402c17b1fe9084604582108ffb036482847f584a2413a3f9c44120011fbe2938faa8fcf05ec82e47dd82f6412204ec08701391f6e125900280fb016c03e407980b601e203dc05b00f517f635785fc8bf71abc2fd45f98d5e17e227cc6b109f1169634c85a4828702240a141f180be07c2109c08b042505160448144874b01841d243a380c20e8a1f7c08d07dd0e8603083a0875301841d443a780c20e9a0fbc05f03ed07ce02f81f2824f0174093412180ba0482091c05d0245049602e8124823f017408f43ed811a0fb21f8c08d07e1026e043809a89671a6c25944b58d3612d2258c69b09610856045821487e702341f942eb8d660baa27dc6b109f51f5e3588f6a85db1acc17644af8d3612ba2d3c6990b4d168634c85a08b471a642d147cf8ffa1fba3e3c7fd0f9d1d7e3fe875e8e431ff439047c38ffa1f1a3cac80d0fe51b5e3fa86d68e7b1fd439e47118fea1c42380c8050e011b4e40286d28efb20143ca477b8efa1dea3e0c7c30f811eb63e187ac8f271f0c3c947d18fce1f5a3e5c7e70fa11e463f387908dbb205c36e476f902e1f2a24ac76f09291f663b787dc8f731dbc3dc47a38ede1e8a3c1c76f0f051ede3db87da8f6b1f643da47378fb21cda36ac8070da91e0640387808e77201c39d46c1902a1b02404c8130d811fce40586c08fe3202436047eb9022) (ReplayFast.packedGroup 6 0x233c0f58958927b24f40f588c8a4d723340f5894ca4d323344a681eb1105495e4159257105d499e31086569bc337246f08d0b00ca018c932c12f1a4937860328dc900c634fa6e4cde1026604d46e44de19bc204c471c4815902a07da931c0c308fe47f47e35261897e1b128fec0c323f9497e061848508fe19d43f7908aa4bb04c40998de8a4b7241441c81ad11cd496609981351b9d004e3568012a4af07ac423525588361b12929c5250a4e0e4a928c30d0679492628d86c4a48f019c03283151fd30a8c16c401389ca137c0094ec580d201940318e631ae604cc7554e879a92080c6b14ca3840e081476240138186030405f80270046005c92280130bb617841cb8ca308fe480433a866f0d9649249234ca380d2019c0318f391dda35dc79883bd10f6202e46181eb1211004e061806700ca018c2428f3f1cce3bb46bb925100263cb415d882f10f201dc461401380c635dc0338eed00d23ce40328e67017e008c3638f4104a616dc2238ca31d0e02240c08fe9066a3c4c06b82070f1a202c00983a89fd3019473381810112018c6bb92431d5a03547f4525180c635dc0338eed018202fc0e0829124863c4c927c20710554936316924ba29e0aba905c023002e18ac36285272415492636287ef067d491e18f829d21160ac42938116a48b019c032829b05a9490e03280631cce35dc0998eaca48301a40318d73040a3b3291fc06900c635cc1038f0ea273486489c52018186480291ec06700ca0c3c16b523b8dde1e2c1df83a1000a01ea3c6c2450f1948e6122880aa46f1a3c34981d8a46b146c0ba507f88de41fc3d0516d809602027cfcf9f076d116e22d83b6a08b164c3095015818e07027b0c41506a60ffa6c0c24901a21c1227fc4ff1fa5328e186916c8fb73f440fd475189420d8434a43098d8e0c246c045478a320fd42a3463d830203a40979044842701842db808d0bee072c3ed82130ea240543ec903d04ee18f25ebc1ad126740ac35548d3a19a3f6c134869d0d3e24cc5eb88d311a22c743298bbf0a3e032c0cb81911ec228d2499c9330a3e148453b4933a19a0c741878fdb0a7e1a7449984510ca6115c2ba8b970376328c052862f1f2924ce91a88bb1f1a24ca91ad0cd1fb609a418e9235219a3f6c1348931019548d606588b91efa21ca919d09909b148c622b860506c210023b3c49f0cf719fc33d85050a0604f41f482ed0ece17e20dac1b5244148be3f587d10bf148b63fc87c50b4148ae2bd8581193148a632386c8a44f125c34a522586d6488e2bd85a0a44314842ba521f861e1b3290ec49f0a060e6c26c521b832245ca90cc61b0a26485e1b5914aa42b1b0c0b8816f00a202aa909c2a1021e0aca908c6350b0217e211dc62f014a08ea907c379070e00d2901c10105693cd679a8d7b077a3cf2451c85123d6228c42891e9241122fe6a98ee7077a3ba2451c85123d247ac2f548779db63bac2fb8ef090a3214427188511146477443b48519146214445f4f798d4216047bc485190a2137c901889ca41b040425851fb8a3247ea905c1170569482627285eca40f15e434c8f78a40b0254048851b0a0d480e29391faa40319ac24251ff805607ea8fdc095011e47ec1f083db085547ee05e8095011e00b400c91fb072e10ac21891fd8cde12128fdc0bd012a023c31585e1236547e6146833ea3ef1a4c1585177a2ee1572454c51f115147d631986cea183187486051f38c4a1b128f8c79523df1fe435551ed8b26193430951e58c66475617f86caa3a30b848ea91d11147228c42848a98c4e4792452c52b0cfa1572451c88f0d3e47748f088a91146144c35287f910021d8c3e091ed0346157429591ef0a260254047809102e6141c45251ef8a4e22728f6c08f012205c40b6851b114b04048eb88a4a3a347448f6862f10bd47b60478093047947ae04780930c5a08f28f4c08f01260a248e251e1811e0244292811302e54776047809123b91ede28a91e08c7f18fc3db8708a3cf08141018d5ca3cb0254047847d085d478e34f86a78d2e1a9a8f0c095012214e428351df8cd21b2a8eec521037205c28e9c0950122145c8e951db85fe43328ead1d510ed47660148019022d475e24584b0a3ab474445f51d3893214228e8c08f0126024411b823d066e473e3618170a39b149c49b51cb8b861a528e4c7eb0dc219728e3c6230d894716314823a8ecf1f443b351c38fa217ea8e0c23b01760a428dfc095012246a2860c0950126430245bc8b70c2e22ea8dec57b0b4546ee3ba87fb0d5546e617f86cca36f1a7c16086a5236b1b9440151b3890a10ba8d8c0950122127c28451af8dc612c28d6c029017204b28d5c0bb051944c689887a4a353127c2a4850aa34f097c0e781fca34b014c05551a383aa075c34a51a18f7a15721ccc08b04861c221aac355092e0e642ec8392a33f017c0e386d2a33b110c1a585b70751466e2db83a6a333100420391978a32455a8cac08d08821c020efc205038e077a8c9c051232308bc055518f832e0bc40aa518d8322032a8c5c1930195462619b83331e31461e2bd8f728b4f169c8c2cf710d4944de24f9136a30745cc065809105f1248e47b836b124545e68bc82e2a30315ec491517f8cbe45f637087fea2f71ea43ea5103a2060e828bcc19109c607023a5c45b0d910d76266835d0d9217341db43f189ee))) (q (q (ReplayFast.packedGroup 6 0x382c70a4dd380ce37e4129844700ca372c061847f090a19648fe80bf00b2008c04690170d8a498c0c0852702ae374a705c40b2115382608d83b9018601a48898e0d1c16121423f83bd1c1248fe20d908aa227046c88983b9002601a427784c124be233a889c3b9002601948898ec5077a13bc260919b9cc245860998ea8a2270ee4009919b09dd3fee034806700ca01641de803d1dd2398c755825301aa05ec03c86e90dd6444c37b8f37081e026c6df48cf9e721e361de8f308b4b222c8b0887e801b1e3400683a88a1301a40338ee90cea48fa08dc3b9002601a40318509023635cc90585a52096382a2d2c50900c601a408d8d7300ca398c09881010b4913ae27586c4896f109c362411b82360f04284846108d2119c1dc801300d2019446784b71ff6412c736922d82663aca7fdc013017e01a40338065004e005c0de81c102ba059c19989310d8a13ac1ca8e6d1dea256e7a187f51d1124c6362862b0c4a24c225bc8cf02360f0428484670772004c05f806900ca3fec4b081bd245a04c473684ef096e256a916c5090236233c0328ffb12c202fc0de83c108ce0ee40098069102e388426384ef12b7256c8a3c5250b5e1b127fdc13502663fea4b0c06900ca38fc0988de492b7004c05f8027002e06f429284c5127f1b141ca84eb8c2a189c275896112b615ec91686aa919f046c46785a4908f207438045a58782142423383b90026213441e86ab0ff21ffc3e287cb0b4a211427784970a46451a2d2c84b0b4a211c323893e8b4b1a742bc85bf0b4a4686102882a927f01a403385d30aee164c2d086191091233e08d83c10026213441e88cf0d561fe440087630f8224fc2ae8513107e466e0898828927f04042ac84b5215a20fa092c2bb04a2049208dc0690a12018c0338d5700ca34ac2308469017e046c6a181bd03820ccc6bf8187057609443fa8d3502be057467c8d11010e038c7fc411b80c6142403480651a5605ec00983b909de019c6ab846108d224fc8cd8d1101c604bc08d8253048a36443368d66a33712fc8548de18226217249fc3b9002601a4284806309de0194695846724d604bc688811310e510ce31780a5086514262338013077e0eec28489610d561fe440087630f82378449f8513096a12bc2ae848b128e466c097884aa337019403185491a613ffe2d985f09bc3119c2848931077237827dec3330381378624b801310e6148c7ff83890be535f61dc801309dd34ce49e86c48c7f1c0c1f6450987760efc230846908ce004c05f8063004637846c4919b0a12125c31f8d3302ae14947ff463f80c6019469480671aaa016404481810fea35f43638d8b04a616dc31f450980c6362424c85171f7a142436288218186009c4104fbd89e2018c0338d550a0236141a583ed0f321e248ce8fbd1b15466e1dc84ee9d5f0d2c1f64de18772004c6f084ee9d0f02fc0118f7b02ad37861dc895f127b009c00b86270b5e0e5249dc0bf03820e9a410c6270c3a100208dc8190db1004e009811b0d5a208449d84df1279257e25e86c4927b0ee4060806900ce018c0138017127a35cc774920b072e17844448291247d24f61dc80c100ce018c0138017077e0eec6a98d71072e178444482911d0d24ee3568063077202fc01380170382210c1d38ec5077e0eec6b884c1072649dc4344835a41635ca410c82112ba046c41c86ad0182019c2f385df106a20ac425829124ae09d476e482192ba139405f811b03821ab4009806900ce019403180591042496c4618eab1d3234fc71c8eaf08720aec06c811d1d4e1b1c7588253200e466a405c5130ab913ae313862112bd046e170811b0026202c2758839119e42b441e48d1807a01ec1b887810dd522161e08e6c9017202c08d801309ca01a4013801710720efc1e0926b0bc20e5c797480b8236202c2ef806700c6354c91e92569017046c41c801300ce018c0138017110a354c6b88397247a202a442c01300d2018c44248cfa4d6189c41e411b92ba046a442c3bb1ae5205e0348817077e0f04709481780d2018c68883bb1a1d0e9e03280631bc1046e26f86ad0026018c0138017102e202c8d084e5072e046c482893b24e6252a08dc4e5004e005c009880b072e1ab408d887b00c621fc93988848237202c46785b30bb6046c461846711a1046e0138017072e01a4032806300b207946928d711ae6046c21c834307760e9c41088fd120e1e1c1b686d4919f009c00b839700d2018c49e88cf24f607ac6b88d730776242293dc063118649ce1b58d70927b24f443f51a18026205c40586ad004e005c272839724e6241447e89071186208406c806500b221ec0f581e703ca01b410289090bb62434232861b23420da47229279823a046c7f751a18a2639848a58133234149ce034920b877e0f04797480b9016222444148178d5a004c2729273102e482a93bd26f1ef5482e0338027002e3b9c1cb920b0725205e06c80bf00d2019c03283c1007a392c7748133026210e41a18e991bee0e840de81650f0e205c6da52758dd21e141d0527380ce018c6a95271a216026a937c027002e16bc1cb526d8c5a1b12935c84308ce212a444c5e50bc221ec233888892bb0b74922480b8bae1784405926b08ce23440f5895c9dc301a403380631aae3b0e76082091dbd256603380631ab23b0c1048ee09017175c2f2880a919f) (ReplayFast.packedGroup 6 0x36141098d649c23018c00b862b0c5a02ac04d8cf69bff03040128dff044e187430f85f29bff18b431485f29be7130493745a99a0a158c362800300c635dc35683b90b5237863158df28b53000c03182bd1a0a35dc6f080630d5a158c1dc86c5055a131c93786951b0e16a46ff8e0d924624526ffc5a91be7189c2f94d378006018c0348d050a7e363a059c51123ad000e68280030166136c69b4d7d818619bc20684809a6f0ef41e083b9018601a40328d370ace15cc2b68e791d7604cc41f86c521160dac240862b108934de034806700ca3d7477e8e770ad23ae406a813302f635f476a40b3857a341400180b30ace15a46f985631a6e136c06a83b900d2019c03286c524de38241df8e6d1dea37fc7684e0981aa019c0328e711dee3b4c6ffc17b1af937ce1dc8069004e005c6c98dd99d660efc75a40b38772009c00b80b31bb20efc6c98de99eaa15cc75b4dd980d2009c00b8f4f1b2713041cb83930c561d52059cd3700d2019c03280d501663bfc73c817b1afa3b5a059cd3707720efc6c9856d09b602ca6ebcf4721ba3c7a059c0c301663ccc356908b0d8a37462408d998c5617ca6c9c0d500ce019473e8f0102f63b646bed0931fc934de1dc80270046005c69b84c1072e0e4c83681169a6f01a40328d37077e3d3c7368569245934de69b8f551ce215a40998eb49a6f159c2b98e7302663ada68bc6290d8934361028ece9a0b35f415e84bf1a0a000c0098d0d123e42a41dc85f29a1b0ee4686891f0c5616d2686c4bf23e5341670682bc99af0aec7a442bd9a0a0af403480631a22000c66b4d05857a01a429f8e2099ab01a40318d1100ce37ec8d08dee8f7f422c24042bd857a0ef400183b90f7e374c66a4cdb840e220a66ac3bf19a9335e4218077110533566f880671bfa081444147bf87720af41de83bf00ce019402c8027002e136c3df8e291bfe374470c857322be49bc6f4925d081237cc06a8fe5103243d4713803b038e1bac743834b1bb203a436a47bf89b6019c0328027002e14d42b38dcf1bfa385c93783930ad237c47438de71bae035492c80e91fca1e4e7f187dc857b0af42718012857b000c0318d1700c60ee426382bd09b6158c2b387be857b018c66b80671a0e01946808cd51a160ee402c882712ae1e4c68a843919b6343415c8d19057a16cc69b8d0900c6019c68388830406341269bc66d0be10af641382bd1299343605f806301ba037c6818d09066e070266dc06500c6340405f818702f634347de8d02857b018c685834f19ae019c68380651a02335402c82b9057a346414a91ca869f018c0338d070182094c12882451a32343481f8d08857b1c143c483a900220d3c1a68ff9057a336215cc5b704a61c143c483a900220d3c1a68ff9057a0ae466cc6a50dba1fda3dfcd15102e02ce93786c48007018c2aa811b0006004c0598d150f270ee40618e10816715540098003023602cc03180690aaa0ee46c684ef097e030c2aa83b9222502ce059800302360ee406180630f260ee4009806309de12fc8458d4e8f2712146a747218af618642d140b38006046c00980b30abe1efc3fd872102761dae355884c8167000c1dc80b323fa0ee471547558046005c3a3cf7b022d0c2635583c50f262002059c0630236365c1dc80132096361c2778343009212fc18480b31ad216e628086c48b6b17cc2f8858b0b61140606086710be618b414640b380ca018c697817b00ce35640e38cd919b6080c06d80b301d50c260318087011233f469b8161103503ae1228059207a1c2491c86d51fba16e42da80eb01da07c436e92790fee1a9442640b380ce018c6ac824500ca34bc0bd80bf00b2008c0598447073e10fc6cc81f31b261d0c3a386d50ed603a469b85011fa60b94184400382360ee4009806700ca3824001904b09de12fc92b926b077a1d5493d8ef724c639c293dc0c322251d5600984ef097e412c3aa908b24ef02fc0338eb51dee38540de833702ca0c8478e8fa31b891d5606180c1017e019c2428eb51dee3e2470a81bd02ca081478e83210eaa3712935c01309de12fc06180c1017e01a4033926b24ee121477e8eb9040a3e2470a81bd02ca3c8c1908dc70eab09143aa5277802613bc25f806924ee3ae470a86c5066619943655277802649ce27784bf211549ae939908b00d2019c032926aa4e7030c034806700ca1214935cefd1cee498e10281331055495e00183b90236495c1de801309de12fc061806922263b5292bc0030772004c27784bf2096046c0618ed32227422c24250398af21682715c0131c3749842774e1188fe47f485684ee9c1b0ee4009904a8b4b11fc8fe92548007046c1dc8013018601a40018e1f0b4a1212402c40f1b45169603380691bf6387c33a8e03040e222c35588010f82156c286908a8007046c1dc83bd1ba6385c2d28e0d1be2019c6fe80651b9e004c10280031c0e207444585f30d5619b44008e2b0f82111c12988050abd000e0338dfd040a00ec71480651b9e004c001832111161aac40087c10abe49640bd90388007019c6fe824501ae071c10280651b9e38546f3925902f63f9400186e91c221d0436381f30b6e38aa70ac0bf038138360338dfd071237c4705c20510f916961dc83bd1ba6019c6fe80131be208142d24dd3818611fc24286752402019c91f8df91c36380406b82071ba6)) (q (ReplayFast.packedGroup 6 0x71c768493f80d2019c77a824500b21d147ee87050732021c7838dc304661f92275c06900ce3bd40608017004a19c430e86270c5219944108f1b044e02ac7a88f4b1e0e370c0e584b38bee40ba1e1c0691e9a10ec0328e6d026612ca1cec0691e9a10ec06c80651cda0e746ec85570266210a1cec06900ce3bd40328e6d017e07040de833302ba256a1c4c06903de00347978e13077216940f7800d00d2019473685731d6604cc22f8f2f07861ab4037c791109a1ffc355400d83de01a403283bd077e00341ce806f119e13ac730406f873a0efc1de81ef00de0e741c4847d0a3e0ee43568d990d8912e61228492873b00341df83bd03de0ee403284b9127e0e7409985a51ce10e761ce85a58186257c24244b9877201a403288cf1cc2497c8b0400d87120efc1de8003088a07bc1dc80c300d2019c03180590b4a062425c88cf1dce335424292010cea3cd478685b701ae081c0068d5a99ab111425944b9877207bc1de83bf071212e466a847d00df01bc70b4cd58c4e24fc3568e1a92bf1ab4939493f9ba6385a25cc003077207bc1de83bf0712169422280c30966121470b83bd000614ac25c44b38312155427184db109a20fc35587f90ec612cc247848b126304843f9c5310f721c7a25cc06900ca136425c86ad0fe6386442645a58a56030c0328e611ce2372c356884d0b4a121435587f90ec6136c3f9c83f055a384425987b589121a522d2c6ad08fa13bc25f927a89d704cc2b98ea887130efc1de81ef00060ee41c484450186019c03280591c2e372c6fc8dd3090206242b9856d0cea0e7c6f18e011b4204cc0438d5a8713000c29583bf077a07bc1dc806900ca0e2479886ad00de11ae27784b909b10e7693b8ed280df000c1df83bd03de0194738818900ce3bdc222852b00b2008c00b855509b6045c7698205038e11ac0378eb502663822037c003077e0ef40f780651ce2062479886ad00ce3bdc6718ce5088a03040ae81651f123a2c6de8f1d011201bc1ce923888d7081429086590aea1b140ae81650ce23a2c6de8f1d0112091480b4389818611fc240834f8ada422a0f7c3b9002e009c0f782bd872a16bc4af839283df0ee469b80030b4a37cc1a781ef0aaa111403182bd1a2a24fc20f857319ce340c06787b4857b37cc35680030b4a0d3c0f783890312147c22283b900ce16e415e846b083e10546fe8cdf19ba381c712808d069601ba235c06700b2369c6ce8d9f081215cc6d28d9b011a04cc6ad42bd8772147c1c481890d5a16e4235840908fa15cc0668037010e062422283b900ce01642f885b309d61fcc03b81331bba0af46ed47f380ce01646ad8deb041220aa275c06700b237d46ef8e051bda04cc3f990571fc911ae2358e068713147c1dc80651bfe373a0f7c34f000616946f983b906ca01941c48dd31b9e06242758da701d7109425b406f848a081c06b80591ab61c14037878901d60ea400781ef1ff113ae1dc83651ba61ab42358e070a021b1425e8f9888d7033401b80671bfa016410382bd1be10e26031844500ca3454680893f0812107c0c48d1319ce030c242806300ce341c02c92010cea3464684919d0f1236021a7c0030b4a11146f983b9077e13ac1c4834f0aaa3e621a7c063127e0d3c0328d010312016423586df01a6339c21289308dbf1b7c239446b88d61ed249fc087011a339c20a8d128f6b018c1a780651a02062402c87b489d737cc35683b9004e005c1cb84eb1baa12f469984db12a913ae013801707720e5c25e8df30d5a0d9423384ea8b4b37cc1dc8365000601a401380170b4a364c70f86ad19aa15542338f99097a24c449f4cd580d2018c6888e0f0d5a01946e68189087603640338dfb0772016466a8e210e0a1c2c39e87a31b4611cc6eac6590be5368e2cf8def007608140f1c1c703c5335603480631a2201946e68da31bca04cc66a4da389e201a40318d111c1e01946e681890876036402c8da30e161ee42984da380d2005c043808d0112368c70e8dd502be10540544e0f80ce01a46fd824504a2094c7018e0f1c46389e198866d0b5138860618069010e02346d18f611c39364e1dc8027002e364a70cc6e30d55384603480650d1e13622d2c3b90b4a15b46ff45a58772030c2d24dff9a621b12299c7b90a6537ce001852b00d201941578d958d2613626c5c6e3095d35ae05f81670379356e06b8207048a1c0436c86e9000201e2698c0c3083a24f42404d0599fe035c03480671d8236dc01d909099ff09b41038ee08f7f147c1c9439f802e345c05542bd848a071c406809b073e1be43a281f28427080c91c40039a0a0af41dc80630006084c2b385730ada35e46a380630d5a1efc2dc8d6a8f7f01940318d3102f6036c06187bf00c634dc6c486c500c6019c6ad824500d2363c02c8d7d0846365467f843f0086203269bc4c11b15084e00182bd0772018c01380171a6e084c6cb83bb1b2636222d4c0c10521084e15e8d05000634dc1dc85690ac616a41dd8063004e005c6f982131b2635c26f9c06700c6009c00b8d931aa9362e6f987548427362c362843900ca018c00b8df31a523504356817b1bfe358410985f30c5618b40558d4b008233da109c24b00c6084a6c5c06500c61b146f98d291a8205ec06e86ad1b0b10e403180591bfe3584045824b0e021bd470885f30427199441086711b16) (ReplayFast.packedGroup 6 0x19471f80e302022584033870f1d39039e00181ef00720ee4034806700ca04d40f287bf0fce02d40bd817d1cc6393c73b8e59078241c41038e6d0dd21bac35687411fbe1cec0f184a90212003c07381f1236e21320f1c06500d2019c7278027002e0e5c723859f03c51f9e0f78003026a01a403380650fce3bf473b8f230f271e4c83847e783de000c09a80d5007216940d887350dda1db403c47bf83de0354001803900d2019c03287e70b4a1efc7748e6302f6490446747bf8fce16940f783c10f7e000c09a80d500720ee44af80e302f63f822d2c5550b49257e0348065004e005c73686ad24a616e23f3c7bf03ca07bc001806900ce019479c8efd1cee038c3f383210662335c81947e78772030414582910c521ab436285210a4a13ba3dfc1ef000604d4414479381c61e4a28ec4bd07250d9e2d2886883cb07bc001813501aa00e41dc80c3017e01a4011851d08fe12143df87f52116148c29385190836055c40d886112be0d9c0f286f904a619d46dd8207109d079609a80d5007201a403280590dda01e483881e50cea39620f2c71901c61f9c0f286d692bf030405f806900ca370c7368e8904a6038c82886f91e861c6487b495ba06e41c23fac0c3077247f485d847e8f7f030c1dc848508fe07bc034800300ce1efc6db842121151efe032806900ce393c071803904a61be438c87dc8edb33fc0348ee10e3b0814763451d8a3a0ee41cfc56d073d14760f78003026a0404882882883df01a40318003077201946b98d2b01c607bc6a1812f02f6048438c87350a3a1c746c6856d0f7e033c3b647bf8aaa018c03480651a5605ec09781b08edb0e7c67c471d8aaa018c03480651a5605ec071812f02421c6439a80dd03611476031806900ca34ac0018d7303de350c0bd80e3025e048438c87350e2e0ee428e8d8d01ba06c42d2c55702351476061847f1fbe1bdc031806900ca34ac6a1812f01c60c2c67c841f210e360a259c08b03961b52185c03f04a7033c04d41ef80d2018c0328d2b01c607bc70a832100c601a40328d2b066635fc0c380671aae0cdc6b382450576049c38e876d061507be03480630ae6019469585691b1e06246c6843b01c607bc0dc852100ce355c06084b31a6a0224129851d1ace037c3fa8ff91afe0adc8bc451d99aa1b12129c06300d2019c6ab80c1048a094c6b390431b2112ce03180691b1a019c6ab80c100b2057c67c86c5010e00fc069809b19aa1bd46b382450e0107be033806900c6355c0328d2b017e008c83081bb037a363c19b83330ae606246b38d7f1b1a091406f82bb08761fd47fc8d35103e3fa40aa4043804e005c28e87be800707bc02180031be60ee4061847f0d5a1694277846b8a46003624b84c4800700340f7806900c6000c6b98d71077635da001c1ef001a12cc02180030a560ee403480650d5a11aa410c06900c635046a283bb1a85203e1dd8d588a6733f41dd8cf6871335941dd8d68808700340f78003018202fc034806500c601641c4895b12be20842998d831a8634ac68885730d8a06246c6880f087633e402180d319aa359c122880c8a6720841dc80bf00ca018c2998d0f1a5235040c485730d8a361c40784e319ee034c6c280411a9514ce29985730d5a20841dc839d8d8a14ac1ce4533877611144108555018202fc03180590966205c6a281890d8a203c67e8cd51ad2034629980d099ab19c47c440d1810e0914068870a92bf256c00681ef00d2018c6b98d711a7e0eec2b98d76873f1b140618423073e12024adc0030a56068c0f7800d10421b141dc84e30739092e122824a9043008c00b856d0a3a148408b84b2902f01940318d29077634ba402c3b91c1912ce03188171a290e7636184b30ae9092e1258d5c83e70ee403280631a520eec0f98d2e871300340f783b900d2019c0318d571aa635541dd8d5903e715b4356839c801b0ee40348067001a07cc1e083891dd237ec77e86ad10420e7625986c487130e241ce8805127f15b43624805873a0e2400683b9100a24fc034895b0b4a37924adc0c308fe02fc7bd81bc927f00341dc806924be3aaa402c0c3073a0ee4242847f071207cc01e800d000601a40d188050a123b149008ffb1e7920160bf80d50186121423f806900ca016449f8dcd0266383c90086751c46380c224820700f21ba48ca87011c3a021c402493f818611fc9308754873b0e240f983c1001a01a470f8ed5040a0e72467c133212601e2410c023002e12fc08b84eb8a4213ba1cec06500d239dc41581331d721b142b78d6a871307cc1e0800d077201a41ce8389038e3b5435684b2873b07cc01e83c1001a07bc00183b901860304034806500b200944678e630cde35f41e1818909023cdc755862f0c42108c22080d5044e36fc782824b10190e260f983c1001a000c29583b9018601a403280270d5a14042598e771e46062406b820707120e7440e85f30b6648e4315861f088210047ad44b3818619bc6e843c38ae647f21c4c0c100d2005c012866f0c3a189c314866510420e221cec0c3018201a40138017004a17a4315861f0c5a120420086570713089c0558f591ebe3c242598dc683e700340f78003077201a40328f2f1c2639b40c483891e9a036421d86ad073a0f0c759856f0d8a256c03480671dea140478d8207048a24fc2758fff03e5256e03480671dea)))) (q (q (ReplayFast.packedGroup 6 0x1be2aa804301aa000c0978212808707c4356809706ca000c1dc806900ce009c00b80430502104c426806f072e162c2ea85d31056212c35586330ffe1e4437083c50cc2081c1048e8c80df07c43568003012e0a042098365078601bc1e243c3800600e426d800303e2025c14084130d5a0ee41e14281808607c435680970772000c1478741007204c414084db07871c4c7d8876a850303040138017072e17544158f8905020f0c4ac4741877207c414780430d5a025c1b280c100d2019c03183c51ab2353c3c887ff0e8215a470885d320861aac6b4820311151d0614780631a9e019c6ac86ad004e005c2778e15097a1b142dc83210b5e35a47d18395084e33f2021c1f10d5a0ee402184ef097a1b1449e85af0bd11cfe288848b095d1c4e071884309de157c254827d01cd104e35683b90186018c0988d451a6224fc2778485097a422a0f6c7f90a22122c0f640978006025c09785a501ba084e0bd81f581c63fb409041bf838e084a04bc07308720efc1dc800301c607c40318097008606fc67586ad03ca16e42778d3d095212dc03180671a76009c00b83950b3e34e402281c70406078439f8713021506fe05f8027002e38540de82bd06660cdc03380630a4e1b1449e8427082618ac6778cf119ea33ec35685e901be09140c382bb011a33b42d9820303e9010e1dc81f1008606fa39ec93d0b5e17ca0f7c3b903dd025e0f88097097a0ee40dfc6c5127a16bc35685f2812f0ee49378027012e1cf400b81bf07251cf61dc926f004e005c1c9845f1f2a3e62396c6f50696467a378c17b01b61b621ccd0350e9e0e6228ec06700c6203c6aa41e381861ab433a850103c50ae60bd80e31fda0ae2284c73503610ae607390f71bad049603983bf0006038c1dc812503ca1f7406a803900ce1c5c38d86f70dde094c03c8db9040a36ca092c50d00e60efc1de81f1000602fc01186ad024a149c28c852302ae3a2c31e887510c21aac2458d8a83db1d8c257412580e60ef41df80671dee05ec06a850d000600e407180c300b2009c092851b07fe3d4c046843f06961f7436c87170e3e1b543c781ed075104960f88073077a0efc3568ce319ca019c77b817b01aa016400b80a91b8a021c43488750d5620043e0855b088a04946ad82b91e8a3c747138f5687870814764428184da081c4ac427da12e1c5a0f8d203000507be02186c483cb009c00b84250a39078e49f8484837f1044362411b82f60426071812081cf0624090407380060ee4061806900ce01940f780e700e63ba473181310212482c79c857308fe121490086590a1219d479e8f0f0492035c83886f10db60a0419081bf21150426001806500d201cc73181ef0262019c77480e700720ee40848f3901b2046c37481f0823701cc0f7800300ca01a4731813101c60ee401c80e702123ce406c811b0ad23cec0c4843b03c615bc13e8f0f066a0794362427d80d2019c7748059040e0914423411b80e607bc001806500d2398c09880e302363cec0c4812103de01cc03483b9000600e407380651cc604c40848f3901b2019c774871b0dde07c67f28ecc83c701940348e6300ce3ba402c82d71e52094415d881f0eb1046e0398069077207bc001803901ce0194731813102123ce40338ee90a56004c08d895703c607c417f82bb05ae23320f8c0691e1e068c794833511de46ec19641e383de000c032806900e6398c09883b90072039c0848f390a56046c0338cdb1dd1042603480c30ae604242428dbf0a12047e06690908213030c00b8f2b102101ce1dc83c3000607bc07381e3007201a408080650eda047c09880731cb2391c0f88e6b04fa36ac3a0810902be0394719427d80ca01a403381311c9e00e404d86f90e7a077a084c06500d2019c727824507720a3c73b80590e82057c0848e330e5a1cac04481830db602dc231827c8e8302fc00b81bd015215bc25b410980ca01a40338e4f048a030c0608059004a057c71980890306429c0a281431caa13c41728f61044a39d411984371fae0c8408441f180ca01a40338e4f1c8e071c1228027002e0ccc3a082b703e21d0c37b809b1b5604242d7870f884e0e5208fc1ef0006039c0f1806907861db401c810100ca1c3c06c80790dd21c543f3924f1cb2038c87b91891e3238543a08569056e3c940c4811e8fcf01a40f180390202019c0328e4f1dbe038c032806900ce393c06c881900b21db403c86e90e2a1f9c7798247030e1c0421b883d1a0a105477d47e780ca01a40338e4f06661d0470a82b70ad2047c0c48efe8e83030405f833322920c7a387c1ef01ce0ee4034828f03c6019c77e924f1e450f0e073800302020ee405f83c31f3206f4292800c8787039c2b786c501ce07bc00183c30d5a1c3c098884d0e82136c41f47bf856e40023a0c6ab0ff21f1441686150c5a188c422922510911c3e0348065110a39da1e1c3b9051f030c05f83c30ae606f47bd847e83c7078c0608cd483cb03040138017127a0a3c317862d0729078e19b8108837f02fc29381be8213418c70a40e783de000c034806701ce3a740848ea503ca078c7058e9483c71c3c11a80690d8a108421281e28e1f030400b80a70156149c36286710519079603480391b5e03340f286f9013507960348daf019a019c74e810112c21bb47f28e9483c73acc1e08eb88213000c07381ef00d2) (q (ReplayFast.packedGroup 6 0x1dbc3fb4ce98ff23f3a673c2ff1f990f0e28d83c299cb18645b14a7194da144c5384ce384da08e266fc619193d33763d684b499b70bfc3674153894e054c2824cd7862a1b3266ac35908a61002669c48b108d334600189048b471abc2bd86191f3a168a667c6af0af61864917480f84ea203a64ed1350ab91f0e3ea87c32445258618087909223000c48848e78006239a485c0031215257e063812c92b7095c11649598c3647c249fc8590d5524f61bf84329263128401a48fda0761a92467c6192229221622f843290d30d8420348598a4e1fe440087630f8244a2425d1250ced212622f865c908f1abc2c0869d19b121162c585d289ff1a7488b84fe9043065407c8156903f0c343664819a2f612c240bc751080d20463f0865c901f3c4c75085571e29128e251812909b11eee3d887ba900b44cc25a47f5804a030411647e78ac21ee67d886aa8f270dfc2d84791a0563da23b6c38d0b611dae0c680ca8eb3185c668474384ae0a423a0c00310b11cf600188fc8e5b334c30d8cce8e3b036483f4713819e4272387c1831fe117a606c923a8b73474c8fd45a581be459a259c05f096514ce30c922483bf00ec0ef453184b6463228ec0d321950846126821083c310dc0f044338a4e10ca280c25d208513fe30b92108973146c89b44b781f243e2249c0cd0139116e30f914083e706640f9441b8c0e3eea209c25f1ee90f16301841904660f1405544118806100424c835309890f1600e801f044e032420043c3829e141434982f8874b117413180ca873f06e4910439d85460b421c4c30f0d950d9e3f0865e8613198c8be86aa857b0ccc8bc42b9853a0bd2147c34307490a062a4915684fb28f417d8a4e84a7092c129861b1935094e653824b8c2e186464e421386d62b7a08fc037023d07ce07f84fe83e30f8c8b641ef893214120f2c69506ae078e2cb803483c30d141f641c78b8e116a0dfc1cf1f6d050e76182070e39049607c902281a306ec0e0828b0522025e2908d1680e7014c053404381860304313926680070194031804303e201cc1dc8067004e005c0688003024a348468e828f1c2a025c19083371a463e6425e8d1f0d8a3e8c2d7870f19d104961dc80c3004e005c092847f057a025a092c3b9077a0efc061814322260ee41de83bf028606fc0924143817e01942938143037a39020a1c065051e106c71e41258772030c88983b9077e01940338e511c8236b470a86ad0b7239241908fa31cb5000e0688065008607c403980030772019c0928039077a0efc09a8143038e078493d8e511b5a1ab42dc825312b6396a0f0c3b900ca019c02c86c30a323a1c0f0841b081639346d48e311cde078c043843f0972395a0f0c06700ca025c7288dad1c6a1044043825301ca39ec3968e48838f050c1dc81c703ca108404b41c78772030c88981bf896e025a0a1c3b9026a03541df803900ca030c0338027002e11fc04b8e51072a167c7248205038e3f94375873b03c104960d180d1008601cc00181010772030c0328063004e005c092814308fe025c697839306ce12f40ba41438006010c0328063024a33a401f808700ce34840d180d103e201cc08083b90186030402c802504a61bd4392877d037e0d9c69791fd090a422c20d8519081634a47438d2d0686346c21f83ef01ca05e424981430bea078c12582e5045906fe2938174824b018c021806501a207c403983b90fea025c69781e50b4a1ab42dc8d2300c601940338d211a3e080c44140d1808601cc00183b901a204941de80390ada159c2b9855500ca1b141cf8d311c7a39cc6d480d5026a05fc84e412581a2010c0f88073127e0ee469881f281a3010c0f880730772025c356873d00e6010c0f7809780ca205c1de83bf1ce1010e03980690086025c1de83bf01a204941098dd90ad237a40c481be842704940f88073012e0ef41df804301a21ab41dc80671dee000c098817b0f2606fc78e8f550a02158c362412583e201cc04b83bf008603443568003026200e408083b909de1dac24b8801098a1f04092871281a30ee41478003008607c408083b90186034423f846b1f3107b629184c481a3000c04b8131103201cc1de804303e20ee403385550ace03440bd80d5037e3be43c982b8837f15540018097026201cc1de80e3088a039c26d871f09c620fc3dc884d0a6207b435540d180ce016475b8e9b031211140f18d5b1d45025e021800303e20ee40318097025e1ab410980d10ae6159c2b6827c81a3018c0398043000607c404b812f042620842b480d11b120eec6cb40d1800607c40218097050204bc10988210ade1b1403984450312000c04b812f0086208428e81f10426136c2aa86ad0182018c02c8cd5071206fc0688532837f0ee40318017015618b41198629100a17a46c38d611a9616cc06f808b037d0a060978213104215bc35683b91bc21b1213ec39d1a8d084e08083b9018602fc35684ef092e13142928523037a11fc4104097808607c400183b9012e3e640808497098a14944144097812e138c42640978086000c071807309b620fc35587f90ec6025c1dd84390e7e155403188410a6a36240c48930812f1aac3ff8791078a136c41f883d06d62114037c62b1ed9010e0f8800306ca025c3568043025e213418481f10d5a000c021812f02f6038c1dc803900de13bc254827d0241) (ReplayFast.packedGroup 6 0x1e426f0c1130569377e76e8ca31ac5377602a83931bb70a6c1ab4dd98256136207ac0f501ee1a526ebc52721f5375628d85029ba71ab47984dcf894e14126e6c4671889103620686c49aff122c2888d7e9a9f000c44b45fd84160fa42fe45f98af617e208ccd4f023136ee18682f2823304644cb802482330a746dd81189b97362432f4dc589161a7c6e24dbb9b761a8c08e4dc78d3225626ddc0251b170c548664d898c663f6a08cc29d023133fe18691df06791f0e29f9228823304643e18b6a932f0c3486647c389c6009215ec6651fb5046601284e3173a00942718b79004a138c25c8119028f14445c241198972009429f90cd19ae138c08c814719fe265c7ed8633170a122c3e182bd244222f423a42bd82ba0af41584d7f9afe1fc26c3c5210d89346e170833a8f3f1e5c3cf4d15991a144464041478632051c17a4d01862e2f2e32586ca96df0dac6224997862e0bcc13186ce88eb11d4065495f89b20ec42774025853a009244fc511179520666c3895e8f6b1a540f1c59503c513d60a782f4804b448c01242ab8c32461a113c4a122d1046630c8b9c804b009408c82ab170d072e3da84b08233046401282ab16e20aac0e58d0f029e13d45be41cb853a144c58b8f690ff21d8c25c8b7d0916362a08cc0250556363c5c94025844e046401284b917122dec30c85110916206458a83151a1e342409e820b0395206608c802509722dec14e82270d3e371a0e5c1cb23dd089e0128b6e823300946c78b8c804b009414e8119061a207c36584c71a2904661138d8f09720a7427a8b3d1b7a34044cb8119035a1aac40087231b1204da40bc13d0fad1f0e14e82f90566082c080881889eb122c14e851308370acc0808299a35e1aaa113c29d0972363c11382b91252106c1058513027a2e142458b9d0c32072c3f086cb173a18641058633102e0a6432e836508be2dac159852702c210aa20dcb9f0733428c5b542279b1e0c546de41bf8aa21b2208ec2e3055d009614e8cff023a346c186881f028e1b2c4948551044e106c0df802485331f0c6d5411d897233e46e784b91b9a363c08e83151a1e342409e820b16ea2db459d8995035a0a6435542e59b961aaa08ecdcd0972047415c8929027a082c5ba8b6d16762c444ca81ad1ed20a663fc88010fa6072c3e088cf09ea15720e5c7b30fa613ec6d5852b23e9047625c8cad1b9a0b9417f8b6d16ea227c59d8b110af61a7c4ca81ad1ed236ec3fb880110061d6c3e0877b0ac21574196852d01be0a6434582c1057e047427a85fd03960e6214cc69f167615ec44f869905ca06b47b48dbb0ff2200440187ed0f821dec14c85610aba0cb4297852d01be0e646d5865b16ba428c5bb439984860e626e8c0df0cb6092480b4dcf9b1e2de26e6c61916e9372e7b891bc9b8f36243544dc58d4a1fe46e1c7631b1536f61718fa09b771f543fd8f6916f136e61b58c469b6f0c9c6d9d1e50cbd36be09e816e9a0b3f2439f4819903236aa5c8cd050c2e18645c84dad8a2633e26d5c57b0bf536a63578f9d244535a66b483269b4f119c89c4811a43220426d2c6c91b47134c2e94da18fd615ec8e14d9f84ea2e6a6cec5810d4218d46cdc1eb0b7936663658d9788ba1b326c9c54d07ea141a40bc457102d33966728b668b471a642d14d9196d2156a155c4b920da0aaa6c6c69723e135a6370877699f7031c23f42ab9a9e0aac14e8cfb23e6058c1594227861a24a468c822699f718942f18cfa96d318cc6ab42ab9a9e0aac5ae499384ea0c22155c9931a9e33bc14e8cff1afa226c15586ab0ff21d8c6c6499396c2353c4c9830d1252360c27786cb103e098c22e85d90cad264e4c98b6916d60a746be8aab09ca0a4c243808116962ce403b846704ea35a26c7c6ad1f412436001890c9b1b1a542448d8b8962362608082b29b0f11542014d8589421a526c1c29d05c20aba6c0c2dd0ef135fe3d884fa9afb044415947e98f821fa26b5cd5b00a605ca3efc6a109161da23b7c76f0fbd346e1868d1a99f70be417a826119f53596369877f06e1358629586cc9aaf14ac3644cef99de355a6aec52b24511f5e24587d69ab702ac0b94cfb99f6089c6acc01d00660e4a6abcc770a1e31d22c8c58b0d290aae2c8858f055512e62a484b8995b1ac43578cac9983144c2888cc09aab023c04a80bd236520e60018838843f0aa41794025804a076410f80ca995f143c6574cff812200ac67f4d4f853a448a6a5c4031a8f115466e4d378a4a044c0064d35832205ba699c25705190bde17a82f701260aa2698c09101260bda155c2a9006a052c67f42a985520aac01a4d2f811a45d2696c1c102e1346e17b80931a3534a6064828c92bf3ea4201895f09b1348e186833a9a3f07040b74d1d84ae089a68dc30d1f820bdc68cc2630d95340615183151a020b6268ac2f308361a52689cb670c2e2da2688cb9d0c2e2e7a687c2a3062a0bd2684c2a3062a0bca683c5130a1e32b20f2c03505520792682cb9b0c362e3a681c12d09b134060df82f299ff0be417a8261044d33f631390ac99f733c41134bc39786143c5e24cf996da143c5b74a7d8c52446a53dca7b0a1e29f267bc1a30f2133d630c918524452dfe2458b7e99e316442d84cbf8a22144c65f4a878a22144c5434cef8a22144c6414cdd88ae1b223e4ccdd0f9133b62898a2e99d7))) (q (q (ReplayFast.packedGroup 6 0x365e6cb865684c7098c1164ed78d4207ac4134ed59cda1b32769d1ff019507f67e881fc824303a40904757a3463ee213dc75704f538be0be8e2e9da308c41464ec9806e01ea752c61b16a539760638480872b006c1ca4e59852e0bb23a9c19902a9169612487530b490e5601883949ba310f46e8425f8116090c7eb41cf839e097c0fd481387b6204a714c449087a156a457c61f115d017e02e805f0585379632e81e10bf1368631482389adb0ff488745058a2a14e4282426784ce0802673c5170501334625b84d892af1b242a483ff88aa0ffa4aac2db0ef1254616d90d48b431f442d04483881e120a4a6c5491bc9252e3ca91770ee614ac8dc8328928b1a646d042218442085c012491f9eda06f2482cfd103fd23be01c80e501aa051471a807a91bf10fc1a583a091a303940bc814483af08a411281d70c15049e0c48126919b0f8c2b38df0915f163430648a799ce19da441c6450c1907be28b81ee9023119c30d8810908b035c03e48439a2e009231dc297057d16f606a81af204201ea2d3c513193915de0348065093e152426c43a39aa616dc6b940ed910603b42bb41e9a35e1a92076c1e9129a1a7435180ed0b7a23bc35287f70eb6169c136866d0746233493488271b7a237a1d1c69d0d4a200c3bd83a28b4f03b4453863b0c5219dc00189050b4e03b2413c29706020afa31dc003120a03b42f1894b114e07a44a6869d0d4a1fe431986290b8219144a845bd81da16f431988a7051218a40f4894d000624142f1894b0d3a19144a8912f0b831f4c2d0c5a1150d16f645380ed0006241453e85a788f6247a2d0c20b04710e8e92386cb11be0bfc76841e981da000c2ee890481db16f44a581e901da18cc4aa8003120a177c4ab83a31c5223321d1c95503d2000c48285df12ae16f44a5861b01da18cc34f86a50ff21ffc3e286e10cbe210c1d185c104da080c77043a392aa03b4319861b0d3e1a943ff86e10cba197c13b800303d216cc41384390b420d0c7c383a28b4309c413b869f0d4a1fdc3ad87f90f8a186c2d385a103b6077410186890afa3aec16145c18e4219344a845bd83d2176466841e983d215de4ab800309ca24120f4c955129a03b406180c10cae18cc34e80030d4a24143ff86e103d223bc13a865f0c2a186c48f894b06fe12ce2c685b083d303b406180c10cae253434e86a50ffe1f2c31987f91d8e49a42de85791296187c3fb875b119a1a2415f85830d0e17043d980030bea0bfc362850d0d9a14ac2a4894509f210fc1d087870f2e0fba076cd6d03d203b44a6869d0d4a1fdc3ad8389119a49a48ea82bf052e237c18686ca8613188c45740ed92aa000c482806700d217644a5861b0d2e07a4413806300b2174c1c485770d22164c46686cb12a21a7c17f830d0d5e1a947b98cf511be1fd43fc87ff0fee077414b86e10eb60abc15f87ed236e0ccc198820303ce08148f3834701da34f4184865f096605ec06e90c483d3019c03481e9108a252c4aa8003120a177c4ab8ed31d9223320f4c95511de03041488827129a18ec46889570bd617c434e859f0d4a1ffc40186e10ef607a231dc63b1adb255c468cd57002518ee4a6895501820a4403388ef04ea3b8c31a89510006241476a894b0b1a187c1ed85b083d3000c13a806900ca018c02c81e911a2359c72c8f2707c238541ed863b1e463a9478d80d902f604cc01e8fd491a3000c03280630b6e197c3308e5d1ada1af41ed80d9065e3c84099834311a13b56351859f0bd53b4e0608291056e1a8c033806305c6328a764c06900ce019476485d30d220b6417f86ab1006491c1c4877b11be23bc13a8ed185f60c9a764c6331c5338a44778ec785b648f2714c61b0d5609d48bf45e9887217a22d2c2490b49046e097811a9baf18747144dab814a375a2fcc6190bf1364e28c8d92950f18646d54a7b950e29ea761c61924453b0631591449b9314546e4414d8a36053275dc05d24f11d363578f78885b060c3a640fb833603ea215c42d0d8610aa75bc3c1007a01ea000c1330bd20efc38d87dd002200048814eb38506032a751c53f0ae939ae28a8e6a9d1701547d781169d13447c3644e878caa1b2a73dc2751efd39d602a83929ce7068c4994e6fa1ce0ce2736c3130622032a735c5390ae9395e11f823d050608b2027c04f0101104e20985d29a5b02440478d2c9cab023c04a84309c9b110427b8eae9c930c041934e478a22247271ac7270dd538ce6218513188d38c60c68fd29c5712841b14285847a08fc142822c9c4f05d40b8810d1c4d372629a91569a17372469f92651a15126e1be849b098938a6321860c9c4f024401a4d2d817234b2712c19f05e9388e0a5810d02e5388659d8513167d387e28985609b9f144c60b414d829a373a70dc49f0d29385e12b82249c2703141454e0f853a0ac2705c47f0ced38260cb8fd29c0f0984116435f86be0ffa702c68f0b61380e13281fc9c033f4c0b74dff85360b426fec29b0d2905260a485049bf70a9c34a4df9821a0ac26efc03900f5328e6ef8d4919463afa669c2970d2e334a6fac10d00690a9e14f82a100690a9615282a69be7014c82448478d2e211a6f2c49f1ba9377e6f28dde854f0a9c01a4df1889e11fa6f7c00310f537b613381fc9bd70ad4159829b05c537a690982b3053e00d26f2c2090406354a6f1c30105f6) (ReplayFast.packedGroup 6 0x13e422f83e91eb50c9619287e6a103148c7c6507f84da117c33148438a36210a83dc62921c541e67be80249b231e5423387bd1b2247222c2c5790b0a3592838c54d21ad10862108a7c901706b4405506783f207626d3c5131b4d418e34d91309b5f45fc35244fb8916475c27d81011b5d410e2c58ec09d6315e46cd4e698a721b2272ace551add15967588e69026635ea2a5c54b029110862b286c5084208fa7a6c6990d36315a77dcefb0d2926662c98597045924162b9847e913301547a6432ba0a20caa169c2d305aa09940fe432b8d5a0abc1958aa92036176c3498905194619c482186c4865726441958b3705c2254415786931552406c4cc88991a36412612d828c9c2f3a441028d3e96ab3a6472581331aa522661958b3705c225441578693053e2aa480d899909c63e8444c889721e6385c5aa4999867226646514e17853e1a44814828d217a03142e981bd076604441534b5595522c8c5868b5503fe07ac6518e851c2e0cd4785cedb05d23b92195d05109be2d345ac8aa906420a4c3568275161a41247d084e316462d4418085131e160cac78f505185ba4352826c45f1cd5412e0e18d0aa0931a645a9869b169a2d2c822c62b21591e9e3d384b0a0872d2c2938a0e896740bc366432b835a0bfc35e86150c2e3a945ab8b4b0b1a35b45548b4f04ea0cac3b9876309663b041b2873f169940fe30f84b2a0771acc14b87ec9d9709d45544d6d8a92127c89e43fd87fa1a3c6b64e459d7e3b2c15d8e44a06b0f84243400188720002334c6690d8923be09a88ee8c9339b477e86488b93172413350338a8640c632986c8a05f0cec19c845d0d9540ae50682fb1415084e1098aeca043034c01b92712099007600e802f022d405e13290aea003044408681e29fff015484d421384262b9a7fdc64507113fe683d86cc81631e1c37583a1016201ea1e7c3cf21190fc622083f092633eec21c927481ef03dc4984ff1a2563ee27e8c0f302ad3a5e02880a89d1f0a541594e8d8d863f446e6d14f05651eee2ae87bb09f134f66e68c8a8dcf0c047b286e7065514ee29d81489a73358c78983c11e19082669c82091a7a081474b42098412080c69d4d399d1e34e41038e8c9ebf18a47af41f385e207ca7f6c623043a08f27f4c6271ed9251630c89449fcb04448a4438b8c8a1b2a0f6c38b03d935a66b4865e9bb3154c6ec4fe3812a11548c54fe188f23e3a7eec18d03793f5e0d6914c9fab18a431784809fa30df41c784c31bd13f36150810d05653ee631685b0998304548a443fd87fa1842659c115056532be6608caf196535fe34d8d7e8e5f036c7dc404d809a434a37dc43b01a613dc0a2872f0e561e6c37d83ed000a026a7e4c29b05b13f0e01e83c11ef13f0602d908483ef07dc2404fbd881212027ddc3bf1ef13ee612487049f6f13343644fb188720eec83c48158cd6114440a4f7186a23dc23a2c3e10e8a12027d1c17f23293e7630482628c7f0d2c31f4f9985ea08b22e7c5cf0d29181e30386948c0b115c30291989f2b10f412a8704908b081c4224f898776427a7c3d1a3045920561f090668e8b0a340fbcf6f0909002e21b834507dd00260c3805d057600243828ff90e8a003c0fb40098012002c40a4f7f8f12237a068c19101a13de606c807c9eeb16dc1a1844707513dce2b484d88b6b18b42da4f718796071a7afc62724292ff63578bfc8b7f3f3c67585be9ebb132434a45bf8af216fa0a4c51b02912ff635886b317f93d6e29384289eb3466c6b84f578ba617ba7a9c54321ad389e224870091c340c423848a985f2065c1794421884237c2435c963140206b44fb40fd81fa0552433c2e11815218e35986af11c1217e7b48fc31ec90086010808f005a0064015850d10c6389c433850f10bd218e047809123a63d4c0b688630a26217e42f88a910d5391e04780932149246672389189eab0b6c18782d29ea7474c010808f005a00a400c802b022e146c7134f51a39a34b2667c699199d3a9e04a80932089397e04780932389395675381331cbd35563158d5506fe39527a7c0bb0172214418f4f4d89820e5a7a5c78f02f93d260498091210128f6520851314791d4e01884a5221e1d4c2814a95950a144c54a4f47947e143c5204f45843a3d0e054823c9e7b1abc30b86a69e7715243644f378c36197a79ac3e90bf13cce8f488509e63038c073412381c6048a797d05711bd125624a80149e571e143bf4f29883e4432793c0d324e2237a792c18702113ade06c8eb69b5318646d445a58aa2435a06fc0df0b4939be2e983b10be5366e3508d9a9b330b841868d990d9a1b2c7378d228c1b164c326860c99c70bec1808f65064e082c6714f2386023c7a790c4d30ead3c7e35982fb1efd0b362e984c713320b3434a4f1d8a1643f426c41d184ca07ec0e882ae933309943ed4971933225c47bd89d89333276431789989e331a542e98fd11e313c6e10c82f89e33099416681fa9e2b067c8b94f09a0523c1e14f82ae9e0b0bec7244f01861e487c1c4833b0672117622e90e69dff19343644efd8aa61b32712c45d08aa441a0ccc1991c493bee24f835e8c7707ac31d4ef780b63bda77cc0d701b6037c6a24ef780ba01846954ef58d5a0f6c8254dd78b26375a779c52509893b8e23e90de8c87190c8834edf87f20d8a76cc0cd00f905f60be80dd0e15)) (q (ReplayFast.packedGroup 6 0xb144438def10ae04e40d6852e8273168434e86a510021c8c00180bf00d2019409b81390072140471f81c1203a15a42aa8e771cf210ec38e4501817e09142d0869d0d4a20043918139026e00e42db87e7038215a480e8def000601941ed887b1cfa39c473f84450a02396c42286e90f0a427a43dc0bf0b421a7435288010e4604e409b80390fce07042aa8003105f10e438e47e79bde000c03283e107b6390471e85a9868624c22d0c88b09ca37ba279c003121a13ba162c00310f60b14272888a858b16cc12280030d4613cc2d487e70d561fe43ff85850aee20bc31985a109ba13841718fc9110221fc07682c50a26122c6e145a18006242c483889711ee18bc2d0482f800615dc35588010f8201a403385d31fb63844076852b105e240492d914c905f01a403385d31c2214ac7ed80ed10ae1aac40087c109ba20ac405887e901f069474047e7910e176443d44f38bba37ba24ac4f309291d5634e86170c6a36ba39ec0a50c5e08fa14cc62d1b0d09161228299101e20fa33ec2fb1f7d0a66122875505322132297c4e101d914b628884fa85330a6444480ec8533491442b8245105220bc34f8f690ff21d8c29781011c1e20c417d852d053114be12280b30aee210214cc5130d4a1fe440087630f661f042bb88410d62122c39f86a706ca18543f3883c848b1cf442b880f11d6239414c8245248a2322122c82300ca018c762806716aa0ee47b4880110061f043bd867d088a13842bb80ed127206b4287852f1c7234fc2b082bb01b20914196467d9ed220043e084e10aee03b47eb89388533215c47288eb074e040439e829909c203b4289867d101513d614e84f49c2b0a747fc42998a56239447583a70202019439e806909c203b428984d909120a624aec2bb1ca9091612282071f8124ee2bb894891cb23ac3aa8857018202fc032806321aa3e8446a831f11ca0c0472a48f389c20702475c0bf03822226270873c901f137439ec75511120d94475873d12461d0239ec73d11e6040448880031276203c3fc493b80063da492288c2901f1d8c059880e91d722241b280bf038206ec4758923822647dc77948eb91d6353a486cfe911ed23ae1b2924d1c1a18bc2b88432911349143aa89110006230c34f86a50ff21d8c47588890e7923ae47580bf09b60702475c06500c623cc475873d098235c48cd883891e701940318d0b107123ae3aa89110006230c34f891100061a943fc876311131cfc407c57712011d564ae80c10eaa176c14888eb018602fc27180130382121429588f31bdd1d5640785e111d6215c05f8027107222240768013038224ec0d6852b11321b2433284df0eaa1cf44918ea8911323ac41c80bf09d2222433288ed074e361c0dd4889818202fc444480f818202fc40788898d963e8418f480f91d617b4060829110ae02fc271883901da480400981c10a56490c407888891e703b442b880f901e2432476c023002e361c08b48eb817e434c2958fa11ff123a608080b291cf019c0318ca290af239c27284e109ba23cc0768e1511d6386442b857711da122c28788e709ca23cc03480650d561fe4474852b09b21a4c6e148e98ff21ecc28784fb0a4e23a2869c4ed0025161603480670b2619342e945838b0616127e4c06700ca3f2417150cf9cda12ca6adcbdb08ce2fb207fc0ff1ab51dbe3b7865e88c718dc231865ca1970c7477e46498c9239b4365505f860218ec8da8fcea0ab067c3644f118bee3c423b5c0910ed5182e3058e5681bf10f406f4f2b86863ec4795837089fb13f422a835e85df155c177502f84ea2e7a802c6990d3632da740c343081b018422390048817102c2064e3b8d2a38d625384a5006938be14880c909091096212910c9c5b234471a80788f3b1e740c0817b030e3a023cec79d02f2060c71d479d9c5e38b229bc21d20bd14567c4910b21e10e9604983a485df10dc06e8fa30f3903f60cb82ef01f907de33a90bd08a207da283c5150a6e141a757c19b025905b6757816c80f300e406a813500f13abe91a815a8487022c121870488533abc82a88de8437487c18782db205d01ce28f847d085e01cc21441d9843607627e5c37f0be139661808fcb1dad20361a8874b076d1e4632691068de3064477e463d81a62032296c301052e3da43c891b70ff2200c097817f01c6046c3b2877b0e323d9472c83270e6a022c121863d01b61bc429681b0a18b06447fc480d886e20322dfc69d0b7d42ee14882369f7f0c0472c4a5181fa3efc0aa4a4f949e144c5284bd995da186c57949e793c618644f34bd5835a29024f8cbd50c322f624f6c9ed13de18644f849ed8c36185c4f650a7872a1312126c251049a3b6a7adcf5b15214296001925aa13b25b452581ad14c1425e90e84cf21fa455a849c6451e7541e63498f868e9715443a548efa19241e2302c17911dd0d861b086048ea70fe43a94d999e923662848c193219d3abe21f8eae9f1310e47c450878c5e3f1a699c22f1a653b8e3138ee29d9303347644da18512368276cc0371db1120e22584829107187444150858a2e449a7dec1651d2d190e1f1901a885b1874321415b832a056a142c06108590496314828481f7049407d4d19862234626d6c5551b591fce3f98108878f0f1c84641218302048279cc44b1f7920d641a8f3884cb09941004f5b92ea06b452a47e78ab6) (ReplayFast.packedGroup 6 0x1fe434f86a90f66040442780230a561f5c2d3813d0346079a011c0270aee02fc01186cd103e0ccc7e981e782de149c43e41cd80fa222a0d5c0270046005c8098116834f37bc03ec07d122201f4001812711861a7c0d581cd01da1d0429086c5034e188c317862d1216383467a8906839b01f482e81ab834e01f400181ab215a23da0d5c00300fa18bc47b41a780fa353a060c5a70a56050c158407d818221d4060807d0a4e24d2060c07d018220a4293883c818313742bb807d0182149c27080ed024e23147b488010f82069c28680270346059c2ae852b02861b3419982b0834f149c48a852712363da43fc87b30fee1a7c34b80270916069c14e881f1f5a14ac40b41a78eb61d8c293850d034e40ec46c41a7858607ac49385850bb2460449540c189c2049c34b807d0a1a0ee405f8059037a0304429869f1ed21fe43fb87630eb62194430881b10aa02cc245873f020a040c81d82c3039a0d240f586d310da1dfc2c283710af621c203ec4dd00f904e669f8d790aae35da03ec07d0046005c09c81170566050e03480651b2904e603e80270046005c122852b00fa1384060857701da02fc0de813905fe20a442988750d3e3da443087f70b4e1d6c42a8865052e1aa409782c08273009c36586330d8a0cf430a826d0cd221d4429869f1b5e21ca060c0bf004615dc0ab8139004d01f606084e101da050c4a0807d004e144c0d185771292239c19a86cd0a5615743de8763240602ca03ec14309c203b44a08513004e03040d183330aee1b344a4852b09161eec2ae83e90f7a1d8c03e8365117a36ac49a4143804e03040d184e102860ccc0d380ed0a261b3429587b90ab9069e0d381271191069e0768f6910021f042bb86cd127214ac8a64143804e068c076923d028623247b488010f8215dc49c850f0aba14ac366833511cd050e0768513004e068c033806319460ad419a8101114a1b32060c0c1105a3df441e40c1818222f47be893481831384362828d024e030407683b9028622847be8914828715dc7b487f70eb61fe43d987630d3e009c3628615017e01a4033806500c6008c2898329067a494417f8fd302de3d7c08080b3096208240a1882511ba251c244868b091a06ac0d381e70c76136415f91b7081a1b1c0998daf04063542194c0270d8a185413683310d9a1b2c29586330cd213ec6d789468183235446480270d8a030405f80230aee232c1948fd319fe4944768810a865305bc0808e1901650a3601380c1017e008c691833f0aee3f4c0b88f5f046a0a32161c06700c61a1c34484b1058604bc0988d3a83cf0a5c0f38307057d0b167c481df069a12ba122c11712a9050e034806700c6050c7708d670406353209cc30d0571049e763802682170a746dd407d92821cfc49d4027848a1ab401388bd048a1ab4013891107b60f8443a84331269009e12286ad1f920bfc171800310ae1aac401877b004e24cc19682fb00fa491c46b407d90ae01f413a82450d5a049c17185dd248e238a013c857021606b4076802709c2353a013c857021606b4076813909c203041488127048a1ab4171829b004e005c2f987410b16448c39e83931f7104e609385dd0271049e0858857024e0b1419481ad01da025c7f4885c865309143568329058a049c68b89350a4e21d2194c6ab10061dec0938857065209b433691d506590ca603e80bf00ce018c19481bb04110ca603e806700c602fc09382c5012e070410442c580fa091435682c50bde030405f806700c60a2c19488f304110ca60938857021606b40768fe911350b1609382450d5a178c3128deb0d8a12fc2794139a14a025c3a04127848a1ab417180c10522204c2f58139024e22b209cc0c10522091440986ad0bd604e4162903f048a1ab445e885700fa09d43aa88b2858b091435682e3024f18b481f81268273030414882450d5a0b8c81f88b90c5a049e11c92470fe9042e08584e51071042e12282e310ae491c41882fb0d66213441c85771082137441f85111b1a20a441e86151ef501f64158def09c237bc1f0810b10ae03b40d680bf038237bc031807d07b6350203ec10b10ae03b40d680bf038201f44278003018601a409881270e721cec3c287250dd63b641628de71d723ad46d888df02c23af47418f61030203a409c42c5800601a47bc800500763a540efc4390741049e07680bf0382215c0d6810b024e37bc1ed8e92824f077c162410b90ae03b40d680bf03820b1403480630216350c75c8fc30dd61cec0ef8e948217215c2d0824500c61aac40087c10e4603b40d680bf038201f41948d450276038c0238f890f0e1e2c38d810b10161efc093410b9fbe042a194c03d0686215c2d08def00c61aac401877b10021f0407681ad017e0704162807d0006016426e89310abe15840c484450d7e144c84f8329065e208c3c782511df21c2a162c00310ae02fc034806700c606a407681c1035a3a7469d82c51d3e140474d803d0b5114061ed8dee858b0f846f741a989c237ba09cc4f1028901f642b806900ce019409c8e4f058a06b4076807d088a10e472985671ca101f6033806500c604e4690800310ae0b140d48def035a390c01d807d0de61e8c1f0846f1ca10b162d082c50d3a1a94400872300ce019403181391a4201a47278003017e38dc09b81c1203a00e42aa882f1ca10b1616288868273))))) (q (q (q (ReplayFast.packedGroup 6 0x1d320ebc00317b6302c17d8c450a2223ec322861d07161b2417f819f025e09840d581d7188e169489289cd0cee06b422f80be83af000c7a9905b109506ae13081d703ce1d5a097d0c3025e220a034c0131e9a31145ed8c4300d2302c0d58647245207de5a58629051210820d5c209091631246288c4b0af21a740d58c4d03d218cc1c481f71759082647d829704022eb20f4c0c30f9e1f54543820b1b422d2a0d5cc5118961a74624857909163fec5d6903b19d101a60018c450a2231245ed88fb18a20bec2f792290ec2067c0348c4d0c3206ac34f8bad0636169406540698ec2191c2c9842d1f0a079c78c40139e9a004c1298209188a2f6c6268c430a22122c0348c0b03d2030c17082b5020244c20f4c01304a608246228bdb189a01a460588fb03d217b41068551048b000c867420d80061b243298ed480d3310c6248c4f1e9a091406182fb1886144440487c11b520a346dc80690a5604fe40589cc80d3310c17d85111b520a346dc83690b46012406187f1203e1fac3e888f911ea1b240348633041e083466791c907d611b409f8d7f05de252a146c0c30a221fac37088fb14b605442958521018614443f887b10f4a1ea42b484fa848b030c17d8511189e1fac3708c4b0c6a086e10d865e8413004c1298f4d188a31445ed8c4d18860824624421b84ea2b7a104c0c30a22122c6c6857b11f60bec6058201175a1a7c81d912e8403000c10d41f7852e211a0a0ccdb05d904fe09f81411fdd054600186c920661b343198269109206d2009c15103ce17b477f864d0f2203b48f680130c463c820f3c35f09fa431a0a8c1510d86079c2f641e985f6219a0f3c5930c9a1e443658f851e3106ae06186a682a3471c5a5414385f62cda093c6010d8903b632686ca81871abc0a881430186049c076884314cd050e271814281db049c07681a98a921b320a1c6af02a2050c62c86af18e6030c35b81a702a704048a44151824e1524093909301da1b320a1c1432292030a0a4c6950006166a0a1c127018633040018ce702a2145c2a48153210a474c24c829d0f6a1d4490e80351fce468c68440ed81860c54093829d01da127c0a18f3b096e181c17c4143893e152479d84d90d2a193c1ae40ed824e3cec3578c7101da304c17f8633028501f67f2807c82871abc35a86b915ca09d46b441278d621abc631814918ca297c1c586b10d5e318c0a48c650c3a050c0d58775035209b433b845f024e317435b867903ce319c6ab8fb283cf1ac40618315175e0c5c3578c630292319430e90e318a617842ed90a318be2b841008c6107222dbc0f58ce083571ac40a48c650286030c34286790ff61d7c3528c670d96176c17f831515c231847e28bae83531ac43578c63029231940768c0f0d720c9c17f838a8293050c36481490d621abc63180c304da2d3c311821d06121b1429b860f0b32105c1ff41498d62030c0a186cb05fe19640938c5d01da303c35a86b9064e1ddc37086631a7a23bc52f41438d6203b460786af18c6030c319864d0c8a31846328149062a050a0a4c6b10d5e318c0618149043a2d3a0a4c6b10d5e318c3228c650c9a318431980ed181e030c17982a30285049e35886af18c6030c0a481270a86431a0a4c3170ca21b2a093c6b1024e138c6334143975e2b8435a868104ea1dbc6cd412780061ac43578c631206030c0938c6507160c64065412780061ac448181270c661b24365819f019504be2cc83fe824f19e435880ed181e1ad46d7827515c103b600180c30d5e1ac41868d3101da049c29c85450a86318c36586510195049e3588127025e319c3578c6318ba03b429580c3061a1adc33c86b50d960e2c3198c651b5e1a941368801067a1f040d1855c825f000c6cc80c2824f1524076c81f018503468ab84b72439030e35986af17be1ac45ee8d6d0d662f6a060c1491ff102fe3b8856080fb000c1e1913b043238d2034c6cd0d920bfc31982eb0d1217ea033ce3102e901963138f8e808706340ae81ba804f01040e4809b205a0842011c33501a1005e00181111be9004e2c986230826184a001c01700ce01a4013802300260b8415a82af09da13a434890a1035614840dc913f0006174c36381f70ae9000e0218013004613b400189088087009c01182e11f4202fc15a801309d206ac00b90a10372148447682af0b66010c735916b02e2019411a806f015501962d980648087009c01182e1056a004c27481ab11da19c427680c30ace010c2404065804e008c17082b5002613a40d588ed0ce213b42f640138046009c17082af0286004a021c0430d91018e35985790d2e3f3c35387f90f8a40ec255903880b30d0c1b7402380fa222c09388791bde1a7c011810109ba079c43f402380fa06a403e888b1bde0ee44158023004e03b426e887f01820cc409388791ed21fe43b1869f103a07a46b0851300d2019c032806300b23ecc2d38135025e34846958d27058a10e41288f4a83d31a7c0f3c6a903cd0306076807d111637bc011882b09ba21fc013806700ca0e9c0d1833505ae21e434f80c0834f19e434181e88047069c2708022828714ac0a14023834e137401141cd837a0cfa011c07d10fe073403e80230916079e2bb8880804703b4289812703ce1a943fc8763004e008c19f81a3193a14ac0a187a683cf1a7c43c40238aee049c35588791102) (q (ReplayFast.packedGroup 6 0x3067c690c9023101a62888c4480c73e345a940138182018c009907100d2146424f854921263cec36692290282142c1b08cd508023bec26c8031059e3aba034c0c100c601a40094141832e05542538a508183018c00980c1214615240a040c180c6004c851851b093e152479d894d0d9a48a4060923121324872034c54900d104fe28d9152818733542854069a452425a031c01300c6030c034813f14ba000c86488ff05c2050a09fc0690186004c0eb8a5c80d3004c03180c300d204fc0f38d6d000616e40a1c95109660c440a141e780c60b8403441438a32127c2a485471e760a0432b85c719a104fe3db82d680d301a45078013210e030a034c0c31efa2d6406180691efa2cda034cf4d002601a4061813f1efa3a940a141d7893e15246b685471e76030474486cd0cae171c2e1923282873df40a182ff0351050e5a885131d963c7a061c0130a92030c0098a5b0283127c3668313243e1b246ea851b029a1b1409685ff19aa136209fc4e300c5030e62780630186138c71940d18006031c72e81b48187310c60580691892004c06885390a563d34061861b05da1e543de813f188d0346605806918921b243198f4d05da030c30d87950fc2086a031c063057e004c2a481410286316c03182df0026030c90f8bb10d3e0344636851303ae1a9c28c911c83af31b428986bd0d4a2d640f38a6881a3243c28c80d08283004c2a480690286305417d8c5b0026018c28c82df1e9a030c0eb8c6d0a260a3433f849f1ada0a042818c71027a0fa430c8ccf0fe218cc80f8140851b050c62d8f4d002601a416f806303ae31b42898c1505f6030c35386191ada31c20ebc003182a0bec487828d03ae2ec2146c8d305f63da43fc87651f7e3d9409e820b0a0a0ff42448c7102a315ec81d414380c60b7c03480131e9a050c2a4921f02a21a7c8438b0c82a31a940a887f883cf18bc0f341518fa61464843828d1ada2d5c2bd903b0912140c1f48f3b0c6617e20a1c0130a920544009806300d2050c16f42ef887611ba0f3c0a50a321fe442c914b09120d94281843307ea12120a1c14303ce303462a86cd05fe2f5c4e741e78286186c28c82ef0d3a1b24366863305fe079c2898c691dfe127c33d8c6a83cf186c0f342ef8c36030c35386a50a261ffc60886e10d9218cc79b827515c5054600980630a3214e43db80d102a1075e73486cd05fe09a418e84751ce639aa0a8c01300d2018c16f861b02a2000c0a187b70a72146434e869f1cd21b3431982ff04d2075c18e847505de40cc32681b50ece299a177c00314ca151c0da41d78a723fe4513849f0a7505460a185390c361a943ff86e102a21b243668ff90c660644826865c82a3000c35287ff0dc21edc29c861b1cd21b3417f8269063a11d473581a303ae05444998a4a83af000c3db8e690a721b34134831d08ea39ac35287f90f8a186c0eb836519ea40e45328c6f0c9e06d20ebc5191f6a195c1fa8d930856057c8774143a10e050a031cc5100c60b7c0098b4b11f6296c100851b0d8a2eb4311869f189a1a943fc87d31e7625343198f3480c7310c16f80631816313c03482fb18a23d3471981d680c7313c00982df00d20bb462887b70a72296c0318bad1cd2127c87a92311bf9018e30d869f0d4a1ffc370815100c6312a176c2fb1815034690f80d105d7000c8198ed485bf004c624908716a50b5e00185190a723a2436683131daa11d46a38507073e43ba034c01300d22f6a0e8c365110a1582034d0871645004e0e8806900260b0e4a882098006176c45182c28027004c0e8820921462972104c20900d207447a68a3920a2176c52f8a63149629942458579018627e451382970d42413c76b40698412283c0e88069058b000c8f482c38b4a1922160c6470bdd01a60348a0f0413004c85181d080d30b0410481d100d2004a0fbc22d04c60984365406983ee345c28682c31e9a189c7bd80690c32299a034c6271ef629ac03486271ef6292c3138f7b01861e9440487fb0f823f3c162845f14c229946ae855a858b030c360877b0c4e3dec5328647114e1d82161c0030bde48a43b0842d1bae115478a41f78c4e07da160c1d11fd2004a106c01f1f35082600981d10c4e08220e8c5f3041a0744170832b0569074600985f3041a000c1708f7d10b612cc18982010c5e17b44fc81d1056a007480d82af194642843488eb300a2351c329860a841b08341608012841b17cc0098f4d041a0b145a78b5316b2283c16180690a4e2cdc288861b01861fc480f8fbf027a0cac0b784e30de2347a161c0c30a2201a430d88090f5a122c16142c585463df45318a690c5e1b142868f7d00d2186c16280c3149627e41808e7a858b122c31786c50a1a01a406188090f5a0b0e161828c841b083459142c3a41a3602160cb4d1efa297215fcb5b1efa29aa151cb4f1efa297a146cb0d1efa289a106cf7d147108267bd8a3883ef3dec53141e98c5e029411e4069828618bc03441e7818636320ebc0c312b101a617d8f7b1495004e0018f4d002601a40eb81e7189a311447d8bdb188631240f4828d175907a6245820d041215ec35081e90c6607dc364428d85be3c020f3c6450c3a43041c586c9025e06ac53e844f05c209120ebc06900263d346228c431892122c28881d7189a18648288c0b17b62eb40f3820d8bb6312a0f3c2fb052e) (ReplayFast.packedGroup 6 0x15de34f86970aee11ac2e8858109fe0fa44a68b21167a122c81d4791a1463072309c4a50d4d125617d8b24841f040430940ef9ed21fdc3ad87f90eca1a7c34b82970cfa217c107903b00be03bc24a478b86022f5c5c3448d8aa612322ddc6190b7518ee15a924d02020d9431d45bb8af633d41b285fc885310a42dd477f85f6288a35bc6b714491dc652b81ad15251dbe90983c31f721a44659435d8e960d720f6c69303d914e63db853888ab0c3422a407da40a01f23b5c69d20bd000606a80008ecf451c69b4385a3c20e123a9c61b2071019623e80648a3314643a9475f85363d523a8c69720091d3630d8de48e83144c49f473b8a26216239cc05b1fe50c9635f83248e3b144c353470b877e24c2373c6af1289094617d86e68013094400446fb830a1bea36ec6231e891b4e8f5835e878747ac1e1421f9a62087a360c9f10c36185c5e945fd83d217f46d546b994a625cc0d68a8e8d6f28bc0d689668d6b0154850456185f62632235cb3b05f62c9a09dc68b0d7e0bec5ea8a4114461aac34f880119ea1c8c3e083650ac219fc1e0846b020204ea345c96b05f625a20e8c2fb0d7e1af46018685137a452c0d681d117d51a2617d8b308d0f308417d8bea8d0b2fd417d8c288cff19fc526468185f6291233fc2fb147519ee6c681a7195919a63488669054d027e87a8cd50c01015e04f80568ca70dac4eb44bb8ca609121abc69506ae12ec73a467986d62eca338c0b903820082255c6970af633d425586dc8183078c06046698766174a32ad1b1093e0dc20f2cf4903c919265158511145917fe5e38513179d0c6665f831883db0a7c27681ed054d15465e18513113d0c666838cb0862f146c2a8428786320c5c14345518762127c2ff42f78aa20bda07fc6c30d2a03d407f463b8d7e2012309ccb5016612e4661455f804a15da252c0250abd0eb62ca83ad06ea129476f45018a022b9a305c5111915181e2ca8e2a8c0314d40a645398a7240cc36486550369161e2c485871ac917fe2a48cd122ad17ee5418513152516de17d85b68ba32d0c17d8b2e8abf157c5a045b9985a144c61341a1834215247fc45b78d4e1a7c2d4c69d1775166e2cd8a4f1c9228f22d3c0fd032e455415843858226248c1588377870a0ddc15345a3976e144c5d9414d8342127c0a68d028b430abc15a8111054d167658582fb1611166e6768a2a874b0a7c1d2458586fa0a7c2764577968e0bec59945758c563f1a2afc2fb165915766d68cf90a222dea2a5ce970479151607a81168a6f1a7429b8b968a7714ec9188f3a8a870c6c5e5453b8a9243fa29bc617172914162828c908a6331fc2898c948a5f18b411f450f8ec612d45ae412982520b62283c59d01e910b618e842c8a0b144c63d4503892e13620d0c49f0a9503060608694825704ac0d045018a262baa23bc477019513f6028812489db045427644fb8a22144c5fc4175802e05d2279c68f0ba21362276c10f0069117607b8694872b12841b841ab86b6201a097c6450c3a06ac1c540638c8a0e2c364819f063e0984097401380c611740098cfd072a296a208c1ad12c10e56292811322a6345c36280250c4e104424b84c5072a106c6b541ab835604ba274c5790d4218ec8f28d9a8967365c36544af892e0dc2253c549212d127632686d0893305d4029915c891b1544065447589ee10a222ec01309be17ca22ac30f1e9e0bda216c5450d9905ce2a8903080cf019c0b94421929a17fc79d441b9c123bf47e94411822614944a68f3b08ae10420b8c0ab1c1205c2209d07f0865103618d8e8687ff19347bb40d1817203140638197032203440da8423239d06660cb8d3480c7136c009c01300c6360c0cc43a5803a0aca1a4c5a5069106662778013132e018e03180130b4a06647a48d010195000e00183a487fb000c3b543f5800638ea1f5c00309650f0e0018ff0874f000c7f140f7800603da0dac0030369078e00181e286e3000c3da4361800640021afc0031d190d360018dfa8693000c324432b80063ff2194c00322550c260018ed4843f000c10f42f980063b4a17bc0031cd90bb6001845c854f000c15342df800637a2152c00305490aa600182a885af000c17b41e580060792167c003241d0afe001921a8547000c829428d800645ca143c0032305086e001853083cf000c8924153800644420a1c0031f2d050600182868197000c0654035800600d2060c003093901a63e68d9a80c7018c0348a5d002623bc621406980c629740318c570a42004c0608c4280c701a4525806900c6004c4778c0a80d301a4534806900c6079c0a08013213a283c30d908713f20a8c13a814302a602ca0a1c7ab0f5e1b843bd814283cf01a452d4199853a055618c81990d99050653180698026018c4778c4f0026018c4778069028205520ebc5991b09055614e88ef1c6612e462389cd15be31140d682750916370c3b987e1028736cc1964069802623bc624406389c613bc034851f00c63e34507406994b6018e031852718a2018c00985270a1a01a2031c0130972018c0a185110a2631720a1c063002623bc628801300d312e4622848b053a106a031c003002612e429f90cd19ae0bfc18b831900c61afc28880691206303c6338baf08ea33dc2ba40638026050c06080630287004c29f8cd7097231446228bad053a37120a0c61b189d))) (q (q (ReplayFast.packedGroup 6 0x3c3c4378f0d04f309e4407832e875708541ba806d055600941c0869f0d460b8c2528f3d0a1a140469685a106f613bc2c785d907562acc71583e909fd0e06032855f08210dd610a806d00ca1a7c35287f90d460aac1738576862f00942e882e78bb213ba155c6a305c647ac92685a106f213ba13ec73d0e8607a210ac06d0d460b8c0f2c92323c20df42d0413b84ea36da09bc2751b9501b6351806d00ca03be27085f280db1a7c35287f90f8a1a8c17180ef00da25ac09b872112e504de7d0868b0f9e25a2036c6a305c6019407781e50386085409b86b90be617ac1f383e107a60f6c1dc85b31a7e01b475641378d460b8c0f2869f0d4a200c3bd88010e461ffc37087f90fa61f1435786190e423b0c88c81db03ba3e8409d82ab04ea264c32f86390c6e04dc2cd91e2826f0bec13e8deb17aa29041b4810108da3aec09b42ab9ece17ec8f1413b8d460b8c34f86a50ff21f143908fa103ca200c3bd82ab04ea04ec3e78bd5065d04ee09d84dd00250aae7b387cf148d0856077821514a501b67558ea900da3caa10ac6a305c603bc34f86af0c323e8410a8a4f0d4e40ac33f8deb074a18bc8508051049708f44ad823e842b1a8c032820f89ba17ca0f2c1c310d617cc2f583e707c20f6c1e985b31a7e3ab47548eab1f86415c7d840ef80ca1a7c35287ff0f961abc35182e3042a03bc4f68de104960b9c4f782ab13d2278c10789931b3a1c742338527014a18bc22f89eb05f6004c39d842f086626ec24483530702388c0f242e78d461a7c35287f90fa61fdc357811d1b7a0a5417385bb132a158425591e285cf1a7c35288030ef613f413a8f05136d092e35786a3130e261438e82fb1b7a25f2077c6a308fa13bc351806508fa0eb410a869f0d4a1fdc3ad87f90fa61f1435782e30d2e0ee40778b91004a0aac2bd87211d8644640ed81dd06ca04746f58693052a1a44080805f0fda1ee429384911a5a16841d5836307d20fe44678b830aba2ca433d82e704ea3c7a077c6a300ca11f41d682150d3e1a9417180ef041e149c696824b0c2e264c22f843306ea1682125c62f014a20043e08cb519961cec0d6880b0916378c2958cc300fa301a107c6a30d3e1a94401877b0d5e0b8c125820f04ea3c143518dbd17cd083e34f86a50ff21d8c2988d8d05f6301c1078e0e81df1a8c032869f0d4a1fdc3ff87cb0ff21f4c3b187c50d5e1a5c30c857b0e423b0c88c85bb03ba04746de8deb052a04043f6834709fa09d46ce80ef095602cc35382fb17d20c5c5f140ef8d2e2f8418080ef1e3d13f62988d8d05f62fb223ec2e31bc10eb610a86a300ca1a7c35287f90fa61f143fb86af05c60eb45c88025055612942bd87211d8644648f180490a1a047469682950b4212ac1a080ef158d0eb6351869f075a2bf40d68de31b7a2b2a1d6c6a50ff21f4c35786a30c3216ec2808dbd0d4e0bec56242158d460b8c10a83859bc213ba10ac6a305c61a7c03282150d5e0e1423e8b91004a0eb42dc8612875b0e1434f86a50ffe1f2c3fc86970af62ce45a3889516762c842d08d9d20762d0c24583ad167911f635182e3070a1a7c10a86a50ffe1f2c23e8c37184e36746198c1d185a0294317873b09160c5c615447d8d460b8c1c2869f0d4a1ffc3e587f90fa616ec6f581011846367460b86a50ff21d8c0598c1f062e306210ac6a50ff21f4c56d8ad30b762a9a032c6a305c6019410a850f0d3e1a94351847d13e61ffc3e587c309fa286a287c2150a1e1a8c171806508fa285c4b281ad1bc63e84505450f8d460b8c032821508fa283227ec5811b12366a23ed1eb1bd649347d082af0b0a11f2101ce9104da080c11c81cf1d310856032869f0429129617d8aa4842b1894351821505c61d9c9258deb06ca04048f990a30a1a1a9428787f8842b0b8c8f58deb0b4236f48f9803302d604920f6c52723e5019603281ed143207b403282151a2e147c539447d9bd60e9427e90a0842b01940f68a530d460b8c35c8de31f42290a0f6c06503da08541558fe916c50aae01284a513361e2c5964215812e019434f86a30d4a07b483d820d0ff21d943b188010f82200c3bd8629023a37ac671829f02022fcc4dd8c01024a02cc405816102d62fec2959156841b1a8c6de41ed8f22019634f86af0d460b8c30c87b50f761efc7b48cf505561fe41b287d31f4240ac8f181ed0a322844313806508fa3b8c1f485f90c6619dc7098215123e029c10686ce8a331f3c51e41ed89b61abc30c87bf0f6a1eec35182e30d3e0aac7d0902b23c619c43e78f47164a14640f6811c8f9f3da4401877b0fee1d6c34f83011bc6209c193820310d51efe3dd87b514190836735820c8f771ed435182e31bd60abc7d0829f024a014485080a90a46345a3dac6a30d3e1edc08e8dbd0f6a33d414a82e306ca248c85187b98d3e33d47b487f90d2e1abc2bd87ed068e1fdc30c87b9095612548f147b99ed21fe43e991190d3e33d415580490af61864357846b23c603bc59347b78f6a428c59c47b58d4604746f58dbd053e04940b58d168827104c39e46499452421c32447b1962202cc58947af8bfa2e923d6c0250d122cc4180899d17ae2e223d5c1ad1bc51ea628f847d219a14fc8628ea28a0f141c08b41d183a230123d3c617168d10460128b8b133e104459945778d5e1a7c012857716762d1c30b871d167d) (ReplayFast.packedGroup 6 0x2a72038c06d00ca2952036c69f0d4a200c3bd806500da01c4052820d0d122ad408c807d026e0c040378bea82332cc43d58b88814b01c4036869f0d4a200c3bd8065014a04643d68ab523b604de6cf83268233019403890a316cd02963448119171d01c6036869f0d4a200c3bd87f90eca019435182e300e218b48f5924d0b423e84671837b17d501c6032806d0d3e1a8c171813b026e06940e8862f03da01c40be80a504ea186c47e81ad04290296032813b0d460b8c0368137034a074431781ed1eda02943178ccd0e8249242458cc682fb2c0c30d8b0480e30294317869f00e2080c0be82159eda33220bec69f014a18bc0388f6d0d3e1a94401877b0ff21f144a98ccd129e09d44c988fd064e36bc22f843d060610cc0be83650fb240e432042038c5e3db457f41ed8d3e2be465c827511fa06b47b68cb083a31a7c35288030ef62bc46538275064e0c047d08bea834b1a8c23e413780ca01b434f86a50d460b8c17d8de1034a04dc7d08c04826f1a8c171806503a2029431782fb0d7e1af440087c10ff2452c90b836500263f8409b41d19f421a120d2c0650d460b8c7d086868277019403686a305c6025c09d90a3192606b45eb8de305fe2fac15c8e0f02c6345a09dc09720f601b417d80650d3e1a9440087c10ff21a8c17181379f420742036c06500da2d1203ec6251b0d01b603288f10d460b8c3db806d00fa49342d0837b184101f661e869f186a186c6f08c29184218bc05280711b0e30c2038c71d0d061d02036c69f00ca1a8c171806d186a079431d8c2880db1afc35e80650f6e30f434f86a50ffe1b843fc86a305c63784614914b18420d94209406580ca01b44c5806500da268c4bd807d1366259c13a86170eaa26c44c98071135e18b46c385d9135a119c4d2407d80ca01b44b3806500da01c44d781ed134d01c635587f90fa61f1430c857b1d860d942fe89a680db01940368a0900da019435182e300e22a8c03e8293026e223c58e85a104ea1d5400f8b190bb22c3404080771ac504de551807d1bc20a4c35588030ef61ffc37087f90f8a1a8c4468b1d162e2c4413a81191d8614cc79b87550be60f4c2ce863904f23c3a03ed0a3161d01c60368065161501b635182e300da01c46f5924d23d609c2038c07100da019435182e3026e1b044fa813b00f904de35182e300ca01b4038813b0d5e04dc3248d8d0c3228c209dcfa10efd04de31480710d56200c3bd806d00ca1a8c171915903861adc7d0877f065e080c4fa407d8d56200c3bd87ff0dc204ec51a407180da0194512406d8d460b8c036862d03ca47ac92685a106f2361c277406d80da019435182e300e204dc360807d1bc206946c3862f1771069635587f90fa61d8c3e286a30af63b0c1b28deb0bfa04045df8bb304ea264c059875508be2ed429c8bba80fb1a8c171847d00f904de35182e30c52361c83d807d0c32428c5dc407d8d5620043e087f90ec61abc09b85ff178e2f3c6c6880b05f614ac5d1807d1c1e23a45e641378d561fe43e987c50d5e15ec76183651f4217f42d18d8d05f62e82038c6ab0ff21f4c3e28abf0c3215ec76183650bfa2ae2036c0650d460b8c460806d175249342d0837b174901b62bd86190d561fe43e287d31d860d943d74065842a019413b896480cb085403680650d3e1a943ff86e10d460b8c1828617062e09dc1928071026e27ca038c2930c2e1a7c35288030ef61ffc37087cb0d4627cc13a8d9d0cbe069431c82e700e10c9626d86a305c60a4c0e189f304ea3a840d68a16862f085413b8a0c860b08540328277143d0aae2c59226853343a426c4277842a01b435182e305321a8c13b42999bd61ad49264277a3d637ac9268585055d09c61578055054e0df4850421580da1a7c35287ff0dc2085414c861704e209dc4bc82751326197c3198fdb0d3e1a94401877b004a158479e8327065e0c042ac89b884ef185c34f86a50ffe1f2c35182e30c5a09dc6ce89931b0e0aac4b88467139a20ec926837b0b410aae22f893d0bb2277213bc62d0c2e1a7c35287ff0dc21abc6c3898704ee198c192871d03ca261213bc45f08ce260c49e898084e308544c7806d0c5a361c10a8837106625fc14c861700da1a7c35288010f821ffc37086a305c6271c15586630cba09c413b8637060a07944e243058a26387c7d9817f1fd50aae22f8467138624f44e04299842a01b403286a305c6267c4e5869f0d4a200c3bd87f90eca18b47d08ce3137d085634f86a50ffe1b841558317042a185c09b829880e317c443783b907ce0f4c1ed8d631e1e3c340388e80834b0c140d2832c85330a64155806d00de2aaa10ac2ab042a019434f86a305c60dd41d58b77117616841d986011706480c35443ab8d460e0627085f086eb0c5c155821500da019434f86a510061dec3fc87630eca1a8c171862d23d637ac92685a11f42338c080836506f62fdc25a809f0c150c5e155821500ca1a7c35287ff0dc21f2c3fc86a305321e9c5a383171b3a13842f886af0d460b8c34b88911676224c44a8b370b42118c03b8031003e0d041d980810c0235cc59e83950752122c35482950f0e041408187ed0b121b5218bcaa705330aac14c806c8557085403680650d3e1a94401877b0ffe1b843e586a305c60dd415582930702185c1d582751b3a197c31c84ef07a617641dc83db062e)) (q (ReplayFast.packedGroup 6 0x4b421484cd033104ee72f8850826f04dc43b40fd89de029429190a9208a17ca052c951014a04ec07e41998b8e1b2209dc09f099a137c15a90a1003e071c3644075890e04ec03a84a500ee0cbc6b78d530576066203acf411e7e399c6bb8f2d1dda112403a80088333118c6b8413b890e084c2818dd281fb027c05284df0276121c1d2829503f603f40cc83170955066604f84df052a17b4926837d056a40fc7d083a5045607ec24390bd09be428400f85ed207e100418b8adf189a0bac43b40fd855e1a4434984df074a126c15a84df2142006425d40a5814a13ba020c0410c79029609d85f1013e0ad407e813b013e17cc15781151e1202948d5819907d503f607e84ee83330a9c1508eaf09fd03f604f80fd1f4e0cfa07ec09f056a027c0cc81cd053e04ec04f84ed0be21a4424b83b3098217cc715903f0672100c18280fd03dd073604f82ae833302e40e6413b92a204ec0b8c28910a20d2209dc09f06720cfc0c881bc813f04ec170809f0a4e42a41da806f0be5027e09d838702e20cdc198835f0692027c3b38faf1ab206642908d8724da187c8768d1d073e24a426385410a6a0f3c7004199827606641af409f85c20e1c09d817106be0d2419b82db0b6a43b41ca839f0a42361c26385410c3e027c1e7c10d02220ab4194869486bf05c419b813b06be0fa41c886c5022612621afc2e1070e04ec0b883950be60506290867302820e7a0b8c13b05b60d7c0b883b5037214848128d8723e603442d6861f079e027e04f816e879f136c1568d851ce90ed61af813b03330b843b384ee82e30d7c09d82db02e20e540dc8521204a361c0b781990c3e027e8a482b3013e45aa1cac13b1a6e0b84277417182760d7c1ca8d37070e0b84086811106520f0c2d886c309de04ec81281b9055a043408882e10be219544cb8170872b34dc17084eb23e50d7e170835f0be505c6086811102e10d7e1c38348869f20640188404867b107492a425989823a2a0dbc2590fb505062a0853d028104ee17081b706620cf41a7838702760d7a1a7c1b706620b841c3833d055a0d3c1afd0cd09dd0d3e15584b8867b06dc19882e10bde1d842f943338b8a3d72175c41317590b061ca803484d7164c91341b785820d7c037835f05820e1c17082db09b60e941a785f10b160bac15991490d260a841e783f504560cf419981b720d63dcc2e385cb076a09aa19ec2eb05820d7c170834f0be20acc34982a10b160cf48118429096b171c7ed4429860a13621e7c61f0d8a158c77f42eb86be0b84160834f0be2162c1c382ad0d2a131c175434f8c4a0f3c15986930d220a841a791f30b6219dc2b1856f1ee20cf481184d8879f189426d8e8b0b621a3c2c7834f23e619dc2b1856f038e0cf482084d886bf0b841af85f284d709ac065435f85c217bc3e182c185c20b041af904509dd0e5e018839686bf0b8427782c105c233f42f942c1870e0b8416d84c305661a4c348829f09de04ec1af8fa7120a07ec2f982c1097a10a436242c1898a1b0c160867686bf0b84261838709de0f3c09dc35f02750f3e17083cf0be6130c17084ef05b60acc14f81fb097a1b143488429896a19947db43cf85c213bc26182b30d26131436182db067a0a84811829f0d2217bc2f983cf0cee171c27e43cf879e10a2281caeb08ce2bca27fc669076613f6363850289870b8427781152426125c156838706e212e62f885ef23e6130c25c40d1833e034222cc44d09090fa62928527072107ee22c83e903f512e627e84b8885319ac67d85d30852116227ec62519e112e631285b10d22163c27682b2894b12944ec41cf839e172445744b58cca3d5a255cca315bd11b62368d52894b119c4f0449b8ba63c64814833888db3ba41df8eec88c719e45dc4459a05245bc19e443380aa1512217c055072d10a633785710379109676683bf1d9d04de2128207026d10967818f111e2d104e0f58c4a88233c3c78683bd1ac50fe6018801f022d0fd67dc862d07ea1b120e5c101055a072a1fac4251cad0fa606281bc86f718ac1bd924a875b3d2414e83f4875702f425d86c908b23c621c7c05505690e1e16d91d0862f20d418b878d1aed0e0e80d82b486fb03247d391f886f3419468d43758d220d8a197c3911cc2349403b8212865b0dac3e48532864b14445464317a4160eec6b842df85be139454f43058d8e3c6216fca5505be2a7a181c055113200c408b42df953a137c16f40a5a49a130405242df9502299c27182df152209e454b42df85c2287415cd24d052b1ad415a42799b4e2da4408427789fe18d421442719652144459341e98e7a07a412b8f86834312e40d0423b9622144c58a421598fa144c649420d811e4702101d16d1aa507b624581a483a302cc39f810106ca37320d2c6970d4a1fe42bd86af0fda0a546e1417d9c8e032a09dc49b001a0e3c16f41379aea35ec2fb8d5e823347ac92682af06f20e1c15340a58da647ac3b782b309360e3c153407d86f60a9a038d1eb1f9a0acc348829f059e3ee2036c3830edd0196032806d163601940368a3300ca01b47be8bbc80db0194036899d00ca01b44e486a305c625d434f86a510061dec7d089bd05f60c0442f8327041609b411d89de80db01b434f86a510061dec0328071041a280c03e80a50f5229d2052c0651eb6378c522407d8d022914180832704ea) (ReplayFast.packedGroup 6 0x1941c281bf150a292454d849509622a645468a37153e122c14b86a10c32481a19dc3a503ed0c9e07e861d06ce0e2c322806304b60984457867708f617ba181c0fd064e15249148302864f104c07e8cfd01fa018c0328a788563468c0fb40fd864e007c07e83b107f613741bf8019005202e48d691d1022e06f4158833b0d261a44214437f864e03f4198c31102e61234184431186223a1a166cb3116522cb40f68b2681fb03f42f542b98af60baa14fc0b30e7e0bac02381030b050a0e05984a705d503f6193801f01fa13742ba849d053e07dc1668a1f057241a414182df866212ca166cbfd003e137419082cd05be292454d86350b022a345038a37150a122c14b86a103d61a6c3b442cd803e137431582cd0d561fe43ff87630f960dfc25e81d1151212d451644bd83a227fa1bfc9fd14fe367451542cd8d561fe43b18a8103a22a2a14fc327003e03f41bf903e81fb03f453c4151803e0ec42c9864d1dfe0b3436540fd864e007c25e83b102a2127c2a48f3b09b21b348e5819b01f90546261832707f60a7c29486c5147628a45368a6f09162844311815114e5130e2098326897b17ac14fca79064e007c2ec829f14ed127620983a4853f0c9c1fd88a308260a7c25d8529093a49b450d8a1d096a282225dc49f0a923cec36682690cae1d2c22b8f1c893b0c9c1fd84130a5249b44f9429f803e187c2c686c50a52127c34a829f05420b3c81f441389ba007a1fdc4e1003d0c9e19383fb097612f40328aa087f70fec52c849d07f612ec19384bd063a130c1078a950826281a261cf6f1441104e13a8412897b164c326832d1cdd12ee1fd8327093a410c2588a20893b29e41fdc32700ca164c326832d0ba639bc457845b09760fec1308291093a13243ab449d9f72105429743fb876619347538593093a134c1fd869489770ecc3268956893701b42f84327864e126c2f5449580ca2882193ca21064e281451a869f092a1a92193c9f3141240ac7b488030ef6283413a83270602282a25cc4dd0be112563fb875b0929054634b869f0d4a29d40a887f8864b40ac1928d8c896b3da46758d9c89630b8c15c41ff9e0e07fa034c57b0b8201a2255d03f07b617c2253c1011d1d12967e5903e893717c417181188933371c5f6447787161914189c311062611dc53e4463963e2e64350846284ef1a943fc87ff0ec61f2c5098a1f14362874059858104ed069e35986af034e2fd224acb4716662e5c76b8b1c88c72c7c5cc8b3520761f346ce445596ca2c3c592876b167111260328bab187631046ce8c3e88272a145248a370d363c8a203d0630dce32ea14ccfdb0a7e0a621caccaf013e0e5461c40d1a19a361c27080d0870b0e1452c4147828e2de2202c55b0fd2198218ec72d0c321d62039c62700e63e6c86b84068257032c246831d02550fee31586910eda0a9a0dacfdb219a14fc2d2864b0cce3d3c0da43f5a0ee40621b3c64506ce0e2a1f5c245054d0ed666a814c872b33146048cb709160e521bec49709ba429a0cbc25106f9030e2a4849f1ff21b3426c819701850eae2678ff8872b0bec831438da3d60ca21c3cf771fb21b2a1c2c2fb14910df68018b3506022c7a1bcc29d2292450c0b08fec86eb1b740288fec86cf42bc364435f8b4e142a19fc4a5139900ee01d8fba866f2ff46778ce5039b07346c642bd857a361a179c2f30d550cbe355869705e740ac17987fb0f4a1ac43598b28865b193477f90170d950c9635986b1147d0c1635886b317c5052624b82ad021e04540a443038a2e137425342f98d621a0c2588bf085ef1acc2db412f8c8a04bc36442f58af20baa179ca130a222852175c69709163362170c1ad017d0b1666f8ca88577418c3ca836719790a56260830280fb0e3403e413b9a7e04ec754412785ea0bcc0b1812684a32cd417d8b48848b1a4c1ba41fb835a09420f1c23d02d61b120e6c495167106fe1928a848187133406141b79ec631420a0c6990d36278a09dc3bd1d5502f625b907705e9029632781be813f1ac43598bfe80eb1ac43598bfa80670fec308401f810a007a016c237047e188c7c3401f92a2029400f809f2026138c29091dd028200b493685f2805b47748098141209244fa00fc0a5013e06dc162801f03ca18b492691eb1f020ad42d0835109de1b140b3813a803f06dc00f8093011e08dc04f81cd014a06dc7be84df003e46b447d8033114616cc05c80bd01760be401683350722121c18b81c7099a01d2019c1b7003e029404780930122473c11e401f814a073426f81b71efa0e4404f85a1006600c400f84a10bda078c1d9849b1c56115c12241cd814a027c1c241b790a20d2404f82b510a2029404f81b70b4207ec19f8f810b1e1a540b386c50b5e0732104c467177d07ee694809f10a209120dbc8510692027c15786910d2606dc04f85ed06720eac22a41cd8d221a4c1228d470e960d8a0dbc8510692027c05282af0d260ad40888851036e17b485e866883330dac63b4171978a2f3c1968bd08277346c83b82f709b102964a880a502e204ec1a4417182e2029207ec2a10259029605280fd013e138c26d82b90be503f604f82af0d260ad405284e301fa0cfc83a8f73096a17c207ed049219a029604f90d501fa082404f80fd09be0a5404f8199014a18ac92541998bda03f404f82af0d261a4415083790626)))) (q (q (q (ReplayFast.packedGroup 6 0x146c36284210c61015e061800b0a361b1430f8049929a15241da400d81860684005c063018600347be88510662002c0618063001a3df4293906f214641b4209875117262de45ce8ab7173e15ec5c2848b08c50036031800b001a24dc198400d8186018c00580d10092015c02f801f114600344518af500ce18a41448ca51782327c65480690c660c4c365406795ea2fbc3a8809f194a2f046468cab190232a4915863503d60a5c3ef400d803e044c292800d06ee448a02fc01f1f9a01c408c81111dea0f0a02bc1510186018c024862321c6015c3a8800b013e2bd45f78ca5178232346408c9f0af20a5c350848b0d1a1fb437287cd09d1015e00f91eb0bb2073c07e404980162daa00ac7950d362de2005c06301860124293906f1efa21447bd801f00ae002c00a81d10aa21aac3fc87c50ec6017c3d88b1b16262c440808ec309160d946e182a100ce0ec4050841907d5017e58c8b1b16262c4434e81ec802b149c0dc84e708f20e7c355852b0ff21d8c3d98b130a5a2c42005c05700c6030c024852720de2ff483690a31efa2e44428801f01a201d41888413020a0294005857b052e16cc34f8b910d2e0ee435582e50ff21ffc3fb880103ba076c3e287d320761b843ad87c10aba3b0c88c8489068e017c24887db16da2dec5c184ad091e1b5400a817307621e1c3cd828f0e9a18cc7148e6f07da0d844348e1c80170a5c34f831916ea1a943fc8b891702267445a88b10ec61ecc8a5848b01660bac1b68369020615fc00a81730f36002a082c69f17fa041414b8ab50af62ab41758aae820b2b1c5668ac909f607b203ac0570186018c024906d0a4e41bc7be841300ea029434f86970d561fe43ff87f70f961d6c2748b73172a15ec5bf903a814b1a7c0da4075837e2a9202bc0c3009241b47be8b1700c6030c024852720de2ff48368f7d003e0ee434f84130d561fe43fb87630eb6266c5c78b2d052e017c4558b7d020a2dc2024c063003e02942ee80d10186018c0cb80a5082633bc00f817307620544201807500922ef435587f90f8a1d8c7618bb306ca2c3c5da88c7091602cc6e18101048a0a9c1f38056809307940cb80a502a21a7c35288010f821fdc3ad87ff0dc21fe43e98bfd00c60344061841300ea05cc2018253003e0ec467783110b660ee4024914b06da0da40f48271052e017c14182e5223206940ed8489091612b424787db1916247436a80150f0e1e6c147874d0c6638a473783ed06c23872141c6a50ff21ecc6538c89125e24b44ef86a909160bac081857f053e00547d984f90f3611941f7427197d607b45f141e995e207b457440498d3e1a943fc82530d2e2b9c5f0891318ea245c63e857b05ca33d481d804903b612420f2c0d1176e03440528063032e104c0a880750d3e2ff45f2829718ee320c15c8c9280eb007c1dc80750d561fe43b18bb90d3e31e45f38925190a24844ed8c9b052e0416354873f05d60414081858682a3054403140a580c6228c1a481d100c603440cb81e5060a02945dc8bb30b521aac3fc876317762ed42bc8282814b1a7c1828cef1146007c1dc86a50ff21ffc3fb88010f8a1d8c3d987cb0eb61f040f48271052e017c274886f192231ec4ee8c8705d602cc39f848b0af615fc2be81050206328436b80a50f32002e14f8fb3001613e214fc52b061109c600f83b906422fb424c8be517d22f840f58eb10ea60da42df82fd1c5243820f4c7f70eb61fe43b1869f060a2f9c14b805f18f232644928c85053e276a0f2c305158a2ae414b869f15da2b9c57782f515d107462098062836b09c4166419780c6007c2ec8063003e030c0cb81b50c5a1b1403881190bc605ac0f1852f1a320b7a0dac19700c6104c0da81d103ca2e5c58e8b9b16ee334c5c141e583a206d45f641d18bc6007a0dac1b5037e2d9458784b516cd06fe5598aa3155a2abc6698ab4836b2b145f48ba1096a2faa0cbc0c300c6228c0e780fd032e2c3c5af8f690ff21d8c30f81d0832f030c03188a30826073c5ae80fd8b1a007c23b81bf1f9a01c481f82ad03b20b3a068c3fb00c501963ca875d1dad018e06182e301a2428c0da806324521d840b98553063e096c0e080651ebe3f4c8b58df880cb191c07e406380c6030c03280d12146065c16282e31bc22ff46128bef15ea0bec3a88d150f2a1d745e08ed7194906d606180d1012e06d46c3419781860b8c0688de10c4a361c0a3c5e309dd03460318bfd01860194171814708fa07a4173875101a23d4465781e5063a26845c68b49035a065a173c0c308fa01bc17341e98186051c23e806300ca0b8c0688f5109de16841d8859509420d3c1ed836281a303440614147828e17aa0f2c5a1094207a20a3c0c305c6051c293806f1a5a0dec2d0414780c6030c17181e500ca06fc5bc869b04a22684688814717fa2bd406887950f9a11240cb81ad192d018e06182f72146018a17bc2e301860bdc2c9864d065a174c75383b30b410bde2f582f705c606fc2528b6a85ef17ac17b82e3037e129422a42f78186034423e8303219233bc5ec8ad305ee2b12181c2e3037e129455540d1a19a03447fa41bf823217c207ec5dd1c15030e07e81bf237e0d2407e81bf1e76192c2a486cd21260b8c18f85a70336465c06141bf81fa06fc3e183030bba13ba0dfc0fd037e3ccc0df834901f906fe181832717fa) (ReplayFast.packedGroup 6 0x1b614d8d7d0c5a01b2038c1130a4a1d9c659837d095d01be00a851b00420034005829b0caa127c70d894d0a92044491886d112be0b243bc4063913a018a036c5910b160d542d84063801a018c005829b002a448c03840698016254400a810d1bd5018e005800d0536089c00a912300d20d8400b81f900da018c7378f7720cd01b614d85d920ce377481f83868043002c6c580150042025c0069033001610342168951014a032a010c015001a008403690a301dd01b66c3806d0f8618c2036c64d1fb5008600a800b05360acc0808d870c3e18b41c3800d0b16419c157895100de35f407f859109121d9c30a85210caa11745fe891900da09448318942803b2fbc17d8c24801b002c00a829b056600346878d0902c605740b08d8b003a009468b800b05360054159800d1a1e05740b181611a12362c00e8221062a12ca00ecf490446075c0ba400d802a002c14d82b3001a00742a18e471a2e058c0b385a5025500762f5800d002a002c14d82b30222043415783c30c5a361c77a400d801a00741cc8014803b01cc005800d002a428c010829b22462544050801d066e146c29d401d80160a6c70d800b0536005400690a300e60284672802105660abc891895119de386400e40a18016003400a80210536448c0a3400d801a17aa04fcb8b0a262dda03acab10a262ab2006c00b12a2008400a829b05660abc006851b1a5a127c1e7401d8202069c00e400d801625440108073002a0a6c1598111021a2ff400683291ea234b445b850d0a4e0732006c00d002a002c14d9123004233bc0398d130d2a12245fe895105660404157806d04a2418c640406d8d561b8c0364073802a01cc85191530a3604ba00ec01d1b1901ce25585ea80db04040e5846b1b1a1acc17c4021802a0af41c0401d839611aa00ac0150016343c14d802101e601b486a801d059605540ab8e1b0a9213ca00ec0150016343c14d8315003901b66848d0f062a0a6c8d3801d803a0b62010d14900290076410854919ad006614d8389243e1d7c26a85ce802b002c00a80190536435416386cb0d9a131c2e74019802a002c010801d074a006486585430b4a1f0c91486471a2e152403685290b262664834807302490066005801d21aa25446f5802100320054031809f00ea127c2a480a080eb01d434780210016005400e89511bd60064031809f09de0ec414d80a521aa170c05d9041099e1b4205dc2d909b20c6c24640758042002c00a801d12a237ac00c8063013e29ec5fe83a503ee04043a88dfd1cde1514244863300a208f411b86150c5e09b403a867f0575027e4a880a521aa0e9414d90cd081a0cec820829901ee014485d401d8042005400e80718bba1f0c277401d804201a400e8019002a002c031822b00e2127c2a490d5013e02864af90410d99027e0058951002a0a6c866829901f64352038c021002a00640318b910016254407e406d9b4637f2031c5930c9a39ba010c00b12a2005414d922704d6165c0108cb324260304047812501490086005895109b6070c00a829b244e165c1358019044e01a4276820f004233f4431902b19ca027a00cc01500160a6c155801901a20aca00cc00b053600542c8849f055617544a880690176030c689832f14f1005600c801500d200747018ded0d95006600a800b0536489c24b81d300e2380c3654015802a16940058543219601a4031806d003a08b400c8629047a02f4039c08f03cd006600580152196150c2d2806900da018c03985070032032a039c06900da018c00a86250142178c7e384ef07f201ca050c06900da0fe4031800b002a432c8aa85a5080202848f991a90a5102860058543003a08b44a88fdb219a14fc86a80fb0c4a0fe42f181c71d16381426c406d80c600540348497022a0ac4036862921023d0a036c06d09ba17ba036c00b00d20454087829b244e411444e832880c7002c00a85a50a86432c86080ca802b17ac00a806d0206002c4a880a500d20e042778951038618b400e83f921aa0a6c77a83d30b621a3c6ec9155020a028411e80a300c60ca418d8128820b18b400e81050a96381c12b8f98820b3a5c297406d802a01a403685ea820701a40058951002a029486a8149017617aa031c0a3006a04ac24683af0945005608184bb00d2040c25c800b12a20e0427783b92056040453d8bfd020a34445038aa1153e2a6c03186350cbe00543f0410594f60c9429b8276820701a42f584b90175030e31580c281fb1d441798a2081a318b4061c58b086616c205ec239046e18b4028850681771634219903e814b024c04780bb2175028614d91a3234e381c13186d1099e0b62036c115021e002c14d849b071a01b41e1904306ad0036315800c813f363449b40758cfe3632038c5cf1bd901a600589551bd5002e005829d00d2042c08e406980160a7403880bd00d204447a480750432085c00b80f706b6123426c407580e201a4005829d1f420b8c1fd830d004a049c3654069801601a42a4881f1b7901a6005807100d236f2038d149001501a614e8fad02aa3f42031d02f169101268648024801b1e4c2f8400b801601242a38d6d0a92030c851814d001a007c36483b12241015e328864f0195012600580c300ae018c024406798fa2a1c63c40638186002c311924880af030c0058057027e012202fc51316b9015e02b80c30016)) (q (ReplayFast.packedGroup 6 0x8c4012400381a6021c2668ee908721c3c76d80031de20954806809c800f13446da800f1d32063c0038fe71bee00fc04c812d0052042c00d80d308be3ba403080271dd63c9c1dc808108d9009e0078e99031e3f9c6fb803f096e3a1409680e10062006c01780331dca060c3878edb05ae009a019c18f025a00a412d80330435001e6da81111dce02640038df7007e034c043845f001e3a640418d5300b6134426584cf1dd211b4777806f1e4e3bac04980191dca062c126900e812736d46fb803f001e3a640c782a32346115c0498fdb21d5024e772839d0316009a003c00f1d3202640888ee71b6a020c6ed80df0122024c04a8e851db63bac6a9803701a6117c04e80070df23bc43c48f711dd211b446f40df80aa0064089409982223b9c041845f01be392c04c813589a211b204ccdb502223b9c0418d53006e3b7475f8ca3013240dc7bc40df81be044477380831aa6003c74c81311bee057474281811b6a354c01b845f02923ba423681370872196409a41499aa6016c76e80871ee23bc46518dd0826f0f6c6a98db508be3ba42368137113217b41a985b320423baa09bc5af194608fc55440df82223b9c0418edd1b6a037c32d8ef11ee204dc77440df82223b9c0418ca3001e3a648308eef0876044477380831aa6016c76e8db501a6021c22f814b08da3dc4778824901be15540a486de81bf06f40e181770642037a0a5c03701a63de437987a308e104d606988e10135044608883b9078202146a941119b6a0d9422f800f1d324344088814b003204d20a5c00f1d32042c6a980d321e21bfc3d187fd08e2155432c80bd0a2a3ba41e9801e826b3b940488093012a34c47428edb08560ba446d4111a1a23b746da81350df2044209acd530dda328c76c41259c963e242688ee8821710f421d8ef105da3bba007c00f21a2354a078c7071b6903be26f800a801f0abc14d800e818b1e2484f4027810e3e74778809b04aa4032007c00f1b6a01ac0d181251dde04d46fb8b5501aa027c83b84b709a202e40628ee51d0a3ba403780ef029a009c1dc807708da22fc7c18eeb09ee0a7400f8abd15920c0456b40279d0a3b9477780f11dce015414e82a71d7e0d041a9802707423bac76d878709ee41e43cb85f507e503c601b9271213d03be774806b1d7e00d477388bf06860e843c386f7013243c476e80ef1dd900d634884c10865003e348806b03460494777817f026a37dc5aa80f101aa016c028814b0336065474284d1001e02a42a28ec10982137445f8012801f01bc77480891dca0314028808f02d6003c0ea80350682042c1d087890e0a091c12a8edd1de2464c11790ab103e0892085c3b908da22fc6f9841f0215003e0448edb049a1c3c384800f0e9e08420a5c29b013d05260c4814789a2392a09fc3dd203504f60418d52825f13340978ee8826f3b7475f803b206e0262097c4cf0002392a095c3d3099206aa01dcd53194600ec75f41299dda11b477483bb009e3b9a093c59f002504962678b54823b1334777411985e23b6a088c0991d7d03062678e4a813f3a646a98b55026a3f9c6fb40758d9242bc365405f8c463bfc306864d1c4a1b2c82a828c80af414400540498bbe007a011c023021e002a011c00b00463884828823b023a027c03a86bf00ae049402f804902320c0481387730eca19f409e850d0501008e092811d00ae3df401190510b45008e2988501025209d42868057238e085435d86bf056e34b409390270eea1ddc3e386e11b3a197c2828633004603f436486cb02220d842a7812b018203442e9828d1f221ab466a81368257053c14e8f1b0759049e02b82ff060213d409341299b9e306a093cbe50a262f82092c05719de3df42ae411d8a1a345c02b90a300bd046659385131655015e53d8a71210e015a08ac77112ed044e15282d0821f139400f410d81aa420a085c0c708fe025c72e408b811642da082ca69002641b4627410380c2023421f870481ff2b6c0d68afc81e7133c07986cc81fb002c35682b4804b009411440fb89a6201a07bc0ed0f3e0782079c19b075503be06380c50cea1d12076c4370ff9034612d829081871724060c6cb202e1b2205ec1c1018a0a4205dc01b072d01a60348ada814b1a6434d8af68147405424240a184ca099c36540739b7e33cc1df8dc080e3466c09983bd1cc501be77484451ddd01b689086c880af015c50b406995aa0dac568405f80be2d82031c1b71955015e2898a1280670e9c66e40238a9a40c200ec621043a3fb4051801d011e0aa410f88a9050e015c1fb860e8043194c4e6401d8b3200ca00cc25b0045005e0cc8c8e802b1a8c005400d83121fca005c00b053600540068021002e3d246878d09029600647f282190581006618a80ed0049005e010800b002a0064293801712a234b200bc0150032428c005820104fa0054005800d0536089c034807302220d8400b8371001600340fc923707fe369200cc019237e006400a8073021a044c037401980c6002c00c85430b4a432c0be401980c60084006800b002a007403382db061e00646ff4067812634b4361820c803b003400a807306c2002c031806d0536089c00b81f91cde18cc2d081d904a62ff4833820b022204341b88489020200840388cef0402019c1ca801d080d019e67786ab0ff21d8c3e981cb00cd01ce00582011bd5) (ReplayFast.packedGroup 6 0x3a140ae8fdc8033006c0078e99000a3b9c80d8d53007a000c0138ee900321ba43c2909f11be10d4775840b08fd00660018018804f406c2268485004a260200dc00f1d32406c0028ee7003622fc0138eed0cde19d484687ef0d89003e80d8033000a3b9c007803b0086006c45f80271dda176c1fc90d88087000c4b6803ba036354c0028ee7000600ec77680430a3a36d2021c01b034601440b0816b1d0a01540448179020a020406e80031aa6016c01e8eb70b7a1ba437783210e6e06c42328701048209cc1488edc8077068c3218d5301aa010c742804d02d600ec374877d00aa0f7c24284831dde11347758e4d1dd101567af86c48077001477386431aa600f4001803b00f5013602180051dce190c6a9803d0066000c6da91cf01361be43768ec9117e009c2ed908d0736149c2184043800a3b9c3218d53007a000c0b181611b6a026c37c86ed1d9200ee84580268067003c2774027800a3b9c00d88bf08b23bb2002c00f027e00141c8800309de1784243833f1dd90016013800f1aa60014776841d005701543a340298be2009633a8ca2800b00947748003077e001474c812f1dde155c4e840058006009477480d9077e10e40138055001e001408b878f02ca1bcc7648db4800b0094774800f0006237c1d08eeb000a454403d8f6b1b69009e00780bb0b5603d2012c00f004e476402a8024804f003c02a8351072640442938027005600a46aa85d51f3d009e1a885a0804b0d4415382ae801f003c77684a909823b9c0128027005f3eac6a940278036000c01e8eb70dd61e0402c83d31dd100960078eed09823b9c00d84a90006406c6a9803d1d6e1bac3c0812706e5006e1dd83c11dd201346a9400f801e0f8424385a508fd00467978ec8801f148c25480030c8613046a98ee7007a003c0088ee9117e01643c186f300333b2403d8db501ae422476e4011879a113467e8484801f3b9c3218d531d320354008800f117e1134889401181aa00f4001807b0dd21bac38a878100b20dbc774801109a21f74725400f807a000c1dc83cd00f63ba4375878100b1001e271800a8007000c77683e1001e3a640018eed0ae600bc0078e9900063bb42b980071b6a43446a98037019a006c00c8485090e032421a844d089611447748eeb01360d2c37a877d07de17d443b8f7d004900660038db521a2354c01b80cd00b6021c0018eed001e3a6432c88150cea3bc476e824901361bd437e86db04fe0c8480e909102ee389c777400780063bb400c8423001e3a6486d8006803300640078e99000e05a40018eed0036422c243401b80060f847764019801e3a6400185731dd9001e0018eed001e3a6400385730379001e3838d5300b6000c7768f291dce003c74c8177031a064c0c8818f1d0a3bbc7728e4b011204c46fb90891f7a3b7420780d7048e3bac1a284410e060fc2001c003000e1c1c6a94007800e00640078e99003615bc0de401b8032000c0078e990322063c0498e4b038604c419c90e51bed001e00c80071dd210e4001845f001e3a6400d8555012606ec019802708da02b40218019001e3a6400d80930376009c05680b50642000c01980071dd21b1411a8edd194609ec01d409380061c1c0078e99031e392c0018d53026237dc7de8f6f0fc9009e00d85550032001c77484390006117c0198d5308da03640138043814e014c2378ee7018a1e82013c003003200cc6a980d90642001c774843900c21b141198235004d00ce8808f8d2015006e0018707001e3a6400c81bd031e392c0018d53026237dc7de8f8d0fc900660038ee908720184001845f001e3a640b2815f02d237dc74280e50036354c23680d90262392c0c780190382010c0198ee70686133c77780931dca0e8404487870f121c9c3828f95028a090477884f702a6115c7754093807243ac651870a808706142678eee80670c846a980d90d8a014c21391a522ba08cc013cedd1946097c76d40198006003c74c801b1aa603640af8e8502d2001c774843900c215a477786c5030a00647738053084e4574055803b1dba08cc37682431db50066001800f1d32057c74281651bee006c6a985691dde155401c800708be11b4774882f00323bac27b80f68033003c74c800302d21b1400d8d5301b205946fb815f1d0a03940038ee9087201841e28edb19461c3c00c8ee480371c1c001400780061c1c001845f001e3a646a98007003637dc7de87e50c5e009c018c4170d8900be00f81c2804f1f9402881651f7a0c8c25f90a08037006c6a940078006003c74c80071bee006e0988146800f03ac7de400382223b9c0038e4b000602e4063801b1aa604c46fb80550982009c1a883c9085e0edc264858b0699009e0888ee70036003c74c8003031a3a140c88ee503263bbc04c80b90216031c6da80d308be3ba423684751dd60d4c8cc85f5050a3b6c30486d0803704440418ee6800704447738099000e392c02e8db501a6003c74c80831aa604c46fb805500323b9400181bb0382010c0b385691d0a1b1477780e908761bec3878eeb1db60d4c301825704620b5c1144003801e3a640888ee70132001c72580831aa604c46fb801909820154001913f2141000e04c800f1d32001c72581111dce020c6a981311bee0064772818700ba36d406981bd02ba456c74280e900063bbc21d86fb0e1e3bac76d860304ae))) (q (q (ReplayFast.packedGroup 6 0x14775800d088205fc0468061007640f2012c0d50405003e05780011bee00647738047000a3bac001800f1c9643446a984d11dd222fc028400f80323b9c0008df7001a046c0128d53006e36d48b680011bee038c0028eeb0882000c1dc83d1001e3ba2012c71b0dde1c6439a80af048200046fb80191dce011c006817f000601ac03d8079117e0ee4226801b090a155401781b2803719d4335801a803300340bf80011bee000c0148e4b02361c6438d87350dde006412080af035e0c841ec8d53004e01e200cc00d0052392c0008df701c600941dc80051dd611040bf808d00061b6406a8018805300941dc80051dd60034220817f011a00046fb800307b2354c02d803901aa00c4742819509a2013477484f1069620840ad804f0e72043408185550f120ea42d9802911de121c84585e107d1013e0488241019611447788255049e0464772404d87b2354c0188e8501aa016c0028eeb001a11040bf81a3011a1344774863f01f2065404880010482032c2288ef1049209541278edd1dca3b6c33a82f1231e34cc0b640319aa603540008df700b60014775800d088205fc046800309ee38b4468872b0e4a02dc3988241035e00be190802784de3fdc76e4025804a3a14048802f032a009c0028eeb001a00046fb800300b600e406a807b0dd21e147d182410196113446f8ee8805f00046fb80031c960f646a9803901aa01ec37487150235009600680051dd600046fb84f70c0a009a006ceef099a00940068129001a3bbc01280051dd61334774843f00c202340008df7089e159c242804d117e00c433a866b1dba3bc406d8249005e40f2026ceef089e00942b3847f247e1212006c00d1ddd00ee06780d5040636d2018c17b018100be37b830b22da36d2006c4cd1dd200147758001001a37da012c4cd1dd2001477580011bee0ee4006c4cf11be013c7254005800a00bc08e4005804a36d40008df7007e0034773804700060f940028d52805f00ec74c817f004a36d40008df7007e112c0678003079a13440218e4b0e2e07d437b8555009a11fa012c025083200c2012c0251dda00ec74c800d1dce00046fb802f099a133c7748e4b08720eec84f804f9f4a046a017c03b1d32009477680dd00063bbc0bf855703620164398402580763a6401283cd005e423201dc04f1b6a0154225840f00750156776800d1dce000c02c86e91d6e01546a94059801a3b9c3c287151f123ba426680431ddd0156078804f809e0f9401f404f9aa603340008df7001a3b9c0238003009e001645f8004809f00046fb800d1dce011c027400f81ce1c7c3c7909e801b003c0068db480a33cbc03d404ba11e3a1201fc04b01063bb477390f10df21c443c48003000237dc01f8107000237dc0718124809f133477790bf0085012e0008df7007e000c6a980051dda354c069846d099a3bbc04e86f90e32010e0008df7000613447988e4a807b354c0018ca3023d003e20a910d012a0d4c2d0400d87b600046fb8003001e003426684d11dde392c0c481090e361bbc764813c801f003c776844b081200944828e98801f003c00cc04f1aa5003e069801908be020c236400d899a0ee4777800d009e003a006c3b908a60e6c0218f8509e200347768f3908fe175426d8390801b00046fb800308761344725800d08d2155c01e8e991b6a057c88640438772114c20484151dda36d4069843b007a392c0278134807b021c0008df70006038c0c486d90212090438b83fd0dee0c2c74c400f9aa613341dc80011bee00e40018e85007a102420a8eed026a36d40698e4b001e026a01ec39b1f0a37240f783c707223bb42eb80150baa018a01dc3e1120900de0008df701c600fc001870d02350096774844b006e00946a983e3119a120423f8eef007636d402580ab012e4402012c0d5004a1bbc39b844b007a0f8423f403d800615542b381b102fe3bba012c0d5000237dc01c806b0896000c03c807b077200942404037834600046fb80031d0a03940bc80371aa600e406a803d0e6a1ccc376872700f6051402188be807b068c77480371aa603540008df700723a140bc844b000606c42aa847f07720f5c03d8ee70dd21bb43c28715007a048484f8e4b033a01ba01bce85089600041f188cd08fe3bbc2b680371b6a012c0b780a8809b00046fb840f061636d201ec32b089600046fb872920e600f476e82a304b63c2a01ec0011bee03940bc8729028a13c4195804d1de2000c01e8ee504c201447748359079a3ea48b8859321b101460bc808900c2111c397404d800609741348edd007a3b92021c4f11f0500f606d90588077155401d85731d3100ee043844500c200046fb800302fe033c84181b104821cd41958719032a04247254037800237dc01f8555000606142b987131d3100ce75b904701d900be7ed866b0b8e138c2f84001800e0002013c3d91aa5006e77882491db9001676480cd1ed5000600083e10009006600180372171003e884812080033bb4007802f00023b9c74c80dd000a0ee40018eb70de61e8c0978eef0aae0bba000ce9901ba001400183dd0792354c77480011c96133c777817f0aae06c439b85e8800300141e48ee907ba00046a9400f9dda001400783db1dcd003e01780030035001600180051dce406c6a9800f1d320064776801b9d6e1ba43c287151f123ba42688e4b0242) (ReplayFast.packedGroup 6 0x2c2f384a90586178400c8fa10722189c015c0bb0722002c015801d01e6412c01c40438cda1b2c12d80748033002c008845f062e00da008c043001619ac36485670d96067c33a85e10bb6179c161901d07ca006405084cf00223e8403a90b521460a54010cd0b194600e200cc29b098e133c16940118016010c1f282c30cd61b24365819f203a159c2ed84cd0cea00dc05084cf008a00642b28f59002204ec00585e1006e0b0c07f886b06d6137c8518ae680233bdc03b8d3f1ac634946b9809f002205ec12480db088e3dd443790068033002c1f2866b0d92179c2ed84cd0cea178401b803901de012c00c802106d6428c4b74019803227aa025c411008f00041038d70808b002c021866b0d92159c29585e1006e01144d789ad01de008c4d485490ab60dac68289aa808b002c33586c9099e176c05083e505861b2c0cf901d0ace13342f08037008a3d641b584df15762f2403b8010808b2ea45e781ad0275010e00585e7006e010c02284cd008d0116021800b0bce00dc86b80450536012a022c00b21ae010c2f38037008a0a74025c12b008f0e0c18b404580160b0c2f385db0d9219b405086cd1ff21bc40cd80851e26399c0008d771d5a081c09980388087002c2f385e1056a13041c88fff214600d201fc94d035215241af402f805e25a201ec5d7001500be4db8f7d1319003617d80648007002c001802f0209000e005801f132200f400689d5007e000c4da403f938200e413a800d13aa0bec72c805f13a5003600f8013001a041401c89c104ea185c00585d713a618d432f87e30f8e367401ed051134900360068012807325e44b18f7d130500565028015160e137c4c48043020a001c5808afb0d36008c01e8add00722b040d6803f0d660bec1809003017e18547bd8502808700542728b06807f2b3c4778af2807b00540878b068077179400f4039802a41445834029a03617b47ff8333027600a418b40378bce00ba019c02302e100c600989f920da2b7a017c5e1002500b62128d48805315cc0514027955e02cc556402583fe006200ec2dd05360e3c84d401b96562f947be8a40803307ac0004011874635ea007c1ff000100362f0800a800b1ab40004003a29200741bc8374800300041e98010800343446a98011001a3a640028eeb011a00046fb8003001e3b9c00c8eef088200941e08eed09a211342b98e4b090a038c0c4801b0cea1b6406b8edc804b0064777800f1dce00046fb90d11aa600440068e990006010c38d86ef1d6e377c77680d7089a15cc8588edc80331334008400f800237dc8688d5300b600440068e99000a3bac04680031ee23bc4221800f1dda036426684d11dde392c02180e303121c5c38c8d2f1f2a022c37b824104923b9476d8edd066a0a2c11784931b69003e0088147002200646da8025001e3bba012d0d11aa603340008df70072000c0c490bf0211006620f80530051004600c83e50032354c00888bf067a003474c80250032354c00888bf0ae6009c6da90350cea00f2013c57302d2107c8459034802300046fb8039004a00147758ee90696003474c8003002202c46da8fdf02be012a00cc019004a003474c803f1b6a05a40af83b908da40240404019807e36d47768019005a0364013402d800a3bac77488df0f1e1bcc01f8db5003200046fb80031bbe009e03f8d52804b00640068e991f26155486880271dda00147758ee9087e354c2368024804f003474c8573001a3a647c98018804b00046fb80030072036484a807a8033392c00c87171fbe00046fb80e300063afc0228106803300147758ee91c960d2c21f80011bee038c030800d1d32023400181090246039c0908f2502ee0adc7778e851dca3afc022801907de1e6436b81c503923b6c0f99165057e09841789163066a15340ac802d0466436a00cc091028600142fa887703e60bc4158400f801a3a64007923f1f15003e2b58df0801b003c01f8db50032003402d8202801b00340078eed0aae03740028eeb088205fc04680032106003c01f8db5004a3b9c0298019011e009c725802f006e00cc778824900623b7201bc019001e00fc6da8ee9006e45b42364037800a3bac1a58789001e077c776403386a241f42e684d7069900be007800d1dda155c06e817f00061422013c241001e0034776855701ba05fc00180271dba00bc32c80330e321cd43a481b28067000408d8df68063003c01f8db5004a3b9c029824f1db603ac8c8402f800237dc007800d1dda155c06e80051dd611040174027800237dc006800f1dda155c06e80051dd61104013802f88e61e8438c811a804f00046fb80e3001a003c776855701ba05fc001827303661cd438c80e6804b0064007803f1b6a00347768557000a3bac001803304050066006800f1dda155c0028eeb0006006477480251dce00cc1ea8d52804b00641e58ee880330ee40028eeb069600340078eed0aae0374220846f0f421e240ef400f801a05fc0028eeb000237dc00180191dce011c007802507720f8c1e68d531dd2035403d86ed0205009600680011bee00946da830b0df21bdc38c802700863ba2012c019004a3ba401781f1117d009600780051dd60034220817f011a13440218e4b0e36017401280b6805f003c006817f000a3bac01d8f7f020500a62268029211a361c054402988463f540554027801e)) (q (ReplayFast.packedGroup 5 0xe400585d70bbe004c0248007053a383c00c8029035a01a200dc467158e2b0c90c87bd2259004600380150c361acc6c882fb154e27dc7be8ad2801f002c2ef80848007002c00392090016015c0508005000e007c2f28017003a41b43b38383206a008c0d080270b5e3564406838f07263ebc7d082af056a1b141a980111b2a04040b3816b0a56006c29781e3049609b4068820b08b61e74319802b0062000c007802d1a1a35da016cd5b181607ec5d6402b87063bdc7d0802b005a082419f8d5b1c8a399472a8307008201ca016c00f005a08146bb402b802a140c202401b80460a4c65180310a06006c2ad4027803e015c00e800b0bca001c8369035070602849268293004e0c5c6518030804f40fc015401d80ae007c00b800b0bca028400382af0706009c00e402b800e13343a5806c804f328c14991eb249a0ad403e8258803b1a441c181c30072342c01a85b10c5627ea00dc7bd0ec6009a002c00b20a2002c087800b003a028400d8004803b002c356801b003a25c4015800b00922b645d38007002e00042ef801300ee03f480d8ca31a4a02f4068895c8057002c0248021004b3e84061401f8076002a002cad9174e30bc0f58004803b002c2eb905100161ab400d800b0bca007c56c8ba7004a30ba00dc007064200ac00590510016006c050801d21a21ab4651401b807a006a015c29101a242ca00dc0210056006c00e8321000e002c01789710bbe004c07790d501e6030c07e81012036328c05e829301a2017c72a8301006500be0058007241100ae6c7800a80431ab400540198016177c2eb86ad000e0a747078383003200a47ff8d71034601c200eca0115623df45754019844e05cc2e380fb0d91001e00586ad000d00460d0841a801b0c0417040078016179c1c1800b0bb6001c86a80a0800f0034851800b0bce17846f083910022117c01b800705360b542688316800f002c1618017000e3e84021401781e60fd47074007801a428c00582c30022117c2d280070bce17846f08391006e006418b84cd003a00841e08139002d00860238d38803b0e4401c82131eb100663788317099a3854095400d8016179c2f0800d1f42176c16184e309be0e4400e86270142010c651802a801b003414e80190e9604aa006c01108be002c01b83170042002c2f085db0bce0b0c1ae84cd07361d2c26883b70992138c26f8dfd0d920fe401f8023038619145fe8d0b13ce00e40178141138a279400689a88043002c2ed85e7058612a4022835d099a1d2c26883b7099204ac2718dfd1d120fe40fe829d0386010c01040458952002c2f085db0bce0b0c00c8fa1003a010c0508ca309c6) (ReplayFast.packedGroup 3 0xb09c6008402b80070016000c024800f004a003400082931945000600580030092015c2ef80ef000206842eb800700be3df403385a10722352c1d986068003003402b800b000601240128001001e070c70b80ef0012002c00185d70bbe004c0248005000e045435c827912dd002602b800b0006003c0248017001a175c2ef801300ee349401280010b66001400380111aee118423480091ade034465140118006002c00680570092009400785df000e38bc651400d8016000c2eb85df0026015c0248017000a001c00a803908ce03bc01180a5003200445658adb05f6003455f4011800e0054008801a8033))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28069 : (runProg 6 (evenMask 217) (s28069,get4 s28069 0) p28069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h22 h28 h38 h52 h64 h72 h76 h82 h84 h90 h94 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28069 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u84 84),(R (R Z4914 u14 14) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1920,Z5566,Z1920,Z1920⟩,⟨Z2749,Z7120,Z2749,Z2749⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4158 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1207,(R Z5017 u14 14),Z1207,Z1207⟩,⟨(R Z2079 u72 72),(R Z5715 u38 38),(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u57 Z2942 57),Z7298,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z440,Z4482,Z440,Z440⟩,⟨Z1554,(R Z5175 u84 84),Z1554,Z1554⟩,⟨Z2336,Z6731,Z2336,Z2336⟩,⟨Z3382,Z7624,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4756 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,(R Z5288 u22 22),Z1751,Z1751⟩,⟨(R u57 Z2518 57),Z6851,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3927,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,(R (R Z4935 u14 14) u22 22),Z1064,Z1064⟩,⟨Z1965,(R Z5604 u38 38),Z1965,Z1965⟩,⟨(R u126 Z2806 126),Z7155,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z291,(R Z4214 u22 22),Z291,Z291⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5054 u14 14),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5743 u38 38),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3033 57),(R Z7434 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4529 u38 38),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1606,(R Z5222 u22 22),Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z6751,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3434,Z7711,Z3434,Z3434⟩⟩,⟨⟨Z754,(R (R Z4782 u22 22) u76 76),Z754,Z754⟩,⟨(R Z1787 u43 43),(R Z5420 u38 38),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2581 u52 52),Z6893,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4018 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z4972 u14 14),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5650,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2851 u63 63),Z7197,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4320,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R Z5099 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2177 108),Z5821,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7494 u82 82),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z618,Z4582,Z618,Z618⟩,⟨Z1659,(R Z5241 u22 22),Z1659,Z1659⟩,⟨(R u107 Z2434 107),Z6785,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3498,(R Z7762 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R Z4826 u76 76),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨Z1831,(R Z5462 u38 38),Z1831,Z1831⟩,⟨(R Z2638 u52 52),(R Z6996 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4082 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z4995 u14 14),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2035,Z5682,Z2035,Z2035⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7249 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z387,Z4408,Z387,Z387⟩,⟨(R u90 Z1433 90),(R Z5130 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6419,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3335,Z7583,Z3335,Z3335⟩⟩,⟨⟨Z683,Z4722,Z683,Z683⟩,⟨(R u65 Z1704 65),(R (R Z5261 u22 22) u38 38),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6821,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3579,Z7834,Z3579,Z3579⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4856 u38 38) u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5532 u38 38),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2703 116),(R Z7072 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,(R (R Z4922 u14 14) u22 22),Z982,Z982⟩,⟨Z1951,Z5575,Z1951,Z1951⟩,⟨Z2761,(R Z7129 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4178 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1223,(R Z5031 u14 14),Z1223,Z1223⟩,⟨Z2083,(R Z5728 u38 38),Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z7370,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4494,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1577 u63 63),(R Z5208 u22 22),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2346 u125 125),Z6737,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,Z7668,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4765 u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R Z5294 u22 22),Z1755,Z1755⟩,⟨(R u57 Z2525 57),Z6860,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3974 u14 14) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1073,(R (R Z4955 u14 14) u38 38),Z1073,Z1073⟩,⟨Z1971,Z5613,Z1971,Z1971⟩,⟨(R u126 Z2813 126),Z7164,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4228 u22 22),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u121 Z1279 121),(R (R Z5061 u22 22) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R Z5748 u38 38),Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7445 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4535 u38 38),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5227 u22 22),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2396,Z6756,Z2396,Z2396⟩,⟨Z3445,(R Z7734 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z775,(R Z4803 u76 76),Z775,Z775⟩,⟨(R Z1791 u43 43),Z5437,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2587 116),Z6909,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4034 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R Z4977 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R Z5657 u38 38),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2859 127),(R Z7210 u82 82),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4330,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,(R Z5107 u84 84),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5839,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7517 u82 82),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z629,Z4642,Z629,Z629⟩,⟨(R u1 Z1669 1),(R Z5245 u22 22),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R (R Z6796 u28 28) u82 82),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3505,Z7777,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),(R Z4834 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1846 108),Z5468,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2646 116),(R Z7043 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4094 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R Z4999 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,Z5688,Z2048,Z2048⟩,⟨Z2908,(R Z7256 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z398 1),(R Z4426 u38 38),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R (R Z5140 u38 38) u84 84),Z1461,Z1461⟩,⟨(R u108 Z2280 108),Z6714,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3351,(R Z7590 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z693,(R (R Z4737 u14 14) u76 76),Z693,Z693⟩,⟨Z1720,(R (R Z5265 u22 22) u38 38),Z1720,Z1720⟩,⟨(R u108 Z2487 108),Z6834,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3604⟩,⟨⟨Z924,(R Z4883 u76 76),Z924,Z924⟩,⟨Z1871,(R Z5537 u38 38),Z1871,Z1871⟩,⟨(R u116 Z2713 116),Z7079,(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1044 u22 22),(R (R (R Z4926 u14 14) u22 22) u38 38),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1955,Z5591,Z1955,Z1955⟩,⟨(R Z2770 u125 125),Z7140,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4201 u22 22),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z5038 u14 14),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u57 Z2100 57),(R Z5733 u38 38),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2962 121),(R (R Z7401 u28 28) u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4506,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u127 Z1588 127),(R Z5212 u22 22),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 Z2354 62),Z6741,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,(R Z7691 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4772 u22 22) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1759,(R Z5300 u22 22),Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z6868,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3994 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,(R Z4960 u14 14),Z1106,Z1106⟩,⟨Z1975,Z5634,Z1975,Z1975⟩,⟨Z2821,Z7180,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z306 7),(R Z4237 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5066 u22 22) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2159 u44 44),Z5770,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7452 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z548,(R Z4542 u38 38),Z548,Z548⟩,⟨Z1637,(R Z5231 u22 22),Z1637,Z1637⟩,⟨(R Z2423 u43 43),Z6761,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3469,(R Z7743 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z780 u14 14),(R Z4808 u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u107 Z1799 107),Z5451,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2611 u82 82) u122 122),Z6941,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4056 u14 14) u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R Z4984 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),(R Z5661 u38 38),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2866 127),Z7222,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4358,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1389 u123 123),(R Z5115 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5860,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7539 u82 82),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z641,Z4658,Z641,Z641⟩,⟨(R u65 Z1689 65),(R Z5251 u22 22),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6805 u82 82),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3525,Z7802,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z851 65),(R Z4842 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1851,Z5490,Z1851,Z1851⟩,⟨Z2655,Z7050,Z2655,Z2655⟩,Z3789⟩⟩,⟨⟨⟨Z158,(R Z4106 u14 14),Z158,Z158⟩,⟨Z1189,(R (R Z5005 u14 14) u38 38),Z1189,Z1189⟩,⟨(R Z2053 u38 38),Z5702,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z2917 116),Z7267,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4456,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,(R (R Z5144 u38 38) u84 84),Z1487,Z1487⟩,⟨Z2295,Z6720,Z2295,Z2295⟩,⟨Z3357,(R Z7596 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4744 u14 14) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1735 u38 38),(R Z5271 u22 22),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2495,(R Z6840 u28 28),Z2495,Z2495⟩,Z3614⟩,⟨⟨Z938,(R Z4898 u76 76),Z938,Z938⟩,⟨(R Z1895 u38 38),Z5543,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z7090 u82 82),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3895 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1054,(R (R Z4931 u14 14) u22 22),Z1054,Z1054⟩,⟨Z1960,(R Z5600 u38 38),Z1960,Z1960⟩,⟨(R u62 Z2777 62),Z7149,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4208 u22 22),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u57 Z1250 57),(R Z5045 u14 14),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2115 121),(R Z5738 u38 38),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z493,(R Z4516 u38 38),Z493,Z493⟩,⟨(R u127 Z1595 127),(R Z5217 u22 22),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2382 126),Z6747,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,Z7698,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4777 u22 22) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1763,(R Z5305 u22 22),Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z6877,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4002 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z4967 u14 14),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1984 7),Z5641,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2829,(R Z7192 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z324 71),(R Z4242 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1355,(R (R Z5091 u38 38) u84 84),Z1355,Z1355⟩,⟨(R u108 Z2166 108),Z5783,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 Z3183 62),Z7469,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4558,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5236 u22 22) u38 38),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u127 Z2430 127),(R Z6779 u82 82),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3488,(R Z7749 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z800,(R Z4819 u76 76),Z800,Z800⟩,⟨Z1818,(R Z5458 u38 38),Z1818,Z1818⟩,⟨Z2633,Z6966,Z2633,Z2633⟩,Z3757⟩⟩,⟨⟨⟨Z88,(R Z4074 u14 14),Z88,Z88⟩,⟨(R u71 Z1161 71),(R Z4989 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z5668,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,Z7241,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z341 7),(R Z4378 u38 38),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1393 u123 123),(R Z5120 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6009,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3322,(R Z7558 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z649,Z4674,Z649,Z649⟩,⟨(R u65 Z1698 65),(R Z5255 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2469,Z6813,Z2469,Z2469⟩,⟨Z3550,Z7818,Z3550,Z3550⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4852 u38 38) u76 76),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1857,Z5503,Z1857,Z1857⟩,⟨(R u116 Z2695 116),Z7065,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3823⟩⟩,⟨⟨⟨Z162,(R Z4130 u84 84),Z162,Z162⟩,⟨Z1202,(R (R Z5010 u14 14) u38 38),Z1202,Z1202⟩,⟨Z2067,(R Z5711 u38 38),Z2067,Z2067⟩,⟨(R u57 Z2938 57),Z7275,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4471 u38 38),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5153 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2316,Z6724,Z2316,Z2316⟩,⟨Z3375,Z7609,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,(R Z5275 u22 22),Z1741,Z1741⟩,⟨(R u57 Z2509 57),(R Z6845 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3618⟩,⟨⟨Z958,(R (R Z4909 u14 14) u84 84),Z958,Z958⟩,⟨Z1902,Z5559,Z1902,Z1902⟩,⟨Z2740,Z7099,Z2740,Z2740⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,(R (R Z4917 u14 14) u84 84),Z971,Z971⟩,⟨Z1921,Z5568,Z1921,Z1921⟩,⟨Z2755,Z7121,Z2755,Z2755⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4162 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1210,(R Z5018 u14 14),Z1210,Z1210⟩,⟨(R Z2080 u72 72),(R Z5725 u38 38),(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨(R u57 Z2943 57),Z7302,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z444,Z4484,Z444,Z444⟩,⟨Z1558,(R Z5179 u84 84),Z1558,Z1558⟩,⟨(R Z2342 u125 125),Z6733,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,(R Z7633 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4757 u38 38) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,(R Z5289 u22 22),Z1752,Z1752⟩,⟨(R u57 Z2521 57),Z6856,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1067,(R Z4952 u14 14),Z1067,Z1067⟩,⟨Z1966,(R Z5605 u38 38),Z1966,Z1966⟩,⟨(R u126 Z2807 126),Z7157,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z292,(R Z4216 u22 22),Z292,Z292⟩,⟨(R u121 Z1274 121),(R (R Z5058 u22 22) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5744 u38 38),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3071,Z7436,Z3071,Z3071⟩⟩,⟨⟨(R Z517 u43 43),(R Z4530 u38 38),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1614,(R Z5223 u22 22),Z1614,Z1614⟩,⟨(R u126 Z2391 126),Z6753,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3437,Z7713,Z3437,Z3437⟩⟩,⟨⟨Z758,(R Z4800 u76 76),Z758,Z758⟩,⟨Z1788,Z5425,Z1788,Z1788⟩,⟨(R Z2582 u52 52),Z6894,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4022 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R Z4973 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z5653 u38 38),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,(R Z7202 u82 82),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z329 71),Z4322,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R Z5102 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2180,Z5825,Z2180,Z2180⟩,⟨(R u126 Z3207 126),(R Z7496 u82 82),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4584,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5242 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2435 127),Z6786,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3500,Z7769,Z3500,Z3500⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z4827 u38 38) u76 76),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5465,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2640 116),Z7009,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4084 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R Z4996 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2036,Z5683,Z2036,Z2036⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7250 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4410,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5131 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6609,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3337,Z7587,Z3337,Z3337⟩⟩,⟨⟨Z685,(R (R (R Z4733 u14 14) u76 76) u84 84),Z685,Z685⟩,⟨Z1706,(R (R Z5262 u22 22) u38 38),Z1706,Z1706⟩,⟨(R u108 Z2481 108),(R Z6829 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3589⟩,⟨⟨(R Z888 u26 26),(R Z4862 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u108 Z1862 108),(R Z5534 u38 38),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 Z2704 116),Z7074,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z4923 u14 14) u22 22),Z1023,Z1023⟩,⟨Z1952,(R Z5587 u38 38),Z1952,Z1952⟩,⟨(R Z2766 u125 125),(R Z7130 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5032 u14 14),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u57 Z2089 57),(R Z5729 u38 38),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z7372,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4498,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R Z1578 u63 63),(R Z5209 u22 22),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2347 u125 125),(R Z6738 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,(R Z7688 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4769 u22 22) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R Z5295 u22 22),Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z6862,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3978 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1074,(R Z4956 u14 14),Z1074,Z1074⟩,⟨Z1972,Z5626,Z1972,Z1972⟩,⟨(R u126 Z2815 126),Z7166,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4231 u22 22),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 Z1280 121),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2141,(R Z5750 u38 38),Z2141,Z2141⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7446 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4538 u38 38),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1630 u64 64),(R Z5228 u22 22),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2401,Z6757,Z2401,Z2401⟩,⟨Z3446,(R Z7735 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z776,(R Z4805 u76 76),Z776,Z776⟩,⟨(R u107 Z1793 107),Z5441,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2589 116),Z6910,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4038 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R Z4979 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),(R Z5658 u38 38),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2860 127),(R Z7217 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4338,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1375,(R Z5109 u84 84),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5840,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R Z7522 u28 28) u82 82),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z631,Z4650,Z631,Z631⟩,⟨(R u1 Z1672 1),(R (R Z5247 u22 22) u38 38),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2440 107),(R Z6798 u82 82),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3517,Z7797,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),(R Z4835 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1847 116),Z5481,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2649 116),Z7045,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3784⟩⟩,⟨⟨⟨Z141,(R Z4096 u14 14),Z141,Z141⟩,⟨Z1177,(R Z5000 u14 14),Z1177,Z1177⟩,⟨Z2049,Z5689,Z2049,Z2049⟩,⟨(R u116 Z2910 116),Z7258,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4430,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1469,(R (R Z5141 u38 38) u84 84),Z1469,Z1469⟩,⟨(R u108 Z2282 108),Z6716,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3352,(R Z7591 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z696,(R (R Z4738 u14 14) u76 76),Z696,Z696⟩,⟨Z1726,(R (R Z5266 u22 22) u38 38),Z1726,Z1726⟩,⟨Z2489,Z6836,Z2489,Z2489⟩,Z3610⟩,⟨⟨Z926,(R Z4889 u76 76),Z926,Z926⟩,⟨Z1885,(R Z5538 u38 38),Z1885,Z1885⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7082 u82 82),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1046 u22 22),(R (R Z4927 u14 14) u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1956,Z5594,Z1956,Z1956⟩,⟨(R Z2771 u125 125),Z7145,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4203 u22 22),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5039 u14 14),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u57 Z2102 57),(R Z5734 u38 38),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),(R Z7403 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4513 u38 38),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u127 Z1589 127),(R Z5214 u22 22),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u62 Z2360 62),Z6742,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3417,(R Z7692 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4773 u22 22) u38 38) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1760,(R Z5301 u22 22),Z1760,Z1760⟩,⟨(R u121 Z2544 121),Z6869,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3997 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1112,(R Z4962 u14 14),Z1112,Z1112⟩,⟨Z1976,Z5638,Z1976,Z1976⟩,⟨Z2825,Z7181,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),(R Z4238 u22 22),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5068 u22 22) u84 84),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2160 u44 44),Z5772,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7461,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z551,(R Z4544 u38 38),Z551,Z551⟩,⟨Z1638,(R Z5232 u22 22),Z1638,Z1638⟩,⟨(R (R Z2426 u43 43) u63 63),Z6771,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3470,(R Z7745 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z783,(R Z4810 u76 76),Z783,Z783⟩,⟨(R u107 Z1805 107),(R Z5454 u38 38),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2613,(R Z6954 u82 82),Z2613,Z2613⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4062 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R Z4985 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z5664,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2868 127),Z7224,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4360,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1390 u123 123),(R (R Z5116 u38 38) u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u107 Z2226 107),Z5869,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3317,(R Z7541 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z644,Z4659,Z644,Z644⟩,⟨(R u65 Z1692 65),(R Z5252 u22 22),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6808 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3545,Z7803,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z853 65),(R Z4844 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5495,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2665 u123 123),Z7060,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3803⟩⟩,⟨⟨⟨Z159,(R Z4110 u14 14),Z159,Z159⟩,⟨Z1191,(R (R Z5006 u14 14) u38 38),Z1191,Z1191⟩,⟨(R Z2054 u38 38),Z5703,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2920,Z7269,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z418 65),Z4462,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5145 u38 38) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2302,(R Z6721 u28 28),Z2302,Z2302⟩,⟨Z3359,Z7598,Z3359,Z3359⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4745 u14 14) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1738 u38 38),(R Z5272 u22 22),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u108 Z2498 108),(R Z6841 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3615⟩,⟨⟨Z940,(R (R (R Z4904 u14 14) u22 22) u84 84),Z940,Z940⟩,⟨Z1897,Z5545,Z1897,Z1897⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z7092 u82 82),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3899 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1056,(R (R Z4932 u14 14) u22 22),Z1056,Z1056⟩,⟨Z1961,(R Z5601 u38 38),Z1961,Z1961⟩,⟨(R u62 Z2783 62),Z7151,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4210 u22 22) u38 38),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5049 u14 14),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2117 121),(R Z5739 u38 38),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7415,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z496,(R Z4522 u38 38),Z496,Z496⟩,⟨(R u127 Z1597 127),(R Z5218 u22 22),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2384 126),Z6748,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,Z7705,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4778 u22 22) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1764,(R Z5307 u22 22),Z1764,Z1764⟩,⟨(R u121 Z2551 121),Z6886,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4004 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1126 u94 94),(R (R Z4968 u14 14) u38 38),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),Z5645,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2831,Z7193,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z325 71),(R Z4244 u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R Z5092 u84 84),Z1358,Z1358⟩,⟨Z2171,Z5784,Z2171,Z2171⟩,⟨(R u62 Z3191 62),Z7471,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4562,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5237 u22 22),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2431,Z6780,Z2431,Z2431⟩,⟨Z3489,(R Z7751 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z4820 u76 76),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1819,(R Z5459 u38 38),Z1819,Z1819⟩,⟨(R Z2634 u52 52),Z6985,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4076 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z4991 u14 14) u38 38),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z5669,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2888,Z7243,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z342 7),(R Z4380 u38 38),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1421 90),(R Z5121 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6011,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3326,(R Z7568 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z651,Z4682,Z651,Z651⟩,⟨(R u65 Z1700 65),(R Z5256 u22 22),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6815,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3572,Z7820,Z3572,Z3572⟩⟩,⟨⟨Z868,(R (R Z4853 u38 38) u76 76),Z868,Z868⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5521 u38 38),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2697 116),(R Z7068 u82 82),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3824⟩⟩,⟨⟨⟨Z163,(R Z4142 u84 84),Z163,Z163⟩,⟨(R Z1203 u22 22),(R Z5013 u14 14),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2068,(R Z5712 u38 38),Z2068,Z2068⟩,⟨(R u57 Z2939 57),Z7278,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4472 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1504 62),(R Z5154 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2318,Z6725,Z2318,Z2318⟩,⟨Z3376,Z7612,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4753 u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R Z5285 u22 22),Z1744,Z1744⟩,⟨(R u57 Z2512 57),(R Z6847 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩,⟨⟨(R Z964 u84 84),(R (R (R Z4910 u14 14) u38 38) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1903,Z5560,Z1903,Z1903⟩,⟨Z2741,Z7100,Z2741,Z2741⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,(R (R Z4918 u14 14) u84 84),Z973,Z973⟩,⟨Z1922,Z5573,Z1922,Z1922⟩,⟨Z2757,Z7122,Z2757,Z2757⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4166 u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1212,(R Z5019 u14 14),Z1212,Z1212⟩,⟨(R Z2081 u72 72),(R Z5726 u38 38),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u57 Z2944 57),(R Z7322 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z455,Z4486,Z455,Z455⟩,⟨Z1559,(R Z5187 u84 84),Z1559,Z1559⟩,⟨(R Z2344 u125 125),(R Z6734 u82 82),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,(R Z7645 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4758 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R Z5290 u22 22),Z1753,Z1753⟩,⟨(R u57 Z2522 57),Z6857,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,(R Z4953 u14 14),Z1070,Z1070⟩,⟨Z1968,(R Z5606 u38 38),Z1968,Z1968⟩,⟨(R u126 Z2809 126),Z7158,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z293,(R Z4224 u22 22),Z293,Z293⟩,⟨(R u121 Z1276 121),(R (R Z5059 u22 22) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R Z5745 u38 38),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7437,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4531 u38 38),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1620,(R (R Z5224 u22 22) u38 38),Z1620,Z1620⟩,⟨(R u126 Z2393 126),(R Z6754 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z7715,Z3441,Z3441⟩⟩,⟨⟨Z764,(R Z4801 u76 76),Z764,Z764⟩,⟨(R Z1789 u43 43),(R Z5432 u38 38),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2584 u52 52),Z6895,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4026 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R Z4975 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z5655 u38 38),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2853 127),(R (R Z7205 u28 28) u82 82),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4326 u38 38),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1368,(R (R Z5104 u38 38) u84 84),Z1368,Z1368⟩,⟨(R Z2187 u122 122),Z5826,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z7512 u28 28) u82 82),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z621 u14 14),Z4622,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5243 u22 22),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2437 127),Z6788,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3501,Z7771,Z3501,Z3501⟩⟩,⟨⟨Z811,(R Z4828 u76 76),Z811,Z811⟩,⟨(R (R Z1844 u44 44) u52 52),Z5466,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2642 116),Z7011,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4090 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R Z4997 u14 14),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2038,Z5684,Z2038,Z2038⟩,⟨(R u116 Z2905 116),(R Z7251 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4414,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z5134 u84 84),Z1447,Z1447⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6611,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3339,(R Z7588 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z689,(R (R (R Z4734 u14 14) u22 22) u76 76),Z689,Z689⟩,⟨Z1712,(R (R Z5263 u22 22) u38 38),Z1712,Z1712⟩,⟨Z2482,Z6831,Z2482,Z2482⟩,Z3591⟩,⟨⟨Z919,(R Z4863 u76 76),Z919,Z919⟩,⟨(R u116 Z1863 116),(R Z5535 u38 38),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2706 116),Z7075,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1038,(R (R Z4924 u14 14) u22 22),Z1038,Z1038⟩,⟨Z1953,Z5588,Z1953,Z1953⟩,⟨(R Z2767 u125 125),(R Z7132 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4195 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5034 u14 14),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u57 Z2091 57),(R Z5730 u38 38),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2948 57),(R Z7398 u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4502,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u127 Z1583 127),(R Z5210 u22 22),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2348,Z6739,Z2348,Z2348⟩,⟨Z3412,(R Z7689 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4770 u22 22) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,(R Z5296 u22 22),Z1757,Z1757⟩,⟨(R u121 Z2538 121),Z6864,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3982 u22 22) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1075,(R Z4958 u14 14),Z1075,Z1075⟩,⟨Z1973,Z5632,Z1973,Z1973⟩,⟨(R u126 Z2816 126),Z7173,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4234 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 Z1317 90),(R (R Z5063 u22 22) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2145,Z5764,Z2145,Z2145⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7448 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4539 u38 38),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5229 u22 22),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2403,Z6758,Z2403,Z2403⟩,⟨Z3447,(R Z7736 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z777,(R Z4806 u76 76),Z777,Z777⟩,⟨Z1794,(R Z5443 u38 38),Z1794,Z1794⟩,⟨Z2592,Z6912,Z2592,Z2592⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4042 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R (R Z4980 u14 14) u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),(R Z5659 u38 38),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2862 127),Z7219,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,(R Z5111 u84 84),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5847,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R Z7524 u28 28) u82 82),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z632,Z4654,Z632,Z632⟩,⟨(R u1 Z1674 1),(R Z5248 u22 22),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 Z2441 127),(R Z6799 u82 82),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3519,Z7798,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4838 u38 38) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 Z1849 108),Z5482,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2651,Z7046,Z2651,Z2651⟩,Z3786⟩⟩,⟨⟨⟨Z155,(R Z4102 u14 14),Z155,Z155⟩,⟨Z1182,(R (R Z5002 u14 14) u38 38),Z1182,Z1182⟩,⟨Z2050,Z5690,Z2050,Z2050⟩,⟨(R u116 Z2911 116),Z7265,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4438,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1470,(R (R Z5142 u38 38) u84 84),Z1470,Z1470⟩,⟨(R u108 Z2285 108),(R Z6717 u82 82),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3353,(R Z7592 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4739 u14 14) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1732,(R Z5269 u22 22),Z1732,Z1732⟩,⟨(R u108 Z2491 108),Z6838,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3611⟩,⟨⟨Z930,(R Z4890 u76 76),Z930,Z930⟩,⟨(R Z1893 u38 38),(R Z5539 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z7084 u82 82),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1049,(R (R Z4929 u14 14) u22 22),Z1049,Z1049⟩,⟨Z1957,Z5595,Z1957,Z1957⟩,⟨Z2772,Z7146,Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4204 u22 22),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R Z5040 u14 14),Z1235,Z1235⟩,⟨(R Z2105 u43 43),(R Z5735 u38 38),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7404 u82 82),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4514 u38 38),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u127 Z1592 127),(R Z5215 u22 22),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2377 126),Z6743,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,(R Z7694 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4774 u22 22) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1761,(R Z5303 u22 22),Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z6871,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3998 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R Z4963 u14 14),Z1118,Z1118⟩,⟨Z1977,Z5639,Z1977,Z1977⟩,⟨Z2826,Z7183,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z314 7),(R Z4239 u22 22),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5069 u22 22) u84 84),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2162 u44 44),Z5776,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z3181 62),Z7463,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z557,(R Z4546 u38 38),Z557,Z557⟩,⟨Z1640,(R Z5233 u22 22),Z1640,Z1640⟩,⟨(R u107 Z2428 107),Z6772,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,(R Z7747 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z788,(R Z4814 u76 76),Z788,Z788⟩,⟨(R u107 Z1808 107),(R Z5456 u38 38),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2629,(R Z6961 u28 28),Z2629,Z2629⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4066 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R Z4987 u14 14),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z5665,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2869 127),Z7231,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4362,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1391 u123 123),(R Z5117 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u107 Z2228 107),Z5957,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3319,(R Z7547 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z646,Z4662,Z646,Z646⟩,⟨(R u65 Z1694 65),(R Z5253 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6810,Z2454,Z2454⟩,⟨Z3546,Z7809,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z854 65),(R Z4845 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1853 108),Z5496,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2693 116),Z7061,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3805⟩⟩,⟨⟨⟨Z160,(R Z4114 u14 14),Z160,Z160⟩,⟨Z1200,(R (R Z5008 u14 14) u38 38),Z1200,Z1200⟩,⟨Z2058,(R Z5709 u38 38),Z2058,Z2058⟩,⟨(R u116 Z2923 116),Z7272,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4469 u38 38),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5146 u38 38) u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2306,Z6722,Z2306,Z2306⟩,⟨Z3372,Z7605,Z3372,Z3372⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4747 u14 14) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1739,(R Z5273 u22 22),Z1739,Z1739⟩,⟨(R Z2504 u128 128),(R Z6842 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3616⟩,⟨⟨Z942,(R (R Z4906 u14 14) u84 84),Z942,Z942⟩,⟨Z1899,Z5547,Z1899,Z1899⟩,⟨Z2719,Z7096,Z2719,Z2719⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3903 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1058,(R (R Z4933 u14 14) u22 22),Z1058,Z1058⟩,⟨Z1962,(R Z5602 u38 38),Z1962,Z1962⟩,⟨(R u126 Z2800 126),Z7152,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4212 u22 22) u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5051 u14 14),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2119 121),(R Z5740 u38 38),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z7416,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z499,(R Z4524 u38 38),Z499,Z499⟩,⟨(R u127 Z1598 127),(R Z5219 u22 22),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2386 126),Z6749,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,Z7707,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4780 u22 22) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,(R Z5308 u22 22),Z1768,Z1768⟩,⟨Z2556,Z6888,Z2556,Z2556⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4006 u38 38) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4969 u14 14),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u7 Z1987 7),Z5647,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2848,Z7194,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),(R Z4246 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1361,(R Z5094 u84 84),Z1361,Z1361⟩,⟨(R u108 Z2173 108),Z5786,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z3192 62),Z7474,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z599,Z4570,Z599,Z599⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5239 u22 22),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u107 Z2432 107),Z6782,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3491,(R Z7753 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z4822 u76 76),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1822,(R Z5460 u38 38),Z1822,Z1822⟩,⟨(R Z2635 u52 52),Z6987,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4078 u14 14) u38 38),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z4992 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z5680,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7247,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4390,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1424 90),(R Z5124 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6149,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3327,(R Z7578 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z679,Z4698,Z679,Z679⟩,⟨(R u65 Z1701 65),(R (R Z5258 u22 22) u38 38),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6818,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3574,Z7824,Z3574,Z3574⟩⟩,⟨⟨Z880,(R (R Z4854 u38 38) u76 76),Z880,Z880⟩,⟨(R u108 Z1859 108),Z5524,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2698 116),Z7069,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3825⟩⟩,⟨⟨⟨Z164,(R (R Z4146 u38 38) u84 84),Z164,Z164⟩,⟨(R Z1205 u22 22),(R Z5014 u14 14),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2070,(R Z5713 u38 38),Z2070,Z2070⟩,⟨(R u57 Z2940 57),Z7284,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4474,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u26 26),(R Z5172 u84 84),(R (R (R Z1521 u14 14) u22 22) u26 26),(R (R (R Z1521 u14 14) u22 22) u26 26)⟩,⟨Z2332,Z6726,Z2332,Z2332⟩,⟨Z3378,Z7613,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4754 u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R Z5286 u22 22),Z1746,Z1746⟩,⟨(R u57 Z2515 57),Z6848,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3620⟩,⟨⟨(R Z966 u84 84),(R (R Z4911 u14 14) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,Z5562,Z1905,Z1905⟩,⟨Z2744,Z7102,Z2744,Z2744⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z976,(R (R Z4919 u14 14) u84 84),Z976,Z976⟩,⟨Z1923,Z5574,Z1923,Z1923⟩,⟨Z2758,Z7123,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1217,(R Z5029 u14 14),Z1217,Z1217⟩,⟨(R Z2082 u72 72),(R Z5727 u38 38),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u57 Z2945 57),(R Z7357 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4490,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1564,(R Z5190 u84 84),Z1564,Z1564⟩,⟨(R Z2345 u125 125),Z6735,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3386,Z7660,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4761 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,(R Z5292 u22 22),Z1754,Z1754⟩,⟨(R u57 Z2524 57),Z6858,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1072,(R Z4954 u14 14),Z1072,Z1072⟩,⟨Z1969,Z5611,Z1969,Z1969⟩,⟨(R u126 Z2812 126),Z7160,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4226 u22 22),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 Z1277 121),(R (R Z5060 u22 22) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R Z5747 u38 38),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7444 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4534 u38 38),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5225 u22 22),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z6755,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,Z7717,Z3443,Z3443⟩⟩,⟨⟨Z765,(R (R Z4802 u38 38) u76 76),Z765,Z765⟩,⟨(R Z1790 u43 43),Z5436,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2586 u52 52),Z6896,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R Z4976 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z5656 u38 38),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2856 127),(R Z7208 u82 82),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4328 u38 38),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,(R Z5105 u84 84),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5832,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u127 Z3257 127),(R Z7515 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z628,Z4638,Z628,Z628⟩,⟨(R u1 Z1668 1),(R Z5244 u22 22),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2438 107),Z6790,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,Z7773,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),(R Z4831 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,Z5467,Z1845,Z1845⟩,⟨(R u116 Z2645 116),Z7017,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4092 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R Z4998 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2047,Z5685,Z2047,Z2047⟩,⟨Z2907,(R Z7252 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u1 Z395 1),Z4422,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1449,(R (R Z5138 u38 38) u84 84),Z1449,Z1449⟩,⟨(R u108 Z2279 108),Z6713,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3341,(R Z7589 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z691,(R (R Z4736 u14 14) u76 76),Z691,Z691⟩,⟨Z1714,(R (R Z5264 u22 22) u38 38),Z1714,Z1714⟩,⟨(R u108 Z2485 108),Z6832,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3594⟩,⟨⟨Z922,(R Z4864 u76 76),Z922,Z922⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5536 u38 38),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2709 116),Z7077,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1041,(R (R Z4925 u14 14) u22 22),Z1041,Z1041⟩,⟨Z1954,Z5590,Z1954,Z1954⟩,⟨(R Z2769 u125 125),Z7138,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4196 u22 22),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1232 u72 72),(R Z5036 u14 14),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u57 Z2093 57),(R Z5732 u38 38),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2961 121),(R Z7400 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4504,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u127 Z1586 127),(R (R Z5211 u22 22) u38 38),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u62 Z2351 62),Z6740,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,(R Z7690 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4771 u22 22) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1758,(R Z5299 u22 22),Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6866,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3990 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R Z4959 u14 14),Z1105,Z1105⟩,⟨Z1974,Z5633,Z1974,Z1974⟩,⟨(R u126 Z2818 126),Z7179,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4235 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5065 u22 22) u84 84),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2157 u44 44),Z5766,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7450 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z547,(R Z4540 u38 38),Z547,Z547⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5230 u22 22),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2405,Z6759,Z2405,Z2405⟩,⟨Z3449,(R Z7741 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z779 u14 14),(R Z4807 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u107 Z1796 107),Z5446,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2598 116),Z6939,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4050 u14 14) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R Z4981 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),(R Z5660 u38 38),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2865 127),Z7220,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4346,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,(R Z5112 u84 84),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5858,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7526 u28 28) u82 82),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z635,Z4657,Z635,Z635⟩,⟨(R u1 Z1675 1),(R Z5250 u22 22),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2443 127),(R Z6801 u82 82),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3524,Z7800,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z849 65),(R Z4839 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1850 116),Z5488,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2652,Z7048,Z2652,Z2652⟩,Z3787⟩⟩,⟨⟨⟨Z156,(R Z4103 u14 14),Z156,Z156⟩,⟨Z1187,(R (R Z5004 u14 14) u38 38),Z1187,Z1187⟩,⟨(R Z2052 u38 38),Z5698,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u116 Z2916 116),Z7266,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u1 Z405 1),Z4442,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1485,(R (R Z5143 u38 38) u84 84),Z1485,Z1485⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6718,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3355,(R Z7594 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4741 u14 14) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1734 u38 38),(R Z5270 u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u108 Z2493 108),(R Z6839 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3613⟩,⟨⟨Z932,(R Z4891 u76 76),Z932,Z932⟩,⟨(R Z1894 u38 38),(R Z5540 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7088 u82 82),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1051,(R (R Z4930 u14 14) u22 22),Z1051,Z1051⟩,⟨Z1959,(R Z5598 u38 38),Z1959,Z1959⟩,⟨(R u62 Z2774 62),Z7147,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z247,(R Z4206 u22 22),Z247,Z247⟩,⟨(R u57 Z1248 57),(R Z5043 u14 14),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5736 u38 38),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7412,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4515 u38 38),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u127 Z1594 127),(R Z5216 u22 22),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2380 126),Z6745,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,(R Z7696 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4776 u22 22) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,(R Z5304 u22 22),Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z6875,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3999 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z4964 u14 14),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1981 7),Z5640,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2828,Z7189,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z317 7),(R Z4240 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R (R Z5071 u22 22) u84 84),Z1341,Z1341⟩,⟨(R u108 Z2164 108),Z5777,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 Z3182 62),Z7465,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4548 u38 38),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1649,(R Z5235 u22 22),Z1649,Z1649⟩,⟨Z2429,Z6774,Z2429,Z2429⟩,⟨Z3472,(R Z7748 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z794,(R (R Z4815 u38 38) u76 76),Z794,Z794⟩,⟨Z1814,(R Z5457 u38 38),Z1814,Z1814⟩,⟨Z2632,Z6964,Z2632,Z2632⟩,Z3756⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4070 u14 14),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u71 Z1158 71),(R Z4988 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5666,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2874,Z7240,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z340 7),Z4374,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1392 u123 123),(R Z5119 u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u107 Z2230 107),Z5959,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3321,(R Z7549 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z647,Z4666,Z647,Z647⟩,⟨(R u65 Z1695 65),(R Z5254 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z6811,Z2463,Z2463⟩,⟨Z3547,Z7811,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4849 u38 38) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1855 108),Z5500,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2694 116),Z7063,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3806⟩⟩,⟨⟨⟨Z161,(R Z4116 u14 14),Z161,Z161⟩,⟨Z1201,(R (R Z5009 u14 14) u38 38),Z1201,Z1201⟩,⟨Z2062,(R Z5710 u38 38),Z2062,Z2062⟩,⟨(R Z2928 u128 128),Z7273,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4470 u38 38),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5151 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2310,Z6723,Z2310,Z2310⟩,⟨Z3373,Z7607,Z3373,Z3373⟩⟩,⟨⟨Z705,(R (R Z4748 u14 14) u76 76),Z705,Z705⟩,⟨Z1740,(R Z5274 u22 22),Z1740,Z1740⟩,⟨Z2507,(R Z6843 u28 28),Z2507,Z2507⟩,Z3617⟩,⟨⟨Z943,(R (R Z4908 u14 14) u84 84),Z943,Z943⟩,⟨Z1900,Z5548,Z1900,Z1900⟩,⟨Z2735,(R Z7097 u28 28),Z2735,Z2735⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3915,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1060,(R (R Z4934 u14 14) u22 22),Z1060,Z1060⟩,⟨Z1963,(R Z5603 u38 38),Z1963,Z1963⟩,⟨(R u126 Z2803 126),Z7153,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z290,(R Z4213 u22 22),Z290,Z290⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5052 u14 14),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5741 u38 38),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),Z7418,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,(R Z4526 u38 38),Z514,Z514⟩,⟨Z1600,(R Z5220 u22 22),Z1600,Z1600⟩,⟨(R u126 Z2388 126),(R Z6750 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,Z7709,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4781 u22 22) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,(R Z5310 u22 22),Z1771,Z1771⟩,⟨Z2560,Z6890,Z2560,Z2560⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4010 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z4971 u14 14),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1990 7),Z5648,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2850 u63 63),Z7195,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4248 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R Z5096 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2175 108),Z5819,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 Z3193 62),(R (R Z7491 u28 28) u82 82),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z615,Z4578,Z615,Z615⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5240 u22 22),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6783 u28 28),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3493,(R Z7760 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R Z808 u72 72),(R Z4823 u76 76),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1825,(R Z5461 u38 38),Z1825,Z1825⟩,⟨(R Z2637 u52 52),(R Z6994 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4080 u14 14) u38 38),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R Z4994 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z5681,Z2030,Z2030⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7248 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4394,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1427,(R (R Z5127 u38 38) u84 84),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6151,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3328,Z7581,Z3328,Z3328⟩⟩,⟨⟨Z680,Z4710,Z680,Z680⟩,⟨(R u65 Z1703 65),(R (R Z5260 u22 22) u38 38),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6819 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3575,Z7826,Z3575,Z3575⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z4855 u38 38) u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u116 Z1860 116),Z5528,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2700 116),Z7071,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3826⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4150 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1206 u22 22),(R Z5016 u14 14),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R Z2078 u72 72),(R Z5714 u38 38),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u57 Z2941 57),Z7286,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4476,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z5174 u84 84),Z1553,Z1553⟩,⟨Z2334,Z6728,Z2334,Z2334⟩,⟨Z3380,Z7615,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4755 u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,(R Z5287 u22 22),Z1750,Z1750⟩,⟨(R u57 Z2516 57),Z6849,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3632⟩,⟨⟨(R Z967 u84 84),(R (R Z4913 u14 14) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,Z5564,Z1919,Z1919⟩,⟨Z2748,Z7104,Z2748,Z2748⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28069 ok28069)
