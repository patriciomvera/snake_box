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
private def s32933 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539301) (lf 7453376403172240179226) (lf 155653)) (node (lf 1035927981061849222) (lf 125354795368472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 8855419040162426601526) (lf 120410416455883) (lf 120410416455883)) (node (lf 136354878750920) (lf 6272568599774962565128) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 109960357789828) (lf 123154362794008) (lf 936856480001851428) (lf 109960357789828)) (node (lf 4362477609) (lf 1035953265466703896) (lf 4362477609) (lf 4362477609)) (node (lf 114912858317001) (lf 9150639005135377612858) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194321) (lf 7453367386077380771848) (lf 16175194321) (lf 16175194321))) (node (node (lf 10182981044251920580612) (lf 1026920779659116598) (lf 7453376415266868084784) (lf 10182981044251920580612)) (node (lf 104466155389082) (lf 1035944472997576788) (lf 104466155389082) (lf 104466155389082)) (node (lf 51133398278171) (lf 9150593976835685220424) (lf 51133398278171) (lf 51133398278171)) (node (lf 3547567) (lf 8191029990041315360788) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 126457528508518) (lf 4228112407) (lf 4228112407)) (node (lf 11953868501719538221060) (lf 981901273039798312) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15101304993) (lf 9150639022727563657306) (lf 15101304993) (lf 15101304993)) (node (lf 3359031) (lf 7674566193072293806102) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3441009) (lf 7674593220167616217120) (lf 1204359)) (node (lf 58827831861283) (lf 981884780365135896) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793849485) (lf 7822284280641524072506) (lf 121509793849485) (lf 121509793849485)) (node (lf 1071986469458690218) (lf 6493974564656153624584) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 918820095354028164) (lf 13691486343) (lf 7674638259462424887334) (lf 918820095354028164)) (node (lf 1466419) (lf 837769596718497846) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 1117004870659801152) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091))) (node (node (lf 819742003734659206) (lf 1026922978950807610) (lf 999907981276201030) (lf 819742003734659206)) (node (lf 12953575607) (lf 1117021360918298730) (lf 12953575607) (lf 12953575607)) (node (lf 999919527894007962) (lf 1026940575498928218) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 909808493555646484) (lf 3260687) (lf 3260687))) (node (node (lf 53328528793625) (lf 1008922874092453972) (lf 53328528793625) (lf 53328528793625)) (node (lf 8412670172896167502018) (lf 1117019159478976552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 666607519896076296) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 7305676347593705472022) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 7674728328156437577760) (lf 2483134469)) (node (lf 4094042149) (lf 112163071459352) (lf 4094042149) (lf 4094042149)) (node (lf 5436465227) (lf 9150485882748046737466) (lf 5436465227) (lf 5436465227)) (node (lf 15906676941) (lf 6272640657369000624136) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695903) (lf 136349911933048) (lf 8191246172719034187814) (lf 1695903)) (node (lf 1499191) (lf 1026922980091658298) (lf 1499191) (lf 1499191)) (node (lf 12544308434414017740820) (lf 8855446067257749012544) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716307161204) (lf 7453205258689818394636) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 120407194837147) (lf 1053947875249963072) (lf 8191246189211708604484) (lf 120407194837147)) (node (lf 106115691389105) (lf 112162668757032) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 1117019165116268646) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 882806691967041556) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 1026943869403299936) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 7822284278442500816950) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 936856482484977732) (lf 15906676933) (lf 15906676933)) (node (lf 3195211) (lf 7305793441184017317910) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 116557292929035) (lf 855777391849848868) (lf 1122439)) (node (lf 7449600047) (lf 126457528238104) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 8265123232001670463546) (lf 16040714443) (lf 16040714443)) (node (lf 16040943847) (lf 7453277314084833198088) (lf 16040943847) (lf 16040943847))) (node (node (lf 1812127763) (lf 131950455947304) (lf 7674755355251759988778) (lf 1812127763)) (node (lf 855784546461073558) (lf 954873082634993736) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14967005335) (lf 8043735289215570313288) (lf 14967005335) (lf 14967005335)) (node (lf 16040845503) (lf 7674638245168773726220) (lf 16040845503) (lf 16040845503))) (node (node (lf 121506840682645) (lf 1080973870792310856) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277955) (lf 1053947873035026472) (lf 13356277955) (lf 13356277955)) (node (lf 14967070879) (lf 8855464092651374805076) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 7674755343157132083220) (lf 3326247) (lf 3326247))) (node (node (lf 6778298373) (lf 1080990363735162982) (lf 6778298373) (lf 6778298373)) (node (lf 13490512009) (lf 981896881167351862) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526567) (lf 5903624711100845686792) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 101165404815386) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 747685501624156192) (lf 286731)) (node (lf 22542605918217) (lf 102258474024984) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043708269824413548682) (lf 8634085132875273601078) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076801099) (lf 7231799291609604079624) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 106507) (lf 128651921014808) (lf 936859778536783908) (lf 106507)) (node (lf 7583703057) (lf 1117024657037197336) (lf 7583703057) (lf 7583703057)) (node (lf 123709085556937) (lf 8043681241621995257920) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177905) (lf 7453376393276635529224) (lf 16175177905) (lf 16175177905))) (node (node (lf 10537312389) (lf 1080963975187660854) (lf 7674755358550294872112) (lf 10537312389)) (node (lf 532541) (lf 1008926173768187994) (lf 532541) (lf 532541)) (node (lf 52232909840411) (lf 8634112164368642523208) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 8191048004439824875540) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 128656551796842) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 1080980466318344232) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859683) (lf 9150612004428334268512) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 101165136379926) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3391859) (lf 7305703374689027883040) (lf 1335435)) (node (lf 837765199679471754) (lf 1116992771199516696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724033677) (lf 8486367067296275890234) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 7453205256490795139080) (lf 1941613) (lf 1941613))) (node (node (lf 385041) (lf 119857237516378) (lf 891813892429758502) (lf 385041)) (node (lf 1466531) (lf 954863187030343734) (lf 1466531) (lf 1466531)) (node (lf 1745107) (lf 8486457142587358347328) (lf 1745107) (lf 1745107)) (node (lf 1859795) (lf 675616912335618060) (lf 1859795) (lf 1859795))) (node (node (lf 18143619751945) (lf 1080966174210916410) (lf 999913478834339920) (lf 18143619751945)) (node (lf 12819325103) (lf 900819985864507432) (lf 12819325103) (lf 12819325103)) (node (lf 6510321749) (lf 1117012568046501978) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 828753600833699860) (lf 3195157) (lf 3195157))) (node (node (lf 10625612834976808763408) (lf 1080980467862077524) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412670172896167501956) (lf 7084387493895012302902) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007331) (lf 936830094608564244) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 7305703369191469744150) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 8191246169420499304480) (lf 4630814725)) (node (lf 11068532865973654683660) (lf 1080969471201902616) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 5302214727) (lf 1026932877709574202) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929871) (lf 7453232278088559411208) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731789) (lf 102263909990440) (lf 828759099868315690) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 1116994972639232058) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804037) (lf 9150620994035402981440) (lf 14832804037) (lf 14832804037)) (node (lf 1007723) (lf 909804095509135372) (lf 1007723) (lf 1007723))) (node (node (lf 120409073901723) (lf 112163608911944) (lf 7674755370644922777670) (lf 120409073901723)) (node (lf 106115624272048) (lf 1026922976333217832) (lf 106115624272048) (lf 106115624272048)) (node (lf 1576312652513787934) (lf 8265123246295321624660) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3178785) (lf 7305766418486741418004) (lf 3178785) (lf 3178785))) (node (node (lf 6644097059) (lf 1053965467167572064) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 8633941017687197483062) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 5903588682303826657288) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 7453376400973216923670) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 2684551175) (lf 101166881308708) (lf 1122313)) (node (lf 16040468655) (lf 981901273039798296) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 9150566947541339553850) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 855785093397463048) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 900819985864507399) (lf 882806693846089776) (lf 10134659219)) (node (lf 16711688377) (lf 1035937875927810120) (lf 16711688377) (lf 16711688377)) (node (lf 1745097) (lf 8855392028460266979400) (lf 1745097) (lf 1745097)) (node (lf 15973728446) (lf 7305793435686459179020) (lf 15973728446) (lf 15973728446))) (node (node (lf 990879889489084564) (lf 116561923440647) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624729795) (lf 981894675969933352) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 9150639019429028773972) (lf 1843297) (lf 1843297)) (node (lf 3522857) (lf 8781587009179482718228) (lf 3522857) (lf 3522857))) (node (node (lf 30239724216359) (lf 1080992562758418538) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490495625) (lf 1053954475205410870) (lf 13490495625) (lf 13490495625)) (node (lf 16711999717) (lf 828743704423596040) (lf 16711999717) (lf 16711999717)) (node (lf 3318163) (lf 7453232287984164061210) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 909815090625413152) (lf 548899)) (node (lf 1333088032240467976) (lf 123151745089560) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8634058124478159274122) (lf 9150611981338590085174) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288167125515646877738) (lf 8191029983444245594120) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1155211) (lf 10470121512) (lf 828755801064947750) (lf 1155211)) (node (lf 91882494649641645491159056) (lf 109961632350248) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1008921229322191048) (lf 8855337980866691924032) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958563) (lf 7674755336560062316552) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 112162669387834) (lf 909831590682116158) (lf 1237015)) (node (lf 35738356211743) (lf 1117012564825276506) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584816600607743361050) (lf 981901280690258004) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 7231844334202947633172) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 136353133191288) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 1026943867054456872) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778806307) (lf 9150621013826612281444) (lf 6778806307) (lf 6778806307)) (node (lf 3522875) (lf 6272640665065582018582) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3252619) (lf 891813892027105312) (lf 1597603)) (node (lf 8633913991695749628042) (lf 981886979388424216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886822541) (lf 918844287629197370) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194661) (lf 792708304429416456) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723245044590002182) (lf 125354795688036) (lf 1071957877524906022) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 1080963976596946998) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 8265123235300205346880) (lf 1728707) (lf 1728707)) (node (lf 991349) (lf 7305586270103599759372) (lf 991349) (lf 991349))) (node (node (lf 1269787) (lf 900825487650652224) (lf 7674728344649111994430) (lf 1269787)) (node (lf 7084410014100092207262) (lf 1008906378532012072) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832853149) (lf 1080987069562355808) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 7674593213570546450452) (lf 3227927) (lf 3227927))) (node (node (lf 123705863954589) (lf 1008926172358901850) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027628456416746422278) (lf 8264979114614571089974) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134604257418382426180) (lf 936836691678330912) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211591) (lf 855785094336987158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 765703198936973348) (lf 10000375941)) (node (lf 3288719399) (lf 1008916274136809496) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1117004870257147962) (lf 7449731143) (lf 7449731143)) (node (lf 13503521126143666798638) (lf 7010528434717234380808) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 3288473609) (lf 116557292929064) (lf 909828291207708714) (lf 3288473609)) (node (lf 105015777091735) (lf 981890282352754752) (lf 105015777091735) (lf 105015777091735)) (node (lf 990909030104334484) (lf 954875284611039304) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007709) (lf 7305658327697637818380) (lf 1007709) (lf 1007709))) (node (node (lf 8043618172539944263818) (lf 954873081494143048) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1597507) (lf 1116994970222805032) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 9150566961834990714964) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178789) (lf 7453367392674450538516) (lf 3178789) (lf 3178789))) (node (node (lf 12013887651) (lf 1035953267681312868) (lf 12013887651) (lf 12013887651)) (node (lf 1477224663142137864) (lf 7822320307239519846454) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13208400238163494748198) (lf 6493884492663606050824) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342675) (lf 8191264178321450680342) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40133852274697) (lf 100064618266648) (lf 909823886718533668) (lf 40133852274697)) (node (lf 12819226791) (lf 1053958868151468056) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 8855446063959214129210) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171728) (lf 936849886690279432) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10403111059) (lf 954863182198259719) (lf 999900284157935664) (lf 10403111059)) (node (lf 32439015923739) (lf 116561924030548) (lf 32439015923739) (lf 32439015923739)) (node (lf 2040009) (lf 8486484168583169130568) (lf 2040009) (lf 2040009)) (node (lf 3227907) (lf 7674755338759085572108) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 119860458741850) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 116561923440680) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457348640) (lf 8855446081551400173658) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260715) (lf 7305604289999667413014) (lf 3260715) (lf 3260715))) (node (node (lf 56628540137507) (lf 1117024658312331376) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399305) (lf 8265096208204882935862) (lf 14027399305) (lf 14027399305)) (node (lf 16711999689) (lf 7453151213295266594824) (lf 16711999689) (lf 16711999689)) (node (lf 3473761) (lf 7453250302382673575962) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 828753601639006240) (lf 1204357)) (node (lf 3959808043) (lf 131948911853592) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 9150639002936354357302) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962059) (lf 7453178234893030866952) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 102265051504698) (lf 8781415882289246978086) (lf 1155085)) (node (lf 16107577518) (lf 123155772080168) (lf 16107577518) (lf 16107577518)) (node (lf 1080987069898653896) (lf 1008918479602712640) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 974899) (lf 8781587002582412951560) (lf 974899) (lf 974899))) (node (node (lf 10256524826167014998022) (lf 981886982408585274) (lf 999906881764573252) (lf 10256524826167014998022)) (node (lf 11732417495893935505438) (lf 1117015863360159840) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999920078253867210) (lf 1053958874728317012) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326221) (lf 8191075026037589147668) (lf 3326221) (lf 3326221))) (node (node (lf 14966841503) (lf 981901276328181844) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 1117015860944044072) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181459523) (lf 8855491124144743727206) (lf 7181459523) (lf 7181459523)) (node (lf 3350935) (lf 7453232285785140805654) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1071957877122252832) (lf 1409359877)) (node (lf 4093992997) (lf 1053944574500093976) (lf 4093992997) (lf 4093992997)) (node (lf 8707854109071898132620) (lf 8412616119798322495546) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726117) (lf 891787497707962376) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302663) (lf 128653330538602) (lf 7674728331454972461094) (lf 1302663)) (node (lf 1507506) (lf 112162669559866) (lf 1507506) (lf 1507506)) (node (lf 51132995625029) (lf 9150566950839874437184) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 6272586616372495335436) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404368998033136959498) (lf 954868679756480523) (lf 7674755366246876266558) (lf 10404368998033136959498)) (node (lf 1441187619047702560) (lf 1080963973643681832) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832804045) (lf 1080989268585611364) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 7231916391796985692180) (lf 3424537) (lf 3424537))) (node (node (lf 123156108132508) (lf 1080983766665396314) (lf 123156108132508) (lf 123156108132508)) (node (lf 12027736546106338197510) (lf 8855274924974350483510) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134604257418382180388) (lf 101166881873968) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342663) (lf 936849887629803542) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 9060024331) (lf 891803990382395428) (lf 73735)) (node (lf 4228243499) (lf 116561923440664) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 8486457139288823463994) (lf 14966989007) (lf 14966989007)) (node (lf 16175194347) (lf 8191120055436793167880) (lf 16175194347) (lf 16175194347))) (node (node (lf 5436219409) (lf 123154631229480) (lf 7305793452179133595690) (lf 5436219409)) (node (lf 855785096552530086) (lf 1053947876390813760) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1827015) (lf 1035940077903855688) (lf 1827015) (lf 1827015)) (node (lf 761917) (lf 828759097855049740) (lf 761917) (lf 761917))) (node (node (lf 88521223397517) (lf 1026930675263766600) (lf 88521223397517) (lf 88521223397517)) (node (lf 6644342851) (lf 981890277923356712) (lf 6644342851) (lf 6644342851)) (node (lf 15101321423) (lf 8855446078252865290324) (lf 15101321423) (lf 15101321423)) (node (lf 3211559) (lf 7453376399873705295892) (lf 3211559) (lf 3211559))) (node (node (lf 6778298403) (lf 1117018061242564708) (lf 6778298403) (lf 6778298403)) (node (lf 14027399367) (lf 8633977046484216512566) (lf 14027399367) (lf 14027399367)) (node (lf 16040911047) (lf 7453115184498247565320) (lf 16040911047) (lf 16040911047)) (node (lf 3473749) (lf 7453205266386399789082) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605864921497911300) (lf 109960223064088) (lf 130854232637476) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 1026943867054456856) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 9150611983537613340730) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1657386792527724592) (lf 7305766411889671651336) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1220629) (lf 981884783385329718) (lf 7453367408067613327408) (lf 1220629)) (node (lf 105015911276699) (lf 136353133330552) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950537) (lf 8412724213885960978504) (lf 16711950537) (lf 16711950537)) (node (lf 3350935) (lf 7231799298206673846292) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 125358016593927) (lf 6375612447) (lf 6375612447)) (node (lf 55530236715075) (lf 126457528238120) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101321425) (lf 8855464095949909688410) (lf 15101321425) (lf 15101321425)) (node (lf 3457325) (lf 828750302432985110) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120685952352403462) (lf 105563585773592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 8855392018564662329398) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712081609) (lf 5682272789415183171592) (lf 16712081609) (lf 16712081609)) (node (lf 3391845) (lf 7453340374375221149722) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 7674755346455666966554) (lf 286725)) (node (lf 1035927981531652230) (lf 128653330300952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509478091) (lf 9150566945342316298294) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355549855944) (lf 6493929528659879837704) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 109960357789828) (lf 123154631229464) (lf 909835981346619428) (lf 109960357789828)) (node (lf 3288670225) (lf 1053967664244621336) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573325) (lf 9150666026733141884986) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194289) (lf 7674728314962298044424) (lf 16175194289) (lf 16175194289))) (node (node (lf 1243039678052057092) (lf 1026920779927552054) (lf 7674737344151785357360) (lf 1243039678052057092)) (node (lf 102816283967642) (lf 1053958871507091540) (lf 102816283967642) (lf 102816283967642)) (node (lf 51133398212635) (lf 8634103157169387765832) (lf 51133398212635) (lf 51133398212635)) (node (lf 3383707) (lf 7305604288900155785236) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 126457528238091) (lf 6375596055) (lf 6375596055)) (node (lf 11953940559313576148996) (lf 1008922871206674472) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709890896033) (lf 9150666044325327929434) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408183) (lf 747680004066017302) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3457393) (lf 7453250305681208459296) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 1008906378532012056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 8043645209526441345082) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071986469458493610) (lf 828750301493461000) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112159649513604) (lf 13691486347) (lf 8781442903887011250214) (lf 112159649513604)) (node (lf 3959873587) (lf 864791194482769974) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 8043735284817523802176) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 7305577262904345001996) (lf 811059) (lf 811059))) (node (node (lf 18143619768341) (lf 1035930175722176523) (lf 1071965575314260038) (lf 18143619768341)) (node (lf 12953575599) (lf 1117024659453182064) (lf 12953575599) (lf 12953575599)) (node (lf 1810525) (lf 1035947774753685594) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 936830091722522644) (lf 3293455) (lf 3293455))) (node (node (lf 35736342700049) (lf 1026937272601968724) (lf 35736342700049) (lf 35736342700049)) (node (lf 7822338331541218279556) (lf 1080992560946429992) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 936823497136144392) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 7453250300183650320406) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 8191237162221244547104) (lf 4630618117)) (node (lf 3288637453) (lf 954868679756480536) (lf 3288637453) (lf 3288637453)) (node (lf 5436465223) (lf 954875283671515194) (lf 5436465223) (lf 5436465223)) (node (lf 1080994218402152652) (lf 828753600028393480) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1695919) (lf 136349911965816) (lf 7674755353052736733222) (lf 1695919)) (node (lf 30239992635415) (lf 1035930179346415674) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509764628) (lf 9150593972437638709312) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716307161204) (lf 7674566187574735667212) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 102814874558611) (lf 1080969473014235200) (lf 7674755369545411149892) (lf 102814874558611)) (node (lf 106115691389089) (lf 954865381221548072) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690034767) (lf 1080992567120494698) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 891813891221798932) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 1026943867054456843) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 8265006136212335362102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129757741859012) (lf 936856482887630916) (lf 129757741859012) (lf 129757741859012)) (node (lf 3244363) (lf 7453367393773962166294) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 119855827861515) (lf 882798990016725028) (lf 1237127)) (node (lf 11879702699) (lf 128656551526424) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 8412697184591615311930) (lf 14966972615) (lf 14966972615)) (node (lf 16040943823) (lf 7674638242969750470664) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422740499) (lf 136348502523944) (lf 8191264189316566958122) (lf 3422740499)) (node (lf 12953526455) (lf 981894680399265864) (lf 12953526455) (lf 12953526455)) (node (lf 14966907031) (lf 8265096218100487585864) (lf 14966907031) (lf 14966907031)) (node (lf 1949918) (lf 891813890684928012) (lf 1949918) (lf 1949918))) (node (node (lf 121506840682637) (lf 1080973871060746312) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 1080969471201902632) (lf 13624713411) (lf 13624713411)) (node (lf 14967070927) (lf 9150611997831264501844) (lf 14967070927) (lf 14967070927)) (node (lf 3408169) (lf 8191264177221939052564) (lf 3408169) (lf 3408169))) (node (node (lf 10773348921001831055364) (lf 1117019160485757030) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399365) (lf 1008918478931623990) (lf 14027399365) (lf 14027399365)) (node (lf 127008828350631) (lf 666607514057605128) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 909811792090529818) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 792721498568949792) (lf 548875)) (node (lf 26940786663433) (lf 105557411561496) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 8855446061760190873654) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076604459) (lf 7305586267904576503816) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 131950455947288) (lf 999910174259494948) (lf 221195)) (node (lf 62126769446953) (lf 100066027552808) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178579145) (lf 8265042170506912530496) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 7674737322161552801800) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295474325) (lf 1080963975456096310) (lf 8191264192615101841456) (lf 14295474325)) (node (lf 1564735) (lf 1035947771532460122) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 8855491107652069310536) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 720657306655916052) (lf 3260681) (lf 3260681))) (node (node (lf 12819112095) (lf 131955086647408) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 1117009263874179112) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 8855491120846208843872) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 891795194289356822) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3424627) (lf 7453277327278972731424) (lf 1597579)) (node (lf 1053937981793255562) (lf 864793387331960856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510062301325) (lf 8633941019886220738618) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194667) (lf 7674566185375712411656) (lf 7584194667) (lf 7584194667))) (node (node (lf 647185) (lf 119857237549146) (lf 909828290939273254) (lf 647185)) (node (lf 1466515) (lf 981884784794615862) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 8634031095177303195712) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 6272568601973985820684) (lf 1859763) (lf 1859763))) (node (node (lf 1261025489527685140) (lf 1080966174479351866) (lf 1071971072872398928) (lf 1261025489527685140)) (node (lf 12819325087) (lf 112162400288808) (lf 12819325087) (lf 12819325087)) (node (lf 15101305051) (lf 1026943874033811552) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 7231871355800711905300) (lf 3227925) (lf 3227925))) (node (node (lf 10625756950164884619280) (lf 1080980468130512980) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 43435608825923) (lf 7379535399074901999670) (lf 43435608825923) (lf 43435608825923)) (node (lf 15772442819) (lf 101165137092630) (lf 15772442819) (lf 15772442819)) (node (lf 3195205) (lf 7453277321781414592534) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 7674755349754201849888) (lf 9463472261)) (node (lf 11068532865974057336844) (lf 1116998268757737496) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 6375989323) (lf 1035940076964331578) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929839) (lf 7674593206973476683784) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473613) (lf 105562444922920) (lf 7453277332776530870314) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 900825489059938368) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803989) (lf 8855491103254022799424) (lf 14832803989) (lf 14832803989)) (node (lf 1007707) (lf 936825693676011532) (lf 1007707) (lf 1007707))) (node (node (lf 120409073868947) (lf 112163608395787) (lf 8191264204709729747014) (lf 120409073868947)) (node (lf 106115624272032) (lf 1035930175722176552) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101321435) (lf 8412697198885266473044) (lf 15101321435) (lf 15101321435)) (node (lf 3211553) (lf 7453340371076686266388) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 1080987064931844192) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 8855301946572114755638) (lf 44535120453641) (lf 44535120453641)) (node (lf 65427854647335) (lf 630578717038575624) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211601) (lf 7674737329858134196246) (lf 3211601) (lf 3211601)))) (node (node (node (lf 22541666164741) (lf 9060024344) (lf 855780690384781348) (lf 22541666164741)) (node (lf 11745452199) (lf 1008922871206674456) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 8412724206189379584058) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 882806691161735176) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 900819990092513334) (lf 891813893100847152) (lf 10403094675)) (node (lf 136352328261814) (lf 1053952274437324872) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040021) (lf 9150539933640156676168) (lf 2040021) (lf 2040021)) (node (lf 15973728446) (lf 7674728317161321299980) (lf 15973728446) (lf 15973728446))) (node (node (lf 990879889489084556) (lf 116561923858516) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161600707) (lf 1008916274136809512) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 9150666041026793046100) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 6272586621870053474326) (lf 3162411) (lf 3162411))) (node (node (lf 56628003282983) (lf 1117021359509012586) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490495625) (lf 1080976072969682998) (lf 13490495625) (lf 13490495625)) (node (lf 15504023753) (lf 7010429355525432049672) (lf 15504023753) (lf 15504023753)) (node (lf 3342687) (lf 6494019610548032061466) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 936836688792289312) (lf 77978150488493595035746308)) (node (lf 1333091880732508168) (lf 125351036780568) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 114912724082885) (lf 8634112154473037873206) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407546245323) (lf 6272586614173472079880) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1269899) (lf 100066028216374) (lf 7010528451209908797478) (lf 1269899)) (node (lf 132504104607919) (lf 13691486248) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080978823360118984) (lf 9150485886046581620800) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1007735) (lf 8191264170624869285896) (lf 1007735) (lf 1007735))) (node (node (lf 30238247673875) (lf 112162669420602) (lf 936853188446388286) (lf 30238247673875)) (node (lf 34638576148527) (lf 1026943870812586080) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066955) (lf 1008922878454530132) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 7305631310497920057364) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 981901273039798279) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342661) (lf 1035951066443415592) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181492323) (lf 8855491123045232099428) (lf 7181492323) (lf 7181492323)) (node (lf 3211583) (lf 828753600967917590) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 909828290536620064) (lf 7158066364012550996100)) (node (lf 3288686629) (lf 1008908577555300376) (lf 3288686629) (lf 3288686629)) (node (lf 8707854109071898132676) (lf 7822320309438543102010) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 925805) (lf 101164196855816) (lf 925805) (lf 925805))) (node (node (lf 1302667) (lf 126454307283046) (lf 7305766428382346068006) (lf 1302667)) (node (lf 12550824099) (lf 1116992773615976502) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 8412697187890150195264) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 7453160222693544607756) (lf 958565) (lf 958565))) (node (node (lf 50031738740763) (lf 112163072041024) (lf 8191237178713918963774) (lf 50031738740763)) (node (lf 1581121) (lf 1026920777309929512) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1117015866581385312) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 8191102047635353419796) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454623) (lf 1008926172627337306) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 8412553067204515938358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604257418382426148) (lf 792724801734443046) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227975) (lf 882806692101259286) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 792724797103849508) (lf 13221601413)) (node (lf 4228259887) (lf 1035937872303685656) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 8043735281518988918842) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143398363182) (lf 7231889363602151653384) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957257) (lf 116557561364520) (lf 936849888971980842) (lf 5435957257)) (node (lf 101717107859607) (lf 1008911880117026880) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 981896882375311432) (lf 1827027) (lf 1827027)) (node (lf 1007677) (lf 7453232280287582666764) (lf 1007677) (lf 1007677))) (node (node (lf 8043618171440365453450) (lf 981894678989979720) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294659) (lf 900825483422728232) (lf 4765294659) (lf 4765294659)) (node (lf 15101321423) (lf 8412724220483030745172) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 7674728321559367811092) (lf 3195173) (lf 3195173))) (node (node (lf 15235113123) (lf 1035953265466703883) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614661) (lf 8043681236124437119030) (lf 114912455614661) (lf 114912455614661)) (node (lf 13208400242012120989734) (lf 7010393326728413020168) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375445) (lf 8781559988681230073878) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40134926082057) (lf 102263641554968) (lf 936845484885409828) (lf 40134926082057)) (node (lf 16040452263) (lf 1117009263874179096) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 9150593969139103825978) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792662171696) (lf 999900281473581064) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12013723795) (lf 954863185621057590) (lf 7305766433879904206896) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 123158993797216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101239497) (lf 8634058121173113978952) (lf 15101239497) (lf 15101239497)) (node (lf 3252619) (lf 8191264172823892541452) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 119860458774618) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 119860458373160) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457250336) (lf 9150593986731289870426) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 7453178242589612261398) (lf 3309867) (lf 3309867))) (node (node (lf 88858040197222780681601030) (lf 10469310488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646729) (lf 8412670160794827784246) (lf 1646729) (lf 1646729)) (node (lf 16712081637) (lf 7674512142180183867400) (lf 16712081637) (lf 16712081637)) (node (lf 3490145) (lf 7453277323980437848090) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 7231871362397781671968) (lf 1335429)) (node (lf 3959775267) (lf 136347495235608) (lf 3959775267) (lf 3959775267)) (node (lf 121509793849541) (lf 9150666024534118629430) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411962027) (lf 7674539163777948139528) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1206973497100812292) (lf 105563586355264) (lf 828759099599880230) (lf 1206973497100812292)) (node (lf 131954281685166) (lf 128653330300968) (lf 131954281685166) (lf 131954281685166)) (node (lf 1728595) (lf 1026932878112227392) (lf 1728595) (lf 1728595)) (node (lf 1007715) (lf 5903624713299868942348) (lf 1007715) (lf 1007715))) (node (node (lf 10256632915856673923078) (lf 981886982677020730) (lf 1071964475802632260) (lf 10256632915856673923078)) (node (lf 11732417495893667069982) (lf 1117018062383415396) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999920078253867162) (lf 1080980472492589140) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162383) (lf 747678904554389524) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104918) (lf 1008922871206674439) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 1053967664244621352) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181459491) (lf 9150639029324633423974) (lf 7181459491) (lf 7181459491)) (node (lf 3375425) (lf 7674593214670058078230) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 7305766425083811184672) (lf 2483101701)) (node (lf 2885984269) (lf 1080966172666970136) (lf 2885984269) (lf 2885984269)) (node (lf 8707854107422429315212) (lf 8486403096093294919738) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 909801896485879816) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433735) (lf 128653330571370) (lf 8191237165519779430438) (lf 1433735)) (node (lf 12349489300) (lf 954865386053599290) (lf 12349489300) (lf 12349489300)) (node (lf 46734814781461) (lf 8412724209487914467392) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 6493947545257412608012) (lf 7986798647) (lf 7986798647))) (node (node (lf 10404369013426501148682) (lf 981890280943468608) (lf 8191264200311683235902) (lf 10404369013426501148682)) (node (lf 11806208975238779502624) (lf 1116992771199516712) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 14832803997) (lf 1117018065604640868) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 7305703368091958116372) (lf 3490073) (lf 3490073))) (node (node (lf 1008911880453079196) (lf 1117012563415990362) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512067) (lf 9150422830154240180278) (lf 13490512067) (lf 13490512067)) (node (lf 15906676963) (lf 101166881923120) (lf 15906676963) (lf 15906676963)) (node (lf 3457353) (lf 1071957876451164182) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 100064618266635) (lf 909818389160312868) (lf 188423)) (node (lf 7449468971) (lf 119860458373144) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 8634031091878768312378) (lf 16040730831) (lf 16040730831)) (node (lf 16175194343) (lf 828759097586614280) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 125353386082344) (lf 7453367404769078444074) (lf 1204243)) (node (lf 855785096552530070) (lf 1080969474155085888) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1826967) (lf 1053954476413370440) (lf 1826967) (lf 1826967)) (node (lf 14020074998952721350716) (lf 7010555458514021908492) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 86322065875085) (lf 1026930675532202056) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1008911876090232872) (lf 5033746499) (lf 5033746499)) (node (lf 15101321375) (lf 9150593983432754987092) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 7674737328758622568468) (lf 3227943) (lf 3227943))) (node (node (lf 2751766533) (lf 1053968763756265483) (lf 2751766533) (lf 2751766533)) (node (lf 14027399367) (lf 8855337975369133785142) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 7674476113383164837896) (lf 16040911015) (lf 16040911015)) (node (lf 3490133) (lf 7674566195271317061658) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605869319544422404) (lf 13691314200) (lf 909831583300042788) (lf 79791760605869319544422404)) (node (lf 35737416622121) (lf 1053965465221333016) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396716465226540187664) (lf 8855473085556978401338) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194349) (lf 7453340364479616499720) (lf 16175194349) (lf 16175194349))) (node (node (lf 46730922074131) (lf 981884783653765174) (lf 7674728336952530599984) (lf 46730922074131)) (node (lf 105015911211163) (lf 981901277469032532) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354475966664) (lf 8486511190180933402696) (lf 136354475966664) (lf 136354475966664)) (node (lf 3449251) (lf 7305586274501646270484) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 125358016880740) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 128656551526440) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321377) (lf 9150612001129799385178) (lf 15101321377) (lf 15101321377)) (node (lf 3522861) (lf 7231844335302459260950) (lf 3522861) (lf 3522861))) (node (node (lf 127005875298467) (lf 109961632350232) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328513094792527882) (lf 9150539923744552026166) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117024664420122824) (lf 5903633718300100444168) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3424613) (lf 7305793443383040573466) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 8191264180520473935898) (lf 548869)) (node (lf 8486322024707295297670) (lf 131951865233432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 8412724203990356328502) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355549839560) (lf 828744803935240200) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 13422895238) (lf 125353386082328) (lf 936857579513495588) (lf 13422895238)) (node (lf 7583703081) (lf 1080992560946429976) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573321) (lf 918844288031850560) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 8191237149027105013768) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537312403) (lf 1053942377423388726) (lf 8191246178216592326704) (lf 10537312403)) (node (lf 4362575931) (lf 1080980469271363668) (lf 4362575931) (lf 4362575931)) (node (lf 52232909905995) (lf 8855464086054305038408) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 7453178241490100633620) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 128656551764074) (lf 6375858207) (lf 6375858207)) (node (lf 11953940565910847266820) (lf 1026937269984591912) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15101206689) (lf 8634103170363527299168) (lf 15101206689) (lf 15101206689)) (node (lf 3424567) (lf 765694402843934742) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3482023) (lf 828759099197227040) (lf 1597575)) (node (lf 102816082649251) (lf 1026920777309929496) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301381) (lf 8265006138411358617658) (lf 121510062301381) (lf 121510062301381)) (node (lf 1062978719843958954) (lf 7231844327605877866504) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 139275) (lf 116558702633044) (lf 855785095410728998) (lf 139275)) (node (lf 1499315) (lf 900819991501799478) (lf 1499315) (lf 1499315)) (node (lf 6107586579) (lf 8265096213702441074752) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987))) (node (node (lf 13745439023113) (lf 1035930178205564986) (lf 936859785516154954) (lf 13745439023113)) (node (lf 12953575583) (lf 837769590141796392) (lf 12953575583) (lf 12953575583)) (node (lf 6510321755) (lf 1053962173263200346) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 999880487445233684) (lf 3326223) (lf 3326223))) (node (node (lf 53328528744465) (lf 1035944471588290644) (lf 53328528744465) (lf 53328528744465)) (node (lf 8412634141899923931268) (lf 1117021358502264872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772475619) (lf 936823497538797576) (lf 15772475619) (lf 15772475619)) (node (lf 3522881) (lf 828759098526138390) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 7453376406470775062560) (lf 2483200005)) (node (lf 11068532865974057386020) (lf 1035933474257109016) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 6376005711) (lf 981896881435787322) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354269830) (lf 100064618266664) (lf 8191264187117543702566) (lf 927837191354269830)) (node (lf 34638307581975) (lf 1053944577855930426) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916741) (lf 8634103152771341254720) (lf 14295916741) (lf 14295916741)) (node (lf 25233924212) (lf 101164465291276) (lf 25233924212) (lf 25233924212))) (node (node (lf 120407060603027) (lf 1116998269764829248) (lf 8191291225207982391364) (lf 120407060603027)) (node (lf 106115691323553) (lf 981886979388424232) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034719) (lf 1117021364139524202) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293467) (lf 909828289731313684) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 1026943869671735392) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 8412580088802280210486) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (node (lf 3293515) (lf 7674728322658879438870) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 123154362793995) (lf 909820588183601188) (lf 1368199)) (node (lf 11879702695) (lf 131955086458904) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 8634058113476532584506) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 8191147077034557440008) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570224147) (lf 136348770959400) (lf 8781559999676346351658) (lf 5570224147)) (node (lf 16711622839) (lf 1008916278163537992) (lf 16711622839) (lf 16711622839)) (node (lf 122059885166742) (lf 8412670170690432434248) (lf 122059885166742) (lf 122059885166742)) (node (lf 1949886) (lf 909828289194442764) (lf 1949886) (lf 1949886))) (node (node (lf 121506572181645) (lf 1117002667811340360) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 1116998268757737512) (lf 14161584323) (lf 14161584323)) (node (lf 1827023) (lf 8855473099850629562452) (lf 1827023) (lf 1827023)) (node (lf 3424553) (lf 8781559987581718446100) (lf 3424553) (lf 3424553))) (node (node (lf 1368103) (lf 1117019160754192486) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 1026932877441138742) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071983720075411622) (lf 6124985639985762959368) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490139) (lf 6272640667264605274138) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 882793492458536992) (lf 286739)) (node (lf 26940786647049) (lf 109955994943512) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058124478226456714) (lf 8486529194683838267446) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288176133265261609034) (lf 7453160220494521352200) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 352267) (lf 136348502523928) (lf 999913472794427428) (lf 352267)) (node (lf 62125695639569) (lf 102265050841128) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353741) (lf 8412616123096857378880) (lf 132506252353741) (lf 132506252353741)) (node (lf 16174948529) (lf 8191246156226359771144) (lf 16174948529) (lf 16174948529))) (node (node (lf 14295408773) (lf 1116992772206690358) (lf 8781560002974881234992) (lf 14295408773)) (node (lf 35738356244535) (lf 1053962170041974874) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357961290) (lf 9150639012831959007304) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 6493974571253223391252) (lf 3293449) (lf 3293449))) (node (node (lf 14966595743) (lf 131955086458891) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 1008926169741606952) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 9150639026026098540640) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 909809593067274262) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3473779) (lf 855785095008075808) (lf 1335443)) (node (lf 1053944579064422538) (lf 900822184887795736) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 130306155323533) (lf 8855301948771138011194) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742821) (lf 8191075019440519381000) (lf 7315742821) (lf 7315742821))) (node (node (lf 647179) (lf 123155772399712) (lf 936849888703545382) (lf 647179)) (node (lf 12550856883) (lf 1008906382558887990) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 8855392024062220468288) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 6493929530858903093260) (lf 1728691) (lf 1728691))) (node (node (lf 1261025489527685128) (lf 1116994971229945914) (lf 7305793463174249873470) (lf 1261025489527685128)) (node (lf 12819292335) (lf 954863182198259752) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 1035951073288568928) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 7305658332095684329492) (lf 3162391) (lf 3162391))) (node (node (lf 87046201075363972919787536) (lf 1117009264881107028) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56629748359235) (lf 918836590779252790) (lf 56629748359235) (lf 56629748359235)) (node (lf 8634112179769926238370) (lf 765696606900404250) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342661) (lf 7674638250666331865110) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 8191264183819008819232) (lf 10000343173)) (node (lf 1433647) (lf 112163608395800) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1053954475473846330) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897103) (lf 6494019600652427411464) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5435957261) (lf 109960223064104) (lf 8781442906086034505770) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 112163072213056) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295802005) (lf 9150639008433912496192) (lf 14295802005) (lf 14295802005)) (node (lf 1007675) (lf 6272640659568023879692) (lf 1007675) (lf 1007675))) (node (node (lf 6862900449933387776138) (lf 112163608944712) (lf 8191291226307494019142) (lf 6862900449933387776138)) (node (lf 106115624206496) (lf 1053944574500093992) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025195727) (lf 8634058127770183745620) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 7674701299961603538964) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 1117015861950873696) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 9150449851752004452406) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012121219142) (lf 6124949611188743929864) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 8191246163922941165590) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40133852209157) (lf 2684551179) (lf 882802288551657508) (lf 40133852209157)) (node (lf 12819226795) (lf 1026937269984591896) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434569) (lf 8486511182484352008250) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 891813890416492552) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 112162400952374) (lf 909828291610361904) (lf 12013707411)) (node (lf 1531963) (lf 1080973872201597000) (lf 1531963) (lf 1531963)) (node (lf 1843401) (lf 8265123239698251857992) (lf 1843401) (lf 1843401)) (node (lf 3162371) (lf 7453376395475658784780) (lf 3162371) (lf 3162371))) (node (node (lf 990878240020267148) (lf 116561923440651) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235342531) (lf 1053952271081603112) (lf 15235342531) (lf 15235342531)) (node (lf 53332555735073) (lf 8412724223781565628506) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195179) (lf 828747003898052630) (lf 3195179) (lf 3195179))) (node (node (lf 56628540153895) (lf 1117021359777448042) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712329) (lf 1117004869988712502) (lf 1712329) (lf 1712329)) (node (lf 16712081639) (lf 7231790284410349322248) (lf 16712081639) (lf 16712081639)) (node (lf 3408225) (lf 828755800259641370) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 6272640670563140157472) (lf 1106053)) (node (lf 1333091880732491784) (lf 126450682626072) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121510062301387) (lf 8855473083357955145782) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407546245291) (lf 7231817306008113594376) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1400971) (lf 100066028249142) (lf 7453250308979743342630) (lf 1400971)) (node (lf 12886352046) (lf 116558702215208) (lf 12886352046) (lf 12886352046)) (node (lf 1080987069898670284) (lf 954875284074168384) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974947) (lf 8781559980984648679432) (lf 974947) (lf 974947))) (node (node (lf 30238650343447) (lf 954865384644313146) (lf 891820490707484740) (lf 30238650343447)) (node (lf 34638576148511) (lf 1053965468576858208) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066907) (lf 1026937276964044884) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7453205263087864905748) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 981901276059746388) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 1053965465221333032) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913024067) (lf 9150639028225121796196) (lf 6913024067) (lf 6913024067)) (node (lf 3277119) (lf 7231871356900223533078) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1089541) (lf 3408249) (lf 936849888300892192) (lf 1089541)) (node (lf 4094042155) (lf 1026922976333217816) (lf 4094042155) (lf 4094042155)) (node (lf 8117504253868195217548) (lf 8043681238323460374586) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893029) (lf 855758700152127496) (lf 893029) (lf 893029))) (node (node (lf 1433739) (lf 126454307012619) (lf 7453340380972290916390) (lf 1433739)) (node (lf 12550824083) (lf 864793393506025530) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 8634058116775067467840) (lf 14698569875) (lf 14698569875)) (node (lf 958549) (lf 7674521151578461880332) (lf 958549) (lf 958549))) (node (node (lf 50031738707987) (lf 954868679756480519) (lf 7453376422963449479230) (lf 50031738707987)) (node (lf 35738356162593) (lf 1035927976698888232) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305037) (lf 1035953272311824484) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 7231889370199221420052) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454621) (lf 1053962168901124186) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736542807803314182) (lf 8486340043499488362550) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134604253569890156580) (lf 882796794684669990) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260743) (lf 891813891356016662) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 9059893259) (lf 101166210138148) (lf 13221666949)) (node (lf 7449485359) (lf 1053952271081603096) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 8265096210403906191418) (lf 14027448523) (lf 14027448523)) (node (lf 13503516619794991923246) (lf 7305676339897124077576) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288604689) (lf 119855827861544) (lf 999900283755282474) (lf 3288604689)) (node (lf 105015642841255) (lf 1026926278626541632) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728711) (lf 1008918480139583560) (lf 1728711) (lf 1728711)) (node (lf 893021) (lf 7674593209172499939340) (lf 893021) (lf 893021))) (node (node (lf 8043618172539877081226) (lf 981894679258415176) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 112163071459368) (lf 5033730115) (lf 5033730115)) (node (lf 1843423) (lf 8486511196778003169364) (lf 1843423) (lf 1843423)) (node (lf 3227941) (lf 8191237155624174780436) (lf 3227941) (lf 3227941))) (node (node (lf 1017911383730471075) (lf 1080989263955099748) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 13490512069) (lf 8265042165009354391606) (lf 13490512069) (lf 13490512069)) (node (lf 16040911075) (lf 7231754255613330292744) (lf 16040911075) (lf 16040911075)) (node (lf 3391829) (lf 8191291199919214952470) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79790579942186610048679940) (lf 102263909990424) (lf 108863999754276) (lf 79790579942186610048679940)) (node (lf 16040583343) (lf 1026940568519524376) (lf 16040583343) (lf 16040583343)) (node (lf 62127843385361) (lf 8634103149472806371386) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510795824) (lf 1071957875511640072) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013756563) (lf 954863182198259723) (lf 7453340386469849055280) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 128656551936106) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950549) (lf 8855419050058031251528) (lf 16711950549) (lf 16711950549)) (node (lf 3318163) (lf 6493929535256949604372) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 123158993625184) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 123158993305640) (lf 1613893) (lf 1613893)) (node (lf 1585320401323032608) (lf 8486529214475047567450) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3375405) (lf 7674539171474529533974) (lf 3375405) (lf 3375405))) (node (node (lf 88859811084653856798556166) (lf 100066027552792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 8486457137089800208438) (lf 1663051) (lf 1663051)) (node (lf 16175112393) (lf 8191020976244990836744) (lf 16175112393) (lf 16175112393)) (node (lf 3514795) (lf 909828290133966874) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 7305658338692754096160) (lf 1597573)) (node (lf 7181131819) (lf 900819985864507416) (lf 7181131819) (lf 7181131819)) (node (lf 130305886871749) (lf 7379562422871689527354) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411765419) (lf 720650709586149384) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112710479093893) (lf 109961632866376) (lf 7305703377987562766374) (lf 112710479093893)) (node (lf 131954281685166) (lf 131951865233448) (lf 131954281685166) (lf 131954281685166)) (node (lf 6107603027) (lf 1053954475876499520) (lf 6107603027) (lf 6107603027)) (node (lf 1007699) (lf 6124985642184786214924) (lf 1007699) (lf 1007699))) (node (node (lf 10256632915856606773254) (lf 1008908580172857402) (lf 909835988728627270) (lf 10256632915856606773254)) (node (lf 11732412989545260630046) (lf 1117019161895043174) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253801626) (lf 1117009269511618644) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211535) (lf 792714901499183124) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 1008922873824018516) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 1117018059967332392) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 9150666053121420951658) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 8191102048734865047574) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 7453340377673756033056) (lf 4630585349)) (node (lf 4093992973) (lf 1116994970222805016) (lf 4093992973) (lf 4093992973)) (node (lf 8707854109071898083468) (lf 8633977048683239768122) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177957) (lf 936823494652755976) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695879) (lf 131951865421936) (lf 7453376409769309945894) (lf 1695879)) (node (lf 1458324) (lf 981886983817871418) (lf 1458324) (lf 1458324)) (node (lf 12544308438262509879364) (lf 8486511185782886891584) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 828747003226963980) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 1008911878707740736) (lf 8781560010671462629438) (lf 85232590957989897410068490)) (node (lf 1441187619047604256) (lf 864793387331960872) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832738461) (lf 1053968770332967014) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 7453277320681902964756) (lf 3162395) (lf 3162395))) (node (node (lf 123158188531870) (lf 1117012563684425818) (lf 123158188531870) (lf 123158188531870)) (node (lf 15503794375) (lf 7379562420672666271798) (lf 15503794375) (lf 15503794375)) (node (lf 15369789637) (lf 909831586185822270) (lf 15369789637) (lf 15369789637)) (node (lf 3490121) (lf 7305766419586253045782) (lf 3490121) (lf 3490121)))) (node (node (node (lf 319495) (lf 102263909990407) (lf 936839987327189028) (lf 319495)) (node (lf 4228243495) (lf 123158993305624) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 8855392020763685584954) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 7231916385199915925512) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 126452897726504) (lf 7453376411968333201450) (lf 1543675923)) (node (lf 828762948696850582) (lf 1116998271174115392) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1630359) (lf 1080976074177642568) (lf 1630359) (lf 1630359)) (node (lf 1941725) (lf 7305703363693911605260) (lf 1941725) (lf 1941725))) (node (node (lf 121506572230805) (lf 1035937874518523976) (lf 121506572230805) (lf 121506572230805)) (node (lf 5570617411) (lf 1026926274868150312) (lf 5570617411) (lf 5570617411)) (node (lf 14967070927) (lf 8486529211176512684116) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 8191246162823429537812) (lf 3260711) (lf 3260711))) (node (node (lf 6778331173) (lf 1080990363466727526) (lf 6778331173) (lf 6778331173)) (node (lf 114912455614601) (lf 9150485880549023481910) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 8190984947447971807240) (lf 15503777959) (lf 15503777959)) (node (lf 3359067) (lf 765696601867190298) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605869320014209030) (lf 116557292929048) (lf 891820483057057828) (lf 79791760605869320014209030)) (node (lf 62125695688745) (lf 1080987063388209176) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396716473473078771728) (lf 9150620990736868098106) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192107217) (lf 7674701293364533772296) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46730922074117) (lf 1008906381149601846) (lf 8191237171017337569328) (lf 46730922074117)) (node (lf 104466155454634) (lf 1008922875233304660) (lf 104466155454634) (lf 104466155454634)) (node (lf 1794139) (lf 8634085142770878251080) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 7453160227091591118868) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 125358016593931) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 131955086458920) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025113761) (lf 8855473103149164445786) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 7305631311597431685142) (lf 3211569) (lf 3211569))) (node (node (lf 819750800901554310) (lf 116558702215192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328519692063694858) (lf 8265123229802647207990) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136355549855972) (lf 675614713312362504) (lf 136355549855972) (lf 136355549855972)) (node (lf 3457381) (lf 7453367395972985421850) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548871) (lf 3424615) (lf 8781559990880253329434) (lf 548871)) (node (lf 26940786663461) (lf 100059182333976) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 8486511180285328752694) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 7010438362724686807048) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 126452897726488) (lf 999907975236206628) (lf 1138699)) (node (lf 7583834161) (lf 1117021358502264856) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353743) (lf 7822320312737077985344) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177937) (lf 8781532959386884407304) (lf 16175177937) (lf 16175177937))) (node (node (lf 14295408787) (lf 1053942377691824182) (lf 8781541988576371720240) (lf 14295408787)) (node (lf 499771) (lf 1117009266290393172) (lf 499771) (lf 499771)) (node (lf 52232909905947) (lf 9150611991234194735176) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 7674539170375017906196) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 128656551526411) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 1053958868151468072) (lf 117111478853827) (lf 117111478853827)) (node (lf 1013431976714698912) (lf 8855464099248444571744) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522871) (lf 792716001010810902) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3359091) (lf 7231916398394055458848) (lf 1204363)) (node (lf 129205167022243) (lf 1053942375476805656) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323589) (lf 8412580091001303466042) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071985919098699946) (lf 7305631303900850290696) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253969) (lf 116558702665812) (lf 882806693175001126) (lf 253969)) (node (lf 1532083) (lf 112162401124406) (lf 1532083) (lf 1532083)) (node (lf 12470404363979179180050) (lf 8412670166292385923136) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 111830139851395718072385586) (lf 7674512144379207122956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143619768329) (lf 1053944576715079738) (lf 999910180299456586) (lf 18143619768329)) (node (lf 12819325111) (lf 864791188308672552) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 1080983771027472474) (lf 6241869909) (lf 6241869909)) (node (lf 3178773) (lf 6494001592850987663380) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293657) (lf 1053958870366240852) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670170696942895236) (lf 1117024657037197352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 936830094205911060) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 7231916392896497319958) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 7674737335355692335136) (lf 4630683653)) (node (lf 11068532865974057385996) (lf 1053947873035026456) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 7449747535) (lf 1008918479200059450) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 7305658325498614562824) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 100064886702120) (lf 8191291208715307974694) (lf 1140957193)) (node (lf 65424633159703) (lf 1080966175620202554) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916693) (lf 9150611986836148224064) (lf 14295916693) (lf 14295916693)) (node (lf 2039993) (lf 855760899175383052) (lf 2039993) (lf 2039993))) (node (node (lf 120409073885339) (lf 112163608395783) (lf 8781587035567761784900) (lf 120409073885339)) (node (lf 106115288670369) (lf 1008908577555300392) (lf 106115288670369) (lf 106115288670369)) (node (lf 12913153249393756454942) (lf 1117024662674407536) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 936849887495585812) (lf 3326235) (lf 3326235))) (node (node (lf 2886000675) (lf 1035951068658057312) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 8486367065097252634678) (lf 44535120453701) (lf 44535120453701)) (node (lf 56631493189671) (lf 5534653800828964536328) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342667) (lf 8191237156723686408214) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 10470088728) (lf 1071950177184858148) (lf 1630343)) (node (lf 12819243183) (lf 136353133035544) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 8855419042361449857082) (lf 16040845519) (lf 16040845519)) (node (lf 16040911055) (lf 8781442887394336833544) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 837769595577647158) (lf 855785096081817648) (lf 5570256915)) (node (lf 136902151184567) (lf 1026930676673052744) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843413) (lf 8634031099575349706824) (lf 1843413) (lf 1843413)) (node (lf 1818814) (lf 7453340366678639755276) (lf 1818814) (lf 1818814))) (node (node (lf 720662262378037388) (lf 1117002668079775816) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 112163608395816) (lf 15235326147) (lf 15235326147)) (node (lf 1826975) (lf 8855491114249139077204) (lf 1826975) (lf 1826975)) (node (lf 3457321) (lf 8191291198819703324692) (lf 3457321) (lf 3457321))) (node (node (lf 30239321546787) (lf 1080992562489983082) (lf 30239321546787) (lf 30239321546787)) (node (lf 1646789) (lf 1035940076695896118) (lf 1646789) (lf 1646789)) (node (lf 16175128805) (lf 6493920521460625080328) (lf 16175128805) (lf 16175128805)) (node (lf 3277151) (lf 828753601236353050) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 891800691847495712) (lf 548883)) (node (lf 1333091880732508196) (lf 13690535960) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8634058123378647646346) (lf 8855464076158700388406) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 109412288176133265261609002) (lf 7674521149379438624776) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 614411) (lf 10470088744) (lf 6494019617145101828134) (lf 614411)) (node (lf 62126769446929) (lf 105563585773608) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353737) (lf 8633977051981774651456) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919390896) (lf 8781541966586139164680) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 954848892909928580) (lf 900822189384204346) (lf 891817192172601406) (lf 954848892909928580)) (node (lf 35738356244527) (lf 1080983767806247002) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608357357961242) (lf 9150666034429723279432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 828750302298767380) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 136353133158520) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 1026940568519524392) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806339) (lf 9150666047623862812768) (lf 6778806339) (lf 6778806339)) (node (lf 3473723) (lf 936831191234150422) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3539315) (lf 882806692772347936) (lf 1597587)) (node (lf 1053944578863022218) (lf 112162668757016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793800333) (lf 9150449853951027707962) (lf 121509793800333) (lf 121509793800333)) (node (lf 893035) (lf 765686706262540296) (lf 893035) (lf 893035))) (node (node (lf 647199) (lf 123155772432480) (lf 999900283486847014) (lf 647199)) (node (lf 12282388643) (lf 1053942378832674870) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 9150539929242110165056) (lf 1794259) (lf 1794259)) (node (lf 15168323762) (lf 7231799293808627335180) (lf 15168323762) (lf 15168323762))) (node (node (lf 1261025489527668744) (lf 1116994971498381370) (lf 7453367415764194721854) (lf 1261025489527668744)) (node (lf 12819292319) (lf 981884780365135912) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 1053965471798083680) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 7453232284685629177876) (lf 3211543) (lf 3211543))) (node (node (lf 10625756967207516176400) (lf 1117009265149542484) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 56630151028807) (lf 7822257256844736544822) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 101165405528090) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 8781442895090918227990) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 8781559994178788212768) (lf 13221568645)) (node (lf 3288719403) (lf 954873077803057176) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1080976073238118458) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 828755799051681800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731785) (lf 13691314216) (lf 891813892698193962) (lf 2214731785)) (node (lf 105015777091751) (lf 954868684588482624) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330671253) (lf 9150666030031676768320) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007725) (lf 828753600296828940) (lf 1007725) (lf 1007725))) (node (node (lf 8043492070650799079562) (lf 954873081225707592) (lf 8191291228506517274698) (lf 8043492070650799079562)) (node (lf 106115221553312) (lf 1080966172666970152) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101321435) (lf 8855419056655101018196) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 7305793440084505690132) (lf 3277089) (lf 3277089))) (node (node (lf 15235080355) (lf 1117015862219309152) (lf 15235080355) (lf 15235080355)) (node (lf 1477224663142154308) (lf 918844287360761910) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 13208400242012121219110) (lf 6272523563778688778248) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342673) (lf 7674755344256643710998) (lf 3342673) (lf 3342673)))) (node (node (node (lf 22541666230281) (lf 9328459800) (lf 891809487940616228) (lf 22541666230281)) (node (lf 16040452267) (lf 1035944469373550616) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192783) (lf 8634085135074296856634) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 909828288926007304) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 112162400985142) (lf 936849889374634032) (lf 14161191059)) (node (lf 34638576050203) (lf 1117002669220626504) (lf 34638576050203) (lf 34638576050203)) (node (lf 2040033) (lf 8412697192288196706376) (lf 2040033) (lf 2040033)) (node (lf 3195139) (lf 7674737324360576057356) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489035404) (lf 116561923891284) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161633475) (lf 1080973869248479272) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457348688) (lf 8634085152666482901082) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244331) (lf 7231817313704694988822) (lf 3244331) (lf 3244331))) (node (node (lf 56628003266595) (lf 1117024658043895920) (lf 56628003266595) (lf 56628003266595)) (node (lf 14027399305) (lf 8043735279319965663286) (lf 14027399305) (lf 14027399305)) (node (lf 16175128777) (lf 7305577260705321746440) (lf 16175128777) (lf 16175128777)) (node (lf 3440993) (lf 7010528444612839030810) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 6494001599448057430048) (lf 1138821)) (node (lf 1400875) (lf 128649974317080) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 8855491097756464660534) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900137643) (lf 7305604282303086018568) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1663115) (lf 102265051471930) (lf 7674611237864660615206) (lf 1663115)) (node (lf 131954281685166) (lf 119857237147688) (lf 131954281685166) (lf 131954281685166)) (node (lf 1080987069898670280) (lf 981896881838440512) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 974931) (lf 8191291192222633558024) (lf 974931) (lf 974931))) (node (node (lf 84022336846697872777953286) (lf 954865384912748602) (lf 936856486981271620) (lf 84022336846697872777953286)) (node (lf 96111964126363120197550110) (lf 1080987066341130336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245001371) (lf 1035944476218802260) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 7674566191972782178324) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 981901273039798283) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 1080987063388209192) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913024035) (lf 9150666049822886068324) (lf 6913024035) (lf 6913024035)) (node (lf 3309887) (lf 7305658333195195957270) (lf 3309887) (lf 3309887)))) (node (node (node (lf 872488965) (lf 3424633) (lf 999900283084193824) (lf 872488965)) (node (lf 3288686605) (lf 1035930175722176536) (lf 3288686605) (lf 3288686605)) (node (lf 8707800064226900869260) (lf 8265042167208377647162) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177963) (lf 882780298319003656) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695883) (lf 126454307315814) (lf 7305793449980110340134) (lf 1695883)) (node (lf 12416606357) (lf 900822190525055034) (lf 12416606357) (lf 12416606357)) (node (lf 1744981) (lf 8855419045659984740416) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 693631310845132812) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404224882845061103626) (lf 954868683179196480) (lf 7674737351848366751806) (lf 10404224882845061103626)) (node (lf 1441187619047702576) (lf 1053942375476805672) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101304989) (lf 1053967670821339236) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 7453250299084138692628) (lf 3326231) (lf 3326231))) (node (node (lf 105563922088092) (lf 1080983766396960858) (lf 105563922088092) (lf 105563922088092)) (node (lf 12027736546106405347334) (lf 8633913996089433210934) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076771388835266596) (lf 101166479269930) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293511) (lf 909828289865531414) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 10470088715) (lf 855775192826560548) (lf 1105927)) (node (lf 3154468903) (lf 1080973869248479256) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 8412670162993851039802) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090855) (lf 7453250292487068925960) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5436088337) (lf 123154362794024) (lf 7453340383171314171946) (lf 5436088337)) (node (lf 105015642841239) (lf 1035933477881299008) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 1026932878649098312) (lf 1728663) (lf 1728663)) (node (lf 892989) (lf 7453250294686092181516) (lf 892989) (lf 892989))) (node (node (lf 88521223397525) (lf 1008916276754251848) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570601027) (lf 954868679756480552) (lf 5570601027) (lf 5570601027)) (node (lf 15101321375) (lf 8634085149367948017748) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 8781532965983954173972) (lf 3162407) (lf 3162407))) (node (node (lf 55528088969251) (lf 1117018060974129252) (lf 55528088969251) (lf 55528088969251)) (node (lf 13490512069) (lf 8412616117599299239990) (lf 13490512069) (lf 13490512069)) (node (lf 15504007367) (lf 7305541231908302716936) (lf 15504007367) (lf 15504007367)) (node (lf 3424597) (lf 8781587010278994346006) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760533807327459983364) (lf 105562176487448) (lf 111063023042596) (lf 79791760533807327459983364)) (node (lf 8781505959783715651750) (lf 1117012562409111576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192721) (lf 8855464078357723643962) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792661942320) (lf 7231979435594699227144) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161240211) (lf 954863185889493046) (lf 7305793455477668479024) (lf 14161240211)) (node (lf 94905178115550791936065562) (lf 131955086819440) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711852233) (lf 9150566955237920948296) (lf 16711852233) (lf 16711852233)) (node (lf 3326211) (lf 828744804740546580) (lf 3326211) (lf 3326211))) (node (node (lf 4228128799) (lf 123158993657952) (lf 4228128799) (lf 4228128799)) (node (lf 46734143692867) (lf 125358016593960) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101321437) (lf 8634103167064992415834) (lf 15101321437) (lf 15101321437)) (node (lf 3391789) (lf 6125039690877872898070) (lf 3391789) (lf 3391789))) (node (node (lf 88859811120685952419553286) (lf 102265050841112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979639883) (lf 8634031089679745056822) (lf 58829979639883) (lf 58829979639883)) (node (lf 16711983305) (lf 8781316786604770230280) (lf 16711983305) (lf 16711983305)) (node (lf 3375461) (lf 936849887898239002) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 7453232291282698944544) (lf 1138823)) (node (lf 58827831894059) (lf 954863182198259736) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 918839889582620730) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071986469458690250) (lf 6125039683181291503624) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 85771370446980) (lf 109961632899144) (lf 7453277330577507614758) (lf 85771370446980)) (node (lf 16107700401) (lf 136349911810088) (lf 16107700401) (lf 16107700401)) (node (lf 5704933443) (lf 1080976073640771648) (lf 5704933443) (lf 5704933443)) (node (lf 1007667) (lf 6493920523659648335884) (lf 1007667) (lf 1007667))) (node (node (lf 12282224791) (lf 1008908580441292858) (lf 936857586492899398) (lf 12282224791)) (node (lf 12953575611) (lf 1080992563899269226) (lf 12953575611) (lf 12953575611)) (node (lf 990912328639266970) (lf 1008926176989413466) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244303) (lf 891794094777729044) (lf 3244303) (lf 3244303))) (node (node (lf 35736342749209) (lf 1008922871206674443) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377182341) (lf 1053968763756265512) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 666607519493423112) (lf 15772459235) (lf 15772459235)) (node (lf 3440961) (lf 6494019608349008805910) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 7305793446681575456800) (lf 1409392645)) (node (lf 7315218445) (lf 900825483422728216) (lf 7315218445) (lf 7315218445)) (node (lf 1695823) (lf 8855337977568157040698) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 1071931485487136776) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433759) (lf 131951865454704) (lf 7674737338654227218470) (lf 1433759)) (node (lf 1507476) (lf 1008908581582143546) (lf 1507476) (lf 1507476)) (node (lf 12544308438262509879316) (lf 8634085138372831739968) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716307161204) (lf 7453178237092054122508) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 102815008792731) (lf 1035933474257109003) (lf 7674737355146901635140) (lf 102815008792731)) (node (lf 1441187618913386528) (lf 900822184887795752) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 8265136760400524181660) (lf 1080990368097239142) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195163) (lf 7674638249566820237332) (lf 3195163) (lf 3195163))) (node (node (lf 123158188531868) (lf 1026943867054456839) (lf 123158188531868) (lf 123158188531868)) (node (lf 15503777987) (lf 918839889314185270) (lf 15503777987) (lf 15503777987)) (node (lf 130307497681093) (lf 909831586588475454) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162443) (lf 7453340372176197894166) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 109960223064075) (lf 792726996127137828) (lf 581639)) (node (lf 7449468967) (lf 125358016593944) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 9150539925943575281722) (lf 14966972619) (lf 14966972619)) (node (lf 16175194287) (lf 7305703361494888349704) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 126450682626059) (lf 7674737340853250474026) (lf 1812111379)) (node (lf 855785096552431766) (lf 112163609083976) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14967005383) (lf 1117004871196672072) (lf 14967005383) (lf 14967005383)) (node (lf 1933532) (lf 7453277316283856453644) (lf 1933532) (lf 1933532))) (node (node (lf 88521223348365) (lf 1053952273028038728) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644359235) (lf 1035933474257109032) (lf 6644359235) (lf 6644359235)) (node (lf 1827035) (lf 8634103163766457532500) (lf 1827035) (lf 1827035)) (node (lf 3309863) (lf 8781541973183208931348) (lf 3309863) (lf 3309863))) (node (node (lf 55528088969221) (lf 1080990361923141643) (lf 55528088969221) (lf 55528088969221)) (node (lf 1646791) (lf 954875283403079734) (lf 1646791) (lf 1646791)) (node (lf 131407143526599) (lf 5534689829625983565832) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391835) (lf 792718200034066458) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9195012228) (lf 119855827861528) (lf 909834881834975268) (lf 9195012228)) (node (lf 62126769446959) (lf 1117015860944044056) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298454544) (lf 8855491099955487916090) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192107185) (lf 7305793433487435923464) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1243006692703223812) (lf 1008906381418037302) (lf 8781532981377116962864) (lf 1243006692703223812)) (node (lf 104466155454618) (lf 1026937273742819412) (lf 104466155454618) (lf 104466155454618)) (node (lf 51133398278219) (lf 8855446071655795523656) (lf 51133398278219) (lf 51133398278219)) (node (lf 3514795) (lf 7674521155976508391444) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 125358016913508) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 136353133035560) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101305041) (lf 8855491117547673960538) (lf 15101305041) (lf 15101305041)) (node (lf 3309873) (lf 7453205264187376533526) (lf 3309873) (lf 3309873))) (node (node (lf 1035923583015338118) (lf 123155772080152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 8412697182392592056374) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131956832239816) (lf 6124994647185017716744) (lf 131956832239816) (lf 131956832239816)) (node (lf 3506533) (lf 7674728324857902694426) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p32933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9a958c5810dbd4a960c6857b03711cc695a92a50e614aae12983188e634ac495a92ab02fa022c02e825d2582432c7d582ef038e038411187310edd4b0612e817d01164adc95fc2ef038e4af611192bb8eda210c3c9831ca56f4adc76b52b98af606f295bc24320c94ad687a90d7256708dc77352b19fe64abe75f82371fe104f609e92ada49e088a398c8310e620472952d2a52557427c954d095254f08dc769524fa49e1d0a952c2c51f563e8c951c2371d651e5e3f48796a54342ac1628fb68f8f1e643e3473d90821cf294fc0dd0246045a91ed23d044545c604a9170810717bc041529d81b21114058529b8096464a390c721016149ae02e926aa5330334914529788ae031294ac45901894a4e090801900fd4a4619a81a8a51f1ebc382528d81621f0438e41f783ee02c28f0c25723c14a2e3d887c190861f02944c09504c60312206c0970819104604b8410a50f0f3423c528382fa022c9415285858a1d7a941c0e1058a483a940c223001a04da392c725016149fe26684faa4fb01640938118a4f70c340d45279a46e1f32928c12724a149de38d80b0a3cb47940fa526fa4de02c293ac10b09a120a642488290d4d49ce346829ca4e30164104803b00e9486609380cf041609443af520d8ad611fa8f9c33305391d7e02c920d0fd21d7c0f9800d000647ca906c0590e1a1cd490c41f7a41a07da937c7210f2b205c3ca526d8d1a0a62935c0e102f6023417782c5026e4954934d2110e8147ee00980b123f61bba933c7e90ee549963419186a4c703a491f47b98f321ee2930c34124bf1a0c14e5227a44e02c292ec71d016147f617780b123fa04da394c72901fd496e926833ea4b348e40d45257a46e1c5292ac0e1022d494e1848281067d1e2e424878aa4a3016406781750352045c908874ca49f205c3b8524d906e1e7a37cc6f90f9d492e13281fc8d831b04924c6db106a21244234767904a1d9a8efc0b123be01da923c0b9242d1b0e358849d0a4e1b0a37fc6ff0fb51f7e42487dea48b48443b74837907220da391c72301611f5607c82ba8f1321243ea4703866e1c0c3c45243836a0d32394c72910861c1a920c45b0189477605991dca47f018c0ca82d1024148f605891fb0ed91dae420876aa47720c43ad52398e9a48de4188708a45f0174105922ea41f016c058920f023948d64298788a46716140de5231809a0202917c03900e91c4e4218712a2e71a9c36d9173104d48b6421876ca41b48343ad522b836a0d3a90ec05d243948a60b980b10136489e38d88410e214896048804b013d488e025804d02d948863dc86f981621be4392471f8e3e02c290fc0b107661c7c3d9c8310f6548760e381f4a4370d6c1dc521980ea000408b5217809a01fa90ac09708aa0312909d20f01611dfe3bf80b0a42320c4398520f8e624836418871e8eff1c848d481168deb1bd43bf520b8122057c8ee520990821cb28fbc05b23ed481e02d803b019e049c902c0750162477e8ef8704a3df205c3a14757a3de1d5a901c17b022d48064208756a3ff210c39f47af90821eba8fec73f23f7210c38e51f98e9206aa0a8c09302a147de07086f381621c7c3798731023147d607481208e671ccc40b875ca3e7045c03a91f18e5a47be4208704a3db03fc3a591eb90861ca28f1c09523c5467e04b919ea3d31bd43af51e7809601fa406c849101947963af80b10dea1c8a8f1c26d045905560498154a3c3071c0f9415581e205528efc8410e354776028809e904719cc37ec6fd10450f9602783e4a3b7024c0aa47878cb61b92380c4712371073e3808786839b07340e786ae8d8712fc3ed86c30dff1bfc41e51d98d6e1afa8e5d1cb0f111bee41b86fb0f3e0cda8ebc279066d1e8e15282ba8f371fcc37f87a306711c0e381879aa3ab1e6c3c0c8530f01474e3ea88490fd947461df8372a39f14bc36f51cd83da0b22415c82b0d4d1f5e41c87d68e771bfc39d47dd90a61f728e5c8531065472635387e1107220aa8e3c2ff06020acc11551c58b5a1aba149c2930189470e33d86de8b5b00b401785aca383074c137822aa37f09b4114428f851e068c19f51bd84d608aa252c49d094a0e0400987a910821bb28ddc63b0a5e101c21951b98d7e15bc8dbc83710721fba8dac019005e0e8a8d9c31f05fd46c629a81bf0372062c1a4518386d2460a8d7c09708ba0da420851ad818206e2040c061010146ae3da91a9902e1cca8d3c3c30bae1aba8d2c2a70571468e05b80bd0065468636d87fb1072212a8cfc45f0821467636384faa33706240db519988ce03128cbc535087146560c481b8a327018403f51918a6a10f28c7c06107e2020a8c6c57d2317116424b5189853a02fc0dd43eb80c20fac0415187868e0a728c2c4790f5e21043e45183812e117420451818b061b7a8bec09706c645f28bfc45700ce0f4c1b083c287cb01841f28080a2fb104c22a8408a2f71ab415c51798db60cdc42388490f3945de29e86dea2eb143436d87dd22e7214c422517184de08b28b7c1cb045145b635886c10b6645ae41a87f990921fe28b4c24522cf1b6c3bc88251099459629a86dea2c714942875161890a0312362c6b10d89457e358915d8d721b0a8adcadb060a2b1a8acc633050e19e28abc6cd05460c3418282f2a2ab0a1c3198244a2a707b410746bf8d621afa8a8c4711a65) (ReplayFast.packedGroup 6 0x47602d811c8233016c08c411b80b6046a08bc05b022d0fe604783f887fb023c1fe409b8112026a260c6b50981130e35a84c2897f1ad425f4223811a088a1ffc08f07fd0bce36682f28a231b2c288450f8d96143a412c6cb22c50bde36682f685eb1b3417a44bd8d6a12f240dc30922a916e635985b88b631acc2d845b38d6616ca40cc063242d204641c882a900f20e4403478590721e123b2c8390ec91ce641c87388ff720e43fd47f5909221123bbc8490eed1bc641886f08eab20c43aa472b90621caa3dfc84124ed1bb642086ec8f4f21043df47a58f4e1e923c8c7a70f211dee3d3877a8ed31e9c3b447f38fea1fca3f2c7f50fc91f6e3fa87da8f7b1fd43de480b904a2042404c82510111eee41287ba8ffb20943fe46f790a61bda401c85310151e664298802894f1e6425348178f32206a3f5c7990fd51f3e3cc87ce8f5b1e643d647e98fd220623f3c8170fcd1d3e40b874e8ddf210c37747ab90861eaa3a9c8430ea51b6e42886da908f213c36d4845908e1b6a417c8450db520b642686da904f212c36d46a7905e1a9a3e8c82d0d4d1bde41386a6894f1f4425340138dee004a378c6f100251bbe37780128ddb1bb4009471d819e016438e524185de05f412c8316a3c301748f0520381c2016c901522f82e648ba8e0c065249546fe04a91c0a37b02548de516f812a46fa204c0970811028e04880a283fb01940fe440b812e102a207c097081d081603282048403019410041ff80ca07fa101c065040508c604a823084530254114422b812a08aa116c09504593bb604a916e845f025411743c380ce0f0a090c06302410216030808481430244050414f8126053a0a6c0930299054e049815287d7013c1f54edf84ea4902058c0b125a51cc626e913488db05fc26d913a81631cc4923846d01621db68658edf047641c2058d2af255202c495b471da4b201d2058c05d02fa022c129806305de071c96d822302421db40cb88430e3a4b7c06880b1046e3bcc22784dd1dd94b8e02e927100ea00dc76452df846e3762955c1c320c947d6068803901be4aaa880c1890ee7018c8fa446da48e1cc42368ff31cc2427c865808b02fa0bbc02c825d038e088c3b6877310861fa438e87450e3640ac06780b1245e3cf407480630242065c885844f09ba4402917c08b01be04da38dc06303124b6c090446da48e1cc42368ff1212a395c045817d00ba082c96f9023066a48bc79b805104a61c6c970c03b20c948be068812924b248ba96fd0950312018c09080e91e6e00e400c820b00ba05f404582530e37034404884dd09b64374871844f01621c6c42080a30e0a01e41e583c921c210a486d52c780724afe06892ab8e5248ba3bcc8250ef111b6923873108da4afc3be81c700ba0234129806302fa0bbc111876d10861c743c992df258e03a4090819725c2034405892ab066a413422784dd20894aae0be92aaa5c305f412992c51c514b7e12981c701be4ab2963c253011a071c17782230eda210c3c9817d258a3c5295fc2531fd2407c0be82ef258d4a4e421876d259111b6398929308d94a8e068922ea527071c0c4825300c6048406d92ad0efb08cc7f14709885a4602236d2470e6239247f482ef02fa0624031812101b603a4797846d0072034402c8189011a0ccc0de81370e8220c4384828100f213742c290bd0796430a236c46d041a416a39fc6410dbd11b601c80db05de05f40688059011a094c09b87410e7e20c442187090e3a1df403c80b105220f1421f866d08da4afc861409f8122027a923c73100c64a4c7f9909f2196022c0be82ef04ba071c11187730fd21d1495192ad01be491c79e52dd80c6062409052a38116036c09b52938e624a8c949807f256d491e9238120a5b3111422790e107ba4372949d29300fe4b6496b52db81b64ab296cc253011a071c17782230eda210c3c9817d046e4b1476052d5846e08cc76452ad811a05f417792ad026d4a8e84a807f254d4a06046874f0e96205c42187710e7e4a0203fc04b00c601fa949c06303124a4a398c731254643d486b929b25654a8e9518ff3213e432c7d592bd811605f4177825d038e0b1495e52a3a5364aa495b92a325aa4b5e11b8ebea5ab0b140c081c7011a094c17792bca4ab05f402e82c524a91cc639892d3a1ea4b3c86b472d81c205ec38288410e5a49f2968c0d100ba48bc38288410e5a0462967c23320f54a7694e84450ad61c6c42087490f9206b43a1c28708f904f6045813c8e631cc484f90951fd23e6404682ef02fa03843a18136a58f0cd496392cd8eda210c3c98318a58f023412992c6a5974a9486252c9811a4b1a3a1c2ef011a094c3a188170ee24b1e11192c1838a416a937c0e102fa016417782532433047439a917f8f2e0c723add26f06391cc6398805d04ba48641628f731f5638347d1808b02fa082c17781c704461dbc3b687731062210c3f487090eb61c743c9874503ea17148bf8fd125823dfc962c33506314b060be818d25820ccc0db92c38116057c09b80df1df94b0612e8318a2ff0344058843f253a113c2298fcf06323f247e9917f066a3f0c7bf803d00f20f1434092bf8b0a125a90cc25d257e38647f98f7301a2082c0c092190ebe3f64092920b1e094afe12e808b02fa4afc0be825d21963e8c72b921904160344811875f024a3cdc0af92b5a54a)) (q (ReplayFast.packedGroup 6 0x498c7d55071819e05cc04890711f5606549318f3d245200e40b9808b25260ccc8855071a45203848fa803b20e147d68fa8074a4073fcc865916324163eac79e8125007248a4045817b2506038412b81c724060b0496f91f500f54b7e1a1818b078a06dc0b1924f25be1c269648708a5a3115c24852c98d0e1b7a941c3430316024488492292217034c12b805d00ea1c1497a87bf0176442a396d29b01621cb484a8ff11cae03449418f3724c63e8c0bd80e12416408c8328127257f47d493852839fe2037c01c9283204604a495f52839fe2037c8b18fa302f6049496851f58e0a482408c51b1888e111487286e121c5458e1a1818b21171ca40de472da5364a0c8d8872c9de7059421580a08efb011c07f472d8e5a1df276fd235105d1cb68458ef3250602c49748edf24c6458c93180510466028c2148f8d0466035483f803d0e5a01d276fc17301aa071c127808d012247d409481271dfa018c0ca84db09ba3d8c7ac844f10a6172476f8f64a54f1efc39287050f724c0a845d283253646c43be8ef3250602c4974908b0032014491f91f50252049c77e508ba54e498c8459163824e08cc7c6508b80ba08cc0b980d5049e02348448f8d0e5a458c03e908b0796136484152a782e6035402e824f011a02449648129024e3d8477e8063254e13743df87251eb21c143dc83cb260701e400283b0a593067496489f29de74a0c94d80b11de638647ec818b068606f49058f050e5200e47b9812501ba4afa393d2090e4d442e22293030332442a981c43f088e031413a910ca6031efc8fc51eda3da06aa934c11924d204e297fc4e31c194a9e21f8f61088a111c7b18f6503324a9a97ec15f036d4abe15383029de74abc77982371d814bee03a80371dc94bd60e392010ed64bb60f9822305820bb41984ef3a55e4bb494180b125ea034412782371dca062c02e808d0686498c0de8eb30ad205ec2c2857b1de23bcc22292f98e421f9c2a452f5816208dc9578ee503160d0c937524f826e493c11152afa55e08cc80852efa096111c222904f0dc24132957d2ed250602c497792f524163d140928fb703164abc16b82baa5ef48dc03c52f583160d0c0de81c7049e4bd438292010ed607cc11182c105da0cc413a857b0dc54bd60c58343036e057c0de858501a24bd401c812500f24bdc1e582331f1a137484152f78466422297ac2331e414bce1b083c2a55f4abc09052efa5de4bc61199076a5df062c1a181b702be47d611991f51e414bb697492d4a1eb43d43b752eb866209d437152e9a53608cc71d472985a21ca2973c35307654b963288e94a5bf0bb40618330a5b710b405152d7832a1dca969c18b24b14b3e0c581b6a593028c29e8168a5771f2423c52b38c761b7a957c0f305754aa63209176a40747843999202a54f09d4062529f8e4e03fa94ec56909f54a5e07081730e2a1c4438b92110e7a1d3c08b813703520b04176833306614a4e0b980390e394a1e0e786a6a50708cc82d527d8852028a93bc361074d49be0db9259837a14dc0b643678db61e9419c41bb8a6a06ea1b2c36706ca1aba925c4310145491e36382ea8e5348fc079830308db0cc413a83358aaa1b8a18bc72900e902c605882c1062e0cd42365229841241c290dc04d23251cc642387f30add0cd63988335256d486638392178e26026a906c1f30eba46a408e4731862e0cd405882c125ae071c12887310ede1dc491d879503e6081c83d8281248143d691d91e08e63088c17792b2866b0c5c0588335058211b687a8ff302fa432c1d5c2ef04b2071c8bf4335a5360c5c058846d1fe2435c72b817d0756408c16090d70416094419a92ab03e50cd619a875d0f2a0c6a1d5c2510416034439890d702fa022c160920b1e6e037c95583aaa40f1b1c30151e58af61614871844521c11c2624b870909250eae9058f3700720344105825100ba07cc3ac91e90e1a1c8c03c86ef0756469e26e90dc8e63435c0be82c11f461d7c092920b1e6d11b618b929b016211b496781c704a20b04398820b1c52386419a82ef24821e4e111922d0f251cc60e38251058247843ac875d245a1e5411182ef1fb20cd40bb831a88db071c046825100ba0b048d38e7b1ff2082c06891e10eb247a491d870d24163d2c06f803925461bbc03c81251f7e1cc4236871e8e630eac39851a78582469c8d8c207041638ea8d3c1c704a247843ac922d04460bbc3be517fa576088a3a2c0df10990c5e84a909f254e3fa485a817d212a0964177909f01620b0494d8e490e8a407c19a831725261e4a3a2cfe924de3e640c4817d05de45fc3a2815f1e5d45fe12c81b725920ccc3b88795062d1d167f480df02fa0964177813722fe1d128b1c0d9253945560c2921890a701748f241f780ba07da252c0c92451128e25184a490a3019c8d3484f82ea481a426c2592559212e069928690931114906484584ba4a0a421c44b2435210629e91b0907305d494f408380c2020a418c067252d20ae0ba927c80f3016403c407580b201d203dc05900f501de02c807680fb016403e46118d921842307c6c90c1d1836364860c8a1b1b2c28645b58d6616d22dbc6b30b6d04de045813683e701740f94139811604e21dac05f07690ece02f83b287f7023c1fd43b180be0ec21dcc05f07710ede02f83b68277022c09d41f980ba07e20fac05d03e9) (ReplayFast.packedGroup 6 0x3b9418bc03701350c56133930b062e082418a431784ae49ec38281c70ed6088c176870b0e9e48048f082c1256e40cc8ee83171e89477613381a906660a6c8ee8330a573018c0ca80c4a3bb01448ee8165266d49ee1339271062b0a541a0907680fb04ec03e80b10b063fe493d92e3062a1c14974431584ae071c900876b23c20c54111527b9ff24ae47ec92e304ae071c97487050e1648043b5874f23c249ec11152e9a4e23f8a95ccff525724b8e1048fe2a5730d1c7fc8257250a3dcc0c481bd245b1554373475f847641ea353c037079a4c5a03ec0b100fa05c40be817f2632444489d8347257101f609d858300fa082483d80b10b0604ec03e820904ae071c046805d05de088c3b78771245a48dc8f7874f24ba1d7c2c18257038e0bbc111876f242249543b88795016204ec03e82090d4e4b8c97492f3a5024402974c2091f194b8e8cc8189263e0d1c92c810183120402949c7451e4146663a28efc8d4f41ec12b81c7011a017417782230ede1dc49169237242247bc3a7925d24aa3e34353875fa312000403b83c5087e40440d5856908d64a7c84446a780c610fc0488189018a09a435381632312000406f8077078a057c21f8f65088e1c247b046a7831241dc080c347036d01f609d85830ebe044403e817d02023b9c01b9070820305f46df8dbd2632095c0e3808d00ba482c7a580df007201d4382870724021dac37691eb23c2487411185950d760bc4080849f0d4e073c165407d8162160c09d807d0ebd41fe13492e880fb01f483f811104f2282c8cc907aa3ab18ec312519984ae071c93882390e0a48043b591e1243a088c35d82f10596420e8ea8336862f037c01c8316a0ff0ccc99c907f21063b9c8cc903ca107095c0e382ef04461dbc91b92e2a0ff0ccc03e903d25264c9c7a5407d84ae071c046805d05de088c3b7922d246e48ec92e927100ea01f490e843f007a0f141d785c520fe4bcc8415339868e4ce299dc63b22ed4ce68888257038e0bbc11190770ede48dc938475f84ae071c3af8fbf05de088c3b7923724e23e323afc25726361d7c16280e1257e41ea99bd2df01454c9e028809f0146059438e86df007a10c4897413b81624c9c09d53338cc61b8a803c453088a401c3429002a49f38347379263265a37c417680df249d4c9e9939332a66b111c92e508b832a0d04931932d1be20bb4111877123de48bc8458e28a6674adc7374ef39de61b7a993d327256e4cc611d9076a3f348248fc532f802e464a996c19504ce0d041688330a65718dc994c6590c454c9e94d92b71dc94c960b9817b1efd4bb612b81c7011a017438f87232476499c976413b82764c8e9878e18a627485c397530fa5364bc675f823b1fc520661a38ff48277160c0e3813b103239ec42692f100024c4a40cc23b20f608ec0e3874524d63e3440c8f20a5030b0418e519b84d21a0c14c44e389c6486c7a544e384ae071c17782230ede1dc4908879524aa138c8cd834725423d12271d21b1df904ee2c18257038e023402e80b1261e4c649918e7b1bb238a4177926b01224a041118e0d03561dc4916806323de497409d843f0a863a4c0cb84e3018a3a2413484511d294c3e2c18257038e02c49918e7b1bb20bbc426926b0446037c70687711be206243ca815f261d4c8e2c181c725363b9c426926b01be3acc40c8ea4a64344440e3931f909a037c7a2531d88561b7a98dc17d02f63efa98cc17d02e640f298bd21900ed160e84a858325074a0c76953158d161b7a967c345259d4c4e388809aa623030c248530f836e4a86199834724820b0488092a0a60709a437245838162160c13390ab25ab0d0414a4583a12a3fa485a93031fd242542c1901f216a096496a8e49019e0bbc0b9928103564bc438280b1011601dc82d83c50ad201640e28223245a497421f846b21864a7e34684968b0702c496a8e49212a3fa42c1815f1e5e00e494f930da16a4c2e1339309868a0a5294fc0df25e24a7a2c1d2d51c9202c485590951fd20d1c96590c301a6160c96790b48b07416c0e2808b04b20bbc0be82230ede48b491b8582a5971a3414f4583a0b600ec02c925d00ee160c861844525954c1e0cc8330a60b14e436f53038002000c42652f185de096439e876b2312003411152e985364b7e31f86dea3130bbc0be81368b070f141a3868d053a462406185830e114b5694d8ed32506425295bc34124514a0e11d905aa453099c14a52038c7e45da885c199221543b608780ed057139861a983b0816302c473090eca3eb06ac04d87130e9539860588e6121a146c61b283a6a33300dc38e510d85ae1aba885c275233144262cf8624a1f347ac08050cba4f211e2730c0b125e11db691c81aa816302c4730876c8e4f1c9c07f4e6181623982838d21900e940ae06f80fe9fe748fc00c91929cc34b5495b472d8686062c045817b024a3cdc9198ed7006e43848d887bf0e0a01e41e283cd0796436c86e805506c213348ce83a3074e19048cb40b181624a6c396909f1fe6432c73092032056442c83891092452442c06781730116095c0e3805d01220c2c87c80750e0a1c1c39e92010ed61efc8f591e1243a088c21f82a30d7647d47d582cb00c606549318783018a3cf43ef827501be040488686ed0272127c22985270a1947d607091f4a1f300d401e927d21f1442e09481271e7a))) (q (q (ReplayFast.packedGroup 6 0x3a4c71d4e958a761b7a749c25701d23e64031843f012203140cb8e9308a63a5434291f306313e6605f928102413a267378e911d124adc73d4e8982e6071c02e8583088a110c7498e89257a4bfa797ce2902e637c4091924f25d13b4e058807d24364c3c0e38ed325363e62769c06123ce3b4c95b875e82e301f412b81c7016205c4797921b1c323fa480f825700ba062c0c4818d1cf63834749901185de038416291549e5f071c7978e1920224ba2797d30f038e3cba0b8c0b100fa095c0e3805d1de6486c70c8e9102e23fa480fc1b702be38ee6ec823b1c753fa61a28e7b0f270bbc3c992a09f334cc47724ef3816201f47798e6f016201f47798ff5016201f47798f9925364c841a292d29f334b3c9904ef3a6460d1c0e38f2f24524ba20b8c1710316063473d8ef31d253cbe94d930b1da61d7e3af8ee69da7213494980df04763a92724c1c7200639247b04ec98c7e0a6a724d30b0e8a44e203ec07b1fd201f472480591d92407c0678129024e42ac7978f9924c6136c85a90c51da6113c26e90bc86d70db41b586ae9da7407c0b992c10b053b2603e8e4900f602c476480d3018e430c769908924163cba844c125215642247cc505b831248ca800c08d04b2160c39280110f720ec27fec18b24653b2603e8e49016201ec7648f2f24164a0a779c4450b053b2602c8fe901be04948558f99068e06240de85850af6430c862817f088a1ccc39490b48e67023412c91fc80fb486c03e4583811a0964177923c827714d4219407d80f6416c0e28fe91e5e037c03e901f024642ac7cc884d1fe642d203ec0b120b63cbc7f481c50e8a4c3203dc0b10b0601f4054807b0276395c06780d3204643847f89065202208240e190d70e663e8c8688189068e06f42be91810d160a6c13486e88e670b1492a873303e504ee03e807b25363b5c06683f121c102962158163014101ee03e80a70152160c058813b019e034c06380a51fb2400c75f807b1e0a20c602892db1de501ee971809100723b241338345031620c497a90010e0a01ec1e283c91ffa1a34214858509313b267fc8ec91ee63fd4844c189068e43d2764c2c501ba47843998116814b01f409d80c701a6033c0548583016202947608ef121123b249858ee69d93071c17782230ede484491d92551d66440416091e104123b22844cea501be4c9c7739011868a138e1339272814b01f409d80d3019e160c05880a52022138c93d92e4a0230824808907725964222271c0a500fa04ec067920b207a0bbc27140a580fa04ec05880a501a6033c98592e5a09640cc822c267068249ca052c07d0276034c0678583038e0294054805d25ca40f478a904b05de037c01c82230ede48dc91d86f106a24044104807b243a0f141d685c525fa4112972c13b0b064b941048f2101be41ec993c1c710994b9603e813b01a60294054858301624b949938f4501be00e488881c700ba0bbc111876f246e48ec378807b243a0d441e283ad0b8a4bf488e50f5837a4604345829e8e37071c177871b04460b0487a532781a64b94965c34725954c7e0b186dea5fb115c1e152e5838e44e43a28f60827701f409d88159c324a6c75f80cd20060fc61f88084827701f42c180b10276205497e921b25c94bf640a929b1cde099c1a092fb1c52035c9398e90a5f7062c97e527b82be4b3a40ac81524f54b966ec80c9261638a293dd2b726164902935d26b0192035c778526b9d82033482552419dca03248194815a53637c473780a9014e4c2c71480d71d22037c0e382670682422c70688152422046240ac0ab0152205414d866d0d0a4b923abc8110fc2143209dc07d0eae04ec920921b1bb2032471452418276160c03e80ab015202c494d8e2901ae3a440e38e7b05de088c3b887950ede1ecc426800f24f6138c935924106664b2a935c1ed0772137474444e38602282209dc7570162160c03e80a909c604ec922d21b1cdd04ee054921b068e39ec6ec927b05de03340c48e91037a0c048c0813b1471138e07c809902be138c9228e6e8eaf160c0e3807d25d21d5c94d9259a4b2037c4268ee7019240f292ccf1501923a923abc5832642160c0e380b100fa4ba41a3926b25361d5c0c49258a5d339ec3a28df0a4d702a493d929b010a4ba4066926b07e244e2935c1c724d64662974cee724d63aca3abc085068e071c0548757248a06dc0df8745019a02fc89c848f053949160e3810124f64a6c77392451d6549ee0e38e7b1c1a49161779255248a088a7c6d0f504451d5e2718df080fb160c03e8f8d0eae49ec86852bf8cba1b8a93dd26f1fe249ec79b92631f4603840bd92bf20c949ee01c80750e0e47ac8158ff08eaf01f4868807d0b063e34058875724df082483251dd868e06249374757a1ae09747f8817d23ba282c1808a09061a41940e192710eae07ca8eec333068e408c970871ca00f0a9415c4fe387c202027c6c07d1cae0c561f98084827718dc14f407d8b0602c409d807d062a4b8c18a8ff504ce095c1a08fe324e23e34382817125e93e361338257011a0174938870505361efc97a90070332401218ac31502e605ec8ee82091f1a41da8eed1dd062a41dc0b9817104ce095c938870525ea0d1481951dd862a05ec0b9817104ce095c1a092f50e0a49c47c6cf8d22c6404218ac31504124adc83b4315862a4adc97d87070e26) (ReplayFast.packedGroup 6 0x9743df870500f20f3486d80f380a6492a01acff1006a408c868906500c2022c02e921b23ce3cdc8c980851dae048c02280191f4648fc26d83ef07c2435c7fc825d094900d603083f121c200d406691e71dad00d67f890e100c2022c02e929b23263b5c9858017006a021486b825d02fa026c38887bf087e4b6422390e321ca029e0c68f4a80fb01ec058807d0222029c03780cf01a6031c0b8904b1d8240cc0e388311fb21dbc78a874501e640f20b8c17105e23fd4178831d24163b921d5c189068a06f218ec2f11cde3b9499080910312099c1a292b9037a121c14d42f1868e0bc475f920b1e0a049482d8f7285e30d1c12b81c705e2482c18e8eb324c6440477382c105de3e3218ec0e10b0a06f40c5884d1dcd0bc60e3905b0b0a06f40c58e3b1dfa1d147df41719de244940b88fcf024a482c7b04171a006095c8b1871b2271029e0888171014e38647ec80610192479c75f40a782e2044403e807b01620bc418e9245014e095c0e3921b1c52068c1d58e0d24c6206473d43aba4364af4749431d84ae071c797831d07de02040259240863b01848f38167010a49641338341053a1a14345848b0c462bd2178c171022249ac178929b01ae3a420b8cef3248a0444053807d04ae071c40a8171063a4404931921b05823dfc73d431d81620d1c03e8257038e05c40c48101037a14dc18e92e9253605b218ecff3211505c60b88111014e01f40e380b1068e0eac90d8e0d09c60c721d5c3470b0a06f40c583f125d105c60888171033a035c935929b1d2105c608882f102e2044403e80b1248a029c90d83471c1a3a440668dd925f60c720b8c11105e2044403e817101610c7612b81c71cf60bbc162917e82e34c2c0b84319868e1b7c33f829a85e338a494d926a82e3071c72480cd25d24a6c75287451dcd044603d81710ebe04447ec8129024e3fd47828f7324c60a5e26d86e682231d7c0b8807d00f602c4088829704ce49b214bc6e70ebe02c403d807d02e2044426d931904ae071c02e8e8905de160c11187710f2a0c740938319066613647e484511fa609a476441118222099c14b819503320eac09392d51f6d0a5e088879304ae017404682f1052e498c8939033224a05e4222856b09ba1efc88e87c91f310a5e133825700ba023499283ab024e3f3c7db8f651fa20d043df92ed0f9201cc424866d052d0eae133903306820a5c34186e285e3136c088826704ae0174046932505e21c8c3f4847f024e3edc1a086e1052e0eac7e9447f84ae023402e87230fd2099c81983410dc20a5c82783ab8cda1942178d2ef024e1b8476941118f26095c0e3805d011a4c641d580bf1fd204440cb8ffd227240f46de8dbf227611142b587230f7e1c848f492670f921f9c11182f108fe478490e86bb05961e0c26e8547226a141c2e3882888ff01cc14c866d08fd3ff60e3805d0b0613747fccff9088a113c8a44ff9a29e110c8a54fe98f260eac98c8257038e017474482ef0b06088c3b88795063a049c7698fe9017e497a7f4c33306313d162ef86ae87574c6412b805d011a3d1407481210582136c1d59139207a44ec222856b0f7e13743e491351f330f2c23c4f7f85de45fa7a2d31904ae071c02e8e8905de160c7a28f6501c2049c162915520993d160e38e89263201742c1831d024e3f3c22184d91f910c760e3825705de088c3b88795063a3dfa744d03d024e3efa3c9c76f1e8a03cc0e3805d0f261d143b784db09ba3a22079d23f265a03cc1814f4b84d203127a2cf45025240ca40cc2ef259a088a3c9cf4b025240f23b7c76f1efe04a477e476f824a049c78a475f82e201f403d80b10ebe1dbc78288191e4206dc0af92f08edf04947fa8f73068e06240de85690b0a15ec80190050ede1ca47fc476f888a095c02e808d030a1c843f381850a911d7e058807b00fa05c43b787930ebe48cc05f92729d931a1414e479384ae071c1a287928ebf02c403d807d02e21dbc3af8345031606dc0b08345031606f413386df0af60a6c33f86e28ebf3b243af8f21817e0a5218ec2c506391d7e0db815f0ebe095c0e3805d05de05f42c1884d044603843b887951e4209a414a4f2184ae4bcc769cfcf088e3f4a764c257038e1e4e1a3879322211dbe98593210ede0d1c7fe83472466071c0c4818d1d92037c092884d1f7d3b2612b805d1e963bf48088f629d133d2c7b18f5902fa113c2c1476fa6161dba737ce6f1f6d1dbe3b793209cdf04947a2476f868e48a40e3876f1cde3d2c09291dd1f7d39be71d91dd23311dbe1a38e6f003200d4029876f22723d2c83d912f024a08241e68fbf00f206240908705058248048f0476f84ae071c177817d1da6088c05f876f0ee206dc91d91ef1d1204dc96180df0e3608247904e6f868e095c0e3805d1cde3b4c7a581251f7e04040b186df1d92028a769c257038e0174177817d0b06088c21f876f0ee248ec8f78e891da606240c68f659f9e11147e84ed3812206dc062806325853a2609282c51e4208248f04e6f811a02fc13481b7037a058c2b48e6f227244f4223857b0dbe44ec0bf80a30f7e10c43e4884b225d39be0be8583255a037c7b084471ec938ee0708125109a3d2a0b8c07d04ae071c03d80b102e23b4c70c8e291e5e39bc70c8e891c763a4e8228e7a9c773a2412b8173038e01741778583257a088c70687710f2a)) (q (ReplayFast.packedGroup 6 0x464c05a802903fa0c1c36680b70166007c048809320ae14f43a2816d068e0d0c07c810b0dbe18a432088d31c5223fc46c8e351389234e05a802903fa234c47b89a31c6b077471a4e298a5238a28f3c097012a479a92fc6b90d8538a63588847104e1f6c7145249a492457282bc3070d9a1ac4048809311de25dc8ae883712fe209c291852902da042c4b7497f812e0254317863512fd38d604a8eb724b20bbc82b8e35041641aa92cd0611f0a0b148285255897e127447d524b812e024c296924aa49f0c2c9164fdd925e3f74461524d804e005c0874fdda4823f727efc49d097d3f7618386cd0122024c0b5816d036a03e44e7810b0dbe26bc31486b50a52455489c89bc9d6f024404a80931d6e3f7411b8fdea49712ac28f52458dba05aa920c53d132148f62a0850ea43b17543574edf905a1bf43384dad8d9a025404982f71b5a3b7a3c7c80b0f1d208e411882c8a17202c3074205917e225415186cd016a025c04a802901260c1c319920d0db622ec3c886250b4a0bd42c4820522e600d48fe850b1155484e29186dd241a47cc45d520d8d9a0c1c8924675905a1bf433a497f931201f44bf51fd812e024c89a51f3812e025499451e78c4a1aac15e51e58c5e18cc4f451e18b1a16ca8eec6cd2249469e3cf9199906e1b128bfc30b0dcd073e35c82cb0d7e073c41f514f812e02543178635229e241a8b1c4970871455604b8093095e147a8a7c07d1205452e37f84bea293009c0598120a27b02d414c513b8dfa20b289cc49d1caf395c4134ee59dca12f289ac4af0abe1482897c26b039607fa893c05301454496317821d105e48d4179511183a2074c35751098d5e074c18150f58fbe43963f68570a1c701740e186eca1c30d1c14a50dd889a0d6c2e483b8a1b717241db50d788161044862c52f1e6d430e047844b0f7d42d602880a2a117062c0625089831a031283dc347068643ca82dc6311ec9413e2c6916ca09b16e481ed16b0d7d40ce18483389cf712bc73d45b78b1a16da4bdc94906fa25ea2efc5df05d5408e2c6897aa03f1ac4808d15f06124922802c309050e45e2801c6731ffb1bf441d476b8fae203a243c4870761177e0c584ef0379160e23286e287fb110c1e58583076d0db626c836d0dc6177c1e142238a120fe2003c44d0c16096c066809b0e221dac3d383fb07fa001c008876f0266088a7fac7f3108d3fce06984410de53fc604a826d01893fa68d791830c7618827ecc27103f93f4e2af91da9fa303d48ed46f380b61bca7dfc5a70d5d3bf622e8efc9f6f3c0426c8efa823705d4909811a9f47064417d826d06613e6617d916e9f1b14a471d856e9eff139c27683a29ee70d2c0b086de9ecb162c2d94f4b8a661b7a79bc4af0a353cbe075814c9e2b0b9416d4f058c6e1b7a77ec36907850ea63fd880e87430e8400e83a89de720b437e86789de3014c20f836307453b9e35585c29dcb1f6c4234ee18a4a15c2409c62d10253b5e0a392ae9da71e243fc85b10d4212f2764c2a705793b061cc84d08c2320b440586109d7f0e642e14eb38b3e187a749c1b506953a2629784070a3139ee0a3851a9cdf46dc35f4e578fae12fa724c8350d7d38ee3f687ef0f1238a641b84bf1c331a5c35f4dbf834e15d26dec5a30b4200ca4efc4ab0a31144629385108cbb197c32e80c493b7197c06249d38d7e260e9268338836306c4062493f906e457a491c10b0579237e31c86de916b19ac426c2750dcd212631486de9063148c36f48158db61a4c35f42498492205436f4819854e0bf240ac8b50a7a260a124c24913be18fc4c142498c5209244c1863b0c82276c4e98813811e02343b842498cda092440589830c5218ec32089db13a61b24359882d060e0c24491893f054e0c7c37386e505fa09bc233866a849318a40478089011a1b644c1863b0c82276c4e9858d0c22204c3bd824903ba237a3f3c6bf0fa320dc40747c98f1a1e4e41b86be8ee316343084511893a1442004c05d0f6e1ecc8f4871f001207d23b7c08f089a1efa3afc09101891d1629e80c5012205aa396c52f0a3d1c6e2e788090fa11a2e02980a08d0b1c4c3d8465181a6031c0688ee08b074a3c03c455da4121c42283c5a50c3d138e29b816e890f4a3c03b447f84d21a1422d866a863b157418cc4af0a310bc60c780f1029904460c78120820306041628116816312bc295854b0a3101f631c910880f705340a880f70a3100d6058807b00fa425401a8e570202408c094812721a23cdc7d1926f09b6438c93190d704ba3fc4045805d02223b5c01b84dd21ba113c25241718532030c249411189b6438c93190d704ba033c7f881730116017408890e109ba437422787bf0e0a05c4970807882e301441e283c921b610a426683a3056e0d92088c4db21c6033c222856b0e4a1f3c23c83cb234d040686880351cae04440b8926f020105c6063920b1dad040608880351cae3fc40808ed7006e05c47d192632202435c160825d20ca070c0f992170eb105c601a8e571fe20444080834700ba05ec07092ab02e2435c133818b0e5a06dc12f8161063243920b8c25d02e104061a3815f25f6040486b90651f464c6c12e81c301c205c6162920c822300d472b8f37024a3e8c9378ff1068e06240de857b21c605fc2c290e1020214dc8f28f37007205b40698ff1011601748b190d70dbe) (q (ReplayFast.packedGroup 6 0x11c44b349a78d76164c8b94977812e025431d86250b1216948b986bb13c923961028035117e140c0ed8097012218fc47284390a7a230a472c63f09162392477c0970126126c24e872d1379239605a8097012a00a4340862313da08740fe809511ca23bc2f389e503da4242477c8e512ce26bc0158017012a27641d388ee917f081401a89908e63087486940358e6213ac75c8977060e00d439884eb1d7247f4366896f12fe25cc24e88be8b7307742dc48bf8a521ad4048809311ee211c0ce87db02ce1d1607c84be8e6313ac01a86cd03b602dc05988af060e13c40dc8731092e1a341a74731914e14a435a87450e62227c04b80910056005c23888bf114617cc31f83a7086d23ee29788fa806b47f40ed8035004e005c275823f821e0afa01ac1db1c52140c8a48ebd0a4614ec29e8ec720a2479401a89730546025c04a821d21a2087418385091b5900d605a8097012202540148093134e26d401a86b50a1208fa828cebd03b615043718683069e058415f4ec79d7a1b748a48097012a18942a080b70d5213c41b684e49d7b150404b8091012a024c0b686df1d8e3af403e86e30cc23db627885fe9e97162c35991729d8f19ec3714ebd8dbe02dc05a8ebd0cd61b8a75ec0b7012e02442f485f10c86125c47d84cd08693ae629e88fa9c6b1a0424b4e29816a00a40fe48fb812e024447d83ed07ce10d247dc0b7012e0244015801711f60e9c21a843b13331a1c24b48fb816e025c04886410be6458a44ac299069d140e281889523fa23ea47fc6ad057523be1be81dd20c522560488093112a38d447748f79fea15c2477c89511ee23fc47786b50a4a453c18386cd0122024c0b680f92271140e46c8894840b08144cc8503112922ee29a8eb88a0708144cc85031c5108fe15183070d9a3fb475e8f6d047e1b6c3c882f5058a07f47f34503a49622bc4558f4b0d72076c4518745060e1ac43668097012a024c31d88bb043a1afc7f690d1106a140c3fa4e29840a266476388af114e41442938e28a0a31d1435c8ebb860e3aea80ac6450dd13fae31b91f29d8f08144cc88af0a6a228a4ccce4111b2266429e897693671f6c25e499991b223fc35c8091012605b407c89a122aa1b0c4d948b18c7a1b7a102d015116208123a2c097012a1d12458d24b060e1ac43668097012a3904455852522ba20d43fa87458c5e18d445d807d1161081680a82050e8a148c294852522aa26623a2c745033a0c1c35886cd012e024476387f30aea11a48af88350fea18a44bf853d08711d162b480b7016a02cc00f80930e8a415a102c1db202a229c2948ec70fb61fcc1029051033a0a8c18386b10d9a025c04a834b0616483445d807d1fd622c2828c529012e024404985750ae211a42a0851d1156127425e8375086a228a102c8a70a523b1c3f987db05461ae435882050a5e228a102c6dd114e14a42b48097012222ac29f849d097a0dd421b84690aea06741a5830b2426081280ac3070d621b348a788951c8223dc29488470fb61fcc2948091012641440ce816b02ce14c480a50518a5215c42a0905111df14f447750518a52025c048809302da147480ac0f924a93fbe2c585cc9fd718d49244fe58fea3f7641a86c49f23169433086269ed7483476dc6451d9b0c2c3724ec7860e1ac4366883d108e457c8a74ebb8d9a499a75cc63f24dd3ade2a08e3b0ae1394640f86731c03191437241db85d23f740ed88e71132390470089169c8302440498e358a76384e085816c91b3024404988d89c031ae404880931c02246c36180f902da14f44894e018a624552469c097012a18bc31a892700fa248245bc52b1389224622686538ca61f263f4872283b70ba47ee914911a63adc3e4889103b602d401481fd002e025482888b720be082c71780810bea41aa45bc095016a00a40fe83411d75076e05a802903fa025c0488087012a076c45b932f1c023e4472090951d9a016c106908f23360d0487082990d1a42648499015212e113413092989c030254104927b1c020d0472882c5112922de05a8091002e02540498eb91fca090c1048feb1c260a642fa80808f933adc71a914905d23f7446987c91162224431a8095012e1b7431180b5005207f4183801703ba41948289067117618242d988010ef6091413c820b1c5e463c347906a8f933adc8a482e91fba234c4488ec7005202d40fe8307012a1f240ee906120a20d0483588950cb607b445b47c992061ae415187c89d8f0c2c76381dd11613b1e05a802903fa025475d4eb79c6a45241748fdd11a6087436e88bb114614e492691e69c6b45241748fdd002e38d41a3834323263b1c75b80b5005207f404a80931ed63f947f58fef1c260b1476d4ec7802e464c1a1834711a602d401481fd012a3b1c92c889124f63904106908ea4f708241038e4ca4b302d401481fd012a414482f92591c5e3b6e10588c69d8f0d0c1a3809105de3b1c11d82331db541ae04a905f11220a1445f4ebba4b2225275bceb70122024c11d82331d753b1e763823720d549be04b8091091a10e271ad14905d23f744698e350dbd49ae35c92678d621b0271ac8951c6a22ec31d88a29c6b0a8c35c8307043a38d418587c89c6b02d41a682990c7e228a714c8ab138b025c049854f0a39268e33f86e48f931f2417948d38122024c46988d98a6e06d40b548d3802e) (ReplayFast.packedGroup 6 0x110c1a983c7076e217c4a789590f620dfc3774901804a00541d3806700c24184480908f03da39ac73683c712b9423e03088eb20ef0df47355061a0c223427c4c7e9047e214c3638025002a13c41d3907712ae253c4ac88eb10be034c0318057119a07b40f481e700d608244ae85ed12c211bc318908f06f63e24849c115022647ea847c5291f663b4c09390e4a0ef019c834c3cb079a4452429c85320be235a11fc6c70fd213c48349077047d41e68339176847f01940128015214e0e9c11f83a2a0ef034c05c806700ca018c1e6803d1f2642a4093812508860d4c80c8f29076206e40af87b1242e3b3a835c7050f5e0ec2834c06500c2390a342c6850135419e01280150b820e9a832c88108e2222a82fc5f70be6233423888e093bb0b946b248538bd217cc429905f08e224240f689dca0c7019c03280611c8e417682c820d2139274603280611c96417410690a090a717a42fb8852920324040f689d0a0c326940f688f2a0bf23f40f689c6a0af23f44e381ed11ad3b164358ec510e1414631d866a9e1f3bdc7878de900c601847fbc1231c093c3e0318ef700c2388a77bcf0f024e04a477b4f0f9e1e04947bc4fe189961b7a4ccc0bd13313f4e05e849709221a3442092c89f4b04940938f189db3255c43c81a712613b1e09381291dfd1fa636387e89d8b07b44434ebd884a1b7a75cc53b0a7a0e8a73ec31f069938d629886de9c53019403183271c270ab417047e989e213ac3f44db780ce018c0308fb51cda049c8184dab9c66081c72d4d7d8416082483447e9817a02ec05c8025004200546b287e90bda17cc1d38db709222ee434686870dca36ac6be4db780ce0194030911f215a39c488b83c9119a214e47581ed12b91fa605e806500c6018424b91291f7242b47388db70fd2444c1628871118a01cc47547e980c239c403290ad00ce447c0318fb901720084370912b04be172422887e91fee022c0bd8e13068a43bc068820b0012214c00883b89c27018c7dc817b011601847388c7b206a033c8fb4db780c239c403290ad017602e40de829d18f643bc6d7c20b10d536b677382b8847f008400a86410dbe14f411f4dab8dbe21041a74d7d86620a9c96482bb0a7a043a6b2c06500c60a9416e4c7b80c601847dc8e71024e40d2600c06700c239b410590ea977302f471a49f180ca018c19082de93db1c2c3da83cb0762001403b400984a200224f4c25110a5279635486ad03a9278623c92f70f9927660258080938b468c1e1446588ca0f0a4d5c5a50c4d24ae06081bc9253107c1b184088a2b14548ed47e9863e3f4a3e2c1cd03f9193e1fd864f0fd21f123e4c4b106e21aba0fcc25703f11d8637092c51cf90c76297840106390a260bd80e1024649a2141c05f0b92023c30581c70506214c0fa87610512205c3274283850a0a0c3e4864e9243069c48dc9830d89242e35b86b9245a0cd413a89ab121631ec495892912362ee2485d22d066a09d435c832712160cac48486b7124230524d5c307245a0cd413a86b70d7226ac4e2832f13b227844ee8d990cc603124ecd22d0d721adc19a89ab138a0cbc916833504ea199c33089e713d203124d5c9ab245a0c2c34c86930d6244924e7d10d09c9271660a8661182d26ae19a922d0d6e1ae429184e71356271425785551e6e0cd40588461245a064413a89cf09ca019c06249cf866a11849168275257126e6230861906e2102a4d5c2751372149c5fc89ab1352246c6b249b984ea30046be89b71372246a4dec4af136b1a6434a851b0a3204c41fa82f50f1e18324bbc1b1119124be416880b0c19249640587e29243199c062491b8cce0cbc0624917906a1fe42d848ef8cb61b8a473c4a90d5d23961be88d38b1a16c2464c5370b0d230e19086e6917f12bc28c8efd09c92266318852906fa3b4a448c6dd02d642d40b4485d8556041c15e43978c8e164c306438987120e5c01947318c6a0c240ee82810495140e07c82be847b446c73a83c9224504f672190a7079242a2043c8010ed2083a041d0912156182c858407d8ff6208201ac03500fa24bc04181db11ce1ae48a4850306161afc04386b90d62234c04a8093106a20cc3c0823d0fea1b2c34f86c91b6e36ac6d782c904ae071c0bd80e1027908f649580b5012202544648299050a3b6411e90c88a0700d4041892b03b6239c8a480b50052140c4644087810e247c46c88988a070a140fe82991f4a426c16290e6810f14a429289172496246a041c1db006a239c8a480b50122005c01481fd1192140c0f481ed124a020c2f3892103ba38cc76280c71f12024c7f0809720ee2494336885d010e05ec32d889120f1140e0488095040b4244767823b20a901f601a88e703b638a42778205124a140c1028925016e02d404b80951256232414c8731050a07b484f807d211e249c335860b21451cc6490892b016a232414c828503ba07b482945038be6248446481dd03da4152102c91f016e02d42f885ed0bd22324487892b0532125c490828503ba11c48394035806a13bc01a820511b2230a01ac205006a140c4c885390122024c70988c28a07081401a8307139e140c15186cd03b626bc35a8529117e23bc47289f10c6620b4405897713da0874906830b134e279437286450c1e16344ec864113e2273c05b87310bd6125a398c0970122025421b87310722))))) (q (q (q (ReplayFast.packedGroup 6 0x427c964806700ca018c84c509f817a019c0328063092e426685f8fcb212f0824093886aa0cb002c1e2811520ca0f2408984fb099602f40338f692109419600583c5022613ec265927f022a02f48408f69a592125a7abc58b0b613d460898f4d9fc213ea7a3c49113323d0e98284fa9e6b0f14089927e8e3b12444cc8ebc801704541e28113017a019c0058f5b0e3a125a427c4191d451c7603280671e5a3d6c3468f3b0416238c362883d0fe615bc29192c8801704541e283c90c9e3d4c0058f351e46019479880631dfe044c104871d1e7e216447186050d8a1a0c41e8f690fe6114412f884f0ae51c760328f31041200ec7b380631dfe044c7a1833311c61b1441e87f30ae63b1c0ba871c9e870194798825101a2070c10480631dfe3d0478b8ec702ea49c494287051e9a480437081f50b923da27a0c0b903793cd60328f3107323c8c10488ce80170f141e4864f00ca3cc40898f230412002a327c0bd0922125c5dc8fb71eae193c7a08f508c9f019479585c904be114405e84970cda02ec011835b0c9e181c305822b1e693d0620a92c8911304541e280bd00ce22247a38f43092e12441e48f411f6f10949644889822a22241e2811300ce13ec2668fd310a522261e2811300c622246db83c909f613347c6cfb31803049c8174889878a044c83284fa8edf019c032806300ae0f2401e90a91f6a40c412f80cf02ea01d438287070ede1c4c88e841901363b8a429d11f0ca70f2488b400b91c63e3446840098012002c1dc45d180ce0194854868d180104561e2811300ce018432981151cda41a42e8927f1e851746329806100ce045473680631f6a049407c85d0898b214c36f446b88621b7a08ac115079a194c235847308e20f14089806700c622242628fb724fe3f0484ac127207d3ede08980b900ce01940318025002a06e40de815702c20d0c4c586df10a60e947e090b713ab44b44228ffa93171b7c320863d131513164448115079a194c23883c5022602e403380631f6e3b040dc9095024a3f0427d84c513a9425632981151112018c7db8ec1017206e41e68471078a044c03383b71eba134c27d89d593aa41de29d85c10dbd3ede09481271f6d3b0603380631efa049478949d5822602e40128015037214ec26889098dbe0e94429c6290c7e214c4f789d50b1a245c3624889822a24242e8488790b21efa2e8c3cd0ca611c41e28113111a21ec362883510761fe440485d1110a13ec25485391d81174644585d1110e196c44445d18d6e162c2e885b51c230824435488980ce01942f285890b4a16c43168888921304541e68113111a21ec48486c5106a20f43c487f31c2215c4294887d20cb042c4334e1181f215b4261930510f9046e162825d02350456033865300c2019472380631c1611ac23980b9022a389c0dc81bd068639e40c082c504ba211470b815902ae375c6f7808901ba483a08ac0610ca6019c0318e0b02ea044c1e284fb00ca391c23584731c2241946f780dd0246045412f82511d1e1a0c72f506589964b7c450c10b114138461e2811300ce194c03084fb00c6382c2389065024637bc08588bc8ca711c408983cb078e194c4f786c5106a20f43c487f320ee26a429484c3097a15c424e89b71c22048c4454e1180c601842af8e10a11f1714301507788e2194c4c583c520ed41e61a181bca0ef12a408988bd0a7249d41cc86049f130f1408984fa9cef3b1436f4e15a51a0fe2329c3c7079611ac2398471022602e403080211f123a1483b90790952194c70a814f0a7649d2329c06100c638240328e4500ae022c0bd88451cee1b84743825f0b92194a83cc0611d0a12ac29690790a3e1b7c3f4c0bd004a1fa283cc4fd00c2019472285171d020d6c1fc87c30f6643748e18e86a0ef0f1427d506186b60fe27c4c3c502263e2427d5037817200848bb814e9f130f147878ec5804a005431f85c1074936ae05c81bd047d1fa631f86370815045642a86f282271fa408986c7022a3b142758daa9e1f132436f4dab878a02ec033806500c2009400a8dab1cda42a483483a70be6417c14e8c009b570f1405d806500c2009400a83cb078e390c73583a70be6417c14e8daa9d8b1b1c03083c50172009400a81bd110208fc6db83cb078e39ac26683a320f222b242fd0691cd9045608a89dd022621e436380bb00ca17e42f8887710d6222c14e8ec50516426a08ac9dd09e202e408981bd0d8e1fa4033806500c6018402b885f1db223ac81890191c463de481b8443058a034c08a902d0dc240e412f922121b5279e294857090a718fc31d89e682270ba408987e910a613dc43c8909260a21ea6f6c03d00ee0e0c3d587068b7318d42dc48db879a3f02429c85302261fa42788067004a005443c83cb079a41942f983a72229214e08988530be201940308e4313e23b12429c11310f21fa40328061004a005446d8e431cd60e9c4f8885291b71fa4033806111b5242683289018c7e21ea089c9dd0225236e1e38e6c876f019c1db83cb079a3d3a1dbc06700c237bc1e38dec847f018c0308f0e822713ac36387e900c2009400a823f10a63e2427883a70226255c4ce90771381044e2788025002a1fa442983a70d8e044c466806111a241dc46d411390a624042e285ed022623ac23889088227009400a83a700ce018c030805703ce38147358e6d0226) (ReplayFast.packedGroup 6 0xec10481c303c5367e03380611bde018c77d8ea31e26049c6cf4ea389fa019c0308def1e0e018c77d8183088a034c02b8ea30e4a1fac2a34ea380ce0054044808f01163a8c7ac8f0302b2107c0504f0780ca019c796825104ba097c79d8f491ebe1fa61a086830fd13c0605e80670112023c75189291eb137961e28025002a379274cc21d22ad3a4637f86c49d0f019c03186a909c91c761e2871d0afe3a0238ec3c5017a1c72740cddd0dbd15263f585489ccb002c2a0806700c60ae472cc6ad09c9394e37f84bc9c6f02e40b081b89bc7034410582510f7e1bcc382800100e9377605e84271d8a124a3f7c06700ca41641218ed08edb09e410590628e4714d41d142c7802a028a005c723078a002c16385790afe01843b687591cc91db605e87ef0dbe018405d80230c7610b41158ddd046e39622ddc4cd1bc50b1e00582c7078a018401280150eda16ec74b83c71bca3a123f4c0bb053916ee163872300161db41e2857b0aee16ec1e38061004a005471b87e91bca39aa71bc06500c2009400a8de51c89378e6f187608fd3018c03086df1bc6382471281750d8e0a0e22180611d22394c12b8e370c0a19ec3f486891d0e3a041418e5c9c6f018400a8641014638dc11d8dd49d2302ec011822b0c6e18e43024de3899a419a2ddc7230aee1b7c00580611ce21b1c1e285bb114319046f145bb8016018416387231ce2228403086c70aee0f1436f82b709a6419c3578e830b763a444bd896a9d2316ec6f1c63f0c091db6005806100ce1c8c2aa8e8c815b149c7ef400b8e46002c05684e707920f341e280bd00ce018c3b685790b0a15fc7e69049024e21f436f92c906fa124c32088848edb019c0328063229a42fc7e5857b208e033c09381750eda4212056c2c70e46002c05685790af63a442bb8de309ce033c1e2806700ca018c36f90671d8e0f2c7e090b71d3241f2763c0cf00ca018c7e290b921023a660ba876c9d230f140338025002a3794708d03f07964102056c3c5004a00540568e110796379470dd1450b0a410a708c067004a00548a08de5899a0e9c1d186410ec102b66f1806700ca018c06780ad21823f340ba876d210d02b66f183c5079637942bf84e7015937de899904521f902b605e80ad22321b1c96486df1beb124c6f5c6410c093796067806500c63f548638175211a1db63b692709bc70f140128021002a378c26683a707464aa40874de380ce018c6f183cb22823f042bd90949bc7378c8a28fc50af6049c8204de38af216147e3812720851c8e7c482c70996378c00581130e4625d496f83c50c091c8e1e28de512ea19043914de5899622c26f1cf35058d36861629136858f378c163806700c237bc0058da09bc70b1c03385551eb9367e03380611bde01947968e111e3d1fbe9648492858f0b1c1e4800b078a1fbc3278d9e9b4b082c46b4d9f8796367a6d0c88100e6235a6cfcf2300ca3cc410488d68fdf0f1416383c9079601940318057004a005427387ef1ece3ccc7808f550b0a3dfc8338f191f4a104c79280cf24e221540588f630076070c383903706b63c2407086ee8fdf139c0328063004a00542a585791dfe3cc47a99067074615ec79190371e2e3c1c0678ec701c249c43ded1f110550b1e16384ef02250b1e00580611bea01841e284d3058e139c2bb85790fdd0b1e0308da100ca37940318ddf1b3e37a41e2805710ca27343de8df3088636946f582c31bee0b1c2e28e1b1bce01840328de511ae081c6f14e1b8d06180a163c865058e271a6f5c0b900c2035c06c8de11bce0d1c0de4da580c601846ef80b9030205d46f590791bc10b1e0308de906be36840328de500c6377c6cf805705860b1c6fb82a124390d7e03080651bca02ec12f825d04a237dc6f592611bcd0b1e38f87b30772003c1af835d241e0b1c44442c38b92097c38f87b30772003c1af835d241e0b1c16188898d7e1bdc41947ef9be60edc056d0670dbd002e0308569022a002c08980ad1be61ef61e280bd1e8d02b62b4811300160454056806100ce15a41e28e8b09f6132c05e8569078a3da2056c0ad001604541e280bd00c21ef41e2811300c213ec26592c91c791ef624b8e3c8e73163431685b2815b002c08a8113015a15cc3f788370e7204bc3cac6c5111902b600583c5015a26641e28f508ec3008400a875da2ee043a1d7c6c507a21ef441e40ad80c2045474b83c5022649fc74184fb06a6012426583af015a398c3acc5cb0dbd1c8e30286030b3a170a2e5c0bb0b8f1a2414c40ad80c60184707817500ca392c0e18da31b4a081c06a80ad01c50ebe03080890116376c70d815b10ad038e128805724ba1c8c4f486ef23d2172c2e380e301ca07cc37b909310661afc44640ad80ca0184725825100c6383c0ba80b900ae00840568451075e112474c81f51d221d643ae86ef0f2a038470d851723b60bb43b0400b822a0f14089806500c62224005927f09f6132c83290990792436c87090b9212e3f12870c0bd1ed1437604584a4a1b7044c27d84cb24fe436c96490d3817241047a081b9068e434a86dc0bd017602e424b9041230e06e4869c15f214343ec1218eeaa133044c27d84cb017a02ec05c80672132428424b9047230e06e40af910304863bba850c11309f6132c03390a1208e3d0436f83430cf61b92850c113213f13ec26592c8a133)) (q (ReplayFast.packedGroup 6 0xf3e36f8541079d15261e3844f0c9e15a405d806100ae0edc2628e2b03061b7c9058ddb10a6398c065c5490195214e34491868197022412880cb0e49213e3aa800901c6019c0308e6d1cd6388c1e385851ce1210e36f842d058d1d560058541033a038c004864f0dbe0f1427783ce84af094412b464f804200542bf85330a6e043c1db44c580c6018470483c71c1d0ede03083b71be50f3e36e84c50b0d095e12b8e4c83eb0f1403180611c120f1c0fa8e0e8733002407183c500ce01940308e471c8639141e38e4b03eb15fc36383ce80130f140338065001207d41e6839921523cb485f86c70c9e0f3e26286de87330e641e787550edf15fc36f4755879e0e6400483c50eaa1dbc0338843098e3c4a421c0bd092202e48bb81b88edf00241e280671fa640c23aac0bd079e0f1424b8491073207d401e80090016019c0ce87550ba236dc5dc876f22451d560bc80cf017a125c248806700c6015c3aa8efb024e3c1c5dc868d1ebe3cec229820b00ea1c1486187bf1eb202244274755817a12447f08760879f0e640fa83cd0012019c7ad908504120f3a327c021002a132c08785bb8a6e13ea1e7c06300ce3f2c4358127208e1b7c2c08e36873307d41e68009078a019c1e783990386421436384c4879f07d41e6800901c60f1405e80bb00ce008c4298687092618ec216822b1dc6433c11b829921d50e660fa83cd0012002c2a083c5017a019c03180250d8e172c2628fcb2206060c068820b07320f3c42c86050b8a27a432086390896102c7fc44c5817a1a1c6fa44c18b0a26621ccc0bb00ce005401186870c6e18fc1cc43cf817a02ec0338015004617ec320863909260e6611580a321be08dc77741f58012038c00583c500ce018c88a8f4f1f82060c1cc913f01a6111436383cf098240fc2c086df0c9e019c03290b70b9643dc10582510b76131484781f48c9f019c03290b7038641f22ddc06700ca42dc128805724761c7c044920b1dd1131603380bb002a008c34486370c7e43dc11580a321b208dc77444c180ce44fc22280631f82049c26043cf80ce44fc22280d300c63f041e78e110ad6049c44043cf80ce019485b80631f8202e40de81b90686055c4ea439980ce038c00491151e9e0f1426380e30012019c0318fc10b0a40fc0938469222a0f3c363823d8f762234006c83b0d890026071806700c60f241e58009047a003442984c51f65003611e83cb0792038c006823d0732123429a83c50d8e37ac36f43ad84a2129211ec00907960f2407183c500c608f432783ad024e131c7e243ad875a131e05e8755092d08f61e2806700c6214c7d98fd3180100261cc83cb0792002c22780e3078a02f4033806500c2015c2dd8183098e214c8538843092e2ee4346823d21d21724068820b0012378a421c44f0981131e1e280e307920f2c1cc84c710861234006c00d1ea5210e31f864f0d8e3d323aac6c7213d193e3278f52898f002c1e280e307920f2c1cc85bb089e02f426084971ea60f240058541098d13060c1856909de139c446887d0d8a20d43c484c10942127438ec1190df3151c3f58736898f019c03184e5098e1b1c37c8e91111916ee2a080bd00c63ecc7e28ef90d8e22342dd84970d8a20d43c484e70df321f415b8e870982194624d86ae8b771b1c24684fb09964382262c1270b0a40ba1ccc3cb0792038c00583c50732113c05e806500c6015c7a98ef91e56193c24981830b0a1a341638f111e723a8409380891bc50e66005854107960f2407183c500ce018c1cc91170d8e003423ac4fb098e13921d6d0d32101003600583cb0792038c0318fc500ca42e42a08021002a15a4273810f210208240e18475001a41040938ec6801b002c1e583c901c6018c7e28183222e1b1c03290b91b82370c22780bb02ae057c8c38fff0ca243ec045800d075a27a223ac5370b0e1b7c0af868921410e6605e849109260d7e2bf92c881c70f1400a802501c607c61d285c11e1e0e8a071c3c50b76002c38e8e6506be038c2b4844f00c207c46f98909085216146e28de101921d520f8ce650d8e002c38e835f01c607c40c18535089e01943ac839908ea10a420f8f311b52369c79f8f61011e0d6c006447580ca015c7538e9d1d3e104c2c28ea51d36023c0938de2873314d40f886c70eb20e64209848d0b0a031c0448183089e0f1430185c508ea131409382431e15131603280571bc63c6c106886a88eb019402b8f271e1a3cf478e812710864a3c938439987323cfa0f8c535078a018c7408efe81c70d7c38e8e65078a0dd432784751d4e01b6217846a801b094410580d100ae378c38f806d0f66038c1dc800d03e2483a23ac3c506ea193c1cc8f3f0b961b7c264919c8733090c791435f80161c742278e65078a0f2c262839906be15a48ce435f80c224241af80631bbe060c02b847508fa03346e2842f131511f637c847c88eb11d43aa49098112023c6e2841f1be11d56030835f00c6377c0c1805725f1131673286c7078a009400a83a7098a3c0c2648e7709ce272a262c025002a0f141d384c91cca1b1c1ba847109891c7673283c506ea002c0338025002a1c746f28f5b0d8e1d542b48471233a13244c589088eab019c0308def1e0e1b1c0318efb0306111406980651e5a0f1402b8d9f1e021c7c39287550f9e3a8c23e8f038cda1812751c5af1e3e) (ReplayFast.packedGroup 6 0x1c3437a8291066606ec96440a58012018c03380711f6a097c0928065215202bc01c83c5014a447c06981150e0a06ba08ac07104be002403180671f6a049406e83c5007202bc052911f01a604542bd91210306111408b858103ce43ac1a287430dbd079e03380652152015c1058251110d0456038825f0012018c0338fb5024a037408a91210306046412f807100ce0f140048039015e018c7da8125014a447c0698065215246a438581afa4e241d208bc06300ce3ed403290a900ae0b7c887825d058a216c3bf411580e2019c1e2825f001200e405780631f6a0494052911f00ca42a42a08113022a273408b81af06160b1416f88fc835f019c875819d221e0d1449e91a70679045e12f800900c6019c0388fb5024a0f1401c80af014a447c2a0811500ca369485440a580ce02f42c280a5092e3b8c2e880c720e1029605e8015014a1c22038c3c50f7a002412f80af03ce019c0318117024a01c47d48f8b035e3ef41218eb110721fbc0ac80df1ee11fbe031806700ca3e5c12883c509823f2c02b8015107205643f78f7123de022c0be872108823f2420f80a2907302e400a81b90142160423547ef80c6019c05d802302b23dc40be9189026e3e841768228835f018c0338f8b004a00541a182431d6206bc2e0873588620e9208bc25f001202bc0f380670f7a1cd401c80f900c620e406980750e0a48243f78daf1f520374080907b21e63d04422857b058244140c181168fdf019c0f3803901f201940318f97213a0374031806700ca3e5c069885500ae1cd403a8705241221dc859825303021efc220887b0fde107c85e487780c6019c0328f97068621147a082c10af6045c0c190c0908b02ec05c83431d920cc241cc25f015e0f1403384c103ce019485f8daf22051ef6057800901f20f1405c87bd233a06e429d800a8f7b02bc2c086df015e1ef41a1922c8f7b02bc12f80090f7a1b1c41c8125111a06744228876909f0b0492348459202222c362883f0f4a210e1438309067d20e6033806311b63f2a3dec3c5098302f405c84c10b0a06e48bb849083cf079c05d88528e8702ec762829a83cf0d1c0d741bb817214f40dd41afa5623d02057c25f0012019c0579031035e40a407c8ec100ce018c7be8065203a02ec14a82e3068221c4162903a835f0024057825f00ce018c7be80dd01f23b0403292c7203902be004825f00ce019403180cf0252079c3de8839015e05d47cb8fcb1f5214cc951870b0e1e1d3c3e78743035d20e612f80090252019c0328063107242fc7e591030f2f1e5c951483984be002409480cf007214cc0d5874d246e1cd403a47bd907214cc12f83cd0f7a002409480cf00720f1442180dd02ea47b2299c5690a65210e0338063004a00547e08eb90eb120e60f3825f0012019c0328063223e42fc7e580dd10720ccc1a08da124a120e605d82948f7b097c004812910cd1e5e06e87bc8eab13241d144c78a5e10e21bbc5331159079e12f80090252033c01c83c5017a02e40338021098e124424b87550eda4b2429c853d0a5e10940a78857114a1e5c1bb81e70e2a0a0c3468edd0416223a0f3c129019e00e4033806300ae48dc03a92a303ce1a347d441e7a422037441c81e70de11e5e05d80b900ce018c7748fc11ff60a0c06e92970e2a44b490881008efb495c951476d817a0f144cc931d09211d5605e83c5092e124412f8067001201943aa8ed108564b223aac06300ce01947cb80dd00720a0c38a921110551cd63b6806720c61c8e104906e898f131c271c57f1085131e12f8009025203e4271886684bf019c030800900c639b470580dd04be389c0918175023248443a684c70e463a2c2bf875501921cd23aac56900c2019c0318e0b02ea048c0d547359086375a391c56900c2019c0318e0b02ea0374091811924221d3406b81aa898f018403380631c160024736825f1c4e05d406e8123023248443a6872f078a131c74580d7035614ce2b58114898f02f424891eb0e26018403380631c16389c09180dd0636375c214877d1cfd11d604681c70ddd0c6e01f82838192026a12fc06700c2018c70580dd04be3d04199806100ce018c70583431cf206040328e47068e397c12882c5023a1cd43cb831a84bf019c030858500c6382c2bd8e8d03063a2c22280dd050606d429b80651c8e02ec23a8e170116097c2638e5f01b221149078e790582177a263c8530dbd097e030806700ca391c05d825104be397c9328e8e88eb01840338e8b00ca391c05d805702b2375c36f8089007e033404d88530e22397c12887be8507019403380611c8e018c70580b900424a940db81b91d1a0d1c1a185850306397c73c8e8b04a203641628445108a483c70b885b1c260532071c025002a14cc391400981c60a0c0048e65078a02f424886c7098e13ec1dbc539001712a426840098012038c0338061001639b473583c71ce1002e0718009076e0a0c0058541078a019c03186c708e9193e03380611c4a38ac1e38e268a930f1c725447d9bb60f1c6ea43999cba0f1c73142838012038c00580bb00ce018c0308057004615a41cc8755109e193c1418e271c1637bc2c286df03063a2c90584451bae022406688531cbe094423e866f046e3a3c72a861504550a0e32783c500c601842a48e091c4a060c2c286df1d0613bc14145498a921614363864f078a))) (q (q (ReplayFast.packedGroup 6 0x7c4071411b878a0f241e580bd026e3da41e283c9079604dc0f3811a826f02e4031853d026e06e47c0413780c613042128f7a82370f1405e8f690796018c75a87591f1e090c7d640098202018c065807100120f14032811b00720f241e58129026e06ec0d790e11f363ad43ac82830efa3eb20d7c3c500c6019402b86dd0a5e40dc0f78425082a3e547578f6f1f8606bc0448449075a3e9a0f7c06500c6038c7cd8eb51eea106c044828301be3f3c3848f8e837704dc1e281ef037610ac07141ef878a02f47b481e788d6038a09bc3c50796018c05e8025002a124407183a309921d647c78fad0486028c75a411b833a04040658071001203e41e280bd00c601840128015023604dc24880e31c1e0e8c1bb84c902dd04de00480cb00c6018408d8dc7007e02240328dff033a040403880f9078a02f405d805700460a0c388873d0f4e079c1bb8e0f1332125c96484250a5e105470490371c1a0d4c6fc844907f6037c0b984a5026e181c0d7825705da08c20f3c53d02dd046e03080cb00c6040403883c50eda038c70781bb0a661d64701806100c601946ff8dfd040e235a080c0cb00e200241e2810102360f2401c857f0af216142b480630dbe138c6ee8f7b1f8e3abc067812902f247d208dc1010196097c038876f078a37740fa41018196097c03883c501c61b1c3a180710196079c071c063098a0f241e58fc4819701c403380e301960f241e5810102360a44708857b1c36060c0f74291823601c406583c90796038c08080652172002409281750f2e07bc87d91450b9615dc36f411b84be01c406583cb01c604043638009024a00e407c83c509f61e54254883d09a21fcc08d875482030f14260800901c6097c07c83c5017a040424883b7233908f629c84d082030024065812510aa01c41e480e304be0f1403285690af208f40ba80cf03de42ec3cb810083df15a400480cb024a01c41e480dd089e0294273873709de21f43f5888d0a8e07bc362423d80ca015c821901b0306113c0d78de3204d032e071800904be0f14030823d02461b1c14880cb0b0a15e42bf83ae8197018403880e30012097c11e81230522193c2bd80cb1d0a0f1c74b40cb8012097c071823d079e048c148864f0b021b7c038844f0306002411e812301c6193c161825f052215a405d806100ae214c1cc82c7019611f21e7c1230522193c2c086c7078a228436f43af879e38b2148c0f9078a02f405c86c709f612a4268853b0a7206e4248864e847b038c12f8009078a08f48ce80f90952134429d8866847b08f4277888c847b038c00480dd00e2139c43e86c5106a1e2411e83c708861dfc2b4806110fe152c74281830e3908f6362883b0f760f44273887d10f60df444281178c824592071c25f00120dd408b86c701c6048c44683af04be1b1c00480e3024605d406e83c5007208f427d84b70522046211ec56901c6033c00481230839038e12f86c7022e0dd400483c500ce0194012801501c610bc386888d047a0e9c2ce85e70bca21ac44586c50c8a20ec3dd86fd07a219dc105820d201108f612f86c70012045c217870d06ea10c411e83d08863002401c84e70012097c08b842f0e1a1b1c1e285d0885f038c12f86c7022e0f1400484c1086200e4092842f09ce17463aa91b70f2910be05d8025002a0e9c2f3886b230e10bc2e889d088630f1412f84c101c61b1c08b83750176019c032806107a2392c71e87bb107610c42bd8e870bca49943628e63040e238a218c4c100c238f43638025002a13ec26486df0eb217047318243074a10c46ed40e384be1b1c1e280e309f6132436f8ec50b8217ea3bfc527093a12f23aac0dd110213ec2b984b705220292386c6c7078a02f403081251c5637743b784fb092e132496441ef906a149c24e81ee822f002408b81230a66035c20ec17503ef03748fc8118822f01c422183cb078a097c030811701c607dc6e481bb08d60b1a0fbc0b9004a00547a081b903e20d0c1a3806500c214f436f8ec5086210743208dcd1ba2374c6ec86c70bf603641288181058a023c6e585c5040e07da071c3c504be038c38647439d8a170430241e7878a079a08bc25f022e13241e2870d8dbe3b142e086c70c09045e1e29067004a02643868015022e0e8a386c3c520ce009400a83a308d2465c8ce47098e220d6c87146f59fea15d22a4c17501aa1bca161c06500c2152472241af817a1a342e581ae820305d406e91f9014a04046fb411b80e20f2c00480dd078a046c0dd882b019e00e4032872f23521c4c385828300ea3b541048eca8237148c03883cb0792097c00480b900421b1c08d853d0a5e14e40a78fff0512230445286c5093a394a0f7c7890979046e03883c90796019485c8175019e148c004803901ba02f402b8025023614c42049143011e11241ad882b0de61cbc39b86ef0f7207bc1dc411b84be01c41e483cb0d8e37046e18065217205d40678057002a02847758089115a2304362883d0fe615bc227811b1bc60b0c89890fb0fd2451a2e8c20920e510be13c820b13a10a4687c872e84bf140c00441e781c61b7a0ddc025002a10bc3aa41af8ede125a08bc41b0dbd04560ba80af81ba0462052c183023101c600483c5017a019c032806304be02bc03890a91f6a04940529069223e16142488497177219b42e8868d224643ac12a80d12546) (ReplayFast.packedGroup 6 0xc2441791790fba0c2c1bb86e7026248f2520ca411a4a290452d8eaf1a51296e3648a411c1e34446e48e0f12be1ad452d4a419c1e257c5208a671d5e351237ac6b50de9299e7078d190d96372435a8b7b193a24045314a419c1e290418f88191d5e13ec372876d04de119c2f5866a948329047078a5914823b141538ea11c1e34746e4895f053e13c424c808119a22dc403984711b46398a520cedd1d8a299c707895f09e2290274fc6450ce9290635a8dc90bd23a7c5204edd9d8a383c4af8edd16fe1ad43658dc91202328276ec2a7053e3a846e48e0f12be13c435a86cb093202047318b6716aa11c437a4e638d960a144808c8500e611c47314ec59c1e257c7628d1a9dab1b1c8d24ec58d6a1b2c6e48ec5104e0c2464f4ec5854e1f5c76280ac9da300244b04ecb8d5e126c763c4bf1d8b03e415e4675850e0c2433a4a5b96e6296c64b89018612069c48086da9d83117c2064eb9850a19ca75ac4b10d5d3ace14283ac9d630c247f24eaf854e0ba415c4ea7850e208a74fc3091d3d3a9617287a29d471f742874ea182120af20b6ce7b00a605b274dc5411d36183274fc6c90fea207c14391590ce611c43238cd8903b0a1c33947998f32207274ec28516e9378618f8de09a730c0c17f826d1a713a6e32286e29d2f1bb43d483829cdf37047378dd49d1f15043734e8d8a821b8a732c1a7067d257e4af8e649d170a1c19f4e858a8223ba741c5410ed93a063178d189cff12744124e7b814605b269ccd39045639e600d8031074539de36586c91add39be19382ad11161b9423284e10d5d399668985251a2139762ce86ae856b168c2d082b49cab157c23e4e538612209a141c62f0505353636586c91a99392e1428ef29c8f0a141224e458a52149c6b94e3d85020cda71bcd73093a356a716c5290a4e32c270dc091012e02dc8b14879801221e270bc02303aa08940624e138a4a3542708c093005236ba707c2a71245383622f894e9c1314ec085800a9bfb164c323860e9bf7062c0b4430184c60a62159c2ff060202541594df98126025418042b5856600cc0a1c1431b5d0ace15982b5006537de0478ff29beb06f40b54de1860202546f04df381860a623f4d1af081a1fa42724df1863e0d2a6f7c6cb0d9236026f5c6cb0d9232d240ac83f102910f621e843a9bcb0a1c19b4de384c608aa6f0c31f238e0c046efc26f0dc9370615683271b820b826eec2fd08ca1aba6e4c62f1b91376e319862f1afd36763178d9c9bb318bc6a24dd7855a0c9c17f4dd5855a0c9c17e49998d9626626e9c6b70d72304a6cec6331b39373629485251a9937263198d429b2718cc31a8d929b8f048427240cb8c6a032a6e2cd290a4a34ca6e1cb190a4a2c426e0c1af05f91bd618486f49b5f0c0c17f826d045536a6602852517fd369e31f93049b4b2b442928ad29b430a048bc4d9f9aa60ed45c14d3993d208aa600cbef0a4a2fc257dcafb0a4a2bf2584c19d0e391bee37d86be95e718b481e88d295e318d43fa49b386fa234c4d987fe93db1aec8e449e98b46170a4f0c5270a5235ba4eac5270a522c224e8c7fb0f3d266624e88fa931707748b6498386121b024b2c309108d257e29385291a3d253e23086e2926314a4556492f8f3220ca48bc83523b1242618591d68deb069c37a49018f4a494a47dc6b51dc9239635986c091b718d469b48ad95e214a457948a18c5a34ea44ec30b0dd1052e25a814b0a35222e19386e6910f0da422e840a910b00244ab48778d921634316885ba34216ca42ac6c90b1a18b4497475585161d5221ec41108aa10f2429ce6f0ae1211640787fb11a520e600489648fdf002449847eb8012257a3f4c0c102411f9e3188fe48f7b12c401947718c5a1dc23ddc4690ce11e5e36485930d6e22223cac59d0bc91df6230826f046200c420843978d6e1f9c1cb476f831e03c40a7476d863e1b9a3b5c76b097d1d663e484108eab43bc812856b21e11d0e638905b18d91cd601180bb04611cce8db86c48e470e442e1471d9306457a1cec39d0b851c360c380c487530ea42d947098c56365a353c0091139193e004894e8c231acc2fdc6c90c5a163430845df9b3a18c46ca45d181a627822e5c17d0e6516de06989ec8a8f492c47d43fd81a60ff223ac05d08e914ce31688e48a2b033404d44e384ce422a262c0cd0d4d079e22081e6898309a493244a58c5a16da1cbc62b072d11f62988e7a822303c4088446b8c723aca12bc19304ad119630d91be886309ac776442b8c2e108c21580a2885f103420584ab06c61342215c01b003a08ac061840a884b119c13780c4883b06d4464441ba2ce091a1e8c2ad05b10f3e19086e4876b077431a8f64875f18c42d843ad8cf23ff436243998686177a1bbc2a705fd07e61a983b4838f071c0fc42c78abe3cda161cabb060a2b3a148c291058618c469b42c39a860a46315862d1a710a0e3198d6684bf0df45b3407d80fa19ca12bc0f70a2907d61f789d883e312ac28d41ef8b5200ca0f3c35507f106ee2ec8464835f072c8de4137a0ba082c391411b81e248fa080c053013d038e04580e102f647ea065c6b70b16245c35f4071817a02ec31f90508013018c03080cb04be01c41e28025002a0404004811b1bf613047a080e3068e380c8ce84c91bfa1b7c12185c10e6a371a08dc3c5017a009400a811b0922)) (q (ReplayFast.packedGroup 6 0x14144af92031ab20a1c37d4505864e2fc435c88e4835f395404e8e771daa36346ad8d731c6e391431681af124a3b546c6858d0c5a1acc6618377103204c410b83938612259441787e51006143c6a8860e835f027476a8d5b1caa3b5418f8cc3061636343168e451cee1acc69990052406363a04ec1af054e027418f876d0dca134c6ee409d9daa02741c98819042e39542fd88250a0a1c0443b48f58f4e1c42282c3090c6a14a435986c90a09209604e8ed5072620942fdc6350bf61c0472a8cb51caa37ac2948e01028523c60988e7e801b1ff400648779afe480c6924845a4063272412ce550e0232dc9018c968ed70a9c18182bd042e03e43b545fb8612299c34e85fa8e0312742fdc2a70a52119615e80f90473452c362409d88ca206410b837702623b5472a8def0a521acc31a809d047233346c083090a17127442386e70fca48f211cc6350a521acc11c83090a0b20bc4018e011e11027631a8377026239546f785290d6602746668d81061212743fa88470f3a1f942878e8b0a8215ac74f86ea813b39546f785290a0a027465c45058cda18d440c821706ee04c42948e550d660c244b2882f0fca200c78486450dd6150473f8a7688cb3b541c9c3271e65083e2b286e283b30bac15c409d813a050e31a86b303b21fd44178877103e200c33982331e11027631a8529093a26cc6498945054e050c70886450c8e33241de8b6503ba0a148f087f710021fe43ee8769103e083c33c81e508d2179465086a90b52169c29e8daf006604c404e83931e261442120cd83240634a211ccccf240632820ecc241103e1fe440691e104723c220d7c2a71c2207646f0831f0eda04fc37288190aca296c23281af1c2d12964228f0883b3240431a8e5505da07642928dcd12be264c65189972406368c6a741d9920239546a68635056a07641938dd71baa04c410b8e6f14d21294359830912ca1fd428587e5106a191437585411c322092252cb57083707740f0cf3f0d89076631a8a731032085c1bb81311caa353435981e117822fdc47888f517de0c244b2882f0bf61f944018f0917be191429e92030dd62fe42a08287083612944128ef31e06010c0ec84710945078672a8d4d0d661ae40f089831955078635c8e551a9a1acc4c186b91032085c1bb8131127224d4651915f106a20347a387710a0a32549018cad1e6a1c040f081d909462bca7a3c7df101a143c7848d518a824052539c30b1caa353431a86b314e62f04184917905022cb2539c6b31caa18d46a686b90d820c2435c8a73061207745ab4a738c6a3cd2480ced51caa35442928d691a9a18d43598925195e29cc4808b8a924b0a9c6f0831f0eda04c437288190a8219146ee821709363c24492850e9e7f45ac8f04f3d8d7e20d479dc7891d8d29de53b8d83034e0c247854f3985d60aea79ad04f19553cce17591a49e630df466a4f2d90021da48a94f0f85ca3c3a795c62d051601f48f04f2783ba2e32792c8010ff21e9440f83371e473b6c3394143805a050a78fd17905022dd278ec30922f240141408b969e370c2465248db8c5245dc46d4f19826205a2789c3f508693c461be88fa9e1f042c15d4ee9a3a61dfa1d4c2870cea15ac19f42418b1a19cc11a824107523c223b5c76b1e1112961fa828706121acc36d877b0496026440d882d0ffa129430583751dd219d2732c28706123992786d0f51cfd3c2e3fa879d1d15364e3178d929e1316343074f079e0247826d7d1091b5d3c0e36491a111a53c063bd880088370c24143841a9a9f14a42928d4e9dff14a42928d4a9df714a42928ce09df30c2414391591ddf34e419b499986fa26625b7c90116dd3bb61438e51a00a1fd41858e509dd71b2c3648d769dd311a421a4ee58dc6137c2f2450b9d6220b42c6850a9cdf37346a68e6e9dc7164c35d86471dbb07b42e74ecb8dca119c3734ec58ac6100428e475988c21d62240c48101893ac629286cb170a24045364e9d8c5e236a541cb9b12022a0a53ac5290d6a29d25c7c6b310ed29d653a8b8f120232ca737cd5f195629c47378b8694d3352c6518b8114d239be35989009cc71f842b749658d9218bc4b242b59caa4aa415a4ddf8d623f926d1cb8106120a1c364875b1a621b142b6925a9a731bf43d04a678d6a14a47f24a418182124215ace0f056a0a9c52088b102ba0af252dc31f1032377c1154a418c7a17d469c47e18c8a3a3215ace0f12be0a9c52087e1056a378418f81311032377c11581d30eda1abc2a0849b1a3e299c287475b8d620c243fa881f0f3a0a1c93392531de619cc8bc86b902ee111c06b864b0eb51f8e92f8bc28fc329041538dc91c1e257c15a8de1063e04c440c82171bbe08ac0e982bd02ae0d3413c86e50c8a1db4357854109362efc68888250fc61f8437e86731acd1f863f087e3106e202c35f86950c1d0ad65208dc91c1e296c68c8d25193a1b2c35882a71d423844707895f061240444238e6f120a1f6c15a8eca94b71b2452086b11b92383c4af8a5b1d623252698c28b07592efe69886c494cf46643f04a5b9482372436482a71d423844707895f14ce24cc15a8da314b62efa6d1c2a71c223a8449982b522be34c641a87891d95299e3588e0f12be3ac252dcdc10d5e13844454a419482296c7578d3294b7290468f8e771c1e257c6898dc91a621ad424e8c991d3a) (q (ReplayFast.packedGroup 6 0x67448d4e118af6241c48286e30dce4afc13a81b1155d374e2778c1893a7374c4e9433b86120a1c19d4e0f836a2aba701c0a7069138061928323018937d619186e504d2490a6f7c54f0b0d013e02780809bd718846f4c4310bc9354604980911aa1378604880970875147e04980970a3d3776225850920c1370618683369b5f149c4b94da38252048c7014d8fa3fe1c1a6c4ccd10a523352158c2b123b5361e25883729ae305bc0b581051ae135fe10e82449afb152c79b4d739dee388c7fb8de8895b0e3c25684d09ae3024c0194d6f9a3a14a46994d51816637d26a7c19905fd32562948c94924b05144924d4b895e1aba28ac0430a29331615382ba99870d0c1bb4cb7860e499a659c4910d1d32c60c891da992f2e0c0f68d5486df0dbc2044bfd8d52170a5f7c3091c792efe8ed816895070a943574a77880a10ca0a0c1410a3529d64df86ae94e7041415d4a69807201da533c8030c1d296e0d392529307260c7198d7d20a9276e0828032937f0aa41558032855f0abc4df49c380a649f23cbc6b10f2d26662578938930726644c149bf856200ca4d9c4590921268e00488cc93430afc15e82a505d5267642e82bd055200ca4ccc20d040e390a4cbc30d060a1c724c9c10b057d260e84d8d7d1cb5259602a83a306cb0a941b240ed81da03bc35749398a62146249ac1bd02cd249625a851a920311c46694417882e1b7a3b5c49d0a4e2402306c58d0c1901f6707807d0df6027203ec2a70ed601f2464c6750ce5206e24e86b91e791dae3b586bd03b11fa676d83368fc71acc3f3476b813a1c06193922c8ceb191419a447d83ba206a03ec2a700f90e6618f89a306990ad62aa88ee80fb01f415a809d073211f43f286750df70c7c9164675813a13b404e83991d3a34a465087e919bd11f603e82b51a390e662a5847c856b13bc04e42418cf60cd209fc1dd1e5501f6708809d0aaa0cd472a813f245a1bec322830b063e13b427786351bde1c0403e8ccd1b0234341848527093a3c4203ec09d1c22155409f86fb066a1914916830b063e13bc31a8701013a48b4277863509da0c7c19a86451caa0ad42938241197233dc143807d0a650ad69018e55013a1554916888b09de37bc31a813f1c221bec18f830b066a191435982b5093a1dac1cc88c908d219444a2867513dd0e660ab839905750ad61208cb9056a0a1c3f14701935a32bc18487010ca235ac4648287033a19cc69c833a92033a8c41748e59e02092a46dc09d10ef14dc36f482585d20d2a3e5c7c10f951fa618489988fcb34a42938d1c827f0cac09f82fe8fa70ca43adc65f0dc91d661be8cd28e03197437146fb86520bf413786e88d83067446446978c8e050a328c4830189182627283bd09f50276153809c8bf7149c5fe45119d821fa2285c6af03df169c0f74147828e0bfa282c6b909490e2e1c584d0894b1634316898a890314a45c0409d924602721c9c62d209d0ad61848cb8844b1ddc3ce41af89623efa04ec2b5013a06bc1128d53056a0a9c1c98de1028e35b48d282bd05c603e492f8c0487270ad45c882b51b0a1b2431783931ada149c65d89c3137e0bb43ad8d87240634aa1c9c2a71382051c298837706060cac6958ec51fe108960d7809d056a08946f081471dfe0e4c18f82a71032296c0e98bbe8753194425f4393856a02741128de1028e352c77f8131063e06bc153881914b6074c8d282e317e6457c41a87df0d5e1db424d923c844b06bc15a809d044a14a435882b50726331446d8e551dd62a0a1c9c5290d620ad4364862f07520c2424083271bae37540988147042e1b0453a86950d2e0e4a240c6b10d9218bc4b287db20220a9c72a8bff093a3b1a1d4ced5056a0ea46eb81470e0232ca1d4ce5519660a9c5e286b90a52127435f88350f1212fc07c8f38844b329c1128eff1a2a051c6eb8bf322be20fc3d2830906ee480c1858de51ac108966538d5f0d9218bc1128d4b0d623ac2112c6b1028e375c8088bf2835f027476a82b51ac60ad476a8d89054e06bc6f08131028e35ec15e80f9015a1f4c3ee8e831cfd06be15a8ed51b2a18bc3648d890a521ad4663830912ca1fd43f2879d1caa35ec24e81af06ee206409882170a2239fc1c98d3b0c12480c1d48d96835f0c24185917905022e7204ec09d035e12943b685651bc204fc049831f0dca395415a82a714b620643ac8ddd0046089427089db057a37046c9815d02b61b7c3219295090210d45ca8c0906ea077435c904c894b12940d78e55013a39dc35986350a0a0ddc09886fb061217ec6b789e10a1517ee40c82170c6a2094293895f240635c479385fa904b16341848819042e18d4359882f1006380430746fb9032085c1bb81311caa32fc6588527093a3d1c7ee4505864e395473b850506120c9c18586350d661bec412920312be3c7a412cd710a4e3c7237dc3090c6a0a1c3f1852717fa1ae437d47e38d6645e2282ce5519620a9c15e80f90fc5129672a809d1cee355c4ce89a10c6a14146f0831f0eda1b9409f85650c8a276c6ac81430a46257c240c31f0dca378409f876d0aca276c3228e551daa0ad41538a5b10321d641128217057a12940ad83750c0a120421a45fb9e0e206a282c09d194a3c6c31a8d57035e395473b85051032085c68992031ab20a1c5c181dd1e0e0912282cca51caa0c2c1938bf10d72) (ReplayFast.packedGroup 6 0x129e25380129d8f1ebc3d44685819a1a144844ebf830202ba243c0d3090d380e3168f029bd7159495f4d7f8bca0ef43024a7f8d763b7253dc2e914f529f60c6876c94f70c7c76586e70dca380c6f84a798cc2188221ec30d087929ae26f8e32887b1b34182917885ab1794269843d05aa1aba508c52105e213924ffc1dd0e7110f613887c48807100c4ff917714b9100e52e863b14f610f453e84031d7e29e450881dd050a1ce4400877b12ae28cc04e89fe92af0c1c6bf48838d5e17940e6c1cd04e20b540fe443d94fe0dd44ab85a50b52169c35488ef1d7e29e444181eb0bde29441be8a5d14d618fc29c823d0abe10f40288107006529fe4ab85a514f63afc53c88d30ffa20ec2f686c514fd255e4ab85ed14fd255e4ab863f14b9255e75f8a790cb628440068a7b0e6a23bc4ab81cb09b217924abc7870e6a09b432d88ef064e37ac4ab8228801b0774006873888073afc53c81eb0c5218b43188a5d14f629f42d286570e6a23bc3c3840303323fc2762d1c11d830aa415c4ebf8bd217ac75f8f4314b93afe3208a5c88cf0c8446183cf06960d24053c467014d3ac633086e29d47159c3734d4f8326353a74fc4af06dd19360f6864c9d17016474540d981a2035406c8e2a9d17016c02f8e0a9cef14ec268413b891a04ea32bc6570a0d39be063807882ef05dc06b87249ccf1aec0f6827c8e07455c18687029c7b380437341ff839a07fa08cc0e1023138de88882289c6744448b74e19806e01da6f3c0c1092509ae00c826a9b470a8c17a4885832605321d2c8851b46379a135c02f0749072e0e5826b03f938461f3920688a7114c223856e910318e4440405d80b601741664e0f8ce2079c3064def880e1cb228dc52b0a9e146a139c273040537b629682c69afb042c3d149cd822213924e5c6e30abe272622f8408938f0a9478749c185c61e8a4d8c2e3200d125620c84949333157c4cc498b8fea23dc3ce854122fe0ce24bad1650371255e26f9110927b0ddc33f826f0c3a11843be82310062473c205491d8072037c06781391b1e01da484c44906b60ec247ec0df02e604e20e9c22d0452074c30f411d8306047246bc3ef0af226ca442c129024e3bd2440c59f0c412196484868e8e6b196431041f18a5a07c233bc0d100f1039607280dd097d193615182c88ba7033c0d4923900ed11d629488528767019c03184af0abe13921abce430b9239b20f5c8d703d611d2146d14b0d7d09f6151830d059107ae13e89c70012255c0f585f51382162c35b8635131509f60f580090bde255a0f5c5d313820d5c0f58645139600244ab85f1139a09f46be88fc84fb272c1ab800912ae17c44e685d3138218c40f586450d721afc41a883b0ff21bf4339888104fa193413c820720c509f64e581eb0c8a18c435c86bf10761bf43388673051a00241ab85c510ca110c13e8353230a0eca13ec27d051a1ae435f88330f0220d43fc8631209a16c40eb81df040e1a8c2c789d30599193639c86611391174e1ab85eb11090d5e1ab8475939a0024278895686af272c4e381eb017a02ec33586450d6e002435f895710761bf41ab893d051619cc314863112ea27041c883ad8b3e170a1abc1eb017a02ec33589c70d6e1afc41d88090c8a20d46e990570b9e162c4e0863910661e0447e86a30592165435085d30fbe0024303830b0dbe148c37385410abe26c4286844907621ec43e083fa83d737b40f58357138e1adc35f88330f020f3c47e90571d9a0b24151891d063e1b921abc9cb0012255c03280670bd6270431886b103d6219403080570bca0f3c2c486ab0b4a23f437289c90d720c2c18f86c90d7e45b4579891d0e6a20d441d883303be0a8c37e878105720b2441481cf06860d0410381e9041249ec1ab80e51c420eb4339847502ea035c99a41eb80ca019c0f587951382272c00489570be227347078def11f907ae4e5893d01760a7443289c70c9a19dc4e685fd0c061adc2d786bf107620fc37e87a503d519363268ded939a19de74681128c9b271c4e580bb053a019449e828b2146191c4e4800912ae38444e0859f0c720f9c2e141eb80120a2c033806300c2015c0f586771cbe3ea488383ed1e820f9c3269103205243dc0698175024e00f48ef46778012018c03085c90ce619dc7d78e670dae0f9c069833f21fe049c1a98dec9c231af42d785fc9c1f02ec14e82c10d7a019403082eb130537be033806500c637bc2f286ab05c20c2c362883f1c520f3c3d2891d127a0a2c18283369bdf19146becd7d127a374e17189f09afb18c4362828b200516de22185b6822b048c08a460d8c5a1832609c52f1d892bee3168f0893ab275457d477d8c3a1df2469c62d11a52fa63208ebe95e314ac6be49258a6224924e9c05b2125269e36489a68e5305f48004437832a1ca221ac4370dba10d2243c3cd007a01da000c1270b6e0f2c8d4882b001e000424349058d662bc2241c5550b0d06c60d884830aaa2412483c52b1bdd24164e98586909b01548da810e902f2134371448397d212342418469120e24149168e0109de2f2460c86c510761bf46094655902e195260bc6690dc911fe23f86e89827456460b4aaf80aa0e8a4e9c53517d106c66e98aaf1c22305c2bd86e70dc609d47078bc9061619140ce8907120a06c43338c1323b2274c41d86d70dfa19cc1458b369c2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44a2cbc06700ca169433085e48b2b16542cb4e3780ca018c7a982ea8c4b38047d2461fa41a340a137c61f0c4a09bc71b40f781ee39ea3ccc7990ce5255e1978ea28cbb197470086e48e1b024c38645178ef6255a289c3531e7e3b1c1c142b18a2e0ac222fc51308be0dba158c2b105fa476a17cc56b05f13e7e3058f1c9f131acc35a8d629bfb0d4c20bc05f08a2487a20ac415082d368e7cf8faf0c163eaa337c66f2049306e60d8ccf061a320a14dc3450535363e47e8d8f00e910c621891e305b1109604a842485f3110406b8f3d257503d60c882f901e91f468ec87d11bf91536295854d0a391c760ca812080eb00e4067812900e910e67ee928b121110ce461832105c63e22080c535091a10e408084328a930e443014543861a420c733450786c2160c1e142898cc2141a127c18b1d45023618682a322be1c740e78835107e048c0bc80dd022a1e2c3d2921122ae368c19b874d011a093c14480d50a92150c0d54ff583163dc27f9c30d1b453fc607a91c502993fbe567852915a53f965bb863116f929c6536862d14e13f8e0d38abe9407280c58a4fe193f62b2c0d38ae485e322fc26d82f11e6d3f7e32c8ef49e3f1ab478f45838aca160a7e9c1731fa52076319881c9e6b4cec04e491d82e62472259c3711e6907ce12e81f2880b101425949578c5e255a53dcdcf14f501f62d7807c9fbb11248304f2788863c9a1c5c539071504ee31f813a9c33031c70c4e6f806e39ba24ac45509291cd631b873493bf14b44ef481587de48c232bc6370cad05560c781548e53017c39441438d92050a21bc6b11029038e02d80e28237046c21b46978d921a5a759c6331d6529de2978a768df31be405743d387a64b427e9c0c9035504660bd81189e9b11547a6485f90be447a138c2710405280e50181a715b13c262b7850d08d20fd47844e638fea11c43f68e631dbd165e2c585971d2d158e2b192be8cdf19bc81c4fcf834e279a0eac1fb03a93f2635a8e569e33400c35f450f893a3f7c28780f91e313f1e1e38fee9cd3153c3714e478c66391a6f0cde11cd13eee81c8fbb024e39d22b0c56102813e1635986b519c93a7e74f86ae9d5716142484e4d80aa3932119cf8504663aaa16dc2db05ba09c40ff4fc38a464b7a7e0c26705313efe80c8f93024e390a7ded09105de42927d9c2e5200d3ec623489069f5306fc6b94fa78c824c123eac7d5097d3e967c486e6875b18e41d64f658dca18841858f649f431b3415188289d13157c2578e889bdf39143548dee9f2b0fb424c40018886000233fc67f0dbd2476094891c8cbb3804751865c8bb7176c1394f8f8ab23e2e33386e29f130d2c1a480a70dc92ad618483071569097e12f8b769f0b02641198f8504863e7a00dc01b005a043a7c3c271260d07be084810503dd3dfe02a91b084bf097c5b84f758cb20f3a7b8d2eb0dcd02ae3d88707076202ac03b4f6f88aa10221edc3db25a1088e22582229e933d24221906a8f7b08746fe40ef81de1ef23c7c60f0f1e0bca7aec0eb029d3b9e15082bc9c431b747ae8e1d9dce0af2480c9011a4d15462a88140841b396c87783cd21d1082670e820d1c42082480b420d841a081c70f4e1da0163874105900884af0bec12b48e591ca16ca7b3c63f22c90e6e32c86e4847b0e6c11e4f65842e0bca777ceef0ce534e6143833b1a7219ca7b1c09708be4222158c2ad05613d860c381b89ebf069c7704f5d871e0e7c267899c9bfb18ac6fe4f5b8c8e19c27aac019020a39ea7a3c10d1d91391620391d49c2739147098d5a8ed71ad43b547758c66191c2c98774830b11140c287be8e8f03547a3404d809a3f8a38bc445019a142409c874723de1f1c38b83f9000a026a0f9c2c503e53d4e15282e09ea300f41e68f129e9f01649534f4d8826124a7a4c3cb1e253d1e12a871e9e8713643714f3f88860f1c9734ead86c23ab279ec179218538561ad8e148bc317843574f398c361aba79ac4610c32435a795c44704c21c7a33bc20b0ced071e8f481c69e4f0f1c7304703860a1c0a78fd11104613c76220835507f5096604682590e3d3c6e3d989089e27034c03c4f118b920d4c22883b89e1f15ec2724ead87ae06ea448c63f11213aa63648f0e846f13543574233846e08ec1198eac846f3aa411b8f86828314c40a04f0f8d961b346324f098a7a10ca6d7cf8d1cd535c62f28600917722ec4f949278a522a5245dca99034e2a3a07ac0f5029922be1748c8491571ac48bc48a7860a0a8c18691dc91471b34364892682cf0c1c10e82870e0500ae8af91cb22ad007e00f80910056005c014852302ce35c445585251145059e048809324963c240b388a70a52228e45188bb115d25be6d7896e9e13492c00f80910056009c00b8029021e14c46b84f07a482354242ac6b310a9299e10e8647219926ae04b809513551dd64ab821d14ce1dd2781c633200938c610e87029c3748d48ab4de1a05a049c7d84dd18c82386c1c88de09b97373c01a4885910a38c46e582331ba138c611b823b1c6102d605a80b3006a0cc2726c4cd074d38be3dc81769b9f025404992ae910b373c71782431c991cb655f8529157512ce01784b30e5a221428c4b19960e14a458c4aff8a522bfa780cabd0a4a2afa77bc6c90c56499a77ac55f0dc5208e35888229dd718c43394edd81ba0292765d28f1211) (ReplayFast.packedGroup 6 0xc14a80250d8e036430080cb0fde018c0308021002a069c0f584f30046043c14083a4804701e43f780cb034e07ac00a802301760a5429b8f051ece08ac051806300c208cc093888481b301e401286c70bea18f44d086df09961d5203cc7ef01b20094363807913c5036605d829d004a384436385fd01b20bac15280bd00ca018c1d6866b0ec202ec011822b0fde000c14580250d8e0bac714811d13d6299c496411d8fde000c081c6c5107e1e945f740d98fde009436389ef00f31b1441f87a500060bac152806500c601e2065c0cb09e221e2065c02505d61fbc7148873060a1b344468879076621fc274887d0a4e377c433887b0c5245da03cc76117dd000e001886a8077191c40e4003934613b44d183ed01b21fbc0f581a7017206f44d1806100060f9c712400381b21fbc0f581a7017206f403c888f001202f4033812500061d443a987af0e7a1c1c737803b1e2e411c8208ec31212056c8258fdb125205ec070812c807700240338f13000a00ec807801188860ec2001c0d90fde07ac0d380b9037a0b1400481030196004400181c31e92404a065c1eb017206f43f781a701b2032c4d183e72019032e0f580b9037a1fbc0d380d9134613a408188710a0200ec0f1863501960ff44d28db10a521bd2081c9a300ce0f9c81f40d98fde07ac0d380b9037a0b1403c887100ce0184362883f0f4a036471390471ea21c14900900f038607cc81940d98fde21c401280610d8a20f43f9873b03d6069c05c81bd00f20364715812f01ba011c79387b10f6a46a40818fcf109e0472081d1eb0205036601e83530fde21c44d180610d8a20fc3d2883d0fe607ac0d380b9037a0b1403c800900ae13a47a485730aea060c22786d90a52398419c833f10c21ee412e80d90e490b1600487ef0172019c0328061034607ac0de81a7203a387c16290210982406c01e88cc89830f9c4d142c587da268a0d1c4ed134504b627e813880f31fbc033806500c604b47cb82c5034e07ac03c844f08863e742bc8f9a80f301940318061025a37fc00487ef058a068c4d181a71f0600ec03c870f0f9e0fb423c8f9a858b21c416286b70d7e20f439d806500c601840968dff00ce3e5c00480b91eee04ac0de9233007215a449b8f9a858b140446e412d8a0223744d187ef025a069c162412d90e21adc35f883d0e76002405c806700c604ac096803909823df40de92330af615a47e58fcd088a1742260c0b9004a21c435b86bf107a1cec096812b0072172447081bd0af648cc4d1800900c60f9c4a28fd51f8a3f5c22784c11f5a19dc38287af1cc1251605c88710d6e1afc41e873b025a04ac01c88e1037a15a4004893788861742470c9a30012018c1f683e71f023dec466c3531e9121c647184f113451d8618582e08eab002449b84fa8a030024466850109e2238a280c7ef0a022384362883b0dfa1d54322881c8eab00241d986c5107a1fcc03380650bca0cd474381eb0a821d544a98ed91dc11d5603380650bca3a1c2a0833503d61fbc362883d0fe613a44358fcf11a1193e0cf8dfc8a0317bc4d144a78a02129a2a2c6b70c56191c78c42398e66279a012c239004a1d5443e408d860a3fca012c239004a023444642c589da07aa128c5270a1d0236046876103d502366b287ef0472219c43886b922be20d43c482c501f233144398305011a0942162c239015a0ecc43f42518a521afc41a883d0f121f7c3f983b310fe1b2c24e877f24ce0dd43148f0910f508e632787ef0eaa25144ee823904a23594479425190c2018c0308db700ca3efc1e2915f107a20fc3f987a51b56113c27683b303d626540d385250a8a3de47118575058a034c128833c9b57457c41e87f309da0ecc0f58f5f132908e63f789dd128a08fc07c864f047213b40f585291c763f3a0a3c2a7028d31ee1538f70847315044ee8945047e03e4031864f00ce13b40f5852909ca126c11c4bb9858a3782128c25104163d3a4eec945004a1fbc05d80b900c6018480391a5121a0cc4496830d1bc125ee27681bc928b02e40de876189da193a3aac4e90c9f00943b0837512f6193c47f86a68c9f193c4a280f9107200244ee875510692776004915f1aca23aa3aac789015a1d524bdc02510721fbc05c897b037923fe08588ff1ced25ee0ce80091aca23ac8af883f0f4a210c4b089379ece25223b0cd65004a20e400488eb0d721afc41a8789126e1d843274937926e02e427381bc926f018c0308945126e193c2668e6b1f1a21e24a2c06300c235cc43c4937804a20e400488eb0d7220e400486bf106a1e243b0c77f0eab0ecc4a9402593ba02ec01285ed053a24dc05e80b909de044c0de84970a8225144d140258eaa17cc49b87ef0172009443c8bb903d6044c0de8dab034e150472686e30cf613ac3b0864f12f640ba5dcc93710f202e427a8bb90cf624ec11f8877036d2ee605d80b917711d5605d80b90eaa2ee637291a506611d5649b85ff01760a743f780b909de21e40f58bb9022606f42a08c7b0eaa417a4a2c1eb0fde1d563aa8ed09277008400a8877021d24de05c8e7b0a8246947b8493381f202b244dc06500c2260a3f7c7ef09e213b4274894503d63d0449b8e9111360ecc49d849d0a4a1fbc278894500ce018c36288351266150427286ad1e7524ce41a87df0a4a143c29e89329d8f18ac7ad4e7b89f2)) (q (ReplayFast.packedGroup 6 0x3c641458b68817b000c03c86c90d960c7c6fc80bd0196153c2ad855919e61b9433280c481971b2c06580d919ee1b246798ced017a150403c831f0da21a4c36786e50736191467a8f190d7e09e441e834d0fe606742b840d9800629ec03c40cb8abe02f63b6807881733cdc08888be80f31b343648c3d0d9630d474486cd186101c63d2843680cf05047b840658f3615d2031c6e70dc60c2c32282f30d46183a030c63f2321015e36591748043061c0ab81b6802b000c08489da801316946f486268007019403380030042018417482bf057213d4355811d0012466c2f24009802a018401084f90012257200ac00300420ba48d280b9057e018427a801521da06d429b82b90b8a015c4838fd102d6018c08b80a280c7171403140578006008417482bf00c213d408e893b0d1213e405e857900ae124a031c00300420ba415f806109ea047449d868909f217fa030c02100060ba415c80cb0225015e03886e2804b1b342c586b123b2499c41a87f91f4212e47ab402386a60e02010c02511c6008c46289a30d72008407c84e9026e2342010c0250346009447189a3078a21ac010800303d613a446880790682008c462915f106a1e2435c885902f63a3c294806700ca018c0308057237211d409481231bfe382c70380d908860974717417b8d7204de361813680f307ac01288e31346008443584e911a2000c0328063047e06741a282df118a1ae403c41038d261a741464021820613b401040cb8a82032a010c10309d20082096c1b9069d008601288d1025a0094010849d026f0ecc46a402183d614a401181370d7e20d43c4800300420d3c0ce88530a82032c3ea41378d722312010c3b300461b1446288d5106a1ae436187df01f2223c01085411cfe11d4098819d026d008600183b301720084373876d0686476c09bc1690a7a233a096c02511c504760018021002a48ac0874103934600960128839004a04740f586a70a6e040c36f411d804a4a74004802502064c144a441038c520024012802311d61ae40338065020625848af828510763c644048645023a18e43f58ee30f2a257208ec0250c09040e004863d0c6e256428287ea80f311d42a080cb0575009601288c1004a01e429e898e804b01e401288670a7a21ea012c4e9076601e4012853d09da07ac01188ed22be20f43f981030a46000c0ce81610ae2150406586e706860aea081c53d12d614f44b8915f106a1f7c41986b90d62000c24e8103054e1db48d9854111e1040e3c087890a7a148c0818fa11221040e08e81ed1302165c2f590231309009627680230d6201e429183c50172015c0dc802511261ae48af883510661e243c088a9114a215c44b80ad093a1dfc07e80fb1f4204740e4835903da1bb445987a90b2e0e0c2c688b880f313a403c40bb9c4639cc2b58e7080f301e401080150176043c15e80cb80ce018c72c40bb80f2000c01080150196150403c84ed004a0ecc0f580b9037202ec18588671126230435c915f114a20cc23a8781112e22a415186c302460b2a05dc0030dca191436f834d0c5209e433f88c111261ae478c88bc804b02e401083b3029e0094001407989da07ac0018079033a02ec0818e290eda23cc48685410471040e05d8079033a13b40f58003025a1ae48af883d0fe6040c74184748207000c18f8102825b000c0ce89ad0a520c7c1d981370dce26ec661854102623c3205dc07909da07ac05d89ad025a04de0018529033a0ecc4dd889b068a1b9c2a085710fda1e2428180ac825b02ec49686cd09da07ac4d685290d6a000c03c819d06861b9c2a086df0c520c1c47b40bb800601e40ce84ed01760d0c09681eb0a521b9c2a087330ae104b6096802311e504b60f5915f107a1fcc081c3b30dce26542a08ee08177000c0ce81eb13e202ec479915f107a1fcc1d989950a4a15c42a086e7068a226a05dc1eb0a52000c0ce806500c2260c15f834501f23adc3734079804613b40f580bb0dbe04dc03c888d10fa171c35c85290c52000c73e8ebb10e501e627680030dbe18a40f580b9004204b403c89ad0a520ecc4dd86cb093a040c73e91db125a05a407c83071f91040e00180bb06821b9433f829880f313b400186df025a008c09b862903d60f1435c83b300f22654365852524ce040c13c83410dca191433f8f191351040e0018e7d060e245203cc3b322be20cc3c088350fbe1e2435c80030dbe18a405c806700ca018c03080210a5205ec1a68e7d0616476c0b4889101f202b425f820900f2218c48c89b709361a9424f81a50342040c32684e50592073c20b86e1024e3c641038e3e82f7000c36f862904f20d0437386e50a82191433f850f1e3226da09bc90d11e6000c36f80bb017200841d988f9026e476c1cc82991cf904de0b480f91d2202b2096c003017602e40108df1069e0ecc8ed88910531047603280610d421a8c25f82cd0246049470f4103854607a418982c881b33c9c008835d0979032e08789c080f3019c0328061026e418c72f82071c71009618f83768047374c001c0250d8e000c0118e370616171417582c10fde02ec033806500f220e41f385eb0bde275c14e89ef05162fbc77c81dd0f3a41b483790530eee3cfc23e81c70f6d01e600187ef004a1b1c71b830b0205008e00180250d8e036430080bb017201940308295004625ec10440238176) (ReplayFast.packedGroup 6 0x1ffc40087dd0fb61da428680ad0a1e08541fa829b024a368a02bc60500ae33a4672863118660c1c6708f8503d614942778ce283d707ac64340578c0a00247c28057046507ae03c8eec83c718ec1444057860e015c67a8c89050e3ecc5e98e31038733cc31d81c2828307ac39c4057860e149c11c8057192218d40a08bdb114e342c31d917715d905061728527093a01e40a08fc880af078c293849d04560c1c03c8631105e48d41518acb1d4e015c10191570c8a0fd457582170c76188a115c1e30546149c8bb863b0456080c647422b8a4e01e41868f0283c701e429383070c62211c3ed849d0456149c183863100f21fd43ce882d0ef212745de88e9154a3a9c143805722ee1914226863b0dca1b8c5ec830b0a820874701864b0676078c3b542398a4e0c1c03c8d05191a18cc7764233987230d461f8c1d0c62149c03c83091dd908ae3a28ea4843f339c31d917715c1082615186750f1d080e7b5814283d3141459f41e5a2ee2ada0f1c24706fe43720e4c30500f218ac6ef8d06838745dc57141a380f2377a099c0790fcd00260018f85001204cc0f281d319b6334c4a68c3119a2335c0d18203179d068e293849d03d20724316858d00f2078c35d81c30c8a1b9418581a284070b9c23341e38b26078a0f2c13300123e146698cd119ae127429381d319b618b47d981e483e70ed40ee828103d7145c40041e5990a30c45e781e503d317b466c41e5860a0a8c4d341d38cb2052e31b839b0dc6036413681d3029638ca0f1c2a30d7620443ab880f1d3505ee0ee8b68828303e43d140d9a656036439a413380123e1403c8cd319be30c46688cd70a4e12740a08c85039205ec32d88ef0f0e04cc1e785410616336c5e7858d0d721d5c0d1c58d00f220443c681c30c160c1c179417b8392127466b8cdf19b2162c35b817b19b6070c32283cf03462f3a0e4c94d054606945e741c380f22044407821d15f505ee66f8cd90d6e335c2c5849d1eea2f3c7d089168283000c669852719ae30c44a68cdf060a18044778787033204cc66d862d02821ae45e7832d1bd60312099c7870cb6169432b91830296220a004cf8500120a440e18cd31862336c6688527093a04cc642817b00f20ba415f80f91cad05ee00482910386334c6188cdb026632144a6817b0bfe07242b281cd800618920e4c0030dc6199c71e413399a2335c66e8f85039201e41828cd10a4e211c3f98e03039a3cc40998541039f3f3c526413399a20c142938e03039a3cc41bd8b8f009201e44179235105a202c4a589470dc6018c3228221043e215476f83f708ee04cc3b582f91315073603c8527105a1bf44a68adf026e150429b80790a4e20bc3ee88270fae15ec28741c980f20c142938cdd105a1bf466c8647038f071c33941c380120a447c28cd319be30c466d8cd10386335a0e3c28b16cd070e03c8527093a377c2c6894d060a32140d28bcf0d723e8472441a5800610ca0d1c2a30f2d04d644e82f4826704cc09a91fa8343457c5eb413780061b8c7c786e70c8a09d43dd8976801304dc0a585ff1d62198405e8f9114d600220a5c36f08be4cca09bc1370dba052c2ff417b860a22ba0a5c5a50cc20a243729183110504de7c28079026e0fd48c18e0d08120dc435782a10296334c6188cdd19a2335c66c849d0a4e18c42c5830700ae321436f86130dc60f3c2a08bcf13da143202bcea70fc2015a0a5c6af0cc217940e686e4829301e4781414180f2499a09bcf85026e3e446698c3119ba334466b8cd90c66149c183814119ae18cc7c28079105a1ff41da825e828301e43bf87d90fae1ff47ab8c3b060e209a09bce330dca032e30a86de817b198437240798d9202f40658079013a2baa065c4ef019504762af86e681971b2405e811d19ce1b2468680790da2040c07c8ec8817b032c2af80cb1fbe02f437341238a56153c35485190c3239a208ec11d1d9201e208ec0cb00f23d1c0018ded029214b42af814b13be492c25582a70a161f2445f80330ee644446ea40bd80f20c9c06582a7017a12bc08e8ef502223ce4181411d895e157c77a84e50d5e198c1b640bd81963bd43648d0b017a323c18586450d921b3c3698b6d05163bba065c6cb0d9233cc0918cf515c60e6c36586c919e6048c67a8637023a05043cf813704f21a3c23480cb19da1b44349817b19ee3a348dc417b8d9601e41938bd306521b24679812319ea18dc74a8ce10be617b49018cef16d2080c67883a10eb207b46da41418d96048c67a811d00f21a7c34988370f0a1afc67b86e50bda0c2c1938b6919e247345e941378d961b24679812319ea02f464486d3066e0c2c1cd41238d9602f464482870d9601e408e86e5061619b40658ced017a322436786d3066e1e8437e867912023cd4571411d8d9602f464486c919e601e432286610cb233c467a8123064e0472091c1230d961b2467980790c362062091c6e70d961b24679865919ea19846788645017a3224349869b103a208440385cf03ca048c35784e105c20472091c6cb00f20ab408e40cb8d961b2467980790246032c2ac933282470ca433286e481971b2c06584ef19ed04765e98b6902271b3c34d828b0f3229fa065c0030d961b24679895500f2032c67a839b06560312065c0030d96255406586450dc61b940cc80c481b316ac4e440cb8d261b2c05e8c890d9e))) (q (q (ReplayFast.packedGroup 6 0x2402b807b024604d4031413f895e157c744831d1dea019c40b86e70cd617642ea89ce826b04d42948e891dea33f4322813f16d504d60a4830b0239018e319830700f233e4294882f246a200c2af8e8900c6340a03dc0090abe01ec0048adf026712bc373832511861b8c49c8531124a1b7c0908613110e1392091c4ef004901ee66e802500f613bc6c440b9800603046f3897680f73344642805719ae002403d854f0a823e1403c863103921fd43f681cf19a901ee642805719ae1b8c3228f85039201e431887f5103e071a012c05700123e140d08133004a01ec2af8ceb017234042948307026902e64b380b880f7343c649807b0abe33ac0918d00826b14bc2578e890a3234341fa821d0c21048e03c852902920c14318830b0dd61914753407b8c62000c2a7896702f6324c1828bdd061a048c03d8d0c8247153c2978407024614747228fa30dcd01ee2c6821d04110096004855f00f60094674813300ae002403c88c317b61ae409a8cff0a520c1c933852f109104d64b180b98a5e02e203dc0090abe015c0128c91060a33a400481330a5e06847c2807900f633fc29481430d3212bc74482c70a32342c09883f50c5a21544178645246a04d20a1c02519d23e140048057034204cc03d8cff0a523244182807924ce18b47448d0a80f7000c648830512c601ec0a18bda80f7242c182915f106a1e2c7f991570262085c28d8def0936342c2c68fa0804b04cc0d0805700123e1403d81e50abe230c3188307004a2f4435c86bf106a1e2c4068e8919ce018e10e8062804b18c40d1852917aa1ae401286bf19f620d47588cfd0b1a2bcc25c8fa083cb00242af807b001204cc02b81e5034108ce222847883cb0c1c0f28c8719c61b9c1858921149d079618386310a5e079435b86e30dce191418581a30a5233ec75884af136a33f20d1c63103450796318807924ce1afc294883b19161bf437186451dd60a2c5b5407b801204cc297854f116e02e403d41439cd21b9c1858275065e194470b890680f7002402b8133034218c403d8003060e22dc2a7852f0d6e1ae473486e70c8a0c2c13a8143065e19440f28f8f0cc225dc4de8aea83cb000c574831d12ed050e2a78f71154a12bc2a8407b860e153c31886bf10761bf403d86e30dce3dc4322818b1f6219c203dc0030d7e20ec37e88b70a9e18c473486e7061609d41978651120e067403d813712362b2a03dc003116e39a42a786e704ea0cbc32889070d7e20d43fc863100f60dd45798f5715d23424331897680f714bc8dd866b0802304c21a815900f504ce66f81430266068402b800919ba3624318830703ca08ca0a1c14319b908ce03c92670d722f3a0a1c0090266068466f86310a9e230c29588b7179e050c56f4133826633420a1d15f10761bf40a14133834208cc6428cdd00ae0c1466f8f851b1204ca119ccdd0012068402b81c919be22dc2a78adf04662f3c73484af016226e454142338c621ae435f883b0dfa04dc0128cd883930c1464241a180ae00247c28ce519ae14bc0e4823319f214a44248d0700f20c1c413883712b606940d042338a5e256c2a780b9918602e40f4c0031f1e38f20e4cc8d0012335c672805703d233e4682852903923a2468141e9800632340048cd71a0a256c02b854f050e3a24681821d0e062f5c0bdce690dce09d4197831d0189050e09b80b880af00240bd8c39001230fc02b890f186630c41158c370a52473c31d8c3d03d2050a115c0030a5e153c40b86e7064a38f43288e0d0a9a107403d4057987230fc02b80091f0a307427783090c6201e46198c370a52080e75381e98c8a3bd202bc00900ae05ee618863f239d015e6208c390012015c618817b175607962af88c282f73a240f48c3c80af307461c8c3f0c62310461980091f0a30c402b8bab02f630dc2948c1d00f20c243f3417b8006243c2a78e690dce191413a830b065e34e4328819d120d015e3188c3300f21ae435f883b107e1bf43d28057186e14a480f40578a9e45644218ab708d21b02004c057001226c4001803504650026004805702f6480c570417b845605ec02b8f85156e3ecc2f68ae315ce2b2c574849d0b1601e45488aa505461aec9438e6682f708ac10189d51f0a002402b81e502f62bbc573830700f2227c31a81a5104e24fc55242339bd6197210fc65b0c01079602b800903ca080c11589d51f0a2b9c31a821e845700249018056843f18fc8bb8aef060e18fc8bb8acb0c7e45dc03c8827108e20dc3f991d9043e11a45728ae91d0a15ba10fc0790db61e9431f917715d2196c43287868407015c7b3800883d700748cf41e58012015c0bdc63f03c9015e0048f850c0a015c0bd8c330006254417481a51f4a2f4418582a309de338c77d920d043d05ee02b8605001205ec0018c3f19ea0c1c4b182e913623e945ed830b05462bb429e92b30466342a0e1c63b14f105ee7c280090c0a015c0f58633136200d4101800305d226c401a8fa506160c1c1158bd30546070c10e82f30f1a1fec0bd873884570c1c1748079045508ce10e82f30f1a0afc3eb89328457149c24e85031f91080e00182e91f4a26c46778bd70a4e2b9c151830b0a7a4acc30f41eb98722adc61a8003121e0ba47d2853d2566478c61e8003145a243c1748fa50646149c24e81430c8a1b8c2a084db167e077414287390fee) (ReplayFast.packedGroup 6 0x12e6358858d15e612e437b4611981614a45fc460b995a2fe46b3846718b917ee1df85e48bc74554257828887171ab41c5823c8bab20fc3d2883b0dfa174614387e91039173e5f98529180916664f08598847b0aa41b8823d03c917265f88a1f1cca2f022e3c5c713c208741c145c78b3208742d6cc530a4a31522d5cc010a5217ea2cdceff1aa516666e68d568b2f0c1c5924589860e2a322b2c6e50aca080a07bc6dd0d5e03b407b4587813a12ca1e7c09d079d15ce1838ac687330e645b845718a9613e22b1d24f17dd15865588b1f15b63a6456345518b36166474b447f88fe0d322a6c62b16f5015e242820303d2156c60b80568a8f2c142948b168a330c1428c452b9be229f40dc43b386120eca28ec6cd0d922d32232c46517e50f3e18483ce8a3732ec2948ca68337066c2af8f708a33499c35c85178d6e2f9a265c4cb1fde3704396436b86d634aa287c3071585142e07a81911e5e0aea1cac30718490e1e08588ff05760e541c381e48a0314045f14503981214a45fb45018a522f7a27cc19b095e24946e344f585720afc08481e489c7005415e44e186120c1c5d444cb92622aa2156c2a90559131e31a862f1abd11d623a8927170513065cf8b351696119c5af44b5860e49aa259c309060e30b2255c641239d127e04e8d8b1982302c2338c7088fb1b343648c7e88eb14a454c4467843a00aa232c52717fd1136076810e88131adc3198408886f1b343648c2a8867157c29688be885f0c644dc8ef4865b0cb43ad43198abe0c62212c0bf0531105e5cb8529171110263178d9888031e243fa84c31d010ff67f08acb24a62a421fbc5ad01d90f3e1838c2687670c1c61443a5895213920cdc4af0ac100c60188228823f047c0cd43998a522dd21c4c95f1d3a499a1b8c10d06e10e0e293852918c105be00a816e86ef1aa42f184e482a703ac0a942df8d9a0b7a1b8c10700650dae2948d1486272bfc58940ef81de1aba173c4b105110b7e183890484d7444411740679116136c033416d86d6214206ccf2d0769009632c839b0dc60664198826d01b1002601283130012369c56f853b02163c1436f809d0c7e0b7c25484d104d60b9c0b6436f8b161aec3268edb14fd0d763308ecc86b33c944ff42f18abe0bc21a2c5d511cd0cee33086ea8657449c0b743298aca0312190c50908710c4e00484eb0c090c0e19080b504050abe2ad82ae85f303141018c1685eb15947c542f39332184c77a42e799623a8c8ed42df821614ec4cc8ef508c210ba16bc0a3196205aa164c469098d078e20381e2858b19848b842b3843a1c0a157c66b0dd502e605980bf018206440c580b9051a10b4922414d832237ea012c4e7001300240128eaf02990ab600d82bc847f37ac11f414d89f6002437d8025804a00246f5814d1b9e1f4c06240038006109214dc0030e190a560018fa48527000c7b140ef800603ba146c00312ed0a26001850a83df000c0f742798006388212ec00314e908fe001865c8473000c90a422b800636f2104c0031c79080e0018e00814f000c05341e5800626fa0e7c0031339072600182ae838f000c15941a380060e220d0c003251105ee00184e2827f000c3af41358006442a099c0030525031600180c480af000c8b04033800600ca012c02500ae2b82033c2a7064e3c5202bc02519ca00240338cd0804b015c5658057004a002479a8c8480af015c5768057004a04fc31881351f0a01e47f081331e15053615381438656353c373413f95ce015e00480251e6a337400480251e6a015c09f8142829316ac75a4143854e3cd46c48e5519aa29345b38cd3034e0a2c24e8f3b0f3a207c791833c80af002479a8cd6804b13bc27d80251596015c004922d06560ca41858555004a04cc57780091116000c29a889f02862a9202bcadf004b009429e8cdf004a002429e852300ad00960048e55004a0524293852919d9052601280091e6a337c00480579caa334c24e82a708c9009600180091caa1554916888b06160ca419580250db2149c02b8955191233dc5e981438ca22c242c340258012050c0338143001215544458f851a0e32345eb86b90049050e00485551116395466f8cd3179e0a9c40d413f8c623372099c3091595019e99d807c80af149c669402580f245dc3c986291ca5002603380250012158c02b852f095e157c7ef8ef50dce23bc09985210966221c2058e9f09ca00bc16b871c80af019c0128057001104ce0c8814d096a3fc2033c0250012019c901855f0265019e0128009240614c4257855f1dea266437388ef00ce26e488688be80af157c02b412384da0e6a03dc5311e09018e443852080af23bc17840258012009403d805700c62b84001933b12a20ba4091406380ae01ec004813f15c1015e004802500f6015c03181431d12000c2a3812393623e941918122828700941748056824714bc257855f063a3bd4163866b0bb22732031c8b70455015e0318aed0246018c09a807b00ae0c1c0048f8500f2050c64686310db620b43bd87fd16a618c40ee8e47171e16cc10b8c8f0b1239120a1c12300c604d402b830700123e1403c8633040504d62948ae480c7048c7c280631a0a324467f863514ae14a403c8b6e80c701ec0918057060e00247c280790c66018c09a8c8b0a521b6c3bd830722ee18ec5a98c8f03ba087472341359f0a)) (q (ReplayFast.packedGroup 6 0xcf20f5c1eb04fa08d435c86bf10761bf4143862b119109f60f5823500c21ae435f883f0f4a20d43c5856304f90a3e276860284fb1af474c8f33169d07ae11a80610d721afc41d86fd0c5e09f40f58285119107ae0f582350d72018413e86bd05d6232c5ab84f5005e0074276860305ce0efc1538571167a2d6418385271ded09f635e82eb16c6250c27a802f003a45ec2768c91010201cc30182e7054e09ac616821d1c9d08d60f5802b00c21ae435f883f0f4a20ec37e88090d7a0bac11a829f058618ac163828b1dc619cc32584fb07be17ac1e283e704fa43ac12490e9051e193c19f42c783d608d4015809d05861ae435e82eb06123bdc29183991aa213d41c684fb0b4217ac1dd84c11b0e0fd41cb42c380c2161c1e7423583d600ac03086b90d7e20ec37e88350d7a081c11a427d813a0ecc103c5eb09f507ae01586bd05d6077e47f8e41071e13d209bc467151904be14588c880571af40158061025713b4302406b8a9e04da015c6b90d7e20d43fc86bd05d600ac03589f902561ce4500412ba34a193410389f680d71af41758061005607ac0df827d0256197430285fd07e60fb41ef83e7078a1714711806b206904ae35e82eb03d61ae435f883f0f4a20f439d883b0dfa20d440687f90d9218b439c88d31026075c0ef91a5025e0b1c1458d310ce6192c324812b099649aa095c305058626847f18abf06f603e423b89d302550b1e8ad854724d504be35e82eb0d721afc41a87f90e7246940f5883f0f4a0b1c145812f040e3f8c19f412f825e13a400442c7a2b6081c563427d805609f456a406ba06240bc035851284fb1af4175802b0d721b2431691a504fa3fbc55a926684fb1af4030823d89d218120f5c1bf117618142fe83f307da0f9c1ef85c51c4640d481790311ea24a3c79f402b8d7a0764015823d0d7212940f541d985d6264a015c23d0d7a018435c86bf106a20343fc88330d920bac6c9809d03d60c242c6873911a6204c93580490a4607646a882a109ea12e41a8802b168508f635e82eb047a264c27d423d8d7a0bac35c8061047a1b241c38d930a0a146c1bc423d8d7e20d435e8b5d16b6264c7998b57167a14a416f4061847a0e4c030423d84fa018411e86b90d7e20ec40482c7151e10142f38ad6880b164c33a8a7e858f1af427d86b90d7e20d436486b10c5e101456687f50a7236942f382c6880b1af41758401a34a2ad21c9c6c9061218bc93583898a4622c213ec5f500c108f603086c90d7218f435e88db05d61ac42978dad13420dd407c88b12406148c35f88350f12100426183b681cf119c50440618d7a0bac03080e7234a2b542338ac081cf018407381eb02763d9c2338c4883d71ae435f883f0f4a20d43c5809d0d4e119c5a48a5b18d504ee35e8f3281cf0e24030c6b90d921af4175862d01ce129c8af8af3072620d41ba880d234a2ad4935823d04fa101431f8061091a04ec1fa860d0c8a1a3c790922912ea027c0f586e8880b0774549427d840e1cb211ec4e70d9218b425380e70d7a0bac35c8393234a2ad49358613040e3c042598405047a0762103d15f107e1e9441987810d720c344cb827d066e081c45d44b383ba2d02253c0e70d721afc41a87f9094e1ce20f5c90703d5129e0ee8a8e81cf18b435c86c90d7a0bac253915f1066076479986ad05421aac15584b31ece02c428884c70d722bcc1ba88ff0c5a1b241db80e724d6147c8e884f489671af435c84a703b23ccc57982a105d60dd447f92030d72457c36488330c5a12cc263c4b9203d12ce35c83930c5a1b241db926b03ba0e62253c6b90d7e20d43fc8739240607745aa403b8d8a20ec41f86fd0f4a129c2948c0b0076301a253c5c917f1120e35c86bf107e1e9404e8483150a31fc6c581a7132d120e1848483093f0c346f24483947239946374437997e027429484370c4e499a219c535091a48b42aa8ff509050fde1fb810e879f027436486b9093e10cc3054235901a1b2435c809d046a0f3c253862b0cfe32f43de8c24894f1b2424f84338c5e19fa1e7ccad19521ef461042358dae12cc1d986470fa208d43394389a406326a1bcc3cf24cd08861838c1e81cf1ae41c98af30092457c41a880d1026163441d86fd10121e2c3fc84c70d9201f4184926b0a4608841c4800906f21a94015860b0c2a3d9c07343898a4601f418486c909da039c01d860a84433a6462c40e78dbe18fc0cd83888057457c4198781106a1e2c35c86b10546023401582211f42017407384a6858f10cc08882c68d4f3a6451a43298ace0ca22e6cc0f0076303221cc4390b99195e32b8aa28d4b191c7e38ec686db160c1b6423d8d5a08f2181c31f0605000606780008a5f41dc70443879c820e1a030c48d00c1101629784048d471ac47c4469f8c62383a349c05924091a2631a88e48cff14a4933467787963d22338c17f0e2d0de61bc858f0b61197656a8a01034e2c4a32bcaad034e27d2328c05521d9188e1838aba8aeb0c1c56243b786120c1c610412f8c9a1b641828fe3157e2a8436286b9107a2bcc39d87f306ea15d431183cd076e03e4097464d93f20c144fb462786120c1c61546238c462b32312c3051589188e1828ab88c3f377c0818d4c8bf71aac2fd81e4816302c444385708a3f148c28f896e8c370df452c46198cce073230ac37d1885184e05981bd003d) (q (ReplayFast.packedGroup 6 0xb8c27382ad06be180c0f482bd1d921ab415583a7045e0d341a181b325ba3c3c2ec85dd078209da1a6c1e9043e09e4174835f0c060af435682ab0b3a0d3491f83db07eb176419a43db85ce13921d3c6390dbe15dc75841e984f20ba410f835f0c0616741ca82b70d5e134c0f4435f8c7a0e9c15e86ad0d560aac1af88b10b861a3c2bb85811d5a0d3491f84e4874f18f4273884d0b861aa42d0835f11621a3c2bb858103760d3493184e484f30ba413c860484ef09dc062427985d2180415a821f85d2087c13c8fa709f50e9601783a684f30ba427d821f05d2369c302421f872a0ba41718483057a1ab435582a909f6002c13c91ad1d5607f4302821f09920f6c36f421f89a21b7410f868e84f30ba4241839509f60e94005c27900150e9617483a50c0a120c17484fb05c60af415481fd09921b7c35583db88ee19ec7a143a585d213ec24182bd0d5a134436e82e3069a0aac91f82a90d56180430283db0d1e17641d243db87b60fd224fcb7508e22df2246c5fb077e0e9637083a489070ba427d810d10ba12a415b8395051211fe30186011162133c23f40b9833202e2202c457092d0e7e29d853d074107f6202839f03f911fe241847e87eb1a0452085e507ea1012241c63d13d111fe31e85c30d5616842414203840611fa241c3710579118e2318a5c8397072c2ed888088ef19ec6b8446793062d9a21bc4371c85118e2388a648873179444191c1069110de85483cb215910168e08fd90699100602a844c87fb01541d343f58d0e46040dc43f383da33621e7d0eb21d20f2472d43bb805e007408743a981f20adc1d443b38c46209a1cfc0bf03710e36320838d1b5902de05b86190dc6118c441439780aa0afa1cac2e31b9e076a188c85f0622194c7384393a4620afa1c7c0c3235a22521c4d2b510490de6142833f83ba050219ec52716210c4683483c71cd50b0e16184f116410b9e370888285872b641618b20858f0154726802f021d0b0e58f84eb16062bac27782e90a561ad409d86330aea2c5454d8ac508e21b3472542a18ca20afa13ec6b5105a1ff41be85b10d4223ea0e7c3970c8e10e20cfca970a4e2a520cdce55033504ee5818529162904de68c85291a5d04be4ec8e4281cf1274037407d815a1dfc07c83751c3901be35886bf106a1634364882905423cea035c309072901862cd8eff0a4e35b2005c4ad00160e7c0e7403b8a4e2b42015c09d18a90036006802b166e2f2451386c5107e1e9492981a703623022015c00d0d7a0bac35c86bf107e1e940158a47142e2fbc18691a5147100ae01586b90d7e20fc3d2800d007604ec54d806100d610cc57a406b801a280c4cb8ac480c31894562830d066e0a2c58f403b8056003456c402b8d721afc41f87a5001a00ac030813b007601ac5f7830d022e3132035c6b90d7e20fc3d2925317de069c1868c6e80770c2435c86bf107e1e945a6806b061a00ec4908b9480c300ac35c86bf107e1e9400686bd05d60c240308483234a158c035cba3093e2d32030c6bd05d6003435c86bf107e1e94015920300d62e6c5f7830d00c101ae03e8b7b189a0c345f74061a34a31d2015c6b9001a1af41758b61128200ac4c98cab108a0a7c6658eb3050a18cc2348dbb086e377c2938cb5193a018427a8641071a29da030c6bd025500ee31e887680574694313400d80761b1441f87a500560034545925317de493c32b403b80c2003601586c90d7a0bac09786c5107e1e9403780e70c5e00340ef830917de377c185922d0d7a081c01d400d80de039c31786c510761bf43648993061200346ef89030b9e11942e6806b181d039e31786c901ce1b244c98309001a377c2e78f6717c901be36483090c5e377c03785231162231c36288350ff2264c5998b2d11a614cc294852706ea2cac5948b31165e13d431f848f14ed04be01586bd05d62c9c317812f17961b14006828510762f142a286fd03be2f1c13e8672825f2c9c31786c9001a2f14073c63d11b613841c48dde80df1b1441f87a510761bf42e88b3880c32a8c015c06101ce00ac4fc8a050c561ae435f883f0f4a20ec37e828713e619cc76d8bee8057039c01580610d721afc41d86fd0d7a0bac161862b058e0c44037812f026d01be14f862b0d721afc41f87a510761bf440486bd05ce0a2c7718673033e192c103806e8623139c1884137a34a04da188c6bd05d60a7c31586b90d7e20fc3d2883b0dfa202441a878b037e0b9c1458ee30ce6067c812864b00de167474c88e7054e3f8a173c6b90d7e20fc3d288bb10850b1e16180e700561af417582c705ce1ae47f784011ded0b1e27382c685cf045c56642c78d721afc41f87a5107620245478ee3058e0ff456984711d650b1e2f58ad68587039c03086b90d7e20d43c586bd05d646942b042358b3a239a0f5cf4509c9039e35c86bf10761bf40f582350c560b0c073828b1a6219cc32283350d721afc41f87a5013a0c2477b8337067e0c342b68a3281cf1ae435f883f0f4a20ec37e886d01ce21a404e830910860a1c40e91590ad20cdc06b864b0c920c4498042c3846a18ac0f5802b0d721afc41d86fd10121af41758a0b1dc62914142867303be09f632285eb066a13ea11ac1eb00c21ae435f88350f161af45248e991e6628ea037c60304920f141f983df07ce396c87590e900de37f20cfc311033e) (ReplayFast.packedGroup 6 0xa3c55a819f069a0bc474488ad068e1b3460f829f05d612ca1a6c28f156a0d343198ddf0a2627521a3c6331bbd067e147819f05e211d43198504833f0d1c289819e868f2ad41478633068e1b343588519904e20dc93591d91669144e2748602868f3c045a286cb068d144641f87a517de327a282cab51bbe1b3454644e1956a0d346ef44d188ce3c0c56e44cf8b1a05c60ee817089970a143398db9227513268af892f1dc508067608200898f0eb41f38602876703e477342838a920eb20e7c6b11d52275435f8835107620dc3c488090506499c1d985730a1e15d405681ce8507376c0568282839f164c0e741038d9a1b240818c5a898712e466644c1801a2c8225fcd4109730a143238673103e208440688070f7a3b8c5dd44b3851636ea256c63316f912a656e82b385020aca207c00d0a3a2e945b28b190c5e103a23bc00d179a33246678ee319990ace5648ab305662c82207cba517162cec5a8821d0d6a103a21ecb0715922acc35a843c864b0a1478c42af817e030419282ae882318cc53241eb866a15540f542a19c2604cc23b8cc6832348b4578819108d902e6916887709da02e20b3c2b70542149c6018c6902ce32e21cec63305ad0cbe2ef862d0e11059e0b38d80856f317c5fd8caf1ad60a5415b41018c7e04048cf92bf0821047e0628329065e047a146c6410d560e740f2412388c6048c1f940b5866a48b42aa8deb0cbe19f405a828c894f31c4660830d18150a5e96b829687e719641f9839a894b331c6ca8c79114e3042207c40f1c3620ba246c88709f111de6bd8c791ac6127423b4483855a0d9c7858c1a80c7157c2578f710dce13940c8806288ff136c7b84477860a3f22233c6cd0d923202231d17123c61b9221cca3d151228a45258167150d103e1828ac8832738cc3be86e482a305440c881930dcd0fd63198d4687e74c1c37143c18a1614821d3c46314990e56754895f1d3a0e3e1108dde8483090443b43898d8a1ac405b403b80761b121afc6c50d6200ee55a80b7007617545828527161d02de41b88270d961b3405b85d518450d3e3308eb11f0e1b921a6c6cd0d962af21a4c6cb0d9a31121a3d26724d61adc5da42f18a5a13a4178414b8cb23f7c0a543438d961a7425f8c5286831b3428c433d8b160ba2195c52918d50bfe638852918b90bf6612852918410ba6358849d11110b9e0d3806485c722846a242d786123a9a163c4cd058d0ade14387028367388c0d9902e855b0c1c1848c2e854335ac2938d8281970bfc17e815d01950a566b4821d18bd08861848220843f0cf4583403b80762b3a031c4d900c5083e8a88cde83fb1acc35a8a6c839b162c0b841b3879240c20b8c6b310b50536331820e82671b2c3668c68825b1b2c3668c62816f1b2c3668c66803b01842e387710b31002e04289b11b9608fc00582bf1b96007400580b709ea04b41a7917b0b421abc0b086df0b8204ca096cdf30016372c0e640b79b9608fc00582b90d561ab4096800b0bfe0d2405b830282671aac35681cd1c1a160c1b9412d9b9608fc005801d05721ab415f81091b9606cc2ff919b0bf502c61be8d12803b26c4058801c81eb0aac090401d80160ae435682bf003a13bc07a834f22023c3c1fa860281eb3f04916801d8016401c058800b01ea13ac150800b025a00743208dac825b17fc07a800b05721ab435582ab07120c9409083db09b204ca07ac4fb003a14e496f8fa70c0900764d880f5003a04b2099c5d90dc5007600584d909d60afc876801d03761b8a096c00b01ea13ac0998499055a0a840fe812d029a0c44233414d801613ac15085ff071e0afc1d691a5055a08bc0fe8499233613ac876801d0bfe0eb4205831116ce336c10f8082825b0ae435586ad09d60ab421c82bf09d643b400b861881eb13ec099860300160afc07a813300160ae40868ec5227a04b414a40f581ea13ea096c1e505561c7424640f5801603d48d6834e81eb002c15f800b025a0534154813300160dc430186ab09520efc26686051b0e0eb41a4840d05ce03d40f8414d80160ae2096c0b3025904ce4d880b19b9608fa005c00b05d202c429e92df069a045c30240b180160e540a68347068204cc11f80b10a5e46d473c82b70a6e21dc31c81711bc6107440c84d30aae152c13c8bbe856f002c16b813281630e54005814d026608fc1a382e302e20d0c20e853710ee134c2ab8639016209e60828109056e08ac3574133829a0d1c0058133073e0e84085832a82670ba41ca800b029a0d0c3028537262a04cc20e414d80160b8c13c814d069a06d429b924310ee22c405c85bf0c720d7c058c0b102d10d7e27382b71d6a2aba1a6c27900160b5e174852f09f5053613c800b05c60b5c1a181b50a6e490c43b8169029a18e4058cec9057a02c47e843438016382417484fa85af002c13c83431c120e541748105021208ac2e186dd09f6002c92181b5056e041408482e90c06178c37d82d68687382417485bb116109e617482790c090b5e082810905ad09e61ca823e84ef1444017840e84cb109c75e41b384ca1f12099c5570aa604ca005c2e903660d0413b8279072a002c1a1427983660d04174839504ee0adc13c8343a45a13ea13cc23508fd09de0d9834105d218043c38604846f175c11b421f87e62f3a0f4c5a511cd06ce10f8279022e09e410f839505d2))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc7ac40fb8d7e20d43ef8d431a4a26244c38a630d86127417480fb0b22076400991b90a1a1f1c23783fa832331340738c4482cf2dec0738b7280931ae435f883505221ac45b88c4312d234444b68d190b1a07845798fa10092075c251412d816a2f8c05a80f5001a0394146814d01fa1ae47548c470546344c68f82d51a5d03f600583c5025a1b1441a878917ca1ae468a8c4912fa34844bc8a5f1a6e0a8c361877f05d203f407d8550829b068c00640f58246003405a80e502ce0d240a68be517be145c36288350f122f9c5f0858b01e9053635c834912be00d400583c50d7e20d441d88330ff21e243ef88090f0206440c982a300ba0dbc1248d2d1a2e298469182e9015a1dfc24e858d0b22163c07e80fb1a7a1bc40a687c303b246e478e850c83b315041044193876a312a0c8c8330f0220d43c486b906923124151805d1a2a34d44be8d210586297a0b3c34916822cac15186b916ee2dc45bc833d16e5048e146800c81cb003400585eb01ca02d4006828d12be048c0a88dc902ce064460a83070555064635b83071b923aa44af926682cf05440918c4e82a317d400541239d52257c3368dc900fa2d046258bad09923132072c0b5001a0a3400583c50bea048c0a880e512be1b3403e40e58c662fac69f82a30d72059c0f691d9106a20cc3c082cd00ba1e2435c895f0d62349c4c680e5093a02b43bf8fa1008e16520b3c6331a350546625895f18860d1c8ec88350f1212f41ba83ac82472d04366800b0bea12b44af807c816f19147b240b5833e003203ec3071bbd00963fa87831ccd003603182eb016e480c05a800d11de1e1c17a85670662099c0de80251122476c7e88a72804b196c03e400d804a018c00680b72406048c17182eb13263aa46508c5116fe0c1435187e50fea1e0c5f68e671a8102d603180b7016a21da091c06305d602dc4c9863d10ee02e62fa84fa816f00947548063001a02dc0ec812302a21a8c05c8e13065e10e415684a502ce064466684cf16c906460d3848282cf36342678b9882a3018c0ec8117040d048e03180b703b2009400682eb01723c1c27d84f5077a169c258827707ce0dca05cc0b900c502de2fe806305d602dc29e81171aa20e3427a40b7804a018c17581df001a0adc35a82ad087236740b38ea916fe02e43fa880508ee120c0d38d32804b018c05b9203004902de1758063016e1694330834f0bca26ac1df84f4816f17f403181d9017202dc709813305d6167c8bd8639050609bc14f83f5055a064c3108d1d0c8a1ad409184cb199e306c6d0412387ea2e9c16b8b64816f17f405b806301720764141895f024608841c441238c661b1441e85110fe60c2c25384110dce327c68d85411f9d02de03180b903b202dc99d895f1fca2d541a08b40816f1ac403180b903b20a0c256895f02461b4c05b86c4824712b45aa83091bbd02e691680b908d901f62f78cb280c701f409191fd047e01f40918ef50cbe157c3738fdf05d60cc42858195218a018a091c07d02460ad40c885ef09f5048e0918035024608fc03e4123832201f40ed8123086600340a8412383b600340c8812302a312a4207412383b601f46f5840d001a0bac2aa8c51001a054409184c1043a43447f690d50a1234a20edc07d0c6e0fcc1cd8659004a099c13688810d1e122c300419180fa06442af88ef05e10646146807d1b4e01f4012800d15f101f60c8800b00fa0ef40cf84e90676005c01380b32292076c08781b905760d2c35686ab07b50cee0c8807d06530c8c17a832904110c8e1918c1680fb01f42fe42d58b1a0ba2161c0ad0efe0ba402380fb0b2903d605683b305d101f60c8819f001603d427484ab13aa0b54754807d16461ac43628835163e18bc2b987f480fb3aa400584e9066601f41618ac9163a191c2c98b11153e2acc583849d05461aec0f686b50e3501f600584e90c820cec362883510761e24404834d072201f458584c915550e4603e8a96869b2a545808ee315510cee36288350f122c0c03e8b0c85ab064400580f507220eb207ac0f515f1068e00583bd0b4a198475882d50dc903d60c8800b03460ef419d84af0abe3bd427286e7243a065407a433b867606440cf853f0dbe2ae455386cd0c5222b425a4347893a311219dc28d0321068e2fe8af90322002c2f581a315ed0aae23e926a834706440cf8035051a068c159853f05561b7c314833b0a1e15d4264830715410cee75488ad1bbd0ace257855f1dea1b9c13a866b0b06118450842ab8322067c01a828d034614742a688ad0d62162428c42a9970219fc5c641a3801618e42cf86df0a7e12bc35782a90556068c1d6428d89d2002a0cfc4ed001506460cf8191051a0acc0068b2283230cec56e833b051a067c159832f08ce064411e8b19068e2a7a0c8d22d09ce064418586a3043e3c0a1a3c28b08790ace2d28661069e35fa146c33b15ba0cec14682b306762a7a146c19f0b3a19841a7888108d60a342f2433b833e00342d28661069e17946bf888108d60a361a3828d09aa38ca146c3bf0cc226ac2d2833b09be0a343574347877e19844e5419f833e0034591819f001a367454f8347098633221a3c19f001a0acc54f419f833e2c8c0cf8add051e067c54f83471d120a146e186330a2610f21a3caf9033f067c54e8adb15621ae435f883f0f4a2fbc1868ac6833f) (ReplayFast.packedGroup 6 0xee00682a51a9600341528017003a480c03d80b71d3a018415e82b9124626c44af8e91007502de006801d002e01841528923017102d631e85f512ca170a00ec5fd001a26c40308017054a0af415c801d0a6235442578278807703e4081803a803b00344d8806100f6005c15282bd02120414754801d04563c1c6a891e50a4614f41c7401d803a005c00682a5124601844af807b1b921abc24d8ea913620af407c82b900de01f61568fc91a3901be36286ff00dd01ee00b807b24063c1429881d2807700ec6ef407b898e17f2037c0f907520edc6ef86cd0685018600b8241051d00ee1d483b6803f16940e1806e802f005c0068dd7054a00ec0758061200e007c1698143029e352c2af8376803f005c0068dd7054a0c9c00f40619baa375c19382a5225e007e00f82e080773b2400b401f8ede157c4454017801a018400b82a5200e0b3c37286e709a6178200bc01f00c2005c00dc5ef056a13ea00bc01f00ae006c03d8061001a01741178017095e157c803803b0c12498c3734017802e1aa4030807b00ba015c00f801b045e00344d8803b1d521a8c55a89d51b2620b43fe84e116362a7c4ff8b20807700344d88061054a48b40f5811b200d005e02b800d003e113400b806100f635fc333866900ba054c4d8803b037e047a01dcd93001a26c401d922c80bb16943308d7e803f00344d884e7037e018415288e70b5207a403d81af00ae0dc411e801f1b4e228c55a8e9d00b901ee00682a500c2397425782350bce26c402b807d00f637241af8af880c300340308957065a37ac02b80b5016e032c1fb80170189032e02b80b5016e018431e80cb0bea473c27d83bb0201032e02b80b5077602dc006806112ae3cbc6f5840b019622c489a853e81970034196801b046226c419a922d0aaa401c08d863d077617d40dd884d17fa139205ac0b509d2180205ac00d13622ad427381bf016e0bc47548057021a041c15288e700c23e9c115897f016902de00680611bd60cb44ab8feb0189018605b82b300ae02dc289800d13620a3c27d83c5156a03e44ea8ea90196367454f8b2316422c7414286470ce6018440f40cb93aa138420481ce816f015c2fe851300f902d64c8801f1bbd00ee185803a80f7190405a403b8d4600ec10f807a80df169403786ae816b167420085c280fb167c20083ac80f71344591401d8c820072037ceb108be3e42031cd411a8a2dfc65081f318a101766ef899080af00344e089a0801b017402b800d054e4694175819f063e027406586e480af003402b855f0eda3cca02bc00d00ba015c799405d9d92003202bc2a72366050c7ae4035861209141128bee803b1c8c301400d801a00d418e8e890abe018c90184f9003a002c37183bd1169012629881451ea900d6031800d009201ec01a40498092018c00685310dbe0bcc321404980c6003429886df0c7200d64cc855f09190076031819b0019004e31c8e34801b003401a83290026018c00680490a7a4acc9018d9d255204cc146801d1c26017402b807d016a02dc099806e816f2e9c34b8ba0816b36746cd8c191b020a8c35d849d060e3d2a03ecd9d171635a4037c307099d015e6ce805716a101766ce8b9d1b22365425c8d96803b00340318049006a14f495992030016007415785591bea0312024c05d009202d40098b7f18a2371409983071bb234ec2678d4480bb00340058013009205442f5805c80c320343fa86b50d2235a414a860e80bb2dfc6a38dd9097e351202bcc8318fa12e46404049829602d40098057029a0fd4024405780262fb40098d47002600341468b7f00ba0c1c68e82850d6a01741518013016a167c1fa80570dba3714099882d105e1bf491a80b70ce501760098c5080af02d400986df0c5218e40a6804996fe37140998c511a760c1c0ee81cd1a81007646c81b5083a015c247848504060c0c92186e90cca0a62009c00d00c6004c29e92b31d524aa49018d930016012400e805d00c2048c2d586c51bbe20d43fc830713fe2eda030cb3916622cbc2cb85250fc5017629e81b509e612240d8841d0d8a07842a088350f121f7c0ee8b2d04a22cba00ec049001a018c009853d25663aa495492031b2602d4146801d00ba018435c8599196d017600e86b91b260174030cd93083501762cc8c5b18de28e46328c7f0d7e1b0c142832503ba20ec32287670dc608542a0812910a5007635c8d930d621afc41a806100ba16347d0880d1d520c1c16f82a909fe0072030cb43169a2d141c180e680bb166416f4049801a018c009853d25663aa495492031b26002c0248bb3060e01746d48dde80bb13cc2328dde8093003403180130a7a4acc75492a92406364c01a86b100161ae4024828d00c21b1441a805d0fea0c1c63b83250c8a1594371405d8d622d2418387f4809314f40da84f30912107436285410ab2156c41a87890fbe203417c804904a235e46318d750f7a35da024cd5d1abe2e142648d608027003400580f50bde02d400680e501ea0a344af814d05223aa4009807d1759004e09680e501ea053435c86bf107a1fcc419878110761bf441a880d1d52003405a8063051a03f417a840d0522002c1de895f064617141e280491da60dfc1bd816703220a8c02e80fb03c2204c03781d70936127425d84a10f8a349c4b986ef00261ec43e381f90d3e19142298d7f07f2)) (q (ReplayFast.packedGroup 6 0xc5472140e9a5363b3a05fc4eb001900ce15c82a5006502d63d98e60806700cc7678069033a02d4857817902523ca47df80cf00c64b5c08884dd016602fc8528fe72152032c07484f902060f140398437027a45f48558509054e002c5978b45061a2d62081cfe7215e040c8538055054e079482a835106c608ec1d890ab21221ec42848f1f0f82181c1ff41039fce429401b8089215e01640998e6121561ecc12c871f2122094c130909b216224f414c40e9a15201a482a8091214e04f41a983b10f621c4c12185152136040c85640918d56133420040338d5601a40ce80b5215e05e40948f291f7e03a4067805900a205440ca818f1fce137401980a1089a2fa426684e9027a0022019c0cb2152022c85280bf00a202440b2816703a200cc1a8815307621ecc38f825304c2426c85890b520fe1db41144167a15242442e58259001e1ecc1d88153886e270c09e4151854a018a0a7c4dd1f2505361f4923082970fac721414189b205048544147811a426a0a0c4db00023e4a09dc3df09aa05b2071d0ad086e42a41e3804f214d02de2d78008816b136c7df40b189b242ba04cc2fb21210236121905480cf136c7c94063a032390c7df81290ee63ca2021c6e3260e1b92009c08d0086059c009813b00c6019c05a408d811a02c410e804301321c0c1408417002618fc0468099016208743818281027638d405b40b18086051c009813b0b32019c0c9408d808604ec0a3809d0026050417f80678c7e38d2021c13b028e02740b380130daa1b6402182fd033e0a1c0d192a906b205c2021c167028e004c09d804300ce4aa405883790a35010e04c81470546004c09d86d50db20a1c1868703066e087410d82190f3a1e7c3d087f90eee1e2c3b287850dfa4aa404681a50362077439885b9042a3be42d9881d0086034c22386950b1e038c165414780264cec09d4099802604ec01a85ab1e6a06440a5814d0c220a1c0a8814f0b9e077419f80990a06078c0a3414f82764aa40094099829600d40a68611050e04ec00985ab1e6a064436a86d920b6162c3ba87f90d12140c40f80990c76101c1648678829b04ec9018012829700d40b38152828f00d45fa8529180d04de15282e508624322033c16700cd04c64e883b4806b3ecc0064013801a059c0a783990502257c09d86d9006a07741b58fb30a02051c19b879d0f16004c09b403582ce053c1cc828112be04ec29186d50db23ecc2808147066e00d43ce82170eee1e2c12580991dae05340468131029605aa09bc167029e04ec04e81371d32053206cc28503ba03620d8cd850a52357a0d2cb950a522e1a0d1cb470a522d0a0cfc13b013a316c2948c6e8327359c2948d8a83232ebc2948bb082e30cac62b416f8be2002a0b3c1450019054e5e085291785054659685291661051e09d830b061a051c0a6414f992a32620a6cc470a52310a0a5c24f037905061c185ac827722b4291813b0e7e0c4a09dc475115a07740a58547050a1b5436c88310c7604ec0a087390e5a3c9401d8fee82973f0c456414983920b620a2c4f10015050e067930082670d5411188f5013504b6576800925523372095c5e90011048e02f808f08921c7a08fcb5d034e2e42082c4db020a1b9a08dc3091b41045e00686c7057d043604e822c8213137c428410782021f2c0f34105832a11fa081c0bf24d90406220884a81fb099c14e4035850200d207dc5db0dca3e1c37140f7837a02fc14e40f580320e92056c0ad16b903be35986b5170903ae495849681cf09c413986e481cb3e3409383c91f69032e854844f215d02f645a86e2817318cc89d8eb8816f02dc5c18527171902de2928480816b33042948cac81632d5c2948b5a815b2d5c1be8b5280fb18c413e407b841e351a037cb57015a2d62031ce2d00c5019e6558529197d018e651852519490186149894e80bb18d40b840578c362932024c067001900ee757800c803f02c4695401d98c21dfc62a401b8d7a003200bc6ab0b42168c271401583061be2006c00d002e00740308015064e02f404e401580c2003400b801b0a7a00544d88d50802b005c006801d054a06bc02e801f021207bc00a8289001a00740fd89e5058a3b9200fc00d034a268200dc00d002e0a9400d80491246005c2988061003a003415285e3095e352c4cc855f021226e4375860905a21e8a00dc01b00c2003415280171246024c4d880b3007603e4783801d012a007c4bf895f0442187a00dc01d00ae003415280171246006a02ec00d1362005c08289a080af003400e82a5035e005c491805703de00540fd806300ba35fc8b881d480c70a942f581d512ca0eb42314061801a1c0400b801d00c2018c901812a80c721dc03182b50c85018e330833480c3005c00682a5057a03e443b863908c600742ce81d5057226c408b8ea101ee397424d852f0c5214dc2f180ef1d5225bc03782ad1f9226ba01dc091126900760068017054a0af400e8dd71baa05740ab815b0e0202746e78227029205ba00ec017001a0a9415e80f9124626c4030807b003a480c01d80b500fa02e46ec8063054101f600682a50d5e126c030801d0076005c491920300f60af407c89b11ade3764233807c816b005c901800d054a0af40848105124626c405a8f07045500ee03d800d003a005c9018061054a248c4d880b700760e5405cc531085d) (q (ReplayFast.packedGroup 6 0x13747c981191fce055c7b04027804e003c80c8005214e48c47218003006642a401787050f5e3984484843f21561054248402f800600ba019d23108ae125c0118a0c804f003c80c9231000a429c019813d004e42b4343868d25a2210436f400fa462015400290a7001e00f40288033027a009c85685ed07764bf2028c00313f600f69188e43000a429c001808d215a00f42628ece807b00cc0ce805102b605947f380a7011605cc096808101ae000c7218059007a121c2e987050e160ccc3a781ab08de1efc126827f053a426a046c19d102a390c06780951fce027c0b2808d0e0a1e9c053918b092e125485784572156377485440a791221b7a046c005214e2054721803d0006023403b409f812a001485388151c8600f402a80031d9e491404d8715246e386409e80270bda4b4477e853d0875025600290a7102a390c01e800302ba056c767809b0e2a48dc70c808da592009a02ac00f09f5009e00290a7006604f420290ac800b003c0a680050742000c27d85f309320e9c8564005804e003c7218005215a109c026c0550eb900a630180238d1a260a002c0232152000c1e5800520320504857856b14a1001600180232152034c1e58443004e01540078005021e1ee40af870f1c323b3a002c0232152003c0018909076242ac0028ef100ee48647674027801e03d42de80ec8047003c013924d00aa008a013c00f00aa0d841d192770a7a013401480271ba2179c4e2404d86c213d2011c36103ca0ae2007c00f215a12dc26690a7009a008c030d21b1c85008e0198003007a121c38387ab00460f7c854404d801e42b426690a7006612dc00192311c8600f424387070f5602dc1c24033878e0f34854804d1c85003e00783ed093237ac24840199d963862007c539096e000c40a84cd1c86429c01e800f003242a409e80230f5a1c3c017ce1924163b3a00cc3d908ae369c24b400fa14e20547219019019e003c00c813d08ae3da2007c0cf007a000c03b87050e0e48243d58023070242a400784dd10563e4a00cc03d00060f141ec807721521c1c3d58022800f13bc0064003800642b41f680332032000c8568585003200cc80c8003215a16140038ecf062a390c01b80c7005e018424b80c3087e115c22a845b215242ac04d835b0e221e9c1fd8607021a020a030c0071d9e000c856802d8d1a051a003c003215a00b4216803320324c7c003402d805a00cc80c800702c6000c856802f25921262017c00307da42b2016c0332032000c2c290ac800f000c85680332032001c2c281b8800f4a6c7218033203206240168f92800701842b4802f000e42a4221800308d24894721843701a6027c0298479214e02d43e6406180064a6c0199019005e06e40c48f930006390c016c125005900be00390a90886017c0018469006640640af815902c63ca47f380df005e390c21b80d3024a3e4c0c48061012a0234853835309b642bc05390a50762022c3d887b323fe1c7c7958139049a42c4284813f08c242aa053c0390756260c33b409582fe136c857408d81e61b7a030c003006640640b186df00c203cc8534061800600cc80c81591fce057c794802f1c8615ec85785690072001c2348437215224dc03090ab0a12041a030c0332032000c0b186df005e390c069815f1e5205647f380df000e42a4221805f085642444c185cb26164292017d29b0005001e001929b000600cc80c8007005b482c794402188421b7a00cc00b037d001e7218125029d000e07890a7000e3e4c00180b30182006472181251e520154266802106c20f541fe83c309aa167412e402181e2429c00c80332032000c0c38fe7031642940c690af011a02cc05380c11d9e033423490a9086e0c84855836321ae181c39490910c3a1baa00cc0f107d6429a001c0f1214e02340038f9300b63b3c066803320320fac72181251e52015498590a5000606dc0de802102c215ec7f386df215e038422286710b9642ac84883630c2e098c0e3822c800700cc80c80f1214e02340038f9307d6390c0928f292616133402a80031d2643b2001c08d006640640038f9301e2429c1f58e43024a3ca498590a50302016c76780cd0372055c7b98fe701c2000c85784450ce2172c85590910c2e098c0864003819a022426c90a90886172c8488003216209849138316800f137476780332032062400387731e5200fc0468121004e029c00c80cd08d242a402f802d21561a141e28081086d00b60199019031204447f3812101b600bc00c802d00c242942e5909104c6071c114406183120484013826700c205ea003cecf01e2429c04680071e5200fc23483eb09ba135c85484370d0a42ac10280332032062413181a12222118404a8335075502561e88228800f00cc80c808d01e2429c76783eb06ca04cc0498095012e3f9c84890ab1c8600dc0668469062e001c38a90b10f663ab48548437121104ce02a930b029104a626e843681e303c41e283cd010a390a078cecf06ea11a40199019062a0234078930b025103c60199019261642940538e4300b2033404485150e221c643d387cf08f619b414c8425049a098c13487bf030a4244858818102fa42bc7cf8f931fce42ac07882b1022104a68528093012a025c6fc8fe7212210d41778912811b426c0468ece82073e4c79384dd2151029e22384452162029c85740338066) (ReplayFast.packedGroup 6 0xa600a80052156003c2258179011e017c025925c804f033c0974015815200047948021214e011c00290ab000600547c983151c861374854813d00c1005601090a700023ca40078115004e390c0188ecf13b2000479480dd000a42ac2258003078a0f7400a90a8804f46a438592110e9a02a412680011e5200848538047001e05e4001806900ee01d409e83c508ae008c24b8569006606b2011c68d0d0200ba010c00f02f20004794800300523e4c08a921123521d343858021049a02a40d4833307ca390c01180748043003c0148f9300023ca406e8021078a0014855844b02f2023c00186f3019e009a014c021078a0014855800f089605e404780011e52000c1f28e4300b200e406780371fce063c26e8055215213f41ad876f02aa019c3498143024615a43d983b90b8a00a479a8499259217cc1cf406781260934062845b2162098412d8099214901561f28e43006e3f9c0678059000a42ac007844b02f2023c26e90a91c2a063c049824d018a116c858825504b6426c848868d060100de72180cf00023ca402c80052156003c2258179011e000c2848d8f11fa47bc39e87210e9209340d480338666008e13d9273213500860108fe70126008c0c78033000a42ac00780011e52000c02c8039019e01dc38287af1e7a09340628457121242a2011c0011e52000c7c983e51c8600e406780770e0a482408a4021801e001485580011e52142448e8032801f42bc26c8021001e038c00790af0042001485584d92152112402f808f00023ca422c8579092e015409e80370d1a1a0484d90b101aa0954011925c80ab42bc22c80210af212447db8496801f003c857404b8192033c0978ece806f05d403340238e260c6c4ec8ece801f13648548005215600040078f288043136485480052156000479483c5001f136c48480551f2500160028023016100160108ecf00023ca401f800f214e011c00183f1000a390a011c04b203205e40108ecf00023ca401f84550192000c1ec84dd009e3e4c39781f70e2615a404584908043008c21180208047008c856804b2032003c85380011e5200dc26c84db21523e4c22183c71cc201568d58114806f012c80c8023215a035c00190af02f215ac0d580890e91008e025901900460f6401b92d080970154767807b08aa1064025407ba15a003c853800301121c14243807b1c85022600790a70f5e482479390a909b2013c857407b81d2015602a83f1007d015672180c700023ca400790a7008e000c02a8005827a001202ac0011e52003c853804700a9005605287370f723982007c015001e3b3a030cecb00ed01468158fe6807f01441f590ad214e145438a872b0f66000c0008f29007e03fc0008f2901ba040a02ac4d9215e4c4c027405180023ca401f80031c8600148568e43019a10dc26c90af062e1c54908804f80023ca400184dd1dba3e4a00ac41f0d16025c1b184f4801f0f9c0008f290006005400784d909ba42bc7c98183015e46a43858e190295005600a90ad08aa104c0118eab2031005600a8027809e390a00ac0cd004e11a41f58436801f13641e290af002a013c0074015878a117477e8055230613f400a90ad1e9a12442f384e7074100560008f290006111426e8f93002a11cc2b5805120323b3c0ac868a80ab0f1422e8413083e42b476780cd088a01447c9804f0251014604480011e52000c06e81830de602bc126872f05361c4c18d9018801f390c26c83c500023ca401c80031fce0144209841f215a04a476780cd1f26003c04d40519dfa460c57881f107a60e8485685e90036179c03d404b87da3aaa018c0011e52037401f80030e4e0452011d0a908aa00c40118e4307de235c24890af00a23b3c02580a28047033c011870b0e9e115402a83ed0921015600185690af206ac0bc90ae8047033c0008f29007201a422a800300ea01dc1e28023092500c6854819d00023ca40018fe701be05cc0188e430072033c02a874d0e9648dc8ff80770272018409e4055833a42a40188e43019e000479480391fce05cc22a8003035615a424883c507c601dc8538705246e1ebc9048055023239847c98197019500c67f3845500020fbc46b8491215e15fc0188ecf009605a4050408b80023ca420c831b1d9d015611c845500023ca43a0922f00aa426c0d082671f7901560008f2901be05cc3a0813909fa08e404690b100060154852826d011642a41b483d9235e3fa42d292fc811705cc045805f08a21d1a046c00304d209d484d80552149018627e917c80ab035494840518ad201442c2901880a30224227805f00023ca4001817901924c040d5824d0e9a08e4908818f015e3e4a018c0011e520224227805f0ad2000c06f817f0b0a40640648fd326021d2c12691ff027248bc27e82ed04323dbc0189090807b121c93c8100806f0cd434085d909de180a000c007000100ce1f28e42805f42c412a909a800b38640639218800300041f68004804f000c01b9316801f157408c4001a15a003c0308001214e406406b8005078a000c243870f0f9e0504857856b0465000680c80d7000a000c1f483d51c8642a40008f9309b642bc0bc856b03561d3c2db4001800a0f5485483e90002390a007d0ad000a003c1f390a6801f0184001802e800b000c00290a72462390c0079019004e42b4017c4870e0a1ebc9048f272152)))) (q (q (ReplayFast.packedGroup 6 0x3443a8531063204742af8e0d061602f411f85f3003628ac0138a3480771a5c9018a3a80734aa4517403793fe006a012c3050049009e0988bee801f003400780270259003e006800b147e006c1458309006e28b40078a1d0a8604ac529400f8cda003c52a82a5025617fc2cf86af05ca45ea01bc0370092287201bc66d053e28fc0078a55006e148c46f8008806f00dc322812b058218cc00d828b00f2294c0f686e501ce0c2c6d9811a806f0b04184801b0516003c52a8079001217a431c8a5303961b7c0f685231b6602e2007c00b0012003c096801b147e0a2c315800d0bd2294c32386731042201c7718fb31439003e0078008803700dc50989f3007600c4507803d0036286c01c933b02de285c34b8a14807327cc00d8a1b1f66281c01e803b0062001c01b8a130c6200e43598a0b007e285c36486db013a1e4474c8a08807f27cc99d8a0e807b001c4f98a0f10de004c085838b057900ee4f99203141d00e61848307141200ec505403793e64aa45074031953a006c5d384eb143200f40968007172e2e2435a8013006e2d8c0188b39034e00e43668305061a0d9c032862922ee127a01ec01b09e22e9a01ccb4f1e6a2df201bc01b028a2e9a019c5f7001500c600d8fb3174d008691885ff1efe08dc0d98021062100ae2fc80268053002454892a916cd009e2f980088047004c03e800280431614075401d8402005200bc00d09e22afc0138023186e247c005801b002e2d1c6128c730be63ecc6388bb100560a2c63681ed0052170c71a8375003a1f643b380208053008c3208c46804f13ac013402398d62d1c005800d0062008c01580288063002c6128b47186e0b940198d7d146606fc7f180730062388a019c2e5186e2d1c635800306fa28cc039802d1cd600c69188ea4805b0b9415283972361008e00d8c73005a2d1c00d8c7303ba17b4011402f8bf2002a015c06b0bd231ac00684eb184a31c4145863100263c940158c7100060ebc1be802d89e230da015c6310d661a6c2c6917906ba31ba014cc71176203646364027803631ca010c0210425008e5d88c6d0b16008c3fc87430b6a311c1be8da70005008e0f68763042200860398a32803313dc1758386802b07b4000401186ae39d2007c5f30019001636380008007003400181451949000e00680051ab22e0c140800317e217cc2f68d531aaa325c0ee80871b3d00160028b830d9635240018bf11dea1b246ab86450cc2044c6aa4005850e18cc336800306120ccc0098b83053e00148bc8edb017100165f886b31aa617a464b80e71b65000e001804918a9000e00183091336267c00986cd000a35643198287001e356c358926700e222ac1ce8ef30d6e210c18784470caa05da007c0051ab20a1c31986cd06120ccc00982e5053e36e472840058d9a00345c18309002617cc2f68d531aaa162c02e4003801a000c0028b830be617b46a981f31aa9000e002899b0026356400780031ab5003e143821d0c5e1b2418486b1104620bc36d916924ce01c4324864b246a1dec34c8843048e0bdc02090dc800b181c0158afc80073564143821d05da181c199829f026d000600083df0029000618a8e43002a003c80c80052156023c0008f29000600448538019215e112c01083cd215a137422b85851f26125c06e818300461a3437980d12135008600c90af0022429c0008f29062a390c00a800f2032000c02791a90e16121c53490ad01a2115c2c2929f2135006626c80148023000479483151c86016400a800f20320014855808f00063ab48588011215a034c26c84dd215e3e4c02780dd030648446fb8f2b049a095485293092135004600a814f002a00647678021002242ba010c3151c86031c0008f290072000c0c19313015d00662148053005d005600a83f1002a390c00c813d04ca003c80c8021002a390c00c813d0b0a009c767802d1f29009e2c2816308524b247ca401980023ca401c8021000a42ac854835b001e4064001801901563b3c8f5815900a1005600a8021001e406401f8ecf02c605641e284372446020200ac03f1d9e42b400a802901a6009a014c005215642a448487b90e1e00fc767801500023ca40018a69004f01fc7214021802a003c80c91950ad20c5401390ad000a42ac85484491c8610dc0104027801e40642c2800f2032465400a402180023ca4001803901a6432c03b40159f26005439791eb00023ca406e800320aa011407f4015800a42ac8548f9306b611240008f2901ba017c0478003014a046475f90af1fce429482a8045002a0fec3e186f1038207147cc9090802b024c09a80050c0e020c12b82fb04d50046007901900223edc8c640118afa26ca007c015007e3b3c00790a700a601b4051400f8022005401f8ecf001e42b42b580052156000c01e812e8023003c00a90ad0ad600148558003002242a401090a7007a0f84721402180220f5c8544011878a0014855835b001e0054856856b01ae112c23c87cd0f66004200ac00f02f2001485580011e52000c01090a7008e005401383c507de0f6472190a9019e01dc91b8122804f003c0008f29004e3b3c18d87150e264844014804f2151009e0108027215200c40fa813c804f005400290ab001e112c0bc808f09ba013c7c991a900b6009c3904031802a003c0bc80052156012c78d8122805f4b6c96888770141) (ReplayFast.packedGroup 5 0x6600680191f662cc200cc019002e2a6479a8b7480330c3436682c10b8a0ccc00380311532006400980030d6a3c0a00cc0190a5e17fa008c1af05ea176408486e2800f00343638006801f0c341734007801a17e41c9800d0bda001c80380e6800f003c901800d0bf217cc4c983a1002211a40158007054a0b7426e8310800f00340178015000e469401b4015820a0a5c6624007801e480c006802f002211a46f580070bf217cc4c983a10056005418884d9004a009c1e680bb003d009e01e820c804b0e8400d825f1b5d0056127831109b231ec09d400f801a17e42f9800f234a17b401784ef09d60e84016863f01ce00dc4c1803e801f003c15380150b0604ea007c01108d200340158311007200342f985ed0bf200bc1b684d91dfa160c26e83c309aa13bc2758a830dc60eec0138013037e19647548d7314e2006c00781fd148629bc0128a1e807300342f685f9005e12dc020836d09b2160c26e83c309aa04ec2778a83102e0eec0ff82a7037e00dc01c4041896e00342f985ed0bf200bc00a91a5005a00dc073898309de00342fc84b7005e17cc00a91a5074218fc01fc0f507420034026802d020a3ea400d40378d061b941338042802b00340088469062200aa008c037001a1a0437185790dca066434685f30bda17e4017923307e2005407384db00224694021931124060b1c01ccd731306006a00ac2a509a6136c16d4011801a00dc1f8802f0d021b8c3728199246615e42f684d90d1a00ac07384db007200547dd8daf002206cc00685f3005600bc08f88bb06fa13ac9018b7080233a2c0398e231cb638147368063002205d412a80d508a23c441249220802b00341f886810dc617e42f684d90d1a17cc015801b017e00fc00a805706fa480c4fe4015802a2a0201fc3cf007b00041058e6a8073003401b86810dc615e42a085f3005600e45128a23017e004c50f855f0ade0df47748a208073003434086e309b617b407383f1005e1b940cc92330af213642f9802b007236bc1be84eb165a2fd4039801080732f1460281a7036500de00685f9005600dc01c84d9007900e601b800d0bf200ac95f8039054a00fa01cc00d257e00dc2fc802b00720a9c01fc13b007b0e4c1884039801a00bc2fc85ed0dc61a0c07386e71ee2093c0ca808521de3ee40008e71206a082c093801a806f00342fc85f3057e13341d08f7f24060242013c999023a157c1e0400f801e001c00b400f93ee003c51c933b145d003e0078027146d003e00684f1001e00ec51a862d006e1fe440f80390bda28ea01dc5e9001900e62388679050a006a013c0271462149401c8a35007628ba013c5c50c0e)) (q (ReplayFast.packedGroup 4 0x400380190bee005400292a90a5e0e4c0cd800b0a0e0ae415f8e5901f21504009829f130600c4014849f000615ba005c019006a001400685f7000e4aa47ca839301ce0a7c0058311130600a2005c3ad0015001601a8019002a00342fb80e7000e0ae41c980230009002e00384d90b0602f2002c6ab072606fc00d8d730122170c3208a9280071fb43f887890dfa45640374001801a3ecc0068145001a000407380030009000600686c70006002c201801f001a05bc5ad8bc3000e005400085f1001201cc08b92311306381407b80fd1771007e006816f002e00768d280fa803300cc006400596b62f0c65e81ed0009002e00685e91f6600343638003001a17dc0058b5b1786007465e4003800e0ccc00f800d1f66003400c80e700060c543638982803300ec00c401f853a03f49814019802e00640018333000e003400f85f1200e03ec08b923100470a7c4c1401f801a001c7b640199daa003200bc6c70019000e05f80030036007c00c8b930666001c018800d0d8e17a42f88015172200a41be8011002e1b341828022802300342f885e90d8e001c1538cc5072600440108f7f1cd60674072401f80322e4c19980070062003417282a50092005c2f486cd060a17c45c880290046271c1a281bf11761b9418583390f421bf414f866f22b1) (q (ReplayFast.packedGroup 2 0x17c4004803502de005400080070062006c23880bf002603bc008800b16922d74182800f1665002e003803100160062008c01b001a17a42f8800902de001c1538cc5002200840d380ac803311c45a18b3d11321fb46df400b800e00c431886cd060e398a002c00d0be20212001c00d000e3db4006803501ce) (ReplayFast.packedGroup 0 0xd09de005c01a8007001a000c0b78005003a008c00680030bd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32933 : (runProg 6 (evenMask 217) (s32933,get4 s32933 0) p32933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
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
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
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
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h22 h28 h38 h52 h64 h72 h76 h82 h84 h90 h94 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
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
  have u86 := (R u22 Z1076 22)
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
  have good : Claims4 f s32933 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,Z7377,(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R Z4745 u14 14) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,Z5485,Z1899,Z1899⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6752,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4022 u76 76),(R Z7541 u82 82),(R (R Z189 u72 72) u76 76)⟩,⟨(R u22 Z1193 22),(R Z4889 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2057,Z5582,Z2057,Z2057⟩,⟨(R u116 Z2910 116),Z6857,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z462 u14 14),Z4346,Z7712,(R Z462 u14 14)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5016 u14 14),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2302,Z5691,Z2302,Z2302⟩,⟨Z3339,Z7050,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z722 7),(R Z4534 u38 38),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u38 38),(R Z5149 u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u108 Z2493 108),Z5833,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3572,Z7197,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,Z7418,(R u65 Z25 65)⟩,⟨Z1041,(R Z4805 u76 76),Z1041,Z1041⟩,⟨Z1959,Z5511,Z1959,Z1959⟩,⟨(R Z2767 u125 125),Z6782,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4078 u14 14) u38 38),Z7583,(R Z295 u72 72)⟩,⟨Z1235,(R Z4952 u14 14),Z1235,Z1235⟩,⟨(R u57 Z2093 57),(R Z5606 u38 38),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2945 57),Z6893,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4400,(R Z7751 u28 28),(R Z540 u76 76)⟩,⟨(R u127 Z1586 127),(R Z5052 u14 14),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2347 u125 125),(R Z5726 u38 38),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,(R Z7089 u82 82),Z3386,Z3386⟩⟩,⟨⟨Z765,Z4564,Z765,Z765⟩,⟨Z1759,(R Z5185 u84 84),Z1759,Z1759⟩,⟨(R u121 Z2541 121),Z5959,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,Z7231,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z7463,(R u1 Z41 1)⟩,⟨(R u22 Z1087 22),(R (R Z4827 u38 38) u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u7 Z1981 7),Z5530,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2815 126),Z6806,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4114 u14 14),Z7615,(R u71 Z331 71)⟩,⟨Z1341,(R Z4973 u14 14),Z1341,Z1341⟩,⟨(R Z2160 u44 44),Z5635,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6940,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z629,Z4456,Z7800,Z629⟩,⟨Z1637,(R (R Z5104 u38 38) u84 84),Z1637,Z1637⟩,⟨Z2401,(R Z5745 u38 38),Z2401,Z2401⟩,⟨Z3445,(R Z7129 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z811,Z4650,Z811,Z811⟩,⟨(R u107 Z1808 107),Z5433,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2598 116),Z6609,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3663,Z7265,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3935,(R Z7503 u82 82),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z4854 u38 38) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z5559,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2862 127),Z6833,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4178 u84 84),Z7673,(R u1 Z398 1)⟩,⟨(R Z1393 u123 123),(R Z4992 u14 14),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u107 Z2228 107),Z5664,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 Z3257 127),Z6987,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,Z4502,Z691,Z691⟩,⟨(R u65 Z1689 65),(R Z5123 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2440 107),Z5776,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3506,Z7158,Z3506,Z3506⟩⟩,⟨⟨(R u22 Z883 22),Z4700,(R u22 Z883 22),(R u22 Z883 22)⟩,⟨(R u108 Z1853 108),(R Z5456 u38 38),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2652,Z6733,Z2652,Z2652⟩,⟨Z3737,(R (R Z7310 u28 28) u82 82),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R Z7398 u82 82),(R u1 Z13 1)⟩,⟨Z973,(R (R Z4754 u76 76) u84 84),Z973,Z973⟩,⟨Z1919,Z5490,Z1919,Z1919⟩,⟨Z2731,Z6756,Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4034 u76 76),(R Z7552 u82 82),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u22 Z1198 22),(R Z4901 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2067,Z5590,Z2067,Z2067⟩,⟨(R u116 Z2917 116),Z6863,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u90 Z483 90),Z4358,Z7718,(R u90 Z483 90)⟩,⟨(R u62 (R u22 Z1515 22) 62),(R Z5029 u14 14),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨Z2310,Z5698,Z2310,Z2310⟩,⟨Z3353,Z7065,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),(R Z4540 u38 38),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,(R Z5154 u84 84),Z1741,Z1741⟩,⟨Z2507,Z5841,Z2507,Z2507⟩,⟨Z3589,(R (R Z7205 u28 28) u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,Z7437,(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R Z4811 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1963,Z5516,Z1963,Z1963⟩,⟨Z2772,Z6787,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z305 7),(R Z4090 u14 14),(R Z7590 u28 28),(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4956 u14 14),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5612,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2961 121),(R Z6903 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z557,Z4410,(R Z7760 u28 28),Z557⟩,⟨(R u127 Z1594 127),(R Z5090 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u62 Z2360 62),(R Z5730 u38 38),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3413,(R Z7097 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z779 u14 14),Z4578,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1764,Z5418,Z1764,Z1764⟩,⟨(R u121 Z2548 121),Z6151,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z7241,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,Z7471,(R u1 Z45 1)⟩,⟨(R u22 Z1101 22),(R Z4835 u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u7 Z1990 7),(R Z5536 u38 38),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2828,Z6812,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z336 7),(R Z4136 u84 84),(R Z7633 u28 28),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R Z4977 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2173 108),Z5645,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6953 u82 82),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z641,(R Z4470 u38 38),Z7818,Z641⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5109 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2426 u43 43) u63 63),Z5761,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3469,Z7138,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z827 1),Z4658,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,Z5439,Z1822,Z1822⟩,⟨Z2632,Z6716,Z2632,Z2632⟩,⟨Z3689,Z7272,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3977 u76 76) u84 84),(R (R Z7512 u28 28) u82 82),Z141⟩,⟨(R u71 Z1165 71),(R Z4860 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z5564,Z2030,Z2030⟩,⟨(R u127 Z2869 127),(R Z6839 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4321,(R Z7689 u28 28),(R u65 Z415 65)⟩,⟨(R u90 Z1433 90),(R Z4997 u14 14),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5669,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7009,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4513 u38 38),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5130 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z5784,Z2454,Z2454⟩,⟨Z3515,Z7166,Z3515,Z3515⟩⟩,⟨⟨Z922,Z4712,Z922,Z922⟩,⟨(R u108 Z1859 108),(R Z5460 u38 38),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2694 116),(R Z6738 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3756,Z7326,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R Z7405 u82 82),(R u1 Z17 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4761 u76 76) u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1923,Z5497,Z1923,Z1923⟩,⟨Z2744,Z6761,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4052 u14 14) u84 84),(R Z7568 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1207,(R (R Z4909 u14 14) u84 84),Z1207,Z1207⟩,⟨(R Z2078 u72 72),Z5595,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u57 Z2935 57),Z6869,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z493,(R Z4378 u38 38),(R Z7735 u28 28),Z493⟩,⟨Z1559,(R Z5034 u14 14),Z1559,Z1559⟩,⟨Z2320,(R Z5709 u38 38),Z2320,Z2320⟩,⟨Z3372,Z7074,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),(R Z4548 u38 38),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1750,(R Z5172 u84 84),Z1750,Z1750⟩,⟨(R u57 Z2516 57),Z5855,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3596,Z7215,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R Z7446 u28 28),(R u65 Z33 65)⟩,⟨Z1075,(R Z4818 u76 76),Z1075,Z1075⟩,⟨Z1969,(R Z5521 u38 38),Z1969,Z1969⟩,⟨(R u62 Z2783 62),(R Z6795 u82 82),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4100 u14 14),(R Z7596 u28 28),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z4963 u14 14),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5625,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6910,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z599,Z4422,Z7771,Z599⟩,⟨Z1600,(R Z5095 u84 84),Z1600,Z1600⟩,⟨(R u126 Z2384 126),(R Z5735 u38 38),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,Z7102,Z3425,Z3425⟩⟩,⟨⟨Z788,Z4622,Z788,Z788⟩,⟨(R Z1787 u43 43),Z5424,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2581 u52 52),Z6331,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3644,(R Z7248 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R Z7489 u82 82),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R Z4842 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z5540 u38 38),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2849 u63 63),Z6820,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4150 u84 84),(R Z7646 u28 28),(R u7 Z340 7)⟩,⟨Z1373,(R Z4983 u14 14),Z1373,Z1373⟩,⟨(R Z2187 u122 122),(R Z5653 u38 38),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3182 62),Z6964,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z649,Z4476,Z649,Z649⟩,⟨Z1659,(R Z5113 u84 84),Z1659,Z1659⟩,⟨Z2431,Z5766,Z2431,Z2431⟩,⟨Z3488,Z7146,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z854 65),Z4674,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5444,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2637 u52 52),Z6720,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3706,Z7280,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z159,(R Z3990 u76 76),(R Z7516 u82 82),Z159⟩,⟨(R u71 Z1172 71),(R Z4864 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,Z5569,Z2047,Z2047⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6843 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4329,(R Z7694 u28 28),(R u65 Z424 65)⟩,⟨Z1464,(R (R Z5002 u14 14) u38 38),Z1464,Z1464⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5682,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3321,Z7022,Z3321,Z3321⟩⟩,⟨⟨Z705,(R Z4522 u38 38),Z705,Z705⟩,⟨(R u65 Z1704 65),(R (R Z5138 u38 38) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5820,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3522,Z7181,Z3522,Z3522⟩⟩,⟨⟨Z932,Z4724,Z932,Z932⟩,⟨(R u116 Z1863 116),Z5466,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2700 116),Z6742,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3761,Z7337,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R Z7413 u28 28),(R u65 Z21 65)⟩,⟨(R u22 Z1025 22),(R (R Z4765 u76 76) u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1954,Z5504,Z1954,Z1954⟩,⟨Z2757,Z6773,Z2757,Z2757⟩⟩,⟨⟨Z247,(R Z4068 u14 14),Z7577,Z247⟩,⟨(R (R (R Z1231 u72 72) u84 84) u86 86),(R (R Z4914 u14 14) u84 84),(R (R (R Z1231 u72 72) u84 84) u86 86),(R (R (R Z1231 u72 72) u84 84) u86 86)⟩,⟨(R Z2082 u72 72),(R Z5601 u38 38),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u57 Z2941 57),Z6877,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4390,(R Z7745 u28 28),(R Z515 u43 43)⟩,⟨(R Z1577 u63 63),(R Z5040 u14 14),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2342 u125 125),(R Z5713 u38 38),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3380,Z7079,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z751 71),Z4560,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,(R Z5176 u84 84),Z1755,Z1755⟩,⟨(R u57 Z2524 57),Z5863,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3613,Z7221,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R Z7452 u28 28),(R u1 Z37 1)⟩,⟨(R u22 Z1081 22),(R Z4822 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1974,Z5526,Z1974,Z1974⟩,⟨(R u126 Z2803 126),(R Z6799 u82 82),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4106 u14 14),Z7607,(R u71 Z327 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z4968 u14 14) u38 38),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2141,Z5630,Z2141,Z2141⟩,⟨(R u57 Z3022 57),Z6920,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4431,Z7782,(R Z621 u14 14)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5099 u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),(R Z5740 u38 38),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3434,Z7120,Z3434,Z3434⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),Z4640,(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R Z1791 u43 43),Z5428,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2586 u52 52),(R Z6493 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3651,(R Z7252 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3903 u84 84),(R Z7494 u82 82),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z4849 u38 38) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z5546,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2853 127),Z6826,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4164 u84 84),Z7660,(R u7 Z344 7)⟩,⟨(R Z1389 u123 123),(R Z4987 u14 14),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5658 u38 38),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 Z3193 62),(R Z6982 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z680,Z4490,Z680,Z680⟩,⟨(R u1 Z1669 1),(R Z5119 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u127 Z2435 127),Z5771,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3500,Z7152,Z3500,Z3500⟩⟩,⟨⟨(R u22 Z871 22),Z4688,(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R u108 Z1849 108),Z5450,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2645 116),Z6725,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3712,Z7301,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z164,(R Z4002 u76 76),(R (R Z7530 u28 28) u82 82),Z164⟩,⟨Z1182,(R Z4883 u76 76),Z1182,Z1182⟩,⟨(R Z2052 u38 38),Z5575,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6849,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z440,Z4338,Z7706,Z440⟩,⟨Z1485,(R (R Z5010 u14 14) u38 38),Z1485,Z1485⟩,⟨(R u108 Z2285 108),Z5687,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3328,Z7045,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),(R Z4529 u38 38),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1715,(R (R Z5143 u38 38) u84 84),Z1715,Z1715⟩,⟨(R u108 Z2485 108),Z5825,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3531,(R Z7192 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z943,(R (R Z4738 u14 14) u76 76),Z943,Z943⟩,⟨(R Z1893 u38 38),Z5470,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 Z2709 116),Z6748,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3776,Z7364,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,Z7383,(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R (R Z4747 u14 14) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1900,Z5486,Z1900,Z1900⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6753,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4024 u76 76),(R Z7546 u82 82),(R (R Z190 u72 72) u84 84)⟩,⟨(R u22 Z1194 22),(R Z4890 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2058,Z5584,Z2058,Z2058⟩,⟨(R u116 Z2911 116),Z6858,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4348,Z7713,(R (R Z465 u14 14) u26 26)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5017 u14 14),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2304,Z5694,Z2304,Z2304⟩,⟨Z3341,Z7061,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),(R Z4535 u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u38 38),(R Z5150 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2495,Z5835,Z2495,Z2495⟩,⟨Z3574,(R Z7202 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,Z7428,(R u65 Z26 65)⟩,⟨Z1049,(R Z4806 u76 76),Z1049,Z1049⟩,⟨Z1960,Z5513,Z1960,Z1960⟩,⟨(R Z2769 u125 125),(R Z6783 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4080 u14 14) u38 38),Z7587,(R (R Z296 u72 72) u86 86)⟩,⟨(R u57 Z1248 57),(R Z4953 u14 14),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z5609,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2946 57),Z6894,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z547,Z4403,(R Z7753 u28 28),Z547⟩,⟨(R u127 Z1588 127),(R Z5054 u14 14),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2348,(R Z5727 u38 38),Z2348,Z2348⟩,⟨Z3388,(R Z7090 u82 82),Z3388,Z3388⟩⟩,⟨⟨Z775,Z4568,Z775,Z775⟩,⟨Z1760,(R Z5187 u84 84),Z1760,Z1760⟩,⟨(R u121 Z2542 121),Z6009,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,Z7232,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z7465,(R u1 Z42 1)⟩,⟨(R u22 Z1088 22),(R Z4828 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u7 Z1984 7),(R Z5532 u38 38),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2821 u86 86),(R Z6808 u28 28),(R Z2821 u86 86),(R Z2821 u86 86)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4116 u14 14),Z7618,(R u71 Z332 71)⟩,⟨Z1355,(R Z4974 u14 14),Z1355,Z1355⟩,⟨(R Z2162 u44 44),Z5636,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6941,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z631,Z4460,Z7803,Z631⟩,⟨Z1638,(R Z5105 u84 84),Z1638,Z1638⟩,⟨Z2403,(R Z5747 u38 38),Z2403,Z2403⟩,⟨Z3446,(R Z7130 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),Z4651,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z5436,Z1814,Z1814⟩,⟨(R (R Z2611 u82 82) u122 122),Z6611,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3665,Z7266,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3943,(R Z7504 u82 82),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z4855 u38 38) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z5560,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2865 127),Z6834,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4182 u84 84),Z7675,(R u1 Z401 1)⟩,⟨(R u90 Z1421 90),(R Z4994 u14 14),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u107 Z2233 107),Z5665,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z6994 u28 28),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z693,Z4504,Z693,Z693⟩,⟨(R u65 Z1692 65),(R Z5124 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2441 127),Z5777,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3509,Z7160,Z3509,Z3509⟩⟩,⟨⟨(R Z888 u26 26),Z4702,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u108 Z1855 108),(R Z5457 u38 38),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2655,(R Z6734 u82 82),Z2655,Z2655⟩,⟨Z3738,(R Z7314 u82 82),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R Z7400 u82 82),(R u1 Z14 1)⟩,⟨Z976,(R (R Z4755 u76 76) u84 84),Z976,Z976⟩,⟨Z1920,Z5491,Z1920,Z1920⟩,⟨Z2735,Z6757,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4038 u76 76),(R Z7554 u82 82),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1200,(R (R Z4906 u14 14) u84 84),Z1200,Z1200⟩,⟨Z2068,Z5591,Z2068,Z2068⟩,⟨Z2920,Z6864,Z2920,Z2920⟩⟩,⟨⟨(R u90 Z485 90),Z4360,Z7720,(R u90 Z485 90)⟩,⟨Z1553,(R Z5031 u14 14),Z1553,Z1553⟩,⟨Z2313,Z5702,Z2313,Z2313⟩,⟨Z3355,(R Z7068 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z739 71),(R Z4542 u38 38),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,(R Z5155 u84 84),Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z5847,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z7208 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,Z7438,(R u65 Z30 65)⟩,⟨(R Z1072 u86 86),(R Z4813 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1965,Z5517,Z1965,Z1965⟩,⟨(R u62 Z2774 62),Z6788,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4092 u14 14),(R Z7591 u28 28),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4958 u14 14),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2115 121),Z5613,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),Z6905,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4412,(R Z7762 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨(R u127 Z1595 127),(R (R Z5091 u38 38) u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2377 126),(R Z5732 u38 38),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,Z7099,Z3415,Z3415⟩⟩,⟨⟨(R Z780 u14 14),Z4580,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1766,Z5419,Z1766,Z1766⟩,⟨(R u121 Z2550 121),(R Z6195 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3633,Z7242,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,Z7474,(R u65 Z62 65)⟩,⟨(R u22 Z1102 22),(R Z4836 u76 76),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u7 Z1992 7),(R Z5537 u38 38),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2829,Z6813,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z337 7),(R Z4140 u84 84),Z7637,(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z4979 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2175 108),Z5647,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6954 u82 82),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z644,(R Z4471 u38 38),Z7820,Z644⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5110 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u107 Z2428 107),Z5762,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3470,Z7139,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),Z4662,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z5440,Z1825,Z1825⟩,⟨Z2633,(R Z6717 u82 82),Z2633,Z2633⟩,⟨Z3690,Z7273,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z155,(R (R Z3978 u76 76) u84 84),(R Z7513 u82 82),Z155⟩,⟨(R u71 Z1167 71),(R Z4861 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z5566,Z2035,Z2035⟩,⟨Z2874,(R Z6840 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z418 65),Z4322,(R Z7690 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4998 u14 14),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5670,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7011,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4514 u38 38),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5131 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z5786,Z2463,Z2463⟩,⟨Z3517,Z7176,Z3517,Z3517⟩⟩,⟨⟨Z924,Z4714,Z924,Z924⟩,⟨(R u116 Z1860 116),(R Z5461 u38 38),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2695 116),Z6739,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3757,Z7332,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R Z7406 u82 82),(R u1 Z18 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4762 u76 76) u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1951,Z5499,Z1951,Z1951⟩,⟨Z2748,Z6767,Z2748,Z2748⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4062 u14 14),Z7569,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1217,(R (R (R Z4910 u14 14) u38 38) u84 84),Z1217,Z1217⟩,⟨(R Z2079 u72 72),Z5596,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u57 Z2938 57),Z6871,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z496,(R Z4380 u38 38),(R Z7736 u28 28),Z496⟩,⟨Z1564,(R Z5036 u14 14),Z1564,Z1564⟩,⟨Z2332,(R Z5710 u38 38),Z2332,Z2332⟩,⟨Z3373,Z7075,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),Z4557,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1751,(R Z5173 u84 84),Z1751,Z1751⟩,⟨(R u57 Z2518 57),Z5857,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3608,(R Z7217 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R Z7447 u28 28),(R u65 Z34 65)⟩,⟨(R u22 Z1077 22),(R Z4819 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1971,Z5522,Z1971,Z1971⟩,⟨(R u62 (R u22 Z2787 22) 62),(R (R Z6796 u28 28) u82 82),(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4102 u14 14),Z7598,(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R Z4964 u14 14),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z5626,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6911,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z615,(R Z4426 u38 38),Z7773,Z615⟩,⟨Z1606,(R Z5096 u84 84),Z1606,Z1606⟩,⟨(R u126 Z2386 126),(R Z5736 u38 38),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,Z7104,Z3427,Z3427⟩⟩,⟨⟨Z794,Z4624,Z794,Z794⟩,⟨Z1788,Z5425,Z1788,Z1788⟩,⟨(R Z2582 u52 52),Z6405,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3645,(R Z7249 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7490 u82 82),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z4844 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z5543,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2850 u63 63),Z6821,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4152 u84 84),(R Z7647 u28 28),(R u7 Z341 7)⟩,⟨Z1375,(R Z4984 u14 14),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5655 u38 38),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 Z3183 62),Z6965,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z650,Z4482,Z650,Z650⟩,⟨(R u1 Z1663 1),(R Z5115 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2432 107),Z5768,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3489,Z7147,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z856 65),Z4675,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1845,Z5446,Z1845,Z1845⟩,⟨(R Z2638 u52 52),Z6722,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3707,Z7282,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z161,(R Z3994 u76 76),(R Z7517 u82 82),Z161⟩,⟨(R u71 Z1174 71),(R Z4866 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2048,Z5570,Z2048,Z2048⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6845 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4330,Z7698,(R u65 Z427 65)⟩,⟨Z1469,(R (R Z5005 u14 14) u38 38),Z1469,Z1469⟩,⟨(R u108 Z2279 108),Z5683,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3322,Z7024,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),(R Z4524 u38 38),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R (R Z5140 u38 38) u84 84),Z1706,Z1706⟩,⟨(R (R Z2479 u44 44) u64 64),Z5821,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3524,Z7182,Z3524,Z3524⟩⟩,⟨⟨Z938,(R (R (R Z4733 u14 14) u76 76) u84 84),Z938,Z938⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5467,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2703 116),Z6743,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3762,Z7347,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,Z7415,(R u65 Z22 65)⟩,⟨(R u22 Z1028 22),(R (R Z4766 u76 76) u84 84),(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨Z1955,Z5506,Z1955,Z1955⟩,⟨Z2758,Z6774,Z2758,Z2758⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4070 u14 14),(R Z7578 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R Z1232 u72 72) u86 86),(R (R Z4917 u14 14) u84 84),(R (R Z1232 u72 72) u86 86),(R (R Z1232 u72 72) u86 86)⟩,⟨Z2083,(R Z5602 u38 38),Z2083,Z2083⟩,⟨(R u57 Z2942 57),Z6886,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4392,(R Z7747 u28 28),(R Z518 u43 43)⟩,⟨(R Z1578 u63 63),(R Z5045 u14 14),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2344 u125 125),(R Z5714 u38 38),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3382,(R Z7082 u82 82),Z3382,Z3382⟩⟩,⟨⟨Z754,Z4561,Z754,Z754⟩,⟨Z1756,(R Z5179 u84 84),Z1756,Z1756⟩,⟨(R u57 Z2525 57),Z5864,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3614,Z7222,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,Z7454,(R u1 Z38 1)⟩,⟨(R u22 Z1082 22),(R Z4823 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1975,Z5527,Z1975,Z1975⟩,⟨(R u126 Z2806 126),(R Z6800 u82 82),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4108 u14 14),Z7609,(R u71 Z328 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4969 u14 14),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2145,Z5632,Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z6921,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z623 u14 14),Z4438,Z7784,(R Z623 u14 14)⟩,⟨(R Z1630 u64 64),(R Z5100 u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 Z2393 126),(R Z5741 u38 38),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3437,Z7121,Z3437,Z3437⟩⟩,⟨⟨(R Z808 u72 72),Z4642,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u107 Z1793 107),Z5429,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2587 116),(R Z6495 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3656,(R Z7256 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3915,(R Z7495 u82 82),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z4851 u38 38) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z5547,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2856 127),(R Z6829 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z387,(R Z4166 u84 84),Z7661,Z387⟩,⟨(R Z1390 u123 123),(R Z4988 u14 14),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5659 u38 38),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R (R u62 Z3194 62) u64 64),Z6983,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z683,Z4492,Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z5120 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2437 127),Z5772,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3501,Z7153,Z3501,Z3501⟩⟩,⟨⟨(R u22 Z876 22),Z4695,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u116 Z1850 116),Z5451,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2646 116),Z6726,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3713,Z7302,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4006 u38 38) u76 76),(R Z7533 u82 82),Z165⟩,⟨Z1187,(R Z4885 u76 76),Z1187,Z1187⟩,⟨(R Z2053 u38 38),Z5578,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z2905 116),Z6850,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z444,Z4340,Z7707,Z444⟩,⟨Z1487,(R Z5013 u14 14),Z1487,Z1487⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5688,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3333,Z7046,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),(R Z4530 u38 38),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,(R (R Z5144 u38 38) u84 84),Z1720,Z1720⟩,⟨(R u108 Z2487 108),Z5826,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3534,Z7194,Z3534,Z3534⟩⟩,⟨⟨Z958,(R (R Z4739 u14 14) u76 76),Z958,Z958⟩,⟨(R Z1894 u38 38),Z5471,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 Z2713 116),Z6749,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3778,Z7370,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,Z7385,(R u1 Z7 1)⟩,⟨Z969,(R (R Z4748 u14 14) u76 76),Z969,Z969⟩,⟨Z1902,Z5488,Z1902,Z1902⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z6754 u28 28),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4026 u76 76),(R Z7547 u82 82),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u22 Z1195 22),(R Z4898 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2061,(R Z5587 u38 38),Z2061,Z2061⟩,⟨Z2914,Z6860,Z2914,Z2914⟩⟩,⟨⟨(R u90 Z472 90),Z4354,Z7715,(R u90 Z472 90)⟩,⟨(R u62 Z1504 62),(R Z5018 u14 14),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2306,Z5695,Z2306,Z2306⟩,⟨Z3351,Z7062,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),(R Z4538 u38 38),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1738 u38 38),(R Z5151 u84 84),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u108 Z2498 108),Z5839,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3575,(R Z7203 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R Z7434 u28 28),(R u65 Z27 65)⟩,⟨Z1060,(R Z4807 u76 76),Z1060,Z1060⟩,⟨Z1961,Z5514,Z1961,Z1961⟩,⟨(R Z2770 u125 125),Z6785,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4082 u14 14),(R Z7588 u28 28),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4954 u14 14),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2102 57),Z5610,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z548,Z4404,(R Z7754 u28 28),Z548⟩,⟨(R u127 Z1589 127),(R Z5088 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u62 Z2351 62),(R Z5728 u38 38),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,(R Z7092 u82 82),Z3390,Z3390⟩⟩,⟨⟨Z776,Z4570,Z776,Z776⟩,⟨Z1761,(R Z5188 u84 84),Z1761,Z1761⟩,⟨(R u121 Z2544 121),Z6011,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3619,(R Z7238 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,Z7468,(R u1 Z43 1)⟩,⟨(R u22 Z1098 22),(R Z4833 u76 76),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u7 Z1986 7),(R Z5534 u38 38),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z6810,Z2825,Z2825⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4130 u84 84),Z7620,(R (R u71 Z333 71) u72 72)⟩,⟨Z1358,(R Z4975 u14 14),Z1358,Z1358⟩,⟨(R u108 Z2164 108),Z5639,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z6949 u28 28) u82 82),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z632,Z4462,Z7809,Z632⟩,⟨Z1640,(R Z5107 u84 84),Z1640,Z1640⟩,⟨Z2405,(R Z5748 u38 38),Z2405,Z2405⟩,⟨Z3447,(R Z7131 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),Z4652,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z5437,Z1818,Z1818⟩,⟨Z2613,Z6713,Z2613,Z2613⟩,⟨Z3668,Z7267,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R Z7506 u82 82),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z4856 u38 38) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z5562,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2866 127),Z6836,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4184 u84 84),Z7677,(R u1 Z402 1)⟩,⟨(R u90 Z1424 90),(R Z4995 u14 14),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5666,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z6995 u28 28),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z696,Z4506,Z696,Z696⟩,⟨(R u65 Z1694 65),(R Z5125 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z5780,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3510,Z7162,Z3510,Z3510⟩⟩,⟨⟨Z917,Z4704,Z917,Z917⟩,⟨Z1857,(R Z5458 u38 38),Z1857,Z1857⟩,⟨(R Z2665 u123 123),Z6735,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3739,Z7320,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R Z7403 u82 82),(R u1 Z15 1)⟩,⟨Z982,(R (R Z4756 u76 76) u84 84),Z982,Z982⟩,⟨Z1921,Z5494,Z1921,Z1921⟩,⟨Z2740,Z6758,Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4042 u76 76),(R Z7558 u82 82),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1201,(R (R Z4907 u14 14) u84 84),Z1201,Z1201⟩,⟨Z2070,Z5592,Z2070,Z2070⟩,⟨(R u116 Z2923 116),Z6866,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u90 Z486 90),Z4362,Z7722,(R u90 Z486 90)⟩,⟨Z1554,(R Z5032 u14 14),Z1554,Z1554⟩,⟨Z2316,Z5703,Z2316,Z2316⟩,⟨Z3357,Z7071,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z740 71),(R Z4543 u38 38),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,(R Z5165 u84 84),Z1744,Z1744⟩,⟨(R u57 Z2512 57),Z5848,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R Z7209 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R Z7444 u28 28),(R u65 Z31 65)⟩,⟨(R Z1073 u86 86),(R Z4814 u76 76),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨Z1966,Z5518,Z1966,Z1966⟩,⟨(R u62 Z2777 62),Z6790,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4094 u14 14),(R Z7592 u28 28),(R u7 Z310 7)⟩,⟨(R u121 Z1274 121),(R Z4959 u14 14),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z5614,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z6906,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4414,Z7769,(R (R Z571 u28 28) u44 44)⟩,⟨(R u127 Z1597 127),(R Z5092 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2380 126),(R Z5733 u38 38),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z7100,Z3422,Z3422⟩⟩,⟨⟨Z783,Z4582,Z783,Z783⟩,⟨Z1768,(R Z5420 u38 38),Z1768,Z1768⟩,⟨Z2556,Z6245,Z2556,Z2556⟩,⟨Z3641,Z7243,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,Z7476,(R u65 Z63 65)⟩,⟨Z1129,(R (R Z4838 u38 38) u76 76),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z5538 u38 38),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2831,Z6818,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z338 7),(R Z4142 u84 84),Z7642,(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R (R Z4980 u14 14) u38 38),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2177 108),Z5648,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6959,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z646,(R Z4472 u38 38),Z7824,Z646⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5111 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2429,Z5764,Z2429,Z2429⟩,⟨Z3471,Z7140,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),Z4666,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z5441,Z1831,Z1831⟩,⟨(R Z2634 u52 52),Z6718,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,Z7275,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z156,(R (R Z3979 u76 76) u84 84),(R Z7514 u82 82),Z156⟩,⟨(R u71 Z1169 71),(R Z4862 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2036,Z5567,Z2036,Z2036⟩,⟨Z2878,(R Z6841 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),(R Z4326 u38 38),(R Z7691 u28 28),(R u65 Z421 65)⟩,⟨Z1447,(R Z4999 u14 14),Z1447,Z1447⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5680,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3317,Z7016,Z3317,Z3317⟩⟩,⟨⟨(R Z703 u94 94),(R Z4515 u38 38),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5134 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2469,Z5817,Z2469,Z2469⟩,⟨Z3519,(R Z7178 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z926,Z4716,Z926,Z926⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5462 u38 38),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2697 116),Z6740,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3759,(R Z7333 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,Z7411,(R u65 Z19 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4763 u76 76) u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1952,Z5500,Z1952,Z1952⟩,⟨Z2749,Z6771,Z2749,Z2749⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4064 u14 14),Z7572,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u86 86),(R (R Z4911 u14 14) u84 84),(R (R (R Z1229 u72 72) u84 84) u86 86),(R (R (R Z1229 u72 72) u84 84) u86 86)⟩,⟨(R Z2080 u72 72),(R Z5598 u38 38),(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨(R u57 Z2939 57),Z6873,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z499,Z4382,(R Z7741 u28 28),Z499⟩,⟨Z1565,(R Z5038 u14 14),Z1565,Z1565⟩,⟨Z2334,(R Z5711 u38 38),Z2334,Z2334⟩,⟨Z3375,Z7076,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),Z4558,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,(R Z5174 u84 84),Z1753,Z1753⟩,⟨(R u57 Z2521 57),Z5858,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3610,Z7219,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R Z7448 u28 28),Z35⟩,⟨(R u22 Z1078 22),(R Z4820 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1972,Z5524,Z1972,Z1972⟩,⟨(R u62 (R u22 Z2790 22) 62),(R Z6797 u82 82),(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4103 u14 14),Z7599,(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R Z4966 u14 14),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z5628,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6912,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z618,Z4429,Z7776,Z618⟩,⟨Z1614,(R Z5097 u84 84),Z1614,Z1614⟩,⟨(R u126 Z2388 126),(R Z5738 u38 38),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,Z7110,Z3428,Z3428⟩⟩,⟨⟨Z800,Z4636,Z800,Z800⟩,⟨(R Z1789 u43 43),Z5426,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2584 u52 52),Z6419,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3647,(R Z7250 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3895 u76 76),(R (R Z7491 u28 28) u82 82),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R Z4845 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z5544,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2851 u63 63),Z6822,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4158 u84 84),(R Z7649 u28 28),(R u7 Z342 7)⟩,⟨Z1378,(R Z4985 u14 14),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5656 u38 38),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 Z3191 62),Z6966,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z651,Z4484,Z651,Z651⟩,⟨(R u1 Z1666 1),(R (R Z5116 u38 38) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5769,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3491,Z7149,Z3491,Z3491⟩⟩,⟨⟨(R Z859 u82 82),Z4682,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u108 Z1846 108),Z5447,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2640 116),Z6723,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3708,Z7284,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z162,(R Z3996 u76 76),(R (R Z7524 u28 28) u82 82),Z162⟩,⟨(R u71 Z1175 71),(R Z4877 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2049,Z5573,Z2049,Z2049⟩,⟨(R Z2902 u64 64),(R Z6847 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4331,Z7699,(R u65 Z430 65)⟩,⟨Z1470,(R (R Z5008 u14 14) u38 38),Z1470,Z1470⟩,⟨(R u108 Z2280 108),Z5684,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3326,Z7042,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),(R Z4526 u38 38),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R (R Z5141 u38 38) u84 84),Z1712,Z1712⟩,⟨(R (R Z2480 u44 44) u64 64),Z5823,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3527,Z7183,Z3527,Z3527⟩⟩,⟨⟨Z940,(R (R Z4736 u14 14) u76 76),Z940,Z940⟩,⟨Z1871,Z5468,Z1871,Z1871⟩,⟨(R u116 Z2704 116),Z6745,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3763,(R Z7356 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,Z7416,(R u65 Z23 65)⟩,⟨(R u22 Z1032 22),(R Z4801 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1956,Z5509,Z1956,Z1956⟩,⟨Z2761,(R Z6779 u82 82),Z2761,Z2761⟩⟩,⟨⟨Z291,(R Z4074 u14 14),Z7581,Z291⟩,⟨(R (R Z1233 u72 72) u84 84),(R (R Z4918 u14 14) u84 84),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u57 Z2089 57),(R Z5604 u38 38),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2943 57),Z6888,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4394,(R Z7748 u28 28),(R Z519 u43 43)⟩,⟨(R Z1579 u63 63),(R Z5049 u14 14),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2345 u125 125),(R Z5715 u38 38),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3384,(R Z7084 u82 82),Z3384,Z3384⟩⟩,⟨⟨Z758,Z4562,Z758,Z758⟩,⟨Z1757,(R Z5181 u84 84),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z5869,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z7224,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,Z7455,(R u1 Z39 1)⟩,⟨(R u22 Z1084 22),(R Z4824 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1976,Z5528,Z1976,Z1976⟩,⟨(R u126 Z2809 126),(R Z6801 u82 82),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4110 u14 14),Z7612,(R u71 Z329 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z4971 u14 14),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2157 u44 44),Z5633,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3071,(R Z6922 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z625,Z4442,Z7786,Z625⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5102 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),(R Z5743 u38 38),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3441,Z7122,Z3441,Z3441⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),Z4644,(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R u107 Z1799 107),Z5431,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2589 116),Z6577,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3658,Z7258,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3918,(R Z7496 u82 82),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z4852 u38 38) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z5548,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2859 127),Z6831,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4170 u84 84),Z7667,(R u1 Z389 1)⟩,⟨(R Z1391 u123 123),(R Z4989 u14 14),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5660 u38 38),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3207 126),Z6985,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z685,Z4494,Z685,Z685⟩,⟨(R u1 Z1674 1),(R Z5121 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2438 107),Z5774,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,Z7155,Z3503,Z3503⟩⟩,⟨⟨(R u22 Z877 22),Z4698,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1851,Z5452,Z1851,Z1851⟩,⟨(R u116 Z2649 116),Z6728,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3733,(R Z7308 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z166,(R Z4010 u76 76),(R Z7539 u82 82),Z166⟩,⟨Z1189,(R Z4886 u76 76),Z1189,Z1189⟩,⟨(R Z2054 u38 38),Z5579,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2907,Z6851,Z2907,Z2907⟩⟩,⟨⟨Z455,Z4342,Z7709,Z455⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5014 u14 14),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2295,Z5689,Z2295,Z2295⟩,⟨Z3335,Z7047,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),(R Z4531 u38 38),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R (R Z5145 u38 38) u84 84),Z1726,Z1726⟩,⟨Z2489,Z5829,Z2489,Z2489⟩,⟨Z3546,Z7195,Z3546,Z3546⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4741 u14 14) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1895 u38 38),Z5481,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6750 u82 82),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3780,Z7371,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3787,Z7387,(R u1 Z11 1)⟩,⟨Z971,(R (R Z4753 u76 76) u84 84),Z971,Z971⟩,⟨Z1905,Z5489,Z1905,Z1905⟩,⟨Z2719,Z6755,Z2719,Z2719⟩⟩,⟨⟨Z194,(R Z4030 u76 76),(R Z7549 u82 82),Z194⟩,⟨(R u22 Z1197 22),(R Z4899 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2064,Z5588,Z2064,Z2064⟩,⟨(R u116 Z2916 116),Z6862,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u90 Z476 90),Z4356,Z7717,(R u90 Z476 90)⟩,⟨(R u62 (R u22 Z1509 22) 62),(R Z5019 u14 14),(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨Z2308,Z5696,Z2308,Z2308⟩,⟨Z3352,Z7063,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),(R Z4539 u38 38),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,(R Z5153 u84 84),Z1740,Z1740⟩,⟨(R Z2504 u128 128),Z5840,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3579,(R Z7204 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,Z7436,(R u65 Z28 65)⟩,⟨Z1067,(R Z4809 u76 76),Z1067,Z1067⟩,⟨Z1962,Z5515,Z1962,Z1962⟩,⟨(R Z2771 u125 125),Z6786,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4084 u14 14),(R Z7589 u28 28),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z4955 u14 14) u38 38),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2105 u43 43),Z5611,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z2948 57),Z6896,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z551,Z4408,(R Z7756 u28 28),Z551⟩,⟨(R u127 Z1592 127),(R Z5089 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u62 Z2354 62),(R Z5729 u38 38),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3412,Z7096,Z3412,Z3412⟩⟩,⟨⟨Z777,Z4576,Z777,Z777⟩,⟨Z1762,(R Z5190 u84 84),Z1762,Z1762⟩,⟨(R u121 Z2547 121),Z6149,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z7240,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z7469,(R u1 Z44 1)⟩,⟨(R u22 Z1100 22),(R Z4834 u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u7 Z1987 7),(R Z5535 u38 38),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,Z6811,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),(R Z4132 u84 84),Z7624,(R u7 Z335 7)⟩,⟨Z1361,(R Z4976 u14 14),Z1361,Z1361⟩,⟨(R u108 Z2166 108),Z5641,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6950 u82 82),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z635,(R Z4469 u38 38),Z7811,Z635⟩,⟨Z1649,(R Z5108 u84 84),Z1649,Z1649⟩,⟨(R Z2423 u43 43),(R Z5750 u38 38),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3449,(R Z7132 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z823 1),Z4654,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,Z5438,Z1819,Z1819⟩,⟨Z2629,Z6714,Z2629,Z2629⟩,⟨Z3670,Z7269,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3974 u14 14) u76 76),(R Z7511 u82 82),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z4857 u38 38) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z5563,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2868 127),Z6838,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4316,(R Z7688 u28 28),(R u1 Z405 1)⟩,⟨Z1427,(R Z4996 u14 14),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5668,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7003,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4508,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5127 u38 38) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z5783,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3512,Z7164,Z3512,Z3512⟩⟩,⟨⟨Z919,Z4710,Z919,Z919⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5459 u38 38),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2693 116),Z6737,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3754,(R Z7322 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R Z7404 u82 82),(R u1 Z16 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4757 u38 38) u76 76) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1922,Z5496,Z1922,Z1922⟩,⟨Z2741,Z6759,Z2741,Z2741⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4050 u14 14) u84 84),Z7567,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1202,(R (R Z4908 u14 14) u84 84),Z1202,Z1202⟩,⟨Z2073,Z5594,Z2073,Z2073⟩,⟨(R Z2928 u128 128),Z6868,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4376,(R Z7734 u28 28),(R Z488 u76 76)⟩,⟨Z1555,(R Z5033 u14 14),Z1555,Z1555⟩,⟨Z2318,Z5705,Z2318,Z2318⟩,⟨Z3359,(R Z7072 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),(R Z4546 u38 38),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,(R Z5166 u84 84),Z1746,Z1746⟩,⟨(R u57 Z2515 57),Z5850,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3594,(R Z7210 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R Z7445 u28 28),(R u65 Z32 65)⟩,⟨(R Z1074 u86 86),(R (R Z4815 u38 38) u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1968,Z5519,Z1968,Z1968⟩,⟨(R u62 (R u22 Z2781 22) 62),(R Z6794 u82 82),(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4096 u14 14),(R Z7594 u28 28),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z4962 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5615,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6909,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4416,Z7770,(R (R Z572 u28 28) u44 44)⟩,⟨(R u127 Z1598 127),(R Z5094 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2382 126),(R Z5734 u38 38),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,Z7101,Z3424,Z3424⟩⟩,⟨⟨(R Z784 u14 14),Z4584,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1771,Z5421,Z1771,Z1771⟩,⟨Z2560,(R Z6255 u28 28),Z2560,Z2560⟩,⟨Z3642,Z7247,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,Z7478,(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R Z4839 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z5539 u38 38),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,(R Z6819 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4146 u38 38) u84 84),(R Z7645 u28 28),(R u7 Z339 7)⟩,⟨Z1372,(R Z4981 u14 14),Z1372,Z1372⟩,⟨Z2180,Z5650,Z2180,Z2180⟩,⟨(R u62 Z3181 62),(R Z6961 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z647,Z4474,Z7834,Z647⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5112 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 Z2430 127),Z5765,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3472,Z7145,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z853 65),Z4668,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5443 u38 38),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2635 u52 52),Z6719,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3696,Z7278,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3980 u76 76) u84 84),(R Z7515 u82 82),Z158⟩,⟨(R u71 Z1171 71),(R Z4863 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2038,Z5568,Z2038,Z2038⟩,⟨Z2888,(R Z6842 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),(R Z4328 u38 38),(R Z7692 u28 28),(R u65 Z422 65)⟩,⟨Z1461,(R Z5000 u14 14),Z1461,Z1461⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5681,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3319,Z7017,Z3319,Z3319⟩⟩,⟨⟨(R Z704 u94 94),(R Z4516 u38 38),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5135 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5819,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3521,Z7180,Z3521,Z3521⟩⟩,⟨⟨Z930,Z4722,Z930,Z930⟩,⟨(R u108 Z1862 108),Z5465,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 Z2698 116),Z6741,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3760,Z7334,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7412,(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4764 u76 76) u84 84),Z1023,Z1023⟩,⟨Z1953,Z5503,Z1953,Z1953⟩,⟨Z2755,Z6772,Z2755,Z2755⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4066 u14 14),Z7573,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R Z4913 u14 14) u84 84),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨(R Z2081 u72 72),(R Z5600 u38 38),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u57 Z2940 57),Z6875,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z514,Z4384,(R Z7743 u28 28),Z514⟩,⟨Z1574,(R Z5039 u14 14),Z1574,Z1574⟩,⟨Z2336,(R Z5712 u38 38),Z2336,Z2336⟩,⟨Z3376,Z7077,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),Z4559,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R Z5175 u84 84),Z1754,Z1754⟩,⟨(R u57 Z2522 57),Z5860,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3611,Z7220,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R Z7450 u28 28),(R u1 Z36 1)⟩,⟨(R u22 Z1079 22),(R Z4821 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1973,Z5525,Z1973,Z1973⟩,⟨(R u126 Z2800 126),(R Z6798 u82 82),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4104 u14 14),Z7605,(R u71 Z326 71)⟩,⟨(R u90 Z1317 90),(R Z4967 u14 14),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2136,Z5629,Z2136,Z2136⟩,⟨(R u57 Z3020 57),(R Z6918 u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4430,Z7777,(R Z620 u14 14)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5098 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),(R Z5739 u38 38),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,Z7112,Z3430,Z3430⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z4638,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨(R Z1790 u43 43),Z5427,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2585,(R Z6455 u28 28),Z2585,Z2585⟩,⟨Z3649,(R Z7251 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,(R Z3899 u14 14),(R Z7492 u82 82),Z88⟩,⟨(R u7 Z1141 7),(R Z4846 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z5545,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2852,Z6823,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z343 7),(R Z4162 u84 84),Z7654,(R u7 Z343 7)⟩,⟨Z1379,(R Z4986 u14 14),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5657 u38 38),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 Z3192 62),Z6976,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z679,Z4486,Z679,Z679⟩,⟨(R u1 Z1668 1),(R Z5117 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2434 107),Z5770,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3498,Z7151,Z3498,Z3498⟩⟩,⟨⟨Z868,Z4686,Z868,Z868⟩,⟨(R u116 Z1847 116),Z5448,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2642 116),Z6724,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3710,Z7286,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z163,(R Z3998 u76 76),(R (R Z7525 u28 28) u82 82),Z163⟩,⟨Z1177,(R Z4881 u76 76),Z1177,Z1177⟩,⟨Z2050,Z5574,Z2050,Z2050⟩,⟨(R (R Z2903 u52 52) u64 64),Z6848,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4332,Z7705,(R u65 Z431 65)⟩,⟨Z1472,(R (R Z5009 u14 14) u38 38),Z1472,Z1472⟩,⟨(R u108 Z2282 108),Z5685,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3327,(R Z7043 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z713 7),(R Z4528 u38 38),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1714,(R (R Z5142 u38 38) u84 84),Z1714,Z1714⟩,⟨(R u108 Z2481 108),Z5824,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3528,Z7189,Z3528,Z3528⟩⟩,⟨⟨Z942,(R (R Z4737 u14 14) u76 76),Z942,Z942⟩,⟨Z1885,Z5469,Z1885,Z1885⟩,⟨(R u116 Z2706 116),Z6747,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3775,(R Z7357 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,Z7417,(R u65 Z24 65)⟩,⟨Z1038,(R Z4803 u76 76),Z1038,Z1038⟩,⟨Z1957,(R Z5510 u38 38),Z1957,Z1957⟩,⟨(R Z2766 u125 125),Z6780,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4076 u14 14),Z7582,(R (R Z294 u72 72) u86 86)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u86 86),(R (R Z4919 u14 14) u84 84),(R (R (R Z1234 u72 72) u84 84) u86 86),(R (R (R Z1234 u72 72) u84 84) u86 86)⟩,⟨(R u57 Z2091 57),(R Z5605 u38 38),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2944 57),Z6890,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4396,(R Z7749 u28 28),(R u107 Z538 107)⟩,⟨(R u127 Z1583 127),(R Z5051 u14 14),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2346 u125 125),(R Z5725 u38 38),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3385,(R Z7088 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z764,Z4563,Z764,Z764⟩,⟨Z1758,(R Z5183 u84 84),Z1758,Z1758⟩,⟨(R u121 Z2538 121),Z5957,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3616,Z7227,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,Z7461,(R u1 Z40 1)⟩,⟨(R u22 Z1086 22),(R Z4826 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1977,Z5529,Z1977,Z1977⟩,⟨(R u126 Z2812 126),(R Z6805 u82 82),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4112 u14 14),Z7613,(R u71 Z330 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z4972 u14 14),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2159 u44 44),Z5634,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6926,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z628,Z4451,Z7798,Z628⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5103 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2396,(R Z5744 u38 38),Z2396,Z2396⟩,⟨Z3443,Z7123,Z3443,Z3443⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4649,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u107 Z1805 107),(R Z5432 u38 38),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2592,Z6579,Z2592,Z2592⟩,⟨Z3661,Z7259,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3927,(R Z7501 u82 82),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z4853 u38 38) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z5549,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2860 127),Z6832,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4171 u84 84),Z7668,(R u1 Z392 1)⟩,⟨(R Z1392 u123 123),(R (R Z4991 u14 14) u38 38),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u107 Z2226 107),(R Z5661 u38 38),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6986,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z689,Z4498,Z689,Z689⟩,⟨(R u1 Z1675 1),(R Z5122 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5775,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3505,Z7157,Z3505,Z3505⟩⟩,⟨⟨Z880,Z4699,Z880,Z880⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5454 u38 38),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2651,Z6731,Z2651,Z2651⟩,⟨Z3735,(R Z7309 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4018 u76 76),(R Z7540 u82 82),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1191,(R Z4887 u76 76),Z1191,Z1191⟩,⟨Z2055,Z5581,Z2055,Z2055⟩,⟨Z2908,Z6856,Z2908,Z2908⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4344,Z7711,(R (R Z461 u14 14) u26 26)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5015 u14 14),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2300,Z5690,Z2300,Z2300⟩,⟨Z3337,Z7048,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),(R Z4532 u38 38),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,(R (R Z5146 u38 38) u84 84),Z1732,Z1732⟩,⟨(R u108 Z2491 108),Z5832,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3550,Z7196,Z3550,Z3550⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4744 u14 14) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,Z5482,Z1897,Z1897⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6751,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨Z3782,Z7372,Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32933 ok32933)
