import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s16616 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1044942875085275148) (lf 155653) (lf 155653)) (lf 1477220814650114056) (lf 3244315) (lf 126451891093558)) (node (node (lf 1140957193) (lf 891809487940616214) (lf 1140957193) (lf 1140957193)) (lf 5839167571) (lf 3375461) (lf 128650914381896)) (node (node (lf 10625756967207516209168) (lf 7305703377987562766374) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 193520556818512) (lf 9060139048) (lf 127552744161288)) (node (lf 131953275027628) (lf 132507057856721) (lf 981870488727535644) (lf 882809985133166600))) (node (node (node (lf 4630683653) (lf 999883785980035092) (lf 4630683653) (lf 4630683653)) (lf 44535388872717) (lf 3309873) (lf 119854821228602)) (node (node (lf 46731190509587) (lf 855768595756744730) (lf 46731190509587) (lf 46731190509587)) (lf 65427317907479) (lf 3408241) (lf 1080980466855444564)) (node (node (lf 88859811084653856798556166) (lf 1044949473899970598) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 130307766132933) (lf 9060286528) (lf 91262015422472)) (node (lf 35738356162593) (lf 7986667575) (lf 116556286296104) (lf 127557308121096))) (node (node (node (lf 1400971) (lf 882802288551657492) (lf 1400971) (lf 1400971)) (lf 121509793800333) (lf 3547567) (lf 117655797940288)) (node (node (lf 119857237680266) (lf 882796790993436704) (lf 119857237680266) (lf 119857237680266)) (lf 1558297154224209946) (lf 3473785) (lf 1053965466160939104)) (node (node (lf 1417261) (lf 1044949475913236548) (lf 1417261) (lf 1417261)) (lf 15638249700) (lf 1008923973335646294) (lf 96760244731912)) (node (lf 55530505183301) (lf 3482023) (lf 94566053642284) (lf 6272586616372495335436))) (node (node (node (lf 647185) (lf 127557308121108) (lf 647185) (lf 647185)) (lf 1712209) (lf 3473749) (lf 1035944469373550664)) (node (node (lf 6375612447) (lf 127557308121120) (lf 6375612447) (lf 6375612447)) (lf 14832803997) (lf 112159246352395) (lf 127554489851942)) (node (lf 12819243183) (lf 15906676941) (lf 128652189565034) (lf 882796790993436680)) (node (lf 1026937276964839556) (lf 3244303) (lf 8053653558) (lf 7231871351402665394188)))) (node (node (node (node (lf 286739) (lf 1044949472155140108) (lf 286739) (lf 286739)) (lf 58829979623499) (lf 3244321) (lf 125351036977210)) (node (node (lf 2214731785) (lf 936856480001851414) (lf 2214731785) (lf 2214731785)) (lf 6107619411) (lf 3506533) (lf 981896877006602316)) (node (node (lf 6644097059) (lf 7305793449980110340134) (lf 6644097059) (lf 6644097059)) (lf 15101321425) (lf 123154362794024) (lf 91262015406088)) (node (lf 34638307581975) (lf 974947) (lf 1035913684256079900) (lf 891820483057057800))) (node (node (node (lf 188423) (lf 114354578259988) (lf 188423) (lf 188423)) (lf 114912724082885) (lf 3359035) (lf 126451891093562)) (node (node (lf 1243039678052057092) (lf 1044931880908357658) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 14967038151) (lf 3539313) (lf 1035945570093285462)) (node (node (lf 126455515504774) (lf 7674728336952530599984) (lf 126455515504774) (lf 126455515504774)) (lf 15839568068) (lf 112159246352456) (lf 111055640641544)) (node (lf 175926222913568) (lf 25233924212) (lf 119854821228584) (lf 792710503452540940))) (node (node (node (lf 80999653353768227677749252) (lf 891817184522125332) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 8707854107422429315212) (lf 3457353) (lf 123153356161088)) (node (node (lf 18143888236557) (lf 882802288551657504) (lf 18143888236557) (lf 18143888236557)) (lf 122060556427466) (lf 3219847) (lf 1080989262948466788)) (node (node (lf 1351106279510458404) (lf 1044949476315889738) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 199018786078794) (lf 1080983766396960858) (lf 111055640723464)) (node (lf 97926681079912863791333380) (lf 3178761) (lf 1008900882584829996) (lf 747674506507845644))) (node (node (node (lf 81605370723245044590002182) (lf 891797393312530454) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 62127843418185) (lf 3490135) (lf 117655797940296)) (node (node (lf 4228112407) (lf 882802288551657508) (lf 4228112407) (lf 4228112407)) (lf 53332690034775) (lf 123154362793995) (lf 936859781019861066)) (node (lf 1433767) (lf 1974503) (lf 774704905868115996) (lf 999890383049900040)) (node (lf 56630151028807) (lf 3178773) (lf 116556286296118) (lf 8191102043237306908684)))) (node (node (node (node (lf 1597573) (lf 108856348950548) (lf 1597573) (lf 1597573)) (lf 129206375243971) (lf 3227941) (lf 126450682888250)) (node (node (lf 5436088337) (lf 936857579513495574) (lf 5436088337) (lf 5436088337)) (lf 1531287650685304852) (lf 3424615) (lf 1053954471044661324)) (node (node (lf 30239321546787) (lf 1044942876830105638) (lf 30239321546787) (lf 30239321546787)) (lf 7181475939) (lf 94567329103916) (lf 108856348934152)) (node (lf 1396180759362191382) (lf 991349) (lf 8053506088) (lf 127556502716424))) (node (node (node (lf 1630343) (lf 108856349065236) (lf 1630343) (lf 1630343)) (lf 121509793849541) (lf 3522875) (lf 126450682888256)) (node (node (lf 84023517546408279781031942) (lf 8191246166121964421146) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1843415) (lf 3473779) (lf 8486529214475047567450)) (node (node (lf 26940786647049) (lf 1044949474571059248) (lf 26940786647049) (lf 26940786647049)) (lf 65427854647335) (lf 954875280248963148) (lf 84664543035400)) (node (lf 13356277955) (lf 1827007) (lf 125352379449384) (lf 909804095509004300))) (node (node (node (lf 95118293049477) (lf 127556502716436) (lf 95118293049477) (lf 95118293049477)) (lf 5302214727) (lf 3244363) (lf 128650914381888)) (node (node (lf 10537353356) (lf 891820483057057824) (lf 10537353356) (lf 10537353356)) (lf 15101305051) (lf 3441021) (lf 7851900936)) (node (lf 130304007577741) (lf 129758144315562) (lf 1053965467167572064) (lf 91262015537160)) (node (lf 125908377247941) (lf 3293449) (lf 1080958476622889004) (lf 891789696731185164))) (node (node (node (lf 1695889) (lf 114354578259990) (lf 1695889) (lf 1695889)) (lf 62127843385361) (lf 3473755) (lf 1026943867054456904)) (node (node (lf 14966841503) (lf 891817184522125348) (lf 14966841503) (lf 14966841503)) (lf 15101321435) (lf 85770966990876) (lf 76967961526280)) (node (lf 35737416605737) (lf 1080992568866095278) (lf 85769960505372) (lf 891806189405683720)) (node (lf 1035941177349128326) (lf 3293461) (lf 117655797940278) (lf 7305703363693911605260)))) (node (node (node (node (lf 1409359877) (lf 765696601867108372) (lf 1409359877) (lf 1409359877)) (lf 8634058124478226456714) (lf 3309863) (lf 116556286296122)) (node (node (lf 14027202705) (lf 127557308121110) (lf 14027202705) (lf 14027202705)) (lf 1761367) (lf 3391851) (lf 1008922872817385556)) (node (node (lf 30239724199971) (lf 1044943976341749798) (lf 30239724199971) (lf 30239724199971)) (lf 1876069) (lf 9329115190) (lf 15569420296)) (node (lf 172627285327898) (lf 8121147479) (lf 8053653544) (lf 127556636950536))) (node (node (node (lf 352267) (lf 891803990382395412) (lf 352267) (lf 352267)) (lf 130306155323589) (lf 3440961) (lf 981901273039798336)) (node (node (lf 85232590831888008332066826) (lf 104457765683232) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 52232909905995) (lf 3375481) (lf 1080983765390327898)) (node (node (lf 95669055742090) (lf 1044949475510583358) (lf 95669055742090) (lf 95669055742090)) (lf 127558852591782) (lf 112159515148364) (lf 936833390257324040)) (node (lf 46734143692867) (lf 3227907) (lf 1053936877918666796) (lf 882782497342144524))) (node (node (node (lf 7526974222789667537028) (lf 127556636950548) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 14966972619) (lf 3342673) (lf 1035940071326974024)) (node (node (lf 14765236364) (lf 936857579513495584) (lf 14765236364) (lf 14765236364)) (lf 15101305045) (lf 3383707) (lf 891797396467007514)) (node (lf 4228259887) (lf 15906726061) (lf 125352379449351) (lf 122052099211272)) (node (lf 1026937276964839618) (lf 3244301) (lf 8053588022) (lf 792710503452672012))) (node (node (node (lf 1302663) (lf 882796790993436694) (lf 1302663) (lf 1302663)) (lf 1008921229322190992) (lf 3408225) (lf 1080989262411497544)) (node (node (lf 53330676293661) (lf 936857579513495588) (lf 53330676293661) (lf 53330676293661)) (lf 122610245099679) (lf 1026906486007955484) (lf 891789696731021320)) (node (lf 91880723694654925561987088) (lf 202317723467824) (lf 85769960620060) (lf 909823886718533640)) (node (lf 40136939708425) (lf 3277079) (lf 1026943867054456886) (lf 7674701295563557027852))))) (node (node (node (node (node (lf 286725) (lf 8191246158425383026700) (lf 286725) (lf 286725)) (lf 1477224663142154248) (lf 3375389) (lf 1080992560946430006)) (node (node (lf 2214731789) (lf 936845484885409814) (lf 2214731789) (lf 2214731789)) (lf 6107603027) (lf 3391845) (lf 131949449314376)) (node (node (lf 2617548835) (lf 7453277330577507614758) (lf 2617548835) (lf 2617548835)) (lf 193520556818464) (lf 9060286504) (lf 1476558856)) (node (lf 1080961229026328720) (lf 132507057856689) (lf 1008892086491807772) (lf 891817184522125320))) (node (node (node (lf 13221601413) (lf 93461307195412) (lf 13221601413) (lf 13221601413)) (lf 1495239061920104516) (lf 3359031) (lf 1026943867054456890)) (node (node (lf 46731190509573) (lf 891797393312579610) (lf 46731190509573) (lf 46731190509573)) (lf 65426780905495) (lf 3441009) (lf 981902374564741206)) (node (node (lf 88859811120685952352403462) (lf 1044949474168406058) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 129757943210180) (lf 8053587975) (lf 96760244649992)) (node (lf 175926223028272) (lf 206716307161204) (lf 1026938369496236072) (lf 127558247759880))) (node (node (node (lf 1663115) (lf 891809487940616212) (lf 1663115) (lf 1663115)) (lf 130305886822541) (lf 3178821) (lf 1026940568519524416)) (node (node (lf 119857371897994) (lf 891803990382395424) (lf 119857371897994) (lf 119857371897994)) (lf 1558295504352788506) (lf 3506553) (lf 1080987063925211232)) (node (node (lf 26941055131685) (lf 1044957172494745668) (lf 26941055131685) (lf 26941055131685)) (lf 16108036326) (lf 1080981567373705302) (lf 104457765650440)) (node (lf 55531042054213) (lf 3514795) (lf 918828890037256236) (lf 7010456379322219577356))) (node (node (node (lf 385055) (lf 127558247759892) (lf 385055) (lf 385055)) (lf 53331750412361) (lf 3490133) (lf 1053958868151468104)) (node (node (lf 2080595991) (lf 891803990382395428) (lf 2080595991) (lf 2080595991)) (lf 14832738461) (lf 116557292929035) (lf 909820591069544490)) (node (lf 1450159) (lf 15906676909) (lf 131950456012912) (lf 891803990382395400)) (node (lf 47833655337027) (lf 3260687) (lf 1053954470104891446) (lf 7305658327697637818380)))) (node (node (node (node (lf 548883) (lf 1044957168736649228) (lf 548883) (lf 548883)) (lf 99739700883462732043010058) (lf 3277089) (lf 8053588026)) (node (node (lf 3288473609) (lf 999906875724562454) (lf 3288473609) (lf 3288473609)) (lf 1744981) (lf 3539301) (lf 1008918474770874444)) (node (node (lf 55528357437477) (lf 7453367402570055188518) (lf 55528357437477) (lf 55528357437477)) (lf 15101305041) (lf 9060679720) (lf 96760244633608)) (node (lf 65424633159703) (lf 974931) (lf 1053928082765594652) (lf 909834881834975240))) (node (node (node (lf 319495) (lf 122052099178516) (lf 319495) (lf 319495)) (lf 121510062301387) (lf 3391803) (lf 128650914381882)) (node (node (lf 10256632915856606773254) (lf 7305793443383040573466) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 14899929286) (lf 3359091) (lf 1053959968602800214)) (node (node (lf 26940786663461) (lf 8191237171017337569328) (lf 26940786663461) (lf 26940786663461)) (lf 129757943210180) (lf 125353386082376) (lf 114354578178056)) (node (lf 4765294659) (lf 3113076) (lf 1026943867054456872) (lf 855760899175251980))) (node (node (node (lf 81000833945388945089052676) (lf 891820483057057812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 5436465227) (lf 3490121) (lf 1035953265466703936)) (node (node (lf 15944730714125) (lf 891809487940616224) (lf 15944730714125) (lf 15944730714125)) (lf 122060556427418) (lf 3375485) (lf 1053968764695822438)) (node (lf 1351106279510458380) (lf 199018786078762) (lf 119856096542810) (lf 114354578259976)) (node (lf 117111747289283) (lf 3211529) (lf 1026915281094344748) (lf 765688905285763084))) (node (node (node (lf 1187975) (lf 936833390257324054) (lf 1187975) (lf 1187975)) (lf 62128917192781) (lf 3359067) (lf 1026940568519524424)) (node (node (lf 6375596055) (lf 891809487940616228) (lf 6375596055) (lf 6375596055)) (lf 53332690001999) (lf 126452897726475) (lf 76967156219912)) (node (lf 1564847) (lf 1974479) (lf 1026906483658768412) (lf 127554489204744)) (node (lf 56630687899719) (lf 3195157) (lf 1026938369496236086) (lf 1044926382410612748)))) (node (node (node (node (lf 1597575) (lf 114354578178068) (lf 1597575) (lf 1597575)) (lf 129207314784459) (lf 3309861) (lf 128649974579258)) (node (node (lf 5436219409) (lf 999907975236206614) (lf 5436219409) (lf 5436219409)) (lf 1531287650685190164) (lf 3457383) (lf 1080976068808933452)) (node (node (lf 30239724216359) (lf 7453376409769309945894) (lf 30239724216359) (lf 30239724216359)) (lf 7181492323) (lf 9060286518) (lf 111055640625160)) (node (lf 34638576050203) (lf 958565) (lf 125351036928040) (lf 909835981346619400))) (node (node (node (lf 9740061023700435124228) (lf 114354578292756) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 130305886871749) (lf 3350935) (lf 8053653568)) (node (node (lf 1269787) (lf 1044946174559731738) (lf 1269787) (lf 1269787)) (lf 1843413) (lf 3506547) (lf 1026940569861783642)) (node (node (lf 1333091880732491784) (lf 7305793463174249873470) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1612353544697692198) (lf 1008918475777507404) (lf 747682203089190920)) (node (lf 13624713411) (lf 1818814) (lf 126451891093544) (lf 936825693675880460))) (node (node (node (lf 112710479093893) (lf 909835981346619412) (lf 112710479093893) (lf 112710479093893)) (lf 6375989323) (lf 3457357) (lf 131949449314368)) (node (node (lf 14765236378) (lf 936856480001851424) (lf 14765236378) (lf 14765236378)) (lf 14832853205) (lf 3473789) (lf 7851999240)) (node (lf 129754184655018) (lf 16175177963) (lf 1080987064931844192) (lf 108856349065224)) (node (lf 117111747289221) (lf 3326217) (lf 8053538870) (lf 909804095509102604))) (node (node (node (lf 1302667) (lf 15569518614) (lf 1302667) (lf 1302667)) (lf 101553901350691461298487312) (lf 3490139) (lf 123153356161096)) (node (node (lf 35736342749213) (lf 891820483057057828) (lf 35736342749213) (lf 35736342749213)) (lf 15101321431) (lf 954848891969896476) (lf 747674506507681800)) (node (lf 62125695672361) (lf 1974385) (lf 1026906483658850332) (lf 936842186350477320)) (node (lf 1035945575395639430) (lf 3162391) (lf 1026940568519524406) (lf 7674638245168773726220)))) (node (node (node (node (lf 2483101701) (lf 855768595756695572) (lf 2483101701) (lf 2483101701)) (lf 8634058123378647646346) (lf 3457321) (lf 1026938369496236090)) (node (node (lf 1543675923) (lf 84664811520026) (lf 1543675923) (lf 1543675923)) (lf 52232641470487) (lf 3441003) (lf 1026937271326900308)) (node (node (lf 56628003266595) (lf 7674755353052736733222) (lf 56628003266595) (lf 56628003266595)) (lf 1603345245797105732) (lf 9060286522) (lf 84664140349448)) (node (lf 1564735) (lf 8121147447) (lf 1008918473160097832) (lf 936859778536783880))) (node (node (node (lf 614411) (lf 936839987327189012) (lf 614411) (lf 614411)) (lf 114912724033677) (lf 3473729) (lf 116556286296128)) (node (node (lf 120407194837147) (lf 108856349065248) (lf 120407194837147) (lf 120407194837147)) (lf 52232909840411) (lf 3408249) (lf 8486529217773582450784)) (node (node (lf 1053937981860438154) (lf 8191246189211708604484) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 132506789404901) (lf 1026937272333533268) (lf 127553683800072)) (node (lf 55530236715075) (lf 3318163) (lf 94566053494828) (lf 891789696731103244))) (node (node (node (lf 7527046280383705464964) (lf 936859778536783892) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1695947) (lf 3375445) (lf 112158239719496)) (node (node (lf 2214846491) (lf 999907975236206624) (lf 2214846491) (lf 2214846491)) (lf 15101305037) (lf 85770966892555) (lf 96764875374624)) (node (lf 3154468903) (lf 16175177957) (lf 125352379449355) (lf 15569551368)) (node (lf 954875284410613892) (lf 3293453) (lf 119852807815222) (lf 891789696731217932))) (node (node (node (lf 1433735) (lf 891803990382395414) (lf 1433735) (lf 1433735)) (lf 1080978823360118928) (lf 3440993) (lf 125352379449416)) (node (node (lf 10625612834976808796176) (lf 999907975236206628) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 8265145767599913156766) (lf 1035913685262712860) (lf 909804095508938760)) (node (lf 91882494582086001678942224) (lf 16175145169) (lf 918820093944234012) (lf 936845484885409800)) (node (lf 44535120453641) (lf 3293463) (lf 123153356161078) (lf 8191210129628363997196))))) (node (node (node (node (node (lf 155659) (lf 1044943974596919308) (lf 155659) (lf 155659)) (lf 1477224663142137864) (lf 3178785) (lf 128650914381878)) (node (node (lf 3288473613) (lf 891820483057057814) (lf 3288473613) (lf 3288473613)) (lf 5704933443) (lf 3424613) (lf 954875279242330188)) (node (node (lf 6644080675) (lf 7674638259462424887334) (lf 6644080675) (lf 6644080675)) (lf 193520556703776) (lf 112159246352424) (lf 84664140333064)) (node (lf 131953275027600) (lf 132507057660081) (lf 8486529180390187106332) (lf 936853181466918920))) (node (node (node (lf 1105927) (lf 104457765650452) (lf 1105927) (lf 1105927)) (lf 1495239061920104460) (lf 3408183) (lf 123153356161082)) (node (node (lf 1243008891726479364) (lf 7305658335394219212826) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12618104422856248672326) (lf 3457393) (lf 1008923972329013334)) (node (node (lf 11678310534) (lf 7305766433879904206896) (lf 11678310534) (lf 11678310534)) (lf 15839592677) (lf 8053587979) (lf 107756703105032)) (node (lf 175926223028256) (lf 206716307161204) (lf 117655797940264) (lf 747674506507747340))) (node (node (node (lf 1155085) (lf 909823886718533652) (lf 1155085) (lf 1155085)) (lf 8707854109071898132676) (lf 3162439) (lf 119854821228608)) (node (node (lf 1286173) (lf 936839987327189024) (lf 1286173) (lf 1286173)) (lf 121510733373595) (lf 3539321) (lf 1035953266674679908)) (node (node (lf 26941055131661) (lf 1044949476047454278) (lf 26941055131661) (lf 26941055131661)) (lf 16108036324) (lf 117656804851798) (lf 107756703186952)) (node (lf 55531042086981) (lf 3547567) (lf 954857687056285740) (lf 7305604284502109274124))) (node (node (node (lf 647199) (lf 84664543035414) (lf 647199) (lf 647199)) (lf 62127843434569) (lf 3359063) (lf 116556286296136)) (node (node (lf 4228112411) (lf 936839987327189028) (lf 4228112411) (lf 4228112411)) (lf 8265136760400524181660) (lf 117656804573195) (lf 936845487368699952)) (node (lf 12819226795) (lf 15906480301) (lf 1026906483658653724) (lf 909818389160312840)) (node (lf 56629748359235) (lf 3293455) (lf 112158239719478) (lf 7453232280287582666764)))) (node (node (node (node (lf 77978150488493595035746308) (lf 84664140349460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 99740291179273090748661770) (lf 3293473) (lf 119852807815226)) (node (node (lf 5435957257) (lf 127556502716438) (lf 5435957257) (lf 5435957257)) (lf 46734814781461) (lf 3359079) (lf 1026932873280389196)) (node (node (lf 88255274378863047984037892) (lf 7674728331454972461094) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 123709958095056) (lf 9329115176) (lf 104457765552136)) (node (lf 1396180759832092710) (lf 811091) (lf 1080949680529866780) (lf 936856480001851400))) (node (node (node (lf 581639) (lf 91262015537172) (lf 581639) (lf 581639)) (lf 130306155323595) (lf 3473723) (lf 131949449314362)) (node (node (lf 10256777031044682629126) (lf 7674728324857902694426) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 15101255893) (lf 3391859) (lf 1080981566367072342)) (node (node (lf 22542605918217) (lf 7674737344151785357360) (lf 22542605918217) (lf 22542605918217)) (lf 1892455) (lf 131950455947336) (lf 122052099096584)) (node (lf 5033730115) (lf 1941725) (lf 1080987063388209192) (lf 882782497342128140))) (node (node (node (lf 81000834017446539126980612) (lf 936856480001851412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 5436465223) (lf 3162443) (lf 125352379449408)) (node (node (lf 18143888187405) (lf 936845484885409824) (lf 18143888187405) (lf 18143888187405)) (lf 120960977551514) (lf 3391869) (lf 1080990362460094566)) (node (lf 1351106279510409228) (lf 199018785882154) (lf 1026943869403299936) (lf 122052099178504)) (node (lf 125907840311491) (lf 3227913) (lf 1035922480349102124) (lf 792710503452639244))) (node (node (node (lf 1302673) (lf 107756703186966) (lf 1302673) (lf 1302673)) (lf 62128917192777) (lf 3391835) (lf 1035947767908483144)) (node (node (lf 12819095707) (lf 936845484885409828) (lf 12819095707) (lf 12819095707)) (lf 12913153249393488019486) (lf 131950455947275) (lf 76967290437640)) (node (lf 1450033) (lf 1925351) (lf 85769960472604) (lf 792726996127137800)) (node (lf 98531217821735768159698950) (lf 3227925) (lf 1035945568885194806) (lf 7453250294686092181516)))) (node (node (node (node (lf 106661890015364) (lf 122052099096596) (lf 106661890015364) (lf 106661890015364)) (lf 8043708269824413548682) (lf 3162407) (lf 8053653562)) (node (node (lf 11879456909) (lf 127556636950550) (lf 11879456909) (lf 11879456909)) (lf 14832804037) (lf 3539303) (lf 963886876543598676)) (node (node (lf 56628003282983) (lf 7674737338654227218470) (lf 56628003282983) (lf 56628003282983)) (lf 6913024067) (lf 123154362794038) (lf 114354578161672)) (node (lf 172627486793770) (lf 958549) (lf 8053538856) (lf 936857579513495560))) (node (node (node (lf 106507) (lf 792724797103849492) (lf 106507) (lf 106507)) (lf 112713566560397) (lf 3375425) (lf 112158239719488)) (node (node (lf 50031738724379) (lf 91262015537184) (lf 50031738724379) (lf 50031738724379)) (lf 15034138836) (lf 3539315) (lf 1035947769116541018)) (node (node (lf 1400875) (lf 8191237178713918963774) (lf 1400875) (lf 1400875)) (lf 13208400238163494748198) (lf 1026932874287022156) (lf 882790193923571720)) (node (lf 13624729795) (lf 3162371) (lf 128650914381864) (lf 999876089398591500))) (node (node (node (lf 112711552966797) (lf 936857579513495572) (lf 112711552966797) (lf 112711552966797)) (lf 6375989319) (lf 3490125) (lf 981896874993221704)) (node (node (lf 120956816408716) (lf 999906875724562464) (lf 120956816408716) (lf 120956816408716)) (lf 14832853197) (lf 3506557) (lf 108859503460360)) (node (lf 129753983303820) (lf 15906726117) (lf 123154362990688) (lf 111055640756232)) (node (lf 125907840311429) (lf 3178765) (lf 125351036977206) (lf 936825693675978764))) (node (node (node (lf 1433739) (lf 108856349065238) (lf 1433739) (lf 1433739)) (lf 132506252353741) (lf 3318163) (lf 1035953265466703944)) (node (node (lf 53328528793629) (lf 936856480001851428) (lf 53328528793629) (lf 53328528793629)) (lf 15101321375) (lf 963856091224653852) (lf 792710503452475400)) (node (lf 62126769446957) (lf 24696987728) (lf 85769960554524) (lf 882802288551657480)) (node (lf 1035945575865442438) (lf 3211543) (lf 1053962166686400566) (lf 8191147079233580695564)))) (node (node (node (node (lf 1409392645) (lf 891797393312530452) (lf 1409392645) (lf 1409392645)) (lf 1679437) (lf 3457325) (lf 117655797940282)) (node (node (lf 1812111379) (lf 747682203089240090) (lf 1812111379) (lf 1812111379)) (lf 47834326425623) (lf 3457387) (lf 1035944470581657684)) (node (node (lf 56628540203047) (lf 1044946175365038118) (lf 56628540203047) (lf 56628540203047)) (lf 1603345245797105700) (lf 128652189450298) (lf 2147663880)) (node (lf 35738356244535) (lf 7986798679) (lf 1080976068271767592) (lf 127556905418760))) (node (node (node (lf 1155211) (lf 999890383049900052) (lf 1155211) (lf 1155211)) (lf 121510062301325) (lf 3506497) (lf 981902372551442496)) (node (node (lf 86871888846986) (lf 114354578292768) (lf 86871888846986) (lf 86871888846986)) (lf 1558297154224275530) (lf 3424633) (lf 1026943868396666976)) (node (node (lf 1053937981860438154) (lf 7674755369545411149892) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 131957033582820) (lf 1035944471588290644) (lf 2416181256)) (node (lf 46734412128323) (lf 3326211) (lf 94566053527596) (lf 936825693675896844))) (node (node (node (lf 7527046286980976582794) (lf 999910174259494932) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 14966972615) (lf 3391829) (lf 981901273039798344)) (node (node (lf 2214846487) (lf 127556636950560) (lf 2214846487) (lf 2214846487)) (lf 15101304989) (lf 9060024331) (lf 108859503460384)) (node (lf 4228243495) (lf 16175177933) (lf 126452897874022) (lf 792724797103849480)) (node (lf 1026932878448541828) (lf 3162383) (lf 126450682888246) (lf 936825693676011532))) (node (node (node (lf 1695879) (lf 936839987327189014) (lf 1695879) (lf 1695879)) (lf 1080987069898670224) (lf 3490145) (lf 1053968763756265544)) (node (node (lf 10625756950164884652048) (lf 127557308121124) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1843297) (lf 85770967646236) (lf 936825693675814920)) (node (lf 91882494649641645491191824) (lf 16175145137) (lf 954848890963263516) (lf 999895880608120840)) (node (lf 44535120437257) (lf 3326231) (lf 1053967664244621366) (lf 7305793435686459179020))))) (node (node (node (node (node (lf 286731) (lf 8191291194421656813580) (lf 286731) (lf 286731)) (lf 1663051) (lf 3211553) (lf 131949449314358)) (node (node (lf 5435957261) (lf 909834881834975254) (lf 5435957261) (lf 5435957261)) (lf 5704933395) (lf 3457381) (lf 963882478497087564)) (node (node (lf 2886000675) (lf 1044931881713664038) (lf 2886000675) (lf 2886000675)) (lf 15101321437) (lf 117656804573224) (lf 2147647496)) (node (lf 131953275011216) (lf 132506789224625) (lf 1026906485001322524) (lf 127556100014088))) (node (node (node (lf 73735) (lf 108856349032468) (lf 73735) (lf 73735)) (lf 1495239061920055308) (lf 3522871) (lf 125352379449402)) (node (node (lf 10182981046450943836164) (lf 6494019610548032061466) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12618104419007622332438) (lf 3482023) (lf 1026938370838528086)) (node (node (lf 15436406918) (lf 7453367408067613327408) (lf 15436406918) (lf 15436406918)) (lf 15571132612) (lf 9329115200) (lf 108856348950536)) (node (lf 1441187619047604256) (lf 206716307161204) (lf 1026940568519524392) (lf 765688905285664780))) (node (node (node (lf 42334217805837) (lf 936845484885409812) (lf 42334217805837) (lf 42334217805837)) (lf 8707854109071898132620) (lf 3342663) (lf 1026943867054456896)) (node (node (lf 18143888236565) (lf 127554489204768) (lf 18143888236565) (lf 18143888236565)) (lf 122610245001371) (lf 3187075) (lf 1053967665184194660)) (node (node (lf 26941055082509) (lf 1044957172628963398) (lf 26941055082509) (lf 26941055082509)) (lf 1925227) (lf 1035947770123173978) (lf 108856349032456)) (node (lf 46734412128261) (lf 3383707) (lf 981879284820557868) (lf 76968230125580))) (node (node (node (lf 647215) (lf 882790193923571734) (lf 647215) (lf 647215)) (lf 53331750395977) (lf 3408215) (lf 1080981565829988424)) (node (node (lf 6375596059) (lf 127554489204772) (lf 6375596059) (lf 6375596059)) (lf 1826911) (lf 119855827861515) (lf 127555160940592)) (node (lf 1433771) (lf 1974507) (lf 85769960357916) (lf 936839987327189000)) (node (lf 47834058006599) (lf 3326223) (lf 1053958868151468086) (lf 7674593209172499939340)))) (node (node (node (node (lf 1106053) (lf 107756703105044) (lf 1106053) (lf 1106053)) (lf 120410282221763) (lf 3195173) (lf 125351037042746)) (node (node (lf 3288604689) (lf 909835981346619414) (lf 3288604689) (lf 3288604689)) (lf 1531287650685304900) (lf 3408231) (lf 1035940072535146572)) (node (node (lf 10773348921001831055364) (lf 8191237165519779430438) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 6913040483) (lf 94567060275244) (lf 107756703088648)) (node (lf 1396180759832092694) (lf 1666396741098553426) (lf 94566053412904) (lf 999906875724562440))) (node (node (node (lf 1368199) (lf 96760244764692) (lf 1368199) (lf 1368199)) (lf 114912724082829) (lf 3506491) (lf 117653516124224)) (node (node (lf 10256777044239291965446) (lf 7674737332057157451802) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1761493) (lf 3424627) (lf 1008926171352268890)) (node (node (lf 26940786663433) (lf 1044943977012838448) (lf 26940786663433) (lf 26940786663433)) (lf 56631493189671) (lf 9060679752) (lf 15569436680)) (node (lf 5033746499) (lf 1933532) (lf 123153356161064) (lf 891789696731086860))) (node (node (node (lf 95117487743109) (lf 999906875724562452) (lf 95117487743109) (lf 95117487743109)) (lf 6376005711) (lf 3195211) (lf 126451891093568)) (node (node (lf 1279039888305635340) (lf 882809985133166624) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 122060489179290) (lf 3416479) (lf 1080992561483350122)) (node (lf 97318390292621) (lf 1630361895557480490) (lf 1035951068658057312) (lf 15569518600)) (node (lf 125908377182403) (lf 3260681) (lf 8855491092258906521644) (lf 855760899175350284))) (node (node (node (lf 1433745) (lf 108856349032470) (lf 1433745) (lf 1433745)) (lf 53331750363153) (lf 3440987) (lf 119854821228616)) (node (node (lf 14966579355) (lf 127555160375332) (lf 14966579355) (lf 14966579355)) (lf 123710025195735) (lf 9060679691) (lf 693631310173929480)) (node (lf 62125695688745) (lf 1892559) (lf 1026906483658801180) (lf 882798990016725000)) (node (lf 963883583311200390) (lf 3277077) (lf 1053959967663112246) (lf 7231916387398939181068)))) (node (node (node (node (lf 872488965) (lf 747682203089190932) (lf 872488965) (lf 872488965)) (lf 8634004080183119200394) (lf 3227943) (lf 112158239719482)) (node (node (lf 14026940557) (lf 936859778536783894) (lf 14026940557) (lf 14026940557)) (lf 14765695172) (lf 3359083) (lf 981901275053113428)) (node (node (lf 56628540153895) (lf 8191246172719034187814) (lf 56628540153895) (lf 56628540153895)) (lf 6913024035) (lf 9060679734) (lf 122052099080200)) (node (lf 172627486793754) (lf 8121147495) (lf 8053588008) (lf 999907975236206600))) (node (node (node (lf 221195) (lf 882796790993436692) (lf 221195) (lf 221195)) (lf 121510062301381) (lf 3408193) (lf 963886874261880896)) (node (node (lf 85231410240267290920763402) (lf 96760244764704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1794139) (lf 3252619) (lf 1053962167626055770)) (node (node (lf 58827831877675) (lf 1044943977952362558) (lf 58827831877675) (lf 58827831877675)) (lf 15638257831) (lf 1080976069815566412) (lf 891797393312530440)) (node (lf 1613893) (lf 3195139) (lf 131949449314344) (lf 693631310174011404))) (node (node (node (lf 6346382602072256233604) (lf 999907975236206612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 13893198023) (lf 3178833) (lf 1026932871938015304)) (node (node (lf 120956816408716) (lf 127556502716448) (lf 120956816408716) (lf 120956816408716)) (lf 14832853149) (lf 3539325) (lf 747674511809495052)) (node (lf 3288719399) (lf 15906726093) (lf 1080989263955099748) (lf 114354578292744)) (node (lf 125908377182341) (lf 3195149) (lf 128649974513718) (lf 747674506507878412))) (node (node (node (lf 1695883) (lf 114354578292758) (lf 1695883) (lf 1695883)) (lf 1080987069898670284) (lf 3342687) (lf 1053967664244621384)) (node (node (lf 53328528777233) (lf 909835981346619428) (lf 53328528777233) (lf 53328528777233)) (lf 14967070935) (lf 1008892087498440732) (lf 882782497342062600)) (node (lf 62126769446953) (lf 24696987696) (lf 1026906483658915868) (lf 891809487940616200)) (node (lf 44535120453701) (lf 3227927) (lf 119854821228598) (lf 7305766414088694906892)))) (node (node (node (node (lf 2483200005) (lf 936833390257324052) (lf 2483200005) (lf 2483200005)) (lf 44535388921869) (lf 3522861) (lf 1026940568519524410)) (node (node (lf 1812127763) (lf 765696601867157530) (lf 1812127763) (lf 1812127763)) (lf 52232641372183) (lf 3285391) (lf 1053958869091172436)) (node (node (lf 88858040197222780681601030) (lf 8191291208715307974694) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1603345245796859940) (lf 9329115194) (lf 2416099336)) (node (lf 12819218590) (lf 7986798647) (lf 112158239719464) (lf 999913472794427400))) (node (node (node (lf 1269899) (lf 891806189405683732) (lf 1269899) (lf 1269899)) (lf 130306155323533) (lf 3522881) (lf 1026938369496236096)) (node (node (lf 981871590655615114) (lf 792724797103849504) (lf 981871590655615114) (lf 981871590655615114)) (lf 1558297154224275482) (lf 3449251) (lf 1035951067651424352)) (node (node (lf 128654538793098) (lf 8191291225207982391364) (lf 128654538793098) (lf 128654538793098)) (lf 131957033582820) (lf 1080980467862077524) (lf 91262015504392)) (node (lf 46734412161093) (lf 3350935) (lf 94566053576748) (lf 6125012663782550487052))) (node (node (node (lf 7527046286980775231620) (lf 999913472794427412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1695943) (lf 3424597) (lf 1026937269984591944)) (node (node (lf 4228128799) (lf 936859778536783904) (lf 4228128799) (lf 4228128799)) (lf 14832804045) (lf 9060220939) (lf 792724801734443046)) (node (lf 11879702695) (lf 16175177901) (lf 1080992562489983082) (lf 855775192826560520)) (node (lf 1026937276495052932) (lf 3211535) (lf 128649974579254) (lf 6494001588452941152268))) (node (node (node (lf 1695903) (lf 882802288551657494) (lf 1695903) (lf 1695903)) (lf 1080987069898653840) (lf 3514795) (lf 126451891093576)) (node (node (lf 10625756967207516225552) (lf 1044928583178731558) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 53332689952801) (lf 85771236081692) (lf 999876089398525960)) (node (lf 97318457409680) (lf 16174948529) (lf 963856090218020892) (lf 127555160375304)) (node (lf 1477224663142154308) (lf 3162395) (lf 125352379449398) (lf 7674728317161321299980))))))
set_option maxRecDepth 524288 in
private def p16616 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x460ec801103c1279e25a83c106f1279604b805a93c7008c11a81b303b5278623184d093bf074414b49dd896a124c1a749db85aa084c16449d988be0a424ebc4bb0745275623b84ca87130e241d149d385a20eba26ac2db09a926664cc81a486e305d40a5416b82d60dc24e8c45308e1273e1d184bd093508961358224819f03e406749cd933a11bc4e5c4bd0745272614182c2800f0f84003812089570b5416641ef836207ba246c333091a12aa4e3c02300b1271616e80d882c3058404c49c385a202fa4e0c365049126fe0748189015526f61aa835093770b841d744d982a213624c4c2830579026604c8988937308fc26742f385e60eca4dbc35706a126061f98980899f08f41d74385870a0eba200c2df075d02de05b84cf080126d61ae895a936703f402583d7080d26c61f683d8932b265407e425d83620aa412e81ee8443088402549af87020eba4d4c0210149269e0cb89a39326132a122c3610489263e218838e92fb25f407e498d815a268c05c498b8282016a26cc23f00b5135e21f83aa89ab0d5c1d744d387b2133e1f680a4899b025c11d805a89930eac21f81a4898f050402b44bf82d6067a25bc4d108fa0c02049c45509a101a60498068895f00d44c644ad8106263a252c0dd094902c60ae80b0894f094c4c5449f81ba26ba106c0dd134d00ce01a89a8804f009c01940b7806e02da08fc02b023d013601a804c817300dc05c4049806a01220f6c03b041900b601681ec824300ac09040ad805202b2057c029015d02ae01480aa841700ec105404b806a012a24ec26b04450a4e1ca829285230e54148428f872a0a3a18fc393063d0c6e1c9831a863b0e4c18e4497897e12ba248c4bf0921121625f848488ff133c26643b9896e0ee2208c4b708210fb625b83ec889b131c25643b5898e0ed2220c4c7089910fe220843e88631104218441f8882107a23ec47f08f911ce23f847288d311fc234446388fe118a22ac47f08a9112e23f844a8927129c24e448d894e124a229c4a708a511262538448890f129c24343bd89b20ef223bc4d9092d11d626c848c886710cc23b445988661162209c4750825102e24f840a876f13241db440f8992103a1d5c4d70755134626a83aa899b13341d544cb89960eaa25ac4d3075512ce26883aa871f12d41c744b189660e3a255c4b1071d0ef6255838e801b0ef400643b9877200321dbc3b700190ed61da800c92d301044b442158086085202fc03d00bd016e01e805a824b00bc09242178086085a10dc0430435049e0178126825300bc094413f808204fa09cc041027104ee020813a83e300c40f84059807a016202bc03d00ad017601e805c817b00fc05e40c1807e03020f9c03103e507d601881f483df00c40f74991873e255a22bc01901160fac4c843ff811626421eec361075d01a6034824f05fe0f74263840508ae03fc0ba8272800703a400143e587aa131c1ff412387ca048a4d7c09b015504f6020813c80d3024c127806887c70f8c034498d931a01321f7c49f07dd111622283c8935b12a4220843f0351261610e827a889f1324227421980860862072c069130a02b2058c0e5006e02c24d5c189000502c604f8189016126a600b804c87cf0f9c03449a7804e02b24d2c1cd065112b61ee80688833133c256838e87b70f6c20c4989870e06124bfc027025a006c0194003804e262423a8419023e0024001897e9313009c1e883fb1311268e1fb8400930700340348983076d111e219844693430df40c2498d931a01a21efc3df00d10fae1f580a4933f0f341ec499d85120ba415f499b82e206a2215c4cf08550f6e23a83da933312f421c43bf877e11621d2c3a508db0eac25d84cf0999106e253841a87870f0c2314435899e11b2214c42909b210d225ec4bf09791176267845c932f068c1e3c3c708510fae1f584c90795105e25b8416932b10241e6c4b707992646015812f132102c60148069130a02c24c9c4d90851264600c803287af13241eb4957871e0eac4ab84aa92f30e3c4bc8480931f036c0648069009626361ee84c707a90efe03483bf07cd0f861f08068931706bc14f81ec931300cc00080aa930f26140344421884201a21fbc4b707ed26161fb84b707c110861f183f901550eee1dd842087e7131c1f944a58052006c044803300d212941e44415898e1052222c4c70889260e26483de9303101407e40bf807e02fa4bfc0ab00660fcc26383c892fb0294203897b89920faa4bcc4d909551266267849887cb106403483bb07c9129626383dc884f0ddc1e0c3c10949030e01f80c2878b0f1421343c38786130a21ac435034925de1cb83a2878f0f1c21a4975886a108e26c842292e70b541d744af895e0e3a22fc4bf08bd25c6239847f085d25be22d846b89b211aa4b6c2bf12d70e3c23784bf095d119626c846492d3059409c496786ae0b54109824484ff0c0425e84bf08f509de13b807104fd25961ca8281051d0fe624f83f880ef01dc03e801492c70eac24284bf09a125861b283ae92bf0eac0d184cd099e10da4aec36512b70b8c1d7495984120af41d5846b12af1364265413d82ce04f21a6c2090699120e2678482883b0eac20e84a709a525561b2895385b60eba4a8c20905850ea61c883a8874f0e441cd83a6929f05d41bc494d833a06521d1c3910745252e134826d0d15) (q (ReplayFast.packedGroup 6 0x230c41c8019013608341fa897b006200bc43d809b00f2029406280c7017a2292143c2d508b5001618c8031000a27b443a8019015f040c096897f0796103c087400586320a640188025050e0cbc0a0800512fe22ec418809b041a0fd41eb8033015e1f6c47889e3022a00ec47b40af80f601e40cf4005806200941e483cb07e6103c05680af000a0004004809b089a20c4089810c865f01ec0358031065e0f244bf883107fe05fc475432f806200941f980ad015e001404d8189089a21240ad8969107d0a1e03c803101c6037445189ef11b50a1616f89de830f0cec1f24115831205740c340b184da099c00f80310f2e02c401787630e4e098c13780250e221d1c04d80dd050a10840c48114850b00bc018876302ba04561d88782816300c401d803709c213b43c9873706ba0b1c22d401f84c609b40fd81f7003e158c1d484bb0986117423e80b1022a14fc4b2828f06060a1c14282830a920cbc2a182f70e590cbe06e80ad07fa111c016832d06850456133826d003e14dc16f80b1052e07441a240b184da007c0fd826304de1e8c3978719013600bc0fd876b0e5e13b43a780dd065e057408a401f83ee07ec131826704de00bc009800f003e1e8c397876b0f2213ac14c853d0aba076c271845b07621cec05887868abb07ec0fb8791052a151e1d7853d8026003c1ae835b03b9138e0fd87190e5e1e8c3a780dd056e026c4c680ad0e760fd4163844f09c61e72275c02f03f61dac39782b50e321d3c04d80dd06d20454012818902ba108451381eb09d50cbe017876b004a10840c4811587621e1a00fc1f703f6098c133826f00fa01e400f878f065e139c17d8299022a1cd405f850185c20a5a08ac725005e04543b044e785a60a5a197c1f703f61c9415a82990e8a1c3c06e809b015a0fd4227832f056e263439a82c70f16138e0d7820a865f1c94017876100f204540618734822b02c41d88780803f28b415a826f04c607ec14c8013001e076c514802f0eb20bdc22d8115003e1c243818705016204761d8870c822b00bc39f871d0e6202c4054c3b10e85007e009800f03be0cec0fb81fb04c609bc01780a90e421c7c197801f0206047438d809d022a055c1be872288b701e44ad80be823b01e406d80c30e35045601283df07ce0edc22381e5023902a6017809b01ba02b41fe8447023a04543a8801f01ba026c05683f512f601e401780a90662263406187328153007c054433185060a3c22d846b057e031c052411581360cbc08a8028823b14f42ae802d075206bc25c846b1312151a08ac11d022a1402197c03b006e13ac27184e713920cbc1988395050625aa3acc02f004a1da4396874d0e2e0df406e809b0efa1d64056815709ba261a517c2d3075d28b65148a248eb300bc3b4875902561df2515ca2b0de2032c3984a2b819a031c3774a298026003c1ae832103b926c602589b1014d289e01482af09c9289614a83ae8abf0d741ab855e94470c3c18d470f80621c3c0fd81fd10951c3e018871103ee1c3a4a3c013001e0c840ef47a38062251c0fd87a292030d8c1d748e3806200bc3b188e302622402472c02f0ece239409889048a2b14542a781170a11288603e806b04fa0d7413c4a1f82561dfa50ec237075d286e17082e303b5286601787a1124204b447e4401870210021f2c031005e0ce21bdc07d00d60dea162c07d002608ac1628214844325d40d240b9810e039c06582bb04420f9405c4a17846a28560d982148173027406580b8931b038c04f80c71319284e25a8493069110be2178473057d11c62498470890712ec241831a92db02d44b64a1186220c6a507c2dd0619076616481d9055512760e0831a88ab11542444227896a114c113409381261272506c3130691017e011805e94170e7c504c31312ad0c7e085831e940f0c3c1c9895686f70dec13e4a0584d612da501c9f30605035e01e803f01ad1eae16d87aa9403071418d44b1838a12c444ec463051d21961ad83ae9047071414747cb87221ede23f84bb07511eae1ae87ca8f4f00f4020836302a9064e3d387ab03261eda40cc03d007e0b8406b47b7807a00fc3db87aa8f97010c01e8275048d1e9e02088190f4e032406588228f4f206401e80410f4e031c3e5481784120af2406c043007e0b4c166429185060a423dfc311026e08241a740d5875a03523dbc7bf0312203443280cd0f6d1efe01e803f113a205c06687be93ab12d41e08374885b124c2164427884e12d244fc4b5090e0c6a40cc03d008200fc3e0889f019a2062412c9d506951f3e188831c8873068c21c84bd07511f0e23f84248f5700f401f87ab0f85063e1cd818e8f571eac41280cb0f9d228621584248f871f0c45049ff835e03920c7c18f074627f61e284c4934f02d44d349d993b212ca4fdc9e1051d206e1c883a48f87206c06687c28f57031c06487aa93f3008c02d49f7826e132c4c98194805700ac08183b48a6b0b541654085810a023c378452b81da02f212fc25f03e914a62958529038614d2295c1c5037e14aa236c39108da0e9a4fac17512bd27ce23e84d093e30b5c06b49ef85ee030a072c3b7079500a601480e483b3095c0ec49ed902a0aa4408418781ba261c057416581da05940cf4181830e01bc0c049eb80aa03624f4c30f06390d4e23a848083e30b641d741e186a60eba0ecc1b503e1) (ReplayFast.packedGroup 6 0x7f400d803110aa2164137c07d00d60e04137404d828e0132138c01b002e00c442541e982ae12b200dc01f002e07e40fd801b101e00bc41b885103d20b6c158850b09ca21020f4c84d06f6214200dc01f002e07e40fd801b101e0a7c12a807d00d600bc012884d101e20dc1bd827b01d60c2c1c3841710821eb401a8000821f0c2c4d7401b83f2214400bc07d00d6004c007801b002e076c087871903f621841598278821f003c0098017013f0774190808d944a076a034c02f0ece024439f401780d2027c16d80170786218200bc01f003601a404f8271053e0bf412a80170e2a043c11d86eb0e0e020c0464017803e006c034809f04e20a7c07582db04aa00bc2858017065e08ec11a883b108e216c01d81e8865f00bc01287b30f4a1ea411487b10076000200bc21d05b609c4075850b002e08a413a8081006a0a7c075825506860cb4197802f004a000441681310562141a197c02f004a20d4422882f094e11144bf4017802e211a138c2db0786204a04fc069003e006c12a855f04e20dec40980eb013e1ecc13fc24109d507a60128000813f0dec10e8017108e11441d7802f1076204c10e8079004a0b8c16a80bf1052027c40f40178102005c017883b004a04bc0f4883284e310cc4304069803e006c12a81fb0e061c6414f806904e20bfc3834271821e1b4438180eb043a0094138827f010e1bac12083e484ff0efc139427184e20232087c03500761bac11a8712811b1b4438180eb004a0bb41f34069803607ec38c801f0e060a7c009800f03be01a408782950a8e154c156854280d3004c00781df052a06dc136832e8037007c01883ef10aa006c17f8826803700c438888590efa2044075824f011a00bc41c80250026003c034875107c20f9c20884590036077410e8273021f0dcc1a2401b863220c400d812d0206043a034c0310e2221643be824f102200bc41c882700d209fc2748831025a1292034c03105ce087416a80690f5e08d4164406980622044388877d01d6093c0468025006a005c1f384af08b201a4139884306e614c23bec02f006220e40ab88430eb30df4298475180fa00c401a803b0f5e285c429473b826e25321f7c3ef06160f0a04fc089013d0fbe03e806b07dd10ce11b83c384720eba176c43305d903261e1828e813f027c06444e584aa0094075829f09ca0006045812f02ae113401483c90002009a396c0310f3108e603e806b047214f413d4033828e00cc4cf80268e2f05b409788e28a770b6c0ed4417801e048c4f241e982ae040c0a384af009a07a41ec8417024114c603d806b030914a62948531038214ea386c3af0e1701f40358381045a09ea384c013001e077c1b081da8aa323440fd88d287bb24d40b0892a84df09ec1b08344840b004c00781df07ba076a091c35f075d04760db84bb09821124102836906da154c2a8841904d20c4429981d10a99007e137811d003e00c4388802f10721c2c418401f823a00c4388812310aa0234387802f1072004c00782b303be007c418427f8e121c3a091c031023a215c184826f023a09fc0188711005e20e403e806b04fa0e1c38b8842823b01f4035811d03f607e4091886110a2218c18483ee82470474137812306f61c3238bc12f0a111c360fd8833005e20ec385c12d0a11048e08e81f903f600bc009800f02460c2441d884d1052022415981df1066007e18c801e824700bc012885f107a2054427830b10561c2411c822902462084164845a8e13004c00787058566076a091c09f01ba022410e8229047621743da825101930324089411d8e3209bc38b8123056213a414c802f0e121c0c012837b0e2a09343838091022a0472368c02f0e1201ec035815713421c2a2b1c1090779048e383871702460c1c18482b30e2a1c3c38c8947075d048e38180dd005e1c2438b86d104de009427485410aaa07ac14e82a303ce153c2b1871501220e8c25d83b108321c34084815d0312048a2b1c07d00d60da413e426f85fa0014137855f8e2a15761bd87188aaf28841d74549943e1daa225c44b0985142e22883ae89c70ca41a2445180f601ac1c1834506c6060a163c07d00d626bc13e426f800a01f4035826f058e07e4430885107df09e45108a1c858f09bc13fc03110b109be002837b005e20ec419812d0a1609fc1d440af845626ba00fc01b015d002e14c82b4800b007c018800509c6224a002c00504de099c00f80b104c601f403c803107de215c17d82b70aae002c04f881d058e214c1058451079a15222abc549005e00c441c83c907e626fc1d888488a9300bc018883912fe20c2089c035002e012c1ec83d5079a0fdc2268027022602aa29fc4eb00b10fbe002826f04ce007c05882b5051607f403c806b0062003c00c809b09c6236c49d82950a6e200c1f780c5018e01644588235059202fa1f7c02f0062245c00c80a707de0f3c4bf88fa8a6f03344d844e3816200141368267056a07f403e807905f60b4c14b84e303a20cbe19783ae89d7090c1d744e38026003c1f281dc89c3138445180cb0fa1138606680c70f890f961d7836106b614da197c35d0abe158c2ab831109060ea2002c299016207f400f826304ce09bc018802f0026003c157800503be0cba002c005053207f4018802f065f1c3c44289090136234410683f9079e25fc4794005853200c4017800510f6))) (q (q (ReplayFast.packedGroup 6 0x22040fe817b07fe04bc44283c907960f3c1e9841512f6103c20584590202056c14580a70012047c0c782b30aa9056e018802f10f6004c00781db03be21d410e8319020609cc0ba810c828b003400b8031005e051448a8891125a056c1ff4145801a005c044801902f603f420483cd028a009a116c28b014d06ee116817b001a07f40dd80f3002e022400c824b013603744be417b85fa05ea125c0310026003c44288951436142a116c0db006201ec035818506fa25120ddc0f301b6003400b81bb006222440ad8031005e2454044897f11f106ee00681fd020e0acc15884f309ea13f40dcc281073203241d1415b81ba026c044801907920f2c1e783f312f6102c10680a701fa0a6414582fd056903ce06d801700f200c406280c701e602f445740f3802e0334062800d011200c4035802f004a003c0fe815b037621ec3dd8885112a016402b8241046a0504285888f110206e401d824b07fe04bc1e483d1089a0eec07981788377031403c8017001a07f40ad80bf019a00c4035802f001e06ec3f1890900b2090c10183ae8377037400b8079018a00340fe815b017e0334044803103761ff440282030a161fc40dc812f135614ac3fb42038026003c16a81ff852a076a0ddc06b001e016402b836500f225cc05f41b98062055c0ae852b1249056e06380c5006201ac00784e1115609fc02c411182b61292083c17b09ed036e08380dd0062038444980db10d20c24018807d00d609e4510827d112a0a1c4d74107801a005c00c807d00f201ac018810704f209f410e81bb03fe080c16f82e305aa08dc05f84e109b613cc11681b902220f6405c8805070e1fc409784f08223022400c8031004a0f3401383ff022222541c3888082230fdc04d849f02220ee2116c07b00f200c43fe88850172026c0cf83d912660fdc4df4203843a00c44d783850032201449780b90403267c1ff41ff80fa01ac51084cf04f106ee03e806b04fa09e40068031002e00bc0dd87e3047a26bc48c41bb806200bc43d809b00fa01ac13c821d0112006405c853707b20a2c1fb800b801608320d6c0cd09a602e20a2c7170062238c09688ea820f0514083818b861608b2083c00d002e006420383d704c200c40178025138a041c26d82b3056213cc27a84fd072a0a041cc83a3098212e4224846503fe0a9c0df81b9013602e41db85630fc5051617e800d011203f4083c079018a00c400b810709c202fc16880cd075e2014184826e820f0314035800f00b20b6c116400d8062005c393809b001a1d1c06e80ad07ee102408381450f2a0c2c0d68083031506b618582fd00621c9c06e80fd019a062e11686f8828b0bf4018872701ba026c05683f7081201e4035800f012203f406280cd018e1be439b805900ae270c4b0410780621c9c00b800d0e8e037404d80ad07ee10241fd83bb07ea041c3ca809102f603f406280cd028a1be20bdc2ff0009051604880310e4e037404d80ad07f60eec1fc802f0ec601ac012800f00ae05143b8817b029e09b4132877709d2055c1f14145812200c439380dd013602b41fb8409005e1d8c03c803902b600a413180fd017a031c39b410780621d1c03e806b04f209f41b98145020e007401086f904761e22083c21d07ae00c4393809b005e1d8c01280b90df208ec3c4822f02f61e4c3b881ad020d05ee035800f00ae050401780310ec6053c3a987770256055c047817a8173033405c4145843a25ec1eb80310e4e1d1c04d80c502121be411d89a90f11041e01c8107076d042600e80b98106012a00dc013001e0b6429d400d8062006c3ca800d002e01f403c806b0026003c1598109060e0b4416d82dd0f2e02fc0ed821500b21cdc3c487930df2008405c4109802e00c40068747003601ac007830d075e0b9c38487890212031406686f900b20d9402b4109802e0084018801b0f2a024439380dd001a0bf404d802f0ec61b5401280fd08120fb41fb80a7093e0a040dc818b054a119c2348419098604241d484ef0771007e06689b280371cb4018800d0e8e006c00f410f810614da00fc01704c2080c22484c1075200c4184879700d601f413d82db0e4e037401787630a2e06243c181610eee023c11683af0df200740a2401b821e003614c807d00d6003413c827d0e5a100415a400d80621e5400b87270e8e007c17f824f05360a840488299013600bc3b186d5056a155400d81b7004213941d184b90ac600342a982690a660b7c14b400d89d200941b9800d0a9a0cec28a400d838206ec13984590019007e018829900fa01e43cb800505f60ad42aa82d307320a5c0db801b8746112c10040178036007c2ae801700360f92283c0310e8a1d2c0fb874689cb00c43cc879103ee1e82219c1f70ecd105e3ba81f70ef5094e173826e845b105c1d7414580fa01ec0358031004a09ec10e836506ae08b409d87930ee2094c0ad84af028a060c3bb441780fa01ac11f841704f5007e00f82e7002e006c21983af04de1c621f3c02507c20f9c04280830de90f860ab83e085db095407082fd05d9111603e806b04f60d6c294443386160f92208c72503ee1caa1f2c70f0e2909be1d6826f06190f860ad876c865f1c940fb872b0e5e0c2c138c26f075d006e197827100360f0e18583ae803709c400d803106f62162138c27103fa006c0188854877f2654013432f84e2) (ReplayFast.packedGroup 6 0x64017800b118e23043e48057010222d410e8101117e04c4019400b800e000400481f900fa01ac00583ef11ae00b61c384510289002e00380010012005c016800b0102022c3e6400b80ae08a410e80310015015e03e806b0026003c079400b8032026c01287cd001622da018c01901360ffc1e480310fa600ec0d7802b0f8d00c604d83ff07920fcc4df83cb07ae0064012800b0096031406588b90a56226a016c007001207e400b809b11920ffc1e483f301b626fc46a83b1119d001e000800903f2005c04d807d00d6009404480dd005a0c2c13c827d043a08dc11e822b0062001c1bf87ef124e03341288112805b000400481f9002e009401680070aae03740448019013601ec009800f05fa0c24159806300ae076c10e8275003e019406d89bf10161fec0b087f480cb022403d806b07f20f3c4bf81850fb1015e06e809b00ae0fdc20480fd019a200404c87ee80c70bf406e808900f601ac007817f00ae0fdc1fc8409079e03f44bf80c500b209d40c288e880af036c4df83dd128500b606e8089000200240fc80170032026c017802d06120acc158805700c6036c0bf890e80c70bf4044806b005e003c1fb840901fa031402c8275047e08ec271891080af0c2417e80dd002e026c004802f00ae1f8448780cd1302036a02bc30905fa037400b809b001200bc0128013001e076c10e822900ae007c36b87e50fd21f5c12881af053e036c2a283f507fa0ea422783b7088e12ec1058105094e0ae41cb8418805b022400c809b00fa01ac0178279043a00b40188229058e1fac48e80b90a6e09440d783d907aa0fb41fb844101b60cc41054057806a00ec3f24031805e0dec488402d80fa01ac13e8279005e08ec4d78910804f03240534001801207ec00b8019005e015c000802d011200c4031892100ca02fc013406583f607e4017890d0032026c03e807907920f2c1f9844112f6036c1068065123e0a640f181e7043a08d417d891b056e082a031c08903f207ec012800701ca018c088850b1251018e4bf80628223006404d83cb12f613ac03240e5811207ec0fc8019013600944a08a1911fa009c08183c90796056c1f98235041a25240f1803b076d001e06e808901360ffc097815707920f341f98415041a07ac0f38006806302240fd8019013600bc01280e50062248400588fc81cb02240fd802f0fce1f744bf83c907e6036c4df880707621fe2018c08903f6006404d80cd006202fc01383c907960fcc4bd820d014e0a64064c28b056902fe28588e4806302240fd801901360094005803107fe018e28588ec8063033400c809b07d5002e01a800a805b07e40fd8019013600c401780250aa2231401687d5006a020445e800b8206002c4bf81e301c900b645e802f118a0064096810309d6056a005c103025a00d4040897f07920fcc20a802b015a079403181208003005c004805703f607e400c809b006200bc0128013001e00042a888c5052a05440ed87d5117a08c401a808112fe040c4ff88de800300240fd80170136000414a81510016004c00781db043a022400c802f07ea0fe41eb83cf0172009c3f3812d0fb9000600481fb03f2005c03c800105c60b5416f80bf056a22b414c898d018e13f427983a905060322000c00903f207ec017890d01ba022400b8019013601f4012801300020b5c1708215056a24f414c803b04a206bc106802907ea0ff41db8447023600b2000c00903f207ec4a0802f121a037400b806b004a003c02c87ff006a033427b84fd0752130c23e830104aa0a7c00087591251015e0fd81f900fa01e4009805705a20b6c00d82dd060e02fc10a88d3127e22b449e829f0576263202bc2b305fa07e40fd81bb03fe015c285894080af07ec035802f001e142c49088e1045a0314066880913c6015c4a4814f143223f401d82510222248a116c0dd0112006450c83be83ff0064035802f0026003c4668929120a022406e81df063223b4096897f02060efc1e580c5019a103c3f984c7021906ee0fd81bb02da04bc47241bb8566022c00c8027079210541f9809b005e08140fd81f9121a234c47a8157041a040c0f58120831f06a4182847d087902ae00e80350136037405c808307b20f541fb83b9089a0464055417f847201f4035823b04f205e600d83ae82b701ac009800f03ba016c032831902820fc4209810c82a3004c007824103fd05161e1827c820308e403e806b070e287413d40f38e0a09e206fc23304620eba06dc0eb053e02b2032c06b0026003c02c81db018a08b2024c147009100360ba81a88013003400b8031005e002446180651196036c079815101be22ec0968100823f062c13c410180d6003c02c803100fa0ebc28282dd04f2142413388d881bf03cc0a88031075e08f412080de81e700c403d806b001e015c02d82e311ba0ebc1c1818281b700c400c87d10102036c07983d90092050403d806b02fd03ce01887d1010200bc46183cd12fe22ea06fc8d103fa236206dc03100f2031406f4065802e00c4004800d00f2019406280db01bf02f427040db802e0034004803100ca0314437809b005e230c1ff83c907e626fc1e883bb02ae04bc045806b001e015c0a08179034a10fc01886dd07550196018886f013600bc22b88c28013005c0068019006200bc04480db01e606ec0a2806300ca037406f887b1122)) (q (ReplayFast.packedGroup 6 0xa6017873f01ba026c01680ad00520fdc0ac84090ebe03f406280c70a561cca016c151005e1cfc14f8769005a05641d8875e805b037404d806b004a003c03180fd018a14fa002c00b000a0acc3848178800b002400b800100160184013824d013600940028299055e00b406e809102f602b4274855507ee0454014840902ae10e407f402d8e121bc40a883ae800b002400b800100160184013802d0de2054402b800504da0a7c2a3854280af002c0008009056a1b4c2a0855503d60a8c14e83a3023a153a019c013001e0874133826903ba15042a9833b03d6153a016c017001200040058061004e05ec2a081eb05460a7415a8009002e00040058061004e05ec2a7855507460e4408e40278026003c01381df03ba0a54159802d006613ac37e4033804e004c00781df05660abc016805703ba087404d807d00f200940bf86fb0de200ec12881af00ca037437a808f02ae0204019829f089e1bfc033820a80af00bc3b3817f0de500b6007801303ba08740ef828b013600bc00e802d021e1cfa016c045001e004c0ee821d00fa01ac01280390e961d2413e8251005a015c3a08085011a03ac07480a90e99015e080874e805b055c1bf8740804f026c01780250026003c02d8035003a00b43cd87670e9609440d780dd019a020c01c821d03b60a2c15980a7004e0fa41f983b50232127a016c05b00ae087411b802d013102964f983048133007404d802f013206b439f4099808a009401c87410e9202140ab8251011a03ac3a6830906f61d3a046c02500720074022803501361084019818907ae1d0c02580c50a5628aa01cc01d006a026c06e8083007202e202dc09b00fa01e4017802500b605fc02b86fb0de21bcc10e803b04a206bc06e80650dea023c0ab808100660a6414f844f0dfe082c1848067856e0bea032c057046e00b202dc74b0dfa054402d877b0a161e8202dc1510f36094401d802f0ece026c0ab80810532016c159820480b70544035800f056a0744480805a80c3003c005801300c2077403e821706aa0232030c0df001500e61ec83d707ee00cc056806703c602aa01bc01d005e1cfc0ab8025095e051c39e403181ba000400b809b001200bc012801d019a020c084801f07ae05ec019876702ae1dea005c001002e026c004807d00d600bc012800b006200dc01c80a501ba019413c821d045e01843b087750dee055c04780cd02120f5c019406180fa01ac13c822f043a037404d80250356008404c806700c200cc1eb80b906f61c0204cc07d00d609e411780af01321c02057c07d00d609e410e802f004a02ac1bd876a80cb00dc052809b05fa0c2415980af0356008403284450785019606e821d045e01940308255003e1bfa032c02f004a01943ae80ab0de9019606e809b005e023c00f86f300ca1bfa057c0dd005e1d843ba878f02ae023c14f8255005102963a780998e1601f403583c304f202bc13e40398012000401880370016005c04d802f004a00e43a487650f161de406e81ab0042023c0ab8033076e040c3aa408181ba023c0144039801206bc1288001006200dc005801700fa01ac01c808104f2288413e821d0492026417182d505be008422d8a2b09e60a340e184f9014a037427983950002005c04d802f004a0ad427e8299030e0ea405684fb09720fd41cb83d7076e02e42b186f2814b28ac01780250e7e1d04398808502ae038c0134081806e0c2c18482b301020374075874c81030ebc03d8081043a27041ab813b014a1d3c129874c814b00bc05282710ed502960d78251004a02ac1f386ff053e0bb204cc02f004a1d843a280ab0ded020603e806b04f611144d7879080cb03ac14f808f02ae00a201bc037007326e403e806b023d00de01b803b006a1bbc37d82c50e1a1c02018c009000200c4005841702ae141c04780dd002e026c012806506e602043c681ab004200e426f8033076e040c3ab40398062055c047807b03421e1404c80390ee60d9c09f40998f1a008406e809b004a00cc4bd8099014900ce1fa803307bd020600480010062002c20b81570a0e023c06e8017013607dc0bd808103421e0405f80fd018a031c29587348103055c04780dd004a03fc204840d00c60fdc1dd8039137e05f43b78781028225a2032c009000200c4005841702ae141c04780dd002e026c0128065010205ec07f84df00c5020601881570a0e023c06e809b00f202044df83f7081203ec06280c7017a1ce2040c5070f0a037404d802509be018c04c80fa80cb00040058009082e141c0d08081049a09540328784810300040058009082e141c0d0803102ae023c06e801700f202040fb817b0f0202fc07e80c5018e02f439a40bf81ba026c0128063007200dc3b781650e69020628381a10062055c04780dd013600943c6878500420204031809901fa0bf40134099818a031c2958738810313b40bb84dc804f026c014844d05320fa4013406587621e7a031c409080a0fdc226803383ce02b2005c5310002002c1be84e4806300bc219876080170dfc005402d870a002e03e806b04f609f4005830b12c1002e03d806b0305001e03e806b00590006004801700fa01ac00781f90002001c005817f11ae00c446484d9070e0512018c02f02fe230404d807d00d60ffc1e483f301b62354184827904fa08f44d7400b800e000400481f9002e) (ReplayFast.packedGroup 6 0x4fe0b3813e83e70e7c08b81ce83db25340ce899683d30e5423f41e784b22852036c06d00fe09ea0f2c0ef0179038e0d980e283c70b4417882ca83bf0b4c00341dd85d20c0a08ac4930229033e067819d0806264c0cb41db85a60b2a0e9c0b5133907461cb881a839f06740c64115822a04d40a9402586ca00920c5c2d10315072e1c98a0280d30e5403441c9872611fa0dcc17712bd038630285d70372098418582b30562179c2ef85ef07320e8c25d84c108ba0f0407085e304ea180c4a789610b7106e630281b905e617bc1cc82b30bce177c14089d708ba10d40e4830d05ce0bc42fa800b057a06dc0df81c3040e178c12285fc83930b6c14781bf0bc506e61d8830d05b20b6c2ef82b10bce178c30285ef037e06e20ddc0f9060506d601f8043059906be0ce81a2835b073c19141ab8626193a0bec1d702f906861048034829304dc0a4418b85de0b2a0c4c1cf052d06160218184830f03b40614185836600520c1c21b03660ca2099c1fd026502460a080910d2d05fe05d82ca82fb073c00a4023804613320bdc0bb01a505e617080d882d30b5c16441658dca279a0b1c1630309058614180e482bf0004287415d836207ca0adc311069105664cd859882af0a0c140863c828f07140a340e581ca132a088c1110299054616e83ae829f25e44f441478386196a0a1c1c5028505164f4864e8287070c32a414185060a2434a413b88e22542095c3970749012e1c8804a82530d2423882c08243072c14b4087810e1202031c39308fe132c03184a108ee0ddc0a18114823f0e4c3db411d88c6002a08dc9d10445029613580a4823305dc1bb411586220d2a089c9631421044620f848a821f26b41bc40fb82ea253c07d81a2821b05dc2e741098626041e1cf81170665041608b86de82072724238834881170714045410185120e844ab4089838a022207fc39300c5026e0e2809a81fb05a409240fb878210ea079c399139903ae13589e6810b02141d540e982ea109a072c46b057d038e12c821681c306fc4b240df92d6254206ec3b50886072206dc283037e099c104828f0446114c2304033841200ca064c28312a102fe1c58082817305cc4f340b182e2068a045c2810105000e0ae81890116000a057c313069502b6265846b12a102ae23f8437035102a60d9821a814f0d6c19d8322813f05c44af409b9422227424440998506024614086a2811f0714019408d84b60862044c2830105021e14083bc810b10fc4cd4083872a27ea040c393074901f607c84c880f705b40a940798256068a035c1c5000901a64f0829280cf06d412b821680cb0a244ab40638622258c18e40618622284a02dc2df03a60a5a02bc0010a4101364b8819880970e641d2404988c6122201dc471058500e61cb89cf141900de187889e806b0c4c4ee4033850627244b7828e805f135c0d3402d892e126c1a7402b83862592014c0f913320e9a012c1d50651007e1cc89ca803b03e4329401b842e06cc14b401984d60c0200bc4a106ed004e08589e8801f057c094400986aa0c92003c2f7059500161cb830f09060e8a000c00100120014003871d00fa01ac009800f03f6005c13c8029013e226200bc1f903f6005c438823710d9005e03e806b002e09f44d78872802f07ec4384007800a00040048017005e007400c81f903f6006c10e801f000e155c43e88990f7a142c05c82011105001e10e802f004a0eb416a845b005608dc1158879111a1ee44338887000e00d412881e910fd00ae10e802f005221f43de886b046200d405c809d112e00ac43b401f8036007c0a8823d0051007e0fc807d00d6007c13e817f135e223200fc4eb0051006e04481fb003201f4035802f0026003c13c802910fa22640ed81dd052a0c642858877110604b4081897f07960f5c207801b021a262c3de401d800a0004004801700fa01ac009800f005a1bb4066801d04f200a439581db020e0a5406c401d802e000401686ed019a007401a802f0e420014004807d00f601ac012821d01720f542208031020e1cac510827d003e08dc16a822b0e4a116c39481ab0e3609440f6872f095a0d1c003813f07c100c617180d8805b00040028009005a00a439581510e5e05ec2858723005e1c8438f812b0a1100b603e806b04fa09e411e801f935e1cba00dc0cd009100160008009002e001400d81f900320c2c18482fd00fa01ac1d7818b047221b4445888d0f7202240708381130a007a00dc005000200241e18239065d001600080090052006c3978005001200040bc8028803700240008029002e00640fd8899005e21f400d8013001e21dc09681030a16220c0458157075e14f419081dd067a0874121832d0f7a04841ed804c805310440fc81fb1111009e1b0895280170a0c14740058a7a0c841a24001802e026c004802f0026003c000800b00c2009c0028035008a00740438029075a006c14a820303b6116c10e82e31456041c025873f0e921cf4015c3d5035e00aa014c01700120004030800b004e00140148087008a00d412682610a1600e415982af006600c43a0802d01d600da01cc013001e076c3848246805b005c00480010016018401382b3055e02c402b4029805e00943a7876b0f3a087c01c40058012005c000800b00c2009c1268261005e0014034873f0eca1bcc3b5817b00760544014850b0eb9)))) (q (q (ReplayFast.packedGroup 6 0x178413e866e81ab1854170825303c2170406a89f70d01034605a80f2815b04ec3df404b816a0a240564019816a2542002c031000a18cc157804a800b00c4157801900620acc157800501a20e4c3db84d108fe12d4339866908fa10dc07c80a5140600340d481dd0cb60b9c2e0816d0cde0d944ed8114800b00143e585788097012c3174115822a1a020c3c2f703b1035630a8633033a1782061c18701860bd41d940198d06012c33340058062206401880d505ce05f4170829704ba00641c980050c2a18cc34186730bc20674502865b12ba27d42e0400580620b8414b81b70752001425d842b01a60d1405980fd0bba184406686308033035401882e702fa19ec33c86710752130c23e80190cae048602d81210029061609b81ec81ab0ecc01882e1030a12fa022c0ed008a283c11f80d4830b03b4069417d856600c202ec09500b9044618780470221021607c8084800300040d34149800206120a3c00102f900560008014800f0b54003401f81f2077400f847a807303e40524031807200c40a48146829f019c16740bf8166001a036c30f073a053a022c06d141d00c605f8039048e051c08f86830cca18cc0e8867308fe12cc1d5847908be107c0fc82e705ee19a418081bb12ca09842bc81b70062259c4ae80450d02170409b837083f31784265899305aa033405982ca83a318cc26589930bc2033405981e2823f047c068414781a2091c3db8247028e0a64259867f090a0db4508868081ff042c07f414986ba25ca0a1c98f019901ae03587ce812f067403e4055833a06e201cc039048e1edc3324039807219bc23685da8073091c01c8097017e050c3408633075610c42f0819d129a03344fb8135016a17042bc836500aa05520a1c2470f6d04ae1e081f906ed03463e5867a817f091c05f4097848e025c3db866e812f091c04b80d1025611b4125412b86da1772068c283061e26440e885e0817f1edc30a4097812e0db433a409783a219ea044c013021605c4035c149091500e601c806b06d20ada035c06b0cd619743378143017d01ae01c824700d6199409583690cc101ae0448039048e197c33d828306ce19dc1b48675072e282201cc0390f96196a01cc06b00721974331865f00c308240304039848e01ac01c82a3012e091c25a84b3090e12f40e28a1114020e2434040978cee19e43358209050602b425a8959016602d422982e70aee025c3388225008a034204bc36f141e09ec04b89c48547184c307860d023b0a0c04d40398072071408e866f000a19b208ec283023a026c33e40398cd619dc33d80390ce904760e2811c80d701ac32d881b072e0db432c406b86da0a8c335865d0cde01ac33642a3854e0224151411d9446047424442b78cb6074432c42a78cca074433042a3854619ea152c1c505310a8e0e886748543071401b405f80be08ea14ec3430649051e33281470cf5092e1b6867e8073082401c41af8502093a072c2e901c9057e0e1830f049600aa02bc33f02590006000852f0002144c0d780010a06015c0af839b0746131421f80b1033a146a0d7c001035e144c1cd805706be0e8c25d84c5085610fc03d851a835f000429680570002144c28183a702ee131421f81af0a35037618a80dc85330e4c01b4295851217c207ec0fd06710a4e09c8350825f067409789fd12ed052620f8148811f0824047428f87260e5434d428d851218e2145c6070ca6067431642878b6e163c0ba8596848309044e3411182e2042c0884245851202d4122423d861e1272004c3430011069611e81a484ff02d4138427d816a0332110c22103e509e60668275914207ca089c393022509ce14189d884e3067421480cc844f0e4c03e4197816a0a0c2178196819b06740cb406983d211e41ca81bf04ce01a418280cd044d09be07c8a02841f03b4118401d8d8600742c640ef81de0b3208dc2e904d6046a0f2c20f03c909961b2897282430b7c090426385a60b2212dc355064505ee16b817a836306c414b42598726081a05fc0bf1035063e07c818e84af0b7c4b04049861e086c0248a0084ab0e4c4f3425386be26ea055c39302ee02aa06ec30f062e0372128c39f025d093e1ca89d881cb02d40724107861e041a126c393061e258c24e424b80920c6a124c117123105fe17c817e829b011c20e814c848f0e4c1ca865e848b082409d8348848702d40cb423d92ea0632087c0f9021d08ee1aa832884730bdc4ed4237894612440834235861e0e741c74233866e049a077c0bd018203bc1644231897e0eca117c137015d08060978201020d06561a5842d0329069e1d6817d0651059e0ce894d078e069a09cc16702710446088831c845b09ac1ba422b86ba254a114c5d10b9209ac2e1411b8412046c0fb421f86c60ca210dc281104505861ca8160842f0d8c271417f85ae05fa106c19d13ed00f601e803f13e1010609b8043007a010401f80470fda1f0410480b50a3901861c98060806b04dc01a420b93262532103c0f9015501d603a8073033d079625581e5059108160208043137901660aa809500b1080e0e28a1084030f1424a412992f20c6a01dc12904120d341c6803a82530824094407b833a25340d1813500f507fe0ce895e83f305b408a413186c60c92097c117031904b609685490eb504b6098812f025a23ba098c8e70262241a0fbc289102d) (q (ReplayFast.packedGroup 6 0xbc402e873b04ea0aea178c5e10bca17dc3028033837e00ca02ec6b705b21b2a023c6290ba6188430b862b022e0824023890300ba1f92107c2ed0b1d057e2da85a10b22165409b8395032501b6322864d0b2e16fc327864105120e4c036414d82be19342cb85bf0aea18d41c9810b029a05cc329415f819e0e4c1d5800d078a10c407c82c30ace15c40f9856c82af083c0ab81db075610c40af41578b2e16fc327864102ae01b6085806c85df15f42b8856d072a07fa176c5bb0b9a16f42b482d90b8d097612e862a85bf045c02387de85b71a5c2f4869d0b42186416cc0b504f107de2c0858b03ee15fa168c5a90bee1ad431085c70d6e045c09b88fe859f0c4c016404d8b921a9431286af0d82160c026868a85971a9435782890bf61afc35e839f140d0436086800483170bcc0c580ed097d0116179804502a10a362c386c90b9602f435e864d0c4e17fc07c817502cd09ee30386ad0d9e1a84121828107420c444c7425d81c2162c13e86b680571344231861d00560012125c24b0c3106261c985d90c82191432883a105120622107c5cb059209720f1c2f103c6083c1d940bb8176034a112c28d0c45038e30c85e90c76171435081d701c5074631685d1051627dc36740af8c9a09ec21680ae81b30f140e8405385c6089402980d880eb0484093807485930afc326424b849617a20cbc6b30d4e065c17486bc828b12d41d584870862051215bc5890d521ad40e986be83871b3435686a10d92090c14082b682bf0b0c002815f05920a640e186190bd209f434b41458596051432642438b1a18b414582430d710b2e16182cb13d2161a0cbc64d057e065a165c2c313d20b2631385ff04fa1aca123c3950c321a7434a86970cca07ac12386d8858f135403f42c586ce04f2008c011000908d62ba86350c9218ec0348632840307142f24011802209dc19e82351282252c11b858d04021a4a15dc2bb0c51086e354869d04361a3a161c6290b121ad413e8600842f085c34942c18c9a189c2c386b3134e0afe313819d0bfd02be36386c5017a02ba106c64d0d8e189c2ff820d0b9502f605e86c684f709ec2ff40a985a602a427342bd8d1a1b1c31385870d66172c01886a68577162435486b50d1e00c42e6427b8d8e189c39d85ca8417170413d866482bf16242bf857d02be161a067c68d0c4e161c2ff86bd0d66172c02380ce8083158427f851f0a2214e4020854a8327082c265400d89920034145414f85ee08c41d982ab01da053a03ac07509fe147c0c985188573174c2ff85bb0bee1efc30242a98d2e1a5434e869b0552050415bc43103a105b62df85d90c9e18d431d860b02ae1914328839f072a05b2154c5e90d3e171439d8618854f181c2e8862d0e761b3a151c5bf0aea18d4320860b0c8a00c432840638ad2162c031858685271b3c34986ad0ba2163435c80310c5908f61c983ab096a10c42438211093a08f418886ca84cf194c133864c85231b3c08986c884ff1acc2c3862704fe17fa0b5c13702cd01fe0b582f300fe12fa114c625033a17ea10ac0bb03c5079e4ea80e9045100361d584c9087e00342de819d0b7506ce14981b3020608540f3807f04610a3e23a84ca851b06742fc41bb8c4615bc0dd8608830f0b4c0c3427b872a03a2134c61900f617a2133c65100c616fa131c47f075610dc218807a84c31a7c2e286190bd21cec31d425d8d9227d432640e382ea07b2054c0a901dd02f631381370b9502a605480e3017a006a108c6170c6a17942e1873b0d21075e34f81d70c3104e609c8210846f1a64350826b0d09033e05a80ce83f71e1c49c81fb126d016602c8152846b08d411b869a8497033434b8247816a15f2045c69f0d22022c355423f827226da11bc1bf03861a3211ac1c103861a120a7c2a9029d07964a581e4844b04e4112422d8f9e27a436540998132093a0cbc1970d35089600a8211842226da10bc1c50d41080603486c280cf0aa4033826283f307642da400381e21e8449c89311132000c49040f181e2099c136859c81e316b4134859a808b03c402241e58d06196c1358672839316940f585b2802f072400b41d98b3e08242d441d7826e17120cbc5870c4e065c35941cf86260762086c395096a121c0e1831b071a020a073c237045903262b980b50c8502de0ce810c804b0d944d287a7004a005204ec00b036e0ca203cc19d00f2073a010c2830522002c0648209057a008404e80e7016d068e40c812082ff06dc273415782ae05fa0c4c3110251000600087a7043e06240eb410d816204340d141e185a2048a05fc2d5017d06b63d38363035a0cac0ebc1d7002904be1cb812e834f069c28041dd85aa07920edc391051d07661cf8200814f029c10b41d1872608d2000c7a70001069e40c81468207040c0f140bd80fe02f202dc05b002905fe146863682fb066c4fb416b82d60bca0b6c313041200b20acc17f05ee08c209dc81b022b0e5c08a401985060062019c0b50065047e07c899a822b0e641cd85ec82070bc429583b28177030c05d82f1046103ce10480b5020502f605e81da806304dc01840d585f608c2056c2e9051225b2016c1370059013605a8289015900c61048289016a0134161400582fa047c33d8005006218cc1c980d50af21854265899301e617042bc83930ce611fc21b863301f20562079c35f145e) (ReplayFast.packedGroup 6 0x6e2032c619072a01d2023c02b0b6a16cc2d285a106260a041ca89568083005c00f801b12aa040c3e5802b00ba02441ca804104ea01b418980470be2174c2b685e5048a17da023c11706261232020c7cb0b6a16cc5058590802f006c00b812305a60d7c0f887cb0056007c000803f008e09d40358393062201cc02085f100ca17da039c6290ba618743108289141501ae0398626808f165402385b0802f007c3e5801b05660004015806b009201e430380170bb101e6024839300ea01de1c9847f0966109421b848f090a06e403c822c80eb18a4315828f021101ae00085af04b216542d8817f008d005e0bb801680931b1c36285ff0592073a021c5e90c020a842f2401f86ce04ec015801b0086007c00481db009217fc2f485f10c020a04187895680930d644e98265009100a62d880290d8901260ed804900d601d425a84b3090e117c10d830f140e280417640758d7a15642c386c50d4e156c364868d050209ac04180a5140a06bc4ab89e7037a071c07a80f705d6028418b816f130501ae0ed869d0d321a5411b869b061e045c23f84b712ae109414d81908087007c021836700121f2c0cb81db00ea0244015806b140e1622035c077084a123c04085f10bee01ac2fd4081805602040438089140e1aa2044c02b00d60202043c5af0d7e1a9408b830f066a064414f896c8103281c35a4077805610d415b830f083101d62b886210c3a189c312861905d202640e580c702c1010e09d814109aa007c021836700ba01cc015809103b6070c03a8601054a179203ac063038a04a4187806d8c9e268c16140638c6a01542cf405d859e18ea021c13b003e05040ed84d50c52189c30c82a10c2d007e00d8359145e006c000835903e2007c015803f00da01cc1c980410be217dc30080430ad90106023802b0082018c015805c808f00ac02385a880e71acc2d885870d8a17fc16c864c80db00ac31486210c3a189c1448a06807f00fc312406b85120392031c5750afe162414480d903e501761c980b5009a193c0218640809b03e41384047872616cc2d2856700870c3c05640418d6a160432285a9022e067407c81a4807f192435785af0b0602d4114402984f2193200fc01f022a020200fc01b00020d640f88115007e010401485d5003e17e2014c043074612e4211818d022e192c01485848087191c35d812f0c45010608a80410086175400fc56b0be6007c2f54043874612e42118043008e18fc0ce861a808f130c23e84bb086a0ba44ce81bb033a0322021c6b10c3e07cc3214041844a191a01fc5a70aca164c2d180d10b5500ae01585f1073a1802015c39f07421aa200dc03f003601043e5802b00860b540ee81b500b601da021c127007e006c020802b00ba1f2c09e826700860b540ee81b500b606140af40438f960a341c98267067e0b4410781450596134408584730b2a16940e985668057006c11581030182010401f87cb027a049c0c0833f015e01b41688393041e010c15481c300c605d401580b51151010e3e580750035010600d803f06ce04e411f80430426016c020401b807e011c03587cb00e601341b5801b00ef057c0ed8089010d006e169801b01dd01360398047007e0132039c04700d61f2c01f828d047a0012035c047007e0d9c0f44047807e040c02387cb057a0a8c018820f04ea05c4085806b0221011e01f836702060acc020c1db0276055a01fc04106c20c9419481d5039a052400a8077068600fc03987ab09560352020c04702820ad43e580e706b60ca40a3880d0081039e07382d3036a051c27340e78f9600c4073827482830d9c0044047820603040d987cb0476010401882a306d60d6c15d81f50652051c0238247028108ee0d9810305ea0b6a0d9c355036608ea17ac2f50f9601040a38343064d0bd6102814704750bb61408686810f076c3268597010e18ea16fc7cb0b8a0e5404b41a9845e19420c2c0e3030a0e540d442758f96181432882750b150b6e3e582a30062083c167839502820b6c023829285b705c421342cf85b615f215dc2ed0b7d096e1a1825a822318a42b886170222182a12fc6bd0b0e03e432640e785260aec189822f0b76172407385c2845f05cc1bb84a109461264248822f0212174a044c7cb030a022404b4087810e16fa024c5a10b3e16cc2d880490b4900c6018858e810f17643278641073e0c3c0438012811305c4103808884b316d408985b08113189404486c0812f16ec2de85690b7e025c2e442498aea06162b48171030908a62fd86bf04f218920f6c17103d9057e3e5859702be163a0f4c33f030204ec09685af0b62165c2b3828704b104b6093812c83731f2c2ec864f021219420d4c7cb001a007407c82290371063e0bb824901f2063c0d4823703d210da124c5c90bf61afc16f868a80bb0d9c3e580050682049c12f805d0b2e047e2ec864f023e190202ec20f019e05c40c2805d0492022410380f9072609fa044c6bf01121af2124c6290ba6187408fc1eb0491033e2d485af0b62159c2d28393059d01361b387cb0546033c1078393009a00c40b883ab030a10fc08f41858ae215b40c2858a859f0ba4137405d80ba18aa018c5a90b6a159c2d285950062167a02ec05d0c0909d602e862a808f0d6c0c18127008d05062c0857b0afe15c42c4858b028208241ce82ce808f083c0b882db008e))) (q (q (ReplayFast.packedGroup 6 0x1284218847704ba056c08c81d880171f2c00b800d0b2e002c14286330c760e54158864904da279c012801a80171f2c006800b046a002c3e5800d0a4e051c10f8597003e006e0b985be80171f2c00685970016002400b818b009e030409e81810b7e05cc00d400d8f96002c0068177003a00bc1428025030900be00b82f3055a066c4aa8010803b00340bb87cb001600740178363043e1e9c0f2814706f2279c25084a9072a10ac21f8268805f05dc00fc18100610076004801705e60ab40cd804f0023257c1ca80e2801b1f2c0068019004a00ba006c00b0f96159c286859f001a00bc2d7821f0b32051c03485a0801b002400b82ad009e057a005c36d0013005c3e5800905161b34303862d0b1a16dc3298117073e09e405a86b9031600740d240098f96002c00b800d004a0024326860b0c9e17642cb8393061e0e7c4ab807704720abc32282830c75002600b87cb00160034163802506ca0024020801f00920e4c0088060803f16d42d88393002304ac25a4009802e003416387cb0472002401f806b07260eac0208431005605dc157820705dd00363e5800b002e00342ec859700220d8c004801f00fe01b2008c7cb001a18d4327864d049a18ca006c7cb0016005c006817700220d8c004807f003e01b42f485e50bf60e54075401f868606b2008c177002218042f285ff0726279c150826b0bd20ab42fd401182ee007c02b81870021015e01f806b00ca09ac12a401f85e60ab40cd81db12bd00363e5800b002e16cc2c885950b3e06740068363001216d41898195026a05540a9809502c500362b385950b6616c41c984cb0542264c2d0818700b5002e00b800b00fe1f2c00685d10c0e18b42db8653003a1b3c0b8816a801b005c005807f0f9600bc006864f035216fa006c017001601fc3e5802f055e0612005c0190f96002c14586cd0c0e18b42db8653003a0882005c7cb0032005c017801f043a08e401f82bb02e6003432785d90aea148c2928645073e00cc31d8395050609cc25989e712ae028c050845f04da0374005400d80321f2c0178017003e08e415d817300660034177401f8f9600640178181003e193c32485bf0bb218d4025c11702e609ac4f381270dbd007e00c87cb005e05dc00f82ef0302049c0c7805f00ad003601f805d01f20e54006401f80321f2c00b8187003e053401f402f830216bc2c885950ace0a1c2cb819d01f21b6c0174033855e005a00fc205028e096a00cc2b1002f005c1b4801f056a005c00c836d006501062ca85710c4a18b4313860b01f202aa00cc01f00320ad2015c59100b6159a00cc7cb002e00641b6801f0096000402c83930756132c218846b0486095c1c9802b0082018403185810b0615fc17481f680c7018c05a8951019a0a52031c5a900aa17da030c5b500aa181202cc6bd0b0e17fc35980b5009a1932025c7cb002e00641b680010c561884313806104ae185a00fc1e3002e00641b68955003e1f2c02781db0096016413d802b011612cc1d58311090a10c41258a010081016600b801906da255400f804f03b61f2c160404f82620d8c48080a7027e055402c804f0481012e048862b0c32188430b83950136189c1b189e10139007e081801e8057018c2ec401f8f9600644aa801706da00041b782190182007c1c9804b00561ae4303858d0d5a1b3c039869280971f2c00c8955002e03041b6836f0432000400f804b0055018e1c980630aea1904328864500e70e8418880b50512037a025c393002e00641b6895500e617c4070856d0bee012c2f24073802e00641b6800112aa0e4c03180730742169402a864080e70e4c1d5843109661214039825d06221274002407387261944322831112ae0a24320405b8b2e09f42d4402b8c5618840308616803f1b1c31385870d661a3405a8209068a22ca00cc01706d200ac00f87cb0032057c02d81850ca5016e0af82df01c606140b983950aea182c3208651075604dc140841f086206640a580cb049d010603185e4803f00ac00b810303020db43e5813d0182007c02080478ba218b42c686cf0ca61ae409b80b502e2229a020c7cb01c60e5400f80410b7e16ec02a85bc80831f2c0718395003e06040b980e9003715d4305865100361912015c02b06d2005a015c019005600ce40680a903ba016a015c2b300321f2c0158033051a0e4c2658993048600141c984b50836121c04b817302160c7c09989e6806700ac0c0828505460a4c0bb803184ee07940b2402b8062165c14280ce803f06042c785b50b2a159c14385a9003704dc05a88a680330db400bc01b003e005c02082b50f9600ac4aa81e100ba02441ca804704ea006403580330ba615b42f285f7016a023a019c09b00c900663e5802b012201741ca804704ea0d7c0c181270032174c178856c8033019403980190b121ad4019867e80330e541898419092e109423781f30c8a00642ba40738c5218743108615022e08240df81eb1216057448940658c2e15ec347863505b21a22023c7cb0b6a16cc2c885950ace165c2d48313016a050a020c01f0f9600ac00b801b0082011c03981db009211fc24784a10372019408c860680cb1f2c03b806480e71f2c0238363004a01b42f485fb0ada181c2ec85e5072a00e2036c7cb00ca01b41ca863b0afa1a8434c823702ee043a036c47f099610dc247899300f6) (ReplayFast.packedGroup 6 0x16442d085a90b620c3c1cf828312ad004e0078369000e003c4da80110f960024009864f0c8a182c31a864d0b7e1944104801a8027008400983930c4e17fc05e81ed0b95004e106847f096612d42658425090a124c4c9801f04220ae4009873b0031004e31480130b7900862d985950b62163c0fc85b500370e4c01a401186ce003a004c00f06b600241b3813f02620df40a94009800e003c43282e106d226d41b387cb0012193c322860b0bb218d431d85bf0ca20c4c1418209073e0e540164009801e001c4da8367011a0da43e5886505c2002406282c5003611fc26584251326007c13082110022006439d81370c0206842fb401b872a1a5c342869f03ae082437140198b9a07cc2dd4011899611ac259845f0031003e003800f05c627ac007800700421f2c0d181db0062083423f84cb086e264c00d81d1002216fc07f8650802305dc012802701fe16ec0ce8010804f02dc30240258b7a03fc315401b8b2216542cb858f0e7616d2007c007001e008400b87cb004a00ac1b6801b0ca6191431a864d0c9218ec328826b0412071411184550405006e00d86c9042e0a4200dc17703b6031401381db09a2118c265846b003600cc00c86168067076c00d895f057e0674100402b83b616dc2cf85a10b5e16c40e2809306da07e2012c7cb000e003c0108017055e0b841b68297036e0094019802b03121932019c6070d721b2436786ad07260c44080402b804e0e4c35e86b30d1a1a9c08d86c6804f05dc01382c912bd009e08989e70d2209ac36040258b6e167c2d785a90b4a046c2da40218f96001c0d38021004e009401586530b2e192431d86330b7e0e5413680b88057001c3e581a700420094015803101c60e5423f84cb0942264c08c82a680630db4007402b806616da010c007001e069c3e580170042191431a86490c7618cc1b680db0ca100863e58007001e005c0d3802106c60db40c1802b00621b3c34986b90d861a8406d8682806309dc0f2817706f20f0425a83950dd21a5c34282090d3d00ae2c885950b420e5413140218f96001c0d380210b6e0a2c35085d1072a027a010c7cb000e005c0d3803880331884010862a802f0b7405d400f8f96001c007802b002e193c32285d90c9a0e7c00c863b0506281a00bc1a3002e076c31686070b6e1ae436686a10d9207cc1cf8283061e106421240178346257400b40298c4e00a42ff401783b6005c019402b800e003c17180d70f96009401586530c9e165c2df822f00a61942015c285004a060401d8033006205dc00b83950dce17a41198104802f05dc213400f8f96001c00b800f0c9e19142ec86350c9a0c3c1cf8393003218ec14184b0803319341c985d90c9e0e7c1878645055e0b843208289052e06dc094400f802e1f2c003802b001e006401f86930d421b240e28036807f05dc0ed801b12be0afc021819d0c2e0a84314401983b600642d8400f867e0abc1708297036e003c01bc6cd05321b22007c03f02ee003c01b82ca801f0e4c37385ff0d8a003c08b86e0806f257c4f382bf04d600dc347403f8b660a642d8402b800e0b7406180d2802f1f2c0208181002e00ac329864f0c9217642cb8635009616fa015c01700821f2c015803e80830d8c14e403f807200ea00fc01f0c5500c631486010d3a00c42e6403b8c0e16dc14586cd0ba202c44ba8250807300e41ca81e6807318642f485c5046e067407d40338b2216542d0858f006306741ca89f48057069c00340178f96001c16e81510566005c480835501a602440c080e3001205b40598343005e00ac105402f8c5a181c13c86cc80570e540bb808313ce07f43bf401f8c0a07cc365401d8bfe07cc362401b8c3207fc2f440198b66167c15085a0802f0bcc02284be800f005c003801905ee0d9c1d9823101da006a00cc00706d200643e58017003a0abc02e82b1003e0094086806a803f1f2c02e8395007e057c13a82bb0056007c01780850bb100be1ca8137032606ac412401f872a0214305401d800e005c15880190f9600fc019805d05ca048c0af827500560aec1ca801d003e0aec173817d076500ae3e58248803f00741ca801f04de176200fc13700ca007c32280f902e2059a00fc0b50075007630b862101b6185200dc535029d00362de86290b2a174c313800d020d00661b38006801b0d4c009400b8f8607ca004c5b30b2216542da85a10b5207e42c7839f06260e54141802c800f002400580170f96181c316858d0ca60ac4361804d016602d400386b88013002c00487cb0ca500260058009002e00341b687cb0d9e0a2c316858d0d261b241c9831100fa1b0c156818b0d4203cc35c400d8016005c3e5828b0c0e18b42c6800d0d8601f40268395016602d435081df0d710036005801700120db43e585b70316013c0608181027a011a005c0170f96002c006864d055e043431d400d801a1f2c00580170032010415781db08fe0eac25084310232164401580bf01990036004800b06da1f2c00686510c9a18d408981c10c65003600587cb002e00241b6800d0082006c0ed84b300c2121400e80550bca17fc10185e8803b159c2cf80390b5d006e00b80090f96002c006836d00360bdc03382aa8037006c1c9825f04fd006e020801b02ee11fc25081e506f1006e2c885670b6216bc0ce8226801b0ab40c5836d03b60b0423f83ab0996)) (q (ReplayFast.packedGroup 3 0x2c00a8149036205a416682e701661f2c07e8345000a09dc09380290726003408f802f0452079450289210bca045c347400d81e207244a2400b80a205e2001c0110f96003c004800702f614040bc8023001602540378071033e07bc0d38005024a000c1b48341025a07ec0068591033a165a001c34501fa04b40014011856a003e00b8006801727e42804009800e003c4da800900260d7c12980110f960da40ed800b0c9e19142ec86350c9a18ec1878283073e12c2005c1db0032007400d801f0d1e002c2f2401f803e0a841318600803f17a4005869c803b185c30c86210c4e0474315401b8f86007200cc1db0b66) (ReplayFast.packedGroup 1 0xe00240ac80070002002401e821502420ad2000c00700120564008800700120b5c0018123007a0acc0008297068a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16616 : (runProg 6 (evenMask 217) (s16616,get4 s16616 0) p16616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h61 h64 h74 h76 h82 h84 h90 h94 h100 h108 h119 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u89 := (R (R (R u90 (R (R Z1339 u74 74) u82 82) 90) u94 94) u122 122)
  have u92 := (R (R (R u90 (R (R Z1340 u74 74) u82 82) 90) u94 94) u122 122)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u75 := (R u108 (R u92 (R u76 Z582 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z591 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z592 76) 92) 108)
  have u25 := (R u89 Z1235 89)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s16616 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7014 u52 52),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1842 u44 44) u52 52),Z3445,(R (R Z5501 u91 91) u124 124)⟩,⟨⟨(R u7 Z335 7),(R Z7241 u75 75),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z2086 57),Z3775,(R (R Z5703 u100 100) u124 124)⟩,⟨⟨(R Z784 u12 12),Z7581,(R Z784 u12 12),(R Z784 u12 12)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4130 u84 84) u91 91),(R (R Z6729 u52 52) u68 68)⟩,⟨(R (R Z1230 u84 84) u96 96),Z2916,(R Z5034 u124 124),(R Z6848 u68 68)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7065 u74 74),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1937,Z3550,(R (R Z5564 u93 93) u124 124)⟩,⟨⟨Z447,(R Z7298 u80 80),Z447,Z447⟩,Z2208,Z3827,(R Z5786 u124 124)⟩,⟨⟨Z940,(R Z7625 u52 52),Z940,Z940⟩,Z2598,(R (R Z4422 u96 96) u100 100),(R (R Z6751 u68 68) u75 75)⟩,⟨Z1614,(R u57 Z3034 57),(R (R Z5155 u84 84) u124 124),(R (R Z6876 u52 52) u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7120 u74 74),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1968,Z3620,(R (R Z5623 u96 96) u124 124)⟩,⟨⟨(R (R Z650 u73 73) u93 93),(R Z7415 u80 80),(R (R Z650 u73 73) u93 93),(R (R Z650 u73 73) u93 93)⟩,(R (R Z2319 u46 46) u61 61),Z3862,(R Z5848 u124 124)⟩,⟨⟨Z1076,(R Z7810 u52 52),Z1076,Z1076⟩,(R (R (R Z2716 u84 84) u100 100) u124 124),Z4594,(R (R Z6782 u68 68) u80 80)⟩,⟨Z1724,Z3335,(R (R Z5256 u100 100) u124 124),Z6920⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z7165 u52 52) u74 74),(R u7 Z306 7),(R u7 Z306 7)⟩,Z2030,Z3712,(R Z5667 u100 100)⟩,⟨⟨(R u7 Z714 7),(R (R Z7481 u52 52) u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u126 Z2393 126),Z3931,(R Z6441 u52 52)⟩,⟨(R u71 Z1163 71),(R u126 Z2815 126),(R Z4716 u124 124),(R Z6810 u68 68)⟩,⟨(R Z1764 u100 100),Z3385,(R (R (R Z5452 u91 91) u100 100) u124 124),Z6963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7029 u52 52),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1879,Z3471,(R (R Z5515 u93 93) u96 96)⟩,⟨⟨(R u7 Z339 7),(R Z7267 u75 75),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z2095 57),Z3782,(R Z5730 u124 124)⟩,⟨⟨(R u1 Z827 1),Z7605,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u108 Z2485 108),(R Z4162 u84 84),(R (R Z6735 u68 68) u74 74)⟩,⟨Z1358,(R u57 Z2939 57),(R Z5049 u124 124),(R Z6856 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7077 u74 74) u80 80),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1951,Z3589,(R (R Z5579 u93 93) u124 124)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z7351 u52 52),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,(R u108 Z2220 108),Z3832,(R Z5809 u124 124)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z7707,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R (R (R Z2611 u82 82) u113 113) u122 122),(R Z4470 u100 100),(R (R Z6758 u68 68) u75 75)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z5170 u84 84) u124 124),(R Z6890 u74 74)⟩⟩,⟨⟨⟨Z268,(R Z7138 u74 74),Z268,Z268⟩,Z1975,Z3656,(R (R Z5636 u96 96) u124 124)⟩,⟨⟨Z654,(R Z7436 u80 80),Z654,Z654⟩,(R (R Z2342 u105 105) u125 125),Z3868,(R Z5860 u124 124)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7835 u52 52),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),Z4638,(R (R Z6787 u68 68) u80 80)⟩,⟨Z1735,Z3351,(R Z5296 u124 124),(R Z6933 u80 80)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7181 u75 75),(R u7 Z317 7),(R u7 Z317 7)⟩,Z2042,Z3722,(R (R Z5678 u100 100) u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z7514 u82 82),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2402,Z3947,Z6653⟩,⟨(R u119 (R u71 Z1174 71) 119),(R u127 (R u119 Z2856 119) 127),(R Z4935 u124 124),(R Z6815 u68 68)⟩,⟨Z1771,Z3412,(R (R Z5471 u91 91) u124 124),Z6968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7046 u74 74) u75 75),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1903,Z3491,(R (R Z5527 u93 93) u100 100)⟩,⟨⟨(R u7 Z343 7),(R Z7273 u75 75),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z2159 u44 44) u46 46),Z3787,(R Z5748 u124 124)⟩,⟨⟨Z919,(R Z7610 u52 52),Z919,Z919⟩,(R u57 Z2512 57),(R Z4248 u124 124),(R (R Z6741 u68 68) u74 74)⟩,⟨(R (R Z1365 u25 25) u28 28),(R u62 (R u57 Z2966 57) 62),(R (R (R Z5100 u84 84) u91 91) u124 124),(R (R Z6861 u52 52) u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z7088 u74 74) u82 82),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1955,Z3596,(R (R Z5593 u96 96) u100 100)⟩,⟨⟨Z519,Z7380,Z519,Z519⟩,(R u108 (R u76 Z2275 76) 108),Z3839,Z5823⟩,⟨⟨Z982,(R Z7725 u52 52),Z982,Z982⟩,Z2633,Z4514,(R (R Z6764 u68 68) u80 80)⟩,⟨(R u65 Z1689 65),(R u127 (R u119 Z3257 119) 127),(R (R Z5181 u84 84) u124 124),(R Z6895 u74 74)⟩⟩,⟨⟨⟨Z290,(R (R Z7150 u52 52) u74 74),Z290,Z290⟩,(R u7 Z1990 7),Z3665,(R (R Z5648 u96 96) u124 124)⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R Z7461 u80 80),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,(R u126 Z2377 126),Z3876,(R (R Z5957 u68 68) u74 74)⟩,⟨Z1118,(R (R Z2770 u113 113) u125 125),Z4658,(R (R Z6793 u68 68) u82 82)⟩,⟨Z1755,Z3357,(R Z5310 u124 124),(R Z6939 u80 80)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z7197 u75 75) u80 80),(R u71 Z322 71),(R u71 Z322 71)⟩,Z2049,Z3738,(R Z5687 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z7532 u82 82),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u127 Z2430 127),(R Z4050 u84 84),(R (R Z6716 u68 68) u80 80)⟩,⟨Z1193,(R u119 Z2874 119),(R (R Z4977 u93 93) u124 124),(R Z6822 u68 68)⟩,⟨(R Z1814 u100 100),Z3418,(R (R Z5479 u91 91) u124 124),Z6985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7056 u74 74),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1921,Z3505,(R (R Z5549 u93 93) u124 124)⟩,⟨⟨(R u71 Z370 71),(R (R Z7285 u52 52) u75 75),(R u71 Z370 71),(R u71 Z370 71)⟩,Z2189,Z3803,(R Z5772 u124 124)⟩,⟨⟨Z928,(R Z7616 u52 52),Z928,Z928⟩,Z2560,(R (R Z4364 u91 91) u124 124),(R (R (R Z6746 u52 52) u68 68) u74 74)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R u57 Z3021 57),(R (R (R Z5136 u84 84) u100 100) u124 124),(R (R Z6867 u52 52) u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7100 u74 74),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1962,Z3616,(R Z5609 u96 96)⟩,⟨⟨Z621,(R (R Z7402 u80 80) u82 82),Z621,Z621⟩,Z2306,Z3858,(R Z5835 u124 124)⟩,⟨⟨(R (R Z1070 u81 81) u93 93),(R Z7789 u52 52),(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,(R (R Z2663 u113 113) u123 123),(R Z4548 u124 124),(R Z6774 u68 68)⟩,⟨Z1714,Z3321,(R Z5218 u91 91),(R Z6909 u75 75)⟩⟩,⟨⟨⟨Z295,(R (R Z7156 u52 52) u74 74),Z295,Z295⟩,(R u71 Z2018 71),Z3696,(R Z5658 u100 100)⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R Z7469 u80 80),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,(R u126 Z2386 126),Z3881,Z6265⟩,⟨(R u7 Z1137 7),(R u126 Z2807 126),(R Z4685 u124 124),(R (R Z6803 u68 68) u82 82)⟩,⟨(R Z1759 u100 100),Z3375,(R (R (R Z5441 u91 91) u96 96) u124 124),(R Z6948 u82 82)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z7219 u75 75),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z2078 u100 100),Z3759,(R Z5695 u100 100)⟩,⟨⟨Z774,(R Z7547 u82 82),Z774,Z774⟩,Z2440,Z4098,(R Z6724 u68 68)⟩,⟨Z1203,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5000 u100 100) u124 124),(R Z6833 u68 68)⟩,⟨Z1822,Z3427,(R Z5488 u91 91),Z7004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7019,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1843 u44 44) u52 52),Z3451,(R Z5503 u91 91)⟩,⟨⟨(R u7 Z336 7),(R Z7243 u75 75),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 Z2089 57),Z3776,(R (R Z5705 u100 100) u124 124)⟩,⟨⟨(R u1 Z814 1),Z7582,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z4142 u84 84) u100 100),(R (R (R Z6731 u68 68) u74 74) u75 75)⟩,⟨(R Z1231 u84 84),Z2917,(R Z5040 u124 124),(R Z6849 u68 68)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7070 u74 74) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1945 u46 46) u54 54),Z3572,(R Z5566 u93 93)⟩,⟨⟨Z458,(R Z7300 u80 80),Z458,Z458⟩,Z2209,Z3828,(R Z5794 u124 124)⟩,⟨⟨Z943,(R Z7680 u52 52),Z943,Z943⟩,(R (R Z2607 u113 113) u122 122),(R (R Z4461 u96 96) u124 124),(R (R Z6753 u68 68) u75 75)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z5159 u84 84),(R (R Z6881 u52 52) u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7121 u74 74),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1969,Z3632,(R Z5626 u96 96)⟩,⟨⟨(R (R Z651 u73 73) u93 93),(R Z7416 u80 80),(R (R Z651 u73 73) u93 93),(R (R Z651 u73 73) u93 93)⟩,(R (R Z2320 u46 46) u61 61),Z3863,(R Z5850 u124 124)⟩,⟨⟨Z1077,(R Z7815 u52 52),Z1077,Z1077⟩,(R (R (R Z2717 u84 84) u100 100) u124 124),Z4610,(R (R Z6784 u68 68) u80 80)⟩,⟨Z1726,Z3337,(R Z5266 u124 124),Z6923⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z7170 u52 52) u74 74),(R u7 Z314 7),(R u7 Z314 7)⟩,Z2035,Z3713,(R Z5668 u100 100)⟩,⟨⟨(R u7 Z716 7),(R Z7494 u82 82),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u126 Z2394 126),Z3935,Z6469⟩,⟨(R u119 (R u71 Z1165 71) 119),(R u126 Z2816 126),(R Z4722 u124 124),(R Z6811 u68 68)⟩,⟨Z1767,Z3386,(R Z5460 u91 91),Z6964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7034 u52 52),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1893,Z3472,(R (R (R Z5519 u93 93) u96 96) u124 124)⟩,⟨⟨(R u7 Z340 7),(R Z7269 u75 75),(R u7 Z340 7),(R u7 Z340 7)⟩,Z2136,Z3783,(R Z5736 u124 124)⟩,⟨⟨Z877,Z7606,Z877,Z877⟩,(R u108 Z2491 108),(R (R Z4182 u84 84) u124 124),(R (R Z6737 u68 68) u74 74)⟩,⟨Z1361,(R u57 Z2940 57),(R Z5052 u124 124),(R Z6857 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7079 u74 74) u80 80),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1952,Z3591,(R (R Z5582 u93 93) u124 124)⟩,⟨⟨(R Z514 u12 12),Z7370,(R Z514 u12 12),(R Z514 u12 12)⟩,(R (R (R Z2241 u75 75) u105 105) u123 123),Z3833,(R Z5812 u124 124)⟩,⟨⟨Z971,Z7709,Z971,Z971⟩,(R (R Z2612 u82 82) u122 122),(R Z4490 u100 100),(R (R Z6759 u68 68) u75 75)⟩,⟨(R u1 Z1663 1),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z5172 u84 84),(R Z6892 u74 74)⟩⟩,⟨⟨⟨Z269,(R Z7145 u74 74),Z269,Z269⟩,(R u7 Z1981 7),Z3658,(R Z5638 u96 96)⟩,⟨⟨Z657,(R Z7437 u80 80),Z657,Z657⟩,(R (R Z2344 u105 105) u125 125),Z3873,(R Z5864 u124 124)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z4644 u124 124),(R (R Z6788 u68 68) u80 80)⟩,⟨Z1743,Z3352,(R Z5301 u124 124),(R Z6934 u80 80)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7183 u75 75),(R u71 Z319 71),(R u71 Z319 71)⟩,Z2044,Z3733,(R Z5681 u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z7515 u82 82),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2406,Z3955,(R (R Z6713 u68 68) u74 74)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R u127 (R u119 Z2859 119) 127),(R Z4960 u91 91),(R (R Z6816 u52 52) u68 68)⟩,⟨Z1773,Z3413,(R Z5475 u91 91),(R Z6969 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7048 u74 74) u75 75),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1905,Z3495,(R (R Z5528 u93 93) u100 100)⟩,⟨⟨(R u7 Z344 7),(R Z7275 u75 75),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z2162 u44 44) u46 46),Z3789,(R Z5750 u124 124)⟩,⟨⟨Z922,Z7612,Z922,Z922⟩,(R u57 Z2518 57),(R (R Z4322 u91 91) u100 100),(R (R Z6742 u68 68) u74 74)⟩,⟨Z1461,(R u62 (R u57 Z2970 57) 62),(R (R Z5109 u84 84) u93 93),(R Z6863 u68 68)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z7090 u74 74) u82 82),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1956,Z3613,(R (R (R Z5596 u96 96) u100 100) u124 124)⟩,⟨⟨Z599,(R Z7386 u52 52),Z599,Z599⟩,(R u108 (R u76 Z2281 76) 108),Z3840,(R Z5826 u124 124)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z7769,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R (R Z2635 u52 52) u55 55),Z4526,(R Z6766 u68 68)⟩,⟨(R u65 Z1692 65),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R Z5185 u84 84) u124 124),(R Z6896 u74 74)⟩⟩,⟨⟨⟨Z291,(R Z7152 u74 74),Z291,Z291⟩,(R u7 Z1992 7),Z3675,(R (R Z5650 u96 96) u124 124)⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R Z7463 u80 80),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,(R u126 Z2380 126),Z3877,(R (R Z5969 u68 68) u80 80)⟩,⟨(R (R Z1124 u82 82) u94 94),(R u126 Z2800 126),Z4662,(R (R Z6799 u68 68) u82 82)⟩,⟨Z1756,Z3359,(R (R (R Z5429 u91 91) u93 93) u124 124),(R Z6940 u80 80)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R (R Z7200 u52 52) u75 75) u80 80),(R u71 Z324 71),(R u71 Z324 71)⟩,Z2054,Z3739,(R (R Z5691 u100 100) u124 124)⟩,⟨⟨Z761,(R Z7539 u82 82),Z761,Z761⟩,(R u127 Z2433 127),Z4082,(R Z6718 u68 68)⟩,⟨Z1195,Z2878,(R Z4985 u96 96),(R Z6824 u68 68)⟩,⟨(R Z1815 u100 100),Z3422,(R Z5482 u91 91),Z6987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7059 u74 74),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1922,Z3512,(R Z5553 u93 93)⟩,⟨⟨(R u1 Z389 1),(R (R Z7293 u80 80) u82 82),(R u1 Z389 1),(R u1 Z389 1)⟩,Z2202,Z3805,(R Z5777 u124 124)⟩,⟨⟨Z930,Z7618,Z930,Z930⟩,(R (R Z2581 u52 52) u54 54),(R (R Z4374 u93 93) u100 100),(R (R Z6748 u68 68) u75 75)⟩,⟨Z1553,(R u57 Z3022 57),(R Z5141 u84 84),(R Z6869 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7102 u74 74),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1963,Z3617,(R (R Z5615 u96 96) u124 124)⟩,⟨⟨Z629,(R (R Z7404 u80 80) u82 82),Z629,Z629⟩,Z2310,Z3859,Z5838⟩,⟨⟨(R Z1072 u81 81),Z7800,(R Z1072 u81 81),(R Z1072 u81 81)⟩,Z2693,Z4566,(R (R Z6777 u52 52) u68 68)⟩,⟨Z1715,Z3326,(R (R Z5220 u91 91) u124 124),(R Z6910 u75 75)⟩⟩,⟨⟨⟨Z296,(R Z7158 u74 74),Z296,Z296⟩,(R u119 (R u71 Z2019 71) 119),Z3707,(R (R Z5661 u100 100) u124 124)⟩,⟨⟨(R u7 Z707 7),(R Z7471 u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u126 Z2388 126),Z3899,(R Z6305 u80 80)⟩,⟨(R u7 Z1141 7),(R u126 Z2809 126),(R Z4687 u124 124),(R (R (R Z6804 u52 52) u68 68) u82 82)⟩,⟨(R Z1760 u100 100),Z3378,(R (R Z5446 u91 91) u100 100),(R Z6952 u82 82)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z7220 u75 75),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z2079 u100 100),Z3760,(R (R Z5696 u100 100) u124 124)⟩,⟨⟨(R Z779 u12 12),(R Z7549 u82 82),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2449,Z4102,(R Z6725 u68 68)⟩,⟨Z1205,(R u119 Z2910 119),(R Z5010 u124 124),(R Z6834 u68 68)⟩,⟨Z1825,Z3428,(R (R Z5492 u91 91) u124 124),Z7006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7020 u52 52),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1844 u44 44) u52 52),Z3469,(R (R Z5504 u91 91) u124 124)⟩,⟨⟨(R u7 Z337 7),(R Z7265 u75 75),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 Z2091 57),Z3778,(R Z5715 u124 124)⟩,⟨⟨(R u1 Z821 1),Z7583,(R u1 Z821 1),(R u1 Z821 1)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4146 u84 84),(R (R Z6732 u68 68) u74 74)⟩,⟨(R (R Z1233 u84 84) u96 96),Z2920,Z5042,(R Z6851 u68 68)⟩⟩,⟨⟨⟨Z88,(R (R Z7073 u74 74) u80 80),Z88,Z88⟩,(R (R Z1948 u46 46) u54 54),Z3574,(R (R Z5570 u93 93) u124 124)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z7325,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,(R Z2210 u44 44),Z3829,(R Z5800 u124 124)⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u91 91),Z7698,(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,(R (R (R Z2608 u82 82) u113 113) u122 122),(R (R Z4463 u96 96) u124 124),(R (R Z6756 u68 68) u75 75)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5163 u84 84) u124 124),(R Z6888 u74 74)⟩⟩,⟨⟨⟨Z247,(R Z7122 u74 74),Z247,Z247⟩,Z1971,Z3642,(R (R Z5630 u96 96) u124 124)⟩,⟨⟨Z652,(R Z7418 u80 80),Z652,Z652⟩,Z2330,Z3864,(R Z5855 u124 124)⟩,⟨⟨Z1079,(R Z7825 u52 52),Z1079,Z1079⟩,(R (R (R Z2718 u84 84) u100 100) u124 124),(R Z4614 u124 124),(R (R Z6785 u68 68) u80 80)⟩,⟨Z1729,Z3339,(R Z5275 u124 124),Z6925⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z7173 u75 75) u80 80),(R u7 Z315 7),(R u7 Z315 7)⟩,Z2036,Z3716,(R (R Z5670 u100 100) u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z7496 u82 82),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2396,Z3939,Z6513⟩,⟨(R u71 Z1169 71),(R u126 Z2818 126),(R Z4915 u84 84),(R Z6812 u68 68)⟩,⟨Z1768,Z3388,(R (R Z5462 u91 91) u124 124),Z6965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7037 u74 74) u75 75),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1894,Z3473,(R (R Z5524 u93 93) u100 100)⟩,⟨⟨(R u7 Z341 7),(R (R Z7270 u52 52) u75 75),(R u7 Z341 7),(R u7 Z341 7)⟩,Z2145,Z3784,(R Z5741 u124 124)⟩,⟨⟨Z887,Z7607,Z887,Z887⟩,(R (R Z2504 u80 80) u128 128),(R (R Z4184 u84 84) u124 124),(R (R Z6739 u68 68) u74 74)⟩,⟨(R (R Z1363 u25 25) u28 28),(R u57 Z2945 57),(R Z5054 u124 124),(R Z6858 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z7082 u74 74) u82 82),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1953,Z3594,(R (R Z5584 u93 93) u124 124)⟩,⟨⟨(R Z515 u12 12),Z7372,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u108 Z2269 108),Z3835,(R Z5814 u124 124)⟩,⟨⟨Z973,Z7713,Z973,Z973⟩,Z2613,(R Z4502 u100 100),(R (R Z6761 u68 68) u75 75)⟩,⟨(R u1 Z1666 1),(R u126 Z3207 126),(R Z5175 u84 84),(R Z6893 u74 74)⟩⟩,⟨⟨⟨Z270,(R Z7147 u74 74),Z270,Z270⟩,(R u7 Z1984 7),Z3661,(R (R Z5641 u96 96) u124 124)⟩,⟨⟨Z663,(R Z7439 u80 80),Z663,Z663⟩,(R (R Z2346 u105 105) u125 125),Z3874,(R Z5866 u124 124)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z2743 u54 54) u55 55) u61 61),Z4650,(R (R Z6790 u68 68) u80 80)⟩,⟨Z1744,Z3353,(R Z5305 u124 124),(R Z6935 u80 80)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z7194 u75 75) u80 80),(R u71 Z320 71),(R u71 Z320 71)⟩,Z2047,Z3735,(R Z5682 u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z7517 u82 82),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2426 u63 63),Z3963,(R (R Z6714 u68 68) u75 75)⟩,⟨Z1182,(R u127 (R u119 Z2862 119) 127),(R (R Z4964 u91 91) u124 124),(R Z6818 u68 68)⟩,⟨Z1791,Z3415,(R Z5476 u91 91),Z6976⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R Z7050 u74 74) u75 75),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,Z1919,Z3498,(R (R (R Z5530 u93 93) u100 100) u124 124)⟩,⟨⟨(R u71 Z363 71),(R (R Z7276 u52 52) u75 75),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u108 Z2173 108),Z3792,(R Z5759 u124 124)⟩,⟨⟨Z924,Z7613,Z924,Z924⟩,(R u57 Z2521 57),(R Z4342 u91 91),(R (R Z6743 u68 68) u74 74)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R u62 (R u57 Z2971 57) 62),(R (R (R Z5113 u84 84) u93 93) u124 124),(R Z6864 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7096 u74 74),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1957,Z3614,(R (R Z5606 u96 96) u124 124)⟩,⟨⟨Z609,(R (R Z7398 u80 80) u82 82),Z609,Z609⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),Z3841,(R Z5830 u124 124)⟩,⟨⟨Z1023,Z7773,Z1023,Z1023⟩,(R Z2637 u52 52),Z4530,(R Z6771 u68 68)⟩,⟨(R u65 Z1698 65),Z3317,(R (R Z5188 u84 84) u124 124),(R Z6898 u74 74)⟩⟩,⟨⟨⟨Z293,(R Z7153 u74 74),Z293,Z293⟩,(R u7 Z1995 7),Z3677,(R Z5655 u100 100)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z7465 u80 80),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R u126 Z2382 126),Z3878,(R Z6001 u68 68)⟩,⟨(R (R Z1127 u82 82) u94 94),(R u126 Z2803 126),(R Z4666 u124 124),(R (R Z6800 u68 68) u82 82)⟩,⟨Z1757,Z3372,(R (R Z5437 u91 91) u96 96),(R Z6941 u80 80)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z7208 u75 75) u82 82),(R u71 Z325 71),(R u71 Z325 71)⟩,Z2070,Z3756,(R Z5693 u100 100)⟩,⟨⟨Z762,(R Z7541 u82 82),Z762,Z762⟩,(R u127 Z2437 127),Z4086,(R Z6720 u68 68)⟩,⟨Z1197,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R Z4989 u96 96) u124 124),(R Z6831 u68 68)⟩,⟨(R Z1816 u100 100),Z3424,(R Z5484 u91 91),Z6989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7061 u74 74),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1924,Z3531,(R (R Z5557 u93 93) u124 124)⟩,⟨⟨(R u1 Z392 1),(R Z7294 u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,Z2204,Z3806,(R Z5781 u124 124)⟩,⟨⟨Z935,(R Z7621 u52 52),Z935,Z935⟩,(R (R Z2582 u52 52) u54 54),(R Z4408 u93 93),(R (R (R Z6749 u68 68) u75 75) u80 80)⟩,⟨Z1554,(R u57 Z3032 57),(R Z5145 u84 84),(R (R Z6872 u52 52) u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7104 u74 74),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1965,Z3618,(R Z5617 u96 96)⟩,⟨⟨(R (R Z646 u73 73) u93 93),(R (R Z7406 u80 80) u82 82),(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,(R (R Z2316 u46 46) u61 61),Z3860,(R Z5841 u124 124)⟩,⟨⟨(R Z1073 u93 93),Z7803,(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R (R Z2713 u100 100) u124 124),Z4570,(R (R (R Z6779 u68 68) u80 80) u82 82)⟩,⟨Z1717,Z3327,(R (R Z5233 u93 93) u124 124),(R Z6912 u75 75)⟩⟩,⟨⟨⟨Z297,(R Z7160 u74 74),Z297,Z297⟩,(R u71 Z2021 71),Z3708,(R Z5664 u100 100)⟩,⟨⟨(R u7 Z710 7),(R (R Z7472 u52 52) u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u126 Z2390 126),(R Z3903 u84 84),(R Z6321 u80 80)⟩,⟨(R u7 Z1146 7),(R u126 Z2812 126),(R Z4702 u124 124),(R Z6807 u68 68)⟩,⟨(R Z1761 u100 100),Z3382,(R (R Z5449 u91 91) u100 100),(R Z6954 u82 82)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z7222 u75 75),(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z2081 u100 100),Z3762,(R Z5698 u100 100)⟩,⟨⟨(R Z780 u12 12),(R (R Z7559 u52 52) u82 82),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2454,(R Z4114 u124 124),(R Z6726 u68 68)⟩,⟨Z1206,(R u119 Z2911 119),(R Z5019 u124 124),(R Z6836 u68 68)⟩,⟨Z1831,Z3430,(R Z5495 u91 91),Z7009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z7028,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1871,Z3470,(R (R Z5506 u91 91) u124 124)⟩,⟨⟨(R u7 Z338 7),(R Z7266 u75 75),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z2093 57),Z3780,(R Z5723 u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z7586 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u108 Z2481 108),(R Z4154 u84 84),(R (R (R Z6733 u68 68) u74 74) u80 80)⟩,⟨(R (R Z1234 u84 84) u96 96),Z2923,(R Z5045 u124 124),(R (R Z6854 u52 52) u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z7075 u74 74) u80 80),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1950 u46 46) u54 54),Z3579,(R (R Z5575 u93 93) u124 124)⟩,⟨⟨(R Z462 u12 12),Z7332,(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z2213 u44 44),Z3830,(R Z5805 u124 124)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u91 91),Z7706,(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,(R (R (R Z2610 u82 82) u113 113) u122 122),(R (R Z4464 u96 96) u124 124),(R (R Z6757 u68 68) u75 75)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z5166 u84 84),(R Z6889 u74 74)⟩⟩,⟨⟨⟨Z267,(R Z7123 u74 74),Z267,Z267⟩,Z1974,Z3651,(R Z5632 u96 96)⟩,⟨⟨Z653,(R (R Z7421 u52 52) u80 80),Z653,Z653⟩,Z2336,Z3866,(R Z5858 u124 124)⟩,⟨⟨Z1088,(R Z7830 u52 52),Z1088,Z1088⟩,Z2719,Z4630,(R (R Z6786 u68 68) u80 80)⟩,⟨Z1730,Z3341,(R Z5290 u124 124),(R (R Z6932 u80 80) u82 82)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7180 u75 75),(R u7 Z316 7),(R u7 Z316 7)⟩,Z2041,Z3718,(R Z5677 u100 100)⟩,⟨⟨(R u7 Z720 7),(R (R Z7499 u52 52) u82 82),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2401,Z3943,(R Z6525 u52 52)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R u127 (R u119 Z2853 119) 127),(R (R Z4919 u84 84) u124 124),(R Z6813 u68 68)⟩,⟨Z1770,Z3390,(R Z5469 u91 91),Z6966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7045 u74 74) u75 75),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1902,Z3489,(R (R Z5526 u93 93) u100 100)⟩,⟨⟨(R u7 Z342 7),(R Z7272 u75 75),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z2157 u44 44) u46 46),Z3786,(R Z5745 u124 124)⟩,⟨⟨(R Z888 u26 26),Z7609,(R Z888 u26 26),(R Z888 u26 26)⟩,(R u57 Z2509 57),(R Z4206 u100 100),(R (R Z6740 u68 68) u74 74)⟩,⟨(R (R Z1364 u25 25) u28 28),(R (R u57 (R Z2948 u25 25) 57) u61 61),(R (R Z5071 u84 84) u124 124),(R Z6860 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7084 u74 74) u82 82),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1954,Z3595,(R (R Z5589 u96 96) u100 100)⟩,⟨⟨(R Z518 u12 12),Z7378,(R Z518 u12 12),(R Z518 u12 12)⟩,(R u108 (R u76 Z2272 76) 108),Z3837,(R Z5821 u124 124)⟩,⟨⟨Z976,(R Z7716 u52 52),Z976,Z976⟩,Z2629,(R (R Z4506 u100 100) u124 124),(R (R (R Z6762 u52 52) u68 68) u75 75)⟩,⟨(R u1 Z1672 1),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z5176 u84 84) u124 124),(R Z6894 u74 74)⟩⟩,⟨⟨⟨Z285,(R Z7149 u74 74),Z285,Z285⟩,(R u7 Z1986 7),Z3663,(R (R Z5645 u96 96) u124 124)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z7453 u80 80),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R (R Z2347 u105 105) u125 125),Z3875,(R Z5869 u124 124)⟩,⟨Z1105,(R (R Z2744 u54 54) u61 61),Z4654,(R (R (R Z6791 u52 52) u68 68) u80 80)⟩,⟨Z1746,Z3355,Z5307,(R Z6937 u80 80)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z7195 u75 75) u80 80),(R u71 Z321 71),(R u71 Z321 71)⟩,Z2048,Z3737,(R (R Z5685 u100 100) u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R Z7520 u52 52) u82 82),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2428,(R Z3967 u124 124),(R Z6715 u68 68)⟩,⟨Z1189,(R u127 (R u119 Z2868 119) 127),(R Z4973 u93 93),(R Z6821 u68 68)⟩,⟨(R Z1813 u100 100),Z3417,(R Z5477 u91 91),Z6984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7055 u74 74),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1920,Z3501,(R (R Z5540 u93 93) u124 124)⟩,⟨⟨(R u71 Z364 71),(R Z7278 u75 75),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z2187 u74 74) u105 105) u122 122),Z3801,(R Z5766 u124 124)⟩,⟨⟨Z926,Z7615,Z926,Z926⟩,(R u57 Z2522 57),(R (R Z4362 u91 91) u124 124),(R (R Z6745 u68 68) u74 74)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R u57 Z3020 57),(R (R (R Z5125 u84 84) u96 96) u124 124),(R Z6866 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7099 u74 74),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1961,Z3615,(R Z5608 u96 96)⟩,⟨⟨Z620,(R (R Z7400 u80 80) u82 82),Z620,Z620⟩,Z2295,Z3854,(R Z5833 u124 124)⟩,⟨⟨Z1032,(R Z7780 u52 52),Z1032,Z1032⟩,(R u119 Z2646 119),Z4542,(R Z6772 u68 68)⟩,⟨Z1712,Z3319,(R (R Z5190 u84 84) u124 124),(R Z6901 u75 75)⟩⟩,⟨⟨⟨Z294,(R Z7155 u74 74),Z294,Z294⟩,(R u71 Z2016 71),Z3689,(R Z5657 u100 100)⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z7466 u52 52) u80 80),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,(R u126 Z2384 126),Z3879,Z6049⟩,⟨(R u7 Z1135 7),(R u126 Z2806 126),Z4682,(R (R Z6801 u68 68) u82 82)⟩,⟨Z1758,Z3373,(R (R Z5439 u91 91) u96 96),(R Z6946 u82 82)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z7210 u75 75) u82 82),(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z2077 u100 100),Z3757,(R Z5694 u100 100)⟩,⟨⟨Z773,(R Z7546 u82 82),Z773,Z773⟩,(R u127 Z2439 127),Z4094,(R Z6723 u68 68)⟩,⟨Z1200,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z4996 u100 100),(R Z6832 u68 68)⟩,⟨Z1819,Z3425,(R (R Z5486 u91 91) u124 124),Z7002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7063 u74 74),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1928,Z3534,(R Z5560 u93 93)⟩,⟨⟨(R u1 Z398 1),(R Z7295 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,Z2207,Z3823,(R Z5784 u124 124)⟩,⟨⟨Z938,Z7624,Z938,Z938⟩,(R (R Z2586 u52 52) u54 54),(R (R Z4416 u93 93) u124 124),(R (R (R Z6750 u68 68) u75 75) u82 82)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R u57 Z3033 57),(R (R Z5146 u84 84) u124 124),(R Z6875 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7111 u74 74),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1966,Z3619,(R Z5619 u96 96)⟩,⟨⟨(R Z649 u93 93),(R Z7412 u80 80),(R Z649 u93 93),(R Z649 u93 93)⟩,(R (R Z2318 u46 46) u61 61),Z3861,(R Z5845 u124 124)⟩,⟨⟨(R (R Z1075 u81 81) u93 93),Z7809,(R (R Z1075 u81 81) u93 93),(R (R Z1075 u81 81) u93 93)⟩,(R (R Z2714 u84 84) u124 124),Z4578,(R (R Z6780 u68 68) u80 80)⟩,⟨Z1723,Z3328,(R (R Z5245 u96 96) u124 124),Z6919⟩⟩,⟨⟨⟨Z298,(R Z7164 u74 74),Z298,Z298⟩,(R u119 (R u71 Z2022 71) 119),Z3710,(R Z5666 u100 100)⟩,⟨⟨(R u7 Z713 7),(R Z7474 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u126 Z2391 126),(R Z3923 u96 96),Z6405⟩,⟨(R u71 Z1161 71),(R u126 Z2813 126),Z4710,(R Z6809 u68 68)⟩,⟨(R Z1762 u100 100),Z3384,(R (R Z5450 u91 91) u100 100),Z6960⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7240 u75 75),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z2082 u100 100),Z3763,(R (R Z5700 u100 100) u124 124)⟩,⟨⟨(R Z783 u12 12),(R Z7576 u52 52),(R Z783 u12 12),(R Z783 u12 12)⟩,Z2463,(R Z4116 u124 124),(R Z6728 u68 68)⟩,⟨(R (R Z1229 u84 84) u96 96),(R u119 Z2914 119),(R Z5027 u124 124),(R (R Z6837 u52 52) u68 68)⟩,⟨(R (R Z1839 u44 44) u52 52),Z3441,(R (R Z5497 u91 91) u124 124),Z7011⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16616 ok16616)
