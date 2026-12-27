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
private def s40331 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 7453376403172240179226) (lf 57349)) (node (lf 6644097059) (lf 1117015862219309152) (lf 6644097059) (lf 6644097059)) (node (lf 47834058006599) (lf 8412634134196832010298) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913024035) (lf 1044923083607244808) (lf 6913024035) (lf 6913024035))) (node (node (lf 1269899) (lf 3285391) (lf 7674737338654227218470) (lf 1269899)) (node (lf 15906218155) (lf 9150548916650155622428) (lf 15906218155) (lf 15906218155)) (node (lf 130306155323589) (lf 1080976068271767624) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177901) (lf 999876089398591500) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 125353386082344) (lf 999913478834339920) (lf 11879587985)) (node (lf 1507506) (lf 1117015860944044072) (lf 1507506) (lf 1507506)) (node (lf 6107619411) (lf 9150593983432754987092) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 1044957168736649228) (lf 2040055) (lf 2040055))) (node (node (lf 8043618171440365453450) (lf 119856096297032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 8633941017687197483062) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 909820591069544490) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277077) (lf 7453178242589612261398) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335429) (lf 3457357) (lf 7231916398394055458848) (lf 1335429)) (node (lf 1876101) (lf 85766739132444) (lf 1876101) (lf 1876101)) (node (lf 8486466157489704943750) (lf 9150639005135377612858) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241507) (lf 7674611221371986198536) (lf 15638241507) (lf 15638241507))) (node (node (lf 112711552966797) (lf 3449251) (lf 7453367404769078444074) (lf 112711552966797)) (node (lf 1450159) (lf 94562832187432) (lf 1450159) (lf 1450159)) (node (lf 5302214727) (lf 1117010363385823304) (lf 5302214727) (lf 5302214727)) (node (lf 15772475567) (lf 6272613637970259607564) (lf 15772475567) (lf 15772475567))) (node (node (lf 46731190509587) (lf 981879286095626284) (lf 1044946177378304068) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 864785691287486508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531287650685304852) (lf 8855491115348650704982) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16712130745) (lf 747685501624123412) (lf 16712130745) (lf 16712130745))) (node (node (lf 120957017759884) (lf 136348502523976) (lf 120957017759884) (lf 120957017759884)) (node (lf 106115624272048) (lf 8486421108292781178934) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832803997) (lf 828739306377019400) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 7453277321781414592534) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 7674728328156437577760) (lf 1409392645)) (node (lf 1035927981061849222) (lf 7527109337371195686940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 9150503900445091135552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805324288199) (lf 7305766411889671651336) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187975) (lf 100064618266635) (lf 7305766433879904206896) (lf 1187975)) (node (lf 62126769446957) (lf 1026926274868150312) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412361) (lf 1053968763756265544) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057856721) (lf 1044926382410612748) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429905047) (lf 1026920779927552054) (lf 14429905047) (lf 14429905047)) (node (lf 34638576115755) (lf 8412634126500250615852) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967038151) (lf 8634112177562782056544) (lf 14967038151) (lf 14967038151)) (node (lf 3252619) (lf 909820588183601172) (lf 3252619) (lf 3252619))) (node (node (lf 10671579287) (lf 981901276328181844) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 9150548930943806783542) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 909801896485748744) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 8191246163922941165590) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1368199) (lf 3490145) (lf 7453277330577507614758) (lf 1368199)) (node (lf 102815948431523) (lf 1116978477548503068) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 9150593972437638709312) (lf 42336231399437) (lf 42336231399437)) (node (lf 199018786078762) (lf 1044946173351772168) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 2214731789) (lf 954848891969896476) (lf 909831590682116158) (lf 2214731789)) (node (lf 8855301943827497320592) (lf 1080976068271767592) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353743) (lf 9150611993433217990732) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023635) (lf 936849886958714892) (lf 2023635) (lf 2023635))) (node (node (lf 50031738740763) (lf 105562176553024) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 8634103141776224976940) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843413) (lf 909801899371872264) (lf 1843413) (lf 1843413)) (node (lf 3326217) (lf 999906875724562452) (lf 3326217) (lf 3326217))) (node (node (lf 123705863954589) (lf 1117010364661170262) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 9150666024534118629430) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321437) (lf 828747002958528520) (lf 15101321437) (lf 15101321437)) (node (lf 3440955) (lf 6494019610548032061466) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 8191264180520473935898) (lf 548869)) (node (lf 1466531) (lf 1117018059967332363) (lf 1466531) (lf 1466531)) (node (lf 56630687883331) (lf 8412679170193105797178) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789635) (lf 7010510420318724866056) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217707533) (lf 3482023) (lf 8191264187117543702566) (lf 42334217707533)) (node (lf 15906218125) (lf 8486511165991677591580) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 1008922871206674504) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 7305586270103599759372) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1204243) (lf 131950724382760) (lf 7674728344649111994430) (lf 1204243)) (node (lf 65424633159703) (lf 1080992560946429992) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698586323) (lf 8855473099850629562452) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 909809593067159572) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236557) (lf 125353386082376) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 954863182198407222) (lf 1581121) (lf 1581121)) (node (lf 999920078253867162) (lf 127555160940592) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 7674566193072293806102) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3244369) (lf 855785095008075808) (lf 1597575)) (node (lf 30239724216359) (lf 1116978477548240924) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 963875879145504832) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 7305703361494888349704) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 7674737340853250474026) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 1116987273641295912) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 1053962166686400584) (lf 14027448519) (lf 14027448519)) (node (lf 1892527) (lf 7231844329804901122060) (lf 1892527) (lf 1892527))) (node (node (lf 1243039678052057092) (lf 837769595577647158) (lf 1044949476047454278) (lf 1243039678052057092)) (node (lf 9076653868811560468630) (lf 918828887084433452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120960574963908) (lf 8634085152666482901082) (lf 120960574963908) (lf 120960574963908)) (node (lf 1941725) (lf 882793492458504212) (lf 1941725) (lf 1941725))) (node (node (lf 4228128799) (lf 963882479503720524) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 8043735279319965663286) (lf 1597507) (lf 1597507)) (node (lf 53332690034775) (lf 7674476113383164837896) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326241) (lf 891813891356016662) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122437) (lf 3490139) (lf 7674737335355692335136) (lf 1122437)) (node (lf 162730942472200) (lf 9150422815860589019164) (lf 162730942472200) (lf 162730942472200)) (node (lf 129206375243971) (lf 8634031095177303195712) (lf 129206375243971) (lf 129206375243971)) (node (lf 132506789404901) (lf 1044939576281907208) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1302667) (lf 117656804573195) (lf 7674728336952530599984) (lf 1302667)) (node (lf 91882494649641645491191824) (lf 116553870278696) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62127843418185) (lf 1117021358502264904) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085497268139327664) (lf 7453250294686092181516) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1319063) (lf 1080963975187660854) (lf 1319063) (lf 1319063)) (node (lf 1414164371814629402) (lf 8486457131592242069548) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14430036119) (lf 9150666047623862812768) (lf 14430036119) (lf 14430036119)) (node (lf 3326211) (lf 909823886718533652) (lf 3326211) (lf 3326211))) (node (node (lf 14966579351) (lf 1026937272601968724) (lf 14966579351) (lf 14966579351)) (node (lf 42336097181763) (lf 8412724203990356328502) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321375) (lf 5682272789415183171592) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 1044949472826228758) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740061023700435124228) (lf 3424613) (lf 891813892429758502) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 8633995046589074866204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495237412451287052) (lf 8855473088855513284672) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726059) (lf 675616911396077580) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288473609) (lf 981870489734168604) (lf 891820490707484740) (lf 3288473609)) (node (lf 3959873587) (lf 1080980466318344232) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353681) (lf 8855491109851092566092) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 7453340366678639755276) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 1008911878707740736) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 9150620983040286703660) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794139) (lf 909804098395127820) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 999907975236206612) (lf 3260685) (lf 3260685))) (node (node (lf 15100813469) (lf 1053962168901124186) (lf 15100813469) (lf 15100813469)) (node (lf 117111747289221) (lf 918836583665827898) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321377) (lf 7674539163777948139528) (lf 15101321377) (lf 15101321377)) (node (lf 3211583) (lf 7453277323980437848090) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548875) (lf 3408201) (lf 7305658338692754096160) (lf 548875)) (node (lf 15235080355) (lf 1117019160754192486) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 8412724206189379584058) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 7674593206973476683784) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 7305703380186586021930) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 8855464061865049227292) (lf 3288719399) (lf 3288719399)) (node (lf 8707800064226900869260) (lf 1080980466318344264) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175161519) (lf 6272586616372495335436) (lf 16175161519) (lf 16175161519))) (node (node (lf 1812127763) (lf 94567060275244) (lf 7674737351848366751806) (lf 1812127763)) (node (lf 101717107957927) (lf 7822239236948668891180) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134467) (lf 9150666041026793046100) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 765696601867108372) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279038238836817932) (lf 128649974579207) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047604256) (lf 1026920777310076982) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305051) (lf 936859781019861066) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 7231871356900223533078) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3391829) (lf 936849888300892192) (lf 1335443)) (node (lf 56628003266595) (lf 819740898920677404) (lf 56628003266595) (lf 56628003266595)) (node (lf 1477224663142137864) (lf 1035933474257174592) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1612353544697692230) (lf 855785093397463048) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 385041) (lf 3416479) (lf 1044946175633473578) (lf 385041)) (node (lf 26941189365801) (lf 1053942375476805672) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972619) (lf 1035951066443415624) (lf 14966972619) (lf 14966972619)) (node (lf 24696987696) (lf 8191075021639542636556) (lf 24696987696) (lf 24696987696))) (node (node (lf 47832447049751) (lf 918834388870463542) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 1008900880974020652) (lf 12953526455) (lf 12953526455)) (node (lf 52232641372183) (lf 9150621008329054142554) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577716415) (lf 999887084514967572) (lf 16577716415) (lf 16577716415))) (node (node (lf 6375596059) (lf 1008918476045942860) (lf 6375596059) (lf 6375596059)) (node (lf 97322144410151951708749891) (lf 8855392018564662329398) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 52232909938767) (lf 693629111150739464) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260711) (lf 7453340372176197894166) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1613957) (lf 3244383) (lf 8191264183819008819232) (lf 1613957)) (node (lf 58827831877675) (lf 918820090991411228) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 8412679173491640680512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621465828) (lf 8191237149027105013768) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1433735) (lf 136348502523915) (lf 7674737344151785357360) (lf 1433735)) (node (lf 132504104607919) (lf 125351037042728) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843385361) (lf 9150539935839179931724) (lf 62127843385361) (lf 62127843385361)) (node (lf 974947) (lf 7453277316283856453644) (lf 974947) (lf 974947))) (node (node (lf 12416458889) (lf 864793392365174842) (lf 12416458889) (lf 12416458889)) (node (lf 105015911276699) (lf 8412679162496524402732) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798001593970114710) (lf 9150666049822886068324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 108863999754260) (lf 3514795) (lf 3514795))) (node (node (lf 53328528793629) (lf 981902375839809622) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042021443) (lf 8634103147273783115830) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070927) (lf 7231799291609604079624) (lf 14967070927) (lf 14967070927)) (node (lf 3244337) (lf 7010483408616565243930) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205152083120300038) (lf 3408231) (lf 127555698212902) (lf 9740205152083120300038)) (node (lf 1417261) (lf 8486457122796149047324) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 9150666030031676768320) (lf 130306155323595) (lf 130306155323595)) (node (lf 129207851638955) (lf 765688905285664780) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 1035913685262712860) (lf 127556503666756) (lf 5436219409)) (node (lf 1466531) (lf 1117010363385823272) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906966672) (lf 8634040113371674230868) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958549) (lf 1044942875085275148) (lf 958549) (lf 958549))) (node (node (lf 102814874558611) (lf 112159246352456) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 837769591081353270) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558297154224275482) (lf 999883787524096026) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211535) (lf 127556905418772) (lf 3211535) (lf 3211535))) (node (node (lf 12953329809) (lf 1117012563684425818) (lf 12953329809) (lf 12953329809)) (node (lf 1026932878448541828) (lf 1008908577555415098) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890896033) (lf 6493974564656153624584) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408193) (lf 936849887898239002) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 7305676353091263610912) (lf 77978150488493595035746308)) (node (lf 15369347235) (lf 1117021359509012586) (lf 15369347235) (lf 15369347235)) (node (lf 963883583311200390) (lf 9150611983537613340730) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1603345245797105732) (lf 828755799051681800) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 95118293082253) (lf 3252619) (lf 936849888971980842) (lf 95118293082253)) (node (lf 4228243495) (lf 9150620974244193681436) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 1026938369496236104) (lf 1695823) (lf 1695823)) (node (lf 1974479) (lf 7305604284502109274124) (lf 1974479) (lf 1974479))) (node (node (lf 14161207443) (lf 954857688062918700) (lf 7674737355146901635140) (lf 14161207443)) (node (lf 105015642841239) (lf 9150404810258172526636) (lf 105015642841239) (lf 105015642841239)) (node (lf 8043744303020015894674) (lf 9150593984532266614870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161204) (lf 891797393312530452) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 87971467575436) (lf 131948912115719) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115691389089) (lf 1116992771199664182) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305045) (lf 5682227753418909384712) (lf 15101305045) (lf 15101305045)) (node (lf 3326235) (lf 7453250300183650320406) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3359063) (lf 7453340377673756033056) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 8855256896282189807644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 7822338327135587500096) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108608643271) (lf 936849886690279432) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647199) (lf 3539325) (lf 909828291610361904) (lf 647199)) (node (lf 62126769446959) (lf 1026922976333217832) (lf 62126769446959) (lf 62126769446959)) (node (lf 1827023) (lf 1035953265466703944) (lf 1827023) (lf 1827023)) (node (lf 16175177961) (lf 7231871351402665394188) (lf 16175177961) (lf 16175177961))) (node (node (lf 84023517546408279781031942) (lf 981884783385329718) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711688377) (lf 1080958476085690412) (lf 16711688377) (lf 16711688377)) (node (lf 12618104419007622332438) (lf 8486529217773582450784) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3187075) (lf 909818389160312852) (lf 3187075) (lf 3187075))) (node (node (lf 10805829787) (lf 1080976070084001868) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 8412679167994082541622) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 101164196724744) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162411) (lf 8191237156723686408214) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3375457) (lf 7453250308979743342630) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1026906483658915868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 8634058116775067467840) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355549880550) (lf 8191246156226359771144) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1695919) (lf 837755301926486044) (lf 8191264192615101841456) (lf 1695919)) (node (lf 132504104607889) (lf 136347495497768) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298487312) (lf 9150566957436944203852) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 811059) (lf 855785093665898508) (lf 811059) (lf 811059))) (node (node (lf 101165808402568) (lf 1008908580441292858) (lf 101165808402568) (lf 101165808402568)) (node (lf 104466155454618) (lf 9150566939844758159404) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711950551) (lf 9150666053121420951658) (lf 16711950551) (lf 16711950551)) (node (lf 3211529) (lf 909831583300042772) (lf 3211529) (lf 3211529))) (node (node (lf 10625756950164884652048) (lf 1035945571368353878) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042086981) (lf 8855473083357955145782) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 8191029983444245594120) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424567) (lf 7674566195271317061658) (lf 3424567) (lf 3424567)))) (node (node (node (lf 221195) (lf 3359083) (lf 7674728331454972461094) (lf 221195)) (node (lf 164929764409356) (lf 8265105201110486532124) (lf 164929764409356) (lf 164929764409356)) (node (lf 112713566560397) (lf 1008918473160097864) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726093) (lf 882782497342128140) (lf 15906726093) (lf 15906726093))) (node (node (lf 14026940557) (lf 9060286504) (lf 127556637884486) (lf 14026940557)) (node (lf 12282388627) (lf 1117012562409111592) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 8634058127770183745620) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7674755338759085572108) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868947) (lf 117653516124167) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575599) (lf 9150422830154240180278) (lf 12953575599) (lf 12953575599)) (node (lf 122610379350219) (lf 792724801734443046) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 5903651740395191353366) (lf 3326223) (lf 3326223))) (node (node (lf 8265006124671624773776) (lf 1053965467167572064) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 1080966172667084858) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 7305631303900850290696) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 7305793443383040573466) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 7674737332057157451802) (lf 90117)) (node (lf 6644129827) (lf 1035953267949748324) (lf 6644129827) (lf 6644129827)) (node (lf 56630687899719) (lf 8855355991966666555450) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181459523) (lf 6272640657369000624136) (lf 7181459523) (lf 7181459523))) (node (node (lf 1400971) (lf 3408241) (lf 8191246172719034187814) (lf 1400971)) (node (lf 11879686285) (lf 8634058096983858167836) (lf 11879686285) (lf 11879686285)) (node (lf 114912724033677) (lf 1117004865827602504) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 127552744226828) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 125353654517800) (lf 127557308973136) (lf 14027071633)) (node (lf 1499191) (lf 1080989262411497512) (lf 1499191) (lf 1499191)) (node (lf 5839151171) (lf 8855464092651374805076) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 693636807732150292) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539877081226) (lf 123154362794056) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 8855301946572114755638) (lf 12819325087) (lf 12819325087)) (node (lf 122610245001371) (lf 101166881873968) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 7231844335302459260950) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597573) (lf 3490125) (lf 7305703374689027883040) (lf 1597573)) (node (lf 125355869618308) (lf 1026906483658653724) (lf 125355869618308) (lf 125355869618308)) (node (lf 44535120453701) (lf 9150666026733141884986) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789637) (lf 828759097586614280) (lf 15369789637) (lf 15369789637))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 7674728333653995716650) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 954857684640038952) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 1008926169741606984) (lf 6375989323) (lf 6375989323)) (node (lf 1925327) (lf 6493974566855176880140) (lf 1925327) (lf 1925327))) (node (node (lf 46731190509573) (lf 1008900883859898412) (lf 8191291225207982391364) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 7822284272944942678060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531287650685190164) (lf 9150639020528540401750) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712016057) (lf 765699900402040852) (lf 16712016057) (lf 16712016057))) (node (node (lf 1302559) (lf 136348770959432) (lf 1302559) (lf 1302559)) (node (lf 106115624272032) (lf 8633995060882726027318) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832738461) (lf 7231754255613330292744) (lf 14832738461) (lf 14832738461)) (node (lf 3244321) (lf 7674638250666331865110) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 8191237162221244547104) (lf 4630618117)) (node (lf 1035927981531652230) (lf 8264979100320919928860) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813212455107) (lf 7896161332227578953792) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108608413863) (lf 7453340364479616499720) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302673) (lf 105562176487435) (lf 7453340386469849055280) (lf 1302673)) (node (lf 62126769446953) (lf 1080969471201902632) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434569) (lf 1080990361923141704) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856689) (lf 828755799320117260) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7896026205551422750854) (lf 1035927979182309430) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576050203) (lf 8633995055385167888428) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577716439) (lf 9150621011627589025888) (lf 16577716439) (lf 16577716439)) (node (lf 3260675) (lf 101166881308692) (lf 3260675) (lf 3260675))) (node (node (lf 12819095707) (lf 1008922873824018516) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 8412697182392592056374) (lf 15235375299) (lf 15235375299)) (node (lf 15101321431) (lf 936823494652624904) (lf 15101321431) (lf 15101321431)) (node (lf 3375405) (lf 1044943975268007958) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1630343) (lf 3514795) (lf 1044931881713664038) (lf 1630343)) (node (lf 129205167038635) (lf 7822338307344378200092) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 8486529200181396406336) (lf 44535388872717) (lf 44535388872717)) (node (lf 199018785882154) (lf 8191291192222633558024) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 3288473613) (lf 954848892238331932) (lf 936853188446388286) (lf 3288473613)) (node (lf 1080969475564880016) (lf 1117004865827602472) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 132506252353741) (lf 8634112166567665778764) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023603) (lf 999900281742016524) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707987) (lf 105557948629003) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244527) (lf 8855464070661142249516) (lf 35738356244527) (lf 35738356244527)) (node (lf 2040021) (lf 76973665845260) (lf 2040021) (lf 2040021)) (node (lf 3178765) (lf 127556502716436) (lf 3178765) (lf 3178765))) (node (node (lf 12953329823) (lf 1008926172358901850) (lf 12953329823) (lf 12953329823)) (node (lf 125907840311491) (lf 864793387868880954) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212113) (lf 7231817306008113594376) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473723) (lf 828755800259641370) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 1044946174559731738) (lf 548871)) (node (lf 1859747) (lf 1117018061242564708) (lf 1859747) (lf 1859747)) (node (lf 98530627489893313900199942) (lf 9150548933142830039098) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789603) (lf 7231871349203642138632) (lf 15369789603) (lf 15369789603))) (node (node (lf 42334217674757) (lf 3506545) (lf 1044946175365038118) (lf 42334217674757)) (node (lf 1062946280693907596) (lf 8634085118581622439964) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 1026937269984591944) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175161575) (lf 7453160222693544607756) (lf 16175161575) (lf 16175161575))) (node (node (lf 1543675923) (lf 136348502523944) (lf 8191237178713918963774) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 1117021358502264872) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916739) (lf 9150621005030519259220) (lf 14295916739) (lf 14295916739)) (node (lf 2023639) (lf 936831191234035732) (lf 2023639) (lf 2023639))) (node (node (lf 15944730714125) (lf 125351037042699) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 963870381587365942) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253801626) (lf 111063023394890) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 1044923084546768918) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3260753) (lf 882806692772347936) (lf 1204363)) (node (lf 56628003282983) (lf 774704902646890524) (lf 56628003282983) (lf 56628003282983)) (node (lf 1477224663142154308) (lf 981890277923422272) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15906676933) (lf 7453277314084833198088) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 1044943976610185258) (lf 7527046286980775231620)) (node (lf 1433767) (lf 100060390408232) (lf 1433767) (lf 1433767)) (node (lf 14966989007) (lf 1080983764853276744) (lf 14966989007) (lf 14966989007)) (node (lf 1080992568866095278) (lf 7305631306099873546252) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1243039678521843716) (lf 864791193341919286) (lf 1044957172628963398) (lf 1243039678521843716)) (node (lf 12953526455) (lf 954857684640268332) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 9150593986731289870426) (lf 1761367) (lf 1761367)) (node (lf 1933532) (lf 891800691847462932) (lf 1933532) (lf 1933532))) (node (node (lf 6375612447) (lf 963882479772155980) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 8412670160794827784246) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034767) (lf 8190984947447971807240) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 909828289865531414) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 8191246169420499304480) (lf 13221568645)) (node (lf 1400875) (lf 864776895194464284) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 8855392024062220468288) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835916005) (lf 7305793433487435923464) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433739) (lf 123154362793995) (lf 8191237171017337569328) (lf 1433739)) (node (lf 91882494649641645491159056) (lf 117653516124200) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62128917192781) (lf 1117024657037197384) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 828759097855049740) (lf 974965) (lf 974965))) (node (node (lf 12416376969) (lf 1080963975456096310) (lf 12416376969) (lf 12416376969)) (node (lf 1414164371814563866) (lf 8634031084182186917932) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 118211661586583) (lf 9150621013826612281444) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 936845484885409812) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 1053958870366240852) (lf 14966841503) (lf 14966841503)) (node (lf 46734143692867) (lf 8634085132875273601078) (lf 46734143692867) (lf 46734143692867)) (node (lf 122610245099727) (lf 5903633718300100444168) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522861) (lf 6125039693076896153626) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205138888510980100) (lf 3457381) (lf 909828290939273254) (lf 9740205138888510980100)) (node (lf 8633913991695816810634) (lf 9150503880653881835548) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495239061920055308) (lf 9150620994035402981440) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15772442827) (lf 693631310173995020) (lf 15772442827) (lf 15772442827))) (node (node (lf 5435957257) (lf 1008892087498440732) (lf 909834889216999492) (lf 5435957257)) (node (lf 3691405347) (lf 1117009263874179112) (lf 3691405347) (lf 3691405347)) (node (lf 1080987069898670284) (lf 9150639015030982262860) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 135255098540210) (lf 8191210129628363997196) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 85232590957989897410068490) (lf 1116998268757737479) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 8855491092258906521644) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909905995) (lf 936825696159399948) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293453) (lf 127556636950548) (lf 3293453) (lf 3293453))) (node (node (lf 106113677893777) (lf 1080983766396960858) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 954865381221662778) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025113761) (lf 1044919785072312328) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309887) (lf 1044931880908357658) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286739) (lf 3457353) (lf 7453232291282698944544) (lf 286739)) (node (lf 12013887651) (lf 1080992560946429959) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 8634085135074296856634) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772442819) (lf 8191102041038283653128) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017446539126980612) (lf 3473779) (lf 7453277332776530870314) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 9150611967044938924060) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132620) (lf 1117009263874179144) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974503) (lf 828747003226963980) (lf 1974503) (lf 1974503))) (node (node (lf 5570256915) (lf 94567328710700) (lf 1044943977952362558) (lf 5570256915)) (node (lf 105015777091751) (lf 8412535047308448284716) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 8265123247394833252438) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 101165404733460) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223397517) (lf 128651921014856) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187619047604256) (lf 1035927976699035702) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853205) (lf 127556905771082) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 7305658333195195957270) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3424597) (lf 127555698163744) (lf 1597587)) (node (lf 56628540137507) (lf 8264961085922410414108) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663051) (lf 1053947873035092032) (lf 1663051) (lf 1663051)) (node (lf 1612353544697692198) (lf 882806691161735176) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 647185) (lf 3441021) (lf 855785096081817648) (lf 647185)) (node (lf 35737416622125) (lf 1080963973643681832) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695947) (lf 1053965465221333064) (lf 1695947) (lf 1695947)) (node (lf 202317723467824) (lf 1044923083875680268) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10256632915856606773254) (lf 954863185889493046) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 1026915279751938092) (lf 136902151184567) (lf 136902151184567)) (node (lf 65427317907479) (lf 8855491117547673960538) (lf 65427317907479) (lf 65427317907479)) (node (lf 1827007) (lf 101166210138132) (lf 1827007) (lf 1827007))) (node (node (lf 4228112407) (lf 1026932874287022156) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 9150539923744552026166) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 720650709317615624) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 7305793441184017317910) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3277151) (lf 1044946174962384928) (lf 1105927)) (node (lf 58827831894059) (lf 954848888547246108) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634004080183119200394) (lf 8855401031261475225664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621465828) (lf 1044942874816839688) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695879) (lf 85770966990876) (lf 8191246178216592326704) (lf 1695879)) (node (lf 106114751766673) (lf 126450682888232) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192721) (lf 8265105227498765598796) (lf 62128917192721) (lf 62128917192721)) (node (lf 974931) (lf 7674638245168773726220) (lf 974931) (lf 974931))) (node (node (lf 1319049) (lf 102263641669690) (lf 1319049) (lf 1319049)) (node (lf 105015911211163) (lf 9150548925446248644652) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101255893) (lf 8855491124144743727206) (lf 15101255893) (lf 15101255893)) (node (lf 3547567) (lf 111063023042580) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777233) (lf 1008923973335646294) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412161093) (lf 8855464076158700388406) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 7305586267904576503816) (lf 14967038111) (lf 14967038111)) (node (lf 3309873) (lf 7231844337501482516506) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79174032212100) (lf 3424615) (lf 7453340380972290916390) (lf 79174032212100)) (node (lf 26941055131661) (lf 8634031075386093895708) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 954875276826345544) (lf 114912724082829) (lf 114912724082829)) (node (lf 1062978719843958954) (lf 792710503452540940) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 9731940489) (lf 1053928084040663068) (lf 909835988728627270) (lf 9731940489)) (node (lf 1466515) (lf 1026940568519524392) (lf 1466515) (lf 1466515)) (node (lf 1080987069898670224) (lf 8855401042256591503444) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023543) (lf 7674737324360576057356) (lf 2023543) (lf 2023543))) (node (node (lf 120407060603027) (lf 112159514787912) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575611) (lf 7896044233139708969014) (lf 12953575611) (lf 12953575611)) (node (lf 1558297154224209946) (lf 792721503199559712) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244303) (lf 999913472794427412) (lf 3244303) (lf 3244303))) (node (node (lf 15100813457) (lf 1026943869403299936) (lf 15100813457) (lf 15100813457)) (node (lf 1026937276495052932) (lf 1026922976333332538) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15101206689) (lf 828750301493461000) (lf 15101206689) (lf 15101206689)) (node (lf 3440961) (lf 999900282681540634) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 7453250305681208459296) (lf 1106053)) (node (lf 1876131) (lf 1117021359777448042) (lf 1876131) (lf 1876131)) (node (lf 1035941177349128326) (lf 8855473085556978401338) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 195720855199842) (lf 7231889363602151653384) (lf 195720855199842) (lf 195720855199842))) (node (node (lf 112710479126669) (lf 3375481) (lf 999900283755282474) (lf 112710479126669)) (node (lf 11879702699) (lf 8855491083462813499420) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 1035945568885194824) (lf 5436465227) (lf 5436465227)) (node (lf 1974447) (lf 7453178237092054122508) (lf 1974447) (lf 1974447))) (node (node (lf 12013756563) (lf 954857688331354156) (lf 8191246189211708604484) (lf 12013756563)) (node (lf 105015642742935) (lf 837764093523214380) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 8855464093750886432854) (lf 1744981) (lf 1744981)) (node (lf 206716307161204) (lf 909811792090447892) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 120957017759898) (lf 131950455947336) (lf 120957017759898) (lf 120957017759898)) (node (lf 106115691323553) (lf 7896125297933001785398) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305037) (lf 5903588682303826657288) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 828759098526138390) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3408215) (lf 1044939577892519968) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 9150404801462079504412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 7896125303430559924288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577798375) (lf 999900281473581064) (lf 16577798375) (lf 16577798375))) (node (node (lf 647215) (lf 3383707) (lf 936849889374634032) (lf 647215)) (node (lf 35737416605737) (lf 1080966172666970152) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 1053967664244621384) (lf 1712209) (lf 1712209)) (node (lf 16175145169) (lf 7305658327697637818380) (lf 16175145169) (lf 16175145169))) (node (node (lf 12282159251) (lf 981884783653765174) (lf 12282159251) (lf 12282159251)) (node (lf 2039993) (lf 1116987273641525292) (lf 2039993) (lf 2039993)) (node (lf 14967038163) (lf 8634103170363527299168) (lf 14967038163) (lf 14967038163)) (node (lf 3195139) (lf 936839987327189012) (lf 3195139) (lf 3195139))) (node (node (lf 10805829783) (lf 1117004866834595916) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 8486466144289054965814) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195735) (lf 855758700151996424) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195179) (lf 1044942875756363798) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3408225) (lf 1044928583178731558) (lf 581639)) (node (lf 90068884532267570048622602) (lf 1035913683047874588) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 9150566950839874437184) (lf 1679437) (lf 1679437)) (node (lf 136355549880548) (lf 1044943974328483848) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 7600842271574581133446) (lf 85770967253020) (lf 1044946176036126768) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 954875276826345512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553901350691461298454544) (lf 8412724216084984234060) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 882806691430170636) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 1026922978950807610) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 8412724198492798189612) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843415) (lf 74774642589704) (lf 1843415) (lf 1843415)) (node (lf 3227913) (lf 891820483057057812) (lf 3227913) (lf 3227913))) (node (node (lf 87046201075363972919820304) (lf 1053959969877868630) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734412128261) (lf 9150620988537844842550) (lf 46734412128261) (lf 46734412128261)) (node (lf 193520556818512) (lf 1044917586049024008) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522871) (lf 1044923084815204378) (lf 3522871) (lf 3522871)))) (node (node (node (lf 352267) (lf 3391851) (lf 8191237165519779430438) (lf 352267)) (node (lf 164929965760524) (lf 8412679153700431380508) (lf 164929965760524) (lf 164929965760524)) (node (lf 121509793849485) (lf 1026932871938015304) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726061) (lf 891789696731086860) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715081) (lf 116557292929064) (lf 936859785516154954) (lf 10805715081)) (node (lf 12550824099) (lf 1026943867054456872) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 9150566961834990714964) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 8191264172823892541452) (lf 7986798679) (lf 7986798679))) (node (node (lf 6862900449933387776138) (lf 117656804573256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575583) (lf 864791188845625398) (lf 12953575583) (lf 12953575583)) (node (lf 122610379350171) (lf 101166210785318) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178773) (lf 828747003898052630) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 1053965467436007520) (lf 1335331) (lf 1335331)) (node (lf 43435608825923) (lf 1116994970222919738) (lf 43435608825923) (lf 43435608825923)) (node (lf 7181475939) (lf 7453205256490795139080) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 7453367395972985421850) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 8191246166121964421146) (lf 155653)) (node (lf 1368227) (lf 1080989263955099748) (lf 1368227) (lf 1368227)) (node (lf 47834057990211) (lf 9150503897146556252218) (lf 47834057990211) (lf 47834057990211)) (node (lf 15504023779) (lf 6494001586253917896712) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 3441009) (lf 1044943976341749798) (lf 1663115)) (node (lf 15906250925) (lf 9150566931048665137180) (lf 15906250925) (lf 15906250925)) (node (lf 121510062301325) (lf 963886874261880904) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676909) (lf 5682272791614206427148) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 126452897726504) (lf 7305793463174249873470) (lf 14027202705)) (node (lf 30239992635415) (lf 1117018059967332392) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107586627) (lf 9150611997831264501844) (lf 6107586627) (lf 6107586627)) (node (lf 16712130775) (lf 882787994900283412) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 123154631229512) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 9150449851752004452406) (lf 12819292319) (lf 12819292319)) (node (lf 120410684874907) (lf 855780694075883568) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 7305631311597431685142) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3178833) (lf 7453277327278972731424) (lf 1204359)) (node (lf 25841275035683) (lf 1053928081825529884) (lf 25841275035683) (lf 25841275035683)) (node (lf 40136939708425) (lf 918839882200711232) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307766132933) (lf 7010555456314998652936) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 1044942877098541098) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 1026915279751708712) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 1026940568519524424) (lf 6375989319) (lf 6375989319)) (node (lf 1925295) (lf 828750301761896460) (lf 1925295) (lf 1925295))) (node (node (lf 1243008891726479364) (lf 1080958477897957420) (lf 1044949475913236548) (lf 1243008891726479364)) (node (lf 9076626847213796245654) (lf 8412580083304722071596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916741) (lf 9150666042126304673878) (lf 14295916741) (lf 14295916741)) (node (lf 136905708339384) (lf 101165807435796) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 2214846491) (lf 954875280248963148) (lf 2214846491) (lf 2214846491)) (node (lf 106115624206496) (lf 9150503894947532996662) (lf 106115624206496) (lf 106115624206496)) (node (lf 8265136760400524181660) (lf 7305541231908302716936) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277089) (lf 1044931880639922198) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 1044942876427452448) (lf 4630683653)) (node (lf 26940786663433) (lf 8412553052910864777244) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 8043735284817523802176) (lf 120410416455883) (lf 120410416455883)) (node (lf 15504007367) (lf 7674701293364533772296) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433745) (lf 9060286475) (lf 7305793455477668479024) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 1116998268757737512) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62128917192783) (lf 1117019159478976584) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057660081) (lf 7231889365801174908940) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805764233) (lf 1053942377423388726) (lf 10805764233) (lf 10805764233)) (node (lf 32439015923739) (lf 9150503889449974857772) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967038103) (lf 8855491120846208843872) (lf 14967038103) (lf 14967038103)) (node (lf 3293443) (lf 882802288551657492) (lf 3293443) (lf 3293443))) (node (node (lf 14966579355) (lf 1008922874092453972) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 8634058111277509328950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162911) (lf 999873890375335944) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391789) (lf 7674755344256643710998) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3375461) (lf 855785095410728998) (lf 1122313)) (node (lf 129205167022243) (lf 7896125283639350624284) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104516) (lf 8855464081656258527296) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630361895557480490) (lf 1044949471886704648) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957261) (lf 963856091224653852) (lf 999903583229689918) (lf 5435957261)) (node (lf 1080969475564863632) (lf 1008922871206674472) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085556881) (lf 8855473095452583051340) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 127555697999884) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 918839886160166976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 9150611975841031946284) (lf 35738356211759) (lf 35738356211759)) (node (lf 2040033) (lf 765688910319009804) (lf 2040033) (lf 2040033)) (node (lf 3195149) (lf 909835981346619412) (lf 3195149) (lf 3195149))) (node (node (lf 10805813393) (lf 1008926172627337306) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182403) (lf 8412580091001303466042) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212065) (lf 7305604282303086018568) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506491) (lf 7453250302382673575962) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 828753601639006240) (lf 155659)) (node (lf 11476983971) (lf 1080990363466727526) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 8412697184591615311930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772475619) (lf 7305658325498614562824) (lf 15772475619) (lf 15772475619))) (node (node (lf 42334217805837) (lf 3359091) (lf 1044949473899970598) (lf 42334217805837)) (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1035944469373550664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974507) (lf 7674521151578461880332) (lf 1974507) (lf 1974507))) (node (node (lf 1812111379) (lf 136348770959400) (lf 1044942878440718398) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1117024657037197352) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916691) (lf 8855491114249139077204) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 999881586956746772) (lf 2023607) (lf 2023607))) (node (node (lf 18143888187405) (lf 125353654517832) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 981884780365283382) (lf 175926223028272) (lf 175926223028272)) (node (lf 990912328639266970) (lf 114361558278224) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 6494001593950499291158) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3342673) (lf 891813892027105312) (lf 1335435)) (node (lf 56628540153895) (lf 8633850931400998748188) (lf 56628540153895) (lf 56628540153895)) (node (lf 1477220814650114056) (lf 1008911876090298432) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1062977070778040516) (lf 7674638242969750470664) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 139275) (lf 3375485) (lf 7674755355251759988778) (lf 139275)) (node (lf 1564847) (lf 954863182198259752) (lf 1564847) (lf 1564847)) (node (lf 1712335) (lf 1117012562409111624) (lf 1712335) (lf 1712335)) (node (lf 1974385) (lf 7453205258689818394636) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 100064618414134) (lf 8191291228506517274698) (lf 1237015)) (node (lf 1515703) (lf 963864884029227052) (lf 1515703) (lf 1515703)) (node (lf 52232641470487) (lf 8486529214475047567450) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023647) (lf 909815090625380372) (lf 2023647) (lf 2023647))) (node (node (lf 2080595991) (lf 981896878281670732) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 8486457137089800208438) (lf 5033730115) (lf 5033730115)) (node (lf 53332690001999) (lf 1044912088490803208) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211559) (lf 936849887629803542) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3162463) (lf 1044943975939096608) (lf 1155205)) (node (lf 32438747504683) (lf 8412580074508629049372) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416439491) (lf 9150539929242110165056) (lf 120410416439491) (lf 120410416439491)) (node (lf 136905372803303) (lf 7453367386077380771848) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1695883) (lf 126452897726475) (lf 1044942877501194288) (lf 1695883)) (node (lf 106114751783085) (lf 119852807815208) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 8265096220299510841420) (lf 62128917192777) (lf 62128917192777)) (node (lf 958563) (lf 7231916387398939181068) (lf 958563) (lf 958563))) (node (node (lf 1237129) (lf 1116992772206690358) (lf 1237129) (lf 1237129)) (node (lf 1414162721943142426) (lf 8855392013067104190508) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135804653068487) (lf 8855491123045232099428) (lf 135804653068487) (lf 135804653068487)) (node (lf 3449251) (lf 127555160375316) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 1080980467862077524) (lf 1318945) (lf 1318945)) (node (lf 55530236715075) (lf 9150593966940080570422) (lf 55530236715075) (lf 55530236715075)) (node (lf 14967070935) (lf 6124994647185017716744) (lf 14967070935) (lf 14967070935)) (node (lf 3178801) (lf 6272613645666841002010) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605864921497911300) (lf 3506533) (lf 936849888703545382) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 7896161312436369653788) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082885) (lf 8855491103254022799424) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772442795) (lf 720652908340871180) (lf 15772442795) (lf 15772442795))) (node (node (lf 3288604689) (lf 1008892087766876188) (lf 936856486981271620) (lf 3288604689)) (node (lf 1499315) (lf 1026938369496236072) (lf 1499315) (lf 1499315)) (node (lf 1008921229322190992) (lf 9150666036628746534988) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 991349) (lf 7305793435686459179020) (lf 991349) (lf 991349))) (node (node (lf 102815008792731) (lf 1116998269764829248) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893667069982) (lf 9150638997438796218412) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52232909840411) (lf 765696606900404250) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 936859778536783892) (lf 3326221) (lf 3326221))) (node (node (lf 123705863938193) (lf 1080983766665396314) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276964839618) (lf 963872580610621498) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15101305041) (lf 6125039683181291503624) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 855785094605422618) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3490121) (lf 7674593220167616217120) (lf 548883)) (node (lf 15235113123) (lf 1080992562489983082) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 9150593969139103825978) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772442787) (lf 1044926382142177288) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000834017453136398098442) (lf 3506547) (lf 891813892698193962) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 8634112140179386712092) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 981902372551442504) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175128783) (lf 7010456379322219577356) (lf 16175128783) (lf 16175128783))) (node (node (lf 10403111059) (lf 918828891043889196) (lf 7674755366246876266558) (lf 10403111059)) (node (lf 105015777091735) (lf 8633895976193365557292) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569923) (lf 9150566962934502342742) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 855768595756695572) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 128649974579211) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926222913568) (lf 1053942375476953142) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832853197) (lf 630578715964833800) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 7453232285785140805654) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3473749) (lf 7231979448788838760480) (lf 1597603)) (node (lf 56628540203047) (lf 8412535038512355262492) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 1080969471201968192) (lf 58829979623499) (lf 58829979623499)) (node (lf 13208400238163494748198) (lf 891813890416492552) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 253963) (lf 3473789) (lf 882806693846089776) (lf 253963)) (node (lf 35737416622121) (lf 1116992771199516712) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972615) (lf 1080987063388209224) (lf 14966972615) (lf 14966972615)) (node (lf 202317723467824) (lf 6494001588452941152268) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10256777031044682629126) (lf 963870384875814966) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622839) (lf 1035922479140896812) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 9150639022727563657306) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510599358) (lf 882796790993436692) (lf 16510599358) (lf 16510599358))) (node (node (lf 6375596055) (lf 1053954472319729740) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 8043744286519220420662) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 747672307484491784) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408169) (lf 7453367393773962166294) (lf 3408169) (lf 3408169)))) (node (node (node (lf 73735) (lf 3318163) (lf 1044949473497317408) (lf 73735)) (node (lf 58827831861283) (lf 981870486714122268) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478226456714) (lf 9150548936441364922432) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131957033582820) (lf 7453376393276635529224) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1433759) (lf 774704907143184412) (lf 1044943977012838448) (lf 1433759)) (node (lf 132504104607917) (lf 128649974579240) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553310987325458780586000) (lf 9150548943038434689100) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 8191147079233580695564) (lf 974899) (lf 974899))) (node (node (lf 1515681) (lf 102263910105146) (lf 1515681) (lf 1515681)) (node (lf 102816351084699) (lf 8412697176895033917484) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711868629) (lf 9150639029324633423974) (lf 16711868629) (lf 16711868629)) (node (lf 3383707) (lf 114361557975060) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293661) (lf 1008923973604081750) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 9150611981338590085174) (lf 55530505183301) (lf 55530505183301)) (node (lf 8265145767599913156766) (lf 7453160220494521352200) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359031) (lf 7305631313796454940698) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138699) (lf 3457383) (lf 7305793449980110340134) (lf 1138699)) (node (lf 164929965760554) (lf 8855392004271011168284) (lf 164929965760554) (lf 164929965760554)) (node (lf 121509793849541) (lf 963882476215304264) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177963) (lf 101164465160204) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805715085) (lf 1116978478555529244) (lf 936857586492899398) (lf 10805715085)) (node (lf 12550856883) (lf 1035947767908483112) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069898653840) (lf 9150548947436481200212) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147495) (lf 8191246158425383026700) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073885339) (lf 116557292929096) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691372703) (lf 8264979114614571089974) (lf 106115691372703) (lf 106115691372703)) (node (lf 1558295504352788506) (lf 891800695001890848) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260687) (lf 127557308121108) (lf 3260687) (lf 3260687))) (node (node (lf 15101075617) (lf 1026943869671735392) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172895966150788) (lf 1035930175722291258) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714698912) (lf 7010483398720960593928) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473729) (lf 127555698114586) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 1044928582776078368) (lf 1138821)) (node (lf 1417349) (lf 1117024658043895920) (lf 1417349) (lf 1417349)) (node (lf 1035945575395639430) (lf 9150620990736868098106) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 195720855199812) (lf 7305676339897124077576) (lf 195720855199812) (lf 195720855199812))) (node (node (lf 112711552868493) (lf 3408249) (lf 127555698245674) (lf 112711552868493)) (node (lf 11879702695) (lf 9150638988642703196188) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 1053959967663112264) (lf 5436465223) (lf 5436465223)) (node (lf 1925351) (lf 7674539165976971395084) (lf 1925351) (lf 1925351))) (node (node (lf 14161240211) (lf 963864887586111532) (lf 1044943978355015748) (lf 14161240211)) (node (lf 135802505322647) (lf 8412553061706957799468) (lf 135802505322647) (lf 135802505322647)) (node (lf 46734814781461) (lf 9150611998930776129622) (lf 46734814781461) (lf 46734814781461)) (node (lf 25233924212) (lf 936833390257324052) (lf 25233924212) (lf 25233924212))) (node (node (lf 990879889489084556) (lf 131948912115723) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115288670369) (lf 8043699250522946633782) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304989) (lf 6124949611188743929864) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 7231916392896497319958) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 7305793446681575456800) (lf 1409359877)) (node (lf 819750800901554310) (lf 7084387479601361141788) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 8412634137495366893632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 127555697967112) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723245044590002182) (lf 85770966892555) (lf 999900284157935664) (lf 81605370723245044590002182)) (node (lf 62125695672361) (lf 1116994970222805032) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523156041) (lf 1080989262411497544) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175145137) (lf 7453232280287582666764) (lf 16175145137) (lf 16175145137))) (node (node (lf 14429642899) (lf 1008906381149601846) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 7822338316140471222316) (lf 16711688377) (lf 16711688377)) (node (lf 14430134471) (lf 8855464099248444571744) (lf 14430134471) (lf 14430134471)) (node (lf 3219847) (lf 999890383049900052) (lf 3219847) (lf 3219847))) (node (node (lf 12819112095) (lf 1117004867103031372) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 8634040096878999814198) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195727) (lf 882780298318872584) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 7453376400973216923670) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122439) (lf 3440993) (lf 828759099599880230) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 1053928081825792028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 8412724209487914467392) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 7674755336560062316552) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 85771235688476) (lf 1044949474571059248) (lf 1187857)) (node (lf 1080969475564880044) (lf 1008918473160097832) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709085573325) (lf 8634085144969901506636) (lf 123709085573325) (lf 123709085573325)) (node (lf 13651122103079349665842) (lf 891813890684928012) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 32437673631771) (lf 1053944576715079738) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816283967642) (lf 8634085127377715462188) (lf 102816283967642) (lf 102816283967642)) (node (lf 2040023) (lf 720650715021967368) (lf 2040023) (lf 2040023)) (node (lf 3260681) (lf 909834881834975252) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207516225552) (lf 1080981567373705302) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926090784102505085681668) (lf 8855491097756464660534) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556818464) (lf 5903651732698609958920) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359035) (lf 828753601236353050) (lf 3359035) (lf 3359035)))) (node (node (node (lf 614411) (lf 3441003) (lf 1044942876830105638) (lf 614411)) (node (lf 11879686315) (lf 8634040082585348653084) (lf 11879686315) (lf 11879686315)) (node (lf 130305886871693) (lf 1035940071326974024) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177957) (lf 909804095509004300) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456905) (lf 117656804573224) (lf 999910180299456586) (lf 11879456905)) (node (lf 12550824083) (lf 1053965465221333032) (lf 12550824083) (lf 12550824083)) (node (lf 5704933443) (lf 8412724220483030745172) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 1044946173620207628) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 117657073008712) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911309487) (lf 7822284278442500816950) (lf 105015911309487) (lf 105015911309487)) (node (lf 121510733373595) (lf 909818392046288934) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 7231817313704694988822) (lf 3195157) (lf 3195157))) (node (node (lf 2886000675) (lf 1080987064931844192) (lf 2886000675) (lf 2886000675)) (node (lf 47833655337027) (lf 7896125300132025040954) (lf 47833655337027) (lf 47833655337027)) (node (lf 7181492323) (lf 7674566185375712411656) (lf 7181492323) (lf 7181492323)) (node (lf 3457347) (lf 7674728324857902694426) (lf 3457347) (lf 3457347)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 7674755346455666966554) (lf 286725)) (node (lf 1400995) (lf 1117018059967332359) (lf 1400995) (lf 1400995)) (node (lf 56630151012419) (lf 9150539925943575281722) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772459235) (lf 828753600028393480) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155085) (lf 3457393) (lf 7674755353052736733222) (lf 1155085)) (node (lf 130304007577741) (lf 8412724189696705167388) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 981901273039798344) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 7231799293808627335180) (lf 15906480301) (lf 15906480301))) (node (node (lf 7674638256168252833928) (lf 131950455947304) (lf 7453367415764194721854) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 1117019159478976552) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430150867) (lf 8634112170965712289876) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 891795194289242132) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 125351037042695) (lf 18143888236565) (lf 18143888236565)) (node (lf 7084410014100092207262) (lf 918834384642572342) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999920078253867210) (lf 936845487368699952) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 7453205264187376533526) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3211601) (lf 1044931881311010848) (lf 1335431)) (node (lf 30239321546787) (lf 1080949679992406044) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120453641) (lf 954868679756546112) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 7231916385199915925512) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 7453376411968333201450) (lf 7527046280383705464964)) (node (lf 1433771) (lf 1080958476085461032) (lf 1433771) (lf 1433771)) (node (lf 14027448523) (lf 1035947767908483144) (lf 14027448523) (lf 14027448523)) (node (lf 1892559) (lf 7010483400919983849484) (lf 1892559) (lf 1892559))) (node (node (lf 10182981046450943836164) (lf 1116987274916986924) (lf 1044957172494745668) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 9150449846254446313516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804037) (lf 8412724223781565628506) (lf 14832804037) (lf 14832804037)) (node (lf 3113076) (lf 855771894291628052) (lf 3113076) (lf 3113076))) (node (node (lf 2214846487) (lf 954875280517398604) (lf 2214846487) (lf 2214846487)) (node (lf 106115221553312) (lf 7896161326730020814902) (lf 106115221553312) (lf 106115221553312)) (node (lf 1826911) (lf 7453115184498247565320) (lf 1826911) (lf 1826911)) (node (lf 3293473) (lf 882806692101259286) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 7453376406470775062560) (lf 9463472261)) (node (lf 162730942472230) (lf 8855274910680699322396) (lf 162730942472230) (lf 162730942472230)) (node (lf 120410282221763) (lf 8265096213702441074752) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076843046387410583718) (lf 8191210127429340741640) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695889) (lf 112159246352395) (lf 7453367408067613327408) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 112155286896680) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53331750395977) (lf 1080992560946430024) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 7305676342096147333132) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416458903) (lf 1053942377691824182) (lf 12416458903) (lf 12416458903)) (node (lf 1414164371814629418) (lf 8265096202707324796972) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577650887) (lf 9150639026026098540640) (lf 16577650887) (lf 16577650887)) (node (lf 3318163) (lf 891809487940616212) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 1026937272333533268) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 9150566945342316298294) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 127552475791368) (lf 15101321423) (lf 15101321423)) (node (lf 3440941) (lf 1044946174291296278) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40134925950981) (lf 3391845) (lf 882806693175001126) (lf 40134925950981)) (node (lf 6862972516324592599178) (lf 8265060165114212745244) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104460) (lf 9150611986836148224064) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726091) (lf 1044957168468213768) (lf 15906726091) (lf 15906726091))) (node (node (lf 2214731785) (lf 963856091493089308) (lf 127556101013566) (lf 2214731785)) (node (lf 1466419) (lf 1053958868151468072) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 9150621000632472748108) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859763) (lf 7305766414088694906892) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 981890280943468608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 8855473077860397006892) (lf 34638576148527) (lf 34638576148527)) (node (lf 136354475983060) (lf 891789699885613068) (lf 136354475983060) (lf 136354475983060)) (node (lf 3244301) (lf 936857579513495572) (lf 3244301) (lf 3244301))) (node (node (lf 12953329821) (lf 1053962168632688730) (lf 12953329821) (lf 12953329821)) (node (lf 125908377247941) (lf 9150449853951027707962) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321425) (lf 7453178234893030866952) (lf 15101321425) (lf 15101321425)) (node (lf 3522875) (lf 828759098794573850) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 7231871362397781671968) (lf 286731)) (node (lf 12013854883) (lf 1080990363735162982) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 9150566947541339553850) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007363) (lf 7453232278088559411208) (lf 15504007363) (lf 15504007363))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 1044957170481479718) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 8486529180390187106332) (lf 3288719403) (lf 3288719403)) (node (lf 8117504253868195217548) (lf 1053958868151468104) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175161551) (lf 6125012663782550487052) (lf 16175161551) (lf 16175161551))) (node (node (lf 3422724115) (lf 819749699509993516) (lf 7453376422963449479230) (lf 3422724115)) (node (lf 11437512780695877238806) (lf 819749695013699628) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698602707) (lf 9150639019429028773972) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 747682203089190932) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279039888305635340) (lf 126452897726536) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 1008906378532159542) (lf 175926223028256) (lf 175926223028256)) (node (lf 999919527894007962) (lf 909831586185822270) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 828753600967917590) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3375445) (lf 909828290536620064) (lf 1597579)) (node (lf 30239724199971) (lf 9150359765465805717532) (lf 30239724199971) (lf 30239724199971)) (node (lf 1477224663142154248) (lf 1026926274868215872) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1892455) (lf 1044931879700398088) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 3391869) (lf 8191264189316566958122) (lf 253969)) (node (lf 1450033) (lf 1035927976698888232) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1026943867054456904) (lf 13893198023) (lf 13893198023)) (node (lf 24696987728) (lf 7674566187574735667212) (lf 24696987728) (lf 24696987728))) (node (node (lf 47832446984211) (lf 100064886849590) (lf 47832446984211) (lf 47832446984211)) (node (lf 16711622839) (lf 981879282807144492) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 9150612001129799385178) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023615) (lf 936836688792256532) (lf 2023615) (lf 2023615))) (node (node (lf 4228112411) (lf 1008918475777507404) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 8634031089679745056822) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001951) (lf 675614712372822024) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227943) (lf 127555698081814) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3211615) (lf 7674755349754201849888) (lf 13221601413)) (node (lf 32438613270563) (lf 9150449837458353291292) (lf 32438613270563) (lf 32438613270563)) (node (lf 129207314768067) (lf 8043744292016778559552) (lf 129207314768067) (lf 129207314768067)) (node (lf 136905372803301) (lf 7674728314962298044424) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1302663) (lf 131950455947275) (lf 7453376415266868084784) (lf 1302663)) (node (lf 132503030849709) (lf 123151745351720) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750363153) (lf 8855392030659290234956) (lf 53331750363153) (lf 53331750363153)) (node (lf 958547) (lf 7305703363693911605260) (lf 958547) (lf 958547))) (node (node (lf 1515671) (lf 1116992772475125814) (lf 1515671) (lf 1515671)) (node (lf 105015911276715) (lf 9150539918246993887276) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976533143) (lf 9150639028225121796196) (lf 122609976533143) (lf 122609976533143)) (node (lf 3482023) (lf 107764488110100) (lf 3482023) (lf 3482023))) (node (node (lf 35736342749213) (lf 1117009265149542484) (lf 35736342749213) (lf 35736342749213)) (node (lf 46734412128323) (lf 8486529194683838267446) (lf 46734412128323) (lf 46734412128323)) (node (lf 122610245099679) (lf 828744803935240200) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211569) (lf 828750302701420570) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205152082650513412) (lf 3539301) (lf 999900283486847014) (lf 9740205152082650513412)) (node (lf 8633913991695749628042) (lf 8265096193911231774748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510062301387) (lf 9150639008433912496192) (lf 121510062301387) (lf 121510062301387)) (node (lf 15772246187) (lf 747674506507747340) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436088337) (lf 1026906486007955484) (lf 999906881764573252) (lf 5436088337)) (node (lf 1532083) (lf 1053959967663112232) (lf 1532083) (lf 1532083)) (node (lf 1080978823360118928) (lf 8265105231896812109908) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958565) (lf 7674728317161321299980) (lf 958565) (lf 958565))) (node (node (lf 120407194837147) (lf 1116998268757737483) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 9150666019036560490540) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224275530) (lf 909811794976522266) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162383) (lf 999910174259494932) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454621) (lf 1117012563415990362) (lf 123708011454621) (lf 123708011454621)) (node (lf 954875284410613892) (lf 981886979388538938) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15101304993) (lf 6272613635771236352008) (lf 15101304993) (lf 15101304993)) (node (lf 3375425) (lf 909828290133966874) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3162443) (lf 1044926383752790048) (lf 548899)) (node (lf 1417379) (lf 1080992560946429963) (lf 1417379) (lf 1417379)) (node (lf 127008023109831) (lf 8855464078357723643962) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 6494019600652427411464) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136196747268) (lf 3539315) (lf 909828291207708714) (lf 81000834017453136196747268)) (node (lf 4228243499) (lf 8855473069064303984668) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898083468) (lf 1008923970718318664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175128751) (lf 7231817308207136849932) (lf 16175128751) (lf 16175128751))) (node (node (lf 12013723795) (lf 918828891312324652) (lf 1044946176975650878) (lf 12013723795)) (node (lf 135802102669479) (lf 8855256905078282829868) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569875) (lf 8634085150467459645526) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161204) (lf 882790193923571732) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 121506840682637) (lf 128652189450312) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389105) (lf 1080963973643829302) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853149) (lf 5534653800828964536328) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 7674593214670058078230) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7305766425083811184672) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 8633895967397272535068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829174300739) (lf 1116998268757803072) (lf 58829174300739) (lf 58829174300739)) (node (lf 15638257891) (lf 909828288926007304) (lf 15638257891) (lf 15638257891))) (node (node (lf 385055) (lf 3506557) (lf 891813893100847152) (lf 385055)) (node (lf 62125695688745) (lf 102259413696552) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695943) (lf 1117015860944044104) (lf 1695943) (lf 1695943)) (node (lf 202317723467824) (lf 828753600296828940) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10256777044239291965446) (lf 963870385144250422) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581241) (lf 1053936877918814252) (lf 1581241) (lf 1581241)) (node (lf 12618104422856248672326) (lf 9150666044325327929434) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162371) (lf 891803990382395412) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 1080976069815566412) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 8265105215404137693238) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393488019486) (lf 792708304429285384) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457321) (lf 7674728322658879438870) (lf 3457321) (lf 3457321)))) (node (node (node (lf 188423) (lf 3342687) (lf 828755801064947750) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1008892084880998428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 8412697187890150195264) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355080093924) (lf 7674737322161552801800) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695903) (lf 819740903416971292) (lf 7674755358550294872112) (lf 1695903)) (node (lf 132503030833297) (lf 131948912115752) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901283135817486237712) (lf 8634058123372137234508) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 1044931879968833548) (lf 811091) (lf 811091))) (node (node (lf 1515657) (lf 954865384912748602) (lf 1515657) (lf 1515657)) (node (lf 104466155454634) (lf 8634058105779951190060) (lf 104466155454634) (lf 104466155454634)) (node (lf 1761493) (lf 9150666050922397696102) (lf 1761493) (lf 1761493)) (node (lf 3178761) (lf 891817184522125332) (lf 3178761) (lf 3178761))) (node (node (lf 10625612834976808796176) (lf 1026938372113596502) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042054213) (lf 8634112154473037873206) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 7674521149379438624776) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 7453205266386399789082) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106507) (lf 3539303) (lf 7453367402570055188518) (lf 106507)) (node (lf 1351106279510458380) (lf 9150539909450900865052) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886871749) (lf 981896874993221704) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726117) (lf 855760899175251980) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879456909) (lf 1116978478823964700) (lf 999907981276201030) (lf 11879456909)) (node (lf 12282388643) (lf 1053962166686400552) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 8265123246295321624660) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 1044943974596919308) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073901723) (lf 116557561364552) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575607) (lf 8412553067204515938358) (lf 12953575607) (lf 12953575607)) (node (lf 122610379350227) (lf 909815093511405600) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293455) (lf 127558247759892) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454609) (lf 1035951068658057312) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276964839556) (lf 1053944574500208698) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1859683) (lf 7231844327605877866504) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 7453340374375221149722) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 828759099197227040) (lf 1204357)) (node (lf 1876141) (lf 1117024658312331376) (lf 1876141) (lf 1876141)) (node (lf 1035945575865442438) (lf 8855491099955487916090) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108474425541) (lf 7453250292487068925960) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 112710479093893) (lf 3424633) (lf 7453340383171314171946) (lf 112710479093893)) (node (lf 12819243183) (lf 9150666010240467468316) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 1080981565829988424) (lf 6376005711) (lf 6376005711)) (node (lf 15772475599) (lf 6125039685380314759180) (lf 15772475599) (lf 15772475599))) (node (node (lf 945853788618670227) (lf 981879285827190828) (lf 7674755369545411149892) (lf 945853788618670227)) (node (lf 7010591510958326464662) (lf 9150422824656682041388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531287650685304900) (lf 9150621006130030886998) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712130793) (lf 999883785980035092) (lf 16712130793) (lf 16712130793))) (node (node (lf 120956816408716) (lf 131950724382792) (lf 120956816408716) (lf 120956816408716)) (node (lf 869299194036617376) (lf 8412634131997808754742) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832804045) (lf 6493884492663606050824) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 7305703369191469744150) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 7453367399271520305184) (lf 4630585349)) (node (lf 1035923583015338118) (lf 837755297430192156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 8633995066380284166208) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15638257831) (lf 7231979435594699227144) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187979) (lf 9060024331) (lf 127555698294832) (lf 1187979)) (node (lf 35737416605713) (lf 105557948629032) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412365) (lf 1117018059967332424) (lf 53331750412365) (lf 53331750412365)) (node (lf 16174948529) (lf 7674593209172499939340) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429708439) (lf 1008906381418037302) (lf 14429708439) (lf 14429708439)) (node (lf 1531963) (lf 7896125292435443646508) (lf 1531963) (lf 1531963)) (node (lf 14430134423) (lf 9150612004428334268512) (lf 14430134423) (lf 14430134423)) (node (lf 3227907) (lf 127554489204756) (lf 3227907) (lf 3227907))) (node (node (lf 14966595743) (lf 963886877818667092) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 8855401025763917086774) (lf 15235342531) (lf 15235342531)) (node (lf 15101321435) (lf 891787497707831304) (lf 15101321435) (lf 15101321435)) (node (lf 3260715) (lf 7674737329858134196246) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1237127) (lf 3473761) (lf 7305703377987562766374) (lf 1237127)) (node (lf 102816082665643) (lf 1080949679992668188) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 8634085138372831739968) (lf 44535388921869) (lf 44535388921869)) (node (lf 199018786078794) (lf 8191264170624869285896) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1140957193) (lf 918820095219302428) (lf 891817192172601406) (lf 1140957193)) (node (lf 1080961229026328720) (lf 1026932871938015272) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178595533) (lf 9150593979034708475980) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 909828289194442764) (lf 2023651) (lf 2023651))) (node (node (lf 50031738724379) (lf 1116994971498381370) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 16711950549) (lf 891787500862357512) (lf 16711950549) (lf 16711950549)) (node (lf 3293449) (lf 936856480001851412) (lf 3293449) (lf 3293449))) (node (node (lf 10805829789) (lf 1117010364392734806) (lf 10805829789) (lf 10805829789)) (node (lf 97926681079912863791333380) (lf 9150639002936354357302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556703776) (lf 6125012661583527231496) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391803) (lf 7453232287984164061210) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155211) (lf 3457387) (lf 7453376409769309945894) (lf 1155211)) (node (lf 11611234445) (lf 8855401011470265925660) (lf 11611234445) (lf 11611234445)) (node (lf 121510062301381) (lf 1053954470104891464) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177933) (lf 936825693675880460) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940553) (lf 123154362794024) (lf 127556906319946) (lf 14026940553)) (node (lf 1515699) (lf 1080987063388209192) (lf 1515699) (lf 1515699)) (node (lf 5704933395) (lf 8634085149367948017748) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 1044949472155140108) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618172539944263818) (lf 119855827861576) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325111) (lf 8412580088802280210486) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066955) (lf 127554489851942) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 7305604289999667413014) (lf 3227925) (lf 3227925))) (node (node (lf 3422871587) (lf 1117015861950873696) (lf 3422871587) (lf 3422871587)) (node (lf 56629748359235) (lf 8043699252721969889338) (lf 56629748359235) (lf 56629748359235)) (node (lf 6913024067) (lf 8191075019440519381000) (lf 6913024067) (lf 6913024067)) (node (lf 3178821) (lf 1044942876024799258) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p40331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c14d80da88ab021422a52bb80aa02f43b788a90eae01b40039298a41b0b5c06d4809817a483409a4773817a1dbc3b988a911321d5c404806b0012102a22cc08508b14ae621484d4a56706bc03c92b2a56f0e2c52552b5860e1eca959c111060e48f2958c25d00260592957c0c705c54ab630b8222a55700ec04952a9a4821ef2952c49b00aa0ebc95252a780aa4a96213840ca547209426b47798ef202f2950c05502694a7e1b081d6a2e717648b9529da48220a294dc76f01794a668f18238911f22c444786dca52f1b1c171529586860da2949c3b308314a46073824505221eca947c32d06450b2e1c582caa437176426d51f387120b8a3d9c055243621543d982370026001c8f9521b80aa1d7c3c5921aa51b1b1c16f51f5817a47d40ee528b84e20b6a944c6c705c94a1e08881ad00f60d0c183816524e24a169078792a3f3006405e91f90e754a0e42a87c090072264401480f8fda203a940c39724ff1af41715225a44a02f293ec771017947ee1a180bd23f605928b9c0bd09b645cc3b7527b807a0154073818700d649e63be8124a4ef490c0eb527580aa037c047806b24e749043b35271822204ca12bc34304ad49be280926d8b5215c28edc06123b549ae03d8256a4d30aec1ca47df91621f7a933c05501ce069c0eb813324cb483c3d1526391021efa930c82d0fda1db292fc08f24bb1f0442a876aa4b703dc14182daa4b301fc07b82832461495e44f87f28e8f1d1c4165255853a08f238cc71924a71c9c44e88b1115d1ede44487b6a4a305242a847518ea220da8edc29d23b5493e27a85dc908722c4421524d85860e323f7d20f0f791f763ee88bb0fdd227e450889e8eef1ddc05e4831916220c23e6c7b90f9a0b123d6c1fd0f5a4782925c38d0eab1d543ee477d8efa22ac3ac5249895a036a904c0f32411491e45487b8a48b22643d752438f46490644c875aa47f061c0eb523780b2091491b523d80ae02f49068138a47722ec3ee52398f76485c1635237807a01a23b2c8ab0ec9455e36e872722ae223291ac76f0f7202f40b0825ca3cf1b748f38864a46703e4918c04d014548be03d805903fa48743d6c2590f5a48b645587baa45707bc1d3522980b24872913c1a5031202f404892258ede22a43b1520980fe011c051474b901e1d1e05e874b0ef11ce63d587b30e721d1c3ab880d2411488e3b980bca413482403652219132202290fc7ab243b07f411c521b80d200140995219809245d290bc8ab0f9d48560429213894e036a908d20d0179482e90580bca41f22643c3520d8f0e22643b9520b8eea1e2409947d38e8e1f4a904c0090819481e45487828e7b015c39e520580d2477e05e91df0ead480e4408794a40306b409951ff91521eaa8fec8ab0f2120164548804a3f71e448fcc8ab0ee147de3cf81d8a3eb477c3cf417f810205fa3a0c0c305b51cf608880bd0ede1dc43b987390e7a1d043cf87910f0e07640b385a9026947ce099806923e31e0c4548756a3df075c8f6c12523d71e848f4c8ab0ef9479e45d888c84d7020c13551e58e8e1eca43dc8b110f5478e3d980bd0e8e1dda135c2a504d5060e0408182a3c307f411b4183822a060a8efc8a90edd477603082a923b7081411e51d980c20aa4102823e910f1ac43a7c74f110d1f6e025916a8ea702040c142118ea61f6a107c20f04221baa3a8c75111491fbe3f7838ea3af026c24b51d58dea1c5a8e9c10303f1474637d84030a6d473e1768300a39b082c01b47558eaa1fba8e5c5dd0de213e442e88330a414726103804d0445471e3f787d591761f528e2c2ef23870cec18051c1866e0c028dfc2ef060146f62ca872a9123224436e4833914220ca420c84111761e6a8ddc84910c61f928dcc82f236f22ec42051b5908222ec44d474d8e9a1f6418651b38ae246c636e8845114222428d7c82f107322ec41c51ad86b20d6c17d826885a30b6416880daa35708541538268a3530a9413351a7854609a28d2c59f0d060f9c24651a38cf21654225848ca3431c5c8cfc5db09eb227c450885c89d713ac06384f4a33b1bc427c851ea337007c01983eea3330824103835ca32f0d641ae91958106081c1528268a2e30eec8b847cd91521f322a7c4b50392153c2ea519380c6106c3878418a323202c3c4c8810f11463e20d86390c821baa8c6c0cd01a600da8c5c6ef231318748c3c72710d22284459420b8412082c375518580c612bc20c51838972036a8c0c4ab22ff06fc2ea517d89361362426c8a9109945ee343872aa2f317ac25584f2a2ef03540fc407380ba03f4039517580ba01ca8b9c8a9104945c604284af08a117c62f8872a8bc7178c3955169810a0ed48b4516f895245b603183b3083545ae02e80ff00e545a623684a708a1459e2548418a2cb1c9c1c688af11621fc28b1c221043600da8b0c68722bf168c395515d886a456e2b791598e4e21048abc8bb11594556153826aa2a708341334663886a198a8a8c6ed0e32186c8a7c89d10cf22c4433514d84ea452e39387c9111222d28a4c687228f166c3955145886a15d238dc6ed0dee1c6a8a1c11d02f9450637286e10c8e0aac11e471d8dda1c7289fc6ed0df21c6a89ec50b0a1a00da89dc2c10d6d44e61748361068d44de2d485010add44d61608274a26708b412347178dda1c5a898c4c9099a337a897c4030855) (ReplayFast.packedGroup 6 0xa4c82c8e0f20263af41a180e9031200ec139879484b71dbc149807b04b63c6c7ef8de71d3607f413982590f7a22643ad92f084b701ec14981af0686096c0fe825d0f7a22640a392f48f8337040c58da684b701ec75e8f3904e604340c5825b24c6059205ec139017a1eee7f49061212601e40d78343053207f412e87c110aa1e5c85c8147204a3d243dcc079021a061c0b240bda4be04e405e8fe520b2387c0d7876f0ee3406c1c587711e811ebe30980368ee303a40c39277246d1dbe0a39096898b00f41ffc0e924f248da165c8890f9102f692f813925d60b2c1b58de71fae02f478d436b83fa01ec149805f06860ffc12e87bb11561fa41a181af05260daa165c2931c1e3f7c80980e9035e0d0c1c592f71e7102f61c581a9048a03a40fe805900f60a4c03f92370eae1d6c45488990ede1ee43d187d1017a09640ee81d7059609c426281852466401a1ffc29300f607f41a1825d0f7622ac3b887bd11321ebc3ad873f035e01640869295030e37ec0748245007a02f490e801900da126431783a907fe106c823436b86d63cb297bc1870f22075a975c07b0526497c09c92eb03fa051c97a88990f7a09741a18feea5eb1d6c71b8f5325e303a491b52ef890e17c2975c139028e41aa973c6830e55497e09c925f029642e292fc13924be4b9c0a59096a5cf05149735271a4e206240c38e7ca5630a4c95852e7a5ce4ba60a58feea5cf07f414992cb252a0434972c14b1ea54b2e0a5902f030e3d4a958c0ed07160b1294ac07b035e0d0c9738164a4bf052c835479180f61e943d0888111561efc3c892b0a42f485c3dd4795a4be096a09cc1390f2a48d60ab90e0a43f054487047958f2a3fa483090931f4201e40d78343053207f418392ee8f2b441c90f92351fca3e6476480e30f2a406c1c58189252706bc2109265a4ca075a91ac29300f607f491a8f811d1606bc1a180e304e609743e088550ed61e5c7d581511f0e0624047800502c948d60fe807b052606cc183923525263a6c7eb82730716096497287baa5270c1c0d981fd00f60a4c1a1811104ba1eec3e088ab10aa1fa43cb929502ca0e2c938cead03163cb291ac787060e06cc0fe807b05260d0c977521f852641647ef8f951d7a01ec0d78343022209cc12d87c110aa1e5c3d68164a3031a1c2465107808e03cc8ba479582a2425a3c3c1511fdd10860d78059060e49c21b7c5eb230104e609c836f20e6430c7fb909f1c863ec43c384211eb11e0e31483f0884304440d680e903fa01e4122829100b200f491b875711521cdc3c187ab246a006409a823909320ea4203852b221e018c210478781d207f412282910f2a40e43c381871eb1108602c910708421d5c31788a9243d441e034803f2526441a918d2cb093e17643b788a90f3e20940ee82c109b11e1e08881ad00f201640b387930f222264455875b0f0e1ebc3b887a100d201c49508239017a076401f84010c5e13049744795822206b407481fd00f20a443ca82590f7a22643ad92371eb11e5607a80e900f201fc1388f59009a48dc0518757030a22a43c7816686df04e41b7906120b2383c7ef8f9500f60d0c0d781110f2a05ac0b2923125c74bb48095231830a15a4074805500f60a4c07a92310f7a1eec44c88ab0f0e1dc497180bd2112126409a852b0bd245fa971c0e900aa0a4c971523180f601fc12d827124614b8e3de87bb113222ac3c3877125d604d23cac111035e03a41a1807b05261e4c3c88795113222ac440877f0f421efc12e825b000e09c497190130716075c976c1871e714b8e026807f01ea028c79c92df830a04921b7c29906de0c1c7c08fa11baa3e6403c834303fa09743de88990eb64b7a1b5c38b06d54b7e07492371e114b6603c818502ca043478447cf8be613ca1b7c29906de379c7f48f8101d2091496c436f853201e40d792f1035e0a64971909282731f3c09c836f20c241647078fdf1d7a0a4c03d834301d200ec139825b0f8221543b5808f0f5b062c79c436f860e4b7c7c041398f9e1eb43e78079035e04e483090591d7a0a4c1a1827306de096a09cc1af00f2016414c92ed1c56424c7d08ed1068607f408880df007609743de87bb113222ac39f87870f5e1dc400c8139047602f41d484070a5618bc24c90cf25e7018c21052ed853206bc03c92ed25e30d0c0fe92ef84ba0dbe3dd88ab0fd20dba976c299035e4b8e7cc8e1f048a4b8a975c5b101791f3e83990c31fee427c7218fb11dd20164148807903fa091407481ad022200ec1398259245e1ef43dd87c10c5e226445588550e7e1d6c3b887cf0ed6006403680bd058e024c1e483fb09864ba6883910f22de44523d6cfdf1bce3fa474d8fe500b20a64122807704e61eb2973d26304b94b9645587e906d94b8e07487b2a5c319ec1455263a4c61e5296fc07900b20a641838fa11baa3e64745824501d20d0c0fe803b04ba1ef444c875b00d11fae42a87eaa5bb42e41228e36a5b71b8439a52d983661eca40fc7ed103d4b5e3b192d591521e3a8f1d1e304754b4e0858132a5a300cc1fa52cf8376036a966c205044545560419154a59703c424f80bc8eeb1dd405e528780b24a1a964c105258f12ac06d52c5a44a024a3c0c8810f014b0e1c581d6a54b20143ab474b80aa01f43a592a4a583116c27752bf852a478295ec105257920664558818a57b)) (q (ReplayFast.packedGroup 6 0x4be4756827301c60964941876b25e94be612281fd051e4be476f8f5304e6038c0c5804124bd4be6147930f04b24a0c3b592f901e2038c986836b1b4d4be60a892f8a61f09cc0a88da6a61b054472e52eb848a4b748838dfaa5bb055407a92dd2553011c8ba4d77837a0e1c3adc2ef06b9057610181fd00f602f41af92eb01d205749548d771d5a09cc91b875a9df7127c3998efaa61707f48ff9247046e0974181833f070d4aa60ae92eb040605540fe828f1dbe3d4c13992f1255209621a2c34522ad4c261d38386a60f0cfc931c16524c6097297fc33f02c9057697f92eb009a03a410181fd00b20a3c03d80bd1e5a0434978803d0eae1d6492391e904b209741388125030a0574051881701f24c16827849f20a31ccc82852ffa5d64bfc1015303a48201b2980c4b722d94bfe0aa804d01ea07f41478f53021a4bc401e87570eb2491c8f4825904e24b7c0514f5d81d24bc4034803f1eb94bf61d5840ca5d74bac6fd8157205d4bbe05292ef03f14bee24380a6a5eb3ab493892f51e594be66d387c125ea370297bc7f90e4d4bd6020808ea4730a3c91c8258a5db029c2d1819aa5d7054c0aa8e36a5a7209426a52c5893e4aaa95cc6790e554aae3998e5ea4ef1a0c8af5185855a036a101d227202649dc95592551c1e422c076828f009a080c15d8f3900aa069403d8187021a00f48c281d7049e1e8c3cf873724821dfc1d4806b024e0f2c28d90771f2b18a41f942039e724bb48358055034a35f403d810d029e3e5445892b9240e4b54923881710aa22a43dc816704b21bfc20085b10a020d141018537257f20fc44652b9807a0434959c77b02494ac608881a50ece1d8c3b4920f25aa1e94099816503ae0c0c19f8389070d4aae0768ebd04e6062479c810d00824a9e04792a18ece4a6e3bf8124a53346dc2d5856ea4ef489c80992551c1e49dc79c529584221b72948c62924f70ecc1f9527780aa03b40d28d7d051e01ec0c3810d007a01a43ab87590eba4b5440b91e90f4a059c09381d909f616ac8ad52758982076292fc08f24ba096292ac15720d548de39387f9071d48ce2cd81f887730ee41db86eaa4630134144848b014d48be0d88816a44f0554835521d855a0e1a8d4c18b2351486e45788610bb5485e08184eca3bf477c9785201904622ba8f0c7230cb146ae27992ef09dd46a608688b8a34f363c3d8878910a90c7e18f86e3064d463e0789230a30b069497b473d83621cf23adc28f0eb545e603b92c4a2cf016494c515381c2489a45dc063231d1d2e250874a8e73016c39c48b9852e4a5212bc07b04ad22de07592b8916b127c90d48b385324aca458c10d24f522b603b92749157069c96948a9834e4a82450c1a72521226624e92a6912301dc9554889852a48ba036c05500d901a602a806880df0154037406b80aa01aa038c05500e1059603c8164846f016411b409380ee024a04bc077012d096603d825882cf01e40b3416b80f205aa206c05b0819023e03b808e887b01f421e440b80b6102a208c05b0821103e02d840e82d301e40b4423b80b208ea11cc059047104d602b8134826f015c09b413380ae04ca21dc07d087510fe03e843e812301dc048409580ee0252440c4cb08c9148e37885228a431bc4290425d80f60972220c07d0881147e378851e8c3b1bbc30e46198dde186230dc6ef0c3521fe450889090e72284439483d914220f23ecc8a10fb121a6450886890c722c445647c591621f1239fc8990e7d1dfe44c877e902f22a494d473791521cda3fdc8a9102d1fe63fd87f88fcf1fec3f347cb8ff61f2a3cec7fb0f39218643188609093218c424483f90c620fa41bc863106d208e4318822902b218c40a43b191120ec243cc88910fd21d644488749043222441048139112204a435c88910d51d2645d874890af22ec43c47ed8fda215a416c7ed1059214e44088528f4b22043d2473b91561cea400c8ab10011c9e45c8726915f22dc39348ad915e1c9a44bc8ad0e4d225645a8726912722cc39346dd912e1b72446c8950db91ff644986dc8e93223436e43b18ffa0ec200cc74900311d163a280188e871d0c00c473f8e7e006239dc73b00311cde39b80188edf039c02a876ea2870d0c0d7829706d1430e02a81a501d2091401e81870edd411e152868d06e609ba6c7c059257d2156088805724011ee60d287b88fd3018492a47d1810646aa3e6c083234d1f2604191a88f77018c8b347ab820645e2228c08508a102ae03f80aa814f01fc053423d80c208f2229c08508a5115e042845684830184120423f80c208fa121c061048509be041826e84cf020c1334269810609a23cac08322a509b6041826c8837018c20d414380be050a052c07f0149028e03f80a2815301fc054478f8102450a0bec08102f905ee040817a830302040c0441d80c6107220fc063083d106603184188ee30eec8c24073809201ca1b5c0ff243104e61569248817b04e405e90732186096c81c8ff7213e363c1b58e430a0a3d623adc7cd04b1141612280ed034a07f403c829100b204340c3803d246e1d5c45487370f1e1eac00c87b902ce48748f085ff0a0a0d1437e915686d7052c870425b828e438205ec13924be02f43dd829304b60dac7ef8de71d363f947eb824500ee09cc0fe8259242e4ac21b5c1af0eb60dac3b88e1e8edf49dc034475b80f2) (q (ReplayFast.packedGroup 6 0xa1439552398736040414f922785c61af4845508980f2205c24f8733211117c608084ed09de1b142f851a7807203dc839d0731e71424e92c804d212541ce14f906b2502422a79cd22720b23f7c83991a71fbe416483992271e7204348c292b2a44f3f7c91392e2a3bf167c39551a7800a001c45c518586860a5c96a924721b6004c12e518387360a7c07b9259009a0a0c0cb80a705c245ae33f872aa1b70d0c0d78164a1b30594867d29b0f25430e142867321731b9c180509385060b7c05390258cfe457a282c1cb0a091a3e1d5840a817b1a3c06d4039807202f485c4139838e017c09c4fe98c5e106a7d0c1d901223d263b287a0817b00e405e90969b170ee41f9431d863a0c6437545b187621ff2282c2ad23051016303867284071dfc3b340bd80723fbc10181fd052202f4139825925061dac3df87a501c601ec02c803925d606940c481d90eee18e404a85d70932116c25f8e3721f603fc27640bd807202f47f7415da53a135205ec0391dbe4bac1018039220e02f471b414b8766150425a8418817b362c2828f52807302f40ae803920c23fa48498ed102aa40940a58e2b1e920a540fe8189007603840d2807900b2043495992070e6e205c202814f1f41101624c83a9080a22a20a5ced11fd240940c480e11e9201048308295034a043403c80592566481c96a881702ce16c409a814b1f4116c62d8873321b135a698c81248c7300ec06f925e8073057405e82030c7200e41488fe51d3607f478d80ed031a01048614039807235a4764803b0312091407680690eb247a47a0810d024935a614881fd1ad200ec8674d699ad2141473e50d788c6024201cc03902ae387a01cc1fd034a01e4076829100b2469c01c90d7230a436c1398189008209643df922d25061e9493e876b03b2025425f916b1ed946ae8db88590bb5469e86781571b4d46166d380411b81436e0a58e8aa1af07f4148805902ae044403c80ed1b4e09cc0c492ab04b1433e0768189218709cc92f463984060a440ae86391fca3a6c7eb81fd04e6038c12c87bd248205446f38245214f00ec0344639840605749758ec92036054470f824501c618e40a38f988c7300ec034875923d204447a0818b0249080e7ef820320b1057605e807f02ae05748308fe9212638ac02c81fd052a01e40aa9025034a039c31c90d701f2429c8618fa100be071c7a4810d030e4acc8c28816a187044407381a500f2430c0358757240e205c39b813509320ea4202c52b080a106486750c380f2069408880e71e92061c9599207102e1cdc09a83a90a561eec1fd90ce8c733d2486d804d116210a421390c7219e18a4391865724f618e43208525215f0bfc37550a7807a3d223ecc3ff0fb1364e25484ec8fb303d48d543ff8d821caa0aec157017a057482c8e1f1e823f94086803d0fb2406c0c383fe8fb31f6485680f91fca03a403c829100b201fc0de81471f3206b49788757102e126415680db00c61ccc85384a5215d1f660748fe500f20a4402c87d9203606949788757102e127c39990ae8fb303a47f280790522016403f80f50fb2051c7cc81ad23bd1f66989849d00c6429a0aec157017a4c5c02c81fd02ba1f641228de725d64b746c94f5d85121caa6c9c28f1bce37040c3810d01da013407c807b25563d7412c4889808a04923ecc15d01f24c5c0ab80bd06be1f640ae931d262e469c07681cd01f201346c98f5d03fa222491c87230c5e1ab432c4f5d84e2028c05384850335057698b81fd00b2055c05e92f501ba03d40ae82451bce39746fd8dc1034a061c147807b2622096415d930c82bb4c5c0ab80bd02ba35bc6f38f1b03fa0a3c1af92f10eae47fc923823704ba0ba439ec349098748ec44b415da5ea03d40ae9317017a469c86181a501ba07f402c931f0986013439e812d26411cf613881a501ba0164147807b1e1204447ae849f231e1cf422d81850155430e06180c5051e430c978838926161d5a7aec0dd018e0164147807b1ede3d743ab920723fe205c4549229093a14ac317841f1ec93d7606e80c700e23d742138f650766150420c532787660fba992c03507e105760ae8fd6a5eb4c5c0fe8059051e01ec0ab807f017a4bd41228de71cba4bac0d280f1260e205c3bb879f250609646e082bb247d4bd698b8157017a0d7c3ec931d262e469c02692f4a6471a0c24652f5834a03b40e681fd00b24c7c97a84c2a643053c784531f9b2214147b6531d82ba05547eb531b8416088a3eccde71e3607f4147803d25e21d5c3ac91ff248e47a402682372452096412e86fd04e20ba40518349030a1f8409287d902160c32261c28f00f6096491c87bd245a490493e84c300e1364e6c985051ee14c66903877aa62f080c7ef5315902e47da989c49f230a072c85752a3902e4a8a8c2c49923094c3e3f386dca34f4bac10191a701794c1e24c849f093a397c72a81cb00c646128d3c1a503fa0a3c98780f301f2370472e8187021a4c1c8d3530f81da07340fe8059051e01ec0ab8dc1030e043402692ab261d47b68f681d8a50b04d49428166a55706943df922d24061e9493e816703b216ac9555311a45a4b1493e530f84b24bd613892f4a34f030c06280ed034a0164147807b234e0e1c1c4930d83ae1e7c9628816a34f0c0c18a91a71ba94be63c08742a5eb4bb405152eb840607f4147815d25d6) (ReplayFast.packedGroup 6 0x6a40d98fd71f02051c7f743fb8226096c01c87ad0f0e3a6c01d8ff7052a07f48058fef1cbe3f5c1fd80c5020a3c6c03587570eba491c3d2825904e21af416e83891ee2075a78dd007084e10a48008ffb0e460ecc028862907e6196c1f885270d86124a1fdcfd720163a6c01d829503fa01ec02c83fb00d61d5c3ac875d248e205c3b287a504b209c47b8809103ae076425f83892512401a1fdcfef1d3600ec78d83fb029e3e0272fcff71fde402c74d803b052a07f4080839d1cbe01ac3ab9247243e096272fcfef1d3600ec78d8e5f07f70a540fe807b00b20c1c08581330f0a1e2c3c4873b23ca1dd41d483fb047612647f490009ee3063478d478781ee3dc43c35059890e41da7b8cfef01ee3dc272fc1471f011efe38585c30e69096e08987ad0072096c06380f70202041482c87bf1dd240e488a81fd052a016488b8e5f1eb1443e01d842908c601ac7d8d2730121397e0c4803b00f6043495988170e6e12741d49089221d1efe82c829503fa01ec02c834304ba1ef43df922d2482480c3d2927d24e2436c002810d00d63cb493a8f6c84b7397c0d7905904b63ec272fc1130f5a0a540fe80391cbe46a488b90e11dd248e481c8f59031200ec0869235071247ba91cc39d1eb248d60c58639243f09c435e82e4a35300e43d681131cbe0a540fe807b00b20d0c12e87bd0f7e48b4941924124061e9493e876b093246a493890db000a04340358e7d1e5a02440ec845b098e175c2768f6ca3531eb414a81fd068609743de920f084200e40898e5f1ac346a40a38d611dbd46a674591a91e11397e72f90e123ef4964141804d014e168c0cd8f71a4b2013414180a70b460e748b582e49cbf0a540fe807b00b20d0c12e87bd0f7e48b4920920f24061e9493e842123ee487c72f90db000a04340358f2d1ee2075c0ec82830712130417286c71ed9487e02f849900fe06ec91c51f786864b6492c51858cf219ca804d1c70719397e0c292589ac346a47a948f38cf2457a3c3d25905060ec602692ec82271eb401c81130762379c6b0918501fa017414f829503fa01ec02c8e5f05b60b8c138868104b21ef4916920f24fa12643c391f72012072c7eb8f1b11e60c0c45551f7893e1afc80348f39e363f5c06d838700fe0d7474d81990dce063433988f2a30b069c8adc7871fad397e1cb8fee87630a540fe83b1018603f407b8101020a369c6fd8e5d0312069472f8dd51c6e1e446e0833f021a498a72fc1a5053e0a540fe807b00b20444931833f1cbe0e1c18188550f124b143ba4e5f872e38da1d8c29503fa01cc1d884079baa38dc3c88dc1067e09743df92030f72051c6fd43b19c6e044414f829503fa01ec02c8397080e369c72f8dfb03120ec272fc7c10e85101e1cb8111053e0a540fe807b00b2101c6fd8e5f07634aac1d84e5f872e3ce4203c1ad053e0a540fe807b00b21d0c0c28e5f080e49f21d8c3b105b5397e0de807f053e126498380db1cba006c9774d7da40e47da6b7c6070c5922e60c58f528f23071c14f8397062a0e1a3a1c1bd07360a7c14a81fd035a0444931833f070e0c0c42a8785080f0b6c91683b184e20962089c7ad052a07f403d80590072044c07e80f7020204146f38e431bf6369c82c8e5d068606243c8926304ba46140ec8005245a1d8c93e84bf0121044e3d6803902263fdc6f38d6111723a6c3c38fd7035235bc14a81fd00f601641838f1b00820634455810b0f0a1e2c3c487430eca47a48f287750122049c11d83cf09fa17fc20383b1112922e63c38fd71172011c14192ec91730a540fe920904e209643de920f117235869748f809173016418388ab1e35044e3d6829503fa01ec02c8d7d1cbe416490f915b1ac2390c6fd834311721e4412e811303b21efc916920324fa225c94c8168a2b748d40fe91a9250e456a90fc08724e1397e0fe90731cbe390c8d48dc09cbf397c90f522785421af416f4e5f83fa46a49438e5ea0e7021c0c587c1243e0a540fe834304ba1ef490784211cbf05147844d7d8f5a0a540fe807b00b200e46be907320b2489c7218da71bf60d0c943807f0f2209746ea81d90f7e48b402f920324fa05a424c85ab1cbe072491cc2a101b5489e3d691a7a46a07f445c9287021a456e9728f08a0e735f43d681fd20e6421e72188b9021a3702839cd7d0f5a054487081fd117204347a94d7d9afa41ca83bc4850e5535f66be81850f5a0a540fe807b00b241dc7218da7068606bc03f825d0f7a48b4907927d084212646ea907f80be4b3a83bc7ad052a07f483b8ee9068609743de920f084205147455077852a07f4904827104b21ef4907814502a243842108faa9f6306bc0d68fb0a0e73ce49549270a0b306bc0d29038a0271ef47efd20f08413ce66fd81871b8135f615080388f5b00e46be8fdf20b2495470791a71d7a00ec06f8f39053e1eb491c9013034a4a6c8399227018e0414843907700d622b43ab875d049a4b543d2816502d2076408985d922b541de2148427211641dc83f92dd8766422631e841aa0e700e47ef92551c1e469c75e8f392472404c0d287ad01be00ec02a807920e60414843908900d61d5c3ac875d102e1d943d28091097e0762844c0df007601542148427211641dc83f80510c520ecc84483f10ec6116c0485073a0e600e294dc39720d548e601c92391e711b16362872aa4bf)))) (q (q (ReplayFast.packedGroup 6 0x168c05081a0a51313bc2fa527f8bf2186a93ac4f90a4149c62cc872aa4c7143c2c4525786be0e8a92ac6750e5548e61dd841a87ef19f436443ed87da008c1fb5235912a48a63a786b6a44b03e4053521f809e11e4906c3b507dd47ee41b88aea3ef20c443386190dae147a8d4c5090a51469e2ca80a102ea067a8c1c3e70a51456e3898550a22f20cc28f5115912a21e433250fd8dca18b402883b707dd0c8e38981410645438617790b184c60d72856c1ef074542862ca844b0b0d427e2cb9088a127216c2ed508982ea162227ac4f50e2d421e4528716a0e720cc2905053913a1c5a828c60b0c1200da827c857112d40fe2848586a0731644395502f8b364ae2167c2cf2419406e34d869901b6078427485f4a00f1a6c06d41eda4ae0e3a0f0c1ed03c2036a800c2c104ed3fee15686aa9fef20844234fef85de0d5a7f4c2a71fcb081c1344fdf8996119a7ebc73106b13f1e0ea818e9f8b49bc7d5c8451f33227c38b4f878bf619927acc4fb0ae9203602c880d24424794007d223001e08e27a9c07f01ea036a7a4c5950b193d061d9841890eb18cc3fec8750ff93ce60eb8f49011d3cb602780a49e371034952806c9e13481c3b14efd831a023a77dc29307160da277cc29307161ddc3f583689dd316740d04ead807e10942068e9ba54a01aa745c29f072e17c272fc5910b3605f400f80a49aef011c0524d6185421afc45cc4ad0d55172e2e5850f0b0d1fbe0e0811502f51f0634384948f5f16043c747ad811e3d240ec479182360bbc0bd4787809645d229fc1430bca14fc2c3476f871606a43b74745865a050a3a1c1b3060e04ca31cc245052a07f402a807b007a4bc408587570eb21cdc8ff924723d2363c914825d0dfa0c1418385ff069204a43f084fd10fd185628785910b76161a2f2c545028512fe11182f1060112f6072804308c6024a202c6770809101e0bd817f023a161a1fdc6150f5d096e2d0872a82270efc1de86ea812f01ec14b91fa807300e408980dd012e096c70f80e701d6037c80d90ad1d92496402680ad02a1096e04b825a862b12140cb80a4812f044c01c809701be0c543c38e9a862b044c04b80df01d6039c05887ad00720c547568ef907f63ba41cd829f0be23bf21fdc1fd068609743de920f0842358218ac113012e039c01c83152306179481743158f5a07f408980af016200e42f290e11ea60d0c0869259030a498a0a8c1970e55025e08980971bce12fc74d80e122b5025e08987ad0072025c18a40ad850e4bea04bc1fd016203741fd80970f82369c0708dfb0e86101a04bc097015a3b7c070902e815b025c0a280dd1dbe22e43a18faa812f0a7c0fe80b101ba01641cb815105c60b6c93884bd04e2043412c87bd25061dfc04b80e101de1afc77c40978ed602b475680e50082025c82781270e8a0f3c3ed903e87f712fc1fd8e36897f037495443158f5a07f408980b1062a469c84344bd9e5a038473e431583fa12fc18a834304ba1ef49078421097a4b2c79c44bf830a41cc3c884bf028a38da25fc1fd097e18e23c8c14702a218e60fe8e431baa0d0c21087ef04b912fe76f920904e209643de90e11fbe3eaa25ecf87030e3c2218acf59030e40e2089c7ad0072044c25f8e5f212e3d041cb829f24b63b2401d90b10be242b47f2818b097a3e6418a87911aee1e4c8fe9203203649043d08769034a01ac0ec84c7012112f674590b1072e0a7c92d8ec90be242b47f2818b221e42843148051021a18e403c8059035a215418182291aee406c25e827105b6088c0619199070d35de14f8d769d173a2c7a047918f220cfc3dc814720353a2e01e80690eb247a47f2810d024a061c0aa901a9cbf044c84b8113213e1eb425f80390bca3b247f28f41021a062c31c8421029e3e6225ec03b115a023c25e92248c7300ec6b445e581ee47da25fc1131c3e096e0ab909682271eb401c81fd052a044c12d829f097e179474d803b20163fbc1cb85f11e3601ac3ab924704b209c435e82dc8be3041494b45e5897e0fec7f744bf853e0a540fe84bf034606940d885f11cbe40bc87e8edf02020e6c16d8271050a18e439581850bca07e272fc4bf034a06c48288397097e06940d685f1053e040416d8271028e07f414a8e8b0c72062c78445f187f6460c81743fb872e0fea25fc29503fa01ec02c8e5f097e3b7c87f803b0be2031c0808105205e43ec0c4910f0c7243ac13880510c52088c01a8d9122a6116c1f84d91893a422487945f1853e01ec2f887770eea4a0c3d2825904e20b6c1c4839b205e06240eb45f1853e49fc01d829f07120e6c81781890c72075c13887a305be4904363806b097a43ea25fc35f055e17c406181051f8e3bec7eb803b03123f1403587590eba1d943d2809103ae076425f8d9122c93f1e1cb829f00f61ddc9119283241e097412c833f04e21e441c382dd0606215435e8fc69f8b17c408280c3072e0a7c77d8fd7031212f47b68fe9021a3f14931833f0f213fa60889263067e0e1c9598303240e22aa25ec4c1097a3e827ebc10502024c1277dcefb1df117c61cb829f00f60b6c171827104b21ef49169283248249f43b584991fae00ec448863900d6116c25e818b0be2062482786c720a517c62f88f6c9faf1af477e4f81893e205a7b8c05f038e036a72fc0f7053e424a1fdc29f24b5096e12d8ff707f6) (q (ReplayFast.packedGroup 6 0x3b1412889fa80eb00740168075011626e203ac52b019a02fc03f8075005e0074041802d0102106427683ef0112267c045c64f044502261e984c71ffa3edc85191191dde06b40888057049a093c1fe8401011602248fc48df8b2a3c0c46b88df1236245c37884f9115e20dc28f83d31225237e19b86ff05d2237c6b8890e925f02341288ec291bf16543948f03010a020c4d386f109f222bc8ab88370bee49d433988de921f0204042858f0b4e3c0c03f8083121e238c046892f0dde35944e48251080a272a497c8af10c2176c2638976921f0cdc37884f9115e20dc28f88af10c22254165808501020c04374858f0b4e24c42ed81cd08c60e9c157827a91bf1bc42ca88af10c2237c4da82511e2635b246bd387066e0214040894f121e24fc497893b1e0624cc7f6893711ae169c2c78d718dd20c0246bc6f1115e20dc03f808109f224c40e685210332235c0c39362925f01fc0408d7111ae4de44974931a5de1772497cd7111ae24cc49f80cd017e00bc00e892f2732168c498939f89da0fbc26383d321d94e6603f8081033d35c60af855d127e15a406680c90102175449b926f0b5221246b888ae921f4e1c4a783372742157c92b88d702be243c042807f005e0074041808112664e7c2cd8931011a3a441288947080a25041fa9398a73f495c46b815f273e243a9d0d37712754e7e03f808301023f8c7498251011a251c95c89309ef70ba47bd87270fce0d24183823d1fb94e760fa83a6a7370f6430c539987b23a5a9cbc2e91e454e560428083080a19cc4fa85f727270f644469391906e147a9c7c67d0e554e3621a9136a717168c249538987b2147a9c3c6ed270b218c9c1c89d0e394e06128909c9e2702140408187060217743748ea18b4e163a74acf251e26062473a46cb9d423a541a186caa6ff01fc04182d526c14df6394828aa6f701fc04093798b42067a92bc07f0102495a9bbc5911e214dc6376935083231c9c3ce81908d9701fc04086cb1d29250e37c86f512853c8e1288d6c9e23021404085bf0b153a860418f111d4206240c58f229d433c4403f80831ce2061c75052578b3a07bc0ce4f79886a15ba781c0850102164c46c4e8589f61482495c5fb04a210d433248d98a1216323a6c72903391b2e9b883071e063de40c68e84825b032446c9257025a24ac01581431fda157447b894f13e20ba40af83490fce1d3436587268e9b23644959257025a032401581430aba23dc4a782e91fda1d344f853758b4e15c29b9c6370dd54dc603f80811f963c3c0c68e8e92570d7c01580c91256050a9b7c89526db1d3c3574d6d810602041a68d6d09854dae33d872aa6c31a0414547e390f21f8a443c88711293f3644a886b0c313c4603f808301023a447e6818d1e21413e43c8660825b03240158143025a0d7c495c70b0a8a1cd2186d04f0cc104b692b88d9025a0c349b088d6861b2364495802b01924dac0a18fed025a1bb443187270fae1f9c1a4815f061a24ea9b5c33720e53fb604280811fd94d8637c82e926c10c3637c830ca6cb17ec30d492ba4ae032c064838726ca235c49586ed10c61fc41c781cd1d294da61c693678fe6227c38e53658dda236409682e90df20c34793c8630fad3a5603f808112b3256474a474d825a1d32753c6f926c125664ac8f2703163a9a7e8c7df0fad3a5674a8fd0a6c701fc0408fcf1d2606347895361861a1c5c9afc211114d4d7603983a68e9b057c1a4874d0fc14d6e0fe87368e7b057c39e535989e6124a4a8c03b00d649cc44848d992a2236492bc07f010205240cc4951925200ac0648143025a053c4a8855d12be1be40a4871711361f548399257061941ce17383009d3b06340c38e9ca05341cc4494f15a3f6147a76cc6ed0e313a5678a818d1d2925660c381891ced25464a88929005603240a180cb070e3b644ac4fed8a1e17342c74ed9830a0324015814301960e1c05f87bf03f1256603f8fed1db20d844ac4ed99db2062481449599fda01fc3df895903aa3a940c58f249fdb02047e78fed03aa0d843df8958a6af0a8c106823e8fd308148e787e8a6ab013c05353538da21b5c29b535184a2225c91d8346842b084c10a86eaa69f1bac10a835ca69b01ec1478776a697081411f5349822220229a3c59524c54d1603e84a3102d4d0e07180ed1b354d060e1835302f54cfe080933d837a036a99dc101267306fc06d5337896e107a99ac29b04fa4cce1038266a5f706f497d53318bf645422a6c61d229e1c5a1dfc5110a9a0efc37550898a1e4222997c5fb0c31362e0288d8aa65b4bb406d808106b926ce996897107ae26ca996c3d907a62622995c45f08ba39e2994c6ed24a7494c89f53218582459298fc6b1263b1d3c45153198bf217f45e84e9b9d36102a3bec1250efa01aa98bc10301ea39fa989c3bf0c8a106a988c03b08be0242986c56d08754976139925ca61707f492ec08f24ba49aa983d2030ed20242982c1ad0222059297dc29f070d4bd6939808ea5df218445752ed81060a9406d52eb8b2e067a974c10b022239aa972c11b0ea54b8e39d87589013015c40452d984e64b3e0fe926aa597014401b52c58a924ace0e0811502854aae2a09239896a107a908c4af247104de0d39211026d4aa60e18353054a0e1a94dc3530f914a661af824b06ad0b9607b80a685bb0b9406282dca52f) (ReplayFast.packedGroup 6 0x165c0d04a0f89aa4c0c4144a039006206a500d18d083527ee25b841a8c87190c9a549eda04e091480b49e988f227961da845093b704340c581668b0316043a949d9841e08f24e8c34304e627640b28005002627424ecc79724064a0c3b48257000e023a4ebc56d02d5275603d80791c420d4c6f449d1851e49724e5c51113930f0c37549c58b0645c22e5c595088a172a4e0c1ad0222061c94249bf83da1c720fbc1f709ca17d24dcd17b137126d6259866b0786114a4d8c1e1129526b621a89ab912a21e432f47e58fca21242b846638cc6269e43c8846930b018411f802d01b5256e44e88670c312106174815f2365063e2b88841031d255e1eb932e929716742fa4943865a473a4a0c70d06ee1cd249fc50f0b0e48442a8493787aa1862499c1bd25d924a61eb91f6924b1b5c28e86189247208c43649218c5a0144906491d811a246e44a882108d5245e9008880921f17f432f4903803e4b42476c2bb04f5239e02780aa8e0b00e410f870491af381c833842520d11c1619b80390e0a235c380870491af4dfc32a87248e0b00e49bf8705043e194a382c0cb005a08f401c937f066e1c144a589090d72283a382c03926fe021403f80830e0a235c47384050cf619cc481828b0bee0abc35888d50c35239e06680cb0d55235e4a1803926fe033406588d70e2e227443386ab010a020c202867b0ce6280c2fb861a91af032c016823d00724dfc19b80cd0d721aac042807f0106101433d894105160abc358927f11ab21a44424705819600b411e83371422253c48686b9845a41c22aac0391252087c2aa85632652257a2aac95b12ae2554045c3d7231500e601c808b12be1bb4929892881170cdc00e802d0e021c940458555019a032c042808311aa10143554555803a00b4325822280eb07d41d140398072159401c925711ae4e1c19b892711ee01d42cd85551e2227c22aac92724ae23dc174815f205e3c8c50d407580fe02044de808d26ee1ae44f84039a70e00e419b88d705d201d42aa8f0313e2249c03f80810e0a4de447b4705937a01fc040808d0d73057c74945558b3e155495c8a1a8aab249c128859f1e0627c403f80811ada057c0cf88f680eb4e1c01c892711ae0ba419b89cf0de201d438285550d72286c50f8a01019a02fc2798083011213344d148e38dfa17f48ab46b9810a020c33c86730bee18348ab86fd142115569c3803900ea249c46b8337010a01fc33f8555092616542d189f111ee057c9cb86b88aab19fc4e78705124e021404186bb11aa101450d85550a3e0f1c85c862c8aab20d443c855491ab007401682228aab09442aa86608e0b021404084f709f63d244f84075a70e00e419b80748d731a3450d45558bfa1a4c508408984a2426203ac9bd139e280406680bf005e00749cf89a280730cdc06680bf00fe00bc00e807500721ae42aa88e30e0a3fb4392808909da0fbc46a89c5130a27944d884fb07a6147c76d882f236e15bc22f90ec91ab0cdc471807500721ae42aa87050e4a022406680bf09da23544bb89a7098e176c42d8d8d10c5238e19b807500721ae42aa89d5137e2356378807f010224c40e681988aab0334064807f0106020478185a10aaa067448e85d51dc63fcc84d834304e643941cd90bc8d7300e403a833711aa3c0c2aa86b911cd235603a88d50aba239a46ac03900ea0cdc46a855d0d730334064808113a2175435c48d5866e01fc017801d1fda1c0448e89bf0e4a25f42b589ab011a0f4c1f78eda8ad71654487403980ea033405f808500fe00bc00e80810b4e00e47818fed0b16235448e89d511ce26fc2ca83ef09da26ac4be808d07a6131c777403980ea0cdc380856b11da238c2ae8933010a020404180390ada158c03f8e930e4a00bc00e891d11ce276c046840513560fcc33c893f092123b647188ed0aba2472476c083010209442ae88e702be3f8a471c55d13a115ae19b893311ae04b406680bf01064e642d085a30ad6238c27888ed122e24844f289ed135a09442659098922f033405f84f1010a246c4918925122e132c21a90fa92370ba4042808304a2425c128856d1ad923b60658085010600b404089cb13d200e4378856d1ef5238e19b87010e4a0074016808a8ad74e64394833700ea24cc46b812d010a020c040865d080a19cc01c87010e4a18dc2d380cd0ad61b9498985508ad70ba44e889d913ae15ac37e88df8bf21bbc8ab48d5810a02042cb858a80eb01d419b80bf0e021c940f39227074d02262d1890e80eb1c042b183370a56033406480890baa020403a88e3138a246c4e046b982be3fca03ac12d066e235c04488d50e4a14ac06680c90baa0ba4042807f09f224dc03a88ed13ca057c46f8735121e0d7c49f8729069212443f083c7222d01d637885a9130201d44f684cd26dd01d649f808500fe00bc00e86ad0c9e1ae41f9849100e924fe06680bf12771aec279493780fe3b8c05f8083213609cc91390bc9267032c016823c91ab14ac06680c90baa020449188d51242246e0af85a91fe5022619b8085010202246b8858c9227132c90d490f819a02fc042807f005e007448783f3091e125436084f2921f033405f808500fe1a0c327935891bf261437889b107a63c52044cf0311ae1bfc174807f005e007404187290b2a0fbc46f8985124623b44e289b107a6023437884f9272a))) (q (ReplayFast.packedGroup 6 0x109c2ab8deb01a6033c02e8e510a5214242ea4deb87ce196a466c4cd111a109c26084cf00ba399c71e91d11b8e042c02e8061084e38548e888cf02aa426c0d39363053242ca446c423084e130426384cf025e018402e8029003622347338e3d23a2385472988cd0a564e7c9d183ef272e4b5c3998deb116639229d1c05d084e108c729852727431cac9cfc029003619fc33e83f0a72f109c02e8dc723a2399c9cb815521354e5e0d385690216270409a8deb0f0a160c40c93491cc1233602e8061084e38548e8856702aa371c84d810b034e1a4c8598053060e0a649058327080623329b1c05d00c23854029920b060e42ce3998e48911b108c21384c1098e133c09780d3019e0174012888d1c66394485993790baa14ac28393631bc605f49cac5a10a514d8e02e805f1ba201849b18e0aa6f314242c98528a1670174211805f084e37442b381550a56150c6fb8dbd034e042c09a8785103242cc2b489c11bc6160c7269349875e10ea859c05d00be37440308e0b019e00949b18de30ea63dec8599348a6c722cc9a4c7331c7d4c0e0d69348911b22347cac02900363e52976c7331b754b8e3998df4a5af033c012915f02f946be27d851f105e46dc2b88187024942f62c9872aa167014c1838299118204da446c88d11893e6e183920a9b63241c6d98d95031236c2483c9071b36062c6ee4907831a061c6cc488d8052006c33f862507e1080e0488203024d102602e807700fa231c6d084791c6d0c9e4048557119104c614886bd1c4504be193813123961c8c09784090ac62232462c5270e55223606880c100c6018402e80290036223471a906921d20fcc327890705c63f8a446c05d0052006c21384231f2a38ca204c72300c60174014801b0ac615744e9888d0c9a193c204488d91fe25a406880c100c601744fe82e30586388c21390b6881327dc1f9840305d743a471a412fa22e24b48e5855d12f61bfc2b1897509f21bc44c18723235e2314193806300c2017c02e80530052006c47c8f9b0c9a193c4c7898907e608b42fc90691c0e3e3c833840901d604bc446803f05d64b8c0354f9b8262472c88b892d11f21c8c4b080d10182018402f82e313360b0c82e8f9b217a0c1c39990b2a5a3017471e525d80ba371a78dc017000e3c6a8e8c05f00ba376a8e5c33b236523ee4fb90e511f5285633f8679142946be02f805d10c21774788c1cd02b104c619c8563026246ca506c03f00d60f7c400875891b717e430c43d185aa0e9a098c131064e00a400d83d11b7a0fcc325864f0aba283426688db1399283603189d313ee100c7a848db941a277427c91d1235e49d21e8c13100be01744c189750aba05644bd81cd239504c692e803d00ba017c0ac81e7039a0c9c075806300a600a400d81311e22192c1f990e9118a260c4ba806b11b623e44c487590242177488b885b125a47dc11383d10e753c4692e8131064e018c014801b1d8625241f990e91e2104c602f855d007a0c9c075806300c2014c7c7906920de127421388c500d625ec7619241125a04c48e2922312a60d9c95fc73320c94a160d38816a4bb0c9c06980cf00be0174014801b24ba25d42ae815903ce236c88b91c30dd21e44942894907e638ec7198de10baa26cc0c58f490b2a368423e872aa50b034c06780c100c2017400d8e131bbe17540c58d9d014a028c2ca8f5ca4bb0c9c030805d0052006c92e8e071c660fcc7618948a4bb0c9c031805d084638d26dec0631b7a109c2148f5a9b7b018c02e8dbf084636f2874c427085243a24a4c949120e23fa906c029003618941f9512b8e0e0ccc3924e6780c6017489584271ccd480619c91b38e021c9288cc6850e55241e32788f9099a241a88bc707065e240277dc2c307292526325864f1df6445c2668949045a2832756c3ab1d593bee3258efaa22f24f411689f6a1cb24f44fb822d11fd42e606980c109da46f4851c0d3018213cc33f84ec9c8f017c02e8dd9060e391a84dc05d1c01425e0858808a12711fc3954ff38b42168c1f749ed93da38027f6c5970e553dee030805f06fe0bd41944f238d82477a788c8f91df724b4116898e9203018402f82ed06490c9e38085630aba0cec39283271df523ee0318061080642122bcc06300c21814323432781a6033c2ea87010182018c014801b0e4a3c8c19384f321ea15e447d83f31e2223f420188f891f7017471c806321ea43b421288f88af3017471c806321ea017c7d680d10182014c014801b048a42ec16f827d050609c414290991dc21cac14a803b01be16542bc857b07de43ec7f890ed094211840d69178864f034c06785d51e461c0439280c100c60174014801b004e193432783f311f6088c340872b0b2e16542bc84ed014a43ec87a8e3921da3b8425083af064e037c7564327845a3dec030805f08061ccc193893491f700a400d83f300c623f447c88fb120a240420183d721d13f8e031805d1c6a091485b4f7b80c2017c4bd89751306263c4c486fb0de213e411685f9125a0c94173888f21253c8e380872501a60304030906d09e613b436091bc9e271bec95f91d09e23192c4824efba2023b1606980c112753b0e030805f06ee0c7a2bec0d3005211bc2be84509adb1d744058427081600240354d6583523bea39cc7390471287e8e3838e93b703940d8818b0ada435c96b89da9423) (q (ReplayFast.packedGroup 6 0x3d1e031805f1e0e01746df8f57036a127c075805300ee00ec3bc877522f220b43d2918f09b207747a386ad071226ca7abc06100c63cdc14882991e8e3d5c9d6c3971ecb1af44d949e981a6018c03b807d1cf627a47b2535384a244e2976c06300be1b9436f8550a307460c2f68f509b6b039c6da518381a603048c1528188fe3d426dccdb925023d46240872a9b73018c02e8db91ea2109c7aa52e78fda16da940c06325ce4a047a852e780ba36e2940c0290036149c1f7847f084e3e54881510b8dd21b8c2a850ef8ea2147a6dac1111b6923262528053036a14c446490d381d20914148881710121d5c0028068a197018c02e8e5aa16707f48b3448181a60304240939f09dd42be2cd83ee9c07006c30f9224938f018402e8291051e380a4d9c0d101820b8a4d2c9b3134a0f544e34f7b8e1a3dea7bbc72b1ee7034c06086c108e213ba7b7c02900360fcc34183ee9ed340c4213902c9ec340f421390409e7b442c74590ca9e3f13bc341865a9e1b00a400d83f325ce0fba4fcd0ed0bce43ba30fc6810e5510c61e3889d1146219c409861f08621bac349869d05ce27f44fc888f099217ec4d783e713e536ee18391109ab7018c014801b1ab636ec7b38dbd1ed61e0c8578d5b00c601746df8dbb1ece3dac7a887231e1a27fc2148dbd1e7a155c1f389d31e3e27ca79ec0631ed63e546de4f0d9ab6018c6dd8f671ed63c346de4f1f8dee1c5c44e889b10ce20e49a986189b77018c6ad8f690bce42bc6ad90b300ba018c6df80611e6e034c06084f30d8e3cc47a34d5b81a603046ad8427084a36ec7ba8f631eee179c8c14dbb9ab636ec7628f1e9e63091447f4f1f884a109c7af80290036009c8698f949b77356c21284271b76179c7af8f0d8ac23e526ddc06100be014c7b98f3d1e1a3d842f985ed1e623dbc240846d1b763c7c96b920d8b0e14947ca4f6f8052006c6e2c56107dd36ee08881a701ce116c23684831ede3a042508db5831240126adc05d1b8e42bc02e8dc51ab6156c465852b00c236d402f8daf1b72014c7628dc3093a05546d980ef026e4bb26dbc05d00c236d406880c105320a446dd92811b6d07fe10081ff0e91356e02e8db91ab6478e0aa8db29ab701746e28d5b0bc2179c2b08dc31b7a4974906872a9ab7017c02e8daf034e01846da8dc51ab642bc06980cf00a604bc46589d30baa27fc2b384030a5e14d420085090b2627dc2948709275a370c92e80ef0e2e2274433861f0dd60b9c399888f1b76080414c830723c5187e1e385f70c3e18644f953ad81a6030434984f2a15f01742eb8067215e4eae6e193a99d8a49729d3c80b24421e24911800d02694e96851872a902b205445253a38e564e5e06880c10d86196c34282dea33f034c060919ea6c701e48a9519f87fe13ca88dc299256942be03380d3018242bc88d84251eea3d8c8c1c4ed2146424a88dd0af2167018c7b550af80ce04bc06980c100c642bc7b384f300c2018c79b8f670d8e3d1c12290b2a15f019c014801b004e10947628f5f215e434e293862907e245ec11150b39216467c38e50af884a3b147ca8f5ea10711bc1ff4ef588fe0ffa74cd0f1084a43e26f5d0f50a871094876406780ce018c27e805d1c6a43a421484cd025e150a502c52b0acd150e03190f90052006c31483f307e22814462406789fa018c02f80671d323f02033c543025e133426784c709fa13fc2b381550852130425d80d3019e018c77a8dbd1ed23dac79585270baa15a46f58067002a00140888f190b063d9421d881b103e49043b69083012239ea033c0631e56069c0308f3700a600a400d8027200a39ec857908300ce18a41118783252e234a857c06100c63cdc3ab92070e861ccc7ab508380c2018c79b801b004e01a41228f47209718a41418222a00b01dc01d80910ece1d8c920920f102e01a411481329bd7018c0c290051cf6062478c85831bd60f9c5028492a00b030400d8fd59c92029277ac543025e133c26384fd09fe159c28d81550852033c0608063004a006c01e810b1d32412c88d81a70a4a149c1018ef51faa06140c380a5200a11e42c3817c9fab01840319083007a0344093877f0f021e8c3ae81d725e20e2492d90d2840706341014e9989fe150c09784cd098e159c21480d3019e175428485930a5237ac1f38e67940a1caa724c48b0e5537ae014801b136e0fc250aca151faa062c7554a15831a061c74c49b78e561a0c33e89b6940b19fc50a8a1d140a17ec4ad871c8a8714ac27f842909fa131c267806300c2017c014801b004e155c2a183f31b7a3ecc83a8155021640f445487850f121d943ae92f1218a392411145439bd610a4031911b223a150c29d8621215d3926138828311223bb26f5c6291cce150c29d8623215d3766244872a939b165496b48cd917e205a463c5070b3e460a446c6490e1e15e209bc307053204da27fc4cd098e13f402e80631cb213fc0308e0d00be374c26084cf00a605546df8df90216069c463920b060e2232463c06100c601747068299111b1ccc72044ff80ba018c03e8079118e233c72a8de50cfe160c96b44fd8982133409784270846223450e871d113a22944188861119a37ac4e6919d0a3e177427f84fd09f627ac72489dd00be01742e68dd89c93069c09a878d101e104431786589bd7131c266888d136e167c466812f0846) (ReplayFast.packedGroup 6 0x483c3d18785245a018470680cf004a01ec14a81fd101249ac260833f03b205ec0c38de4902b01740318df901a603042768815111201040228da50906392a444c45b0eca0174031805f1ba6042c0308e0d00a614cc6d284831c9611cc41d8e551c3a0eb43904533831a14ca41dc0c1003609fc051481588b647a43b2805d00c6017c6e98df9021606142bc8da509062224725472180f607f439d4579808214ce0708090879b1dfc3c942018052006c2cc90ae8033017403183cd1cae006471a84d101a6033c0608029004a006c2b0856502aa08042f085910b36167472c817d07de11440528de51c9639546d2804513b50806268805d00c600646fc83cd0182006c2fa872b0b4e3dbc7258201030a06346d280a50d0e028a100c4d1008a017403183cd1cae03bc02f8dd3034e00642eb810b00c238346af805303b21e8c3bf920f024e22ac27c83cb060a0c2429b883b107e223c45282010e3a234439f442d831a3e821e6d0cb00ba018c00c85f31bf20f342164471808210be0708202885b134402e8063097638d40688723085e204c451871d143a10b4198890b0be225b41618e28885b017403185e71cb21c8c06080d309de166c02f8dd3034e0184706894d060e39047458e2901da380c3958da5008211c21e6cdb3003314ac02e80631c6a034c060801909da13cc86587231e46159a00cc05d00c638d40aa8df90052006c72b88150bb2006439187210ac60cd47ab83f30af223ea00cc05d00c6395c2688e3500be374c0aa8df9102a176424f852d0a6603bc0d3852b021601847068d5f0ace27fc21683c7008a3d5c38b889b03fe00644fe84c9135e167c29485090cb6034c01491a508b21a7432c40199196014c356801913e619244fb90e511fe0c0c115920a80330f541e684d9105a006240ac06300ba14ac06980cf1cb204bc03385d50ace27fc28485930dee14a41e3842d8e2e205421644d19192356c9d484d1119236f27b3c06300ba3d6e6fb8dfd084637e27abc06300ba396c72984231cc93d2e2118e109e8f36a42118da29e6f389c2118e2c9ab723242688d5b1e8e3d2c02e8dbd0be638043918f370e563d462d38e669e973d1c46484d100c6017471a8e331be6108c2f98e389c07380c395447181a60344060806300ba014c01384ef08b61a1c33c847104d2395470e84a3052a45e413982df1c51380e06980c1090e380c2774f479ab6169c0e684d111923cdc395805d1b8e15947334f45839a01740298f1f0ef24d0c0708d9e9e3f0a4478f4f3b894a06ac2eb92e6934b034c06084ef0cfa269279bc5ed1b79370e02f805d1ba2108c6eb4dbd80ba36f46e14e678e52399c2fa4f1f852a385a6dbc05f00ba37442118dd71bb617b43918f049193018c03088c91b6e3cda782ce670e5536de7828db71e3e3cd62f6872a9e3f36dc46480631d8a3daa6dbcdb7085223240318f669e170c1c4504f059b6e10a44648f0500c63d9c7b587231ccd3c166db803f085223242688d5b01a60344060806300be014c0138deb1d323ea43608f731b7e06d427790f3205a116c3438679090e128c07382691dba425414a917904e60b7c85b4e6781a603043608f1e9b7f17cc8514db7919213440318f5a93d3228c38e49df8522454a464c9e9084e10946ad84d100c636dc6df8deb1d323b1403090670a62138c2ad856513ba23244ef8dc18e3a1ad698e86b49b7f356c2688425084e27a46db80611e6a3d8c6df87230b36156c9d188c91e8936fe7af8ec51ec536e62d987ed0f1936de02f8f049b6b17cc81549e99ab61344212842713d2017c7828531094a034c060806100be014c7af8f051e6a3b1427781b50bda1b1c7018f451cf201dc8694db38bda0ffa4f4c4251ec6134606980c10052006c4f484d107de36cc92e84271eea15842764db3803600a426887829b5f23141f749b780c2017470880ef1bd9134626889b70b3636bc7a88f749b5f356c4f48db909a226dc6d785310bae129402e8db51b86370424185f31b2a36cc0708e669b6b36e43918d5b13d213444db8daf0a6206d42cd84a500c24e8c6da8db7090611e479d8f4b1eda01f46df4db780c2014c73f8e6f1ce611b473e807d21a536d6252845b0b3636bc0da8723274636d427186290cb536d66db8f4a9b5f166c02f8f511e1526de2688d5b13d212946dc805f136e36bc7628f0b036a36d473f8f07891239226dfc05321a536d6762872308b636dc7a593970e56018479d805f1e16116c0678053004a168c2ca815502fa3cbc6da8f1c9b6f037c01d80611e76014c00d8027052245e41388629044536be9408f74936f01749d544d19ab627a42528db900be01742138daf1b8e14c46df84d10bb2478a268c05d1b8236dc02f8daf036a116c02984d10e8e03946ca8489136d1d1e3a384d889a313447334dc180ee01f46ca84791b81399e02e8db700be36bc0da805325ce1de26dfc9e9084e36e402e8dc70e46356c02f8daf0a6200a400d83f31b7e463c29393a113fa154c4ee4dbf8052006c1f985271b7227a402e84271b8e1c8c1e384cd1ccd27a66dc8d5b00c6460c7b389e90bb2055479549e980c601746df8f6b1eae1c8c02f8f07036a127c07580530052006c7a389e90ef220b431483f108b613648c7c6ad0cb53d1e0318f6b0052006c0aa8f2b0f06018c2d3845b0b2a3d1c73d84792419))))) (q (q (q (ReplayFast.packedGroup 6 0x3aac06f830906d21d9c0478271079510de28d83ee87970344060850286d30c24031805f1f0a042c0309011007a1dfc90781270e86146c81b904d1f2a3a2c81e842920910c260318eab00be3e140858061202200f406880cf018200940c28a1502f60cfc1e5903703660a6418387430f161fac1b4838905b609c413e830920310f2e01280cf02f60cfc06880c100c60e5c9a0901925160c260308063202207f414a80df00ee014c014801b24d61ef4941873f0ed6224422d83c9209a1e0c81e430589a2018c02f810f1f0a042c03090110032033c01292f105221d5c92392070e8640dc182818506123aac50a934102f6406419f92d88613134400c810f00c60c140c2805f1f0a042c030901125e21d5c90387430ebe1f4c148824501d2030400d80a304e20b141c787f900c635d4393430580c6017c7c2810b00c21314808410f89a2006401e806300c2017c1e58305086e0c2405b81a703523ea47c98fbf1f3e10a446492f1048a3ecc7e187570eb21c8c8ff91e91f2a146c0938013021e08dc753856113fd0c2600c84d100c6018402f88fb21023efc86892f1048a0a4445f830891f7006426880e7007a018c030805f085223240ec87a324821dfc48592f11f2641d447d90849217018c02f90c521aa3e7c47dcf950216146c09348e980c601847f19068886f10dc41c48d3a4621caa21bc8d3119200642148437060a1344073803d11d2042c0d391ec9193175c46448e980c6017c014801b1f663f0c3918ff32745234e18283cb00321344031806100be43d48408fbf0216234c1c483971b76499a469c06301a2030417186bd225110de18283cb00321344073806300c2017c02e8159086e234c8408fbf200623a4982833f11f60e241cb9293222123ee01e805f00c63efc030908101ce034406780c105b60a0c99a82711de642a4047928725624442474c10b007a433a469c019085222242b0855b0aca238447288f5117b13e437b90ef0e2d18e6418851e886f22f400c84d101ce033c029802502fa10dc214863911d222242eb88d30356127c98a463980c6018483a8639210923a6067802502fa018c14c829511d24d041cb8f65215523a60319105222618e64b685b18e464e8a21bc025019e05ec19f806300c2420421b8299052a44449a090a8886f018c030908101ce00f406880c1086e140e19b82da886f09c4141827d1de64c2c8544309834e042c073803d00a61d5c3ac875d240e205c8f487a51152049c0ec852b0a36175c2d6812f0acd0c161e5801909a2039c060806300be006c0c2818d030e0c147df8ef32006069c051827124b20094067817b067e017c0318fbf00c2420486888fb25e2091495a87572222491c9a092cf21510c16268818d030a006407380630182018402f8053003610a447483051f523e4c7448fb31f86029405184890e4611e413893a31f7a3e7c47d807d09364bc412287570ebe205c3e981cf05890c160128185019e134400c842911d205f40c680630182018400d83051d7641d4052848b12da1caa182c1a709a2042c0678185004a006421488e902fa061c0c680e7007a018c029890b1ace3b747768ef70e4625b49d18ecf11f64bc412288a1256a1d5c3ac8309060a3b9c903934111523b1c03d86390e42205c28184370c0616c24b6c029003616544a6c52707dd242e060801b014a028c34380cf004a46f40be48fb80c600941488299052a43049a0909091d3061c0c280630182006c50a8ff91e0e0292469c5610ab6159447088e511ea13e437b883f8a6e20fc8434889919223aa41cc05f00ba05621e5c3cb034e017c03181ab1f8206947bf85e700be018c06980c109da428c2798fc30a7327341ff43cb80321344073803d01a6033c0608063004a14e427684f308b620e444488e90b3e168c2ca847f02fa285445e88e111f60f2c48587670a663bdc3638ecf048a234a485c0e7007a018c02f8053248201a497888ff1f861b1c7cf48ffa41e042c45582270e7d23ee06880cf00c6017c7768fb31ff214cc08592b10ece4414907874291d3116c03183ff0d8a00f477b90d50a66234693992f09113034c06090a320ee13b241cc0d3018213cc276801900c6134403088391d7612141ff90849073017c03180611f26042c06980c109da116c85180e7007a063429982030ece1da428d920f0f4a22a40ec852b0ace04bc2d4872b2172168c4744815831a4a842994539911214e4409c5ed1c0514e600c84d1007a1e843b284bb00c601840298ee9102a22f42b0855b0aca238447288f50de213e437b87171146226c4098839085614e41e983cb021614cc39d81ff1d7522262eb801901ce076440ac0cf030a009403184d1102a28540be8591031a3b743958ef70bce1c8c7334815830a030400d80a50b36380a00cc06300ba134402f8e351ba6042c00c81551bf2069c09a920f0f4620544448e570bda23ec07088d091f717b42eb805d00c6017c6e981a703b20634468ce031b4922262eb805d00c6017c6e981a7021604d490787a3019e030400d80ef03b206140c681871b4a379405280a31cbe45ea40ac05d00c6017c6e984d11c6a00640aa8df9034e042c09a920f0f461e1440a8e5701de23240ec8185031a22246d248c98bb2019a444c05d00c6030400d80a304e2222441d8e1c911303bc02e806300be374c0d3810b026a) (q (ReplayFast.packedGroup 6 0xfbc22d803d0f0a1d942998f951dfd080600c8427084a03c426880cf004a449439182010b4616542cf817d0ace3ff429589c1030e23d4470871d09f643ba100c0f10032109421391250e46018483c81a701ce134401e810b01a6014c01482010b2e16842288567223e14ac03e84a1075e22a440487850f1a1cec4078231082108060788019084a109c892872300c241e40d380e709a20304029801b014a3bbc03b818d11d623d438e88a510c2176c2528531026e434c88493ad219104c6213842502aa034c0678029004a04c42c8859b040216742f0817d08a241048918ffd223e14c42b689c0826315942b085d7084a109c0aa8131066e0c7c20493a32249102621380d10052006c1f7845b27464154204818d24b63bfa204c1a701ce00f406881d90f42496c3b285331dfd0c7e86e8f95219104c62b08427084a04c40308245211a3e5483c41318ac2109c21281311e1a4492098c0e9007a01a43ac91e90eae156c213842502aa042c03080530ed622fc47e9079208210041489284821f0e542ef88610fed03c600c84d100be017400d8027021e373c08581311c72108c24e92d11c6613f40da853101e2388c18f80412096368218fc05d021e134402f8dcf021604c471c8019093a108c71984fd036a14c40788e230a721e148f4883925a23e5402e805f1b9e042c0308e07019e030428d8127030a15840fc839b0aae0c7c718830712690c9e014801b0f0503c602e805f1b9e0184703802900360a440788809064e1024361c45b07dd13f641c810f00ba00640988e3900c2017c71d85e909fa1b0c49e8733063d1b0e02e8e3b00be373c0308e07060e1ccc7184539821e017400c84d100be373c08580611c0e1d0c71882e10e6638ea098c0d3018220e42f984ed00ba043c71e88390be6034c06084f30a72368484181308a73121406987d88263006402e810f1c6e128403e845b09a21b0c7198045075638f402f8dcf0216018470380d30182014c47d890b1be636fc2f984f302621b1c29c8e231bc2038c0d6927c8d87017408780d3018223a423f86c309e60ffc71e490b80c2017470380d100a6009c40c87650e4210f470c865d04d209c413e809301c6388a47dc04100ee042c0d3853301c21d9c3b1920f0e7e205c117813291d3034c06084ed0d8717cc41c43158902034c060848309da0896100872a821f006406980c100c6109c08780df01ce089474c91031dca40cc24185f309d9089608780e701d2037c00c8427044a42ec7658315203d089608780e701be006421280d30182089436384ef09e61b0c2418db48d8717cc7524225821e037c00c842700c637ac7708287044a1b0c395422580c600642138deb021e037c77080e7044a3da2143c029003612244a6422581a2030400d82e305be079c1438dd90149043e00c842709a2018c030801b004e043c1128deb20da440c97890bb1f2a18a4293925f04450896268810f0032109406980d10182018c03082251d32419c97890b5119b4a34363828511833cd427942258052006c24082250c52424c1f844c58902034c06086c7212613ba112c0d3018200a400d822521fe11b4182cdc509d9089600c810f09a2018483892f1217e017c7d7810b007a01a4029807d09420ebc11287850e86439c18290331156069c47f822924450c1606980c10be60e6c27684f3060a1b12112c05f1f5e018483880d10182014c39d8721044e089484e920b04fa069c0d982db20660e6c873410f8032109c268803d01a60344060806300c2017c02980270eae1d643fd8765021e3a648388faf220620e42f9810b09da116c236848321fe3b9425083af087a024c390865d04e209a484e410f821e1314460447588ee11d439548c189a20064213805f1f5a042c3ac91e9007a1daa262c10f1072034c06085f309da3bd427942e1836a14c409a410f8eae481c00c8427084a134402f90ed1f4e042c08785f313f240ac29888a8821f006421284271d8a43b200cc0630032043c26282e121d23a6447d90f485c3018c26290f909a2017c03184c51f52042c00c803d05c21dec3b542e1898a0064268805f00c63ea4085810f11f643d407588e90bd243dc0da849f118217bc46690b707360b8439548cd80c601848348053048a0a4446648e98032131403184d1021e017c7d488fb21ea03ac030906900a6242c87b81b5093e252485b88e905224bc446687569293131400c84d100be018c7d4810b021e23ec87a80eb121643dc0da849f1182018483480cf01820e6c17081f9030a25a409a81330a560c0c462802900360fcc4a4856692d30064262806309a200f402f8fa902161e148f481270a363e52460c05f00c63ea4030906900a60c7c86f8299060e2304905490b898a018c087805f1f5223ec87a806120d2169c097806713fe242c4b4835f060e0c7c49e496980c642dc0e690df073625a49b383929217006403184c5021e23ec87a85a700ce0184798906891f717cc762476b9f2a146c094431581a6030400d83150fb1140e391802900363e54314852707e245ac32d44c582aa043a1b4c2c107290c2688e842922510b8606880c10052006c9cf82e10d0e1a141f84305819e03042d19232821f00642688063021e40b4182902306120a0c1b443cb902613b21b4c06301a2030400d80a3014e168c826872b0d860b7a184c063007a) (ReplayFast.packedGroup 6 0x100422d87c10cf209a429c8e011ea237fa29cc06100ba14e47828e148a730ebc250805d00a623ec7a28dab0a623cea27ec06100ba014c7058df711f6368a200c0d30182017427789a507fe394a1e5c1b50a6203b4148880885930b241d2d05901a603041e542c980f201f403b805d1b32369c2be8f771b590b1e00c800f058e01741018f37052203c40aa8f6701da069c268810b00a6100435682c91c9e0eac02284fd074a0c7c11381d70e4206140c68e2110763d1a1d2c05d004e01ec4618e21208e0e9227ec2c7052203b4068805d004e0e2c72284fd00f62754710868d04dd13f602e8e4f008a0eac0d382c70216014c11391e90e4238843fb8124844f1e14113927c8593006400782c700ba080c79b829101e205547b380ed034e134408580c100a6009400d8423093a23241648389071638fc46781d9030a061c6f193411c3601ec0c687471e8e116c05242c9852203b40d3805d00a6009c0ee87a30f4e0c7c90787d300f601e43a182c91c36378c71f82712535100600c800f058e01741018f37052203c40aa8f6701da069c268810b00a6100427e88c903ba0c7c19b88c289fb0b1c14881551ece03b40d3810b019e017401284fd0e860c1c3c5920f0fd61e8c6b281d7067e06140c3817b1bd113f602e8e4f008a0eac0aa8f67058e391419b81a70216017402988c3063e075c3fb84fd1c421c8493e440180ba003c10180191e6e03c40aa8f67071614e424e84a50802391229cc05d001e080c00c8f3701e205547b3838b071214e47a382c7052203b40d384d1019e0304029802500361f6421188c91c7e233c0ec8185030e028c6f1827102f64d0419f8e1b03fa49ac941934c919f069c085805d00a61e8c18f920f00f601e44558e1b1bc6230618192a88fb305547b3838b058e0a440768f570e46069c085805d00a6393c72283ab008a1f6418f927d0e4238843fb81d90bae08023fbc05d004a06140c393411bd11f6646782c3117d08060858809102e14ac3bd82008a73006400782c700ba080c79b829101e205547b380ed034e1344085805300ee01040c6831f03b2075c464838b1c9e39141d584fd102e23ec3bd83d3024d13f602e84a508031ccc731431f8f461e7c9078817044f100409a4203801e03c40aa801909a201741138f67034e0c7c10189b304e20e241418f47008206340708f38863f003c11386bd1ead0b1e030805d1e96382a113c6bf044d08a6362822781a6030427784f3040617b48bd420381a2030416f413181a60304113400f81e2055400c84d101a6030400d84250262003c1018315208a08a481080ad0d8e2302114c061062a403c08580d301824bc43ab920705c2410c2f384ed09e612141ff4203801e006421284d101e2055408580610406405c807831f1d3d080e007813100321094078815501a603041019183208a089e39186c7272e2302101c00f026203c40aa801909a2080c11380df01d23a8a113c30508b6055408580d301820b1c9788757240e0b8411382291d621ab42f384f2860b034c060802900360c12113d2f10eb21d9401e822701250b1e0858ea3063e409a114c03d02164bc412282910eb21d7c8f487d3058e089c3b58eb2844f09c408592f10eae481c3a1875923d21d9401e8027012209cc0c5876b1fb640ec94d901c8407003c00c842509a203c40aa810b20424bc43ab920705c21d0c82187332069003e0988019084a134408580d30182014c07381a7040617b427684f308b611fc242846f0452003c35f8ecd218e06342509004840704c400c842509a203c40298203001e4e940d380e7007a042c06880290036175c2f3856109fa089c1f7845b09c610b429c82e10e863c047758e8b1da914e607380d10182483c3d181dd07120b8c7ca8ed6844f069c0858227241e1e8c0ec81dd031a0e2477885f11d9913f62eb81a701ce030400d831509fa089e17087431e7a449a101c1a701ce04c400c842509a200f408580610406179c2b082270a720b8418a907a8a73175c07380c1003613f690787a303b20614204cf5d0145089e2f385d7034e1344085801900c2089c75c907b031a35f417042278bce134400c80610052006c1f7845b1f2a042c760908f0a663c24170420381ce00f408580d301820184276845b044e08a4236919f1d82422c299820309420ebc3b387630efe483c3fd82e1235e10ea114c0611d8a41f2113c0d3018213cc276806109060ffc83e42018a72049a098c019084e109426880f102aa030403081310812089c10088d320f108062128427018208044699124801f069c073810b25e2091414887572482481c8ff88a9080610040074201834e039c21284270216014c391820127464324978824505221d5c92088bf2446481c20088a8844f1094213803d021601841138eef1d7e3bfc3b587230f021d749d192f11da5089e213842502160184113908d063e41e2113c18d00ee039c01e810b00a613f40348d69034e039c01e810b115622a4114822707fa10048fc45398a36159a27ec18d007a042c93c4409884a109c08580631ec241541008eaf063f037c01e80290036009c314876b07e2088c3bf845b04e21d9c44842018182234a098c4d1003203c40988427084a055403182011ec24154118c5271f29080600c842709a2042c1008527050e08c417088a9025e2812118c0290036))) (q (ReplayFast.packedGroup 6 0x147a100c4fb0c7107fe020842c81674e7c312865a80cf1c8c32d400f89a203c400c8155001e02cc164820100ce08a411884d1003203c40aa800f059202cc1008067045203940438077097601742d882c70ac2155c11781ff1be2089c0da8232858f00a400d83ef1ede124a113c4d1003203c400780b3059208042b0855709fe089a114c06100ba014c84d8e151cc2117c163406780321344078800f01660b24100849d09760554030805d00ce26dc6f68e0f1b3a3854464807d050e1c8c11493a31c0908a602e806102aa37b40d3810b004a08a409a8809241e0a4c4e387a31c1207640c281872682377a114c28700ba01840aa8ded0a62384c11482930e663822114c1a702160304029801b063e07640c28fd480cf02cc03385611ede0892033c01909a203c400780b30592080424e81550216014c033852b0aae157411481a701de232409a88cb13fe483c09b88090f460a449b481dc84533dbc02e8d9b050e1caa033c01909a203c400780b3059208040aa805d0452366c143822700ce133429893a113b9089e05980f102aa003c00c909b0e46159c292805d1aba274c4ff84030a6a14bc38b822713ed08be014801b08b6131c26483f113a627f4324840313ed08a6268801901e2003c05982c9040223244e984030a6214d44fb812f0ace08a4264869313f908a600c84d101e2003c05982c90402232409789ff09760f1c4d791a50a9a27ca113c63b086108060aa805d0052006c10083f307e2149c2b08229044e39246d4422782aa0804014801b07e615842ab8229045e0fc422d810b01a6033c02e8053062a369c6cd807d09420ebc1fe81a71b3e03b414883a5044e14c440c8dab080210ea117c06100ba384418a8d9c8453006c01483f108b60fcc28d810b00c201740208229085e37b2114c087003600a41f8845b01a6030402e8053058e37f46fd84f309420ebc114822f1be24d0c23a81b503664b8c6ff422f80ba1314700422985221afc6f8420182aa042c030805d00a600a400d83cb00ee01041148e5d1c2237f425083af034e063407082c708b60fbc28d85610ac6049c100877b240e1cdc11788aa84530f2c0aa830508b611fc11484fc8a3b4bbc2ef44fd8082042c030805d09fa20546f644fd810e017402982c71be237ec9a1829109420ebc23a81b51bfe179c7628e0088eb014c1638041010e01dc085805d004a482c11383070eca1c846fa80911bde06149a08906858f010403b810b034e038416385328797055408580d3019e018402e805307960c541828da71b36367422d807d09420ebc0d383fd1b3e03b414883a5044e14ac29888191b5610ec2f384018ad217521fec30508fe08a21e5c15500ba37f46d48287079638b42d88e6487970a1c02e8e5d094201f40308e1102160a441d2852b0a620f2c2b08f0c87970a1c060801b025e159c1f39119014d0b2600d80b300520b241f880d308a619dc6d742c988ea02ca163c7670eca483c113813501760ff447d4233808201740308ded0522042c029822723d21daa101c58302f907fe0d3800f09a2042c00c806100ba014c020818d01c215e421687651192089c70882911c5902ce00780f102aa1344085801901a60304030805d00a6080c16382c903fe10040d383cb09da116c23980b31c16389c6d1829101da06342bc8765044d02ce06980c109da11cc22d81a70216017402983ab008a08cc05d80b3044e1d942998ec51b5908ce06980c109da11cc02e84fd046636b227ec0d3018213b422d806100ba014c47d8ec51c290f2e0aa82c90802042c2eb85e70ac213f41d580450796269479a43cb834e017422d8473079602cc252842d1b550f2e030805d00a60f2c70288fb1b3d0f2e0d3810b00c20174076842d1b3a0f2c6d544fd834e018402e8e0b1c4e394414880ed0a621294404440180ba3804119cf7301a6030479a84ed210613ca0ffc019001e0b1c164820301e20554268810b00c2017402981ff080212841d782331c1637dc7138e3f0522069c0768f9a8467042c030805d00a601141198ded1be237d414881b30e860c1c9058785268647a439084fd1bdd08ce022810b00c2017402981a7046638947028743060e0a643c2920b23d21c840708e171b3e13f696f883a8467069c022810b01a6033c060806100ba014c07682331c2a3824391838b05260e9418f852b0a6207740eb8e130bae063427685670baa367424291a8846703b40d3810b01a6030402982912446482c1d288ff0e7e08cc2988e470bce13cc34989048803018402e80531bf6383c7158e43034e03b4148838b1cc20c7c0ee85d71d8907fe00c800f058e0b2410180f102aa134408580d100c20174029802703fe37ec7078e4d1c56069c1d5804501da0a4411391fd0eca1c8470f84012536099c6f3833f030e4c12200c27104fe3bf46d343a5834e03b440441ff80320ebc25080f1001e0b1c164820302aa134406980c100ba0e9420084ed214613cc22d849509fa168c2ca859f008a4b5c48388e10a3a0f5c477853903fe1574097853111c907fe0d388e10de2003c268810b00c20174029856711ea14ac446871d026a23c444d87850dea1d9439d853303fe367229cc05d120e01840298ded1be238046ee934305221c8c0d6820088030b240aa805d0bda179c2b085650802069c0da8dfe88031cac068805d004e) (q (ReplayFast.packedGroup 6 0x2d4a6f6cd350b52348a17dc2fb05fa00da194c35b01060ca26f5c0d9018e0b7a6f4d14524de33526f3cd5905822db24d2c9a509292ede24a80f909e50a6e14d826886530dcc8d682a706b50bd637b86f9176d08ce17a837f0e1a08cc1944de585ea0dfc3868de386ae1cee39d86ea9bc3049c8f581d89bbf0dfc96d4ddd86e61cd26edc897236e45126ecc5a9235644da6ebc4cb098e331a29cc43519cd0dc6263912c86630dc419885389bab191c6e9c4b708311fce3e387f3071a0e541af81cd06ae0684125808704ed374617a837f06b1373e17a837f06ad373643187f10729372e37a86f917ad372638483149b8b0ed422b423384660d5a6e1c35d06b20a941344dbf8cfe477a6dec0d702f936ee0468fc69b6f19f430286490c5936d638786ea86fb0bd41be83569b671c4418a4daf8b26142402885289b570aec8b24da79b4e4cba6d4c4f912af0f5c4ab8da7a72221b26d2c4fb1b4713e468a4da18b46475a6cfc3d907ae31fa6cec4b308a9366e1af838e91c323844254d9987b2356a6cbc8690fe535f602883f29aef13ec6ad4d7587b247da6b6c2e706b9359e1258f869acb17e46afc6f522a135763fc92688b0b16143754d5b8de23c52671c64d0e49283e0ea8fc704e60e424ffc6ef0e3127f602680aa93f31bc44fbc89310d211d24e4c3c1139127ce08282da88d30234457882308d1277e02680a493bb075491b49db8f3a1fe40ea835d06ae056c1af8fc70722021c157828a93af0d7c1c649d58a2e05e42c4401987b200624e9c37f0e1a1cd24e8d1fb0a4527361dd84af08a515f62be8734938f17ec4e0d1870c3526ae2fd89aa936f0f0408e918d08b126ce38586ea934b1164253849689eb13d42ee496da36a15d24b4c59f07d214a24b0c36103d9256e00789a0929b003c4b04949a3760d3249ec6f70e3124d60e6838e8d9b077c06d4665906e21b231cc6390d9a1b3c33289a70ae918e644b9115236e18e2485c1c1022a05f2483c10309e524160be835891ff272c22c48fd8bf23f3247dc8830d5d23d62fe911491e3041417148ef83aa2a72475c03705fa23a628986ea91cb13ec7ac91b90a3d23863fc838c8d7335045e586b915f921668db885891ab4bdc1c848d38bfa4c3a43ec87f10fa1992468c3d72339233e0ea81ed83da44fa465c1b901b523260ea851c91231bbc44848c38dee3e6245ac0d502f522b638087349157075463848918bf64452446c0eb141d222614989d0907701443c147ad81c21eb22f2c1c90bc9025e0d7809683ff03840ff481581d635b22b5cf030ad51d2e075874a861312ec184472180b21c82409c1b113ad1fde07290d68fb30a7c99f47d1820a4a323e6c0411df91ebe072910e84af0a5c12b47a781de22d23cac03b115918962cb8624874b01441d2428789360a1a101c1c5040514ce02085328ee7165c84440ad81f202b23b5c0df11210ff60e283fc8e8f07143d7473b8cda1f4239cc2a30f291b0622a84530a120ed429446398dae15d2312c1750b1518462c486e906b916c615380da8b03132c2ed457d8dc60d5a2bcc1ef129514e617a83208a6b3eac89b452f853a090a281c7730006004474d44ff840a090227ed1f100d513461778358898b03e4054449389660a9c33786aa890b3c6c39c44818b9a498a23ac3d9265d10c693f861b0bf6338a184c427061110be07e82e2885b0d7413e9196844b3bc4729803b0449100646a86b087fb04742c043cb81e635da1d2c27d0c520c9e1038222863f14242c443158dd60ee4182c611006d0b261d987ba850f0eb422e843a850318f44fd4233841a1f32118c62900a2088c1408f350e5611fc275422581be4bd4034413186761c92078c59d0c3d02ce01e80e900d1014e0f383a280331bd42fc895b0e2d003e02f805d001e03c400c80b300a604c40aa8dca8263017c06980c10052006c2138233084a109c112805f0262017c0aa847f1f05089602f80d301820894279815507fe3e2a112c42700be04c60aa8f8880a702cc02f800f01e200642688061044a00f421284270592116c1438053274a3e5c7e48e8d0e464e8c29988d11f45014e22d805f00c2014c394859525ae08c423f846f1f223eec7438f7d1f6a04c403b84a113be3e72118c59f00be08c47ca8fc8850f0b241828287090a08c2182c42500be034c060830509e60c541ff8fba860b392411842c9884e017c06980c10052006c119c4ed04621e0c7e44225839a02cc007801909a2034c060805f00ba00a400d82331b2e063411284ed0462375c1f788890a4e0682112c4d1001e017c02e82331b2e0634020807700c237340e680b301e2006406980d10182014c013845b0a661d8c96a87fb058e22246eb90a309e6089423f859508de374496b8dd507563724250843d1bb604340d2915302ca19740988f1f067e09ba112c05d00be0892163c5a3034108ce00780b3003208cc11882871c920c9c8e8423380ba017c06980c109e613b4242822587fe376a059c00f003213440598225084a00f42f685e70be6175c02f80d301821cac40984811f063ee47dd8e8701ce06ac36092c108590896059800f01e2006479a84811b6d02ce00780f1003208c411991d10e4602cc00c800f044a08c2119c019001e08c402f80f1084e140c7e4423180be370c21284271f6d08be2cf852884531a0c8a3422789f6) (ReplayFast.packedGroup 6 0x311e4349364925312ec24748fb925223ea61fc8950bf6413a61dc2c316d52e762fe86338dfa08b43194b49a2b249ba0a3c147033511162e884450b152d1e1168d78968712c42ea4b3f9eb2269c32f4b3d87020a9c7f74ae782b649ba46cc5a102ea2362572c43508c9239621a83d9044e239441a815b10f2359c1ae4adb87720fc24f7c3d91c1d279e28089e38dfe455a4e1c3d91aed25966e1835d006225924d7c5fb0c3649bc4d4d1b710c9259601a8519042924e637789c69233199430e491587b2369a470c2ab13b1208e0ba9196840308043dac17505de465a100d2770401198e3a787f48c731bc49c2462b8dee3f12305c0d709d90806315821b0c9208043058cff16ba317c57e86f111c1182e315866305de465c10d86490402056c30589c3168e33dc6668c4715ca26a421a82bb1a0218e4376824b22ca0d7c7f7460b8c56198c1779197043619241008171044226dc37887b513c6182c8b189a91a5624f47468d128f6b0bbc8cb817102b61ed437882ef044226dc7308cdf135e182c8b1893d1d1a334a3dac62b05de465c0ad8e87135e26a2324c3731fde0a9c13442018c5619241008c4916962b9c8e282bb1a1e1bb474c42018c92198c315820119ae279c4d48938840319248e287b516862db438e8201166d1ed63318649238a0bbc8cb815b10461ed461f48238c9247144118c6f0e3a30cc100c89d07a60802411c6f11b96238458546498cc618ac48a91c51ca24714411862b167a10d45a789190c921c745a4889d0bfa21ec32f491985de26dc110862b12322592411d1c50c56208c6688c3915b61bb4470c2bb1d31208e8e2862b05de465c0ad8467270e3132233c4350c72092c7f7835f08ce1bb43678aeb228a0aec470446790c6225c45791650fe246dc4118273071e15cc2ec846693531c0472349158de224548e289a9173a33624d4c6630c5624e24b2c60b0cfa43f44d9856692730bbc49c86490c421bc4431889d10221c746568d3107a6131c8978d5b1a2a13dc4d949398de225944f78f7b24a624e24b2c6f110c62274177919702e208844db867d0c16458c31690fd078e0ee44d98d5b0de613e438b8d14922b0bbc331919702e2056c11089b71d5626a44b287b5168a245430591630e3a2274421926f1d1a2cfa4b2c2ef232e05c40ad8221136e31044b2860b22c61c7444e884324de3a3461d47b58de2218c44b87b5113a46dc71485a70d26274c38e8ae319ce2e9415d913293530bbc8cb815b044226dc33e864f1351391e32782ef232e05c44db8e4693531bc444b8d77236e0f1c714926f0c5a169c30592ed13513aae177919702b63982743ce21108e21e421a867d0c9e23941e3862d0bee197a730c6f122b2388270bc6ed1c99379e1b98ddf9fd23fba6e5c6ed05de08844db92531126377c4a28f990c161bdc6e58e87177937062659234973b494c4a18b9c91170b0c6e04663a70e18ac4458de706520dcc727815b1fde351c6958cdf1c2e092c3314de7911618ac8e289d6943b12e42ea49d79a922d7c6808c610de20b0443188970fe246dc70b815b13ae1342445c2ef2382222c31591c519b22d6467d8d371cc2316a445ca1d1bce0ca47278b0b02b635645b68ceb057a132c7028d230e1637742d386b38d66222c2ed4de78c5647146878b6d18de1bc46f38e99a2ca3a9c8a64a1d85de47043158e99143a47145a74a1d9d322874177862b238a313466882c1086a465c0ad863904963fbc1af838d22ca1fc43678ea39086451274cca1d05de3a8c8e28b27168a132c554919705863a62751c6f1143a47147518c4105821c9c3e59165226a3a9e1af824b1fdd3a8e17784cb1cc22b148cb82bd1d33056c7109229108d398626586f11ccd37e61618b20943b18ac50e91c51a2128761778221136e471450e8e610436182c2d48df91a4a3a3628889b29d13003c4cd4e878e1e1bac289851122c5399e16092349cab225c8b291b706be39547104e63a35615ba6aecd5d0e4d398627d86f122ba33b272fc4b108a9397638e8dc1113a228c41887b7044e396621482489caf132c15e8dc09cab056c2684e5199f61bb492989431751393e17783390601393616088869c970cbc8e74e49a36e15c2723c67d21fa1bac3049162911721844454e458996131c61a4e438996131c6484e418b4e0d7c4564e3f886a243a71dc2c10d6138de0aa819a9c6b0814323432986e60ca2718c4b108a537961e9919c8fff4be40924233a36245120a0c14104651cde39b87ff07bd377e6e8815b115e212471485a71bbe37926b6c5fd11ea1d241258d6c9c5b169c39a4e2b89f60f4c26384350a3e119441088349c5313ec2b84e1799be385c69591451a8d389e0cd819f01ea029a712c43511c9388627d91449c3f1b4c6ad460b8c1618246fc47738b9a1dca5d6c6f90dea2eb270ec2bd2469386e15e82749c330aec1c64e179a5613ec6804e15a20e0562709c07f010a02fc06693589c1f13e46ad4e0985f60d5a4dbc081005a370a315c9b70b4218ac3954e05a4de16a48d549b78b424e3c17783010a524e64285850d0a12086c1109197006e46344db80c102aa13cc0d091a5014d380e2fe866086e310d41b84e01837a066a6ffc35906b6020c17d4dfd8102020c1ad4dfb8a0e26ca6fcc2fb006e37de0b88dc29beb031c2ea4df18b5234926f7cb5924de)))) (q (q (ReplayFast.packedGroup 6 0x26dc3848701204a1bbc4b38357049622e461f8d5891731bbc48f82c110c6225c3f891b7072a15c40e685a712960a9c45c49a789f6140467a49678e020d7c1c0873112ce13940e6894a92cf1bbc91b891e8b8f05044118df7136e1bbc4b289a70b8d247e49c8c6e8b8f409459e85c7004e09a41ab835f001e3a2448893211299092641181411bee26dc56089650492269c1b98de28493208c56090250dde092401380d1123e259c4f582691b952b063808ec4849305044db8df710461bbc8128249134e171e0b68823136e050459e820b0446008c02885c7096611624d3c16d0dc2146401483b90782212e2e3884787020a9c1ab45c78b3a139424781930136252c2e380da89cb139426e80da84930d644b2835f0e022ec462d4201934e45120a0c141040209248e28d3f0dda494c4a18bc88f6b1bd438c42499bce0bbc124464982b6376a194c6ed127909264a188470492168432486ed028208048cb815b0aae0ca43158c5116a2218c44a8aed0fe20b2c15d926904f6073404381a08653155c2d08c5716aa1ed438b832915e5211e124850919ed19260a091c504020bbc124919702ea34bc0ad8b650c922c1463382bb0aae3474937884710960b2c3fc827525320e320a0c2ef0281183e16883a68ae7197c4d3857289a71c3c37583058c1e0c120a0cac109a62d045ae81410b422bf43248c5f06521c725a0c46715812c961f08528962701441f88b11806a088a560c4d3238a09242d08b5f1a8e19245808e8718c1275e731926e908b275c30d44d384921924269919702b6211431589430aae1bbc49c925317792116269919702ea16844a1884516ae316457b8bc5227e0ca615d8328908b155c99887b58dee1be45da46498c920dcc103835689a747148cb817502b61bbc49c8d35112e46dc93785571a4510e63e287f0872714443078db4849308040a08b11049233f46f3820115f608045ad8d3b0726349c62e86ed1c2e0aec69e8e55204a336a1c9c6ed02ea37449298bc88493379c588814104022d24124820112860bbc5b08b13227e227442187b516aa13ec8cb815b228a38a45a0902516c6377c5928b13227e229c3fc835f154a0b0c44585d907250926588820102822d2437682010492494c4a18bd08493080412489430dda225416588af1092224c92982ef08722f0c8cb815b1c422e7c8128bd3226a3a9c99044398ee6230c5dc42498402250c1778b7f0df21ed462b84fb1f3221148cb815b1c4215d461e8439204a31945bf86f909f63e644428717113a228c41887b70a3e2b0415e86b71cba09242698a0c96934ca44a18baa962305048e282011a0a0bbc8e08201238a2d946a78d3f0de2319c457886310921fc43da8d2f162213440ad8e211c5233848128e0f1aa12c461af916505762c12556c6f90a9927a693084d48c73196c32342f590ae19820a0c2f502821c2c177863906e6377429d8de28fe71fec3b146398c721fca4ebc86b13d11fce3f98fef049613440ad91c50ee61c2c37789291a6a13ec457873510924dd2494c6ef187d1fce8e287730fe62d6427d8b6d12ae2cea3f9d1c506be1bbc4e38c6f22ca0aec58541419bce0502194c89f0fe5050619482f5028224a2233c4670e3924a64948fef04961bbc6f78c3f175d24a64948b4b162217ec37c915092530d7c3778def16fa459415d8aac86530bd48e2877319f6343c385892905de0ca41b98ddd02b63fbc2d38de3049613dc68989a70ae124a61778b4f0dde24a427b89d706be378a4ebcc4d22ca0aec5754929989a1bbc5a78d0f115e2124177919702b645142ba8cd10b4624a48128d10935f092c33042f585ea1dbe17791c08a6b09143b74467a29e4d9217ac4670dde471429a89af204a275c4a182f50e31275e6a389f919bd26be23389af12860bd44ff49af8f6a119c37791c516be275c6308d4910c622543f882cb06d2073458082c7010e23b229ad1c508ce340467786f7266233fa233c7b505de1bbc8e289af204a119c4a1919702b62e6c5d385350dde2d225d3cd3513f233625cdcdef19e218ac5de88e5173514d666a88e51a45119e3da89af204a0bbc37791c51286465c0ad8535174e494c67d8b4f1a1e119c6684535989a310c6228c4918721bdc21a8534935f1ed417791c5135e465c0ad8ba919f23b1476384fb1bd237b47144ecd82aa06824d7c7b505de47142d18ba9232e056c67c89ae9bdf1bbc92949af935e3b147638def1c523d649378ded12523492763c6ef22b13b1637789c71a6926be62d8c55135e31ba67cc6ef270933c649e8bb497632d649908d3697531ed417791c51286465c0ad8ba906be377a5d4c6ef1d8a2ec437c905310ce210c8a893650dae33e49368cf0974f2ea45a48ba697632ec45be932116213b165a78c4d2642344267bc17509a20bbc67b8731213d338e3818ce29d7f26a49974ebb87b20f5c6404eb98cca11d2759c837044d3ac61ec83d718f13aae7fb84649d331dd442985b288030b0c20093649bef00c46fb4e878576311c3f94e67813e0b1a731c15b03351c1e383832f19c53986265851c9ca3140421a8e478b52398a707c2c11cce17641ca4dcb86ae0d7c9904d6785861ac2494c43305821bbc39387cb04f6021c44a886b265e0f1c4948e669a2717ec3304cf7a69e370a66bd187265d334e3e5886e8cc70b0489d86630719) (q (ReplayFast.packedGroup 6 0xc5c1074f958076023a7c9c11102693e4608881669f1b08541334f8b8962160c4f24f8983860d4c2034f878ad216d27c2c77f02553e0e25889e49eff08543e44f7d852647d27bdc62900cd3dde01d806a9eeb3b6437c86f717153dce06180d709dd3dbe0bd82a3803e0a8a7b5c2e906913da60e2817a854700cc1f8420d841a0a8c11e4f67895e0eec97940178022005c8b34e31876a38c27b2c44b1e913d5e2c885bf0b113d462c984809e9716a42ee4f478936135a3fec4b108a118c63fe863086eb078c1ba839e9e8b113c2c34f3d8656473a79dc5fb10d6186a3cdc2e91f8e0d843cd923b06913ce60288dec99a717346694f378ada3f72798c1b90102040c9094f23837205ea78fc67f0d0e0b7278dc20f04813c5601e810d030e039c0b38ebf00d53c3607f805d03964b1a783c4a1075e102a782c10d034a059a780c0ff0bce313a47dc0f9094e11cc052802308a10c7e2c9831e9063133447d481190622042716c35f1c593bfe37186e102ea3f5c84f4efd801e25ea77cc66f08a53bde0af926e9deb0ba4185453789f214da779c0e703ae490c0354edd884a4492761d0691d3714c48374d918a6226fa6b0c6f51db12f5e174836106152f46433927e9307003c4c14ba78c0a018c0308ba6978b0cac7614815893a20523e0c0a10f812d2e2cb8b4a888b165422247cd81c21f322ddc5910b752ef63778930826f016409b4baf80ae482a5d1c1a91df12e0624d8d90962b09f4861449180ae4e9a247c4910e52123a558c1a71bcd2746214803f00d51ec63d8875d00d2001c11c49bf902a109c3c488a9002a001474d4947809247324a2c6f113a1211e3778862859b0b4c16680da8ea3164476e46b5855a22b2342c6b50e2d137626e88468bdf0b0c8b244dd866e1a142f78947128a211c3a884dd17291d463df837b06f212b458a80da89bb211c2b28bdf0d0a2ef437b8561175e26fc55884dd17461c5c3a88de4937f1bdc2f78947128a26fc1bd83790e2e139444e8ba310623792558c5ef128e25145588ee5162b04141d34ab19ac20e7a4dfc7090e6a0e7c35485c92591211e2b28bdf17021a1425d85ed0ac2156c5d78b95177a1bdc38b889d114620c43a78de51746138c5ee913b22f62c52342c685108e1efc5de86f70ac22ebc5ca84f920a617bc4188843137e17d42d385bf178a089c2b783c707a60f5c2198ba326462f424dfc59b0a3e0f4c5d148bd8b9217d2423c5ef0e6617d42cc859b172a15942ad8baf17462f7c5de83d3117917be2f786858aca2f7a2f7c5ef0bd21cd40fa835f170207344df435b854e211c1ad811b02f917be0fa8b810bde1c245eb870117be1a145ee861f162a07348ea88a70ff249a455846858e022f7c0fa8b810e122f5c37985ef039a1c5c44e88a710ce1fe41b48b150e561a143438bd126322e8c49b8b949ddf0b041c84eeb8d32401a773c2a126753b961bd837901b53b762df85f49dab07542ee4ed380fe021424a4ecf810202142c64e5d85f600dc0b885131cb93b3607980a69d8f18241f2862c833b030c0f2819c9113038c4444ec583324acc0ac4ebfa3fa1d62753c5fd18d5344e17d85a1227a344c01b4e89886a23d2743c1bd0331398e28883c49cbb04f408f4e55844233da724c629078909d612882748b7716ec9314e1787ca142c2944de9840e37a20cec753033937b60428dec9c1f072c1ac4df781b237da305c0c30c151d0606a87409bef031c16d47f780861fda6f7c1c30ea52b0668a8ac11a4537b61da80369bd303641334de7821604d26efc3c108a1377627192249b9712d420d4db58a624c0a6d1cf691be535b62cb851702e635b46c3ce310b1935b62cb8b9b0b12114c0b9918c9a7b269c6d18cfa9a4f05bc2c44d1382e2047c0a4819a98bf317c3644cf798b20c02678cc590dd533be01e806a91d30ecc62c47138e2623a262cc2f105e600da17bc2f718b1334e2878b9a98bf12b42764c5985f200da627c4ab09d9312682f85311f1930fe02c90d2987b131c2ef4c399c7a42fc5dac24520e12ec60d0819f03be1d4a5d5c0a127152ea66079139178d140e02d8502974f192c3818646973f168476646cd83ca1b323e0c5a30f812e6e2cb858696fb1c8c8764b619b0e48d25aec2a105c52d6e39786ea96af14542294b5589f626da5a8c00f12212d2e0ba858c96933afc8a24b4187661072274c4e109d24cb259ec5fb0cbd28661b98356849328641244ac1886a335250cc5610281092667c824893d713ec27c8c4e84930bbc124464987b219224f1c5fb13c526ee2df909e849309242ad8140936f392444b496799a609ea4b2c59d0e55239619c83a29097479c93f416d870605b41ac482383d2252a324c3d71905171e1ec884a8ae349fc63542498492208c2b887011582269c38087090de61bbc2e3864911ca339c45cc89510d649fa324ccd11a1610d46ed889702b635b22b8c8b9049247144d385710b8f343c6cc8cea8ae322e412491c5134e208c0a089b70dde16742e388e5137622bc395896510921a240ad816d0ae1171e4d38cd10c9225922b8c5710b4e171a45cc249104622e467d8d1513de336245cc5650281212e1eb8c768b8f167480d4249849247042e38701134e212c49c8a189097465c0b6815b0e0205044db88b9169e2db42fd8da7167e0f1c219884a9173465c0b6815b0282) (ReplayFast.packedGroup 6 0xdb473f813f218239bc0d181bb037206f44598e68827f03ac0779046826f18bc1158d9502a639b43d88e7b06da39fc8608e6f01ae106c20f921107660ef42958e7d091e01f4995813f1cd204dc73b81c3039639ac2c78e810ada31da115c62f0f6239ec1b68e7f218239bc02c81a301ae08ac20d921107520ecc73e8e7900fa4cac01f92232546200c35683df1cea3a0c30b8066845743047378299046a08ac73b90cb21851ec68608e6f0f6239a40e38e770532068c0e08e6b00f20db473f81bb1cda03bc0e48e8100b223346ca8427211e1ab424e92232442410c20683ab1cea3a0c7bd8e78a0870db473f87b11cd206ec73680ef038239ac03c81a3218239bc02c81c71cee0a640e48e81119a3654213908f0d5a18bc74188ad0cb13a2e2ec85b6919b1ec482947d188461a3a3d8c36d1cfe12748608e6f03461ec473680ef0fa214c474081cb038a22ce73b8e6b25d20a6418390ae8fa30db473f87b11cda127407789bf206d1ec61b68e7f093a43047378153037206fc0de8d951cd63a0473b80eb0a6222ca3c5c4a50fa239ea1b6d037218239bc02c81a31d060db473b81bd038e070c0e58e6d1cd239ac9748e8101ce01e43c58e7b0fa21ec43c488a91cea14ac74582c91ce639e41488245007e48123d8ce8306da39dc0e58e81038606f473680e70f1639ec3e88e6b00f24304737805903461ec43ba47d18946233473e47b1a18239bc06a8295052243423c5c36d1cee070c7358079037a39b407381cb1d02071c7348e83218239bc0d180d5094a14c461f8db51ce60a543e88e7086db3a0c8608e6f0346035c06180d505320db473481c1039206ec7358e811cda01e4073878b1ce61b1c3d890430f3e07742eb84f2a0874304737805903464d1440b8e7d094a39ec466c3bb05011ec61c485f08f170db473481bb1cda039c74190c11cde068c06b80c3048a0e2c3c581dd0bae24ea3c5c36d1cd206ec73680e7038239ac03c81c91d024304737829900b2068c3cf87a5102e1ec4252862f218e39ea1b6d0c11cde0c1c74180d7018603541b690431cda3c2c4668e7286db4304737830705323a0c0d180d50f161fac8f290d3048a39cc2f8838906d9434e8608e6f060e3a0c0d180d52236363c07490d19ce239cc3e8c27d0fa1433e35f84f2a19747c403850c9842a09ba863c4a3242239f2862c0ed01d2411e8238e6ca08706ec0dc9042a187071c0e19043a08639a2860c0d5217f42449a5423fa12208fa85cc2df2167452427950af80f22eba855c1c7028542a6080907ea147126c1d6843ca13f48646ca509b8a62424a84ac7331ced424e3998e80a09f14ac298904ea12318fc741508f893e45ca845c0130471422602e80fd01b5421e19f818502f5420e0d48293102d0a5e03d8297244541ee14882951ce64af4738505f893a126c73d8e7d20663d9a82cc3bb0f7541561dc92caa0a70534734504f828639a2786c4a51e1a3a02826c0eb00d9412e213904782a63652189c3131ce9410e42a8e6aa08301ec859503d860640ee73892a91cd540de6ca903582ae39d2786c4a1093a39f473f80851e1940ce31e8e82a04f39a47a1c14f1ce918ee31d93729d2b3a4c74a4f2581ce075a693c5971a4d25664ac8f431d263c927a1c38b1d263d0a7b6d0271eda118473f502788c6117473e43f580a20fd24a8c0df12a13d1e22e8f46a047498426b502188e627320bbc17709a13e6640484911e9b00542054f3f86ba070c1ab4dad9dae3e646d64dc79e9a371c1228f3ea03b046c0bd501b8672309280cc339184d059608887670ec61da490792d50f4a215494f8164a02f109c2118e529da30234768501185d20d849a84ed380fe02049754ec98d063b4a4aec25112b93a4633e927092bb021403f8083010202347648e91086a057c4ae4ed38b3e0f9c769500f80fe020c97049ab8dde26aa803c25111e90bd613a825105ea1f0a802d23b2271400e03f808326c13c3e0ea8dcc9d3f062c74f4a15942a3c3a7fcc0cb019200e41c34f49831207623adc08301021d6a704c6830c5937fe01985151e923da42c342619bfe09847044dff806e05e46ff4ff7810602142024ff3a6fe00e27f1c1f50acd3f6e08581b502693f5e2c1917e88d711ac491861c90ef084443b4fd5a54a3c1a7e9c47301f2129c2774fcfa3ce18627e6c7650a653f262418f2c9f8f06cc6f34fc581d627427e1c0f90d9115ce21a85729f83098c13282228e8f0d543a38de29f7f0d848b24fbd86e60e827dcc65d086a115c88f402180424c925becb7d22493ede32d91249dcf15043b84e0f89723b9a2e9c70b0ba61cd26d9c1c51c1d0bde17b8db29f6b143c6ef4ef5845a3bd20edc5d903b53ece02a80e9051e1dd21bac37506ee0e7c0f88eea9f571bdc2d491a09bc3042c0d38de094070eb421e8a0307bd3b360238ecc9f3701349124f798a023de22c2c58506b93a4e7d58f9b1d253ebe35e84929f5706347494e8f831a061c7474fa981be01b27d3c6ab09721cd27d1c2a704dd2f5e37e822d17ad3e86254841e9f3f44e41b0924a9f3b3b9439a4ea98de2218a74bce970316061c7544e979d2e06347e94f0f9e1e39ea752cea51cdd3c863dd802322e93c6678b81891e513c3e79581891e313a9678781891e413a4e75281871d253e6e0c58fce9f3309147604f97848a1ec2107c243047e))) (q (ReplayFast.packedGroup 6 0x4cda09fc49107f209bc3d88e6f052240d46ca8245218a04dc09f8427093a1c4c7388083054e036c02f8e690e8a22fc242474583661ddc73b47138f6239bc81a8d9504de09141fc813f0e2639dc15687450eee39a47b880811cd606c48494777836a424a3a2c7b11cde01ec24e90351b2a109c1378291048a4314242c05509091c4e3d88e6f00f6127481a8d95084e09bc1488245218a01543898485902e1212389c1b3204d178e3e78e6c8923005c73f44858eae01c2137ce751ce63a0c19b826e855742cc277426f8d7a2d7211fc5491cf508de24e842325f904fe73d8e6f0522016c09f8499018e009409b84b3097239f4740807d075e08fc11a8777102e488c8f287572442102c8278303046e427a00bc01701fe36541378e731d061aec73a85b90f6239bc1228291218a0aac317863d1cf61c8c32d8491090a10943148e7889231e2c740802d09210aae74186bb23c239d200bc4ad1d0604dc2f1826f1ce60a4474182ab1cea16e473690c50d7612b401281370e4613cc32c85e70c5e18f47408e7b0f1606ac00b852b0a621d1473442ab895a04dc1558e6f048a0dac6ca45e39cde0aae155863f130916e608186bb095a1f3a278c3b3050109be741825d8d7612b408282a1217213ba08cc1ab268900b67368d95005a046473986bf00c639ec2508e7d01a2030424c82df050a1cac2f1846f09e100b6016813704ba0a84964402d804a00b400e802f010a39f474184a11cf618f4500411980c20464737425d9cda3654739811902d71ec473741199e16425205dc2ab055a39bc7858e76804b00cc3f58e7b02d639ac08d811d004a126425284a11d0239f42c1871308b1009612e8e810176431401282a11ce502ee7a18e6904ba3a042dc80bb1cee097484940bb9e8639a408c8e6f01760424183879704de2eba3cbc79700f60a9c73847979e86207c7344119855604622dcc1b3212900ae2588fd6804b0094015813701ba04fc06d84ab1cfd10fe155823c84bb09747398f431cd206d43f58e7b0a6202ec08482a1087e2024137c16b1cd600cc018807b00fa39c41378e7c8b6f19bc7d1425da18a05ac73580330062097403d807d1ce239f4153826f896619bc137817908b109767a18e69017606d43f58e7b0a6204244044017901a005c208416b82d61ec47378f431cd206b403c87eb1cf602ec0848025005604dc150843f04ba036c0828e7f093a36d45d788131d0109767a18e69035a01e43f58e7b00ae02ec24c84b3097212b43bc8e7d1d0239fc407825c82d73d0c73481ad00f21fac73d8057017639cc8628d910ef2203c0b584b3097212b473e8e811cfe09761d78531047e102a0b5ce73218a3d0c73481ad017601e402b8d910ef21fb493e922d0f6239bc3cb8e75060e39dc181816b0e663a047868e710f6239bc0fe87eb1cf63d0c7348531035a02ec01981370b7216dc2b4856d1cfa1164228865d0cce097419f8387073239b439585d908de39fa786c7eb1cf63d0c7348e730f2e1ec473783071cee1ccc7408531218a06b405d807900ae36443bc87ed006616e42b4856d1cfa19bc22c4d919e8639a43d88e6f0f2e0c1c73b87eb1cf6129484947979ce605ac3d88e6f0fd639ec7a18e69004a00ac09b87971cee364424c849d1e1a036c98b8d95114239b26c8ce730f2e39dc8628f431cd206b403c87eb1cf602ec084909b24791e5e0b590c50f6239bc6c887eb1cf63d0c7348025005604dc24c849d01b639fc07f93171b2a3c2c736416ba18a1ec47378f431cd206b43f58e7b0176042401980d9055a0a9c73b8e71060e0d0c3cb8d9102d612842b48e7d0d4a11627b6c4ab0bce17526c8cf431cd201e40d6881f821202ec5d747eba0661faa409c30721291fae019841b1e8639a405d8109093212d425784a91d0239f473f81b500fa04fc40480330a5610721b6c10506d91e662a08e80846f01b400382368f2f1e5c3f592830f2649140fe830704ae08dc15d91428e5b116422985950b111c4e33584418e5a1baa21fc025005604dc06e813f01b612b473f423f884e40da05dc0bb051a0466018823e817700cc00f8025005639bc14c8291052a39dc7398e7102320bec1a9842d1cde0a6473b90931cde0a54738866f1cfa197414c8e7702320d4c735833f052239cc0158f7b004a1f647368f6d1cfe02ec05b81090bb215b44098799103e1fb4220843f0b660ebc995866d8a560be67a08e7a823339bc1488e73026e00ac1468f7b2112365414c8e77004a1f6473680db1eda39fc14a8e71017602c4019803104de1f2433682d3070e0be43898733119a1a747408119083a39a46c88e7a9ef739bc14a8e71052239cc14680310d4609f41344f6d826e12b483d48cd8e5e19b437548b38356423a3d8c2ab217d13f684893568923053c734436d8542492211ac1b5035639a40a48e6c845712442054137a06e04dc1b68e7f0f6239ec06b84291cf24b74741415d893639f41dd82811d0504de1b68e7f026e126c73e849f1d021ec47738e7a826f40dc1b68e7f027e4304737813700f2000c0068e6b0382070c7348e7709fa1d0a09bce83045639b41b68e7f027e1ec473d90c11cde035c31e916d1cf204dc14c8295052239dc7388e7303963ebc74089d11eda17640ae41378f6239ec31e836d1cfe04fc09b90c11cde068c95d82451ce639d435e91e08457) (q (ReplayFast.packedGroup 6 0x1c6e927871a987f0b2c13d4bafa4fe365c9344bab8de240a24dbc15f136d2e8e98f871696bb12b4016473d85d21cf25aac6ef0bf2461c49b46198cca18625a1c22d21092bde2848daf2635280625690ce8b9f173c69349d1811a452c13d49bf8b2e05d471349858dde1bc464549678be6485a474cc391601230634191de917f057c7b548a99d9a056217ac37705e922863bb873490ef1bc446a8e411261207e8e3830a90270ba4447480d85862a823f5c5cd0a1e42823f4c88510e618ca3e7c2370dca3d923d9cebb19220f5466747b1893a26fa3ccc1a703b11b762fc86fb0db91e5e2d4921a8f173b942e98eea8c7f18fc27f47778746383c1d0475580c623a20bdc17b030207142c3474582261062389c7090e691abe90e87348553071c15483868d2f129c228469189464c32336c04d033d095e0fe901304ad190e0de81f9018a0e1a2f1c0bf019207e227ec2511c05124677a88770c65121633087e3068d0fe628b851522c50e461b091390eaa0e421f0c035074b0a9c13343999c4642ec21490b48087010c0708189260e059a1cbc031003e088a191c9670c350c8626586ae862f19fc8a3431395ee17ec57940bd8d2202f2188c2ed065a0c8a181c6d320510be6873909d06863fd217ac2ed06560e843f4832085b72dbc5af84cb16890a7604284b126710a660e28b42852b07143a9429185aa0e82137c6810d0e13ba11fc4351d563de211ec6e1272a0f1c30e423b89f24e2211cc01f1c4d08de2259184832300dc89e83e1272905ae246849501f2028a0aec6f116a904fe3438baa826f17f417a40b5893e06dc40b402d855a4cf2012c0f7009a029c8af9258802f070c743401381de3e02006c29d23b63cf416d4009809e37b2003c68d04d1001600287b11cde0a4414c82951ce639dc7388e831cea0e5c35e827d05b9001600b8007001a39ec004800502ba4c5a004c0251ce640d46ca824502d500160039035004a005c08380091cfa39b40068e7b1e8639a46ca80131cde00143ab920723fe1dc4908852b0c5e422c45440099e8639a481a84a30011001673680131cde3d0c73490351b2a009400b81071ce6001c0068e7b01ba01a409b80051cf245bc164862f0a563e5c3c488a88027004c11b4025800e003473d8017020a057473f4013800e0c0c3d88e6f0026127c740800d1cf6150482f40139e8639a400b90351b2a39fc98b81051cda2284739400d9e8639a400b9035093a129473f9317001300b474040078026001c737831323b9001e0098f431cd2005c06e90351b2a01546b180250712001c3ab875d016a1e9473681a71e4a205c03c8190800f002400b80dd206a3654034800d0006001a05ac3991ce9009600480131e8639a40128777000d003600b8f431cd2069c7369317036a3a0406e90351b2a27440388e792096052c73d4007801a39cc0048f431cd2005c06e80c7206a365402a88172446481461f8757248a001c29580710472100c317841f1cf500967a18e69002e037481a8d9500f601e405a8e711cd623043d9400d8012004c7a18e69002e037481a8d95020239b40d387b31cea0c0c1cb800d00f601e481d400d9e8639a400b81011cda069c0828e7f01ba031c81a8d9500aa205c9028757000a00fc03888091cf2109c336400980263d0c734801701ba031c81a8d9500aa09147398e831cea041408083971cfe39b40d3800d102e488c3ab922113a2009473c8009000a2ebc404822d0a56226417c400d9e8639a400b81011cda069c03d8079207a0032012c01701ba031c81a8d9513a201ac73c84270c52014473d927b0aae3d02009cf431cd2005c06e80c7206a365402a8e770366009473981051cfe08ec737830700263a0a012c025206a365411e8245027e0814737423d802e037481a8d951e8639a473b81b30476446c737423b804a08de1028017046b031411e4137a06a365401f8136827f005c06290351b2a091411e8e6e826f005c06e903500d23652012ce77027e0094737402b8bd200aa012c02500f613f4738402586063d0c73481b3002e037406290351b2a015440b92230f3e48849078025046a39e47418643269639ec3178236804b3d0c73481b3002e037481a8d9500aa009409b8e7f262e04147368e7310aa0e2c5d18e6b210e3c9211ac017018202fc0128e7506220c5c1029054827f0c0c7a18e691cee06cc00b80dd018e40d46ca8055223609147418e73020a39fc009c00d102e488c5d78757248a001400989d100d608ec73c84270c5e45b473d400d802e041473f8f431cd2037481a8d9500f600347388133074a1e2473c875d13a102ee3148654802f04fc73d80bb002e12d411a8e80802f04fc73d80bb002e39a40d98e77035a39ac0408063036a14147404017847e04fc73d806304de1ec473790351b2a0914012813702860c0c00b875723fe363c73880830b61005e11f80171cfe04fc73d90351b2a09bc3d88e6f048a0fe47a08e78847f02ec09f8e7b047e39a40da8798847f04fc11f40bb817639c4041813f1cf6018c09b85b1027e12dc73d40bb802e39fc05d813f1cf609bc3d88e6f052240d46ca8245218a015403d9041244618bc92083f9260239e21fcc03f0852413205dcf431cd2126409f8e7b00c609bc81a8d95026e0fe4740849f094639fc73e9215242202ec34b85e287f304fc73d85412066) (ReplayFast.packedGroup 6 0xc041798f231fe2473c1388fad04fa476c84c906d0736095c871400d9eaa3b84020812b1f5a042c01291bf076242ec080800d20da0e6c87187430f0a47a4092818b1fe206e41e4439b837a0e6c14f838705da1c3419243b19eaa3b840208fad237e0ec4103873926661f2483680d521c60c1c2268ff10316042c6b48854889b00941e4c79106010ec67708f55025600948df90990762062c7f88f2302360c021d8c27301c63d540208fad02164a9a0cac025009a0aa4051412b9eaa3eb481891bf239e0c0437486e302563854770412b834e042c6c68041031a038409291ef0ef61dfc3b3808f04e204ac8b24025a37e3d540c291cf07920c0481882f3032a3eb40128ee114220104070877b21c500968838024832b0534012413f827e0662012c30105e608241e49031239e06148df8f551c7200f4073802521c606a43be877b1f5a0ec409681830b2e068402682a918b201fc0ca81830bca4404959854921ea129429590311c72039c0b7853f1e72113487680db084a0a34281477b8352042c09291ef0ef60e2c90390bb0e86476c836477d9eaa38e401e805f001e1df2012c3c906020bcc8df8a110f020092508c1990342165c6f74025a37e473c8ee906d1eaa38e401e81850552009485d92f10eb247a4092810b021a3eb47f881c124390f260a983c88f030aa4012853583ce0e9a012c04d050612fc053868300490aa68df8f55018a030c07b80f501e642ec8188e39007a0aa40c291cf06021ba437189d920da14d498490e2855303d48188f5501e638e401e80f7217603748df8a111f5a1fbc7f8810d030e069409291ef0f020e241c5875d21c64bc4154906c942303d48188f5501e638e401e80f72176037406180c5034e3d5408591bf239e0c043c88ff1030e47bc1c4838b070e438a3bece39030a0f243be80e72061108680e8f0d019e16546ff8c5880d300f40738068879305247aa8e39007a473c0c291bf1f5a042c1e481e7024a3fc43bd8781240e4b543ae8a1120da108497890e325f642ea508d1dd041a438c86d909887933d5401e8185021604943c0875d0efe1d9c3bd805506021b8c37491cf237e064c770807701be3a04047809104e204ac50890bb21da4cd48ed83c921324d6c83643b1a39e46fc096805f1eaa3fc40868079007a015418082f304120614092877b0762037406f80e91dc242ec0268283001a4cd401b906d21320ea49ad43b19eaa00f40c28ff1021a04943c0875d239e019418082f300d604a450890ed084a43d42a4814302923b1406183b09423082402882230c52440a3bece391eaa3eb4085877c827f28440c1412b8216038c02081250ef61dfc9038767011e09cc84c87391efe41b43a190e2825304a40a68e388253003c180821d239e46fc0968c5907520bcc10b80b30a36087c7aa803d025243d421290ed1bda0fb487d845b027e1fbc7f8812b103b0524818412b9eaa04340c385e5024a44043bd87fb0d2104a601e800f18b20ea417985490eaa4b141dd8143029243b47f890fb039240c41e9810d2202061c34881250f022072059cf5504e2413c71c803d016604ac0948185021604347d687ef1fe102ce138904f1c7200f43bf87810ece1d74829903101663b8406f808f030a062c7918ff0816709c48278e39050642ec82680b2a0a71e043ae877f0ece09c48278e39007a039c3e680691dc20a0c82690baa09f441c7eb8ee120621f340c680411f0a1d9a826c245220618fc836504b80f60a3c9114777820a13ca195c94106ee0cac3bb432385760c8a408c0a10d0e2692215d19d102210aa823d0430bf2479a821c5f9126d410628085a91e25207e40f838ea07f075481ec15f0fb940ee0af8f92a0130d848048bd6a06f0d8450fca1f17ad40d67c98fd19fa22f5a819c6ef19ad409e27d90288fbb0d843ee8f92a0271bbc4ee4e2989961ada42cce2910b23b527ebc0fb2431232626688c89f9306f43574fb986c23eba7d9ca2905862a7a7d7c15f09f61f963f28f6a9f5301449484f9781be429a7cac11f06093e4e1b08f6a92373aa442d86f107a6131c4a285df031a246a7c0c1d512613dee0e186ae9eef0a8c0bd48ab9a9222ac54f4f49927e3d0e2a287ef24c53c9637186e921913c5608b90aa82f705ec2c64f0d8236060241fc6f70a0216a441f4371898e0dc47dc85a907aa3472728c4c71ca108fe2d484c7047d3c2e2d484cb047d0bde2ab8dd2827704ec17b4e6f834a39ba5aec10316b9363e4798d8e9e0b069478a4dff888e37fa75dc07b1f6535b60188d6c8493185c1244889835e2222755c4a126913a1e22e90a29403041450047d1893a1f4218dc68723790aa618d82a89d0709fc8e44b258b3e2c92740c0df1eed39fe01d8fa89cfb061c78241f78b3607da73dc593207d35be33b8d6e830707040c14e7981f23f22118c20704610d6e1c0835a928f01744a34e778de224f25c0c499170135b600f8d6c9ceb0ecc1de85289ce712a44b34db99b72379a2d8c673096e16c2738c0f51e590a662c182989cdf03847a44e6d8aae487a735c1ad1f2539a614180249c3f09cc7ca4dcd809e0ed423c83f09b6b0a9c3378fe485d70bac87a4d979c3e3b62087c1d5021d36562cf917a8ccb17e411d866527353646377923484b71a0412d4d8fa2c205026b1c6ef0586373239bc5f90c021cda667c6fd1de9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc3748eaf066e04a42948051006e385c25f412985f200b40658557238215842b186e7066e473c75791bf0e52167c2c985270c5a088c01182f70c8e0cdc8e784ff0dce18b4111802302521b8c4508f15047e05640e681f118be0c4c77243718612399476e9128862713ac61c850509661a8c189837107361bd437c8aae86e330e44748b0b15b20dc4571439b86261c6c1cd89390d710e6e27a93310b522bba189caf306262bd46af8af885f3032c2ab91c10ac60cdc8e791bf05f2477478a823f074e0de41bd81f101b63bac353865885f3032c8e086e30f0102ce2808bc0805b032c2ab91c10ac60bcc3748eaf066e46fc10e821f006e2c940168e750776168417c82910cb602ca17cc729066e1b9c8e791dd1e2a08fc1d381f103c6277c2d882a526f908fe039839b02b102ce19b91bf23820bcc0658eaf043a00dc0168e750b42164c0c080b305f20e82016c337005a0b4c0f883a6805b0cdc8e791c10dd21b9c2b180cb043e18e432384ff05e63abc10e8037164a155c2b091bf24321a5478a850502b20e6c0f38f23005a30e418f86a309660f141e3879716022c2c5788ad915f208fc5714797a3161c6e57d8ad115be2bcc57684c71f551a5637188a08c8f1b9c37186e911c2191a31cc65b0cae0f4414881f10d29032e8e086e30ac61b9c3748337239e46fc01780cb00720bdc4ec8705043e4dfc31c455580a212fa235ccbb26a22cca17cd33505f10a961528f24816715848e086e9016614a42c987290aae08bc9ca8b75066e46fc2b186e708d6088410f862d01564e1c5fd8c051492302c6078b1f098e16a404685551ad61e5a2aac4eb0d8e0e9c1b78ee288d7470437480b30a52164c2ab822f16ea158c1738337239e46fc2aa846b09761c6c60c8b7917f630146058c0f0dde0f5437f8501047e411c610868b18391c6e38d883f181a3eac604483f907e2dcc5fe86f91d7d20fe37b8fab1d7e2ffa38dcbed1f562fba235c337237e470437480b3272a0bcc2948593030208bc5ba8563239e11ac38d932916e11c6e29485930aae08bc9ca91bf001a131c5208bfd17fe16a441f862b0e36108c0c38f4e88d730645fd8c051492131c1ea846b1ffa062c7af43098612405c72d455589d600342aa8be909962fe22aac4c7099a300a059cb75066e46fc8e785552382158c17986e91d5e0144454891d00522c940598bfb180a131c00684eb07a22d7414840b3866e46fc8e788a9043e0f1c0598b71155a2fca059cb75066e46fc75791cf23821ba4179855500a222a448e8b25043e0f1c28d8b1d0df21c5c45288610a9a30042638c3d016607341e884ea963b2ddc2a686f70aae2dca454c05116ea0cdc8df91cf0aaa47041798eaf1d8a22a448ec037001e3be2454c051078e47042b186e9066e46fc59283e5180222a458e8bf31832131c52286ed12393be64a980369d8b3abc02892ac8d2b1a5401648a9866e473c2d085571c4e079c0d092b311513afe1ea854c96eb0cdc8df91cf16ea158c9948c149d5f0bc48e04e77823a389a707c31d22b5373e1b08ef526be4752622c68d02812a9622f876a95472a8c0c581891e5d2a8e00281871d5d29961e592090b364602465c0811195298e3e58274845712bc7da8770840b0b0c564412b809208144a1812a80233e64008822a8aff15fc2588dde855317641544a3d8e7e26be15d82c316dd222637786f11a09215624d845f09aa4984049481da27a14a23ffc2ed251d1f4e2808c448f030cdc450477d8dd6145e28b8515006d1dee5f08c7106c2308a3afc6e51f291d0e5318a6b1cee299239fcb0d15520b045624739935e373a390c44f05f516f669284031aad14fe61a8a5f03aa32d2281ce7d1d7e01a2226c5311b7110fe13192e0876312cc77c435182f2047e28b811e858b01e491742a9893603bc08c92d2854f070c1a8901c84af031406c9288846b030c06b84f283fb0e841d381f1005905165528aa307ae2a82095c23522e904a602484be80b30ddc7fc40258b2216f42c5400d9eaa00948df800d0fde3fc4086807900be473c180812d04120bcc09490bb24b24cd48ed8ee1213241b4020818b03fa01640958145075200dc02890ed075643d412b85490285095e0e381bb07461d020a2c10d00f21ffa095c04100be09c410e8c5907521cfc3b3808f0f9a037c0a24129860200348df91cf025a00943f78ff100be3d5409490e3025608748ee8c5920da0ea4153825701d203b40a2c1451c710a9e7aa8041007a3b8471c82a922e9095e138810d032a3b8413f90990e421d6497891071c7105160a29030832b04340c592a682570c04006812921c61b8c3748f55004a46fc3f78ff1021a06547bf8ee1213201040c580e304e64a9a094cf55004a46fc00687ef1fe204a40ca8ee10316222484c82a7266504a601291bf001a3d5409487ef1fe206bc1af82af021a04ac71c814520620e7c0c380ed071628f48f783430082426413f8ee0825722c440e400d804a46fc7aa8fad02560734006807f01ea0ec485d91cf060201340ca89df041209c413f842121323fc48838e39058a095c21f906c858b03a41478d8d21c6477483692f1048a1d7c3e9923705890ec6006802524b106e67078734801b3d54770804102563eb40858025237e0034138830105e63c8c7f8818b037242ec07192a6837304ac01291bf001a) (q (ReplayFast.packedGroup 6 0x16a464f495b89f6458444b895b247625c44bdc15f136e25d67208f6a92e3292c510896186c217ba4adc687228e09c47258b7b11d22e3c55581d512a70b0c43b494d985e2964657815f0aba21642d48c98925b2fe45f188630fe224b47268b1a925b1a1c8b09147147e2fc40ea8efb156d244639e8a5291f30ba424248f5965e458452a48e9961e458451848e3930a4e14649416182c21c1c4378939199121be4c293848e0f4e1c65f465f85862b42301c9850c0505864c2816111724e1c3304603a70a2fea0b0c1610d3a32e20b0cd61197d00660b08019130a180c63b8c7318f613ec3468c7f0cbe22e43838c7c8f6b49fc15d874f94c621ba32fcbe9170e197c3498c7c8cbf0ba447146038032180c6438c8b0d1a2474647460380322614301868d138627dc65446038d26329465c868d197617f44d645ab8aba32620b0c01902c216aa2e3c97305d20cac5c345ab8d2624421a2c6fd10fd05860b08ca5190e32b42e38d9682c300644c2816104ab324c129c7b50d2632320b0c9c302c200644c28c8b197e13ec3468cbb086a376c3498cb90dea17f41a288f482c300645f98bfb17de2fac27d83d902c22fdc48a8bea82c32fbc5f58227106e22948ea868b17e9006600c816118fe24e463d4163925a1ac20b0c019130a05840b18c870b8e23e20f0c4f91b4d058e0b0891d02c200646478d9f1aed058600c88e9130a322c65d8ca5086a13ec65e898b130e225c44a8ddb22ba48ec42b88210e9e057c0b081630b4e243c52c8cb900be078432f825504a632bc30189170b563f7c71483db01c647e2474cbf717e623a45f5492d85862b1a195c0070655247621a89aa920305840b191f891f3335c65441e1800e263438486a70e6a0ab44d881e109de03e477448e997de199e27d89148033261434e801918f622e463e4019925a00643338c2710db4804334c69d0ca9199e00c892d0d3a19a43334019925a1a741f6801907b223a44368caa91d3270c00cc01902b626146528cbd112e35dc8db8f5908ba4dba333c69d0cce2fa2334cc8d130a2b2432a86692365199e5f9866717d50d0e6ba9382865f071c35740198d3a00644c2834317d2320456386552366406c161916506c20cbc5c34343803226141a18beb191a2b2432a91b3203219a644b87d517ae0cbc5c4434386860f644748669195523a600c834307b20fb4474886d994e236c4368837233a32542ac84eb1946132c5be48e993860d0a333c3d912022fba1a1c019130a32f41a18565195d0d0e265936e80331a74488834311f219441f688e907b23ffc4a6801907b224740af86668033332c00c8cc28ccf149c52d859d09d632c4265912486870d0c333872a8cd319a4661492d925a320c76c86f50d3a31f2496c69d125a3294643894d995a0064653492d91f2270c474491d87b224065fa866991b63acc43643438d3a0d0c3348c7d18f6261445c46698d3a4dac480869d130a19a448e89219172323248ec3d923f6089a334c69d130a2ccc65e8e4d185e0d4619c865523650d0e334869d12221a741f689010ca223a447c83d9214a0d447ff891d06861ccc886491d97f600645fa49119906358463e4901994a321c65385c70a4d23e66498d61191919a6334872a91d322a465f48e187b2149a454cd6119710d4689391210ada3ffa17ec3d911f904f617e813d06a116c60038daf0a1205d42d88f65137d20fe2ca844b046e3e242c548398cb22482324cc930c9232fa3fac0070a2e3d1401b466b8b2216fc372866b0b0d0fee00383fa8f2f14541d84685a17a2482330c69d198903060608368825f19e48de40c18fea1d3c71d40638e02349c357406182e2066202fc71306be0d1c36c8660801f0d4c0bf4007800e1a1419c800e8037109483c400f8d0a157477e86850aca46cc02f800f0d0a262449c89930d1a1a7400d405f8d0a445c09780c100c6018402f8ba7043e193c913800f125a23e44cd898f122208b415e8c488f030eac1ee4075866e01d2342c68512b51c862c8938e8d0b1a1400381f50e4220e2342c797140a3bf4003800f0f02260c00383370df220e40e684f50b4e1a1418047978652155c77e4781978a24b239bc4f917551c8619b80068e3716a44db468580c6017c8854619884a41222a6c3d70bf2186446840d185de286202ec5a50e5500a64f6818d1b59009e24e840a800f00a41968029001e001c19d89a0800f003c02e892d0a9a003c47c894d16a21be406880270e2e229c3fc8e1906be0d844a980071fdd153602e800f125a1be410f89890e2e227443393650d1a264a02ec00f133624b437c8715129a0344060806300c2017438d898911f2196c17182c321aa418c7178685093a08b40758ead0a991c6e007899b001e24b489f88a30e9e253410f8e3b16a11ae60aa9296815f02bc035469589ea38b40f640d383560762067cd71272900a634a800f125a00a44ad894d00be0174788800f237e25844a94029a22e033a00dc0d301a20304014801b131e26242ae85630aca25ec1f98975130604bc27985a90cca25fc4b891a30d55033e38080cf0aca04bc2d391bf0d5d1a5638689008c733f047f745ff8bfe1cda2d8c1750b6242c43908b4a8b631ba428b826506b9149e37788fc873714243c743558fde0cc495943138dd60d547c642f98ba20c7a094cee51141032e01680cb2382) (ReplayFast.packedGroup 6 0x23a2102c00701ae3dcc4d841638032261423585bf10c6220c1028985003211ac1c285cd112620cc0b18c25047630a20b1c385003211ac2df85cd0b4e2614449883310c6216c291816318e9148e11d8581192d11ae18189850aca218c441846b040b31cc6138c89040a38a2235c98506061594431888308d630941908c2c88d700640fb8303070a26142b288ad06be4c840b1846b18ea2ca400c850f130a07dc181846b18f222b41af85230b2e277452845238b0e1cac219867b135631fa235c8951042225c91d8893106622b41af83d91ab6148c27b86db0692056c2c785890866165c91b8881030e295a0b1c893106608ec431888302c50e161818985185e31ec65e886311061594657865f1c510c0e0fb8019130a1c1c23585950c06324c18183850b4e16fc2e68cb7194213e44318d5b10b60f1c2ed84bb234633248bd87e516750e164a08b9905d2324c2ca917b167621d465084f90dfe237c66289390d3a3322181cccb192630dc1818cb710c6224c393885b10661f2c1c285a70b9a328449885db1daa46740e684bb14c20f1c16391a3252e021c6648b3b04a2400243ac5950a1e1fac2c38cc9086609444484385870a250c5cc4385912e48ec2ca82e91f2644e40ad824b090216243e78ca109ee278c6644303986e324c2df887514c2211c44b83850fe248ec37986d50e6a0d7c1a483030636061c7778b3a90eb250c61b8b9906c2458459d887f10ea332243fc5bf0b2a112c33590a10b1608dc37092a90e6921d62fd825111f10e1600385bf186e268c4318893112e1fc491d887517321c3439a835f055a0e1427289350ea121d61748f932272056c1258f570f9e13dc66485fb10fd180e67c87068b57320c6658649196e132c7db446b8e0e26149c289850c92149c4498cc510d21a749978cc88657250c5c841f797e607dc4c2869311722fd20fbc60317e600645fc8beb06562fa48de867912722fda012c0070b2a1c042df86b5115a07dc1bd8f9d09ca12cc0128579080d0cae1958bf1068b0f648fb888306410cae1ec855917da13e48ce883510d6236c5fa869d122a2fda17ac67f23790066003898500320d140b0870108d640942d58ff30d260cac17a8c8719162b245298b89191a057c116887509ee140478d8c850d321e2c061817f06723f7217ac32b00320d140b0846b130a0bd2195c32b17d516ae895833306ee1af41d042f58e0219fc8af83170b560bd4003833923661934380870511420d7c4478b8d159a329c37e85f90921223e19c91b30c9a0c5c33f915f111e32c45c98a5b12223eba447c4fb062e19fc8af85f911ea24840af888f171e15745c58ef7135249fa490c5f90cfe457c51886fd10261f5c77a48f594422aac0af888f85d21bf44ba432b868a0584235898517e62fbc4aa869317ea17e427d833906562dc437e927f10ca41cc3a4446b868a26142358c8b10b31a4c49047e18b522162235c7e108d605841a28985111e250c47a49118aba16a464d48f58d2623d46158a551946329c5668b8d03aa40da47ac4fb129a23d46188b7b157e21d62fc82e90dfa08b443a48f591ea32c45c9903f14b523d627d85f911ea057c4888b8f0aba25ec42c491185d21bf49878f9291eb288451882e90dfa4a545eb488f97e62fbc5f18bf1147e1a4c5fa888f1c962dc2447c5f903aa13ec37e855d17da3d2c42d888f10db0b9c8e147e584a224a20cec5a3013606723f0c019204a0d12235c345062e00621a2c019130a05841a2846b17d6001c4bb8c870e020ce419588a117120d7c17487e11656225c9a8923b191e3dac479815f14a51f86003833912ee1c04450835f06562e248b0891088d7001c4c2801902c20d143f2892d0e020ce417a803911420d7c1bd846b0aba256c4368b2f171a325417484f90dfe1f8446f8ca90d3a329a436c5650aba13ec4bf886d11e925fe4bf8a308fc309441a3c347188e1f824bac87f0fc23daa47ac8f512722972235c00706721c0445082f5172211ac2b285aa88d70ba41af85a3257211aa496cbf317de13ec4ba8a3f0aba15945f6892d17e125d600389550e020ce4450837b12b7168c0f391c125ca066a3f2c01902c20d144ad8701067246cc4ba89810fc925d63439147130a13ec4ba855d1e7a25fe47a89b7171e25ee2d48b8a92eb0ce48d991610e0223743f2c55d0caa001c19588a123ba0c0478a823f074e07c43538ee48b57001c19c8701194a263452c8caf09f60cac450815f17220d7c3f285a90b55256e343914717e22fbc27d8bf322c228fc2ae8bed125b16a40ae8bbd030e2eaa1a2c161068a3244613801917d6321c4c2892d16563934613492da2c2294c44b815f24763e4c7258b88868b058400c8985068a24b247ac15f112e26dc91d8974868b23d41a28cab18563934597495386c24c8236cc74f26c90d1627d89530db230d459c8e4b172e0ba48088cc70cf2457c52f815f1f261f8434e8cc30bf20d12474ccc70d3a330a36cc6d909f6225c91d897b11d228ac7268a4a91d31b648af867911d224e461948e986c24c8449c8b368db313ec44a889710d648ec474815f136e169c456835f06921b6430d48e99c962dec72688e892a732f46178e4d166523d61388687228e256c6558c2b11ea328c0ea895292e30d844ee495392a62b324adc687228e45844ad8c3514be32d40af855d10b2))) (q (ReplayFast.packedGroup 6 0x15ca199c02500a600646228007065a00643b98ca509f631ec65f80530d321d6c34d82ef02da036c04c831d197610d4366894303322e440ad896d227d0cb62b380258aca0092188c8710c650afe43d8870804b00940298019130a0c5c1f682bf0c9246fc196869315b22e64662865709fe08b483e42bf862e156c44988c318ea0f648c54025997e26142ad802480a7014c00c91c511c5014e02981f7a38a00620b1c6131d19014e4c28053270a30da029c05303ee0afc0b18019130a21bc6658cb714c23aa43f883110e4d0cae2ca848086230754177836916761a1c4ed8263049624a46644053997e014c00c89851126227c89f8b9106fe0c4218ec007043a0bbc858817107f6085c7468e5c857f058c00c8d8f03ef058c1f684eb10de16aa0e7ccaf039e31ea0b1c55b00a7014c2b3414583aa3d2c461885c80a705144c2859b00a60afc63a816307b207da15fc1450b36014c4c2893d057e1924293866084ab07547304145828a159a0e7c4cb11162b420a2c98500a609540a281cf19f232820e7c4f908b6175c8bd889310c61c9c3f887cb1186332c61b8a6116760b041b481cf205207fc13d43038b7e428215fc985127a0d2a0a2c053028a32841a18c7484ab014c00c8255049345ec479824884ab006412a85bf02ea26ec31287970c2109560298145192a31d41ec8667193a26140fbc69d11fa326a0a2c05313de0ca46414053930a32fc012c93d19310066012825500a6157400c89770d3207da00cc02504aa014c34c8303057e00640a28595004a0954029868d0d3213e418e8ff303ed0516012916b004a09540298699028a0c0e4be81f7800e1c040fb414589f20514012825500a60afc181831d800e44ac19986bd06ea25cc48a89968607001c012825500a61c0434c8ff303ed0afe003898d00a6009412a87010d3207de19e8129018607c4307405380a6322c012898510b1014e0298025130a0c0c349889310d224e493f8cc082c731d44fb8c9c80c716fc7ab8b570b15014e0298255003226146178a590aca32bc0318c990b9a22b41af89dc80c7009412a86931972261427c86fb060632ec2fe886d22ad01662d3893080a7009400c82550d3207dc4c285970c3e016402985970c3e2cac61387270f9649546478ac9057609d202cc02504aa00642cb861f0d32018c029c33d00a60164003833d03ce014c1bd860e80c7009412a80190b2e07dc4c282bf060640942cb861f0e02058c28785cd19a622b43498063136a0c7449f4163880e224c44b88332476058c6148c75193a0cac56541638476392c612816318fd101e59489ef16590cae15d874f08e90afe30f8c2f1666495465d8251112e48ec89c832a84ab006401282f5004a261415f8254869332fc1948c98857f009415f83030d260d221c2c9cd0b1d0d264c28893113e0d241a5c9850c92335c6644349a3aa0d0c63e434787b23ac476a8a5086071a3401242bf997e1a4c45442378e163d220b1c25122722e1c11d8b8a828b4954012c1f700320c0c0b18145191608dc01282bf000e16548bd8b2b11e6323c12889770e020ce479e88a117120d7c1748346846f0514645816303ee00641c28237057f0afc49c8c8e857f1654225869d191a149c1e391a3069208d42e88407088908de4798c8f22c22cac6138c9105821b620a2c0190606058c0a28025046e16546ff82bf236615ac3808f3d0aba001c45083010dd20a9c1798f15088a251c0ac81f102510d2633c844b0b2a2edc8d142bf86060ce40a24237800e0c0c0b181450e0207dc4c288f3057e267c65e8cc7067222841bb855d172e327c1748236866b056c24042bf860605144c2886311060ce40f383a7055e1ac211bc5fb09f21bfc3a4886526c900969bb8024828b058c22d830303ee00644c28385028a08dc4ce8999186a32d429f8a5f06362ce443188970e4e1fc491d879d0a3a21dc49882bf0566169c24f88ad25460d7c0d88a0f069508de0b18019130a0cd46178727112a1f2c435831b16422afc70d89390c36092c61985f7046d0cd64c28e4d130a0c0c1c28145066a0d2451581d5101a21da1a4ce4d16610cd600c831b02c505160b181f7130a45840a28c351672457c4a18679172e4044663414582c607dc4c281450e4e1f2c8b08b2122be19e455f8c3304a2386a0a2c985003207dc1818163028a0cd48d9834922c2393459643498a1e17343f585cb00c61ad445686ab0c7a18dc7074335a2c20d241af8361115a173419a8b8a88d717e437d884a828b058c8b084f91ab6261443188831c9a1ac4161814486934c844069164868b094402f416382c632441c28c8918e6390c4c2936e82c70e140b1830303ee00644c2846b0b4e17342e885db06720d1463a8c790b8e13e42918a51177a225c81481cd030e48ec1a4835f11c9148e00389730e02165c0f38129074e03dc0d0434587b216246ba885b07b2169c1a28523192e20d427c886b122a236c30145db930a32f463d8913195d11ae181855d0bb6058c4a0838503ee26142358c750b8e2e1c27c86ff22ae237c2fd8c7d0d3a31fa235c46b193e0d1464b446b87b213e411d8915106a21ac23588db068a180e658869d1965176e1c28985197a31ec65784cb26de32f21c2c5650605058e4c2838502c632443d9889310d225144928d5a8b13327c27c823b106a21ac235c91511b6) (q (ReplayFast.packedGroup 6 0x17d234ac5250dd5198630591d28cbf277c14544df89ce137c06d4637818e035c0fc4633886a057c59f462b926238b446a4625806a008c11145078a0e15422e7c50f0b9d186e01a82668c234de47b7831e8c1f018437546038a121baa2e4c3b31ba516c60e580da823f05cc08f45818d521a9c06d45298d3e1a8406d423d84a208f228fc113117500962ea86ae803300642b1802488cf16a4280884085f3094443e420182be1404100423d886a14040af89490ae9009611e8cbf0dde009444a886b0d260be2194c15f0c5508f600c89430aae3dd2100c2011255009600c80cb004905860af85011bb5009600c80250ac630dc2ab8328804b00642b180190aae08f400c85610aae00940b086ef270a22bc44a8cb7194221840ea8e6112623d2c64185a7195a14248508466804b00949c38a608a1b132c52844f58e120c14375416182c21c1a194c3291851119e79d8cc887fb14a4286850b043a085c01b42378b9a08da1bbc5f51ee61aba1a4c301043a1ba459284e883ef03148bb41cf839e117c22e8eda839f43ac2318ede83230ddc7fc851e82e337bc3a985c90e69009601280cb0031009601291c5003200940e781710ac205041fe85570b42064461b8c29185a30ac37b85a90e2e13d444e81cd1086275a0c8c171004a00642b081cf02820ff42ab81f70dde064444988690d3a0be693f8cc483ef32fc0fb815b2652180a0e7c0190aae073c11ecccb0652327a0e7c02502e200642b081410b424e642ab81cf185a30dc6148c251c8a3eac2d88c2a839f009400c855702e215841a486ef0322320c65b8a3d1b81064600c91bf0ac205042d0871d1aca229c3fc815503423a0c7f7869d06be2cd470c8ad282e300940b88ccb003208f465e4171803200942b085570b4205c46168c3718521bdc38b889d1086064405091a7033e2b9c6154191984a0be47228fab185505c600c8025039e1684050819f02e24e6410e82170321073e00c802505f200642b08557039e320c65b8cad1942132c6ec8e05086a056c8708cc8839f00642b081cf047b1c7444e886704790be62d0817511b20be49b586c0847b16849cc82ef043a08f4233821700c1073e0e78cbe87fb112c46c42898dde254a012c02502c3158c00c402580324dec00c81610b42009437483fd1c6e0c02012c01902c2169c01285a10b021bbc4a1860f17f630dc6658cb717320d844898c8305124c8459d460f8032168429483c70e3a2274433861c8b03058400c85a10b4e00945f98cbf197a30bc657871d113a22943ef88610b0231ec4b48b25080e0c044a18e371722056c7c9459b81422ec2144d297014207340cf815b0fb908161288f9e802f1abc00b873482c3250c00c85a1004a155c0b086e10dc61c2429483011c6e2e7c0ad8dcd1d0639ec0fb859b0032168437085291b9a1b7c1448673040a08f4432886b2476228c38e8c371f262e622cdce3702b607dc2cd8bfb186e2e64662903515b1166e6b28845198630c459a86d105822e8a0fbc1f7197d155617f855482c3058439a44678b4214a418083b9041601445cf822301420fc20b0c943003216840b0921c840b2fcc5fd846717ed032606480d501ae070c0de82050b36121c3a6416183863802012c561003300640128e4f02c1162e1cb817c86471a642c541f7995e32643158ca4804b07dc01240a981ee02a2129c5f900a70234191402580a60094649898504a500960128c2f00a624e43468c328c0737445c845db83aa3572012c1f70049001e003881c8ba3001c4654129800e04a22e5c0070ef9145e00385168b8f001c3af41fd800e07f2016c0070059032e00380ca8373001c0dc413b800e04ea2d5c00711410fe600383f8853b001c14e459b800e26c2182c0070609163e0038cf0817b001c05e458b800e1e2a2c4c0072429002600380088ae7001c82a456b800e3ce21b6c00706d90646003819084c3001c130453f800e4142291c00711d50b3600382cc8a3f001c7724505800e3cc2274c00719ed13960038eea89a7001c72e4481800e344a234c0071bd911160038e54880f001c62c437f800e13921bac00709d10d2e003860e85f7001c17d4347800e372218ac00706290d0e0038932867b001c99d4333800e1f62167c007059d0cb60038f52863b001c28242d1800e0b420b6c00722c5036e00380da806f001c01b4061800e44f202cc0072281009602c8019004a363c196870b130a018465b8a6103aa218c49887f10b4e366c39a40618032014c01280591b1e26144498863113e216c89f91d5063a169c0308ed50d26296a030c69319610166012832d00a600644c2806100b205b4449872710c6225c44f88330f3a216c42b8333167632dc641864914c211a46dd8d991aee3b54219815b09ee3a846564333a3aa44fc18e85a70b9a0d1c2d28d770a3e49546548b8d0dae1ce218ec69313a62e4a0b6c0070eb60bbc385869b0d321a0430f85a50b9a143c349873513660e0c99689b5059e163c1a9828b0cae3f0a02cc0190e16261465f8caf14b2075402c869313a632e45c886f50d29018600c832d0ee601843248d7719590186199802500320cb40298c45000e014c34c80190eb61c2c34d82ef02da036c3b983ed0d0208741678099063a367414582170d9a39740cc80610226398c288815b06a6134c6b285f70e6a31f46538cc10b4e) (ReplayFast.packedGroup 6 0xf962b2833703ea4e7403a876f1e7a0dec1e48345053e1aac06387aa868b0dec1f286a7068a278460582cd0cb609ac9c08b52868b1c2435386ed06f60d7c39984c1090a13e41a28a3b14922a4c37f84ce868b3a4c4ab85211416306441a882f059a21e491d834516c9121668289cf180e2ecc2fd82cd05d212142efc251169d14de5498c1917aa3ebc69743e58ca23fd429b8cf518163474540815f12ae0f9468a45378a6e100c99b90f88a6f342c6d48d4a8a1b159403a8337273a07d42378a9e84bb09742b343e7895a0de212ecf3d04b90de63bb8907074d0d4687484231c65097619b87010ede097409685ab10da0c0212ec76f04ba14dc1a88a57151228cc5378a79148617f437d82e90de213e4201863086a30cdc1a886b5266e1aac25680cd0e9200642ef84cd21ea44047d688a30a6220c453d4351866e46cc3b787010b4e4aac1a887050b560de41bd83e7074e0abc3d580c70baa1b6c3f486b3099a14323f4ca3914be29fc54b8a4714ea0ba427c85fd0de23c4a29bc25d066e46cc3b787010fd24aac1a887050b560de429b83e7866e0f9a3f4c33723661ad435580cd0e9219521f3c1f106020a741f344918bfa12423d5c21f05bd1d2638083370b560de48d993370d5612cc18083e78dd21b9c1798e4902d9097619b91b30ede192c00c83e70bbe09745198a6f14f22a1c52186ff0de213e4267c5fb07ae222a12ec3372366192c00c84cd04ba133c1d385a70032133415786b284bb0cdc8d98701115a1d2412e45df952229fc6d48a7484bb0cdc12e85b90019097631e83a704ba130481891011f5a3fc487a8ee10362044417080e124c90f9e1f383372366192c380853703e2212c49c89f48bbb3fc40c48ee0898301fc07b884a87cf0cdc8d9864b09820f9c2d385df039a177442d886726ca3aa468145df866e14de472846f074d0f9e260833723661a9c456837b23ba1ad432580190ede1c04180823f05e60bc47d183a707ce07c4196800d025206449be84c71371130619b91b30c96006426684c126da217a267c7ab001913068d9864b003213342ef81cd074e09746c6936e88b30a84355424f8196093c22c8d0f0de213046648d590ab6351c2668b0b043e38745b644c1849e2a7419b856703ea4e7403a846f8e92496474a4459849e3324687808b1a9d093e2b183372366093c00c8f3d049e15942ae833706020bcc1f3800d08b234846a6842b1a1911662668d1719fe34ec215c3d7123223421f3c23506d6050c2dc8158849f157419b864b1e7a093c52e8c9d191e26444ca8cc7172a330456a86f109f21bfc116830105ce18a410f84ff20ce2cdc7999157057a274409181210bfd093e32585650aba093c51b8a8b153629f45398a25152a1bfc266840308560f4c10f8a69145a1a0c8de82bd15061adc2d48885107a14da127c64b0aca157419b91c506021c1437486e705e618a41108627043e13fc0b6872b22aa0ea41f3800d08b2351450b8a1317ba354c5848d0d16d6307c2678dd7098208b46748f3320ae46f42108123049e093469989011fb9116638284cd09922bf46a08bcb1826337411691bd08423f740af8d2887cf13ac7d0846f07890c863f48320843313ac00640079d920f9c2cf86831c2e269402680070432028c06380f908b24692444ca4d02be315a3b9c50911120ed42c645cf8ee6173a465ce1702d90e361b0838c9187441c70345cf8e16173a45dc22d1d8122e638587348adf13ec74282271c4210d42b78045021a06c486c479d83d24a5a354c6050f3915f67f4857c87871aa428b8b4b1dfe172c1e1803691530f9c10d8221000d1ae69bd850b06e61ae418048a79eba2e7a451ca6d14e2100c52948a1878e4de23e9c9eb0fa5227e2fd8fce91230f9c9bc488f8c1205b2445c2e91f9d22262848d87063d0e3670c8c3b07190f9627b8f56819f033c9bd83e5088922061f2840690ff47741068fee90fb164430f43358b2a0cd2406c4b726250dce374880c83230dcc0c842498b46092243bc6f51b9d21d606f8e1e90bb127c42e41db81de076a3d8c0e70f611b7e37186de80c34dec030400f8386003a437c5951bfd1aa60198d6c8c13182435446ed8dda2222152c34f054921b618c8f148a17142c59244918dfa12420b2c1af02c90d6e06a835a8dbb1bbc36e486581da420a009c1ab002521760d58e8a83b706ac0ed42619bfa098236fc6e90dbe3d5a308c0d70c21183e384860e90b3087456d484b8d4e04a2307c3050c1d21163748b25101920763998de2901b25a420347e58e123fbc26887470e251f7e1c18db30e251f4e3e98c428fb33f2439a47b38e5239dc375479d8e12172a030d39504420182172c28305c91e5e7fd87be859f0bbc167478b8d02197a3bec27d1fdd0b3e167827d1e7d0d2e34c8323018607ac1a5475f9d4a3a3c74f8fca8ea717f421a82f88b9f173c2e686ae8da71b4c76c474f8dee3b62369c6d30df21bd45d6874f1741174e1c185d28e9f36645e746f78dea1bda3a4c2a706011ce60af8e248e3b075446a40599c6a016217cc2e905f11c1e0ea92688def1bdc37c8bba80c3086c03046df8b7e0a9c39a417181f2277a0b7c17102de16fc35746db8d0646f236bc647068d1b46289816c8d9b0ba411e469583e20d2a311c6230d291aa61f18e088d43101435184508beb01340d045c38b86)))) (q (q (ReplayFast.packedGroup 6 0x4a600e833700be04a40fa821f03e107d69bf834a83e3017c2ae8129003a0cdc02f81e70196056494b865b0a9213ac16c41eb843a13a2094c76f003a079c19b83a70522007419b8129088a008c01981eb111e0564172813e83d7007419b81290c4e0564734813e825304a400e83370a6904a6094805f0522007419b834a82530cdc18082ab0aaa0bc4111804d23b60bcc1778129047e0ab20f1ccfd07a6336a094c01d0a86196c91381eb14222392066c3d507ae333201cc4ad09dd007600e855b00bd007602f855d1e7a07d400e81290072017c066847f066e0e9c0f192110646139c07a848e83c71a4c00e40398eb6400c01c412985aa007606681f5066e017c00e81fd03c648440f883010dc61b9c2bc848f009a101c20986591c1212fc04e812883e312a41bc41e383ea00740fe80cd066e017c20a91bf06021ba41798579080e01341f38415082e123c2a4854102b2078c79181f10a521cb20fec08300fe1d6c01c937d0835007606680cb03ea0cdc286801d0602476c92c8579091e08fc908401d803a01fc042875b0072123c10f927a819b0cdc02f80cd074e0e8439986c4819b032c06681fd0b82017a0fec0cb019a07f432c833703ea0c04179888f04ba017c37185ab074e07c418e86c484bb1964500833704b90aae6f58776819b007401780bf019a1d6c01c8ff3043e0aac32d83f30a8507f619b81fd0602017c21081f10645108632386bd074d07f619b8301066e07d402f86e705e60bbc323865b043e0884314816d0842398c22181fd0eee1b9c323865b0c52398c22482e724b2489c0f883a306be09ac74a8a2b147e29749b88a6088371d6c01c86871c2507d679e805f0aba07d21bdc91b1a910b661f6854283eb07d416c833700be032c1bd91bf06021c1499a86e705e6106c90884cf043e10146f58458899f0cdc8df87050602017c156821d080e1524209815903c60b3220dd3350836088410f816d1bd61774267840508b117766f586591ade398c31684550e5208da20dc3ed0bb90dee06581f505b20cdc18091db06f6191c11fc337237e017c2a48541047e1c4a1bdc3370602496415784eb0cb618a410f863d244e030c0f8879104d60dec275800d1d2a12145158a5114ae395c52f42ad9bd6189420d41f585b213ac19b81f50cb213fc61c87150d3d07d602f833706021b9c16c80cb0dc607d4110821f0522101c20a86d1049e398c4fe84eb09660ab40f88128855b0e7c0838159055a3dc20fac4eb0cb60fb40fa471583720032368c4150c8d0b6679e82d88d8b0c0437486e324a115e6028875485b315e416ac2d900be0b5414883228af33cf419b83a703e2017c7de8ff306450b462ce86c505a215e22e2c541139a39ea2e0c2d906450b462e285c105a11ad60448b0a80eb014403a46b393663a34368469f95b2358456940298052371a320c50f136518ee50a8db1084a3a5c002863b03123c5a31dcf29084a3caa2eec65709d6150a23fc67f0e5611fc27886c889cb12349088370837306e426384cd15c106e657f84c915b9017e2ee805e8193072c064405f8372017a242cccb1906132c65b43c18b42168c1f641b983ce06e202fc0cb00bd0e766df83f0817b19e405e42eb873a381a148c75b0071097612e801883eb0bac00c40bd8b3e125202fc5dd00be0a440fa81b903e2078c79e91c51fe602f21ced069084e41b21bdca2115922a8456383398de22742148c76f052206e419c8fe286db0f0431d433983720e7419c83a100be0db47fb821b043e188431387c90ce612cc0fe436d8e3e0e7402f86550c1a0ce41d081f11e7a470c1bd836d068619ec10e865f201e19cc2248406873b017c080839d03c6489c10f8b150caa021434f82cc88df08b43af43e58bfa0ba482043d19ba64cdc1d98db6854b0fb4135405f866e130402f8291866e0c04371813103eb3f8c0dcc33708de0e8a02fc337037207d435e805e849f18a403a41b980be0cdc79e91c51fe606e41d381e303e213920dcc05f0c9a193c1488337238a1c7c79e8ff3049e0e5c32081b911c90a4619b805f05aa4dfc1e8821d0d020a440f884e923861ba437382a50c3e1e2c1f2828b08f64cdc1e2405f8bba017a00dc01b090901d658883f280bf0cdc03a805e8c8342ac11f424fa3b647741d0405f80be093a318c6410e89017e02f85dd866e13020fad39d0acd01d638a856700ea07d4237405f80be1c547f1805f066e1c542b3846f00e9150e1b8801880bf0e2402f45218de23982286c4a90eed133e2b583b504360fca260cfd726b912167088e0b08463832237c30110da05621f2c3ed22f60f26244937c86f70334425436d8e0600e4425401b803610a421390748037006c8404351807a00ec00240598dca1b8402c434595e2100c58342eba20638f421490f084d70bac1a885431c71097671e9103084e43e20c8c6e707890226571843515f1017e12e856500ea0cdc9ce81f500be11bc530405f80ea0dec19b876f07923cf42868565273a07d41a2822907ca1a9c3848485043e09ac0c8805f16a603dc6058a81125e335202fc26b00721c24114837b07920d7c27c873309820db402f8a4914d628bc264808880bf3a4c2908835105e208443c923b00720db43a8805f180a303c26483d315c9017e02f8251163222fc5ac448594ee273c66881290992041407b85dd2061) (q (ReplayFast.packedGroup 6 0x20d619b822910724e1c2e08555106a15843f186f1112a1c9c43c87e707c21d7c71f885b90b63082477c2bd11d708b40468eb4907308a430386770dea49c441c48e599f62ecc6858aeb180e238e0af903491b723bc6a348d9950a2a747bc8a8091a717f419048d195f22f1c6988c0f16b234d4116825120b522fe2fe82f88dab1b5411e86fb0dfa2f02100cb5f1a3230546958d47151a080466f48a3857a04da44fcd191a5614045e68d43182a34fc445c6fd11030ba446f446f96022f346a1846f1519219e70b8624870734041ec8cde82ef0e0c0bb485f811600622ddc7bf0b76070c90e44179aa22d9420a8c671832105c5ea40c98f7e03244b24391952635445b284151a7e319c60c8bd503aa0b041c8485b89ba2a7481d8d34909722bc41b8c0b11a20062424c6ef170a315462d8c6f0dfe140444f483f8d4e1c2441f441b96ca208420d483f8b7e16440318f7b0e2520f62bc816f033512162428c109063224c0fa8869053e30646a58b651062353a41acd31181e2d6469a8831858204da3f1cc07176631345a78d11074a105a3a9cc2316de1dec9a88d588e3f319c38f87e30ea51b7610886dc825b0bc40968844905f1bb46338c191a9634145ea871f1a9e369437e82e911a504b6120812c90431d5463347f59126208445747e99a5e34743fa85a91a7d1c7644a872710d61f9c3f445719532347c6988ef71a85110e376889510d615c4376889510d620bc39387e708861c7493f8d568e3b49fc54c8bdb16d2350c1b082c10e39110e5ea84430e5920be60e927f183120864198849104220bc53b9275150120be417902724ea3452417ccf519f63bdc6804821980e49d460546139aae34946118d111aa22f8440684f90c251f663af80190a9a1f6429383d7180e2ecc81d8cfa8fd31fa42b8c57118cd203654f8c230ef62f8445f8d368fd31d7c3f4927f15251fd66338755047d1fa63af927f0fb330645ea903b1a5d1f3e81784e68f931a348aa464985b219221bdc37b00311eae5278c4118c2313448d8c368ca30f645d2437b87da13ac32882d9224a44c41c28a9f06f633b21bcc89706f248ec1f089f9084108f611e8c1c8f37307454c8d1f1a622f6c67386cd16d11e5e5f28c1103aa29123c5cc1d1816301460c8665180d1dde68f8d0b0476339a3afcc1d153234c481d8bda807300e4676446b85d211aa39ecc6718322a4c5ea8d2f0e7a1d5660c836117a91d4e6a78d4b082a380a3a4c4eb04d51cb66338d4f18322f548088b64882b10546a745df8bbe3794691872d17811c7e38f8bd487cf14242c983e726f11cb65a9935318151ca66708d4f18322a4c5ea8d2f16ca1b3468e423d9532347c6988ce7047a2da238fcd4f18324d4c5b2442596761094649471587da006432882d90a9a3d8c7ff818b1de1132626684c914cd1c166338c6b188231543328c4c8df31bb48c4454d95322a0453b854d15250b7e6708c1915262f5469f8d2f16ca023416f46f58ce61a9499943778b2216fc1bb46d1943623dc4af8927137a25744f846cba00a225a1bbc57906ed1a7e91b83690ef50b5638585cd0a1e1abc39a855103860b52096c12d0d3d1b1637889dc8d3f3fe447b895f0d96253a002ce971e320012335c80d0aa1191e5bc8bd516322f1c4958bde8c332ecc67d8cf51a16341460385df134e184e17487e70db918465938b8518d631046268be70fa6316c63786fd0de21d4a2efcbb31a1e2d3c9a98c068bbb2f845b78c2326a635622e1c3d9169117065938a4f170a310462a8be718b61b3463745798bd21f622acca9d12722a4a2aacd5919da2f846928b6f153e34dc3668c22878b149c1e245438dde1c9c44a87e710d60f8449b90430bf6355229bc91f18cd14d66ac90331aa114a66978a93183240f45ea450d870e3e9a274c2510721139e3cb87bf01ae4872267cc1506c22f3216dd36f1c9a0b6a1b4c727246e1fe41b48b1f06c22c620f7c77b03dd05fe0bf81c3038a1cd2260c3eb1bf50e8628b83a083e3461c0f8445988b23b62221cf93088644e2242c361179111fe6088a451daa2f9211bc593046d0c0e2df866b060620fc96d44598dea1be467c8bce889316fc2c882d10fe9110e125815b0f9d0efe9088e7b1b960efc91c44319eb63d84214861881ab03541348f3e884b1bc472644219a1e2d3c6038bb326a6313220dcd512642319a20bc2c11f3d0f9e1f38f7687d70fac4404415983209445b244138c6e241a1f3cdc51c62184436043e187c23012156cdf3055a40aa1f0cc41174a2d149a98cea878b40cc6aa43a59a1e177c60341918dd20642094c61307c204a21d0c44f07890e166808d110996334216fc15f0f350b6616c82df1a090de66878ceb13de348a1a5c3a523090b7e1e983d719c10b661ea83d719a10b562a0838485a744c424242d18b222752166c5f905550ab6212902c83fb0bbc20383e103f90aae37789c0853f4d9493f8d54852336945d5425d8c3a49fc1ec8ce4847f14dc68241fd8dce04a420341f59ab224e46a841f19272462c218927f07b2341a0f7cd1117c22a7c69b8faf184504a6224918480bf1bbc3788d0280730f64688401d866e13044a1801d00be04a42a98337215a48ac2ac859d24ae259416880c903de45240f582d322320b3432d841300720b620f7d25724560b44856829f0b3a07bc16f81050b85) (ReplayFast.packedGroup 6 0x14c1908684847b00c417986df05ea4e1c368816d047a166470b42f593fa00c417f82f30dbe0604346867724e21d3c17a46cd89f23352358d387169e1bc4226420587ca31ba087c7e3040a1bc40874685a70e2f7c6378835153908f69c385c100a6177c33286f10e72367411e466591ca29da17ac33905ea13f64888b2685eb0ce416e82f505761fd47658fe71b06062434f433995d62b8c39f8aa9067228a2271c6591add094e60e8a49180a094c5f344e19a7e2a4c0ea8c66899f2a140468cd8888708b421a808d1d790c862aa879b0bfa0f9458c8b5f06422d121f2c2bd0d62220c442887b10e613f45ce8b78806300c4180425da70e08141f2844c80c71bb427f89fd0e9e1c1444a886b06d2018c688825d1aa10da65758ae3160e2c143328af086070c0c6118be11a220ba4378875286070c0c5938c6b17ce228c637430385ba0b0c3fa8d83021d0bd61b48a4e80c70b7416183030fe9014e3668aa88063014c01882f500c50f9615d8f0f099d0de61f28b5e841f2c2c8198b0480c7018c0188053066e083c3768443270e0de439644cf982a0f961f28d46889b2c6458f8a2f164e25c45af44438d1a00c2107c68d07cd018e02980630062083c2b343d7949e081651782bb04090f165e68d43206a30521cac2bb1f3d095e9c38ac50fa62aa2107c67d217900c60298063066e00c41078257270e105c2219379078e0f1212bc20f0b2a0cdc225874f04ae110a1bbcc67189a2e146358c5517ce13e444542578a120e5c0bd420f866e1d3c05486ed1126106c434883324fe1dda054cb1326f100c619b805300c602a49c3803111821f8c12b86f110c621c4107810f06ed083e9c38b8518d62e74637410fa70e1a7c45581d5099e17ba018c337270e0b7432c810f041e164c9bc87730062056c5278a49153240d451d420f8cb24e1c16e87e30f561bc447c88ab0d3d00c62c9850926f21dcc0aa815711ce00a4120820f006222d2087cb01158a28a439f8ad90372043a054c0530c0e19dc054844b0de90dde7d987f486d331345938c4118e21bc415e89d086070b64688877b0d8a352216cc2c305b207540878395070a3aa43f842d996be2f346a188eb19bd095e4838ac4815319dc30380530cb21a1437a40638ad2175c2df85910ac202a4346938704861384271806325661c847d083ed0c92195c88e8f63224e3eec25281b50899090e0aa87508153158419b80a904860c0c00c93870fc64e1c38f83d70789090e32982dd0ac216442df801907da1b4c0aa82d90ea2095c866854d098a090c3a1873e81530cdc05482290b2216fc1bb81550dc21d4412b8587094e1aaa054c6772071014e19b83690152014c1a0c68d270e006432b84ff266e0d0456286d5970a31ac16f8c548683177c13a82bb040a1b541a083e51e1e0754377852887cb350c3da8d3e868330745bc8c0b05bf100c5a1427595f22c045828a2915e21bbc3e142018d1a4e1c2e082df0bbe1bbc10086cd05761c9c10287f90e0d014e1b48317066e0da4054868d270e17042ef86cd0ac21bb441787390daa17ec15d86d900a63012054c369066e0d0434693870152230413a8c5b189a2e146358c5517ce318461b8c6f0de20f9213ac5df04ea0aec3ec8205949228ec1028a9c8fb30aec47286f10fb23c3c6958bcd11c6350a3eccc0f181630543e1c5a91f011b5636a8c2084eb2be45808af10b521f62054c34106d21a346ce8337270e17042ef86cd09fe02a45428a8d14d62a045308e51153902a69c385c1057602a436a827504a21f0c8db923b07c244e45d48bcd271a2f02366caf9161628a45788ab5157a1b3457146d58daa2f7a1a0c229068120d636a8c208fb32be45758a29156a3ee455e434186d24e1c19b868d0b823a441a085de847b13fc11e4739950a29ac5408a49153228ec54e89a7086a1bec45f423d8bbe0aec47280a90e720ba436a93531fa208f239ccb99174a2f1c5ef83d30e711b5669a88e31aa902a660e8b79181e3014610822d086a023483080a91d79177e4888aa8868317043e9834105761fd21a0c5c10fa60aec47286f11b4a225439388af22ca0b2c3f3883710b61d7c1f086d50bfa177c046915717f60d0413b47d396162bac55a8abd04a21bc43654369866e0da43a787d3113e11ac3ec801888d7316c6338b8518d631545f385010dde11aa3ecc7d9161a355c5b788ab175e35423ecc4cd0fb21bbc34f923503aa3eca3ecc8210cc62d92108c21118ce2b145938a4f18821bbc4e882bd18e1084616f86ef0e4e1a7c10887e703aa1d7c5148a4917ae28ea3e9c74f06d20cdc2b086ed0aeb106c2ba86ed0e4e1f9c3ec4575970a31ac62a8be70fa611aa1b4c337106a15d446081ef8e9e0da469b81ef1be235221b4c8f5120e0b0c48883690feb29dc5248a3b0de23efa1b4c8e50de21fd444a8369031a30fa488cb1916d22c7c51788e316b1241e5808aeb14521cfc3788f0e8aeb0cdc16e874f0aea17042aa81371203196447cc4eb05a623da09bcb0b160e2aa455e873f026d23de16190dc8e8705540ab80288aeb1d3c19b86070cee20e437a843311ea1d0c2ba8a9e91eb316c6268a4f18aa2f9c63087d30de21c6a3a1c575150a1d0c5468a81134e132c723457591ca1bc46d28291112e1a7c0c391b703aa15d469548398cee181c37a86591ade3b1c4f28de90d41))) (q (ReplayFast.packedGroup 6 0x28ec5e3816117490b0600380530d3a087c8a4801d05d21bbc0f682c10dfe2bc44b08c5485831bbc39387e7112621a414f885b0bf624dc00c429f8dde31bc62d85fb22ae140462a4277958a40ec57c420f9842303c48e8c0480b3353c60c8a931a5e33840af84350cb6402a029c01d000e1a4c0298059270e083c12b8277021e31c213bc2570d621f8c08782bd0de2293c5c28be718aa31bc39382e904a213e43e587e7069a09dc0c58baa84db07b45d2405980a6001c38486a704da1b7c9bb85bf0e261abc0e187451eae0fe432d805884db0b7434e93870e1245540bf826d053e0afe5b78c23153e35646388d3704a2057c15d8fe0853f4e1c3f186f104da0a7c5938b1912c22c7a14fd3870fc61bc413682dd057a393412eca4f17ce31bc12e8c5a80a7014c349800680a7032c003870900a64de457b8f030c0a0fac30140538ac2083c9c38053053e0e4437788972476203400c86ef112a1edc435844d057a187472c9234853f014c16e88c10b821554161829189d60b4c5b0405380a62b14460827484db0b745548b0b157a28a439f8af904bb09440af8fe0841f1a7400341d395c62be45828b0b0cce2baa031c90f057e2e72003c01d000d00c66028a6b19ce31044718cd8800f00c49c381d3000e018c10f820e84a731bc6878ceb1a8e356446d852080c7018c5858b07156a2af45788aeb0bfa0ba427c86f122ad08f611e8c1883a700c49c380070ac200b40e9423f9a9e354469f8d4b17aa234c67041d3843e074c107c18103df1bbc4498869053d06060c08c1883a7087c580890d041e2af458281ef078e164c1fe41d1845a0c1c2f78c6a8303353c6a58bd5104212420a2c5fb17a20c42094cbb317b60bf45d240318d1a05143a78063000e00c4094821f03022f541668bda830319ec81c831b030104b6582812d1a95060617486ed06d206040e88895112621ac41987770bf2237c9cd86cc83a334fc5038a931a9634745048d5119c213e42658d5b1cc2244c39b9157246a0f3c1ed81d103a616b40908601056e47e20c0c2e90dda342c6808cf5070a34142fc822d10c6486c8ab87d70a5a0c3a0a2c007006204a43a7821f06361e2a018c129000e051410f938700621bb40c08d3d00c608fc54c8881147508fe11f87d710e209745e08bc704a62f3212ec06305d20974136829111be347a148c06305d2094c12e426d85d22c046a18d19045a17e431a830f0a62210212ec8df1a6108fe03188430ae217e44098bc1178e3bdc5e6403194161fa4018833706be0c0437185aa830329246078c0b1832305460385a905222ef40c3815c828b00743a78145205e04a40c0868d032208f40318d3d0dda184c11f8bdb11c22e9211fc2e903da0f647e785f918d6130c3af41ed9882258457141918cca31320c0c74f02520514376902f183a306460382fd1809051610f80068253001c01680070cf642f40a282e7000e087c33d92710252018c0bd8181047a1bbc0c88bc1178e2f6c51d85011dee17e48d8419183de018c0c8823f00c607b20f7c063156a07bc57c423d9a5e2c145498d4b17aa238c633418180c630746078c0b1832140446f417b830230520a2c0070cf642f4003821f0cf649c40948145005a1bbc0bd8181047a2f045e38a3b04a7140438d423d8302018c174819103de08f411fca4f15022a6428086dd17ad08f60318181032207b6377815f040231ac0f68c54840307543ee41ef8dde2c1c5788a2903db17e4233419185d234c45428c5b15f208b41b081d5103d06066308d2b16022a340af83c482f70b3460e41459a5e2c1460c8a931a962f540af91c1025b40d4633412982521bdc4ff4129800e087c33d9271005a1bdc094812d028a05ec1748be50f2e07b20a2cb7f028a2f220bdc17b0e2e226c3ea830b045a318c4678a8e82f7317469c8877182104b637b812d02f62dfc0a2ca35178605145dc417b8e2e226c3ea817b030231441b08c0883032294430889d108616a4937847f06c222220bdcd2d181a2f5c62b412d890a3172094caf314462ae4576832915f5001e00e800680c7018c5e086fb17b5018e37e86ff1a3d00c669f8d1d1a5e16a411f4007800e00c4374806302524e1c096817b0b2a21bc767837304a505ee018800700c604a40968341270e1ba429b817b0b2a21bc7678373021e095a0bdd38707221bbc38e412d80c60c5c01882f30dbe06040948007270e0bc413686e90dc63c6c16e86530e3e11ac46886ef0bbe04b430c86130ab20b04425815f1fd504b6018938700c61b8c2bc812c8253018c003803105e21b9c34681290696021422583730321018e003803103de018c9c3823d04021a640bd825384ae1bb412e837682f70bcc37485930d8205ea100c23d03de001c100423d83de018c9c380070722150c00c406383de001c018868d047a018c3718af6847b07bc34680070e9e084444f41ef800e00c436f81ef270e1ca42e080530bbe1a1415d86d904a507be00380310d1a1b7c2b081918dda1d3c2ba4007803a00c40c88221045207bc2b38891000d07be7fb81fc832300c411e82ff03de4e1c17a85670cfa0bcc85e86d11b3a05b41f583d103210bd69c382f5060604da0f7c23d00620bcc373868d1fee19dc37a816d089e07bc018868d0dce19dc17986f51fee05b4227883885eb1ba417a85931d9e0fac9bc42f5a70e) (q (ReplayFast.packedGroup 6 0x672087c10f184105fe60e8bdb1a1605fc5b4419d98462f84586877b1aae2dbc70c91c7199d06460c886f105b506466038bb3169e0e141b0866283032ad455e8aeb155205fe1b086f1264104869c38007019e168410f81211c6e0b7409b815b120205820bdd387000e16744b281e90ac200b488c86770342066c69e82dd0fc600c43088ecd02b619640b0815f084905866118be1206a355a0afc6f10586356c91a84291c5d048e2d193990cf21ae400c8397033a2ec490c809f1d060fec8c2847308f21392090c21f1071043e5ef8bd71aa9032e5ea8bd71a95032673384be8167301c7df8bb281132c1c57182fd15d500b63df80c92439001e003870b005a032c04485cd0d1a1cd435781c30165032e34c8ff306460cdc0618694811300b43498089270e001c2ab81910ab61c2c065821f10be08f2065d38703221bc40bd82570d0a13f4065810f02422e140ea82bb0c55048637882510d963a9c186410f8de2176c5f340cba70e0f5a059c1c7268e0b52044c68d005901667938bd680a708547d1402d803a00b2018cb07156a2af45858aeb15f21ad455486fd0bfa1bc427d82f8805b00c40168007270e2f846118a9f18e2156c6a4820102b6057c1958d36806300b4018938718e100c60168031000e014c34e93871ab21dec6118a9f19da354437785fb13ba35242a985bb1a2218cc69b4053805a001c9c3877b17c2308c54f80531a92277410086f102b6057c6888f511a6d014e016800700621a749c38b0d0e1616ec10f817f05ba455415f402d800e4e1c029802d18ce155c42f8c4c805b01649c38053000e00b40f685570dda218c39388830fce359c55a80cb066a3e4a02cc03100a61a749c3805918de319c620903307aa30da02cc053270e001c018869d00b207b404486ed1126083c43480b312c22e945ea8475176502ce5148ae304aa2c02044c00700624e1c02980590d3a1c2c04485cd0b8a164c7a185068113022437784e10a5102260f680890586218c44182d30d6d022655a8a29160a2c041b0901280b3154c2dd869d0dda1cf44318727112e220c3f3885710b62cf46b3808880a74e1c0038059158a014c4638c37189a1bc42ad8c61099a48d410f80b280a7014c9c38059043e2b1409180b3857a2c9a029d38700b22b1402980070e1616ec10f817f22aa0b7459382bd04b901669c38053000e016416181210166231c10f810e8167001c3df855306be4524059412180b20b0c9c380530242087c161812385ba0a42090c0070f7e154c1af821f0167459437887e280b3014c9c38059043e02ca02cc0070aa6087c12b40538d3a00c6003938700621dec6ab8be118462a7c5868c71045a1bf481a82e902be34dc2dd88ab103d00c69c38053000e00c410f805918ce2f9c6358b850dde17e437e82e922ae07bc3f5855718b613ec6264059800e4e1c02980310f9e087c02c81ed0242060437789c7041d0486585893916090166003805300621f3c9c387eb043e05ec11e86ef0e4e07b43f380cb0586155c78787f48063014c10f9387006231046358c6716aa30da018d38700a6001c02c821f058600c45ed8ba517aa1bbc91a82fd09962ecc2a98bcc80630b0c0908031046e0dea018c17b047a00c42658d9082431efc2a9835f0dda459202cd38700a6001c55a8ae3043e28a455e8b07160a1bbc44b82fd24762bac11b827680a7001c02984e7270e01645b78be118462c3463888ab1ab20aec2744059800e014c2739387016601646358205164d0166003805309ce4e1c0598557021d014e016938700a61dec6ab8be118462c3463888ab143d014e9c3802d000e02cc029845b0fd605ec27e82bd02c22f9c6358b85149e25ac4b78c5b05d21bf402c8c4d0de213ec8138893246a455c0918121106613342ff822682c300b49c380b3000e014c3f584fd057a01640b087f480a74e1c01680b305ba014c6358c61164e2e146208211845a0af4265923509fe35e2029c02d270e02cc161800700a61fd416e870b02c2143c78d89fd05b105860bd819103aa1bc434f4053805a4e1c003823700a608440bd40b385ba2c0455a8abd14521cfc562836103aa23546b986431b0901662ab800680a7181c7fb84c109c500b62ad8007800e1a4c02c856700a600b49c38053043e001c34e80b300b21c240f682330dde058454f8d4918e21dec4ee4161800e1c24029938700b202cc34e821f03da08cc3778161114240ca119cf030a12087c69f8a9317aa319c10083e7108a0d244b4815b0c06053c2e341ed957a292460a8c2318322f9c0ea8d6281670164059856681972ad413b8a2881674e1c00380530d3a01640f6802d043e032c3778727112e1f9c8db880d1b2a02ca0b0c20f18dd02ce377816104da083c0598a85151a2a042d488d8816708cc0af91451f2602ca119caf912c22f1a107cb0b12c22f7a065cd3f15262f5469780cb02be080463341eda70e001c029869d043e30846078c19123a3654602405980a6001c8a4869d00b2007441f416183da2e1202cd38700a64524003869d043e1a9c22a870902fe01643778161041e34dc5f08a9f1a4a3564676815f0a020ba437f85fb046505869c380532292001c384817f0d3a1a9c22a821f00b2058410741ed85d21bbc0f68a4f18aa31bc62d86ff0bf6057c280823282c31bbc00380530d3a45241608bc109ba) (ReplayFast.packedGroup 6 0x3b4c0108597045222a42b3402d804200c418d80210062001c01681e7066e1b6c064402d800e00c47698039004240949c384ff026e0284016810f108a0c040308b9e821f4e1c38f86ef10620dda030d38700c2194c16e8567077e006428493950daa120c0ce8379099a23da050c00700623b4c01085970142223c30482f302e6047c0a384448143001c01090250cb100e6010812f0061008600380310072173c05080210ace001c0188597019707a47ae8ee88043001c01885970072028430f8ed30ac2142410f83fd0cb60a8c0108051006e11a473a8b9b0b1a169c0ad93870dae196c00c84eb048204b437780b30daa05841e282d3122642345d2822d19cd02ce0dc8345225102860598031000e02847698597119602a2059c567000e00c40f487511f363ba2050c59702e608e204fc6a50d46036a044cd011a7e351c68c838303c100c600380312382079c01c82f11cce4a5c93b822280c32af458f8c23183a0f946104059859a339a01cd1c103ce0cdc17983a70746284402682e48063001c01c90250062022412d8061270e1a4c376805918d6316c5f38b851882319c62685f909f61bf4174939280b31bb404f80b30142032c67380591749032e06582fd13f23552065cbb300b2342a059cc05180e303c60c86671841028679380ca813f1bb45838ab5157a2bac57c8b050bf21bf417484fb22ad022601c8693000e00e48128061270e00c40448c6b18b62f9c6208c67164e31bc21a809e8113028404486ef18322f5420a839516c9022639688631126225444b87d710d221e491d810f07c2191c0599353011102ce93f8c1c81432c1c55e8b0515521ad4585809f8dde401a030c68d007100c610f800700724e3c2d08693204a1a349c3803118d6316c5f38b85188231345938c6f0bfa13ec21a86fd0de20be2018c039000e40943468d9d0d264e1c9c785a1006206143e4809f10c6225c3eb923b021e10841f0806101124d4c1288bdb1d122f1a04fc6f119f6334468783a5086a3602044cb6917ae2c62030c897236e224c41981228073001c044870900c200e42d1809f01421ae42cd819f00660bcc08e86eb0c1a35f4408409f8072001c044870900c24e1c04f86ed02f61cb443188970fe248ec059891f025224e41c68bde825324e461040b3956a2af45628aa926a62c2a04fc5a32732155c285865b072e2ec404f92cd060a375201cc00701121c240308121270e04a40c0869d007231c462d8c4118ce31846268c6f099610d41ec8465124611d201cc0b31aa200e429a40b385861bb40c2817f0dda22bc41b8897236e02cc0c881231809064637680b322ca1d541b0865083031bb45868ae315d62c0458283d9122e1a7435a412982524e1c00380890e120184090855726f6168434e83fd078e05bc0c8818117ce2e1463382e9109106466118be11a6e35446ac8d2505d21bbc2fd89e6830305fc3778d3f1a5e338468e8f0b1a9d05fe161817f104245920bfd033246a33ac2658d4682df2c345718b0115f22bc47858b0a82534e1c03081290dda05ec396891f270e0184003808902521bb444a887902f6225c91d83e10c8e10844578837236e218c3f8818502de048c1748361249a1d4a0b7cab5157a2aa49a9869d161504a69c3808900c2155c0948be7170a319c62a82e90d3a1bfc14f4129800e16849c3808900c204a434e84170dde225444b869f059621e491d81cd07c206840cd8647010e056c4768f93163d04a60e18b0c824316740f48ee9033605bc7ae839680c302243849387000e01840908229043e04a46388ac518c2313461b8b270de2133470e4129800e4e1c044870900c2087c094817b0fc61bc44318897110648ec6b385dc82f71a74044412983022c32090c00701121c240308605270e04840948c5b188231846268c370d3a38ac6374129843e4e1c00380890e1201840948b0d0ef634445b786f11b5504a69c3800701121c24302812100c20642091cc0f0ade3082030c0cf00c20bfc31141218b3a259488c883d003e0bcc3d94089a70e001c044817b024231ac62d8be7170a319c17486fd0252313427d88de8243048c09086ed18462f845868d371aae34446a88bd70dfa13ec2fc88130fad048609186ed0b4604840509297033e07340ad817f058604b41668c1d1f7e2f6a096cc19025a2f520bfcab50fba2af2090c6ed02420602016c653000e25940f4802d058e00642458487220e252c91c83708247194c35c81230e3e1bbc418417b81124e1c10f88c102f631c46358b85158a2c9c626822d057a1bc444a87b7048d05ee460821f05ba06740c0817f058604843788d89176618fc5a341218586221a044d387024202246358c5b17ce2e146208c670bf21bf417486ef0252313427d93928253155c235408982424e1c003817b038e02240948ced1a2235441ec81ee82530b0c37680b322ca1d540948361180a0bf460e40898dda022458241c7838e194c2ab937b0b420ff41e381ed03df355c2938d5083db07b4161820103de227a100c6ef1b122f546a5852f045a35fa0f7d165246a1d5426588fd19cd07b658385271609071e16e8653033a23e40e1cab5157a2c141448aa882f704849c380070b3a07a42b081a11eba1bb432486f9083504869c3821f05ba05ec0908c7118d631845c28ac518820844593412182f6087c9c381210322))))) (q (q (q (ReplayFast.packedGroup 6 0x6c0038021005a159c8df85a1114d0086016800700363114003802d003600844798140804300b4003801b004205042b391bf0c4a16840188e2700b206847668f9b014e031c033869d25e60064589837080b3064c5cf40318b4205542fa402d800e0bbc00d8021005a03c431283970b3a07a42b08ee90bea14646ee8e830446082c411873106ad00b6003801b004200b412493871a3a34bc280800704924e1c6338b051aa2259478f81e90ac23ba468291070032196c0af402d80361674065800700360084312859d237e07a477485f502ae0fc403380191f3604b2010c01b24ee0082014c72f1391008600380290036087c3ad821b044200842b34029800e006c1778221043e25940f486771dd23e6c053894b018a3f9439983568043168443384808037006c0398029000e21fc00d82ef00421a1c10f9387228e01741ae815b1b2a00c41ae815b00b21bb41ab835f0d3a00b48b2405d8d0e451c34e821f237e0bbc3ad827f04fa017434e85370d3a09d401686ed0fbe1a9c2ea871306be459205ec929152501762cf83fd0cb60f1c02e874301aa2a4c54f8401149d00a600d802900e736fc18b8566805b0b0c0fa4029803600a43439147005a159a02cc073158900b600d8d950053001c00d8029005a02841038059205e159a039caeb14522be457887e1160100c662a8c5b189a00c4630402d803608a42b38029800e21fc8df801b1182167c28580a10ca6006420e82071d060c9c02c83e9009240bc33c8497017a0c240aa82350866162c31d874f023a11ba00dc01b0d26001c00d80730d3a4e1c10f821d04e20484091811f0e12043c177875b0d4e1f7c1ad80db01ba07cc69e80190c921d148228f6300523bc4020818d032a00b2091c21d042e0bbc10f91bf0eb6183c2b080330246055c00c84eb025b374c1b8412385de087c3848858824301cc10f865a823f094c49c86ed18ce33846a88a9304aa34fa087c2ef0eb6240c1fa83b7062903568c58d4e80e7006c010c00700420284103869d00b30bbc0398dc28043001c38482ef0c0a086c375869d1b8603543c7401b800e006c8df821f09fe00843469387021e016408f815700324cdc1b8802900ba28043a18a9314762a640a28a9c823f087c34682ef0eb60a8c42c811f059e36f4216411f8d021b24397860b1209043e00d80210d1a4e1c10f8561021e00641f693370c92447408f8d9d2241047e56084031a6214e46aa410f8036016610f8656805b2a4c5428a6b14ee170c54e40218042001c00d821f0ca613fc10e8059270e043c0e9802d0c9241f408f841f083a031c06b8033014a05f438a411f803219243768029223a1c542de890b03e217bc7dd830717a9043e10f83ec80b30bbc10f821d04c642c431c8f3f02fa0e04019890300321074014843f085e23c41b84029879605c41b84021800e006c10f86530ac200849c380290032017411f83d500b1023647c88ab13d9017613a8ac480534e1c0b7918b047d008610e82ef043e098c858867b0c723cfc1c0817d006600a421782e311e20082014c0330516197c1e581710043031c979801905460dc200dc05d000e13fc4fe810f270e047c0908d9d003616940148a4f188231ac5c28b27004202341168ebc8037158400d41218d1a017208fc2ef271e49540509197040e01ce06a858a80374e1c087800713fa13fc02e82ef023e1d046fb868d232e11542c5817d0436466c14d841f00e60d5c1c083750036048435e83708243320c5cc8b3b198a32b42218cc88037298451d801b1531047e177868d232e04841ab8f3f01420e041ba878f023d0486103812080534e1c087800705de158401482af0e82048c1ae83570142056c0be835f00661a840949165025a1fc43678a8514d63a8c54e401b845a006a096c12922ca1fc436787c5108604b413d808d099e33549378cde8247017401482070d1a0a6a014c00700ba15849c3810f13fa13fc177812306ba0d5c79f80a10f1e05f433e811f0066107433086bb18be03fc0148a61150228ec16f8a98825b2db45ac9145168904a670c838f145e07545af412380ba081c34681218d3609a208eca811bb22a12087c00713fa0bbc9c38aa914522be45718ac515e22c1c046810f16021584575811d06ba3cfc0be80332336107456c83d308063bb208fc3f70c422d6a08ecaeb15522b8c578824b04f21f1c4198de515b1043e28081d50b52063c0ad835d06b2092c1af827908720e3a064ca4f188231ac6388b8511de2c9a02ec2dd000e0bbc27f89fd0cb2032410d805d01aa465c9c3890b02fa00cc22b810f005a01864d7806104960d5c1af8d8922c900b69c3802d18d5043e16e86b5155228a4571873f1da1032632c800713fa13fc16e82ef072e1d3c03180a10496018495990ab06b10286177835d1e7e162a031c2dd155228a4571873f011a3b5a02ec0a100c619dc02e40a18cb219dc30388c50c59018e32c867724e243f4003867724e2196430389fd09fe0b7417786eb0de61cbc2688fef1db2242c125833900c300e45278c4118d62e14593808d117500e601c8b6f17c2355c15d822d20c500e61618fa520c636248a681d1163100c62d4815c805b31bc5c2806300433104637843518b5001e00e80070062173c0038021003a00b43ce86b90acd00b60038031005a1c2401c812115ee159a01cc0070062) (q (ReplayFast.packedGroup 6 0x3ccc7c7818d008214cc08592a081f3037408280f9020603fc82e8eb7201a381c03b803b00aa05b40358f9702d62ed435d817520d2235c0ab862904621d9432d9057027a0a3c83584a124f905d6082905d01fe381c07c8eb702da3e5c5da86bb020640340b580c7018a05d427880d90c7a0a0483790670a56152490886ab07523e3c835865d08c2128c21e8f331036483c6f34177864e415a0bac54101b241c20b9d07109e241a20b8cdb520ad05be30b801882db03fc7038103201a03e475b810520ba12ec06e816b1e661d743d287590eca1d5c02a8d7b031a1f340ec81d710ea09c415990571b6a486c08c906a82d706ac0d48163a57e41ba0b0d2c320c9057e7408e0682bb024c0488273030a4d0482b415780a22ed4314814f0c4a09c43e68f3282ab15147c7414f87e2051e22d81458a663cca0a0ce0720da0bac214916d20cd008601086aa827b11b4275855f07d904de0739314825f18a41f6412d8b061ff2094c4ab0b61048e091800681131c0c0444123824647145fc41239c962e5c00c8123043e2ce2091c01d186a2b5c15d8f9f201209444744121884e047e1a8806a823b0fe42c741138dd6082c08d856a80e3039c038410f80b601f4250922281c70314061838681b318f499b40d581c6412a068c49b08ba22da066d207100a14c42528f4d05c1032e01f806b1f8a039c80a40c9837a06fc45640c181820b0c15e8b2281832d3415d8c4a817b0a1416e40b381b24aba055c2351eda1aba054c0c30f21028656b8abf01822a82046d069094a41ba044c64b0e4900160028a1508462a8c7ec8aa31d3a3c72039c2ed0ffe47641924067840e3e8a031c2131f4501862b1800680bb1594003405981de22ca021c1a50085013606681e28073039442a40319a1233cc2018c90805b06d46dc40079286001a010cff7013d006e0618df4800f001c3ad82ef00361c2c0108301005a0d5c018821d042e134c28881130e16053c39985508063001c3ad82ef00360084180855b028200c40b18557029e055c00c8d7d007214f4346869d0ca60dc46c784ea80731c2c02686ea805b006c010800705de0c0443f8557030a1c2c3ad8207005a09c410e821f04fa09fc26993870726272c1dc87c102ae192432b907d219a394c1228224805b0084003801b05de0c042ad875b005a05040188e830e1614ec0aa819906a61cd2016c2ef0e161cea010c01b000e00b4010821d042e1734287870b05de1d6c8df813d006e044c0a785508043001c177801b0e1600b401c8f3f06ba1e3c37585f701a20d5c10f835f00424e1c2ab86ed0556018a01cc007005a097c131802100361c2c177875b043e087413f80390ba61a6430f88ff00b20ee42ab83f280b3155c2d284df091d00e6016800704c61dbc9c3827d04fe087c8df820d0496008400d865b0032155c37680390e8602f454e4039958a2c3451488c9160100b600382ef00361c2c02c850f0dd600b41ae81790ede00e49c3835706be00842ab805d0eb6088429f4059800e0bbc0168f3f06ba006c385875b0142242c3c786b3009b20743354039800e0bbc016835d0042006c385875b02c600e428781790fd61bac34e83fb0c0e36bc1fa89470d1a194c3f5801909d627ec1b8403985de1d6c01880a0805b00b434d8fe50d1a00b2018c6070d6500b601691950d3a001c3ad82ef00361c2c8df802d0aae058c13283530ede0b740aa81570cb200c427b86e50a2614f429186b30ae6013400c863b08b229dc5278a9f02be28a2018c00705de2334016c00709a2006c38587471172006a010c55b0037001c3b7800705de1d6c00d802102ea165c77f835d233219b42e5851713762d2c3388d8f0785008601680210acd00b601c8d95000e46fc01c801b0b26187c01080070eb6087410b851710fe4e1c01682ef07fa006432d84eb054615ac2b98347168205540ab80b31cf61b54398877d0119008600391bf005a00849c3801b00720c6c2c885bf000e0bbc81c8217043a1d6c168851710fa13d4329856100620a147ae887f0e86153400c403980424e1c016801b000e0184039805900720d7c02ec6ed00c6019c02e4039800e018400d859522d600840168073270e05dc1cb814310fe1bb47f7824b01121f9416e93870ca600e429b408995521cfc8a6405982ee1d6c2df857d07020dfc02c407380c200b4003801b05de36bc2848af7064e0d5c39890bd1cf611dc117406380e634fa030c007005a006c010938700c2018c17780310dda3fa41ab808906be019c039ca9313ba319a033c939108e31bc3f8812880c705dc17790390d123fa41ab838106ea016612191be80632c2c5718b0515d62bc475c823a804300b400d800705de0084858867b02f2087402c4021803604bc01680210cea0b74003801b02ee0e5c0a189fd10fe0bbc34e865300ce00c403140678d3a018437b802d0dda1c62030c01b005a02a2010c01b2072008202cc00705de1d6c7e083fb06ae19cc3978584805b006c00382ef0eb6087c110802d232e05e40b680590b2a1a0c22383e302d501765758a29158a1b145804059843e00b400d800705de465c3ad817902da01642b385931c2d01660169387043e088405580070eb6006c17791972566086c354887f2072189c33e856106720b74018c061019100b600382210436006c3ad84490cee008685e85668037) (ReplayFast.packedGroup 6 0x1ec47c740b581ea403407b905d01f241b424e805b0282025695f806d86be0e2c432839f12c500e607a900d01e6381c07c906d20d2127402d814101ba031c062803f1d5a01ac31787570ec249043fd882d00721ab439986ab20ca19740d482971d0e415c337906a807303e483688050fa214ac07a900d01ee417424e805b028203747a384db20d6175c14c8fdd00f2219495f40138006031c83885410c6248e2001c0c70006003c834907101b2151c29e851e801f030c06280c701f241b483785d9201a0cb475b800f20d601b4007906b0186031406380f920da1764806832d1d6e040482e80950186031406380f920da1764806832d1d6e03ec703803b00aa040482e849f028203743b587670eda4884920882d02ea39fc26b86ad056e45e42d787d1081e419c31780ba801f03e483685d9201a040482e80c3018a031c1968eb701f6381c24f8141075e117c0078aa50ece1d8c91087fb1e0e16a421d400f81f241b422f814101ba0314138827320ae3f9432e843d10361fec92088251cfe0af426b400381f241b4837849f0282003c83480031d6e004c80680fb0202381c82e803b013a41ac22f800b00720ac4446409d81f6381c080905d01f241b424f814101ba01b426a88270eca1dac04ac27104e605c2036c10120ba03ec70380f920da127c0a080c708b6118c05a906720ae0ed4229865d00da00a43de406d84e60a3c1da805b04b207ec2b5806d01aa06c40da8fdd022a3e3a036d241107605d2009c07700b603e4836849f028203740d5806d0026488c412803309aa381c22d845f08c641ac833804b020a41c2036c0f920da127c0a0809d1c0e03f482e8293051e419482b806d1052209c91088190eca025483583af08be3c1c348843b0a623f742b48f8f06a6060a04ac0f920da0374062866f016a081c7f285b704e20d4c0af8094816b116c23183b1076a419a036c14101f241b406e84d509b6116c22f86ad20e201b4835409d835603e4836849f0282037406380331052214426a845b08be118c83590671f0e2792019c141005349047404003801e41a4837800320d60ebc07a900d01ee41740798e0700b603e4836906f028200cc0149066806700fc068845d1052209c154880310320a3c0b54029a0d601f407a900d035603dc82e80f31c0e016c07c906d0282031c062802920ae0a3c3a580590c5e1ab43558405003100a6027827f064e18a4838400381ea40340d580f720ba016c07c906d093e050406e800309aa136c22d86ad20e201b482b904b00664884014406d87620db424940338756419c02781048053050407c906d01ee417424f80dd09aa116c4da84db0d5a03d480681ab01e6381c06380c30816226429585310c5e3e3c24990571d76214c2da85691bbe114437580330e1a050a001c0f5201a03cc70380f920da050406e800301ee41740638293051e419482b866f00da00a4229406d81ee4174147809d20ad003e83780b5001e41ac1dd806d1d6e03dc82e828f20ae0ec404ec09d1b6901b683780b5001e41ac07c906d093e051c3b6882d00d9051e83780b5001e41ac1dd815d1c0e03f407d905d201a0a3c82b814707610576007906b016e03e4836849f028203740ae87570ec2213441684d508b63e1c8b8415f83123f720aec1411d01003e07c906d093e05040ae8829104e490440188190eca003c82e80f701fa057c75b400f828203e48368293051e419482b816d1d6e117c007906709e205d4703817981f60514806400f850e1fdc2b4856d030a003c7ee4175976a39fa0b6c0f31c0e41c40a080f920da13c4833803f08ba0eb40b5ce8712520f7a0aec14101f241b406e84d508ba05aa05ac0f920da41bc24f80011d6e03cc07a8e07016a01b4838906b09e2034483340b59c0e403407c906d02820374001406d828203e483680dd09aa116c036400380aa20a441292410026000c035406da2e241c431e89b50c823d9a000c0f920da41bc24f814101ba031c03b80011f1e015c0da88170ef220943f684d508b6118c22f906720d645c42b485b30a563d02000c07701f241b4837849f0282037406380c5017e000480680fb2152381c82e8055007601b416280b51fba41940ae888d08c605ae833816389e241c20aec1151c0e00ec82e814101f241b406e8bb51d021d643b2816302b901b601d814101f241b406e8757104a01b426a8bb502c7118c27890668017381c01d805520ba01dc07c906d093e050406e80c508be00e426a827104e6209482b82c5016a4ccc7ee835320c9000603b80f920da41bc24f8141018a058c295816b0ff6004c02a80010016381c07e905d0ee241ac22f8039087a09c4139865d1fca415a0b5c14101f241b406e80c7104a13542318f4120cd058e83781ab00ee03e4836849f028203740b588171d3220942b484d508b6117c0b1416b828215244bc4141828241c20b1d17120d505060b180f920da031c27880d90c7a14ac2a08141242241bc07980fb039e3adc80681450ec6213442e416381f241b417590690846419c07fc0ff20e1055e93e814f834e04f60a68f8e820b0ed43c141038096051422f906b076a040a07fc04b01e63adc03b80fb201a03f482e80f920da127402d80ff20d60ed40a68f331f1e042c08187670ec6483c43282e102c5040e314814e81ff03cc75b80f920da117c07d900d029a))) (q (ReplayFast.packedGroup 6 0x77416180708007000475b80f31c0e015407b905d001241bc005900d035603e483685d9093e000c37386e30dd20374062821304ce0c4c1a78fdd20ca01e41c58f7c80033ccc07c906d001241bc005900d0bb2127c0a080dd008206340369067000227a40484001800203e483680c708b6117c4f2906a801700248378003018e030c062832d02023adc82e8f3300161e4c007827104e6004c82b8fdd0362084c133818b021a4bfa007c00b0ece030c06280c7065a3adc07d8e070076000407c906d01ba12f4552809320ce41ac22d89e48017030c06280c7065a3adc07d80331c0d00062b4800100163f7400781071d6d003e2b4800b1fba000407a80992019002e0018001030a02a2000c0f920da0024837849f028203740088eb7007e403407d81011c0e4174000800b02923e3c04a8f91001e3f7204ac03b00aa01dc3c9920324821da43ba8e7f0562023a007c10120ba03ec703814100261e52005c009001e41a48378003036206d40db8fdd1f1e419418c92c4800300fc806810101f6004475b800920de025405b8001001641a404e906a812b037407c906d02820024837849f00223adc01f900d01f6381c080905d013601b483385b3012a02d60a48f8e813700ec428884f10a649043b2882b1cfe023c15e84da812b002483780c70a5614c47a0906880db118c4f487f6807f002483781ab01f241b42ec80dd03b2002483781ab01f241b42ec849f0f3e00e642685b4802303e4836800920de127c001814101ba03cc07b80f51c0e417480680550bb2004401c90650716076c036879e807306ac436852b0b661fb43d481d8802303e4836800920de03d480685d901e6381c0a080dd018e3e3c3cc87a30f3e490406680cb016a41a496e90668013000c0a080f920da037400880ff201a045c0049067012a381c065803f0eae1d643ae92d50eca1e9401c8fdd01361fdc77981d91d6e175c07b801b20ba15a41c5816720ca0444082409b81fe403401c8fdd0133061c79940398012419c0a080f901fe025470380cb0eae1fec01c800320da030c08d817d040602ea04ac03901fe403400180c301e63adc0a180948073002483380ff201a050407c906d0072026407e80f320ba3adc3a684631b421ccc832839f0716309204cc0391fba061400490670006004407f900d022e050407c906d01ba381c065803f0f5e1d5c3ae8ef31d6e4b543d280f703b241742eb838b003641942b4886d02ce04447c74039830a00248338003002203fc80681170dce1b8c374814101f241b406e80c50206381c02a80cb0f5e490475b80f70072026404d905d0626271482b906b0936412a081c185012b00248338003002203fc806811701f241b406e80fd01e6417475b87f70ed21e943998160801303fc806814101f241b406e80091c0e03f4079905d1d6e052c834805b093a05140818f3303320104009808f012a1d8a081c0ff201a002470380f31d6e051407e80110006050407c906d01ba030c062814710da0a9c7c78fdd2562040c8384147a0ba4034832839f256d051600180c3030a050e0c487911fb9045e0d481a720ca04164368f8e81ab3c147ee400981fe403408b8f8f034e019402a800301f241b406e814b20d2127408280f720ba0354920904b20ae084c0a1807d00f241ac7ee811b0011050e0a192be81ab050406e80d48287019407f900d029641a408280f720ba03e4836849d00aa05044328757028e02d208bc0030022030c08b82ed028503fe07f9067017e031c062833d20ba030c1968eb701f6381c0a080f920da051422d845f20d60ed40968fdd02d2041c3ca41698006031405f827104e6415c104805105f6099a0a2c141000603144a8827104e6415c10482ef04cd03fe06380c501860cb475b80fb1c0e03e483680ff1fba1ebc083c18b1e6503fe06180c5018e0cb475b80f920da118c05f833d20ba03ec703801100261dac3b187fb0bd2006c14c80bb8ad2041a009c0030dce1b8c37480c504e209cc05d401181f241b4295801120ce004c7038fc50eae20143e880fe820f0a1c8354013802603fe2a090688027004483380f31d6e03e483684630a561f4440387650025004607c906d002212740b940bb8626415a05ace0702823a040388eb701ee30e2008c73320ca02fc06380c5016a403419e905d052614ac0a080dd0a8215148348f8f0366004205ad0650a56050406e81a9016a381c07e905d052615042a2906900223e3a05ac0f920da150405d9068802703cc0bc8eb68007000c0099069016a3adc08380ff20ce016c07c906d093a118c95f80fb201a03f482e807710ca1d8c0a2415f82de0f7a07fc107002603fc8344107816a3adc0099069000605047038105020e41c40af814720cd057e07c906d093a169c0a080dd07563a0401d87590ec2200441683df177a13520a3c6290031041e22d80b51d6e03e4836800308be41ac2bf89b50881041675b8e0701f241b424e814101ba073401980bb020e1d9c3c987a310520abc7408757020a419c0a384d51cde116c22f815d9fba3e2c835414780ee03e4836849d00b603746bd85d7003615a40a2845f20d6160c7ee8189034a075c0b4881706c64592082ce810eb220043ab88050076118c3e885330e6e1e0205ac14101ba03cc70380b501ab01ac01e8f32816b000c0099069016a1d5a05dc52b0a8a) (q (ReplayFast.packedGroup 6 0x12e83680e51e6601040258e07020a41ac9509310820b012c703807120da03947998041010e00543b8906924f20482025c07120da0394799804b02a640340a68f8f01fe41a424e810520d60ed40888015020d04460d3804103fe378422d8436820f0214001906d01ca175c2ec906f09620a647ee8091098e132c091409180ae3ccc020800101224d8c0b2828d0b624192082c0e50082117c950809081ff01c40a9900d029a3e3c0d3906d1e66052c082906f0ee21764835845f03fd01c683690670fee1d9c3bf87af1c0e3ccc02081251e66042c09e40038d5a41b40728f33008201c407f852b020a41a4001906702a60054806814d20d63e3c22f8ab11e120242001c49d000504160728f33008215042a4906f1f1e03f408587850eca47a43fb8091024e419c22d851b00964c9a07fc0710d5a41b40728f33008203fc834877120d6117c24d80910eda20b426c906d020241bc2ec810382a64032080c693255503fe356906d1e66010424e80ff20ce000e2318423000503fe038809980021e1a038c6ad20da039479980411c0e1ebc83380711d02024c3ab876108b6117c96a882d20d6021400a877120d2127426d85d701fe41bc14c8f831fba15a473e8099201903fe3d380cd016a4032038d06d1c0e1ebc83386ad01ca0bac03883b3029641c48358b8120de4c4422f87670eda483c41684d90bae03f45a0864d07660bdc2b340fd9e6614ac2a48fdb1f1d03ee0008479010a0ed40f59354802b0ed42958f33002a01c4773854920de3e3c0da8de70f0a1e243b2875d1d02381c0258153201a155c3618532802b0054836807b894e11b406989672019005600a8e070aae01ea00ac0e501f641a424e8f33008214ac0358757100a102c00a80fd1f1e1514837803b01fe403201dcf33031a176401d40ff8a5641a407d80e51e660104035849d0eae20142058015016a03f640a8789010a3ccc0008fc705c2419418e906e80f7487c75b80fb076a41a424e852b00960fbc22d8f3302a605348068f8f0a66069c03d876281f70ed425d852b1e660bac0258e6d02a6155c1f78eb7201a053422d85331f1e1d9c9078ab080e33b9c000906f01f61e1c03840fb876a12bc8c9921101f62734115860d022503ee3b8852b095e000422d846d08f241b475b80e5093e03ec7c78787012903ee03b8f330002042c0da88091bce0a343c285d10eca14cc80640719c0e3b9c3b8852b1e6600f47ee80fb08b611b423c906d012a3adc0728f8f031601c404840fb876a45c418f805107dd0266799818b021a1d5c3ac92d50eca02640b340f99e663f740c58e0720ce1ebc83684a712cd0266799818b000206c40d7906f20ca12c41a18333013103ce79984bb00023e3c0d380dd0a5603cc22d853303fe1d8c3fd8e051d5603de790906881e73e3c06e81a71e6603dc833846103fe175c07940f78a563e3c16490691e023a6a079c0011b26313c76140dd9e66042c0c680411ad22ac2021c45b1e6610cc236847301ee419c75b87670ed21d9403b80e1241e1e940218fdd01ba053482c8f8f0a562ac2021cf330976043473780431bb239ac09e40dd9e6603740e285831eda14ac2a280f195623e3a06ed06900b63ccc000906f011a06ac05d927d1bce0a347c781c10b11034e83484a70002034c0798e071e0213bc276906f01ba3adc02380a701e20f2a079c0d320d2129c799800100ca039c07987570eba20143d280f9030a063475b80a511f639e426280230b06419c46b845320de02341d580cd08163e3c29581c10fde4acc2c4826306f903e6253800109da175c2f381d9035641ba079c0e71e6600f4032806b11ae0ed441d907081a741a40e68f331fba04340c381a501a6381c01e80e701f21e8c3d0924123fa01ac0b380f311ad03e60e6906901a6381c0738f331fba06940c384a7000207642eb84ec81a73f7425380011e0213b483785ed01a63adc023819b014903de799845b08e603d62998eb681e715a48b440dd8bae03742f9900c81bb01dc252805b1e6600040d580e1031a4c540ec828d0f46162490781c11f1e14c46f340d39e66010403b84a500b6175c08681b1031617cc80680e11cde1eb498a87a104e20a348fe81670f7215a419f824d0d2e186c82b40d19f1e042c17040bb8a6204f2008c5c9002102b622d845f07de013c75b40a99e6607240df81c51f1e40347ee81870f3100462eb906d20ce004405681a320ce175c8368f330ee241ac22e8153201a07fc75b8a650b3a22f2008d0670bae41b40548011016f054c70340a9a0ce175c836900d015202b67038011813a0042054c771027a419c836906b08ba126c03e80ef0bae3ccc0008057034e07fc75b807f14ca061498a828d096e036a04ecfc5253a034204dc0ad1e6900ee06f8e8100761d7483787a501a5026682b887520b902562a482ea81273a0406f8fb080df381c0378e811872496475b407b900a481c2058015026900ee077803b1d021d643ae87650f4a02449888e6f08b60572038cf091cd501b618e906480b348c4734403f88b6364a019c64f2365004e314865680231dc4835400f8e560004918400b88f61caa004c2a1096641fa001c0e520460242000c0011d6e03cc70380f720ba0024837800b201a03e4836814101ba003c82b827f0005003e02a81ab0bb2127c03d828f1d76412c02c87a52482) (ReplayFast.packedGroup 6 0x20c09c40599e662ac402c8e0701ba010a02cc7890eba483c3d180b1051a3ccc0099067008a00440d5800100ca01ac03488d720e212a435d84f30bae07741c482b50be24172009c1cd00261f6c0ac401380f2002c8358011094606ac03e87db1c0e015407380591fba07048388085010241a42b483af1216060c03d8137021e175c2d49221082218bc0098d8f09d60ffc32783c081031f6c703907100b23f74073805500f2002c8358011094606ac03e808520d2020409b927d0bae2064755845b0d7613aa040c1c100f70204000807a810b152416440599c0e039c799803d00aa01e4005906b0022128c0d5807d000215b42818e7d24064b543b487750f3e0a340eb8389056a41744f9805904e2023c75b407b851a12b406d40799e6606140c68e791d6d01de75b807188c211c200acfcd24f900468378011002a01c4001804305d501c683780010956179c279806d8d7641c2021d1071d6d00568378f33000200540218e07007a039c03587590eca01b425585e709da116c24180f480db3ccc83780431c0e00f4073806b0eae4b54903800b20d6004483484a100b601f40018eb700da3e3c08581a70266205c03881c503963f7483283670f7101b683780031d6e01fc00890691e66010c703803d01ce01ac3ab8001039201c40d4806c80e301fc005906b0942016c03e8001102e0a3425c80da8087026400a40039e6606340014015802a00ae07080e711863ada00ac02b0956002c835801120d212841d79067008600543d087850eb23ccc022805b00fa00040358e07029e49f4146814d1f1e042c099807100fe036c09481c520ca3f741b2923e80e3000401584ab1e66419c022800b20d6004483484a1075e010c00a875900d6381c0a68f8f09da13cc33f845b1d6e12540c680f30b462374048402b801641ac008906909420ebc8338043002a209c3ac802b081a016c0e6807d20da032c077845d1e8e381c0ab86ad0c5e3ccc022800b20d60a3425c86ab0cba006430b8a028087419c005906b002241a42508f330bae179c83680ef08ba027426a8e07104e20ac3b287a50a663adc5328185029a1e647c7402b801641ac0089069075e12844039221105200542eb85e720da03bc22e84d4802b20047998045001641ac000801520da12ac276845b02bd0056400845d02bd00460e68001002a15040088541096a106401192ab00020054836814b20ce00ac0448042805700ac2a084b508320ef40118001002a052c2b39379272a153c2ea80a502b2071475b8e9501fd010e8ba8e0708520062015d2ab0a8212d420c8001002a052c005848f0a1600442b38703005616542a78e14805712d420c83bd004612348c086832635005625a85e7020213ca005c07700163adc015900d1e660634001801520ce0114069845b0086381c46b80928097015c01cc0551f1e0534703400b807211f400540398056403400a90671e66000403d906d01de01c406b8499096241bc02581ab0bb207640c28187079602947ee8e07003e3f1401c817c80e301ec836802b201a00548338f33011a01c429585410a8a41a47c7849d08461a3c8c88ab080e301c4046802b00f2381c1e58ecd010a17840cd936b0b06397a042c0791c0e0f2c0c2807b20da127402d808d005640340778f3305323f740cd810d0b2e175422a81cb20ca025c337905680f301ec8368087011a00ac8068f3300f2175c14c88b11fb901e603d906d002a419c7e2875d0f4a127402d808d0056403407780851e66000405480db051a01e47ee8583013e115203cc079034a061c09b408d8056403403d906d01de0054833800120de127c0d585d9009607640c283cb014a381c0118fc508a200e63ab85690071012e3cf804b00e2005483387a324823f14703922120de02ec3e84087802a419c211807080f700ac80680d3204248443458fd2805700ac75b807b094e11cc4b3407ba0da01ec03880b5093a01ec043801520ce054c7038fc50eae481c92080eb00aa0004170906f0bd20a6414e8fdd051a01e40d69222810f3ccc08580b480f70054833804b0eae3f1405b404b8a5600548338805240e1f44834854101fa41ba015c1530056021c70380df009601de1dd828120e1012e703852b002a419c799906911ae047c3ab8805240e1a3c05c808d1bce0552015c01502a600ac3b888d680570054799802b1fba062c0a98e0720ce0114049845b01f100ae03b8f3302923e3c085802b20de06d40258505051a1dc4834808d0a62202406f80b6809705247c7802b20de3ccc085801520ce41b402580718ee241a2025c423093a010617085310f1a203c34740159e6603ec75b80150ee241a4020906d000603940c6818b201a3f740a98e0705d6047c3ab81491f1e0334015906e808303ec75b80150ee201ea01dcf330376070406a900c80133f540354003a0e2000c82e81051c0e01c40288f33009604347ee810b1f1e18a4004879504e209cc0bb400980a20204175809507663ea420e92b30a4a04ea001c1051e66012c0858f8f00e2000c059827100120bac04a83b31bd61062004c1051c0e01c4799804b021a3f74040810b1f1e41b402080010126116c22f906b076a04b4837803b00124032082c09900e102ce7038f330096042c7c7810d1fba01c400180870f2a0bac04a83b3083a106495981490e2202cc198813f06a9)))) (q (q (ReplayFast.packedGroup 6 0x28400e8abf03aa017456740038032001c38080028023388c3918e2e801f1cd443686ea801708b40004009873a35f2001c64f026100060078e070012000c80680010022419c005842920e241b425485f31275002e009906f001600448338f33001e381c01e80090006403400080fd0f121d747e28cef1d0241b40748eb7095217cc739905d090e13cc0a886c700dd004e00585410011002e005906d005e0022005c00b20d6004483383ad001e381c075842908ba05bc506401182c60026001900d0292003c7c79069001641ac7998e07007a002400880131e0d0046001801f2019002600a8e0700123e3c8348003201a14ac298906f0022007e17585b920e10046001900d0bd206fc799803d001641ac834801120da03ac03587570ff6007c7554011a0d2000c806800b20d60dbc008856909063aac75b8029103500567998e07007a00247c7810b001641ac83483af0942000c806906711ae010400a906f0a5617a4010906d06de15a4755881b1006057a010c003201a06fc005906b1f8a1d5c3fd8287003f15a450e4011800640340008010802b011434780139016203c3c48761015e379a007c00302050026004906d08b6003a008c5eb189d003e001900d0be601b4275400988b6002c8358003201a117c22e8eb720ce39c40cb800e80073ccc000801103560024836800301de176475b801320ce005422d8f2d030a07643d1920f003e41a401380d0803f002483680031d6e004c8338001002a116c796804f014e002c83583b3015a0fc42d09118802b00240018eb7002a015446140158022002483685d901de002c83584a3035601f479980150552488c93e9315241e48b40c281871fba007c834802705d63e3c01d9096803f004c83383b30042007c7c74021800200240018eb70026419c02780a304e201fc08a890b0fde00dc130833f06a607ec9359056802b00240018eb70026419c027807f002a3e3c0108023004f00248348027029a0baa013c00b20d60ebc9209221001241b40778f33004e00ec6778e0680470ecc9808dd30e1e19142a5858e804300240018eb70026419c027801120da176407781ab001641ac00087a3105207640ee917d030a0ae4051828320b900561468009002241b42ec80ef0356000400a905d00421ab400f920f0f4647cc0ee401f9e66042c0099067003e0042010cf330216004c8338009002241b42ec80ef001641ac2518020802b3ccc085801320ce0044004906d0bb203bc005906b09460054010c4d91052483c00fcab105c214ac2e49068802b3ccc085801320ce0044004906d0bb203bc0d582b920e2077427887a320d2483c17040138012000c75b801120da1764005906b013a230a004c0090026419c00881ab001641ac7998015003e3adc07084610a6601943b387630b52483c08c8ab10071007e0048013002206ac005906b1e66008c834802b021e0084907801e80470024005906b0022128c0d5807d0002008c2a480fd1f1e1e2402b804b0ee900860048f330026419c02280110356002c835802b021e4884920803e802b0054004800b20d6004c83383ad1e66011400884a30356010c75b802d20d200ac08780212442490440c843b07a600fe0358f070076381a016c00b20d6128c7998001004614ac2a480fd1f1e1e1401688190bae00fc21d4043875a118429987f30875008e3dd80230952010c83b84a90086364c4b280a48087121c137922480430024005906b0022128c0d5807d00b600ac93e40159e66004c83380450022002c83580151fba04340c3856d0042049a00ac01320ce00440d5800b20d63ccc00a85d700ca3adc02180e701da381c82e80470135010e00a80431f1e053402c406588c207fa02cc5ed0bae0024799801320ce0114005906b0022128c0d585a700fa381c02a813724460614920890b00d618542c388d70a2a1eea021c0150bda175c0048f330026419c022800b20d6004425181ab00fa00040858de100e220240c28eb70a5614c483487bb0046102200ac009001641ac0099067075a3ccc0228011094606ac03e8001002a13ac279845b095241a402d802b2446483c40183dd003f235c0a680bb01e100560099067001641ac799801501ae07047c7810b00e23adc0258f3302160024005906b0022128c0d5807d101214ac29890690d26107a00ac0091e66004c8338045001641ac00884a3035601f402c801f002a3adc02580431c0e01549119241241e01ac46b9071095203f420f864d0acd010e00a80428097039c46140158012004c833800b20d6004425181ab00fa3ccc07084610096005200fd067001641ac799800126f20e6c0be822f003e0424052807680b301640c280091e66004c8338045001641ac00884a3035601f4703805501ce3e14911405982b6002c83591071d6e05340794021879a39f2004c001001214ac0108e0701ee00ee05d801080430194004852b0026008446b802fa0e212a431e841e8043004c03280090a560a348338011039a0004010906909521eec01780db00760562010cf33008a02c40358757051a002c83584a300023ab4066862f1f1e01a482e803b095a1afc01080188077002c83581c11e6e00ea004c0b11e66004c8338045001641ac02c8f8f00f2381c03d906911ae002203dc4a90a92107c31e907080f3016409e406980020a4c147906520ae) (q (ReplayFast.packedGroup 5 0x24003833b0ac6157400e802100020b740198089266e00c43788027024600fc5c1803b007900fe19d802100160cec00e91c50042022463482bb1f7e306a01ec2bb216d00ee5ec8403177d00c601880c1216d00ce000800706760024091801d0aba158c02f8033007200f401d8d031272343201ecd1b1272348201dc02109f200ec15d803d0856353201ec4f912ae2f4c7df91bf182d00ee5b1895716d500e60048007067619a48d940339896314c2158c648003001c19d8009024600748d9855d0ac600046258c5309f2087c32a8c650d3a255c6364001843e001c19d801d0012048c2ae91b30ac61954000803302a603242098637237e005418d863d054900ce00391c50002001c19d80092366195434e8033003a1a743438039220e0094033828a8073001c19d855d0e020c04007c159006a1ba4373800e80670024003833b23661954091856309d60fb401980378c7a09aa01ac30102b20bcc2f240338012001c19d801d07960094180921905e600bc0718959152224e454d4001800e0cec2ae87012386458437486e705e6005c00081590bca003a000c017000e0cec380856307da002427591c5003a009c09180210aba07340ef86af0b4e12e42ea8fed017a00cc02680008067017c4984017800e470c17991c5003a054c88380168007000c09182bd1bf1009e003863f2365005e0038701002d009600482a1085d005e0d08199002e165c14a40158e020092004c0070676001c380801d002a04ac01592190ac6030c00491bf004e1aba017cf69054e22b2015c2ed029a0c92000c001073100560308009005612ec003801504d6001c671855d266d002600387012366193c00486bd0d1a0fb403a8d8b0c3e018c1e4402d85da362a015c00723661aec0064001800209147194027800e01742ae8ce3255646cc3279219009212fc00d868d0636009a004c2ef00a20ee40044027800e187c38080c3018e17542bb857b0b2e46cc00a82d70e661aec268805326fa0f2c1354023819207e2010d387161a00848e28aba80434e1c586805d15fe00745618023144e075409191c30ac62ba437880270042022c581402180422acc174801d15860d84484821f04422a9c0fe93511611008e9c38b0d0ac6008a013c12300ba06e428e8afe80470074561802115664e1c586833b237e2aec091805d15d21bc40138029039a008a014c5a303360b1c70a855d2565009e0dc821880470d8491b4021a70e392c586401f806a0e82009c051049d000e00c8007003a2afc001821f1542004c3278e4d0245000e00180070de20064564833b019d005601980188027472c0034003803a288400c821f0006) (ReplayFast.packedGroup 4 0x2c4a191c5002e000c0088009005200d41f6802280130024003833b2366004432a800b128600748e2855d0e02077c0f286af097245fc76985808023000c003800b0676250c00b855d2366002404492770c524cdc3a440038016250c00b80070676061400e91b30012006493b8629043e189c27582dd00061cac006901f216a00440cb87af1d95002e003833b2366006c00c8629000e0cec00d80190112002400e855d0e02087c16e8003203e032431b85e303ee002c8df80150442007a011c007067600742ae91b300121c0435780d9046a10c200fc007067615748d9801d01b2002438080890c42047400f850c8043001c19d91b30e02158c31480131b1600e4343917b05de018c244828a8037001c19d801d23661c042b180210062009c0648023237e006c357800b0c9600b200dc007067615748d98563003604bc18d8012806313c48d940278042001c19d801d0aba46cc3808563001218a432a802d07da35f41dc82ef0d4e21bc05580151b46030c3c34021800e0cec00e855d0012009c99b8031004240aa018c153082609aa013c007067600748d98009004e054c2098036804f001c19d91b3205618f4010c2ad205a108c1b590308003250c000400b86760524039400180120084003833b004e0004019808900622c5c0058b668063))) (q (ReplayFast.packedGroup 2 0x448df91b30aba158c90c8049002602fc06280c3018e1abc2ea801f097d001600284c900190046095802a8017250c003833b0016000c0e68034801f001c19d91b30ac60084097400b800e22b400181cd0676007438091bf065e0562004c003039a001c19d855d0e02250c8e18017001d000e003833b0ac6) (q (ReplayFast.packedGroup 1 0x734004800b220e46fc008800d004a087c180801924320dac024800f05e600bc05f80c3018e101c35785d510de0364002400d800e0cec00e87010016) (ReplayFast.packedGroup 0 0xba001c380833b2366157400e80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40331 : (runProg 6 (evenMask 217) (s40331,get4 s40331 0) p40331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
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
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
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
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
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
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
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
  have u18 := (R u82 Z864 82)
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
  have good : Claims4 f s40331 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,Z7377,(R u1 Z3 1)⟩,⟨(R u1 Z827 1),Z4668,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1770,Z5536,Z1770,Z1770⟩,⟨(R u57 Z2522 57),(R Z6791 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3823,Z7613,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u82 Z1109 82),Z5027,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1962,(R Z5660 u100 100),Z1962,Z1962⟩,⟨(R u126 Z2813 126),(R Z6898 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4166 u84 84),(R Z7760 u28 28),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5176 u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u57 Z2095 57),Z5772,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7034 u52 52),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z650,(R Z4484 u100 100),Z650,Z650⟩,⟨(R u127 Z1594 127),Z5439,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2334,Z6469,Z2334,Z2334⟩,⟨Z3417,Z7182,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3675,Z7436,(R u65 Z22 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z4909 u84 84) u100 100),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1817,Z5582,Z1817,Z1817⟩,⟨(R u82 Z2590 82),Z6824,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨Z293,Z3861,Z7661,Z293⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5061 u84 84) u100 100),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u7 Z1990 7),(R Z5678 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2864 119),Z6934,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨Z447,Z4224,(R Z7806 u52 52),Z447⟩,⟨Z1389,(R Z5235 u100 100),Z1389,Z1389⟩,⟨(R (R Z2159 u44 44) u46 46),Z5811,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u108 Z3107 108),(R Z7069 u74 74),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4506 u100 100),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5459,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),(R Z6721 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,Z7242,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7463,(R u1 Z40 1)⟩,⟨(R Z967 u84 84),Z4968,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z5606,Z1897,Z1897⟩,⟨Z2647,Z6849,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z319 71),Z3915,Z7698,(R u71 Z319 71)⟩,⟨Z1197,(R Z5121 u84 84),Z1197,Z1197⟩,⟨Z2035,(R Z5698 u100 100),Z2035,Z2035⟩,⟨Z2916,(R Z6969 u52 52),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z529 76),Z4348,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1458,Z5262,Z1458,Z1458⟩,⟨(R u108 Z2220 108),Z5843,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3322,(R Z7112 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z742 71),Z4560,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z5479,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,(R Z6742 u74 74),Z2432,Z2432⟩,⟨Z3524,Z7275,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,Z7582,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R Z5000 u100 100),Z1054,Z1054⟩,⟨Z1931,Z5636,Z1931,Z1931⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6872 u52 52),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4082,(R Z7735 u28 28),(R u7 Z336 7)⟩,⟨Z1232,(R Z5145 u84 84),Z1232,Z1232⟩,⟨Z2064,Z5741,Z2064,Z2064⟩,⟨(R u121 Z2956 121),(R Z6996 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z615,(R Z4422 u100 100),Z615,Z615⟩,⟨Z1554,Z5299,Z1554,Z1554⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6005,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3359,(R Z7149 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z788,Z4616,Z788,Z788⟩,⟨Z1743,Z5506,Z1743,Z1743⟩,⟨(R u108 Z2481 108),(R Z6769 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3593,Z7332,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7385,(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z845 65) 82),Z4687,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1779,Z5553,Z1779,Z1779⟩,⟨(R u121 Z2541 121),Z6809,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z263,Z3830,Z7620,Z263⟩,⟨(R u82 Z1121 82),Z5037,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1968,(R Z5665 u100 100),Z1968,Z1968⟩,⟨Z2821,Z6910,Z2821,Z2821⟩⟩,⟨⟨Z387,(R Z4180 u84 84),Z7771,Z387⟩,⟨Z1361,(R Z5187 u84 84),Z1361,Z1361⟩,⟨(R u121 Z2115 121),Z5780,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7047 u74 74),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z654,(R Z4490 u100 100),Z654,Z654⟩,⟨Z1606,(R Z5444 u100 100),Z1606,Z1606⟩,⟨(R Z2344 u125 125),(R Z6525 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,Z7197,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R Z7444 u28 28),(R u65 Z27 65)⟩,⟨Z922,(R Z4919 u84 84),Z922,Z922⟩,⟨Z1831,(R Z5589 u100 100),Z1831,Z1831⟩,⟨(R u82 Z2602 82),Z6832,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨Z297,Z3866,Z7668,Z297⟩,⟨(R u71 Z1172 71),(R Z5071 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),(R Z5683 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6938,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4316,(R Z7825 u52 52),(R (R Z464 u12 12) u26 26)⟩,⟨Z1393,(R Z5247 u100 100),Z1393,Z1393⟩,⟨(R (R Z2187 u74 74) u122 122),Z5819,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u126 Z3207 126),(R Z7074 u74 74),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4518,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z5465,Z1659,Z1659⟩,⟨Z2402,Z6726,Z2402,Z2402⟩,⟨Z3475,(R Z7250 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3739,Z7469,(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z4977,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1903,Z5613,Z1903,Z1903⟩,⟨Z2693,(R Z6854 u52 52),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z324 71),Z3939,Z7707,(R u71 Z324 71)⟩,⟨Z1206,(R (R Z5128 u84 84) u100 100),Z1206,Z1206⟩,⟨Z2042,(R Z5703 u100 100),Z2042,Z2042⟩,⟨(R Z2930 u128 128),Z6976,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4358,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5272,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2224 108),Z5850,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3327,(R Z7122 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z749 71),Z4568,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1713,Z5488,Z1713,Z1713⟩,⟨(R u127 Z2437 127),Z6748,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3531,(R Z7285 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3778,(R Z7590 u28 28),(R Z162 u12 12)⟩,⟨Z1072,Z5008,Z1072,Z1072⟩,⟨(R (R Z1949 u46 46) u54 54),Z5644,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u119 Z2749 119),(R Z6884 u74 74),(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R u7 Z340 7),Z4090,(R Z7741 u28 28),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5154 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2076,Z5747,Z2076,Z2076⟩,⟨(R u121 Z2963 121),Z7003,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z623,Z4442,Z623,Z623⟩,⟨Z1574,Z5305,Z1574,Z1574⟩,⟨Z2295,Z6077,Z2295,Z2295⟩,⟨Z3376,(R Z7155 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z797 76),Z4636,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1756,(R Z5521 u100 100),Z1756,Z1756⟩,⟨(R u108 Z2487 108),Z6774,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3608,Z7347,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3653,Z7416,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z4704,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z5566,Z1791,Z1791⟩,⟨(R u121 Z2548 121),Z6813,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z269,Z3837,Z7636,Z269⟩,⟨(R u7 Z1135 7),Z5044,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1973,(R Z5669 u100 100),Z1973,Z1973⟩,⟨(R u119 Z2855 119),Z6920,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4206 u100 100),Z7777,(R u1 Z398 1)⟩,⟨Z1369,Z5212,Z1369,Z1369⟩,⟨(R u121 Z2123 121),Z5786,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),(R Z7056 u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4497 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5448 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2377 126),Z6653,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z7219,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7448 u28 28),(R u65 Z31 65)⟩,⟨Z930,(R Z4954 u100 100),Z930,Z930⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5593 u100 100),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6839 u28 28),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z305 7),Z3875,(R Z7676 u52 52),(R u7 Z305 7)⟩,⟨Z1183,(R Z5098 u84 84),Z1183,Z1183⟩,⟨(R u71 Z2018 71),(R Z5688 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z6943,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z512,Z4328,Z512,Z512⟩,⟨(R u76 Z1426 76),(R Z5251 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2207,Z5830,Z2207,Z2207⟩,⟨(R u127 Z3256 127),(R Z7079 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4528,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1680,Z5470,Z1680,Z1680⟩,⟨Z2412,(R Z6732 u74 74),Z2412,Z2412⟩,⟨Z3503,Z7259,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3753,Z7476,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1032,(R Z4991 u100 100),Z1032,Z1032⟩,⟨Z1919,Z5619,Z1919,Z1919⟩,⟨(R Z2713 u100 100),Z6860,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z328 71),Z3967,Z7713,(R u71 Z328 71)⟩,⟨Z1217,(R (R Z5132 u84 84) u100 100),Z1217,Z1217⟩,⟨Z2049,Z5715,Z2049,Z2049⟩,⟨(R u57 Z2939 57),Z6986,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4372,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1485,Z5279,Z1485,Z1485⟩,⟨Z2241,Z5860,Z2241,Z2241⟩,⟨Z3337,(R (R Z7130 u28 28) u74 74),Z3337,Z3337⟩⟩,⟨⟨Z762,Z4592,Z762,Z762⟩,⟨Z1720,Z5495,Z1720,Z1720⟩,⟨(R u127 Z2441 127),Z6756,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3547,Z7298,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3786,(R (R Z7595 u28 28) u52 52),(R Z166 u12 12)⟩,⟨Z1076,Z5016,Z1076,Z1076⟩,⟨Z1953,Z5650,Z1953,Z1953⟩,⟨Z2764,(R Z6889 u74 74),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),Z4102,(R (R Z7746 u28 28) u52 52),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5163 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2080,Z5757,Z2080,Z2080⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7014 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z631,(R Z4470 u100 100),Z631,Z631⟩,⟨Z1580,(R Z5419 u100 100),Z1580,Z1580⟩,⟨(R (R Z2318 u46 46) u61 61),Z6281,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3384,(R (R Z7161 u52 52) u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z801 76),Z4644,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1761 u100 100),(R Z5525 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2495,Z6782,Z2495,Z2495⟩,⟨Z3615,(R Z7357 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,Z7427,(R u1 Z18 1)⟩,⟨(R u82 Z897 82),Z4714,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1813 u100 100),Z5575,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6819 u28 28),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z287,Z3854,(R Z7647 u28 28),Z287⟩,⟨(R u7 Z1146 7),Z5049,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,(R Z5674 u100 100),Z1977,Z1977⟩,⟨(R u127 (R u119 Z2859 119) 127),Z6925,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4214,Z7798,(R u65 Z428 65)⟩,⟨Z1379,Z5220,Z1379,Z1379⟩,⟨Z2131,Z5800,Z2131,Z2131⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7061 u74 74),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4501 u100 100),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1638,(R Z5452 u100 100),Z1638,Z1638⟩,⟨(R u126 Z2386 126),Z6715,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3449,Z7232,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z7455,Z35⟩,⟨Z940,Z4963,Z940,Z940⟩,⟨Z1888,Z5598,Z1888,Z1888⟩,⟨Z2642,(R Z6843 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z315 7),Z3879,(R Z7691 u28 28),(R u7 Z315 7)⟩,⟨Z1191,(R Z5109 u84 84),Z1191,Z1191⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5693 u100 100),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 Z2905 119),Z6963,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨Z519,Z4338,Z519,Z519⟩,⟨(R u90 Z1433 90),(R Z5255 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2213 u44 44),Z5838,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3318,(R Z7101 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z733 71),Z4544,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z5475,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u63 63),(R (R Z6738 u28 28) u74 74),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3517,Z7269,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,Z7572,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z4996 u100 100),Z1046,Z1046⟩,⟨Z1923,Z5628,Z1923,Z1923⟩,⟨(R (R Z2717 u84 84) u100 100),Z6866,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z332 71),Z4068,Z7720,(R u71 Z332 71)⟩,⟨Z1228,(R (R Z5136 u84 84) u100 100),Z1228,Z1228⟩,⟨Z2054,Z5730,Z2054,Z2054⟩,⟨(R u57 Z2946 57),(R Z6992 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z4396,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5290,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2274 108),Z5869,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3352,(R Z7139 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R Z780 u12 12),Z4604,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1729,Z5500,Z1729,Z1729⟩,⟨Z2463,Z6761,Z2463,Z2463⟩,⟨Z3575,Z7302,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,Z7607,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z5022,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z1957,(R Z5656 u100 100),Z1957,Z1957⟩,⟨(R u126 Z2806 126),(R Z6893 u74 74),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4142 u84 84) u100 100),(R (R Z7752 u28 28) u52 52),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5170 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z5764,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z7022,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z644,(R Z4477 u100 100),Z644,Z644⟩,⟨(R u127 Z1588 127),Z5429,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2323,Z6405,Z2323,Z2323⟩,⟨Z3390,Z7173,Z3390,Z3390⟩⟩,⟨⟨Z808,Z4658,Z808,Z808⟩,⟨Z1765,(R Z5529 u100 100),Z1765,Z1765⟩,⟨(R u57 Z2509 57),Z6786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7370,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,Z7378,(R u1 Z4 1)⟩,⟨(R u1 Z830 1),Z4676,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1773,Z5539,Z1773,Z1773⟩,⟨(R u57 Z2524 57),Z6806,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3827,Z7615,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z1114 82),Z5032,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1963,(R Z5661 u100 100),Z1963,Z1963⟩,⟨(R u126 Z2815 126),(R (R Z6899 u52 52) u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4168 u84 84),(R (R Z7761 u28 28) u52 52),(R u71 Z369 71)⟩,⟨Z1341,(R Z5180 u84 84),Z1341,Z1341⟩,⟨(R u57 Z2097 57),Z5776,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),(R Z7037 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z651,(R Z4486 u100 100),Z651,Z651⟩,⟨(R u127 Z1595 127),Z5440,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2336,(R Z6493 u28 28),Z2336,Z2336⟩,⟨Z3422,Z7194,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3677,Z7437,(R u65 Z23 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z4915 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1819,Z5584,Z1819,Z1819⟩,⟨(R u82 Z2596 82),(R Z6829 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨Z294,Z3862,Z7662,Z294⟩,⟨(R u71 Z1167 71),(R Z5063 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R Z5680 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6935,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨Z458,Z4228,Z7809,Z458⟩,⟨Z1390,Z5237,Z1390,Z1390⟩,⟨(R (R Z2162 u44 44) u46 46),Z5812,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u108 Z3117 108),(R Z7070 u74 74),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z705,(R Z4508 u100 100),Z705,Z705⟩,⟨(R (R Z1655 u94 94) u128 128),Z5460,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2394 126),Z6723,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3471,Z7243,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7465,(R u1 Z42 1)⟩,⟨(R Z968 u84 84),Z4972,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1898,Z5608,Z1898,Z1898⟩,⟨Z2649,Z6850,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z320 71),Z3923,Z7699,(R u71 Z320 71)⟩,⟨Z1200,(R Z5124 u84 84),Z1200,Z1200⟩,⟨Z2036,(R Z5699 u100 100),Z2036,Z2036⟩,⟨Z2917,(R Z6972 u28 28),Z2917,Z2917⟩⟩,⟨⟨Z545,Z4352,Z545,Z545⟩,⟨Z1461,Z5264,Z1461,Z1461⟩,⟨(R u108 Z2221 108),Z5845,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3323,(R (R Z7118 u28 28) u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z745 71),Z4562,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5482,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2433 127),(R Z6743 u74 74),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3527,(R Z7276 u52 52),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R Z7586 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,Z5002,Z1058,Z1058⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6875,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4084,(R Z7736 u28 28),(R u7 Z337 7)⟩,⟨(R Z1233 u84 84),(R Z5146 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2070,Z5743,Z2070,Z2070⟩,⟨(R u121 Z2957 121),(R Z6998 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z618,(R Z4423 u100 100),Z618,Z618⟩,⟨Z1555,Z5300,Z1555,Z1555⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6029 u74 74),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3372,(R (R Z7150 u52 52) u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z790 76),Z4622,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1744,(R Z5509 u100 100),Z1744,Z1744⟩,⟨Z2482,Z6771,Z2482,Z2482⟩,⟨Z3594,(R Z7333 u28 28),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R Z7386 u52 52),(R u1 Z11 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4688,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1787,Z5557,Z1787,Z1787⟩,⟨(R u121 Z2542 121),Z6810,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z266,Z3831,(R Z7621 u52 52),Z266⟩,⟨(R Z1126 u94 94),Z5038,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1969,(R Z5666 u100 100),Z1969,Z1969⟩,⟨(R u119 Z2852 119),Z6911,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4182 u84 84),Z7773,(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R Z5188 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2117 121),Z5781,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7048 u74 74),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z657,(R Z4491 u100 100),Z657,Z657⟩,⟨Z1614,(R Z5445 u100 100),Z1614,Z1614⟩,⟨(R Z2345 u125 125),(R Z6545 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,(R Z7200 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R Z7445 u28 28),(R u65 Z28 65)⟩,⟨Z924,(R Z4925 u100 100),Z924,Z924⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5590 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u82 Z2605 82),Z6833,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨Z298,Z3868,(R Z7671 u52 52),Z298⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5090 u84 84) u100 100),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u71 Z2012 71),(R Z5684 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u119 Z2874 119),Z6939,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4320,(R Z7830 u52 52),(R (R Z466 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),(R Z5248 u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2189,Z5821,Z2189,Z2189⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7075 u74 74),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4520,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z5467,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2403,Z6728,Z2403,Z2403⟩,⟨Z3498,(R Z7251 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,Z7471,(R u65 Z65 65)⟩,⟨Z1023,(R Z4979 u100 100),Z1023,Z1023⟩,⟨Z1905,Z5614,Z1905,Z1905⟩,⟨Z2694,Z6856,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z325 71),Z3947,Z7709,(R u71 Z325 71)⟩,⟨Z1207,(R (R Z5129 u84 84) u100 100),Z1207,Z1207⟩,⟨Z2044,(R Z5705 u100 100),Z2044,Z2044⟩,⟨(R u57 Z2933 57),(R Z6982 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4360,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5273,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2230,Z5855,Z2230,Z2230⟩,⟨Z3328,(R Z7123 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z751 71),Z4576,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1714,Z5490,Z1714,Z1714⟩,⟨Z2438,Z6749,Z2438,Z2438⟩,⟨Z3534,Z7294,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3780,(R Z7591 u28 28),(R Z163 u12 12)⟩,⟨Z1073,Z5010,Z1073,Z1073⟩,⟨(R (R Z1950 u46 46) u54 54),Z5645,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u119 Z2757 119),(R Z6885 u74 74),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u7 Z341 7),Z4094,(R Z7742 u28 28),(R u7 Z341 7)⟩,⟨(R u57 Z1250 57),(R Z5155 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2077 u100 100),Z5748,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7006,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z625,Z4461,Z625,Z625⟩,⟨(R Z1577 u63 63),Z5307,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2306,Z6081,Z2306,Z2306⟩,⟨Z3378,(R (R Z7156 u52 52) u74 74),Z3378,Z3378⟩⟩,⟨⟨Z798,Z4638,Z798,Z798⟩,⟨Z1758,(R Z5522 u100 100),Z1758,Z1758⟩,⟨Z2489,(R Z6777 u52 52),Z2489,Z2489⟩,⟨Z3611,(R Z7351 u52 52),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3656,Z7417,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4709,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,Z5568,Z1802,Z1802⟩,⟨(R u121 Z2550 121),Z6815,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z270,Z3839,Z7637,Z270⟩,⟨(R u7 Z1137 7),Z5045,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1974,(R Z5670 u100 100),Z1974,Z1974⟩,⟨(R u127 (R u119 Z2856 119) 127),(R Z6922 u28 28),(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4208 u100 100),(R Z7780 u52 52),(R u1 Z405 1)⟩,⟨Z1372,Z5216,Z1372,Z1372⟩,⟨(R u121 Z2125 121),Z5789,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),(R (R Z7058 u28 28) u74 74),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z680,(R Z4498 u100 100),Z680,Z680⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5449 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2380 126),(R Z6665 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,Z7220,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R (R Z7451 u28 28) u52 52),(R u65 Z32 65)⟩,⟨Z932,Z4959,Z932,Z932⟩,⟨Z1871,(R Z5594 u100 100),Z1871,Z1871⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6840 u28 28),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z306 7),Z3876,(R Z7688 u28 28),(R u7 Z306 7)⟩,⟨Z1184,(R Z5099 u84 84),Z1184,Z1184⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5689 u100 100),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),(R Z6944 u52 52),(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4332,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1427,(R Z5252 u100 100),Z1427,Z1427⟩,⟨Z2208,Z5832,Z2208,Z2208⟩,⟨(R u127 (R u119 Z3257 119) 127),(R (R Z7097 u28 28) u74 74),(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4530,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5471,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,(R Z6733 u74 74),Z2423,Z2423⟩,⟨Z3505,Z7265,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3754,(R Z7477 u52 52),Z88⟩,⟨Z1038,(R Z4992 u100 100),Z1038,Z1038⟩,⟨Z1920,Z5622,Z1920,Z1920⟩,⟨(R Z2714 u84 84),(R Z6861 u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4050 u84 84),Z7715,(R u71 Z329 71)⟩,⟨Z1222,(R (R Z5133 u84 84) u100 100),Z1222,Z1222⟩,⟨Z2050,Z5718,Z2050,Z2050⟩,⟨(R u57 Z2940 57),Z6987,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4374 u100 100),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1487,Z5283,Z1487,Z1487⟩,⟨(R u108 Z2269 108),Z5863,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3339,(R (R Z7131 u28 28) u74 74),Z3339,Z3339⟩⟩,⟨⟨Z773,Z4594,Z773,Z773⟩,⟨Z1723,Z5496,Z1723,Z1723⟩,⟨(R u127 Z2446 127),Z6757,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3550,Z7299,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3787,Z7599,(R (R Z190 u84 84) u100 100)⟩,⟨Z1079,Z5017,Z1079,Z1079⟩,⟨Z1954,(R Z5653 u100 100),Z1954,Z1954⟩,⟨(R Z2770 u125 125),(R Z6890 u74 74),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4108,(R Z7748 u28 28),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5166 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2081 u100 100),Z5758,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3018,Z7017,Z3018,Z3018⟩⟩,⟨⟨Z632,(R Z4472 u100 100),Z632,Z632⟩,⟨(R u127 Z1583 127),Z5422,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6305,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3385,(R Z7164 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z802 76),Z4650,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1762 u100 100),(R Z5526 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u108 Z2498 108),(R Z6783 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3616,(R Z7359 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7428,(R u65 Z19 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z4716,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z1814 u100 100),Z5578,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2582 u18 18) u52 52) u54 54),Z6821,(R (R (R Z2582 u18 18) u52 52) u54 54),(R (R (R Z2582 u18 18) u52 52) u54 54)⟩⟩,⟨⟨Z288,Z3858,(R Z7649 u28 28),Z288⟩,⟨(R u71 Z1158 71),Z5051,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),(R Z5675 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z6926,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4216,Z7800,(R u65 Z430 65)⟩,⟨Z1384,(R Z5223 u100 100),Z1384,Z1384⟩,⟨Z2136,Z5804,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7062 u74 74),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4502 u100 100),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1640,Z5455,Z1640,Z1640⟩,⟨(R u126 Z2388 126),Z6716,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,(R Z7238 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R Z7459 u52 52),(R u1 Z36 1)⟩,⟨Z943,Z4964,Z943,Z943⟩,⟨Z1893,Z5599,Z1893,Z1893⟩,⟨(R u119 Z2644 119),(R Z6845 u28 28),(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R u7 Z316 7),Z3881,(R Z7692 u28 28),(R u7 Z316 7)⟩,⟨Z1193,(R Z5112 u84 84),Z1193,Z1193⟩,⟨Z2030,(R Z5694 u100 100),Z2030,Z2030⟩,⟨(R u119 Z2910 119),Z6964,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R u76 Z522 76),Z4340,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5256 u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u108 Z2216 108),Z5839,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3319,(R Z7102 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z736 71),Z4546,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z5476,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2428,(R Z6739 u74 74),Z2428,Z2428⟩,⟨Z3519,(R Z7270 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R Z7576 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R Z4997 u100 100),Z1047,Z1047⟩,⟨Z1924,Z5630,Z1924,Z1924⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6867 u52 52),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4074 u100 100),(R Z7721 u52 52),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R Z5138 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2055,Z5732,Z2055,Z2055⟩,⟨(R u57 Z2947 57),(R Z6993 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4400,Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),Z5292,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5957 u74 74),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3353,(R Z7145 u74 74),Z3353,Z3353⟩⟩,⟨⟨Z782,Z4608,Z782,Z782⟩,⟨Z1730,Z5501,Z1730,Z1730⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6762 u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3579,(R Z7305 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3803,Z7609,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z5023,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z1959,(R Z5657 u100 100),Z1959,Z1959⟩,⟨(R u126 Z2807 126),(R Z6894 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4150 u84 84),(R Z7754 u28 28),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R Z5172 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z5766,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z7024,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z646,(R Z4478 u100 100),Z646,Z646⟩,⟨(R u127 Z1589 127),(R Z5431 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2325,(R Z6409 u28 28),Z2325,Z2325⟩,⟨Z3412,(R Z7178 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z811,Z4660,Z811,Z811⟩,⟨Z1766,(R Z5530 u100 100),Z1766,Z1766⟩,⟨(R u57 Z2512 57),Z6787,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7371,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7380,(R u1 Z5 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4682,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1776,Z5540,Z1776,Z1776⟩,⟨(R u121 Z2535 121),Z6807,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3828,(R Z7616 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z1115 82),Z5034,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1965,(R Z5663 u100 100),Z1965,Z1965⟩,⟨(R u126 Z2816 126),Z6901,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4170 u84 84),Z7769,(R u71 Z370 71)⟩,⟨Z1355,(R Z5181 u84 84),Z1355,Z1355⟩,⟨(R u57 Z2100 57),Z5777,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3047 121),(R Z7045 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z652,(R Z4488 u100 100),Z652,Z652⟩,⟨(R u127 Z1598 127),Z5441,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2339,Z6497,Z2339,Z2339⟩,⟨Z3424,Z7195,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,Z7438,(R u65 Z25 65)⟩,⟨Z918,(R Z4917 u84 84),Z918,Z918⟩,⟨Z1822,(R Z5587 u100 100),Z1822,Z1822⟩,⟨Z2598,Z6830,Z2598,Z2598⟩⟩,⟨⟨Z295,Z3863,(R Z7665 u52 52),Z295⟩,⟨(R u71 Z1169 71),(R Z5067 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R Z5681 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u119 Z2866 119) 127),(R Z6936 u28 28),(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4244,(R Z7810 u52 52),(R (R Z461 u12 12) u26 26)⟩,⟨Z1391,Z5241,Z1391,Z1391⟩,⟨(R u108 Z2164 108),Z5814,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3119 u122 122) u128 128),(R (R Z7072 u28 28) u74 74),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4514,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5462,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2396,Z6724,Z2396,Z2396⟩,⟨Z3472,(R Z7246 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R Z7466 u52 52),(R u1 Z44 1)⟩,⟨Z976,Z4973,Z976,Z976⟩,⟨Z1899,Z5609,Z1899,Z1899⟩,⟨(R u119 Z2651 119),Z6851,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3927 u100 100),Z7705,(R u71 Z321 71)⟩,⟨Z1203,(R Z5125 u84 84),Z1203,Z1203⟩,⟨Z2038,(R Z5700 u100 100),Z2038,Z2038⟩,⟨Z2920,Z6974,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z577 76),Z4354,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1464,Z5266,Z1464,Z1464⟩,⟨(R u108 Z2222 108),Z5847,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3325,(R Z7120 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z746 71),Z4564,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z5484,Z1706,Z1706⟩,⟨Z2434,(R Z6745 u74 74),Z2434,Z2434⟩,⟨Z3528,Z7278,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3775,(R Z7588 u28 28),Z141⟩,⟨Z1067,Z5003,Z1067,Z1067⟩,⟨(R (R Z1945 u46 46) u54 54),Z5640,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6876 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4086,(R Z7738 u28 28),(R u7 Z338 7)⟩,⟨(R Z1234 u84 84),(R Z5150 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2071,Z5744,Z2071,Z2071⟩,⟨(R u121 Z2961 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,Z4426,Z620,Z620⟩,⟨Z1558,Z5301,Z1558,Z1558⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6053,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3373,(R Z7152 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z795 76),Z4624,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1746,Z5515,Z1746,Z1746⟩,⟨Z2484,Z6772,Z2484,Z2484⟩,⟨Z3595,Z7337,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z7413 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4698,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5560,Z1788,Z1788⟩,⟨(R u121 Z2544 121),Z6811,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z267,Z3833,(R Z7625 u52 52),Z267⟩,⟨Z1129,Z5040,Z1129,Z1129⟩,⟨Z1971,(R Z5667 u100 100),Z1971,Z1971⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6912,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4184 u84 84),(R Z7774 u52 52),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z5190 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2119 121),Z5783,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7050 u74 74),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z663,(R Z4492 u100 100),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5446 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2346 u125 125),(R Z6549 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,Z7216,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7446 u28 28),(R u65 Z29 65)⟩,⟨Z926,Z4933,Z926,Z926⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5591 u100 100),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2607 u122 122),Z6834,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z3873,Z7673,(R u7 Z302 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5092 u84 84),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5685 u100 100),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z2878,Z6940,Z2878,Z2878⟩⟩,⟨⟨Z493,(R Z4322 u100 100),Z7834,Z493⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5249 u100 100),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2202,Z5823,Z2202,Z2202⟩,⟨(R u127 (R u119 Z3254 119) 127),(R Z7076 u74 74),(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4524,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5468,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2406,(R Z6729 u52 52),Z2406,Z2406⟩,⟨Z3500,(R Z7252 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3750,(R Z7472 u52 52),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1025,Z4985,Z1025,Z1025⟩,⟨Z1908,Z5615,Z1908,Z1908⟩,⟨Z2697,Z6857,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z326 71),Z3955,(R Z7710 u52 52),(R u71 Z326 71)⟩,⟨Z1210,(R (R Z5130 u84 84) u100 100),Z1210,Z1210⟩,⟨Z2047,Z5710,Z2047,Z2047⟩,⟨(R u57 Z2935 57),Z6984,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4362,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5274,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2232,Z5857,Z2232,Z2232⟩,⟨Z3333,(R (R Z7126 u52 52) u74 74),Z3333,Z3333⟩⟩,⟨⟨Z758,Z4578,Z758,Z758⟩,⟨Z1715,Z5492,Z1715,Z1715⟩,⟨(R u127 Z2439 127),Z6751,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3545,Z7295,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z164,Z3782,(R Z7592 u28 28),Z164⟩,⟨Z1074,Z5012,Z1074,Z1074⟩,⟨Z1951,Z5647,Z1951,Z1951⟩,⟨(R u119 Z2758 119),(R Z6886 u74 74),(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u7 Z342 7),Z4096,(R Z7743 u28 28),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5159 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2078 u100 100),Z5750,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7009,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z628,Z4462,Z628,Z628⟩,⟨(R Z1578 u63 63),Z5308,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2310,Z6245,Z2310,Z2310⟩,⟨Z3380,(R Z7158 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z799,Z4640,Z799,Z799⟩,⟨(R Z1759 u100 100),(R Z5523 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u108 Z2491 108),Z6780,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3613,(R Z7353 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3658,Z7418,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4710,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,Z5570,Z1805,Z1805⟩,⟨(R u121 Z2551 121),(R Z6816 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z271,Z3840,(R Z7645 u28 28),Z271⟩,⟨(R u7 Z1141 7),Z5047,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1975,(R Z5672 u100 100),Z1975,Z1975⟩,⟨(R u119 Z2857 119),Z6923,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u65 Z424 65),Z4210,Z7782,(R u65 Z424 65)⟩,⟨Z1373,Z5218,Z1373,Z1373⟩,⟨(R u121 Z2126 121),Z5794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,(R Z7059 u74 74),Z3071,Z3071⟩⟩,⟨⟨Z687,(R Z4499 u100 100),Z687,Z687⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5450 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),(R Z6713 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,Z7221,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,Z7453,(R u65 Z33 65)⟩,⟨Z935,Z4960,Z935,Z935⟩,⟨Z1879,(R Z5595 u100 100),Z1879,Z1879⟩,⟨(R Z2637 u52 52),(R Z6841 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),Z3877,(R Z7689 u28 28),(R u7 Z308 7)⟩,⟨Z1187,(R Z5100 u84 84),Z1187,Z1187⟩,⟨(R u71 Z2021 71),(R Z5690 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2903 u52 52) u55 55) u64 64),Z6960,(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R (R Z2903 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4334,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5253 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2209,Z5833,Z2209,Z2209⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7099 u74 74),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4540,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z5473,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2425 u63 63),(R Z6735 u74 74),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3509,Z7266,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R Z7481 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R Z4994 u100 100),Z1041,Z1041⟩,⟨Z1921,Z5623,Z1921,Z1921⟩,⟨(R (R Z2715 u84 84) u100 100),Z6863,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z330 71),Z4056,(R Z7716 u52 52),(R u71 Z330 71)⟩,⟨Z1223,(R (R Z5134 u84 84) u100 100),Z1223,Z1223⟩,⟨Z2052,Z5723,Z2052,Z2052⟩,⟨(R u57 Z2941 57),Z6989,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4376 u100 100),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1490,Z5286,Z1490,Z1490⟩,⟨(R u108 Z2271 108),Z5864,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3341,(R (R Z7132 u28 28) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z774,Z4596,Z774,Z774⟩,⟨Z1724,Z5497,Z1724,Z1724⟩,⟨Z2449,Z6758,Z2449,Z2449⟩,⟨Z3572,Z7300,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z194,Z3789,Z7605,Z194⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z5018,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z1955,(R Z5654 u100 100),Z1955,Z1955⟩,⟨(R u126 Z2800 126),(R (R Z6891 u28 28) u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4114,(R Z7749 u28 28),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),(R Z5167 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2082 u100 100),Z5759,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3020 57),Z7019,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z635,(R Z4474 u100 100),Z635,Z635⟩,⟨Z1585,Z5424,Z1585,Z1585⟩,⟨(R (R Z2320 u46 46) u61 61),Z6321,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3386,(R (R Z7165 u52 52) u74 74),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z803 76),Z4652,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1763,(R Z5527 u100 100),Z1763,Z1763⟩,⟨(R Z2504 u128 128),Z6784,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3617,(R (R Z7360 u28 28) u52 52),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R Z7432 u52 52),(R u65 Z20 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4722,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z1815 u100 100),Z5579,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2586 u18 18) u52 52) u54 54),Z6822,(R (R (R Z2586 u18 18) u52 52) u54 54),(R (R (R Z2586 u18 18) u52 52) u54 54)⟩⟩,⟨⟨Z289,Z3859,(R (R Z7650 u28 28) u52 52),Z289⟩,⟨(R u71 Z1161 71),Z5052,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),(R Z5676 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6927,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4220,(R Z7801 u52 52),(R u65 Z431 65)⟩,⟨Z1386,Z5229,Z1386,Z1386⟩,⟨Z2145,Z5805,Z2145,Z2145⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7063 u74 74),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4503 u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1649,Z5456,Z1649,Z1649⟩,⟨(R u126 Z2390 126),Z6718,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,Z7240,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,Z7461,(R u1 Z37 1)⟩,⟨(R Z964 u84 84),Z4966,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,Z5602,Z1894,Z1894⟩,⟨(R u119 Z2645 119),(R (R Z6846 u28 28) u52 52),(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u7 Z317 7),Z3899,(R Z7694 u28 28),(R u7 Z317 7)⟩,⟨Z1195,(R Z5113 u84 84),Z1195,Z1195⟩,⟨Z2031,(R Z5695 u100 100),Z2031,Z2031⟩,⟨(R u119 Z2911 119),Z6965,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R u76 Z523 76),Z4342,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1439 76),Z5258,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 Z2217 108),Z5840,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3320,(R Z7104 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z739 71),Z4548,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z5477,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2429,(R Z6740 u74 74),Z2429,Z2429⟩,⟨Z3521,Z7272,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R Z7578 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R Z4998 u100 100),Z1049,Z1049⟩,⟨Z1925,Z5632,Z1925,Z1925⟩,⟨Z2719,Z6869,Z2719,Z2719⟩⟩,⟨⟨Z334,(R Z4076 u100 100),(R Z7725 u52 52),Z334⟩,⟨(R Z1230 u84 84),(R Z5141 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2058,Z5734,Z2058,Z2058⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6994 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z602,Z4408,Z602,Z602⟩,⟨(R (R Z1498 u94 94) u125 125),Z5294,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5969,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3355,(R Z7146 u74 74),Z3355,Z3355⟩⟩,⟨⟨(R Z783 u12 12),Z4610,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1734,Z5503,Z1734,Z1734⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6764,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3589,(R Z7322 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3805,(R Z7610 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z1103 82),Z5025,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1960,(R Z5658 u100 100),Z1960,Z1960⟩,⟨(R u126 Z2809 126),(R Z6895 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4154 u84 84),(R Z7756 u28 28),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z5174 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2091 57),Z5768,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),(R Z7025 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,(R Z4480 u100 100),Z647,Z647⟩,⟨Z1590,Z5433,Z1590,Z1590⟩,⟨Z2330,Z6425,Z2330,Z2330⟩,⟨Z3413,Z7180,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z823 1),Z4662,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1767,Z5533,Z1767,Z1767⟩,⟨(R u57 Z2518 57),Z6788,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3627,Z7372,Z3627,Z3627⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7383,(R u1 Z6 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4685,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1777,Z5549,Z1777,Z1777⟩,⟨(R u121 Z2538 121),(R Z6808 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z247,Z3829,Z7618,Z247⟩,⟨Z1118,Z5036,Z1118,Z1118⟩,⟨Z1966,(R Z5664 u100 100),Z1966,Z1966⟩,⟨(R u126 Z2818 126),Z6909,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z386,(R Z4178 u84 84),Z7770,Z386⟩,⟨Z1358,(R Z5185 u84 84),Z1358,Z1358⟩,⟨(R u121 Z2112 121),Z5779,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),(R Z7046 u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,(R Z4489 u100 100),Z653,Z653⟩,⟨Z1600,(R Z5443 u100 100),Z1600,Z1600⟩,⟨(R Z2342 u125 125),Z6513,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,Z7196,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R Z7442 u52 52),(R u65 Z26 65)⟩,⟨Z919,(R Z4918 u84 84),Z919,Z919⟩,⟨Z1825,(R Z5588 u100 100),Z1825,Z1825⟩,⟨(R u82 Z2599 82),Z6831,(R u82 Z2599 82),(R u82 Z2599 82)⟩⟩,⟨⟨Z296,Z3864,Z7667,Z296⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5070 u84 84),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u71 Z2007 71),(R Z5682 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6937,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R Z462 u12 12),Z4248,(R Z7815 u52 52),(R Z462 u12 12)⟩,⟨Z1392,Z5245,Z1392,Z1392⟩,⟨(R u108 Z2173 108),Z5817,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7073 u74 74),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4516,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5464,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2401,Z6725,Z2401,Z2401⟩,⟨Z3473,(R Z7249 u28 28),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,Z7468,(R u65 Z62 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z4976,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1902,Z5610,Z1902,Z1902⟩,⟨Z2663,Z6853,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z322 71),Z3931,Z7706,(R u71 Z322 71)⟩,⟨Z1205,(R (R Z5127 u84 84) u100 100),Z1205,Z1205⟩,⟨Z2041,(R Z5702 u100 100),Z2041,Z2041⟩,⟨Z2923,Z6975,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z578 76),Z4356,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5270,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2223 108),Z5848,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3326,(R Z7121 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z748 71),Z4566,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z5486,Z1712,Z1712⟩,⟨(R u127 Z2435 127),(R (R Z6746 u52 52) u74 74),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3530,(R Z7281 u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z157,Z3776,(R Z7589 u28 28),Z157⟩,⟨Z1070,Z5005,Z1070,Z1070⟩,⟨(R (R Z1948 u46 46) u54 54),Z5641,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u119 Z2748 119),(R Z6881 u52 52),(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u7 Z339 7),Z4088,(R (R Z7739 u28 28) u52 52),(R u7 Z339 7)⟩,⟨Z1235,(R Z5153 u84 84),Z1235,Z1235⟩,⟨Z2072,Z5745,Z2072,Z2072⟩,⟨(R u121 Z2962 121),Z7002,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,Z4438,Z621,Z621⟩,⟨Z1564,Z5304,Z1564,Z1564⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6073,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3375,(R Z7153 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z796 76),Z4634,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1755,Z5519,Z1755,Z1755⟩,⟨(R u108 Z2485 108),Z6773,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3596,(R Z7343 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,Z7415,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4700,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z5564,Z1790,Z1790⟩,⟨(R u121 Z2547 121),Z6812,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z268,Z3835,(R Z7630 u52 52),Z268⟩,⟨(R u7 Z1132 7),Z5042,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1972,(R Z5668 u100 100),Z1972,Z1972⟩,⟨(R u119 Z2854 119),Z6919,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u1 Z395 1),Z4196,Z7776,(R u1 Z395 1)⟩,⟨(R Z1365 u28 28),(R Z5210 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2121 121),Z5784,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),(R Z7055 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4494 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5447 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2347 u125 125),Z6577,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,(R Z7217 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R Z7447 u28 28),(R u65 Z30 65)⟩,⟨Z928,Z4935,Z928,Z928⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5592 u100 100),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2613,(R Z6837 u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z3874,Z7675,(R u7 Z304 7)⟩,⟨Z1182,(R Z5097 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2016 71),(R Z5687 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z6941,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z509,(R Z4324 u100 100),Z509,Z509⟩,⟨(R u90 Z1424 90),(R Z5250 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2204,Z5826,Z2204,Z2204⟩,⟨(R u127 (R u119 Z3255 119) 127),(R Z7077 u74 74),(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4526,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5469,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2408,(R Z6731 u74 74),Z2408,Z2408⟩,⟨Z3501,(R (R Z7255 u28 28) u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,Z7474,(R u65 Z68 65)⟩,⟨Z1028,Z4989,Z1028,Z1028⟩,⟨Z1914,Z5617,Z1914,Z1914⟩,⟨Z2703,Z6858,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z327 71),Z3963,Z7712,(R u71 Z327 71)⟩,⟨Z1212,(R (R Z5131 u84 84) u100 100),Z1212,Z1212⟩,⟨Z2048,Z5714,Z2048,Z2048⟩,⟨(R u57 Z2936 57),Z6985,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4364,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1484,Z5275,Z1484,Z1484⟩,⟨Z2233,Z5858,Z2233,Z2233⟩,⟨Z3335,(R (R Z7129 u28 28) u74 74),Z3335,Z3335⟩⟩,⟨⟨Z761,Z4584,Z761,Z761⟩,⟨Z1717,Z5494,Z1717,Z1717⟩,⟨Z2440,(R Z6754 u28 28),Z2440,Z2440⟩,⟨Z3546,(R Z7297 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3783,(R Z7594 u28 28),(R Z165 u12 12)⟩,⟨Z1075,Z5014,Z1075,Z1075⟩,⟨Z1952,Z5648,Z1952,Z1952⟩,⟨(R u119 Z2761 119),(R Z6888 u74 74),(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u7 Z343 7),Z4098,(R Z7745 u28 28),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5161 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2079 u100 100),Z5754,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7011,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z629,Z4463,Z629,Z629⟩,⟨(R Z1579 u63 63),Z5310,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6269,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3382,(R Z7160 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z800,Z4642,Z800,Z800⟩,⟨(R Z1760 u100 100),(R Z5524 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u108 Z2493 108),Z6781,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3614,(R Z7356 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R Z7421 u52 52),(R u1 Z17 1)⟩,⟨(R u90 (R u82 Z895 82) 90),Z4711,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1808,Z5574,Z1808,Z1808⟩,⟨Z2560,Z6818,Z2560,Z2560⟩⟩,⟨⟨Z272,Z3841,(R Z7646 u28 28),Z272⟩,⟨(R u7 Z1143 7),Z5048,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1976,(R Z5673 u100 100),Z1976,Z1976⟩,⟨(R u119 Z2858 119),Z6924,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u65 Z427 65),Z4212,(R Z7785 u52 52),(R u65 Z427 65)⟩,⟨Z1376,Z5219,Z1376,Z1376⟩,⟨(R u121 Z2128 121),Z5798,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7060 u74 74),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z693,(R Z4500 u100 100),Z693,Z693⟩,⟨Z1637,(R Z5451 u100 100),Z1637,Z1637⟩,⟨(R u126 Z2384 126),Z6714,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3447,Z7222,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,Z7454,(R u65 Z34 65)⟩,⟨Z938,Z4962,Z938,Z938⟩,⟨Z1883,(R Z5596 u100 100),Z1883,Z1883⟩,⟨(R u119 Z2640 119),(R Z6842 u28 28),(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u7 Z314 7),Z3878,(R Z7690 u28 28),(R u7 Z314 7)⟩,⟨Z1189,(R (R Z5103 u84 84) u100 100),Z1189,Z1189⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5691 u100 100),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6961 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4336,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5254 u100 100),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2210 u44 44),Z5835,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3317,(R Z7100 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),Z4542,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z5474,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u63 63),(R Z6737 u74 74),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3512,Z7267,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R Z7568 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z4995 u100 100),Z1044,Z1044⟩,⟨Z1922,Z5626,Z1922,Z1922⟩,⟨(R (R Z2716 u84 84) u100 100),Z6864,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z331 71),Z4064,Z7718,(R u71 Z331 71)⟩,⟨Z1224,(R (R Z5135 u84 84) u100 100),Z1224,Z1224⟩,⟨Z2053,Z5728,Z2053,Z2053⟩,⟨(R u57 Z2945 57),(R Z6990 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4384,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5288,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5866,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3351,(R Z7138 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R Z779 u12 12),Z4600,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1726,Z5499,Z1726,Z1726⟩,⟨Z2454,Z6759,Z2454,Z2454⟩,⟨Z3574,Z7301,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3792,Z7606,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5019,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1956,(R Z5655 u100 100),Z1956,Z1956⟩,⟨(R u126 Z2803 126),(R Z6892 u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4116,(R Z7751 u28 28),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5168 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z5761,Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z7020 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z641,(R Z4476 u100 100),Z641,Z641⟩,⟨(R u127 Z1586 127),Z5425,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2322,Z6325,Z2322,Z2322⟩,⟨Z3388,(R (R Z7170 u52 52) u74 74),Z3388,Z3388⟩⟩,⟨⟨Z804,Z4654,Z804,Z804⟩,⟨(R Z1764 u100 100),(R Z5528 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2507,Z6785,Z2507,Z2507⟩,⟨Z3618,Z7364,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R Z7434 u28 28),(R u65 Z21 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4724,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z1816 u100 100),Z5581,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2589,Z6823,Z2589,Z2589⟩⟩,⟨⟨Z291,Z3860,Z7654,Z291⟩,⟨(R u71 Z1163 71),Z5054,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),(R Z5677 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2863 119),Z6933,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R Z436 u74 74),Z4222,Z7803,(R Z436 u74 74)⟩,⟨Z1388,Z5233,Z1388,Z1388⟩,⟨(R (R Z2157 u44 44) u46 46),Z5809,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u108 Z3105 108),(R Z7065 u74 74),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4504 u100 100),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z1653 u94 94),Z5458,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2391 126),Z6720,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,Z7241,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z7462,(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z4967 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1895,Z5604,Z1895,Z1895⟩,⟨(R u119 Z2646 119),Z6848,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3903 u84 84),(R (R Z7695 u28 28) u52 52),(R u71 Z318 71)⟩,⟨Z1196,(R (R Z5115 u84 84) u100 100),Z1196,Z1196⟩,⟨Z2032,(R Z5696 u100 100),Z2032,Z2032⟩,⟨(R u119 Z2914 119),Z6966,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u76 Z526 76),Z4344,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1447,Z5259,Z1447,Z1447⟩,⟨(R u108 Z2219 108),Z5841,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3321,(R (R Z7105 u52 52) u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z740 71),Z4556,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z5478,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2430 127),(R Z6741 u74 74),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3522,Z7273,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3761,Z7581,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R Z4999 u100 100),Z1051,Z1051⟩,⟨Z1928,Z5634,Z1928,Z1928⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6871,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4080,(R Z7734 u28 28),(R u7 Z335 7)⟩,⟨(R Z1231 u84 84),(R Z5142 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2059,Z5736,Z2059,Z2059⟩,⟨(R u121 Z2955 121),(R Z6995 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z609,Z4416,Z609,Z609⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨(R u108 Z2280 108),Z6001,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3357,(R Z7147 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z785 76),Z4614,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1735,Z5504,Z1735,Z1735⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6766,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3591,Z7326,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3806,Z7612,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1108 82),Z5026,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1961,(R Z5659 u100 100),Z1961,Z1961⟩,⟨(R u126 Z2812 126),(R Z6896 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4162 u84 84),(R (R Z7757 u28 28) u52 52),(R u71 Z367 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5175 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u57 Z2093 57),Z5770,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3034 57),(R Z7029 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z649,(R Z4482 u100 100),Z649,Z649⟩,⟨(R u127 Z1592 127),Z5437,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2332,(R Z6441 u52 52),Z2332,Z2332⟩,⟨Z3415,Z7181,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z825 1),Z4666,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1768,Z5534,Z1768,Z1768⟩,⟨(R u57 Z2521 57),Z6790,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3632,(R Z7375 u52 52),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40331 ok40331)
