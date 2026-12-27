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
private def s21105 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981884785868062764) (lf 90117) (lf 90117)) (node (lf 102815948431523) (lf 6051252706886319079432) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916739) (lf 1044931881579446308) (lf 14295916739) (lf 14295916739)) (lf 3162411)) (node (node (lf 112711552868493) (lf 1008911882130292800) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 1044949471886704648) (lf 1466515) (lf 1466515)) (node (lf 123710025162911) (lf 127556637884486) (lf 123710025162911) (lf 123710025162911)) (lf 3383707)) (node (node (lf 1237015) (lf 128657088217160) (lf 1237015) (lf 1237015)) (node (lf 106115221553312) (lf 999883785980035092) (lf 106115221553312) (lf 106115221553312)) (lf 136355080093924) (lf 112159246352456)) (node (node (lf 10625756950164884652048) (lf 12349292570) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1679437) (lf 7674728322658879438870) (lf 1679437) (lf 1679437)) (lf 16712130793) (lf 128653330022428))) (node (node (node (lf 1204363) (lf 8265060173910305767468) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 7453223270889304653832) (lf 95119232770189) (lf 95119232770189)) (node (lf 188022797295686) (lf 1044931881713664038) (lf 188022797295686) (lf 188022797295686)) (lf 3473729)) (node (node (lf 1302673) (lf 1008918479200059468) (lf 1302673) (lf 1302673)) (node (lf 105015642841239) (lf 6051252709085342334988) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321377) (lf 1044957172494745668) (lf 15101321377) (lf 15101321377)) (lf 963856091224653852)) (node (node (lf 10404098780955983101962) (lf 131957099724872) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 46734412161093) (lf 127554489204756) (lf 46734412161093) (lf 46734412161093)) (lf 15906676909) (lf 128657088667732)) (node (node (lf 2885984291) (lf 15570862148) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301325) (lf 936849887898239002) (lf 121510062301325) (lf 121510062301325)) (lf 3482023) (lf 9150666010240467468316))) (node (node (node (lf 11074084997) (lf 954865387798429750) (lf 11074084997) (lf 11074084997)) (node (lf 11879702695) (lf 7453250292487068925960) (lf 11879702695) (lf 11879702695)) (node (lf 2040033) (lf 7305703380186586021930) (lf 2040033) (lf 2040033)) (lf 3490133)) (node (node (lf 5435957261) (lf 1035951072080609376) (lf 5435957261) (lf 5435957261)) (node (lf 102816351084699) (lf 7674593209172499939340) (lf 102816351084699) (lf 102816351084699)) (lf 1876069) (lf 136348770959400)) (node (node (lf 15944730714125) (lf 1053967671358160980) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276964839556) (lf 127556502716436) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1080992568866095278) (lf 1080990363735162982)) (node (node (lf 125905692565667) (lf 720650709317615624) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448519) (lf 1044926383752790048) (lf 14027448519) (lf 14027448519)) (lf 3244303) (lf 136351925076008))) (node (node (node (lf 9740205138888510980100) (lf 1053959972763385910) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106114751783085) (lf 7231979435594699227144) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853197) (lf 7674728336952530599984) (lf 14832853197) (lf 14832853197)) (lf 3375473)) (node (node (lf 14027202705) (lf 1116998268757803072) (lf 14027202705) (lf 14027202705)) (node (lf 7084410014100092207262) (lf 7674728317161321299980) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1892455) (lf 105565599653952)) (node (node (lf 4228112411) (lf 1117021365750136932) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 7305649325995941199894) (lf 44535120453701) (lf 44535120453701)) (lf 1859795) (lf 9150404801462079504412)) (node (node (lf 56628540203047) (lf 828744803935240200) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750363153) (lf 1044942876427452448) (lf 53331750363153) (lf 53331750363153)) (lf 3195163) (lf 1080976068271767592)))) (node (node (node (node (lf 286731) (lf 102266124697644) (lf 286731) (lf 286731)) (node (lf 8633859947400709554314) (lf 828750301493461000) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 127555698196516) (lf 14430134419) (lf 14430134419)) (lf 3391789)) (node (node (lf 6346382602072256233604) (lf 1116998273187381312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416606373) (lf 101164465160204) (lf 12416606373) (lf 12416606373)) (node (lf 14967070927) (lf 127557308973136) (lf 14967070927) (lf 14967070927)) (lf 105562176487435)) (node (node (lf 10256777044239291965446) (lf 15705260104) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13624713411) (lf 936836688792256532) (lf 13624713411) (lf 13624713411)) (lf 15772442795) (lf 123154362794056)) (node (node (lf 123705863954589) (lf 114359947362336) (lf 123705863954589) (lf 123705863954589)) (node (lf 114912724082885) (lf 8191246163922941165590) (lf 114912724082885) (lf 114912724082885)) (lf 1933532) (lf 1053958871506911260))) (node (node (node (lf 1597587) (lf 1026940573351444524) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 6272640657369000624136) (lf 130304007577741) (lf 130304007577741)) (node (lf 16577716439) (lf 127555698212902) (lf 16577716439) (lf 16577716439)) (lf 3162439)) (node (node (lf 1433739) (lf 1117004870257147980) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651826838) (lf 7231844329804901122060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123709890896033) (lf 100064618266664)) (node (node (lf 102814874558611) (lf 9150539935839179931724) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289283) (lf 909823886718533652) (lf 117111747289283) (lf 117111747289283)) (lf 16175161551) (lf 1080981567373705302)) (node (node (lf 12013838499) (lf 5682227753418909384712) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898132676) (lf 8191246166121964421146) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3211529) (lf 1116987273641295912))) (node (node (node (lf 13221798021) (lf 1080966177365033014) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 7231916385199915925512) (lf 12819226795) (lf 12819226795)) (node (lf 122610379350171) (lf 7674737340853250474026) (lf 122610379350171) (lf 122610379350171)) (lf 3408225)) (node (node (lf 3288604689) (lf 128658162794596) (lf 3288604689) (lf 3288604689)) (node (lf 102816283967642) (lf 7231916387398939181068) (lf 102816283967642) (lf 102816283967642)) (lf 195719848296484) (lf 102266796335158)) (node (node (lf 88521223397517) (lf 128657894621280) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630151028807) (lf 127556636950548) (lf 56630151028807) (lf 56630151028807)) (lf 202317723467824) (lf 774704900767809564)) (node (node (lf 125905692565637) (lf 855758700151996424) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 7674638256163890004000) (lf 14966972619) (lf 14966972619)) (lf 3178773) (lf 128655745876008))) (node (node (node (lf 221195) (lf 1053965470321606710) (lf 221195) (lf 221195)) (node (lf 132504104607917) (lf 8191210127429340741640) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101304989) (lf 8191246178216592326704) (lf 15101304989) (lf 15101304989)) (lf 3506545)) (node (node (lf 1812127763) (lf 9150548936441364922432) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028256) (lf 1044943974596919308) (lf 175926223028256) (lf 175926223028256)) (lf 16577798375) (lf 116560715931732)) (node (node (lf 10805829787) (lf 96766150443016) (lf 10805829787) (lf 10805829787)) (node (lf 1477224663142154308) (lf 7305658333195195957270) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 2040055) (lf 1008908581582143516)) (node (node (lf 1035923583015338118) (lf 7453160220494521352200) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132506252353743) (lf 7674755349754201849888) (lf 132506252353743) (lf 132506252353743)) (lf 3178785) (lf 1080980466318344232)))) (node (node (node (node (lf 1106053) (lf 1080966176693944364) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 7453205256490795139080) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 7453376408669798318116) (lf 1744981) (lf 1744981)) (lf 3359031)) (node (node (lf 647185) (lf 14631256136) (lf 647185) (lf 647185)) (node (lf 1458340) (lf 936825693675880460) (lf 1458340) (lf 1458340)) (node (lf 8265145767599913156766) (lf 7674737351848366751806) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 14630838283)) (node (node (lf 1319063) (lf 128657893621832) (lf 1319063) (lf 1319063)) (node (lf 14161600707) (lf 891802890870751252) (lf 14161600707) (lf 14161600707)) (lf 16175177963) (lf 131950455947336)) (node (node (lf 15100813469) (lf 15570616358) (lf 15100813469) (lf 15100813469)) (node (lf 121509793849541) (lf 6051252716781923729434) (lf 121509793849541) (lf 121509793849541)) (lf 1827007) (lf 128657491460124))) (node (node (node (lf 1409359877) (lf 1053965469650518060) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 7231871349203642138632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798001593970114710) (lf 1044942876830105638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195211)) (node (node (lf 1695879) (lf 1117009268303659092) (lf 1695879) (lf 1695879)) (node (lf 16711622839) (lf 8191075021639542636556) (lf 16711622839) (lf 16711622839)) (lf 15772459235) (lf 117656804573224)) (node (node (lf 120409073868947) (lf 9150593979034708475980) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111747289221) (lf 108863999754260) (lf 117111747289221) (lf 117111747289221)) (lf 1974447) (lf 1026943869403299936)) (node (node (lf 15235080355) (lf 828739306377019400) (lf 15235080355) (lf 15235080355)) (node (lf 8707854107422429315212) (lf 828752502127362080) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3326217) (lf 12482838568))) (node (node (node (lf 319495) (lf 8855301946572114755638) (lf 319495) (lf 319495)) (node (lf 1564847) (lf 1044931879700398088) (lf 1564847) (lf 1564847)) (node (lf 120410684874907) (lf 882806693846089776) (lf 120410684874907) (lf 120410684874907)) (lf 3375461)) (node (node (lf 10805715085) (lf 1080990366889279590) (lf 10805715085) (lf 10805715085)) (node (lf 11732417495893667069982) (lf 1044931879968833548) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 130307766132933) (lf 1026920779927552054)) (node (node (lf 990879889489084556) (lf 136355147104376) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118211393151171) (lf 127557308121108) (lf 118211393151171) (lf 118211393151171)) (lf 16174948529) (lf 1080949679992406044)) (node (node (lf 25841275035683) (lf 936823494652624904) (lf 25841275035683) (lf 25841275035683)) (node (lf 1827023) (lf 936849888300892192) (lf 1827023) (lf 1827023)) (lf 3293461) (lf 14630322216))) (node (node (node (lf 1269899) (lf 8855473083357955145782) (lf 1269899) (lf 1269899)) (node (lf 1080969475564880044) (lf 8191237149027105013768) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8265136760400524181660) (lf 127556101013566) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3424633)) (node (node (lf 14161240211) (lf 1053967670015983680) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389105) (lf 882787994900283412) (lf 106115691389105) (lf 106115691389105)) (lf 9076843046387410583718) (lf 125356808953956)) (node (node (lf 12819095707) (lf 9395404812) (lf 12819095707) (lf 12819095707)) (node (lf 129206375243971) (lf 7305703369191469744150) (lf 129206375243971) (lf 129206375243971)) (lf 2023639) (lf 1116994972639232028)) (node (node (lf 22542605918217) (lf 5903651732698609958920) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353681) (lf 7305658340891777351716) (lf 132506252353681) (lf 132506252353681)) (lf 3293473) (lf 136354072559656)))) (node (node (node (node (lf 1597573) (lf 9150449846254446313516) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458380) (lf 6125057697579801018376) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14832804037) (lf 1044949473765752868) (lf 14832804037) (lf 14832804037)) (lf 3350935)) (node (node (lf 647215) (lf 15704997960) (lf 647215) (lf 647215)) (node (lf 170428463505446) (lf 828747003226963980) (lf 170428463505446) (lf 170428463505446)) (node (lf 193520556818464) (lf 1044943978355015748) (lf 193520556818464) (lf 193520556818464)) (lf 85770966990876)) (node (node (lf 1515681) (lf 1080989262411497544) (lf 1515681) (lf 1515681)) (node (lf 8338874188302428700867) (lf 882796790993436692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177957) (lf 1026932874287022156)) (node (node (lf 12953329809) (lf 12752191550) (lf 12953329809) (lf 12953329809)) (node (lf 130305886871693) (lf 7674566195271317061658) (lf 130305886871693) (lf 130305886871693)) (lf 3227907) (lf 9150611967044938924060))) (node (node (node (lf 4630618117) (lf 1080992564973010988) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 8191102041038283653128) (lf 4228259887) (lf 4228259887)) (node (lf 1843415) (lf 7674755353052736733222) (lf 1843415) (lf 1843415)) (lf 3342673)) (node (node (lf 7600842271574581133446) (lf 15705260218) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 2039993) (lf 7674584201973245181964) (lf 2039993) (lf 2039993)) (lf 15504007363) (lf 126452897726504)) (node (node (lf 8043618172539877081226) (lf 1080992567120494668) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 954875284410613892) (lf 936853181466918932) (lf 954875284410613892) (lf 954875284410613892)) (lf 1925327) (lf 1035953267681312868)) (node (node (lf 55528357437477) (lf 8190984947447971807240) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302214727) (lf 6494001599448057430048) (lf 5302214727) (lf 5302214727)) (lf 3293453) (lf 123157785346088))) (node (node (node (lf 1368199) (lf 128655074852918) (lf 1368199) (lf 1368199)) (node (lf 62126769446957) (lf 909828288926007304) (lf 62126769446957) (lf 62126769446957)) (node (lf 990912328639266970) (lf 127555698294832) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359079)) (node (node (lf 11879456905) (lf 1117024661466447984) (lf 11879456905) (lf 11879456905)) (node (lf 12953575583) (lf 127555697999884) (lf 12953575583) (lf 12953575583)) (lf 1062977070778040516) (lf 128655075401782)) (node (node (lf 2214846487) (lf 1080992568462671968) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177349128326) (lf 7674539171474529533974) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132506789224625) (lf 7822194192156302082076)) (node (node (lf 56628540153895) (lf 5903633718300100444168) (lf 56628540153895) (lf 56628540153895)) (node (lf 53331750395977) (lf 1044939577892519968) (lf 53331750395977) (lf 53331750395977)) (lf 3277079) (lf 954875276826345512))) (node (node (node (lf 42334217805837) (lf 105565599105088) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564863632) (lf 1044943974328483848) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123710025195735) (lf 127556503666756) (lf 123710025195735) (lf 123710025195735)) (lf 3539321)) (node (node (lf 1243008891726479364) (lf 9150666030031676768320) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 869299194036617376) (lf 101165404733460) (lf 869299194036617376) (lf 869299194036617376)) (lf 136905372803301) (lf 131953878720624)) (node (node (lf 14966841503) (lf 108861046964236) (lf 14966841503) (lf 14966841503)) (node (lf 8043708269824413548682) (lf 936849887629803542) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3080313) (lf 1053947876390469660)) (node (node (lf 1333088032240467976) (lf 7305604282303086018568) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1080987069898670224) (lf 828759099465662500) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3162407) (lf 1117019159478976552))))) (node (node (node (node (node (lf 155653) (lf 1053942379905990700) (lf 155653) (lf 155653)) (node (lf 129205167038635) (lf 6125039683181291503624) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916691) (lf 882806693040783396) (lf 14295916691) (lf 14295916691)) (lf 3244331)) (node (node (lf 95118293049477) (lf 1026926280639807552) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550856883) (lf 1044957168468213768) (lf 12550856883) (lf 12550856883)) (node (lf 15101321375) (lf 936859785516154954) (lf 15101321375) (lf 15101321375)) (lf 85770966892555)) (node (node (lf 47832447049751) (lf 1117009263874179144) (lf 47832447049751) (lf 47832447049751)) (node (lf 4765294659) (lf 101165807435796) (lf 4765294659) (lf 4765294659)) (lf 136355549880550) (lf 116557292929096)) (node (node (lf 10625756967207516225552) (lf 96767761055776) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535388921869) (lf 8191237156723686408214) (lf 44535388921869) (lf 44535388921869)) (lf 16712016057) (lf 1116978477548503068))) (node (node (node (lf 1335435) (lf 1053954474534076460) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 7674584199774221926408) (lf 130303739125925) (lf 130303739125925)) (node (lf 14967038163) (lf 882806693175001126) (lf 14967038163) (lf 14967038163)) (lf 3506497)) (node (node (lf 1433745) (lf 1026932877709574220) (lf 1433745) (lf 1433745)) (node (lf 7010591510958326464662) (lf 6125039685380314759180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025113761) (lf 1044949476047454278) (lf 123710025113761) (lf 123710025113761)) (lf 119857237516316)) (node (node (lf 1270031589404983306) (lf 136355146301512) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 55530505183301) (lf 891806189405683732) (lf 55530505183301) (lf 55530505183301)) (lf 15906480301) (lf 1080980467862077524)) (node (node (lf 2886000675) (lf 15570960464) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323533) (lf 7305793443383040573466) (lf 130306155323533) (lf 130306155323533)) (lf 3514795) (lf 102266124468264))) (node (node (node (lf 13221568645) (lf 119859251167286) (lf 13221568645) (lf 13221568645)) (node (lf 12819243183) (lf 7674611221371986198536) (lf 12819243183) (lf 12819243183)) (node (lf 136354475983060) (lf 891813892698193962) (lf 136354475983060) (lf 136354475983060)) (lf 3359063)) (node (node (lf 2214731785) (lf 128657894359136) (lf 2214731785) (lf 2214731785)) (node (lf 104466155454634) (lf 1044926382410612748) (lf 104466155454634) (lf 104466155454634)) (lf 23891583044) (lf 102266125246508)) (node (node (lf 18143888187405) (lf 9150611997831264501844) (lf 18143888187405) (lf 18143888187405)) (node (lf 47833655337027) (lf 909835981346619412) (lf 47833655337027) (lf 47833655337027)) (lf 1974385) (lf 1117019160754192486)) (node (node (lf 15369281699) (lf 747672307484491784) (lf 15369281699) (lf 15369281699)) (node (lf 14966989007) (lf 1044928582776078368) (lf 14966989007) (lf 14966989007)) (lf 3260687) (lf 105557948629032))) (node (node (node (lf 79791760605864921497911300) (lf 8855401025763917086774) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 132503030849709) (lf 7305766411889671651336) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832853149) (lf 8191237171017337569328) (lf 14832853149) (lf 14832853149)) (lf 3441009)) (node (node (lf 7674638256168252833928) (lf 1053954475876253760) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1581121) (lf 1044942875085275148) (lf 1581121) (lf 1581121)) (lf 24025817126) (lf 12483354696)) (node (node (lf 4228112407) (lf 9150666050922397696102) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 7674584207470803320854) (lf 40136939708425) (lf 40136939708425)) (lf 1859763) (lf 102265050955804)) (node (node (lf 88858040197222780681601030) (lf 7010438362724686807048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62127843385361) (lf 7674737335355692335136) (lf 62127843385361) (lf 62127843385361)) (lf 3244315) (lf 1117004865827602472)))) (node (node (node (node (lf 286739) (lf 119859251085356) (lf 286739) (lf 286739)) (node (lf 8633913991695816810634) (lf 7010483398720960593928) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14698569923) (lf 7305766427282834440228) (lf 14698569923) (lf 14698569923)) (lf 3440941)) (node (node (lf 7526974222789667537028) (lf 112162668904520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12349489316) (lf 882782497342128140) (lf 12349489316) (lf 12349489316)) (node (lf 14967070879) (lf 7305793463174249873470) (lf 14967070879) (lf 14967070879)) (lf 9060286475)) (node (node (lf 84023517546408279781031942) (lf 131956025983048) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 999887084514967572) (lf 14161584323) (lf 14161584323)) (lf 15772246187) (lf 125353386082376)) (node (node (lf 12953329823) (lf 15570567200) (lf 12953329823) (lf 12953329823)) (node (lf 121510062301387) (lf 1044943975268007958) (lf 121510062301387) (lf 121510062301387)) (lf 2023647) (lf 9150539909450900865052))) (node (node (node (lf 1597603) (lf 1035947772606201900) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 6494001586253917896712) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038103) (lf 7305793449980110340134) (lf 14967038103) (lf 14967038103)) (lf 3342663)) (node (node (lf 1695883) (lf 119860996030548) (lf 1695883) (lf 1695883)) (node (lf 9076653868811560468630) (lf 7305631306099873546252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101206689) (lf 12483387432)) (node (node (lf 120407060603027) (lf 1053959974239780940) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 936845484885409812) (lf 125907840311491) (lf 125907840311491)) (lf 16175161519) (lf 1117010364392734806)) (node (node (lf 15235063971) (lf 5903588682303826657288) (lf 15235063971) (lf 15235063971)) (node (lf 8117504253868195217548) (lf 6125057710773940551712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3227913) (lf 1026920777309929512))) (node (node (node (lf 1105927) (lf 1116994974384062518) (lf 1105927) (lf 1105927)) (node (lf 1433771) (lf 7453277314084833198088) (lf 1433771) (lf 1433771)) (node (lf 121510733373595) (lf 1044943976610185258) (lf 121510733373595) (lf 121510733373595)) (lf 3440993)) (node (node (lf 5436088337) (lf 1080989267377651812) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 7305703363693911605260) (lf 1564735) (lf 1564735)) (lf 128108474425541) (lf 100064618414134)) (node (node (lf 121506840682637) (lf 128658163056740) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687899719) (lf 936859778536783892) (lf 56630687899719) (lf 56630687899719)) (lf 202317723467824) (lf 102265050693660)) (node (node (lf 15369281669) (lf 882780298318872584) (lf 15369281669) (lf 15369281669)) (node (lf 1695947) (lf 1044931881311010848) (lf 1695947) (lf 1695947)) (lf 3195157) (lf 1116998268757737512))) (node (node (node (lf 352267) (lf 9150593966940080570422) (lf 352267) (lf 352267)) (node (lf 132503030833297) (lf 1044939576281907208) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832804045) (lf 1044943977012838448) (lf 14832804045) (lf 14832804045)) (lf 3252619)) (node (node (lf 10403111059) (lf 1026940574693621824) (lf 10403111059) (lf 10403111059)) (node (lf 1441187619047604256) (lf 8191291194421656813580) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15638257863) (lf 14631256203)) (node (node (lf 12819112095) (lf 12349145096) (lf 12819112095) (lf 12819112095)) (node (lf 12175202411205714526218) (lf 7674593214670058078230) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16712130791) (lf 1026922980091658268)) (node (node (lf 1035927981061849222) (lf 7674521149379438624776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132506252353741) (lf 1044949473497317408) (lf 132506252353741) (lf 132506252353741)) (lf 3211553) (lf 1117010363385823272)))) (node (node (node (node (lf 1138821) (lf 1116994973712973868) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 7674566185375712411656) (lf 26941055131661) (lf 26941055131661)) (node (lf 22817710148) (lf 7674737337554715590692) (lf 22817710148) (lf 22817710148)) (lf 3424567)) (node (node (lf 385035) (lf 123157785346120) (lf 385035) (lf 385035)) (node (lf 1507492) (lf 999876089398591500) (lf 1507492) (lf 1507492)) (node (lf 1843297) (lf 1044943977952362558) (lf 1843297) (lf 1843297)) (lf 123154362793995)) (node (node (lf 1237129) (lf 1117015860944044104) (lf 1237129) (lf 1237129)) (node (lf 15235342531) (lf 936838887815544852) (lf 15235342531) (lf 15235342531)) (lf 15906726117) (lf 136348502523976)) (node (node (lf 106113677893777) (lf 12349423658) (lf 106113677893777) (lf 106113677893777)) (node (lf 130305886871749) (lf 828750302701420570) (lf 130305886871749) (lf 130305886871749)) (lf 16510599358) (lf 1117012564825276444))) (node (node (node (lf 2483101701) (lf 9150593961442522431532) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693858444) (lf 7305658325498614562824) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101255893) (lf 7674737338654227218470) (lf 15101255893) (lf 15101255893)) (lf 3244363)) (node (node (lf 1433759) (lf 123159933567072) (lf 1433759) (lf 1433759)) (node (lf 12953526455) (lf 1044923083875680268) (lf 12953526455) (lf 12953526455)) (lf 15369789635) (lf 123154362794024)) (node (node (lf 6862900449933387776138) (lf 1053967670821290060) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311429) (lf 114361557975060) (lf 125907840311429) (lf 125907840311429)) (lf 1925351) (lf 1035951068658057312)) (node (node (lf 12013887651) (lf 7231754255613330292744) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898083468) (lf 7010501426313609642016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3178765) (lf 112162668904488))) (node (node (node (lf 581639) (lf 9150449851752004452406) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 855785093397463048) (lf 1450033) (lf 1450033)) (node (lf 999920078253867210) (lf 891813893100847152) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391845)) (node (node (lf 11879456909) (lf 1117019163908309094) (lf 11879456909) (lf 11879456909)) (node (lf 12953575611) (lf 882806691430170636) (lf 12953575611) (lf 12953575611)) (lf 130307766132901) (lf 128655074705415)) (node (node (lf 120956816408716) (lf 1053967672163467360) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023044291) (lf 127558247759892) (lf 127008023044291) (lf 127008023044291)) (lf 132507057856721) (lf 1116978477548240924)) (node (node (lf 30239321546787) (lf 999873890375335944) (lf 30239321546787) (lf 30239321546787)) (node (lf 1712209) (lf 127555698163744) (lf 1712209) (lf 1712209)) (lf 3162391) (lf 125351037042728))) (node (node (node (lf 1400971) (lf 1080992565644099638) (lf 1400971) (lf 1400971)) (node (lf 1080961229026328720) (lf 1044942874816839688) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1826911) (lf 891820490707484740) (lf 1826911) (lf 1826911)) (lf 3449251)) (node (node (lf 945853788618670227) (lf 9150620994035402981440) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 106115691389089) (lf 891795194289242132) (lf 106115691389089) (lf 106115691389089)) (lf 132506789404901) (lf 126456320581734)) (node (node (lf 14966579355) (lf 91268860657676) (lf 14966579355) (lf 14966579355)) (node (lf 129207314784459) (lf 7674638250666331865110) (lf 129207314784459) (lf 129207314784459)) (lf 2023607) (lf 864776895194464284)) (node (node (lf 26940786663433) (lf 6125012661583527231496) (lf 26940786663433) (lf 26940786663433)) (node (lf 1080987069898670284) (lf 7674593222366639472676) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3195173) (lf 128657893621800)))) (node (node (node (node (lf 1204359) (lf 119858310742060) (lf 1204359) (lf 1204359)) (node (lf 1351106279510409228) (lf 6493992579054663139336) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120960574963908) (lf 828759099599880230) (lf 120960574963908) (lf 120960574963908)) (lf 3375425)) (node (node (lf 81605370723245044590002182) (lf 131953878499400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 170428463505430) (lf 7231817308207136849932) (lf 170428463505430) (lf 170428463505430)) (node (lf 193520556703776) (lf 7674755369545411149892) (lf 193520556703776) (lf 193520556703776)) (lf 102265051504668)) (node (node (lf 1515657) (lf 1117018059967332424) (lf 1515657) (lf 1515657)) (node (lf 1613893) (lf 891803990382395412) (lf 1613893) (lf 1613893)) (lf 16175177933) (lf 1080976069815566412)) (node (node (lf 15101075617) (lf 13960151120) (lf 15101075617) (lf 15101075617)) (node (lf 121510062301381) (lf 1044923084815204378) (lf 121510062301381) (lf 121510062301381)) (lf 3260675) (lf 1053968767111708700))) (node (node (node (lf 2483200005) (lf 9150666019036560490540) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 1044926382142177288) (lf 3154468903) (lf 3154468903)) (node (lf 2040023) (lf 1044946175365038118) (lf 2040023) (lf 2040023)) (lf 3375445)) (node (node (lf 1140957193) (lf 131956026589296) (lf 1140957193) (lf 1140957193)) (node (lf 105015911276715) (lf 6494001588452941152268) (lf 105015911276715) (lf 105015911276715)) (lf 15504007331) (lf 131950455947304)) (node (node (lf 1286173) (lf 1053959974776651860) (lf 1286173) (lf 1286173)) (node (lf 1026932878448541828) (lf 891820483057057812) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1925295) (lf 1035953267949748324)) (node (node (lf 88255274378863047984037892) (lf 1044912088490803208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989323) (lf 7231871362397781671968) (lf 6375989323) (lf 6375989323)) (lf 3326221) (lf 125356808634408))) (node (node (node (lf 1630343) (lf 1116992771199664182) (lf 1630343) (lf 1630343)) (node (lf 62126769446953) (lf 936849886690279432) (lf 62126769446953) (lf 62126769446953)) (node (lf 999919527894007962) (lf 7305766433879904206896) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424615)) (node (node (lf 14026940553) (lf 119859652919360) (lf 14026940553) (lf 14026940553)) (node (lf 12819325111) (lf 7674701295563557027852) (lf 12819325111) (lf 12819325111)) (lf 1062977070778040484) (lf 1080963975187660854)) (node (node (lf 4228128799) (lf 9150666047623862812768) (lf 4228128799) (lf 4228128799)) (node (lf 1035945575395639430) (lf 7231844335302459260950) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1085497268139327664) (lf 1053936881274028060)) (node (node (lf 30239724199971) (lf 6051207670890045292552) (lf 30239724199971) (lf 30239724199971)) (node (lf 62127843418185) (lf 7305793446681575456800) (lf 62127843418185) (lf 62127843418185)) (lf 3293463) (lf 1008918473160097832))) (node (node (node (lf 80999653353768227677749252) (lf 918839889582719040) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499315) (lf 7674755336560062316552) (lf 1499315) (lf 1499315)) (node (lf 15101321435) (lf 909835988728627270) (lf 15101321435) (lf 15101321435)) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 1026932871938015304) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115624272048) (lf 882790193923571732) (lf 106115624272048) (lf 106115624272048)) (lf 1117024664621465828) (lf 136351925231736)) (node (node (lf 1318945) (lf 15570403340) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 127555698081814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3080313) (lf 8855301932278463594524)) (node (node (lf 1400875) (lf 7453178234893030866952) (lf 1400875) (lf 1400875)) (node (lf 1080987069898653840) (lf 7231916400593078714404) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3227943) (lf 131957099724840))))) (node (node (node (node (node (lf 286725) (lf 8855256905078282829868) (lf 286725) (lf 286725)) (node (lf 129205167022243) (lf 6272613635771236352008) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698602707) (lf 891813892295540772) (lf 14698602707) (lf 14698602707)) (lf 3260715)) (node (node (lf 112710479093893) (lf 128655746875456) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824099) (lf 747674506507747340) (lf 12550824099) (lf 12550824099)) (node (lf 14967070935) (lf 127556906319946) (lf 14967070935) (lf 14967070935)) (lf 9060024331)) (node (node (lf 10256632915856606773254) (lf 123159932829768) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033746499) (lf 882793492458504212) (lf 5033746499) (lf 5033746499)) (lf 136355549880548) (lf 117656804573256)) (node (node (lf 10625756967207516209168) (lf 12349341728) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 42336231399437) (lf 1044942875756363798) (lf 42336231399437) (lf 42336231399437)) (lf 136905708339384) (lf 8265060165114212745244))) (node (node (node (lf 1597579) (lf 1053958872580653100) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 8191093033839028895752) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134471) (lf 891813892429758502) (lf 14430134471) (lf 14430134471)) (lf 3522881)) (node (node (lf 1695889) (lf 128656552181836) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925142) (lf 6493974566855176880140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305041) (lf 1044957172628963398) (lf 15101305041) (lf 15101305041)) (lf 1008892087498440732)) (node (node (lf 102815008792731) (lf 1117024657037197384) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042054213) (lf 882802288551657492) (lf 55531042054213) (lf 55531042054213)) (lf 8855504637150434525356) (lf 119861129830486)) (node (node (lf 11208532131) (lf 630578715964833800) (lf 11208532131) (lf 11208532131)) (node (lf 121509793800333) (lf 7674728324857902694426) (lf 121509793800333) (lf 121509793800333)) (lf 3547567) (lf 954857684640038952))) (node (node (node (lf 11074117765) (lf 1026922981836488758) (lf 11074117765) (lf 11074117765)) (node (lf 1450159) (lf 828759097586614280) (lf 1450159) (lf 1450159)) (node (lf 122610379350227) (lf 936849888971980842) (lf 122610379350227) (lf 122610379350227)) (lf 3318163)) (node (node (lf 3288473609) (lf 1080987068354396256) (lf 3288473609) (lf 3288473609)) (node (lf 104466155454618) (lf 828755799320117260) (lf 104466155454618) (lf 104466155454618)) (lf 23891583012) (lf 94567060275244)) (node (node (lf 1279039888305635348) (lf 1053968770869805140) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 56629748359235) (lf 936857579513495572) (lf 56629748359235) (lf 56629748359235)) (lf 24696987728) (lf 131957099913328)) (node (node (lf 11611185285) (lf 792708304429285384) (lf 11611185285) (lf 11611185285)) (node (lf 1712335) (lf 828759099197227040) (lf 1712335) (lf 1712335)) (lf 3293455) (lf 119859652853800))) (node (node (node (lf 79174032212100) (lf 128657491673142) (lf 79174032212100) (lf 79174032212100)) (node (lf 132504104607919) (lf 7453340364479616499720) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101305045) (lf 1044942877501194288) (lf 15101305045) (lf 15101305045)) (lf 3457393)) (node (node (lf 1543675923) (lf 9150503900445091135552) (lf 1543675923) (lf 1543675923)) (node (lf 35738356162593) (lf 7674737324360576057356) (lf 35738356162593) (lf 35738356162593)) (lf 196819494158374) (lf 12482838539)) (node (node (lf 6375596055) (lf 9126969352) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 6494001593950499291158) (lf 44535120453641) (lf 44535120453641)) (lf 1728691) (lf 918836589034569756)) (node (node (lf 88859811084653856798556166) (lf 7231799291609604079624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553901350691461298487312) (lf 8191246169420499304480) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3277083) (lf 1026937269984591912)))) (node (node (node (node (lf 548883) (lf 1008908582655885356) (lf 548883) (lf 548883)) (node (lf 8633913991695749628042) (lf 7231844327605877866504) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698569875) (lf 7305793448880598712356) (lf 14698569875) (lf 14698569875)) (lf 3522861)) (node (node (lf 7527046280383705464964) (lf 116560715481160) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1507506) (lf 891789696731086860) (lf 1507506) (lf 1507506)) (node (lf 14967038159) (lf 7674728344649111994430) (lf 14967038159) (lf 14967038159)) (lf 112159246352395)) (node (node (lf 14429642899) (lf 136354072559688) (lf 14429642899) (lf 14429642899)) (node (lf 15235326147) (lf 747687700647411732) (lf 15235326147) (lf 15235326147)) (lf 129207851638955) (lf 126452897726536)) (node (node (lf 10805813393) (lf 96768163708966) (lf 10805813393) (lf 10805813393)) (node (lf 130306155323595) (lf 7674755344256643710998) (lf 130306155323595) (lf 130306155323595)) (lf 2023615) (lf 9150548916650155622428))) (node (node (node (lf 7158066364012550996100) (lf 128657491591212) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907620) (lf 828753600028393480) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430036119) (lf 7674728331454972461094) (lf 14430036119) (lf 14430036119)) (lf 3457353)) (node (node (lf 1302663) (lf 1035944475010842708) (lf 1302663) (lf 1302663)) (node (lf 12953526455) (lf 7453205258689818394636) (lf 12953526455) (lf 12953526455)) (lf 1013431976714698912) (lf 9060286504)) (node (node (lf 120409073885339) (lf 128657491853388) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377182403) (lf 127555160375316) (lf 125908377182403) (lf 125908377182403)) (lf 1974503) (lf 126458468032614)) (node (node (lf 11476983971) (lf 6124949611188743929864) (lf 11476983971) (lf 11476983971)) (node (lf 8707800064226900869260) (lf 6272631663363885400096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3260681) (lf 128655074705448))) (node (node (node (lf 73735) (lf 864791188845625398) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 7674638242969750470664) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066907) (lf 1044949474168406058) (lf 122610245066907) (lf 122610245066907)) (lf 3490145)) (node (node (lf 5436219409) (lf 1117018064396681316) (lf 5436219409) (lf 5436219409)) (node (lf 35738356211759) (lf 7674638245168773726220) (lf 35738356211759) (lf 35738356211759)) (lf 128108474425509) (lf 963870384875814966)) (node (node (lf 87971467575436) (lf 1080990369036763238) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217785703672605851654) (lf 999910174259494932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175145169) (lf 864776894657396764)) (node (node (lf 1026915284114751620) (lf 891787497707831304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972615) (lf 882806692772347936) (lf 14966972615) (lf 14966972615)) (lf 3227925) (lf 112155286896680))) (node (node (node (lf 614411) (lf 1053967669344895030) (lf 614411) (lf 614411)) (node (lf 132504104607889) (lf 7453367386077380771848) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832803997) (lf 1044949474571059248) (lf 14832803997) (lf 14832803997)) (lf 3375481)) (node (node (lf 12013723795) (lf 128657491755072) (lf 12013723795) (lf 12013723795)) (node (lf 1441187619047604256) (lf 1044949472155140108) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15638257831) (lf 123157785665632)) (node (node (lf 14966595743) (lf 108860778528776) (lf 14966595743) (lf 14966595743)) (node (lf 113813212455107) (lf 828759098526138390) (lf 113813212455107) (lf 113813212455107)) (lf 16712130743) (lf 128655343976476)) (node (node (lf 1035927981531652230) (lf 8191029983444245594120) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123709085556881) (lf 6494001601647080685604) (lf 123709085556881) (lf 123709085556881)) (lf 3244321) (lf 125358956118056)))) (node (node (node (node (lf 1204357) (lf 981890283426283564) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 8191075019440519381000) (lf 26941055082509) (lf 26941055082509)) (node (lf 22817710100) (lf 8191246171619522560036) (lf 22817710100) (lf 22817710100)) (lf 3522871)) (node (node (lf 385055) (lf 125356808634440) (lf 385055) (lf 385055)) (node (lf 1499191) (lf 7231799293808627335180) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 1044949475510583358) (lf 53332689952801) (lf 53332689952801)) (lf 126452897726475)) (node (node (lf 1515671) (lf 1035953265466703944) (lf 1515671) (lf 1515671)) (node (lf 14161633475) (lf 999889283538255892) (lf 14161633475) (lf 14161633475)) (lf 15906726093) (lf 954875280248963148)) (node (node (lf 123705863938193) (lf 12349472816) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713566560397) (lf 7231844337501482516506) (lf 112713566560397) (lf 112713566560397)) (lf 3162371) (lf 1053965468576776220))) (node (node (node (lf 4630585349) (lf 1053967668673806380) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 7453232278088559411208) (lf 3288719403) (lf 3288719403)) (node (lf 1761493) (lf 8191246172719034187814) (lf 1761493) (lf 1761493)) (lf 3342667)) (node (node (lf 1695903) (lf 125358956822628) (lf 1695903) (lf 1695903)) (node (lf 1581241) (lf 6493992581253686394892) (lf 1581241) (lf 1581241)) (lf 15369789603) (lf 125353386082344)) (node (node (lf 8043492070650799079562) (lf 9150611993433217990732) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182341) (lf 15570763796) (lf 125908377182341) (lf 125908377182341)) (lf 15772475599) (lf 1080987064931844192)) (node (node (lf 15235113123) (lf 7453115184498247565320) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 7305649331493499338784) (lf 5436465223) (lf 5436465223)) (lf 3195149) (lf 116560715481128))) (node (node (node (lf 1122439) (lf 119858981830710) (lf 1122439) (lf 1122439)) (node (lf 35737416605737) (lf 882806691161735176) (lf 35737416605737) (lf 35737416605737)) (node (lf 999920078253867162) (lf 936849889374634032) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424613)) (node (node (lf 14026940557) (lf 131957100331120) (lf 14026940557) (lf 14026940557)) (node (lf 12953575607) (lf 891813890684928012) (lf 12953575607) (lf 12953575607)) (lf 128108474179749) (lf 128655075369014)) (node (node (lf 120957017759884) (lf 1053968771675111520) (lf 120957017759884) (lf 120957017759884)) (node (lf 127008023109831) (lf 7231817313704694988822) (lf 127008023109831) (lf 127008023109831)) (lf 132507057856689) (lf 774704902646890524)) (node (node (lf 30239724216359) (lf 127552475791368) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412361) (lf 7231979448788838760480) (lf 53331750412361) (lf 53331750412361)) (lf 3211543) (lf 15704064040))) (node (node (node (lf 1663115) (lf 1117021362663129142) (lf 1663115) (lf 1663115)) (node (lf 8855301943827497320592) (lf 7453376393276635529224) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332690001999) (lf 936856486981271620) (lf 53332690001999) (lf 53332690001999)) (lf 3473785)) (node (node (lf 46731190509587) (lf 1080992566315188288) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115691323553) (lf 936831191234035732) (lf 106115691323553) (lf 106115691323553)) (lf 136904835916005) (lf 15704997895)) (node (node (lf 12819095703) (lf 96766418878476) (lf 12819095703) (lf 12819095703)) (node (lf 120410416439491) (lf 882806692101259286) (lf 120410416439491) (lf 120410416439491)) (lf 16577781975) (lf 7527136358968959959068)) (node (node (lf 26940786647049) (lf 828747002958528520) (lf 26940786647049) (lf 26940786647049)) (node (lf 1008921229322190992) (lf 1044926384021225508) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227941) (lf 1080987063388209192)))) (node (node (node (node (lf 1335431) (lf 128654403764268) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 828752500516749320) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 7305703377987562766374) (lf 1761367) (lf 1761367)) (lf 3408193)) (node (node (lf 1187979) (lf 136351925076040) (lf 1187979) (lf 1187979)) (node (lf 105015777091763) (lf 7305604284502109274124) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101321437) (lf 8191291225207982391364) (lf 15101321437) (lf 15101321437)) (lf 85770967253020)) (node (node (lf 101165808402568) (lf 128658296324168) (lf 101165808402568) (lf 101165808402568)) (node (lf 46734143692867) (lf 936839987327189012) (lf 46734143692867) (lf 46734143692867)) (lf 16175177901) (lf 1026937272333533268)) (node (node (lf 8265006124671624773776) (lf 1900728) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 130306155323589) (lf 7305658335394219212826) (lf 130306155323589) (lf 130306155323589)) (lf 3318163) (lf 9150620974244193681436))) (node (node (node (lf 4630683653) (lf 102266795786294) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 6494019600652427411464) (lf 4228243495) (lf 4228243495)) (node (lf 1843413) (lf 1044949473899970598) (lf 1843413) (lf 1843413)) (lf 3391829)) (node (node (lf 2214731789) (lf 136354073100408) (lf 2214731789) (lf 2214731789)) (node (lf 105015911276699) (lf 7231871351402665394188) (lf 105015911276699) (lf 105015911276699)) (lf 15772442819) (lf 131950724382760)) (node (node (lf 18143888236565) (lf 128657491918932) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276495052932) (lf 936856480001851412) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1892559) (lf 128658162409572)) (node (node (lf 10773348921001831055364) (lf 675614712372822024) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6375989319) (lf 7305658338692754096160) (lf 6375989319) (lf 6375989319)) (lf 3162383) (lf 15704997928))) (node (node (node (lf 40134925950981) (lf 1053954475205165110) (lf 40134925950981) (lf 40134925950981)) (node (lf 91882494582086001678942224) (lf 999900281473581064) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101305051) (lf 7305793455477668479024) (lf 15101305051) (lf 15101305051)) (lf 3457383)) (node (node (lf 11879587985) (lf 1035933474257174592) (lf 11879587985) (lf 11879587985)) (node (lf 12819325103) (lf 8191210129628363997196) (lf 12819325103) (lf 12819325103)) (lf 1062975421309026468) (lf 1080963975456096310)) (node (node (lf 6375612447) (lf 1053968771943546980) (lf 6375612447) (lf 6375612447)) (node (lf 1035945575865442438) (lf 7674566193072293806102) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 2023635) (lf 9150359765465805717532)) (node (node (lf 56628003266595) (lf 6124994647185017716744) (lf 56628003266595) (lf 56628003266595)) (node (lf 62128917192781) (lf 7674728328156437577760) (lf 62128917192781) (lf 62128917192781)) (lf 3326231) (lf 1026932871938015272))) (node (node (node (lf 81000833945388945089052676) (lf 954868686601748544) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1532083) (lf 1044946173351772168) (lf 1532083) (lf 1532083)) (node (lf 123710025162959) (lf 936857586492899398) (lf 123710025162959) (lf 123710025162959)) (lf 3219847)) (node (node (lf 1243039678052057092) (lf 128656551280712) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115624272032) (lf 891797393312530452) (lf 106115624272032) (lf 106115624272032)) (lf 1117024664621465828) (lf 105562176553024)) (node (node (lf 53330676293661) (lf 1507348) (lf 53330676293661) (lf 53330676293661)) (node (lf 8634058124478226456714) (lf 7305793441184017317910) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3080313) (lf 9150449837458353291292)) (node (node (lf 10994466657705893576714) (lf 7674539163777948139528) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14430150867) (lf 7305703376888051138596) (lf 14430150867) (lf 14430150867)) (lf 3309863) (lf 136355146301480))))) (node (node (node (node (node (lf 155659) (lf 864793394579767340) (lf 155659) (lf 155659)) (node (lf 6862972516324592599178) (lf 6493974564656153624584) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134467) (lf 936849888569327652) (lf 14430134467) (lf 14430134467)) (lf 3309867)) (node (node (lf 112711552966797) (lf 1080969476168351808) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824083) (lf 792710503452540940) (lf 12550824083) (lf 12550824083)) (node (lf 122610245099679) (lf 999913478834339920) (lf 122610245099679) (lf 122610245099679)) (lf 100064618266635)) (node (node (lf 10256777031044682629126) (lf 126458467762248) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13356277955) (lf 891800691847462932) (lf 13356277955) (lf 13356277955)) (lf 15906726059) (lf 14630838344)) (node (node (lf 10805829789) (lf 108862389141536) (lf 10805829789) (lf 10805829789)) (node (lf 44535388872717) (lf 7674737329858134196246) (lf 44535388872717) (lf 44535388872717)) (lf 1941725) (lf 1053954473460334620))) (node (node (node (lf 1335443) (lf 8855392013067104190508) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 1044925282630533128) (lf 130304007577765) (lf 130304007577765)) (node (lf 14967038151) (lf 936849888703545382) (lf 14967038151) (lf 14967038151)) (lf 3547567)) (node (node (lf 1302667) (lf 1080976073238118476) (lf 1302667) (lf 1302667)) (node (lf 9076626847213796245654) (lf 828750301761896460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304993) (lf 1044949476315889738) (lf 15101304993) (lf 15101304993)) (lf 1116978478555529244)) (node (node (lf 120407194837147) (lf 1053958874728136780) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042086981) (lf 891809487940616212) (lf 55531042086981) (lf 55531042086981)) (lf 1974507) (lf 1008923973335646294)) (node (node (lf 11476967587) (lf 5534653800828964536328) (lf 11476967587) (lf 11476967587)) (node (lf 130305886822541) (lf 7674737332057157451802) (lf 130305886822541) (lf 130305886822541)) (lf 3178761) (lf 128654403534888))) (node (node (node (lf 13221601413) (lf 128655344189494) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 7010555456314998652936) (lf 11745452199) (lf 11745452199)) (node (lf 122610379350219) (lf 127555698245674) (lf 122610379350219) (lf 122610379350219)) (lf 3342687)) (node (node (lf 5435957257) (lf 1117015865373425760) (lf 5435957257) (lf 5435957257)) (node (lf 104466155389082) (lf 828759097855049740) (lf 104466155389082) (lf 104466155389082)) (lf 195719848296484) (lf 128654403534855)) (node (node (lf 1279039888305635340) (lf 1080992567657365588) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 47834058006599) (lf 999907975236206612) (lf 47834058006599) (lf 47834058006599)) (lf 24696987696) (lf 1117024658043895920)) (node (node (lf 15369347237) (lf 101164196724744) (lf 15369347237) (lf 15369347237)) (node (lf 13893198023) (lf 7231916398394055458848) (lf 13893198023) (lf 13893198023)) (lf 3326223) (lf 1008911876090232872))) (node (node (node (lf 106507) (lf 1080983769551077430) (lf 106507) (lf 106507)) (node (lf 106114751766673) (lf 7674701293364533772296) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305037) (lf 7674737344151785357360) (lf 15101305037) (lf 15101305037)) (lf 3482023)) (node (node (lf 1812111379) (lf 1053958873922830400) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028272) (lf 8191246158425383026700) (lf 175926223028272) (lf 175926223028272)) (lf 15638257891) (lf 12483387464)) (node (node (lf 6375858207) (lf 87970057289736) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 7231871356900223533078) (lf 44535120437257) (lf 44535120437257)) (lf 135255098540210) (lf 119859250954268)) (node (node (lf 819750800901554310) (lf 7305586267904576503816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 123709085573325) (lf 1044943975939096608) (lf 123709085573325) (lf 123709085573325)) (lf 3391773) (lf 128657088217128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128655344107564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 7305631303900850290696) (lf 1417261) (lf 1417261)) (node (lf 8043744303020015894674) (lf 7674728330355460833316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3309873)) (node (node (lf 7527046286980775231620) (lf 117660227125320) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12349489316) (lf 909804095509004300) (lf 12349489316) (lf 12349489316)) (node (lf 14967038111) (lf 8191237178713918963774) (lf 14967038111) (lf 14967038111)) (lf 117656804573195)) (node (node (lf 7896026205551422750854) (lf 1026943867054456904) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624729795) (lf 792723697592205332) (lf 13624729795) (lf 13624729795)) (lf 1062978719843958954) (lf 15704580168)) (node (node (lf 12953329821) (lf 12349390886) (lf 12953329821) (lf 12953329821)) (node (lf 114912724082829) (lf 1044949472826228758) (lf 114912724082829) (lf 114912724082829)) (lf 16577716415) (lf 1026940572277702684))) (node (node (node (lf 872488965) (lf 1080983768879988780) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907596) (lf 7010510420318724866056) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609976631447) (lf 8191237165519779430438) (lf 122609976631447) (lf 122609976631447)) (lf 3162443)) (node (node (lf 1433735) (lf 128657089052756) (lf 1433735) (lf 1433735)) (node (lf 1515703) (lf 7674566187574735667212) (lf 1515703) (lf 1515703)) (lf 15504023779) (lf 116557292929064)) (node (node (lf 120409073901723) (lf 1053965471798001740) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377247941) (lf 107764488110100) (lf 125908377247941) (lf 125908377247941)) (lf 1974479) (lf 15705260167)) (node (node (lf 12013854883) (lf 6493884492663606050824) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898132620) (lf 6493992592248802672672) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3293449) (lf 105565599039528))) (node (node (node (lf 188423) (lf 1053947878135300150) (lf 188423) (lf 188423)) (node (lf 1433767) (lf 8191147077034557440008) (lf 1433767) (lf 1433767)) (node (lf 122610245001371) (lf 855785096081817648) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 9731940489) (lf 128658297012326) (lf 9731940489) (lf 9731940489)) (node (lf 35738356211743) (lf 8191147079233580695564) (lf 35738356211743) (lf 35738356211743)) (lf 125909316706469) (lf 1008906381149601846)) (node (node (lf 120957017759898) (lf 131957100593264) (lf 120957017759898) (lf 120957017759898)) (node (lf 98531217821735768159698950) (lf 999913472794427412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175145137) (lf 128653329760284)) (node (node (lf 1368103) (lf 909801896485748744) (lf 1368103) (lf 1368103)) (node (lf 1695943) (lf 891813892027105312) (lf 1695943) (lf 1695943)) (lf 3277077) (lf 116553870278696))) (node (node (node (lf 1155211) (lf 1053968768856539190) (lf 1155211) (lf 1155211)) (node (lf 864788446912544912) (lf 7674728314962298044424) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832738461) (lf 891817192172601406) (lf 14832738461) (lf 14832738461)) (lf 3408249)) (node (node (lf 12013756563) (lf 1053965470992695360) (lf 12013756563) (lf 12013756563)) (node (lf 175926222913568) (lf 1044957168736649228) (lf 175926222913568) (lf 175926222913568)) (lf 15504007367) (lf 123157785698400)) (node (node (lf 10671579287) (lf 15570370568) (lf 10671579287) (lf 10671579287)) (node (lf 120410282221763) (lf 7231916392896497319958) (lf 120410282221763) (lf 120410282221763)) (lf 2023655) (lf 1080966175620202524)) (node (node (lf 26940786663461) (lf 1044917586049024008) (lf 26940786663461) (lf 26940786663461)) (node (lf 132505178579089) (lf 828753601907441700) (lf 132505178579089) (lf 132505178579089)) (lf 3277089) (lf 15705260072)))) (node (node (node (node (lf 1335429) (lf 1053947877464211500) (lf 1335429) (lf 1335429)) (node (lf 1351106279510458404) (lf 1044923083607244808) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916741) (lf 1044943976207532068) (lf 14295916741) (lf 14295916741)) (lf 3309887)) (node (node (lf 647199) (lf 126456320278600) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 7674521151578461880332) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556818512) (lf 8191246189211708604484) (lf 193520556818512) (lf 193520556818512)) (lf 131950455947275)) (node (node (lf 1319049) (lf 128658162090056) (lf 1319049) (lf 1319049)) (node (lf 15235375299) (lf 792724797103849492) (lf 15235375299) (lf 15235375299)) (lf 15906726061) (lf 1008918475777507404)) (node (node (lf 123708011454621) (lf 15570698288) (lf 123708011454621) (lf 123708011454621)) (node (lf 121509793849485) (lf 7305631313796454940698) (lf 121509793849485) (lf 121509793849485)) (lf 3195139) (lf 1053967667600064540))) (node (node (node (lf 1409392645) (lf 8855473077860397006892) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 7674593206973476683784) (lf 3288719399) (lf 3288719399)) (node (lf 16711950551) (lf 1044943976341749798) (lf 16711950551) (lf 16711950551)) (lf 3178833)) (node (node (lf 1695919) (lf 126458468450406) (lf 1695919) (lf 1695919)) (node (lf 16711688377) (lf 7305649320498383061004) (lf 16711688377) (lf 16711688377)) (lf 15772475619) (lf 125353654517800)) (node (node (lf 8043618171440365453450) (lf 1053968770332934220) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026937276964839618) (lf 891817184522125332) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 15772475567) (lf 1117015861950873696)) (node (node (lf 1351717) (lf 7674476113383164837896) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 7674584212968361459744) (lf 6376005711) (lf 6376005711)) (lf 3244301) (lf 14631256104))) (node (node (node (lf 1237127) (lf 1026920777310076982) (lf 1237127) (lf 1237127)) (node (lf 62125695672361) (lf 891813890416492552) (lf 62125695672361) (lf 62125695672361)) (node (lf 999920078253801626) (lf 999900284157935664) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506533)) (node (node (lf 10805715081) (lf 136355146842232) (lf 10805715081) (lf 10805715081)) (node (lf 12953575599) (lf 936849886958714892) (lf 12953575599) (lf 12953575599)) (lf 130307497435301) (lf 128655074705419)) (node (node (lf 2214846491) (lf 9150621011627589025888) (lf 2214846491) (lf 2214846491)) (node (lf 963883583311200390) (lf 7305604289999667413014) (lf 963883583311200390) (lf 963883583311200390)) (lf 132507057660081) (lf 7527046286976412385308)) (node (node (lf 56628003282983) (lf 5682272789415183171592) (lf 56628003282983) (lf 56628003282983)) (node (lf 62128917192783) (lf 7305766425083811184672) (lf 62128917192783) (lf 62128917192783)) (lf 3227927) (lf 136347495497768))) (node (node (node (lf 1155085) (lf 9150666024534118629430) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880016) (lf 8191246156226359771144) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12913153249393488019486) (lf 999906881764573252) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3506553)) (node (node (lf 46731190509573) (lf 1117021363334217792) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115288670369) (lf 999881586956746772) (lf 106115288670369) (lf 106115288670369)) (lf 136905372803303) (lf 15704998027)) (node (node (lf 14966579351) (lf 12349177868) (lf 14966579351) (lf 14966579351)) (node (lf 129207314768067) (lf 891813891356016662) (lf 129207314768067) (lf 129207314768067)) (lf 2039929) (lf 7822284264148849655836)) (node (node (lf 1333091880732508196) (lf 7231817306008113594376) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1080978823360118928) (lf 828755800930730020) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3309861) (lf 128658162090024)))) (node (node (node (node (lf 1597575) (lf 1116987273641525292) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 7010501413119470108680) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 7674638259462424887334) (lf 52232641372183) (lf 52232641372183)) (lf 3440961)) (node (node (lf 1187975) (lf 119860459159628) (lf 1187975) (lf 1187975)) (node (lf 101717107957927) (lf 7674539165976971395084) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321425) (lf 1044949475913236548) (lf 15101321425) (lf 15101321425)) (lf 954848891969896476)) (node (node (lf 1269787) (lf 1117019159478976584) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 999890383049900052) (lf 55531042021443) (lf 55531042021443)) (lf 15906676941) (lf 1035944471588290644)) (node (node (lf 2617548835) (lf 114362363281476) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 891813891624452122) (lf 114912724033677) (lf 114912724033677)) (lf 3350935) (lf 1080992563899269148))) (node (node (node (lf 9463472261) (lf 918836590779400246) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 7231889363602151653384) (lf 11879702699) (lf 11879702699)) (node (lf 2040021) (lf 828759099868315690) (lf 2040021) (lf 2040021)) (lf 3424597)) (node (node (lf 3288473613) (lf 1026943872825852000) (lf 3288473613) (lf 3288473613)) (node (lf 105015911211163) (lf 7305658327697637818380) (lf 105015911211163) (lf 105015911211163)) (lf 15772442787) (lf 136348502523944)) (node (node (lf 18143888236557) (lf 1053965472334872660) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 999906875724562452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1892527) (lf 1080990363466727526)) (node (node (lf 11611185315) (lf 693629111150739464) (lf 11611185315) (lf 11611185315)) (node (lf 14027448523) (lf 7674593220167616217120) (lf 14027448523) (lf 14027448523)) (lf 3211535) (lf 131953878499368))) (node (node (node (lf 9740061023700435124228) (lf 1053958873251741750) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91882494649641645491191824) (lf 127555697967112) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832853205) (lf 7453367408067613327408) (lf 14832853205) (lf 14832853205)) (lf 3285391)) (node (node (lf 14027071633) (lf 128655745941568) (lf 14027071633) (lf 14027071633)) (node (lf 12819325087) (lf 7305793435686459179020) (lf 12819325087) (lf 12819325087)) (lf 1062977070777794724) (lf 1116992772475125814)) (node (node (lf 2080595991) (lf 1080992568731107428) (lf 2080595991) (lf 2080595991)) (node (lf 8486466157489704943750) (lf 1044923084546768918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023603) (lf 1053942378832248860)) (node (node (lf 56628540137507) (lf 6493929528659879837704) (lf 56628540137507) (lf 56628540137507)) (node (lf 62128917192777) (lf 8191237162221244547104) (lf 62128917192777) (lf 62128917192777)) (lf 3162395) (lf 128656551280680))) (node (node (node (lf 81000834017446539126980612) (lf 119859653853248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 8191291192222633558024) (lf 1466531) (lf 1466531)) (node (lf 15101321431) (lf 999907981276201030) (lf 15101321431) (lf 15101321431)) (lf 3416479)) (node (node (lf 1243039678521843716) (lf 1117004865827602504) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 106115624206496) (lf 936833390257324052) (lf 106115624206496) (lf 106115624206496)) (lf 131957033582820) (lf 1008911878707740736)) (node (node (lf 10625612834976808796176) (lf 12349259798) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8634058124478159274122) (lf 7453367393773962166294) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3080313) (lf 119857237000220)) (node (node (lf 1342097980609806346) (lf 1044919785072312328) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698586323) (lf 7674638258362913259556) (lf 14698586323) (lf 14698586323)) (lf 3457321) (lf 1117024657037197352))))))
set_option maxRecDepth 524288 in
private def p21105 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6726b8c46b0b1133de28d85888bc733dc2f14d6f844e143c2b1828c9adb146c65d4ccb82f2332a294c529017135ae0c0807d1ad316d42f54d67861a0cf2665c25119953596258850e9ac717342db4d1f9a3e06026abcd5701f13586017805e9abf0a242b344a99aba03442544d5d8aa616226adc22b0b113566015833a9aaf174c2e44d558c5e340a67eccfd030134de0838d370241354e13e82c89a8f083c0464d3d87460232694c5150b11345e28f8cba9a2b135419e45df81d2055c2d985df0241344603d8cf98b6e33de2e680f8998b03541cf808c8d030c1c19e467f88ce0672186c30d0616159a33ec04504560e9c046467b841e0222339c25105c112a61fc84a907ed0a8e151855f0551026e066809a8cd7019c68a466780a233e232fc0bd1a2d19760ac8cf6821708f4085465b8776344232cc0dd198919560ac8d468c07056469e434d80ce180a02fc04d00bd0186026806083c701440f1407f80ce01fa090c0690241048e034812280a7014c1a6407b80ce01ea1a7c053069d079602881e4820f013c0834109809e0422082c04f02090dae036836a80fb019c03e464f8ce6196a309c6730c25193633986548c1319fc30445e78cfe179a2ccc66b0b3117d633585f48b9b19ac2e6462f8cf634a22cac67b0b29189e33d862e8c4b189c312460d8c4e1832323c64f0c99190632786408c8b199c32e462d8cce18b231cc6810cb1186630c86468bef186431c45f38c8a17da2f7c65f0bdd165e33e85968b3719f42f9400f8b36003a2ccc599001d165e2cb800e8b2b16540074d518492149c169820c99bf01cc66f4cdd80e633721bcc07506f1023e037808e811b01bc04641e780b2079a1bdc07506f507ae02c81ea83db01640f6420d80e60832103c073040d08260398208841701cc105435980b60d62087c057021d022e037808a811301bc0444cb380e232ca09ac071026904ce0388132826f01c409b435b80b60d6a1aec05b06b90d5e02d835680cb01040324d4f81b634326a6c4bd005934760628d1c89530e8c2544d4b8a3e162231bc03f019e330a2dec4d50675026e04d83b7092a16f433d85e90c6e060c12c83e483ff01a40ff4d49827603e22f2c4ab07f10d7e02d835e83ff048c2f281fe8c0b145c11745e58c0a179230bc6450c2d00160b180048c6b186431a45df8cf6177a6a3c0e50209026e06683b70135170e2e1809a9a8b03841e180b89a2b345403f45cf8cbe173a314c6290b4d350e1c083f68c6319f4318437d80ea0df2684c26b01710dfe04d8d09020d058603a837e82170584034810a9a830a5c002410b81d20a5c0854d3f89820732301c02f00fd17062d5860280c7026c2e085ab00c5171e2e3809a9a7b01340834d3b86561372694c5bd013533e667c81e48bfb34a42fe4d0f8ab209da67fc04d03e200cc02f42a5855e0a92002c04d1a1e19142fe81e30016001467f4d0f809a16bc2ed8d0e9a7315641394d378bae178a682c00f013634142cb46078c8a181a315c6190c5534d6178854f04ed345668a809a8b7f16fc04d45cb8b9603e2699cd2505dd34c62d585b68483016412041fd80d607f20fbc1f70bfe19d2697c25505dd34b602680c302b205fc08285d70bd9181632f86049a57181c694c6450b71349e069822504dd346e03780d3044a346a692c6710c3d167e2cf86389a4706dc14845ff8cce17fa332c1110861168e2d18640848309043324d2184b60b9a338c6730ce117162e2809a8c7b19fc31e45cb8b9619f42d446018cf618022fdc66b0bf5347e2f685ab8cd616aa68ec05103e63472085c04f013634240854d1d8062017a2dac67d0b69346e02280889a33065c1804d1782ae04fc04d807d1a2b16f433d85b28b3f026c2cf85c69a27170404d4d11860a107c1a74d0f80be000c0824d0d8082330a685cd090135183e307809a8baf19ac2eb4d098bae19ac2e0460f8b861764082459d8b3a183a2e9c67b0ba533de02780330186017c04d8cf70b4d341e32f85e48bf319ec2fc45e18cfa1782314c67b0c51341633e85be9a0717a40c04d01814209ba67fc10500be174c33d85a699fb03e42f58cfb8cfa172a67cc5fd013616742e2413980e203ac09c4cf78cf616f2126c059049a19960d281e683d3016412681a503d116862d086649983010c660461580e204e22d2c5a50c2906c60d781b10acd168e2d1867699eb037c0ce4cf386961082678c27b051933be0d5802c99db126431fc64b0c7e1052675c1a7008a073230dc61b0c231a043084ce984fa339e15c828c99cb0ad41464ce384fa0a32670c4610b1118fe339863e8c7718ec321c6810c85099613682650171337e0da824b04113376124820699b711ac28f832f0751336628a846106e60ea266bc49707f719c4339864a87e70fcc05283fa99ab00540148338835306a40d382c899a70b141648cd180e6069c12482088bb3197c2ec4ccf84fa0a2a666c0ab016200b20d5c1a90356159a665c3d1017133260b68490998f148c2c44cc584ee02cc0ce406580aa03640324cc380aa0192254c4a90b11330602a80db00c932fe0e581c3005932f62918cbb88de16222bdc57b098a32e633786538cfe194a65bc523196b119c2c44cb381e204d2658c401080600b22a5c2590a9532a61ec8ca8995f096410b4cad83b207da655c3db07be24c2654c34b06d1) (ReplayFast.packedGroup 6 0x1ae435a834b064a31ca71dc05b00aa295c0f98c529bff1c340ec86cb05b61b8a6ecc5690b0a02c404f8059184e0fe41fa855319c134de27a86b8990f321c4c9c0b1013e38f24c0c05900ae0b54151444b8162007c1c5844b06f10b460ad82d08ccf08dc333474388c605523a0c3cf06b11cee5e581f317811bee1ca86f986120de237bc0dd05ea12840ce46f38362079a378c06b00d2290c15f89fc8ddf101c18b85668dd7057c074813d1a6d06560ca857e8313062436f46e99baa19ba36fc46909591b761578cf08da315cc16a85928d9310142298ddf08611b0e19184c28d8305ac6ff46bd89b613640248dd88d6f0a0414846ab8372095410d464d808e023a054c0211c3e0ad401080a90c9a15a4054464d9c6213fc2c240a9804238c40548e1f09f902a6054802303ce008471882b50c9a1b7435e86ab0e8119360108e3100ea01bc03986c10d861b246b285170c9a1ada364c0ab01521502361c0211c6202ac05486c30af219bc329854100ea01bc0398d650a2e1cec11881b709891b0e054802303ce008471882b501561aac2a0807500de01cc6b285170da21936117823104a606dc2a384c50c9a198a360c0a90046079c15a87430dbe1b04355c1d9185107fe01082b5052606dc0e381ff1c521baa0ffc0211c621be437880ab013a009400986e90af61bec22086ef0dce0cf41fc83df064a267a010c6f30df60ad436480210d560b2c2bc807300e219b4308899312fe260414c823b0346057c07481fe8d571bdc37c82b50d921b0c01080a9013a008c355825703ce09cc5f6cb6d18360a5c62746f78a4e1bda379c6c30d920ad400980231c7611042b485851c861bcc7228e430de602ac054807500e62fb46b2854097db1bc437c86c30152027400980230d5609cc0e68257037207645f64e4589f21bc40e686ab037207645f74e438dde1b0c05580a9013a004c01184f709ea1aac37386f904e60fe437881cd04ae06e41ef8bfe9c83066c17e4ac5842a2b1271fc0ab013a38f62a683f89c7702a401181e69c7315941464e3780de01c40a94e2b88ce38aa71ac19b060138ce19384c2960714642c44af9864e104a544cb0315f204fc5444e2b8a3638aa70fc06f00e6148470f4e3180de01cc1348e209c5f161c1174e2d80de01c4236815282a301bc03881509c5701d403783eb075d0546234819702a138a603a807108be389e1ff84589c4b161c0a844e789ce159a711c5170b11388628e822e9c3f071c1184de385ce1b866d3861e8b4b0c146fc429b853615e42d286788d370194180410187f20eba010c0210d3601bc0388111029900863648021014e043c08081150dc210ec37d81110af219b43088de305352a7e0a1813d153d1f9632984c48dc31b8401080a7021e02a417087e50276029c010810f01520b8404e8d7f03391f963f2806f1afe1bbc0be8aa702822c0a3f2c071172605f46bf86ee8fb3011c04647cf8fca1f6419187ce836b06cc0da85669c3b159c0da82c88b8b01ac11a85c49c3701440cf85949c3303a40274e1788c2379270ac06d077618ba709c0bf019226aa708c171057e04ca707c16b0171383606e816d0171382e1e7835c9c1308fc10e8e07834e081a65cc4c9197215e26dfc4051b7d359e0248d669c0b37fc05c807105911c667028701064a1c62702c32706421c2a701c54709df168433a4313862613bc1ac4d2b834601ec69581fc8243057c07481209c0334c403d4dff80e6092405c4dfd88c6054a6fdc0ef057a121430a4df98b2e16a21bfc27d05c1013e027837e8b8317040fe4df7834607f26fac049005937ce0b780eb021d0f3621383cd06b9377e1e38dde9be32bdc2138af29bdf056468581089bdb05c415f824905c137ae15f8cdc8c7f18fc24b427981a60232138c279014609c26f4c46f010e0552328c6390ca1379e23285889bcb101422a4de385960bf26f0c5110b11377e1878358868314642ad4337866e00641a04ddd81aa02326edc047072a376618483389baf158c26e4dd58ca6130a6e9c3ff083537460e382909b9f09f41484dcd856a0a4a6e5c12d02a50c2e2b084db09b2012418583389b930cbc26e4dc784060b226e2c19705f9370e230837308a537062318dbf825a11521fdc3fb0af136f625a802c9b7719bc2bc4db9896a12cc0164db788260c6c0aa83b302f60f4c24d4db587fe114a694c45d0b1134262338d2884c7098c6844d258a6202e20cacd2505d106260ca8189017136ce13e82c29b63092c6d7c1a7041136b62c782c49b5701a40338da982fa051a6d3c6710af10026689800903c9369603780d10171368e23084589b430c1c1ab4d6982fe35a403d44a381be128a6cfc14300f50b4611c82e505a13676234815480a700d41b180530c5201826cdc24305e2343a6ccc03f0115365e1228551078a15026cac16f01d604ca6c9c523076111362268cb29b2303bc13e81329b1f0364021c043198536360b182970209362e215810e9b13073413f828c8073030401c838700fd35962898d649a9b12fc6a64d8788da1622188c3130622159a0a5c3a10296022a69ec2291a79361613d828a9a1f03846874d8380ae05d405c4d81874635d26bfc57108fe164a6bec5150a1d35ee28a8cba9a07174c6814d79896213626bbc2450a9e09ca6bac3a10b11155e2ab85889ae7089c2c444a38946)) (q (ReplayFast.packedGroup 6 0x26fc4eb83390d2a075c2c889ff021629aa4ebc05506ca0d84539841913a716244dfc01f0022146c28c833a8d2b0d9402a89d50c922a0c34a81191c851a560ac80e50dd6041c4ff85d5089e18c43488a7c87fb015402c836514761924221811913aa390c07281590a5a06840258297047a183c2b6834b0d29078602a80591476012c307829703431644535400f86c20d941ea83d907c2018405880ad00aa006c0078a5514e206843548491083a0ff40f089f7026a1cb6236841a83c3015402b89e500b2078451846a987fe117c20d41a180aa0d8402b836513ca110c08c841d085228344e5815901ca041c2ea863103421bac4fb844f14da1a46182836a8343015402b89e500b228c4056801b03c227dc30a8d3719e606820f0c10b03431644530400f86ca0f541ec83e100c2016402b8055003e00445b68ced0672110c20e800f145a29744f0871f055212140eb89f502be3862007cced00c2110c1f083d506ca15c420e801f00220cf426a84cb06722db402c805700aa04644e98423090a159c0eb81a1001e270c4de89bf021616444e441a180b2015c02a8a0313b227c408580938b22282a007c01f00220cf426a84f306ca0f541f0805900ae015400789dd13b61a4401d819f0342275c0738093046e153c4ef41d7815a006c65d8134834302b402b80550036055c0ad89d713c60af430a4093809616fc2cb83450e59003e02c8055009603940ac81070bae1cb41a281d71432003c689806700da26b46ed8a34801f00ec0ac80e5020e1764056805900aa012c00d8093001e068451486eb13e60b0430a41d781ca041c2ec8691009e08f402a804b068a07840eb81dd001e1aa401d829d143d274e02c805700aa012c51c89ed142a274c2a7815901ca293c5128107046e1a146854d6388be1622679c04b052e08f43438dee99db2db44c74a2580b2015451c8a2503de293a62bc2970c1d313e62289c1134a04fc4df4c45988a26ac0a089f0988b050c09e89a896db007c008851b09a20cea4c0c07d1ac603ea38fc05500ce01b434689b1072a29622b6c04f086a1a3a154c2370a9e2912030c2a900c218ec2c1871f130210fc2b6498f883216222b6c0af013e016c02c8055003e00444c78a57184a31cc19e84f90ada09dc71d498f815e027c02c8055003e00441b28361145a295419e84f90ada135413b8c449303160c02d8055003e004421f843b0e4e263c27b84f91301263e35986ff015e027c02d80550e6a09dc12d8a4506ca314a4c0c733067a0d2c3a2cc7314ad1c7e1c286cb0c76160c02c86ad0e3e13dc386873f83b2263a38fc0610c760e1436586ad0b061bf4057809f00b2015c13b871104b6306c5b68c57052e1644627469d80aa297a345c05513a9192602b805513dd18ee15c86da8733146c28a874480c30adc21f80610db50c7e134830080c30184154801f00220c7c4e5833d09ea13e421d863b07be0e64391463b80b61c9c399834b16610e6639f872919e618ec20a431f80c2015c02a87090e0604740bd8cec80c30e64018805500ae04740c7817b0552031c02d804b003e00446c8871f09ea0cf4639868b0e121c0c030869d0d5a1c2c2d480f509320e1432486cb1baa074c18f85968e3f0e646c882a900b6007c00889810d6a0cf4639871e9b230aa402d8059184a0d9467486e2994b05643174399855202c4056805700aa007c0088ca50e0610ec08e818f0d3a0e1467382930aca364472786b5067a297452a89f509221c640a08da308c226c41cc85889c9f02c4056809f00b201540088a3913e612440a089ad011602242308d5a994b0aa402c8055003e00446528a2d14aa0cf44c086b4994b0aa402d805506c2295a4e5c05b13960d941b38b3a9397016c02a89cd06c2272a639c36506ce31ca35ac6b50ada1aca541c05b00aa32941b28a829c9b0adc36dc5690b091aee29085888adb13e435683df0d750e162b682b107091ad627a84f90d6a39341ef86db03b21cfa029c30300a52fc602d805900aa28cc5f881f518392fce02c8055146e2fcc0fa8c1e8d6b13d435a4e4d8d9e07643994e4b8162027c1fa8ce11c9302c404f83f90a360fd2534c05700aa27b414b8a689c8f07bc5284e4588c604b40a74e4380aa285a71ec39b0b1137fe236846f06711cee39d8a169bb3118c2c44d3780b2015c16d82830555321e02c8055150230f40f88c18988b28740f78a4497f3016402a8a2d183607d45f7473983e607c45fc471f8d5a1ad636581d90e19111e29081c71bae0a2a1c2c05900ae09ec15342a98ad210fc21d82b90b0a321c05880ad092215a404f805b003e00442c28dd905520fe463e8385088e0cf469b86b106961ab2223c05514b6016c63e8c7506c61ab21c2c05514b6016c63e805716f202bc04f804b003e00440f981f118aa301c139821d044a083c1138c4515ae162411d802f0176118422384490672320c5d08c7507720e140af866a855302c405684911bb215a42c2809f00b6015400f8011003a13dc27c833d0d6a1c7c0e6851d0b12118c230844707ea022c6418c7d14b631d456b83b9060a0aa405d80528e3f007c008833d00aa37fc154870d0e3e1ce41928a5503e2300a154c1d91c7a0aa26ffc05b00aa295c0f88c048553016402b8dff05521b2a71ec05900ae0d2c2c882a90d991ad600f8011067a016c35886ad0d5e) (ReplayFast.packedGroup 6 0x15e433686430841259650c89ca8c6b016c20b8b47093e003420b863500aa016c4e68059163602c404f83f90ab2287c59344178162027c4b2836506c6105c5a88b4116a6127c357441792ca003420b89931391287e0f986b293930d8c1b28b3d003e004400e89c91626042c26a81cd0832331c19d49c980b22c74319c1f10d65105e4b2836306ca016400f8011082e127c58e8b3d09422c24061843d02160cf4589829d89820a7220bc05900ae012c5a78b1f15ee2cfc25584a51616030c50c8381073a0e244e48b4d16020ee418281d708a60dac20b8633021616ac67f8b149433007c00889ff887a0ce24e4c0e902b2030c1c08389073e2d3454983b9138b04fc4c049c380aa01644e180af013e08f411b89c91a6a27124fcc1191381259602a8964801b01542498007001a27c64e889ed93261a2a4f3ce490b11278e7238a3a8e471afc2c446f78a0a140c25784dc8d7f02bc04f85550a0a148413946958162027c6ae83f8801b001c058809f001a1a541b18b5116821abe1fa8e491c791a56006863580b62d22006c00700c202c404f805b001a2d141fc805900b62c6c5a28559164e07cc34a400d8c6a001c00f8011003a0d8c4c98b3d001a1064357833b0d7e2c4c66381cc8d7f018435f8b2b0a9e141235fcb4f00b22c7411b80c503e2015c57a8119161205646a0859116711abe02c8b1d00c2135458981f10d2b1afc66b857e801b0d8c4c98b3d00b22c740858b1303e2003231fc38b1ab918d600380b1013e016c5998b3107f20fd41b18b2f166a16ee1cd8d5c899f31e41b18c8087c331f41eac36318e90a76019829c8217007c0088d1480bb1ce45fc400d8c7e1aba003c05b001e001c598800700b6003c02a8a5718e631fc02b8b7700b230941ea83d907c20f7c03080ad0062039400685a70b5216bc2e985b519f616746c68c6f00ba2b54085811d0dee052409d8b9f01f6057c208810707331074221410b80ae016c5bb805500b2309404f804b0022314c71d823704ba083c0468089072a31ec036862f02be04740a48b9e80bb015402d8a57006202b400e807d069a04ec0a18141041e2f3c5cf8deb0dee310c1098c52801b015402d8a5719020164612801f002233fc60284d5067a0cec1cc898e800f003c02d8057000e1a545c44007800e01841ef83e107b2003c085844302320f541e980b1015a016c39189cb168e2d2458384190922133c02e800d000603a457e844f16860dac31986350b5616ec4f1807d1519017602d8b0702b2016458d804b003e004400e8981151a279c67f89e31622017426a81cd0b7a37a434c49e780b2016c58d85a70ba636342c88b3693c7016402d8b1b0022007402f8cff03e62c4459389d789aa08940e6498180ce00bc03e85b70b6616ac2eb862f00be075408244cf80b604ec4c08a8d027e2bf422784cf07320eba4c0c09f00221d1e333808a8e47001c03083e107b2003c0858443082204641b380ad013e016c00d80110062039434a8be5192e056420b84190e362b9c391813b027a022c5d4839508a604d2391c05900b630d401880af01f617342e785ed0b5a05fc67f8d1d05c630546938c688e37050c4c04695800e01841ef83d9088602c4056849107fe117c20d84cf0d1b0e642c44667874e1622267c01f00220dfc19d442988522e5c0a08aaa8853050c09e8a9c86ff162428f85190e35001e20e810b06ce003c1ea83d907c2016c02c8057003e004400e8435000e0cf44e58b7d185604640728bdb0c0617542ec85b50b5a33fc68e8c0d18ba0dfc0e64007800e10741b3805b00b2015c64b89cb16fa326461581190852108c0728bdb0c0617642d68cff181a13346af437f841e08941a68ade800f107402d805900ae001c5418c3717162d242148423023203945f386030bb216b467f8c17099e357a003c41d00b6016402b84cb0232001c5b48c35177a2c6c2148423006203942b386030baa33ec1bf43fd874a16221bfc05700b601645b480e5015a006c13e80f9027604f40998b9c856711840eb400789aa132c260805b00ae001c6f88b6100620a760cf81f119fe16a42cd81bc82131a1431740078232130420e805b00960ff4159820f000e33fc60a8bb5162210a421180e51a3a159c3018bfd0baa16d41a68109156e302c6ed81a100da3042084c0af015a0a74178837e800f016c02585a70b52174c2cd81070212001c001800b01ca18bc58881d503750ace057809f00b6199c2d38cff176a2c4468e8bfd04de0acc1788cf31815199e02d804b003a174c0838109000e039407482970c5e2bf459b823b1bd62c8a1fec119015a016c0b1815f02b22f5c5cb8be50852108c6fd856683430a5c11e8dee82170f7c1ec800f00aa016c53b810b00b228cc02b89e707aa0f840258119139a283c072815907fa183c14b81a087fb016402d8055146608f40d0c59114c5042e02a805b00da01a4346869714ea27e428d844f03ad003e1ef806106c2003c3a3857f0cde18f408584130e45042e1ec83df001e1c6c235810b00c20d841b28435034202c4056805514e2106c1ff849083c3067c33341a1865e1412085c3df001e0d941ea83e100aa2a0c52f864913aa039402a805906ca28ec32486970232390c0ac81e1047a0682007c36106ca0f541ec83e100c2016402a801f0022003c5418a5f0c9228ec53983fd083a))) (q (q (ReplayFast.packedGroup 6 0xcc06181810c8702b409d801b00b600344e58429026a11740a18ad50b122ba424f85830c85272e09d809f0022022c23385fa892b1254003471d82861c724e3c09f0022088404449c380d6068c2cb49c1806e1c7605e807c88cb007c00884650e3925b60a18d6a8e3702f438d468d89b200d62b0841a8067015402d896c801b00d400689ed006600d434649bd80b601544d2ca0d14260d84507496580b6015453c8a7306c22a02394c361146d1c964db83611365197e52483611499003601a8033001a197c39480550d1a12ac50b85830e4a1624395c4730c851ca632f80350066016c02a8a5714aa28241b084ab14b517ee2c480b1013e0e8c2fd83f68cbf0034239817b006600d4392858900aa275422086428b8f05ec02a804b0cbe171c70980bd135d197e11b865e88ef0ef40ae849308ed1c56058809f07ee146438a4725894a1a32347c05700aa27941b089ea8d1b01544e589d08c87161c32184ac8cbf08ec51e409b80ae01544f2836113d627bc25285830be900d602d8059013600d458d45f58c86162201ac0350bea197c345c4a50b11197e2fa809b00b6264c5a445f58bea0d9c04d805b16890eee68f805e806b17d41b3809b006a016c5a28b490b06190a01ac5f5006a0d9c04d8033001a02c4057809f00b6015c025801d07c2133c5bb8553071a18a40b283f718f62f3c1c085230a2a0e8c1dd80c304122b54621823b0cd6084c1398c528c8702c404f85530c85196e10a807e8c5312ac72445f5813600cc02d8b3a87c708dc32f409b81360d941b1800d0066016c1f185f507c2133c4c980591846107c1f5843908821ca4347872b0a9315fc27785488beb0034019836306ca026c1f1805916322d042fa858308ce10e4391868f164917d659e899316810f8e02b8af086ff12ac5e6409b801a00cc1b183650136015c578841f077a02c404f805900ae012c59e8af11632264c1fb8165094a15642fd8b251516019c001409b86c62d04019c0b1013e007c008803301360ce41bf868b06ca2d4421e83f486ff004400f809b06930cec26881bd931e0ce2074c05900aa28dc0658a028137026c0748467037a29d45a841bd801a00cc392809b01d20dfc20f8493077a01541a489d10bea0e7c25589a5138202f40de43498e4a160c0068033013603a41bf841f02ca119c1de80590e460d241f1839f072a2c745958b4b00da1a321f1c05900962a445428a8707122a3c036800286930ef41c0846706fe05942c1872306920e241f580bb00ce107c0b283bd0a0a140c26a84e107c601640258003161a07d421c86b087c701640258b1716522c3c32d862919fd0d261a48b2a86ff119c02b8a7515e903a604d800d00660ef4392805706fe0f8c4c98af502ca03a454886fb874a199a346c04b000503a64c9858307020d2459586bf0b12016458e805715ea0e04056804b003611bc2308119026a2c240748afe869302ec0178059163a012c008801d03e608dc1a4866b1626083c26a81cc87c7271c5a8437f80aa27c204dc00d00660ef4392805700aa0d944de89d5083e026c1bf849513f10dfe02a85f51386015c4de81650702012c1f1859f018226941d2837e8b3f167c1f243e387c606f22fac06700da26941ca89ce837b01544e18057137a059402584770b8d026e01983650e4a01544ea8583001a015c4de841f003e004419e809b037a10644e9873508661ca204dc01f00220cf420c83df0d1900ce392800d00b61abc5a28033092a0464583403380b601544e68b491526160c02b8af302ca0edc06380591636012c00f801101361bec68985c70bea17dc019833b07020f940dec5430a0900ce26084d5162200cc0f8819f0379026e02d8055139a2d2454983b700ae2bcc02c8b1b003e004408c8b0701360cec4b284d50d262c440f8865c8137016c02b8af300aa27345498165018e016458d847300960e04230809b151a0e545a184531c2a0ffc2d3810b19fe2c4204dc05b00ae2bcc02a89cd152605941db80c70096019c01785c70b8619ac2fb85ef01360f940c18b270a860b8c38c4a9380b2016c58d8237047a2c9c59b8a8385e229de2a787188df702c402d806700da2a3437d8b428d5f1abc2528a7481d3030c07446af8162027c35749c7873629d2392c9c70e4a29d61ce8588938f016c02a8619938e2cc41b28b3288ef186423b472580b629d43928b3094eb01544e34725803e004420c833908c20e6c006847300b6015c1b28b791912107c085828b0e4a29ae2b2855f086127162d1841281d303a44e2468f877a012c0b2841f0d1e000e06281f3046e18bc02785a70006017a1cec0b1013e0e744df83f694c708541a68d3100bd28a612981f317e11c7623383388bf7004420b8ddc869308dc0cf82150cd601fc1a485b70bf6079211ac05900aa08dc11a8a288e3302bc04f82768e2b1c6438a83230e39293e2c4838d8162027c2a9838d07ed28ce00f8011067a147c19c4a2597a20d945e74a1997b60d945ee49c9991e366c631464387ee147c2824635803e004419e8d4b067118ce63a849f18ed105e28e8588853b0a5c648400d801a105c02d8635168a2d245988583053a1cdc319843508421c9a319c05b00aa27345a489cb00b22c6c085863316210a7620b805b00aa273431a8b451692031c4e580591636007c008843d02160cf414e8b108843) (ReplayFast.packedGroup 6 0x17c00f8011073a04240ad805d09aa38f419d415b873a02c404f85591c7a0fda084c0b1013e007c0088109190a0e240abc9ff07e90426003800b001a01646148d1d18b233fc604805716f60394018805f009601b41dc8305021217546c68c7102ae2f4c32a815913da075468941578162027c25582f507ea0fe40ab85568213015c5bd8059185202bc04f804b0b2e270c0e981d1188e183c10e815902c609bc5e982f518e1002e00383650162027c02d85a70c4e002c2678c89063a12ac1fa8381071232141dc86908017002c084815b003e00441a482ed872608ee1c8858882b70034003836500ae2de40728059184e16a467d85a70062320c03683051c3611d4603410980160c74058809f09560fd42dd83f88067059420f81068017169c2e9800706ca0d8c006805718ea2dd4072800b095618cc5e6841f0c05002e003836306ca264c63a400780b600cc005823b000e31cc26785c118f9001e02d823b1902003402b805b04762ddc072803300b2309400580310b8231f406380070b4e172467f84751809001e11d8033001a015c02d8b7701ca002c2e08c7d018e001c2508c7f02ca0edc17684a70212314c17a815b0b11042602d8059184a012c0f982370211001e019823b00b60034005805716ee170463e80c700b23094025800718fe05941db85e318a60bc411b8d1d0212169a2f1c23b0066003402b805b16ee039400585c118fa031c0038c7f02ca0edc1768059184a02b404f82f502b6067409d85e3020e041420e8295131e007c008833d0d6a110a2f1c0330476016c00680310016015c5bb85c118fa031c0728059184a17542ec8cfb0b5a03ec67f841102163012176c05700b62ddc02c8c2500960a8c637823d052e1a1c30740078476016c005805716ee170463e8059184a11cc03080070e6e178c17682cb052e0a8c36742ed80b6314c0bd8c6f05ea1bfc37082ec8bc700cc02d823b0016170463e8473000e016450f8c248b8312ac4c945b1813e007c008808b067204ec2f144758216104407e414b8162027c008814b09510f9610a807a8537160c00f80110216135420c833b19ee141211dc1190015078e12c82ee830b32641b38ca282b702bc04f801f002226fc13a85230a420cea0abc0ad013e11bc33f40978bf60fd2005c00b00b6261a005c00d006600c402d805900ae030c0ab85c1047611d404a809702b2056c5bb8b69170e2dc41b384951a3a07cc5be8b8b0b4e16a42d685b10b0617e467d859b0bde17dc0c283e5082203ec00581e3053610f439b43e580ae016c02c8b69003e00440858339067a2d841c084c1033e0f9412c81ba88eb00cc006805b00b2015c3008c33170e319c68e81f3046e1a1423a460180660034061803100b6016402b8367092a06042f685ab0b9a017c321867d1a3a2da46158601186d19f602d805718ba31ac5b88601821603942f1c41101f50bc602d80591c76309211dc23b06390a7633e858884770a7424a803306ce08ec2e0800d018600c417880e502b233f224ac49309290bc602d8057003e00445be8b8b0b0637fc391429d8b82055c019800d00b6016402b8c7d18662e1c07285e305c60bc414e8d2c8bc7016c057809f04ee153c651423b8b82055c019800d00b6015c02a811d047618045c38ba70242039401885e28c0300cc1b38369087a110434f86a7084327142bc423b8d0600cc00680c3015a012c00d81350c020d9c34c823b06d2124c210815d076e355234cc05b00b230ac34c8c36847702b400d813500b608f411d86a11c220bc453b8c4a8d43016c6458c930d33273c32ec5830e45180600d868300b601646198601047a08ec6488e111891180602b805b170e016461980c3006202bc04f847519fe304c30082b504dd18061078225043a2b946958c4888eb056407280c30062012c2d385a90b5a174c3178cfb0bde180c07d8181083a1044249847500c2110a2e0c15700660034061809f00b6016402b80110276050c09e865d18662e1c5728ba702b2022410786011a36087c6098c4919fe067c11d85c08c03006c02b805b170e01646198c670d3234740f98d410b4e32443008e111bee312232ec00d027600cc1b3865d0286016c3508978939f007c0088461139b106419c46fb88c20eba350c09f0022022c0448523015a006c67081348d33016c00d8237047a08ec62d8e111881197609e813b00b6027c008842917461bec04545df84761972210c43908821a8421086a686d31254352431d80ae015408e4157863a056402b805b02ba2e240ab8b57093e015c02d80b1013e0fd472483f917160ace1598d5c863b00cc0068031016202b404f805b00360da41fa83f9070227344e789d308d611bc230839b026a10a4341869f0bbe0c744f885b70e3a2ba42ac8acb03e61a624f8c0c30062016c02b804b0b56017c68e89ed171615645b849ed8bae039432a81d30b31177e02d805715be2df45d185df0e39274e1c0805b1aba155c0188ae918d61c744e8cd311a39273e058809f1c9235d41fa49cd8162027c1fc83f500b6003402c89cd157e0e846ae8c36939b02c404f83f51c92050c2c48e4b08de1a8a4e5c14319f21c72321ca2900b62fc40f88bfc86d3272c1b485fb894a17ea1b4c033001a00c42f585b507a6016c6ce8643087a110434f86a70af219d4316836906421c744bc49cb8926)) (q (ReplayFast.packedGroup 6 0x30b401880e50b4e16a42e9862719f6180c2d88343068e0e041ca836b18710776061836306ca012c00481dd0452160c10f823b0e46318210fccff043d08ee01880e50b5233ec33385b08453030c1b28363006203940258c9f190e306402f819f0b4e16a411485d3072a180c653834300da165a0eec36306ca027c0ee829d193d00260ac80c301ca34740f982370b4e16ac2e985f90c060d2c1a3800883bb0564061836306ca0394025858303ba1c8c6308d1d03e608dc2d385ab0d0a344c2e983470c05077604f829c83a70d8c1b2803101ca016411d81d315c22b0457684750b06173c2d687231a3a2b320e9c36506c6039402c81d3187a057c61641d38286019c061803101ca012c0ee805f1aae0564061803101ca195430181d503a60d0c1a38d048477030c1b2803101ca016402582a3047630f401d8c188547030c1b2805915822ae467f85a70ba600cc6c68aeb0b222b6a11dc58301860d9401880e5028608ec151805f0b4e16a42e98cfb0c0603ec20e82a98822110a151c72317e508ee2c180c306ca00c4072804b0076077468e821f8e462ffa0eec143006203942e5403b80ce00ea04ac36306ca00c4072805b00b2012c50c8bbf17d6025455780670176057c5db803b833e00ec67f83431bf1057e05d8031003e004400e84d508ea0cec0e685cd0702083c2db834c812b027c04a829d176d025602c8bbf006207c40cf8667045100ee0cf81f100ce02ec67f85a70ba617e470d8107068a02540f24003801a001c000800f06ca0d8c018811901ca016c02c804b003e00440018a19177e2fac20c81d102160ce45578bb70722019c05d8cff033e16945f44003800e0d9400680e5000610640e8803b0066180c03083988077007c00883390702030c01880590baa17642da85ad0e3a017c5608aed03e2042c55c4003800e0d941b18001001a02b400d8c9f0b06000c237846108d604d42218ba5083a1baa001c001000e0d8c1b28c9f0b06016461681590186003401880e50162012c00f800308c611b41bc84431936107403683b9060a180c02785d50bba165c31581dd069d000e000800706c60d9464f858300b230b40ac80c3001a027c025801101162b8403381430d4a1a9c2bf86770c8e125c1de841f0342000c6468a8318c1003e1b28363023202b400d800f08ba1194234849d026a2f7464e8ba5083e1baa007c441087a124c1b183650232003c15a803b02be1c8c64f415f86ca02bc04f8059003e004419c83810e4630f45f5815f0276050c5768ddb0112349c653821f190e306403683b90bbe31320afc159018600c405783bb0302321c2f58d270b6a1c74576403b8062027c02c801f00222f246368c61183e030c0ac833d021613045ff81f119fe067c1dd85a90276050c2cd8acd0cf606ea007c43d06ca0d8c007825300b207cc61e8bf3021630b2007c43d06ca0d8c0078635193d003e062803100be16a467d85a7087210f41b283630232039402c804b001e11d434286b1185a2f741a382371949003e062803100be169c2fc85d301ca016431a836506c630b45ee8c0f046e180c0cf834b03c9002e177849b0c8e188a000c007001a015c02a8011003a002c4f080e502be296c1b083b50d3a29540078165083e0acc5228001006e00ec4d889d714390006178800100aa002c006805713c203940af8a5b000e0ed41b08a55001e059420f82b3148a0aa42ea8cfb063a1a7402c8a2d00960a8c519810b143a067c2cb830504762962151c05500ae27840728059145a02b404f841101f604ec21e819d05ea10d41518a53052e1b32178c0550016057c52d800706c2295434e801f00220d22000c2a90baa33ec0058055000e057c52d836114aa003402b89e101ca019c000871f13620e042d842b380aa015c4f08059145a007c0088237019a013c2b6871f07020ce2007c31d00160154003815f14b6016402b8a5d0942003c15986cf0b220a8a159c05514ba015c4f08059145a0a5c2c88a528553002c02a8007001a015c4f080e500b228b46c68a530066164452e415f8162027c18e84ab07ea01540058a5f063a12ac058809f07f20aa44d8863f02bd0aa61d080b10951057e0038055001629641dc806d070200341788a550606297c02b89e100b228b4058809f009604141c98a090c5212ac1fc82a90ab20acc52289f5017e057c2df42f180aa002c058809f06fe0e6c17883f91aba297a1c9c63106d5041601b806701ca056438e80bd0b6e16cc2eb85990c5e076c082437f8162027c1fa82f189560c720a5c39d0162027c1cf83f500bb11942c4400b800e02c404f805b06ca002c05d80c300ba133c6448ad917a60e7c25583f480bb002c06180c50176001c1b2805d18aa2b1c0a58bc480bb002c06180bb000e0d8c058809f00ba15641fb83f905e20e7c1bf42f189562a9a02ec00b0176001c1b2805b07c22b5c0e8805d0aaa162202ec05b000e0d941f0800b01762b5c061805d144908a604f801f00220cec04685b10982083c2e885f30375074600f8011074a273202ec0af013e004413b8273031e08a41fe808a8017001c1b2800d00b60164008801d001601741f08c27191233fc68e8c0718aa042c26a84191ae6073202ec00d0016001c1b180b1015e027c02d805900ba133c6118cff1a3a300c6288d390ab2089c084c68b07f1017600680310016) (q (ReplayFast.packedGroup 6 0x27c02582371a26183c08489ed0b32077c20f8a69093e0fe429686b8812f016402a804b142228d45258a6502b2032411b82e514fa057c0c1849313250076003800300d601a4019800102320034072805900aa012c00e8097142228d45368a4b02b20c0c01e80c9046e00ec2f085b50b2e270c0cf8a411442068c6f589fb027a04820d1c20f0442367c4da410982b203240274097800e0004001806b0066046400680b1013e015404b810907ea39241d8846f08c2075c62286a2821301a408c8055094a127c21e8441021205640b28a14821316240578055003a04241c08d930a2a08240d18a170e5628520d1c05900aa068c2fa8a3a83470c141dc8055009604142e389b9083e11da084c0b1013e01541fb87151aba29ca07cc165083e032411b804e80d301a404bcd810162027c04b406980d201b40338055135226d42258a4f137501ae003800302120154019865f046e000408c89bd0192056400680e50096068c2a181d314de0c0c01e80f900d6057c01d817f1386165c09d81431486067c39289c7144501ae02a801d00d61a245218d5105fd03e60848237019202bc02a801d05ca299c07c806b0de2290c293820c81f30154537803d0606056408480e5009600ec67d89c3148608ec07c403b8baa00ec2df41d3800e000c08480550066197c11b8001023226f40648159001a039404f804b003600441b083b5092a074c17182e514c20a540c0813b027a27dc7088a3f00d6050c2cf87250702022a0e9c2370192056402a804b003a060c2f685f102be175c2ce806b00d2363412f8a3f13ee29841078dea8347001c001810900aa00cc32f8237000204644de80c902b20034072804b0346074c24a818302be0ad434441d3821208dc08c89bd019203940e98d8d052e176c30b82d083a70154537803d060604644de810914ce0ad40ac80e500aa012c344815f02fe08ec0ee8a43138616fa0d1c055000600cc003865f000204644de82e503460ed41de81d314cd068e02a80030066001c32f8001023226f417282e3043e1c94084823701920564006809f0096006c008822906c212545308295030204ec09e808913ee083c7088a3f034607f430385c4852b05640728055009617b40af85d700d601a432a8a3f13ee0a546f64229823226f41728109046e03244b2858302b2039402a804b14de299c181803d0452057c2df89c3148608ec0c08493001d08ee02a801b027604f470889fc84531a5c12d8684801f0394027862f083a1724007421f800e000c08480550066197c11b8001023226f40648159001a03940258067006e050c0af818102fe12541728a6f14ce0c0c0ee862f020a172419080fa83bb01541de81d38b2229fa0afc5ed0bd2175c317803b868e041a019c00300020464003800d00aa00ec4de896502b2160c35f815f00661c6437b820f05c608943928037028602f46b4415f800600ec2a789648213016402a8729146100ee2a8803a812b155c01dc0b1013e0fdc1fc8033094a331a019c0af013e09ca004c0b1013e0252001c0010232001c00680b1013e00441b18003001200ec0a58be100662f1c69e8559021100ce02c814b17760394058809f1a3a169c2e9803317be127c1fa83f90742357201dc0090006001c1b1800d0062000408c80e500b200ec5e08bbb1546057c0ab80bb17560e040ad8bb903ea298a01dc0090006001c1b18001023202c404f803b0d5e2f8404ac5830ab21afc084403b8012000c0008119000e003404a803b01760314552403b82ae0e241c0811901ca02c404f803b1a3a169c2e9803303a607745588543093e0fe20abc0b1013e007c008815683a734742d485b50062074c03f403b806203940258aa5179600ec0af8bae83bb00c40728d1d03e608dc2d385a90b5e33ec2ce825d03a62acc556847500da0c1470d8aa083a7083c0728d1d0b4e174c6c685a919f616d4018804b0036007401d807d042604ec0a081d308ea2e6c5ec8deb1785074e5d98bad1c222e4204ac009000e0d8c0068001023203945e38d1d0b4e174c0198d8d17be16445ea40098006001c1b1800d01ca02c404f804b0186056404a84a507ea0fe41c0839b07420e2c0e980090aa22b2462f81430772260204ac003000e0d8c00680010096025400489e702b2030c01880e5015e007c0088493093e10f410f81dd06720e041f5896d045200cc6c68aef15ba366c5674229818602bc04f85d70bb217b42d6818319fe0b8c13b8ad102162ad20eec15901ca07742eb85ed0302060c0a182e315c6343c564421f8926056406180af013e00440a581dd0bae17642f685ad0302060c67f813b05c6022c04483eb04ee356c5fd41dd806636344e48ca0812b05640618003000e0d8c006803101ca016404a849f087a11040ee821f0066052c617421f8926030c04f80590022175c2f681810276022c04483eb07460e7c6188d5b0ded077624f849302b20034072800700b2077455e8c2f0286340c01941dd892605640068059003e004419c838112da25ca04ac0310162027c02c83f5070202540e983890d2a2b0c61d871d07720c142d9862706d5074e02c899318610256058809f07f20fd402c839f1aba30c2007c2a901f5000e003836506c6003401880010232027c02c800f0006025406181d303ba30f46168583043e017c391829d17e5087e1b2836300b2) (ReplayFast.packedGroup 6 0x1b44d3814300d60fd402789eb06720da420c815480d70034001805700aa01b44d38143006e05ec00e80070162027c1c0871d0b66189c03e836913d60fe4035839b071627944f4830307720daa035c05500ae01aa03ec46f02a901b602a800300ae0074000800700da013c4f581d10c9212542c1872313be199c324805500ae01644ee801f00220cec26a89db03de1aca036c05500ae02c404f83f907ea0e84035cd5d13dd01760a183e4803b000c003800d003a01741b18031094a127c255849300ae02c404f85890bf60e745ad8b83170a2a54061815d0aa6350c4b6405d803a000c00080070d160e7404d401d80060004003804f00d619242c1801d000e000c02e804e80d7001c001804f00ae0004006803106ca2e3c2c1805700b22dac232801f00220a6c5b181f1033e1c8c5b980c5046e16244df84d1067613ec1c083a709c22a5c0f285fd0cb5013e02b868f06c60d945c0403b88d6106a019c51f196900764df84d10a09003e2c18504800700340728001000e016402a801f00220464001801d00d6003c01d806700ee00dc060804f0066161c2328419139e0ce408581d7070211bc622836900fa280c5088a0100d316cc1828e1a8067003400380010232000c035801d001e00ec027807700ce0f4c32e8069087a10d40488033012501a600f8011067228cc1d7404f80b201540258e43147629f41c180688077001c006800100060074035800f076a0f4c08c805900aa00ec0748a03146a26b451d849500da07442c1804f0e4628aa027c05500b20464501815901ca006c04a8107009e175c11c82350bda28bc0c0813b027a38444f9409583a2015402c81191406107c51c809504721644517409582b2039404f804b0022057c0c0813b0e8d00ee00e803b087a28cc02e403b800e00340008003003a01ac00783b502320394025803b083a10d421d809502b2032c24a81070d261cdc2eb81a1009e17b411b8de3030502565198055135607442c4403b8076024e0008119000601544b34091803e00441c083d907b60cec393873509e60d2c399403b801a001c0008003003a01ac00784950e4e0d2c20f873300c2110c01d83db0a5a1cd201dc007001a0004001801d00d6003c24a80610e6e15e433c86250e661a4c0658159076a0f4c18d80e500961c5c66d87310122024c2cf815f0076060c65c825b03c1024e02a823712d1024600680070002000c00e806b001e125434980e50096094c01d856f0dda34dc36781d50d6500ee0658159076a057c3078183052e0b9a007c11900aa007c008800f067a0cec20c843d0076024433389b681230464007801f00220cf421e803b01220cec1c080e500aa012c0a589b5012e26aa048c05900aa28dc0a589ac8077004400f833b07020cf420880e500b2015401b803b0e36280a01dc0770022007c19d83810162027c02a804b00d2284c50883f907720c140488095140e384c01d816502c6024c50a409580aa056c50b4091846e1544503400f8232039402c80550096007c008809100ce00dc04a8a7b146e284c1dc830502b2050c05e806907020ce4208843d087e03ec00785c90ba616540ed8654812b024408c815707020e6c04a803701ca016402a80991396280a04cc07700aa012c0348a071422384c11b83b9060a00ec0b28a15093e264c50b403b809601a401b807700ce039402a801b0c1e00ec14b85b51386282c03e8a05027638446224069806e019c0728159017a01a438e40918232039402c8055009602440a58157136a26ac4d68381012f01b41dc830502b2025c4d780c9046e0e4c01d409782ae0e6c04a40918232015450989b703a20244526865d150102460e8805514f60ee40368059146e039411b8109083a107c048843d0c6902460e8809f00220184221832f0d760232035c011003a007c035833b01620dec28981bc80d70bb400e40698b6e16d42eb803b020e02641a18104807b113c09a403382b2000c00680e5000e016402a804b006e050c05e89c112da16d424a803b146e08dc526401d8006000408c800d01ca001c058809f00b20154025803300d601a400e812102b203e41fa8381071e00f45188a49136608dc0648143138216d401d403d8162027c1fa838f07020564072805500960c0c01e80970132024401d85b50e3a264c4dd40978162027c1fa838f00aa05fc04b89ba82ff02c404f83f50702016402a804b020a264c51d40f9823201a409080e50926127c21e817f060600f407c87150d1503e60ac805507020e3c07c8091077a25b44dc40f980b2015402580f9145604144d740f982b2039402c8055019225b44d680f9137105fe0ac805900aa28c45248a71046e032420f83bd009d048602a8a17012f0e34058809f0d160fd431f83f8803b001c001806b00d200cc0008119001a039402c80550096007404b83b9060a04845188a0d1492298411b81590192315a090c0e500b20154025803d0242280c5038a0b046e058c6c682970c1e17547098cfb0b2e270c0cf8a0502fe2802090c03d01ca016402a804b02b204845238a2b1b1a0a5c11e85d50c1e33ec2cb89c3017a067c51e89af143605fe6a489c68243056401e80e5016202b404f805900aa012c0648121147628bc2c182e5047204240af841d083e060c0bf8a390926050c1fa8443092226b41d08dd2824303240ac80e50162))))) (q (q (q (ReplayFast.packedGroup 6 0x1384178845889c3118c249845506f604ac66644df824e115226bc12901e604440a743f587ea156a268c4c50519133e18384c483df07bc50e873917dd131613f82810059127619684ba808f011c66241ef83de12721fac3c507e9107e60e841f16c913061ec849a89771adc148827f005907be0fa81ef145912e60938187029d12ae52f8c5903e630a2254c15502a6061c30a4233838e08ca251c2b90525127660d87391489125e27a856b09e10ee623683b8892b11bc6c9449388c6114a23bc40d08a911d62c6856681f3370407c840b06f5119600086c488a304b422c43f1860e0d6a1f4c3e907e23812227c2d30585113618d800287cb0c9c1f2444b88f6370220ec4690b110ff615b82fc87f70b7c09282c487db064436f43e5864a23fa1f1c3ed07ce02e21f0c2550fd9008e13e8022878f0994180404f8972013a1b4c12d05890a56194841a84bf012419d80f180560732011c023052203c412f829119a604b4236882d11da1fbc2be8255052903c607882d3034e0b0a12fcce90522334c0968950846f101c25c82368047097c011836912950efe12c8de2877b35b442e43bb8af60ebe0db8dce852b19c414a425f84be0e9e13e8ce484bf0da4674825f1ada0e9a12fc36919d2097c1d3c3a7075e25421dcc11902a90ebe21083271259097e1b48ce908de2544476827d052206dc416857d0ce2097c4a743a786d224f20efc56b03bd0e460ae839109210e86042807c873b3874129434386860b9a1c9c1d909c50e461e8815c871b0b741258db2871311b40968e2687070614264437f849e1bca011c02306d304b413e837e8047345c01143438b42188214bc0b507e903c61698db304960822011c0f1127a0da4078872f004625442bc82970cdd008e2b4802282ef0954656402389f209f40bb812900460d0a0bbc51902ed0da61b4894886ff334c148436984fa0da41698db3049608240d3829086d30da44a7892d11da0f743f7836b84b615221b4cce912a10d5e0fd8db2869f101c0e8434d84b2095c3e2434987ba095c2a44347823e02521a2c1cb05210d0e28c830b0522159c2598cbe8673191c334431584b2151a187c119029d0c1631c86608607096412b87c685e30f241bd417785920b14124817685db0c8420942eb829e054c068808c82ef05dc104801700560ce214bc63d082624b4190890882431214090421784ae085a11ec25505cd040631b811c818b01bc03a809d01560402011c0710046094a002c23d052e031400240f181e211b413e829109ae1622078c46d160609f4146841b1c6e0a44200840307fe070c0e58cd3005a3334078809f02320fe40aa8cdb01190b960528490850b0a14143802c85a302dc0528272856719e42bc41c983920ec211fc23f04110aa61618105820a159a151c2d30b250a7e14284b50acd0a761ee83d912410a6e1e78356852b182c30f82e705de0b2c0bd82c302aa07ec03b821884bf0964305861f195e086c0fd807705860554165817b05d501762b7805c84a70b241628249041108ee28d8d70846f15d42b3423588be0ffc024841a82ef05dc1044229864e0c9447e4177896a05da10fc049067907f61938dd483cb137c26d83331b790786228856683bf13dc2c241dd808a023a074c46301d1076e022808a83af1034098845483ab0b6c2b9859283a70c3c1e3837a8197032c2c940f1862a03c4666816083a315c42b341c982c20efc1d941bd87f612620ddc46b0662106a0d7c0010e25068e00086fc834334cc2bc419f88de19bc33b863d0c8e36da0c2c6410cad03ae0b780eb0269060e06f83f88303038413b417f805a0a1c204856682ef069c26e4165864a104a0b1c333039213720afc17d028905762b4859282b705f447c4159809216f20abc1771b1502461e98090829700dc6cf40f988c603e204dc1af013500f60b9803c8243118c6df410b82da128a084c0bb0699041e0b9844c820b142466f40fb86fa0dec1ff8309083503e6096845681d304b422a8565059103661ee84968197157c16140c9832e1b7a060c1b90989026e14f81ea813306940f540978962144c26d409584fa0b12049c3cb0496142c2a0409186ca0612036c0d904ed00be19383250f9900765718a73005e0072035c0cf1b3101a60d381cc80cf0ffc22a405d8ace0c34027c4bb0059012e2758740803b02ec700805e801b0ae42c2400988d2105a003c031018a017a001c6e90af1000602b805500060004003801d0012003408c89d8801b015c058809f003e00441b2800d07ea013c1a48b8e801b0d8c1b2804b00ae003402b811907362d6a025c0570162027c02583f9023235745af404b86ca015c006c11916b9002600e805700060004003800d00b201ac018836306ca01741c0806d0012279c5b58b8f152e160c391871d13a22dca004c38100ae0164025858708c2075c034839b07162d9c5c28a9516aa2dfc004806707720f8c5b7406988d60e0402c8057009e2dac5c78a9716b20e4408580670e3a039c5c6806916c501b602e806d03a20e84027406d86c6015c058809f00da0fe40a58d5d170901b6333804e80bb030c1b2803100ae02c404f8059003e00441fa804f16d62e3c19c833b0b06106426084d50e462d8c5b981f1033e33fc2d485b50b3601740dd8d47152d01ae0bd801d0006001c00680b1013e015c02a801f0022) (ReplayFast.packedGroup 6 0x1e10785d714b600c42e685cf0b6e16b402f8bd1000e2b5c05d807b027605040b48ba0800f083c2eb8a5b044a315434f800680bf173c2d685cd0b6e083c2eb8a5b0062030c05e805f15ae089434f8c548baf18dc06b8ad717a202f40a180370bae16da34fc1f3191213b4613469781c20fe2341c503012d186e30d82e881af035c68646018006232a22cc0bb1ac1056e4ad815b0f4110ae364842b1b2a3792106c55f0aca0832076c0ed0c5104de341845881df03bc09b40df81be1a5a270cd7b0d3d0dbe1b78600804f009c270455181c2154235ac52319c11ace1108cea852b11ac14a45d184d21742358c45f1b6905be2898d78827305bc09c44a780aa129a270c01509c1150e23085428973118c25c4635844a18d2357c74518f9132669184c88d4f0c9c00146a58ca61b0a005c17d00151a8e2358cc6830b2be40c28e328b6b118c2da46a18a3a361a34fccbd00451a765f5858317a11a6670185788d2f0f1431c4695830a130a349c1d9186d15461e285508bd714e405c848b0bd5121e24384de85630ac46c2469187a61292347c51f1ae11a2e01f811c8d0b1a142c9461b8c360a622f2c5130bc91a2624284051b851a1e32783928beb16ac2fa85b089db13b4127468585fa16bc17d44cf80b6133a341c133026e05cc229402f805e1f743e7802f06421f4a017c02f0f9d19fe2b785928cfb19cc2c94153808a054a33dc16b033a028c17046719b72071c32a4669838e161c24e8dd7052118fe206840b197d081e015824b040d12fe25f863e8ccf009c00a81cc8cc30f742a240cf819e162232fc51b196914ae0e58dce83ef15e412d81f68a5314ac29443438686151a32ec1c51b9d196e0b986148caf09a417d46558a421372324c129059208840a64643802a0baa320c02d097e081431f4235846a373a31fc3731af918be0e2829082cf0edc0b3862e8c730944707463581a601140468cbb1a35167e0b8859e8c67028c0f3462b8c560fda2f2c4b109b90c1e06f854d078a1792025c30700950f0e1e1849f092111560b0837b08c21152318c58d0a12159a2a8c55107f108360da820c8c5732dc1fc4063818e018a314c175021d13a61868df489cf13a427345dd8bba2a2226fc46309bd0cfe024833e825f04bc04a4627859205c416145db95a2176c4dd4623965a27540f98b208c4303bc099461786ca0d84539460f80de01c46fe460b87ba126a1d8c51f08d60cbc1d8460580de01cc302460780de01cc71045e18a3e0312214c4290bc1180e03980711aa5079628f81e48297147c26c403588d60cbc01a814a8c0300a42058da30ba6114a2fec07300ea35920e0c4b50382052a084cd31021117ee71880208bf3066c22145f7840608140e642c18582041c15442d385a60bea00bc0171ab116be1e885ae8beb15c4247859283e307c44f18a2683e317d40f981f1180117d65fa81f5184117ce3d2825b104d033e22e8469026900fe01f80ce8bbf01146ee41e183c20b2201ec51704060b1c161856301de00f428745dd8be617742ef45f38286177a2f8c54107a2164a2f7c24b041917b61e0835c8bd716ac2c945e98bd2050409e8aa88bd32a6c0a18b948bc3178454645e395f604fc58245e1960e04fc57e45df954e04f454c45dd82822e4a2edc1f3158517660da82068baf173407f43c987921be22eac0a1016a0fda123c015048d174e0b98132848f00a419d41ad835a091c0f345d18a3a08b22e5c3731b45172622e847b08a9093e12781ec85e3158422a8459062e0bc22e3c37708a50ab61568cf08b8b01242aa416982d204ca031c04d00c506c60d881ea80cf117c03345c18abe15740968dad1b8116fe00087048a17142c1bd45b5882e008a2d4c363193d022e231808a8b4700043844497895e016c02c8496892b021c24a445188c611420b1c52302c5052e28f8dc8817b02f40a5447988ba11e223bc46308ed0eb610e8d6e87570eb42c383aa894f0104677426184ce098405c44a588ba16a2233c2cb1a410fae128815c85af0b5c1f543e786d61eb216bc2b510b20fac220887508ce10f442f82d7094e0f9c2da885c8943168c17642d789421b6436a84a505b20b5c2bc83e30cde217431e82ec894f128436c86d5094e16ac2dec0e10601129e6cb82f8894b15bc2c982f90a7e120c6a243eb888221d4427846707a6129421e885f10b215e433786750c7a1684176885d07d621cc2a58cc71005119e253843d10be21646dd84a10c7a119c256847b10c9119e2338413064221722dac3210841128625084a7888221d2250c4a70942164c0cd82cb109e05ec0ca44a78336213c253856910ea16d44398417100605ec2bc86790c4a16ee69787ac8b6b15a443a819b109e129c0bd85790cde19e4329862503c6200c2c485210a4621b442e86c310b116c62978d248b5f091470645ab85b20b5c05c45a988f612b22d3c17d09310ec6037807507611666142802d025210242cc40cf819e02322d2c4b3065a136226bc28509ad127619a849c89af11b465884d70059167e0b5814c8b37101c18c4599821a03ca2cbc1cb09a111e623c8de48b2b0cb4200841a8aeb30fc5628bf68aab01d42aa4477825611da137c0b704dd0a5e05082968adb02cc680426f814a09ba2acc1710c291556184802c8aa70fac6ee454386de0ea2279ca2514111386231840d0256)) (q (ReplayFast.packedGroup 6 0x138c0e7806303a210bc155805a80c7018c00d40779212149c4858533120e007c46d801b0586018e141805a80a72424293890b02ba014c486406180ae1104486405b90aa1f4412d83050725015e48480530a4e242a029c01f11b61a6412d87d0803f0e9c00dc89100ae224c029817b003e006c44e401f8002016c00f88791122015c449847b00a605ec25288990dce15a41f585830b7a17aa02dc01f10f2016c726889c80b7014c0bd889100ae224c00dc4a507a622642bc86750b42149c00d40579132149c44c889100ae016628a8ce080af226c445805700b20574239807701b1016644e857909de198202bc01f10f20b5441e888b1136226429988970cc2198c34387b080a7007c43c88991122014c44e805700b2057416c805b1126018c1f980df00c20bcc4cd407786721982031c46106e614546e1845719761034099406187e6037c4c4405b80a6110444e40598002015c448801f10f22264029889d0ad214e4373847b0916224c02c869700c2030c29d89890172037c069805a80c300042d582f501a6262406f805b86e6145437d405980022244245801f10f2226429c86e70a76164405c8199003e0bfc43c40578a4e2262029c5790cea191400f88791132014c368883d0a66225c1c987b080a72244239847b037a224a00fc8991122007c44e805308c6015c2c48de10a2e226c40486e103c5015e3d8817b1122014c231815500ee007c44e8899056618342c485130a2e2254355880880a7007c44e889911220164449805702f612941e987b106d6014a02cc76302fa015e3d8801f113a22640d0825b00a7149c44d401f857233c400082b90882224c21f888d003e1d8c0be898512fa03dc088897f022e25ac21d888f0ad20b8c44c86e70dca20f433d810302ba030c29389990216265444d82cd1336096c1eb8062803f104417188991122339c23186dd0aca37842c4801f0a2a144c44582bd01be0cdc44a8327133d007e2b484df0cf9006e2a2889a802300040748dc10402102a000c1af088200040d78053056e015c145855f0b0a01842398565013e007c00886ad04961c1c6bb801b0d6a02c41098589011608c202bc053035e0adc0d7843b0b7e06bc22086db00ae00040d7870f0a4e14cc1fc4057835e0e14030809f00b6016402b8497038e13e46bb80010d961ab4388870d0d8a076412b841e863b0ad472041af835e0dec029819b076a0c721bdc44f073216fc2d18053056a0c740bd81bd08e60dec146444f800e014a057c0af0521106614885650e590ed615a805286f7016c02b8a6a816302c400f85170a460dea157c36317c50a8e192869502c902b613e844e8037014c056801b08b6124c1518132834711c42c440c78e76050c2ed40af8aca106a02ac4fd03e1014e20c82af0832000402982b90e25014e02980010a4e1c3a029c0010e221b2c2bb81a3015e027c02d805900aa119438586ad0a0a09dc12d81f118d630845288549036e0ed40ec80c700a632e2232c0010e2200042be86750b4211946e786e288cb068c0e3831508c9151e08c8de889e3148420e448984fa0da2223ce390e5910660008ce30dc50fe605880af013e007c008870b087e110419e870307f20614383870119b215021bfc5f71b65092e02c805503dd019e2448066849316ac342409181222a042d48ca2817b019405e811c841b158c2af856506fe13c20ffc0491b1104de287824b0bb100ee124820c800f10f46728565000e106c22f803b0e5a0ad46718dcd026e072c223808f0ece227c405807912ed04de6728565000e106c22f803b087e37340db82b519c622f444888b50b6e227a048c0910c2e29e206fc0df11160f7444d40df87b20f7c45340078b5e0ad46718cf103fe339421f8dcd050215942a38049026e106400f8295000e227445483d913360fcc18f80df0cad001e15a8ce31b9a04dc0e3831b036e001c65c8894800f16bc15a8ce31b9a151c6788ce50aca0a040ff8049026e106414a81c7063606dc20885790cee191c65c88a307b21304003817b063e0fca09bcdcd00920ad46718cf103fe339414085470b9e04dc20cc02d0002175a09bcdcd009233941408565056a338c14a8309065a173445a8419026d175e371802c8b9f37342a380491a7d173615a8cf108da10d4175818f02aa37cc34545af8a8e16bc18d8dcd036e0ad46718ce50502168c67881ff009200b419688bf087e32e446345b7864632e22d7c2b519c6168c6e68ce50aca33c40ff88930b5e16b422f88b28b5f06ec0e581c50092011445088bf101a1cb4191876900f22b4a2a3c27f19c912d628f832f08d61a32182c3050a8d069625a81a509b50506293802281df03bc6c2413d827a050409f8b08827b25c409e8aae81df01040d286dd01dd16b6658841a854b09ec15245738ace102e206840a8a170644234814e8817102c01640e5817e00dc072449f8ffe1ea412c87ca816f060405b8696857b127c1f942138796142a079c131081a03ca09cc171057a188207fc0a1016a0fe207ec2fb0602066431c40ef8c66330a073c037017e084c072c0e702823442061c5af0b2502f60b582f504860b8413d8573054d00c6018814c817705340aa84630ab101ee0c7830080bf188407780ad08c20dbc26240318e8604e2003cb33041e175c52d8031000e03fc07e813b01ca039c5bc8d951741) (ReplayFast.packedGroup 6 0x9340d68db286df117420b41ff852607fc22342f3891e0bca189cdcf11490aae35b82ab0caa158c3174213879e0c4a0ddc5650375074e15081d28207084c08141db8abe076a081ce2d02050aee230836e804f00a401342a189660dea01dc2bb007503b615080ec852b100414a4287850e1922162ce1f05890aae70f82aa846308c414942139c5a084a0edc56503b617221e3c53d04910aa62c882a8837706ec114422b8ade36cc04a82c10cfd06be16f82dd035d033e09280838456033a008c4631c8a372c0bd8083093211cc00842798ade0b62081c4190e5a072c0814225844a09e21abc2cb06ae08621dac17d0c150ca628e83290ba10ebe10e8db283ab14bc14e80a1032607521d1c74f00f21f7a18ac315090a19f21ccc17d1a5d08b6194822c8207070c08141db88f604e42c9412781aa076a07dc0fb024e11ec33e438d8a3e33821c4c409020d0e160cc81d486f70cac0a543699aca14e41bc4343808a055219cc47f095908ce2908232852f0a5c67a432983b608ba193c0a5016a0672015c02b0032073218ac405090d0c1629f853d01710bfe29a853701710bd6248867c809f15bc0278566815f106c0578403080207140df802c80c7121403142f3891a02e207dc5590c2a120c2c9406788da04b41c480671c4603ea178c08709510b8e33e859f0b25062614481fe80c3029c05980b502e205ac03081890746389216dc1350cce373a14ec52f0539000600085ac8493000412442d9800215ca16ac001081503f600080fc8187000406142c780021a12162c0010cd10af6000863e85570004338418980020622027c001009d0a7e0008528853b00042fa4299800213a2145c0010b890a160008db882ff00040bf426180020982141c00109a109d600085b084cb00042cc42638002135a125c0010aa908c6000859684530004262421380021272100c00107c507b600083e883cb000425d41d580020f1a02ec00100b9074e00081e4839f000436041af800238120b9c00104c504ce0008da4821b0004665410b80020992083c001197d02e600080b8805b00040164103800232c207cc17d03c503ce25e834e81d3078c2a5817b0d21027e0e9845a80c715c42154061800202d42ea818880af14cc27f405382ea19f201ec08f0c9a01142f2401f850e0434079401b8036014c0308569007a015c00f815d08f616d46d980950892105c160401f803600f4031891105b62164165805300ae14bc00f88df0b2214b448e809f0f0205f430d81d90fa9027e6b680f880c71104030405780c2014c00d805700c6057413e8489012a041c273863a80c700f403080570ad2006c1c685f0807b149c03180610ad2014c00d827d00ae0da416282c3007a0b02031c06100ae0572030c063013e0184296891c80c3027c031892300c2240400f88df00a603a4239847b1222040c48b8da71606192c23185a70f01040e0018229037a35b408540e980c6248c00f88df0036075442c857d0cea17fc074891704fa373c6e881b7103a05dc3ea40e98776006a04fc06100a603a404f847b088503a6029806301d2040c257801b080a09f40e8409f820615bc04f410b82fa1e02081c0631246007c46f8053003615e433b8647020611cc23d89110b4e12643c0817b1c89040e031805301d2006c08184050ae209f46e880570551040e03080570886014c00d845d0b2615742af845301260b0a074c92300360eec48b40d98a061af2058c90307ca246a031c06300c2014c0588485088502c6293806100c6110c2b8809f80ae164a045c0010816171c016406380a6117400d8de10b12015c2838db280c3014c1ff845f08360c6c714801b00c2018c05880d9013e000c045409f80020cec2e581310c81022e02983ff08be106c03085330116018c21e843f0652149c04f40d980a6117c0308e23087e207c058806300c2014c1ff845f0836006c1078dcf039a01a425f80168163014c11a801a813f23ec1f984fb12320f744d1408b80a60ffc21e8063121e10fc489845f089a106a031c01b00a6000471483ff08be106c19a8595050a338c6e7811501e632fa030c05307fe10f421f845f0836007c00d88df124624442be86770116191c030832f0b8223f43c0817d09362c0c14e406188be38a41ff801b00c2018a045c91700a60ffc22f841b0636006c3378653075e131a031c00107fe117c20d8e29096a165419a829f050a00b42b3813105e10186000866f0ca6106c18d801b0986245c2ca833509960a142b3405b8002353202bc01f00c2015c02d88e080af007c030801b05b6213402b82cb0f8615e433686110532076429988dc80c3015c29980010b1a01842bb80570036180c13e82dd05b6014c0f6850300c612c404b81c3039615ca031c01b04fa348c03140779ac61af2031c5770a0615ec4c887d310ae076448a406180ae006c16d82cb00b6216c49287d704b60b9c30f861305320764299891e80b70ae4671801a80af248400f88df05961f5412d834280a7007c46d8909003614cc29389071216015c486805305b6016a029c0531212149c4858533120e14ec0308905003e236c00d808b00ee02840b68173013e080c031881b04ea0fec12c898302fa1dfa04fc2c70035022e484801b0a1236ca03bc0610722014c2c589090a4e242c2998907003e236c00d80770406206c18a86630c9e))) (q (q (ReplayFast.packedGroup 6 0x44430885910d20ef42bc86750c5a2194354852d063632a4437405182fa057c1738146807316541f1403790822114353883e802300dc01c8033002101360ec898c8023014401c80370022019c03f8579017e19e431286750b42013446a80e9117101362bc86750b4219e431280bf009a10f4337863d0c1209c406784150826006c190852b0fbe023c6978255028625d2067c9270fce251c03c8257042102fe41c87a70107096c34c407f807210f42bc86750c8a19bc31e852d0872006c03f82ed0fbe24ac1eb893680ff1f9c49d83d71289019e2bc866f0c7a00e40c88469087a053c00d806705da2294722892c80a300e401b8033007210f447388e30af2128446f404d8f2203a43cf4039802200e401b804d00a2020c2bc86790c4a19d42ff866f0c1201fc41887f3047a0b2c6d981fb1b9e06dc0bb8caf12aa14b44ac407f84fa1a3c2bc86790c4a0e040678dcf19a6047c07a81c3039606dc13e86030af219e431286750bfe01fc0be81e31a5e1fec05f87ee81eb15e433c86250cee191c33785e70d8e1d6c0be815f0b4e36a41778195093603dc1fd40cf8f1220941cc87e680a300dc026801111de014440b40bf8a3e11840f240518f9223b42308b0311ea095c2a483df11bd01360088039009a0144041c5790cf21894407876d118605f469787bc80a300dc02685790cf218943378609002200e402880830f2a1fcc497823d04aa01e41ab408384fa180c2bc86790c4a19d42ff866f0bce14ac6e781b70386334c03f811f010501462bc86770c8e0142041c17d1b5234bc1d1407f8e9e1e440bb82790f350146418875b019e208a026c88500721de4008881711c601e401b85790cde23b431e804d11ce0bb446f404d9b9e08d4354808f065a05644bd40398022008c01b804d0af219d42ff8039079e11bc3de85e104e210040db81cb0386203c0bb8255119e265445c828904f100e62bc86750b42008c45c880f118622942318b0300722352026c0110046221201cc3dd0a9500de0088125007200dc46488350af219e431286750b42252c026865f01d2257a026c94b08ba162441a85790cea17fc292852d1b9e25740db81770fed00de0088036807304942bc86790c4a004401c80370f2e20d44a9817d1a5e1fda01bc3bb006d00e600880231192004401180378af219bc3f2880f03721ef2008c08302c6020c2918cb5010600441078125006e01343b688c30af219e431286770c8e19bc31e85e702fa36ac1778195059e0b3445786f5093606f40668167076e16cc2e18d0702fa126c2108415007203d4091404d88d6006c3b688c30af219dc323817d09360f7c20b88d4806f04940418011044615e433780370626254a01bc5790cf2189433785e702fa36ac177819505960b3404a811f028a36a401b8dcf036e013412d83130fed01361c0820f017e01fc2dc859d0b6615e433b86470cea17fc12e849b037a059c028804d03f1088e1dd8796824b22141dd88f08107004404182ab024a0fa414388ae824b15e43378125010600442bc866f055619e43128653062a0b141a3845d06de16246e781b7044615ec6d987f708ce257a1a3c93d1c66252a18ac8af1c662322162c01101060aac2bc866f058a19dc323863d0bce373c0db857b12a625040be849b032a104c1c382cb068e36a2162c6530f0e1e5c719878885570aac21e82c50af219bc18a8125926604943f243158af219dc323866f0ca60dac354831b019e0c521b5c8b912960c4e6e781b70fc90aae2bc866f0ca61e1c3b682c50f2e09f426483230f01033e0be84c10035020e04183e91109020e47188f10af219bc329888504fa132419188de802332f404180110a162294096892c8107004427885790cde004428581911b3a18f421e8083019e2be44644083810622ba033c8af025a24f2008c06700220a1e2bc866f0c7a0aaa008c067002215e4337863d1266059447e4125836e0c4a008c5790cde18f4033801115f2254a008c5790cee191c353873d119200444a54067824a019c162893f124e0a1c4a383dd06d61f9a143cb0308c624f2033c5790cee191c0338721127e24f400888ae80cf04943508067125e24e43ef828706d50c56261895280cf15e433783151192019c4a543158d4a006a092c31511de049418a88ef09e2238c18a88ef11e210f435388e6862b0c5447a85790cea168433088e30a46100a18ac51d083a14744778579062a238c201c0870376067c47343158af219bc31e86a111ce1a9c15588f085cf03dc03f41e58262074c08384d51aba150a0b1c1c70a460a440b185631a75058e0e38e1f052207942b18162850f0f7c00d421b8ae20c5210cc1d9158504a62b88592824b06446f440cf8a16064406740839b9e049409480828423086c10c81fb1b660b2c17382110be5033e6ce8dcf050e033a1fdc3b7017e0b3c1fd42ab838e0aaa13cc4af04f1100628f8291062f158c140827f09ba0cac199802c819736c40654027804e0b5422885c105b20c5c01643fb859a19aa0ddce2d052a06ec2a3828c87f3356c1dc4123824636a21f5c31b0d510aae209831b05550fa60e38dce866b0cbc35442c5858a387c0e382ab1ba2165419a822885430cac11441d38542041c0e943e3820e040a0ffc3e303fd0f960e1829087c7111c716832d04610f5e0ec834b09c90f3e2378b0286f7) (ReplayFast.packedGroup 6 0x1c08e8de90a0a10b41f98050804b0a4c0e2828280330e9c009818f056a0c0405f8013056a00941188019005200d40e98293023a0894018403580260ad4012829309a6047431a8030804b009400982b500f50096012800d017e004c15a81d4804b0ad41468dcd0156062413f81cd008a0904140827d004a02f40714025802605142828d77032602ec1fe4021878a0fda009c01308720032009c00d08760ab401a801300be00840068025023e0ad4180806f1bbe0a741f780d1075501be29680128043180c303802080bf057c009c025006a0ad4006801300be01bc6ef807305260a342af856302c20eac022822906a2140c0a58d8901020922039c3c1010d01be01a801300be009415a800d06a60a4c671828d0aca0a040b08229008a02241a98355075610b4213811d031605a40cc82ff08a9017e039806f0c06008471780a8802700940038035056a050c0098293051a090468d8161075602f46ef4013802601bc03a860300420eac70f8680804b0ad4006802506020bec2c88164804b001c012805f02b2003202fc007004a017c15a828d011e00342af82c7060206640868164811f140c2a882b5011d02ae1688696804b004c012809d0156180c01085fb1c3e18ac282833d0289017e15a805f051a0034062819905390316106854f0601017e15a828d056a00d46e6800d0ac60a0413e820d0a0a058c0e584d5020e017c2cd836d01fa1a5c106850509aa346c6bb819900ce17743b140a98c06008429180c4806b0ab4006843b0069014619b8144806b00d408582b5001a001c0ca829319c60a340548e090ac60a040908ddf02de071c6b282d100a105be15a8ce301520a34149800d01c60714114842d06a204740c582608243382409081cb038e041c168816f024a3594028416f85a2140c0b7859b09b20df42c3806282430cdc0904195806a042c15a8293051a09040ca820d017b0ad46718293001a10b421380bd0cfd065615a829307e6141426a84eb02f3019c00d40e385a200ac1ac403582160fcc15a8293006a140c04c84ab032a006a01ac00d056a0a342b182930216001c2af80350396071c05f822906a605e4061859b03ba0fcc1e580e303320922071c2f901c604741288d82806b0fcc282833700690656030899a82f30d4c1064167820e16942c3859482170ab40854165851a15942af866482c3033c267410b8216057e136800d04d202fc14e410b855a0ad41808199001a0b4c2fd829c819311a42ab810b01910566136829c8217120423e810a81e30124078414783a20d3c1c440c7818e188a09fc429189e0d8c2f48971028e04fc57d4147960a0d8c58341218a020fcc0a2411f8a3616241cd804b0ab503d61d48ddf0121035e014833c800b01845408c9518da2e3c0028c3c80c301841ec83df0fc101863fa83db0fb5003606b800c807705e4030400d80760032074c92511fe0f74489403b831e00ea006c0070019037611d833a817f180c010408f811e006a01ac0bf0035003606b8035001a047c01d819903160ab467485fb053d00366e683a7001a00ec2fc803b01ba0adc17d803501d217f40e181c7099a134c66e850f079603f2074c58101ba00d427f84b7056e0bec0cc82ad19ce03d407481cf0a2e071411686050a1e0dc411440dd806a037417b818b1aee071c1d684ff00ea14d41304035856a048c01a800d856a0a342af800d023f17e401dc2b502420bf201ac2b5007605642a7803481871354078403b856a0a4c01a82b5055a33a42fd803b0602062c0cc8274807700d427b84f900760ad46748581055a17ec0af866702c2030c1fe403b856a00d41348e31063e071428e865703320a0c67385650ac600ec20b8329023e08bc1cb8e0b0631035e15a8122806b0ad414980d7006903c6078833c806b0ad40a3803482c318a405e415f8482093417d40d7856a035a0acce350885051e2bb8443063a066c09041458122006a0a1c3c10d2d0496145830903860cf2091c29301af035c34d4121851a03b408e411f866e331c07bc3a51c5d03d605583c681d315ac01083c6819f012414940cd8fd60d2c3fc40bf9912297c1b38c7880cf1abc03383d514b5023e52f8c8906ca3202044c3c5010f1a5c0c1830080cf31cc1b08a5480a309142a04035856a00d467188d6806b10fc15a86db00360ab401a844108760ad4674828d05260a040db8051133623541ef893f12a60c941c1816480a303fc6a7810f060e047201ac2ad003613d4220843b056a33a41468293015215942b1828109aa134c0838589006a266c46a83df118500d61f985ed07160c62000c03507620cbc235851f0b2a072402280010382022405280d502c2336a008c01105ae004442780670ebe21a40be80bf00a215fc33c862502c616ec401405180220144043886c80a30044434884f00ce1d7c05f808f10be0e04107817d0da61b5c2bf81950cde19dc33c82cb0bce191c312849b09320bbc11c80cd02ce16cc028811f012a211a047c86d0af2023c43240bf8022213c033875f10d205f442e857f0cee191c2608858811f0fac374406780220b5c0334087900615ec0dc87ac80cf0044434857900ce21740438023108d021e29180870376067c42f40678022019c4398869109e0f741f340678022019c432807f8242086a033c0110af219bc31e885900ce217c17683bc80cf)) (q (ReplayFast.packedGroup 6 0xda002c2910a0a0834043800480e301c4044c0850885021e14882930136046c0f840858002000c0c8808f094a36742ef82908107118c095864280ef09fc1f240718002000c2318de104e212e421e83ff03fe1cb408d811507e60ee401e80a305c201c4282801b002e14cc0f58097000901c6000800308c607fc187812b1bc2183c29981030a06059a031c5171bb1000e000800319ca063c6e6804d04fe0e846f48d17039901560a38290807b02343ec803c809b33940c782b51b9a0a0418082fd01760114112403d808a1062001c137117a00442998001000611bc71b803d1bd20bc400a802902320a0a01ec0010022000c02684fd08de38dc28a80d10162199c14684a9010a1acc02d8d7d071e0e5408d80f50035000e0088533007a0004026808710fe13f42368e2d00aa02bc18d85790cde194c300800304b6152406f84c3117d000e00187ba80ab09c408687b6809b0044045827102be1edc45d880b069a22dc0268842807b0044000841d087a3424289808680631a840ff400787423622000c0010ae2001c02a803d090a149c2c9867d02e200c202ac52f0bf60a7415a80a1070900f601e88b8806305d470b8030806f204c46987c11096233401b8392807b149c00340378ca20302009c1b50bdd001e006800680170cfc14840078016235c29980068017004c003c00b11ae0004003800b006d001e0058001007a001c46b403d917a018c064400b801600f442485790cea19141c988d0807b1efc005c0110002002c01e868910fd00f600580110002001c01e887b10fa1a9c441403d80c621fa005c0830015001e045800680171ebc008800100161a243db400b80161ecc2be86770c8e1ee41da874a8017001c00880010866038465b808b010d001e0a5800711b2001c000800b006f1a2445e400b800e222401b80070f8200043b882710ae222f420281b10016077401f803d00a9001e01b80070f7e369c30f88c51022221c1cc876e800f00dc000800700e21a2403b887b100e0d24440407784e2140c0864071806e0222003c007006f10e4000c00d0001004e2998010800f0acc31287a30f5e1ee407c874a80030004299814a800300340a585270002004c003803701161ad405f40378002001c009808b00e21ad401b4071800e0004009808b0af201dc038866f0ed607f435a876480e300040038517002634a404580770af219d432280a70d6a13f44ce85790cde13f415a807103fa046443d817d1315029e3dc8393118101de2bc86750c8a1ed41c988ac802722f42938001011613f400982b51339004e03b80128117071c3414077917a01dc6848007010d01de00081c70215001e00085171ac6001a038c8cb11061eec06280e8800f22f400080070a2e379c009c7b7116621fc3b3817d0a4e03a445d4001801a052c000852701b2058a000c00d00ee022c03881cb0066004c22183350001004e2fe801280e3147c140827f0ac6157c2b284db09ba0ccc195824b045233342818071014e38ac6d182f48117052c0b2808b00ee0a042b185270bfa144c055810706ee04ba0b2c14b0217149c341408b8296022c03b828903b6149c45e87b704e2042a045c0770296158c289808b0bc9057e28981eb09da0692085c10b1022057c43f410b821622ea03bc0770519058e27e899c82c3097c354415f84b626520acc4210fd101de15a814b0a4e01dc06cc4fd056a09c406c87c1021a222206cc2b501b215e4337865309fa056444180c1100d0566138810d932e096c12a881081b313f413889970f7e1ebc12c87a2812f1aa408d825f002e07ac0f84077856a052c06c84b10a2601dc1b980ab0d05002e12d809700160f744544097906621ac4ab810d126101de28984b101b2140c04b80770155054608c84a48297004446b414590a623cc474814386961a4a06cc0d9026f149c45c411f8a4e004206cc2b501b213f413888bb10fe202c12c899681b3036408f412f811222f2091c867105e05dc4a6402587e6009412d8c6c8243046408d80c6823f22f415a808881b322e406c8290821b076403c8aba81b300cc25885130156379c06c410b84ae1a6207ec80103b220aa07dc595005503a612d81a081c70b7c09740e19afe11e40b8867281a30a44058c51508de15942af85630502004c09b808506e612a201ac0350161032600d833709f600d44d040c5910622fc0be876a817f22a44668185116102f61f98066816b0f7c1ed878481671e2c15187988157143c29d8e06806315c424284050cfa164c2188171006102a62f485e312e1027e1098430811f11ec23b85650abe03ec2e4408b8aca157c09b830903b60de41e480b50cf9022637088bb101621fc3b380f91165021e45a88ab0d4e227a031c45f00c501ee23d845d0042022a03ac507058501ce4d28a1906ce0aba037c0b30412189a028c333054100ee19381828033282400c8bcc806b00d44a18321064a24d201ac323064a24a2018c427013d009665580e8804311740eb401986c62f3a009c27d0452081c2b1822906e235f2006c2b502461b74009800d003210cc15a8dc51a3210dc2348151083a032401d8031196e009413386bb04c214141a8802100a100c60a88d19019237141218469032e09cc07083388033004c15a800d003200d4018805f838e0a4a01ace3103a900c6006843b0032004c15a800d031e) (q (ReplayFast.packedGroup 6 0x12c411a800b1b9e129c29384fd0d12006c1f987410121002613e8603001e011a003c001000e14c40048daf1b9d00262938007800615c4000827d000e0afc0048405090a116c2b3850d0739003e25880548013001c000800919a2373a004c5330002180c13e80030ae2338c00380f3040a0afc16583a7035a046408d85031b9e00242b08409084a05fc14c8045003604fc3c98271006e1d343a483bf0ea10026000827d0c62001e0008095000615c416081290005001621c800380020e9c000827d0c06000c0028291025a118c2e082c90352054c16c82d50896114428684e1004d0016002800f0885001600286a30002338c002800308be105c00780010c0600240e281bf05aa0dec0038011006609f4057801b0a0a0fcc123828b053201741f881190236005c35881450b1e0ebc012400f8002338c01980070022000c002800908ba11ec000827d1a5206fc0e2860300420b541b7804f09fa10f43fe82271ab60dec09080b30035001600380110066000c000802b001206dc0078005059600be4b0802f0ff90016000802b0006118467b800700660024008837b0ffa08ac138801109fa001447b400f81c6180c23d80cb05ba0804007402b800200cc0048003000e0044015827d036e1ff46d882c305962584017c7e511ee187403f402b81c609f469485251b620b0c16e81ed001f054467140078066000c000827d000e371c28b81311b9e071401f400780060164019800f0a2209c4000800903ba0dec29984fd000e000413e800f00ea0b2c2888533009a0024671803309fa0004015827d001609c40ee837b0232046c2bf866f0cf218f4312802f018e00e2017c02f13410136001803302c20022007c0031a52003a01fc00104fa180c2fb805b0586143c2c681e0806700240e380330006000413e8cd30c0604c4083803f0886117c2ca403f8066004400481c703960004301800304fa334c0988107038609e415e837b08f634a422e84d30a32114c1ba8093058606bc3fe8ce304e2054406d8036807300e411e806280731d643ab82ed0ea900ce00080090396070c001860300f6144c007cd63088500266e780008007000c000827d0522003c004844319c611b41fc400f80120004001814100020024001800f1af6008a007c009000209f400180330522008c2218ce3005611b401c82eb009a055401f85df011a0294007853306be006c12f8090809b05241dc403988da04641a14009800209f40018291006600e4004802b0cce11a40c8843d1b3a0d0c20785530d6607340d583ed0b1e0b0a01cc0391a1200f201cc001000611a413e82910072356c234819102a900e6000827d00060a44019802b08d2338c0c88d9d0686046c19d800f0036177c02640338006345c0008039000609f414881c70c0601dc1a28033088500e6000800304fa0a441a281c7083a06442898d9d0bbe023436f80a31b5e1644161403388da03ec131400380c2000c019823b0cbe110a019c0030066148c65a844300061a8c019c0011b9e000c0328033008e069c01c8d09088500ce0018033088601960008dcf036e338c001868f08d60a54023801b06b6069c359806900720cc40208d090a2a0ecc08c80ff05b604fc3c9857b0f1d000e00180618a6600f2026c29b012100e613e804d04a5000e00185270079000e000827d0006374427e803900790096012815b0e7500e66e7865d04fa37441018dc70a2e0dfc31382dd026a00a4030806d04ee060401c4061805208bc116806b024e00e6052835f0036091c0484003800600046e78065007201842384039887a00e2032c27d160637840238cd3034e013603782da807300e40008dcf000609f4026856d04de149c66982db026a070c66a823f06ba019416182dd03da24342a78090809b373c13e852719a601c41618627008e0b740f68cb3009901c66e781a700e1018601c800104fa01842b680790592011c09a802906d2254203cc001000601846e781a70a4e08fa030c001000610f401c80611b9e077404c827d00f20b241618627008e32cc09a8519009a00a41ad82970a9a0fd406d80c70f061e343b081430f3901fe11e82e90eba05f441940798002000c6e781a70a4e01c6298820880c71dcc3bb82ed0ee9018601c87f0809b0d0426684748073047c001c039000600f600889508073140c0008dcf03ba02641388039000f001c01e404784fa0b2431382da807b09c43d487530fc6127c03c8ad0807306dc13889970af620a41f088ea806f26444cb81f312dd000e01b80030a26068a01bc5030a2612c44c784d88007140c2898de7061600042898de70a0612c426c831b1b9e077404c827104fa159c2c680030fe2001e002877d11ca23cc429881900f20862002c005107621dc4b1825503b23082002c25b132d000e6e781dd013206dc6718db303f600141388003000e04843bd40078af219bc30482171029000e00285790cea17fc09185790cde182400140058f8a15e40ac866f0c1218f465784130f49000e0fb8caf01f9000600280030d6a00140018001006e063c15a8dcd071a001a01bc14b000a016400140058002000c026807f0002000c026800500c6052a00bc061019a328a002c08900e200440428003000212e4041810f0c1e118c1ff81ff0e5a0ee408d8047007a034c05180a505c2368401c81610036005c0f380050a5a) (ReplayFast.packedGroup 6 0x480010ad20ae436d843b001a0014001817b0016003c31b8ce300220084149828d003634346a78041000e0a04018809d01420294114867d09220aec0138017016a266a008c0ef0051003e36e80010572003c001817b0091001e00082b90db610fc003802e801f00040ae800302f60ae4006856919c6014c08e400b800605ec00082b9087615a436e8ce7002a00d2001c001057210fc00186dd19d2005400d8011001601140248337001d002e005800105721b6c00884ff00061b740068ce9087615a40c3818d0cfa0f44664860f0609004600d800100060ae436e8015052610ec36d800b003a345c26a8e0b0179000e001801a801f000415c800d08761b6c00585690cfa009c07f8072800f000415c86db0ad210fc26a803f1ace01542918cc704fa003c1d2822e8007001400082b9001a1b6c2b4843f001600640098007022e009408886590076011c671899b07be0f6c001867d002213d400f400380020ae421d86db0ad210fc0018591054a00cc01186b5007e00aa011c02f03de1f6a009c04b0db5001e00c800500020ae4006843b0db615a421f800b000e13fc00f8337006e0c3413e853d0576008c00984f30142010a003c00d057213545d8800709e61a7431b8d8f00860f7c1ed8233051e2f1404e830300a22082003c3f3016e33041cf8381178a282455381f5000d006600082b9001a10ec36d800b005a13fc705803d179a00645e7836117a20fcc6a78e3f007100f608b803b00cd00b600082b9001a1b6c005802d022e00ec026402d80020ae436d8bcd09d600645e7836117a2353c01540058dba0012008c2b90222004415840058016001400082b90066013c01e801d005a201439f8836805b002c00082b908760034002804f04e200f400e8e0b006600b402d885100ae016202dc2b9000a1cfc15c8ce9003a234202cc25518a5015e438834b10c5015600580010572015c36d404f80020ae402f803c806b047402485650ac600d2026c4eb00cd0126146811d0502055a01ec0010572002c36d84ff0a6633a446a40158002339c1408ce9001a045c31b8014806f087c0154033800213b436d4015800215a400a402180160914036401582aa053417184630cb5004e2b482f48017000415c80010ad200340ef800b002a00a41498d0d087e02840108ce3002619f2018c5d302720572014c27b02260a9a00ac0ef049d002e000843b001600c46b680010db613e419b81df1c160132005c0010db613e40ef856900520054127800a802b10fc00f400b80021b6c2a7800b0a4e00a400a802103de1f9a014c04907a6006c033800103be00a200ac00103be0054014c43b1c15005620880010db613e40ef8569009a007c2a78021049e07bc0048014804300042b486db09f200cc2a78527066e03c46b38417001e03da00fc27b1ace0ac200ac001082215a400686db09f2013401983370a3601241e9801b0a4e14bc01486dd082200dc0008015066e013c00f862902ae057200fc61900020474012867b02d204cc5f683910042007c37d86b501ca039c01e820b0ae9013e15187aa809b01241e981788093000436d854d1335004e00080090876077c1e686db09f20a4c68680411b12000c29386b5002500ce13e8ccf019e0c3401940138002105c2b480a1014a1244222844908c61b6c00d826b0b22153404a80131c5e01ac0334047804a0672002c0050ffe33a43df404588de053c03e8101087637ca01fc049018500f602481248073147c18b828e806f10ec00040358b2603b42b3403381ba087a003c215000d00be26a8336805b00b4000401d8ad60072016cce9113500ae2518000805314c429f84fe804f13ac705402582d605b40ae4015802a035a011c0ff078619f2010c9f517420d945cf401f95aa26c41b28ad6803b13d42c24017815210a41b0813d173204f454f8afe802309ec15281e9054d003e0d985ee801710fc000400988820002003c10908b100162bb80018dba0002001c0a105c90006000860304fa000c2b88005051a0a4400382c3001219740df8265080e0c442b881150b2210c2004c0010c0609f40018005051a10e4011800f01e60a4421a81150236006c10f8009084a149c29984fd012213841f940098ae2002c2b3400780060014000827d051a0e9c148837b086a04ec2b88603034e001c107865d1ba2080c10e822104ca004411b86ef061a125408d80350a0230c46328a7303e60072003c0050002000c13e828d08720a4430180070046003c3598571084604640a682bf0b25001e13e8571020900160018001000e001432e8dcf037e1214202857104fa180c671801f005a0c4408a8430800b001c0028003000209f430180090586189c16e80170a5e105c28e8173017208bc040843508e1005e0008009015a00f40008009015a09f467182c9000e189c09a8029002a000c6598dd105860b7407586030a66046c27e84350a2e15c400d833d0e8210c404882f301aa060411740098002001c10183a70079001e000827d000615c400b84050ace001c1648131074e002400882c3059600146e781b7005e180c2958284802f000413e80070c4e0b2400185710c06011c0758cb300aa002e154809e8013000413e80070592001400185710c0603cc004840502621a242b3853300b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21105 : (runProg 6 (evenMask 217) (s21105,get4 s21105 0) p21105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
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
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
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
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h61 h64 h74 h76 h84 h90 h94 h100 h108 h119 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s21105 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5214 u45 45),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1054,Z6779,Z1054,Z1054⟩,⟨(R u121 Z2117 121),(R Z7520 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3517⟩,⟨⟨Z289,(R Z5514 u29 29),Z289,Z289⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6876 u52 52),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2434,(R (R Z7752 u28 28) u52 52),Z2434,Z2434⟩,Z3881⟩,⟨⟨Z493,(R (R Z5668 u53 53) u100 100),Z493,Z493⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7065 u74 74),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R (R Z2716 u84 84) u100 100),(R Z4470 u100 100)⟩,⟨⟨(R Z780 u12 12),(R u61 (R Z6255 u28 28) 61),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1924,Z7267,Z1924,Z1924⟩,(R u108 Z3105 108),(R (R Z4998 u53 53) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5261,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z6800,Z1108,Z1108⟩,⟨(R (R (R Z2210 u41 41) u44 44) u59 59),(R Z7586 u52 52),(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R (R Z2210 u41 41) u44 44) u59 59)⟩,Z3617⟩,⟨⟨(R u71 Z320 71),(R Z5535 u29 29),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1379,Z6932,Z1379,Z1379⟩,⟨(R u108 Z2487 108),(R Z7815 u52 52),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z4086⟩,⟨⟨(R Z621 u45 45),(R (R Z5702 u53 53) u100 100),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1723,(R (R Z7105 u52 52) u74 74),Z1723,Z1723⟩,(R u126 Z2816 126),(R Z4576 u53 53)⟩,⟨⟨(R u1 Z817 1),(R u61 (R Z6623 u52 52) 61),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1965,(R Z7357 u28 28),Z1965,Z1965⟩,Z3335,Z5054⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5421 u29 29),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1161 71),Z6823,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z7636,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3713⟩,⟨⟨(R u7 Z338 7),(R Z5567 u29 29),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1490,Z6966,Z1490,Z1490⟩,Z2560,(R Z4184 u84 84)⟩,⟨⟨Z657,(R Z5775 u53 53),Z657,Z657⟩,⟨(R Z1764 u100 100),(R (R Z7150 u52 52) u74 74),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u119 Z2874 119),Z4700⟩,⟨⟨Z897,(R Z6733 u74 74),Z897,Z897⟩,⟨(R u71 Z2010 71),(R Z7421 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3385,(R (R Z5113 u29 29) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5477 u53 53),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1210,Z6848,Z1210,Z1210⟩,⟨(R u126 Z2382 126),Z7707,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3826⟩,⟨⟨(R u71 Z370 71),(R Z5596 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1600,Z7011,Z1600,Z1600⟩,Z2613,(R Z4372 u29 29)⟩,⟨⟨(R u7 Z719 7),(R Z5858 u53 53),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z7208,Z1819,Z1819⟩,(R u121 Z2961 121),Z4964⟩,⟨⟨Z935,(R Z6754 u28 28),Z935,Z935⟩,⟨Z2048,(R Z7466 u52 52),Z2048,Z2048⟩,Z3443,(R Z5145 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5223 u29 29) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1072,(R Z6783 u28 28),Z1072,Z1072⟩,⟨(R u121 Z2125 121),(R (R Z7529 u28 28) u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3528⟩,⟨⟨Z294,(R Z5519 u29 29),Z294,Z294⟩,⟨(R u90 Z1316 90),(R (R Z6891 u28 28) u74 74),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u127 Z2441 127),(R (R Z7761 u28 28) u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3923⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5683 u45 45) u53 53) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1692 65),(R Z7077 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u119 Z2758 119),(R Z4486 u100 100)⟩,⟨⟨Z788,(R u61 Z6331 61),Z788,Z788⟩,⟨Z1951,Z7275,Z1951,Z1951⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z5017 u53 53)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5286 u45 45),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,Z6806,Z1118,Z1118⟩,⟨(R u108 Z2221 108),(R (R Z7595 u28 28) u52 52),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3642⟩,⟨⟨(R u71 Z325 71),(R Z5540 u29 29),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1392,Z6938,Z1392,Z1392⟩,Z2495,(R Z4130 u84 84)⟩,⟨⟨Z631,Z5715,Z631,Z631⟩,⟨Z1743,(R Z7122 u74 74),Z1743,Z1743⟩,(R u119 Z2854 119),Z4610⟩,⟨⟨(R u65 Z845 65),Z6715,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1971,Z7380,Z1971,Z1971⟩,Z3352,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5428 u29 29),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),Z6831,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2325,Z7668,Z2325,Z2325⟩,Z3759⟩,⟨⟨(R u7 Z342 7),(R (R Z5573 u29 29) u53 53),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6984,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4316 u29 29)⟩,⟨⟨Z680,(R (R Z5819 u45 45) u53 53),Z680,Z680⟩,⟨Z1771,(R (R Z7156 u52 52) u74 74),Z1771,Z1771⟩,(R (R (R Z2903 u52 52) u55 55) u64 64),(R Z4904 u84 84)⟩,⟨⟨Z909,(R Z6739 u74 74),Z909,Z909⟩,⟨(R u71 Z2018 71),Z7439,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3412,(R (R Z5123 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5490 u53 53),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1223,Z6853,Z1223,Z1223⟩,⟨(R u126 Z2390 126),Z7715,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3831⟩,⟨⟨(R u1 Z398 1),Z5623,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7020 u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u119 Z2644 119),(R Z4384 u29 29)⟩,⟨⟨(R u71 Z733 71),(R u61 Z5987 61),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7220,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u127 (R u121 Z3045 121) 127),(R Z4972 u29 29)⟩,⟨⟨(R Z966 u84 84),Z6758,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2064,Z7474,Z2064,Z2064⟩,Z3469,(R Z5154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5232 u29 29),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,Z6787,Z1077,Z1077⟩,⟨Z2136,Z7546,Z2136,Z2136⟩,Z3572⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5524 u29 29) u45 45) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z6896 u74 74),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2449,Z7777,Z2449,Z2449⟩,(R Z3943 u45 45)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5689 u53 53) u100 100),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u65 Z1700 65),(R Z7088 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2800 126),(R Z4502 u100 100)⟩,⟨⟨(R u76 Z797 76),(R u61 (R Z6443 u52 52) 61),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1955,Z7293,Z1955,Z1955⟩,(R u127 (R u119 Z3257 119) 127),(R (R Z5032 u45 45) u53 53)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5294 u53 53),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u94 94),Z6810,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2241,(R Z7610 u52 52),Z2241,Z2241⟩,Z3663⟩,⟨⟨(R u71 Z329 71),(R Z5549 u29 29),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1424 90),Z6943,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u121 Z2538 121),(R Z4154 u84 84)⟩,⟨⟨Z644,Z5736,Z644,Z644⟩,⟨Z1756,(R (R Z7130 u28 28) u74 74),Z1756,Z1756⟩,(R u127 (R u119 Z2860 119) 127),Z4650⟩,⟨⟨(R u65 Z853 65),(R Z6721 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1975,(R Z7401 u28 28),Z1975,Z1975⟩,Z3359,(R (R (R Z5103 u29 29) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5440,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z6837 u52 52),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2339,(R Z7689 u28 28),Z2339,Z2339⟩,Z3775⟩,⟨⟨(R u71 Z362 71),(R Z5578 u29 29),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1574 u29 29),(R Z6990 u52 52),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2598,Z4348⟩,⟨⟨(R Z702 u94 94),(R (R Z5833 u45 45) u53 53),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1802,(R (R Z7165 u52 52) u74 74),Z1802,Z1802⟩,(R u119 Z2914 119),(R Z4918 u84 84)⟩,⟨⟨Z918,(R Z6743 u74 74),Z918,Z918⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z7448 u28 28),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3418,(R (R (R Z5130 u45 45) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5500,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1230 u84 84),Z6860,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2396,(R (R Z7739 u28 28) u52 52),Z2396,Z2396⟩,Z3860⟩,⟨⟨(R u65 Z431 65),(R Z5639 u53 53),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1637,(R Z7045 u74 74),Z1637,Z1637⟩,Z2663,(R Z4400 u29 29)⟩,⟨⟨(R u71 Z745 71),(R (R u61 Z6031 61) u74 74),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1903,Z7241,Z1903,Z1903⟩,(R u127 (R u121 Z3056 121) 127),(R Z4977 u29 29)⟩,⟨⟨Z973,Z6764,Z973,Z973⟩,⟨Z2076,Z7494,Z2076,Z2076⟩,Z3473,(R (R Z5170 u45 45) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5245,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6793,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 Z2173 108),(R Z7559 u52 52),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3613⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5528 u29 29) u53 53) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z6922 u28 28),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7801 u52 52),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5695 u100 100),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1706,(R Z7099 u74 74),Z1706,Z1706⟩,(R u126 Z2809 126),Z4530⟩,⟨⟨(R u76 Z801 76),(R u61 (R Z6535 u28 28) 61),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1960,Z7302,Z1960,Z1960⟩,Z3321,Z5045⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5307 u53 53),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),Z6815,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7618,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3696⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6954,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,(R u121 Z2547 121),(R Z4170 u84 84)⟩,⟨⟨Z651,(R Z5747 u53 53),Z651,Z651⟩,⟨(R Z1760 u100 100),(R Z7140 u74 74),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u127 (R u119 Z2865 119) 127),Z4674⟩,⟨⟨Z877,Z6728,Z877,Z877⟩,⟨(R u7 Z1990 7),Z7412,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3378,(R (R Z5108 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5450 u53 53) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1197,(R Z6842 u28 28),Z1197,Z1197⟩,⟨(R Z2346 u125 125),(R (R Z7695 u28 28) u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3784⟩,⟨⟨(R u71 Z366 71),(R Z5584 u29 29),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u127 Z1589 127),(R (R Z6999 u28 28) u52 52),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2607 u122 122),(R Z4356 u53 53)⟩,⟨⟨(R u7 Z710 7),(R Z5847 u53 53),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1814 u100 100),Z7183,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2923,Z4927⟩,⟨⟨Z926,Z6749,Z926,Z926⟩,⟨Z2041,(R Z7459 u52 52),Z2041,Z2041⟩,Z3427,(R Z5138 u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z5509 u29 29) u100 100),Z267,Z267⟩,⟨(R Z1234 u84 84),(R Z6867 u52 52),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2428,(R (R Z7746 u28 28) u52 52),Z2428,Z2428⟩,Z3864⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5650,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1653 u94 94),(R (R Z7058 u28 28) u74 74),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2703,(R Z4412 u29 29)⟩,⟨⟨(R u71 Z751 71),(R u61 Z6075 61),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1919,(R Z7252 u28 28),Z1919,Z1919⟩,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4987 u53 53)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z6772,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2081 u100 100),(R Z7512 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3498,(R Z5185 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5218 u53 53),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1058,Z6780,Z1058,Z1058⟩,⟨(R u121 Z2119 121),(R Z7523 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3521⟩,⟨⟨Z290,(R Z5515 u29 29),Z290,Z290⟩,⟨(R u121 Z1274 121),(R Z6881 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u127 Z2437 127),(R Z7754 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3899⟩,⟨⟨Z512,(R Z5670 u100 100),Z512,Z512⟩,⟨(R u1 Z1663 1),(R (R Z7072 u28 28) u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2717 u84 84) u100 100),(R Z4474 u100 100)⟩,⟨⟨(R Z783 u12 12),(R u61 Z6307 61),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1928,Z7269,Z1928,Z1928⟩,(R u108 Z3117 108),(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5264 u53 53),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1109,Z6801,Z1109,Z1109⟩,⟨(R u108 Z2216 108),(R Z7589 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3618⟩,⟨⟨(R u71 Z321 71),(R Z5536 u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1388,Z6933,Z1388,Z1388⟩,⟨Z2489,(R Z7825 u52 52),Z2489,Z2489⟩,(R Z4090 u45 45)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5703 u53 53) u100 100),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1724,(R Z7111 u74 74),Z1724,Z1724⟩,(R u126 Z2818 126),Z4578⟩,⟨⟨(R u1 Z823 1),(R u61 (R Z6683 u52 52) 61),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1966,Z7370,Z1966,Z1966⟩,Z3337,(R (R Z5059 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5423 u29 29) u45 45),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1163 71),Z6824,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7645 u28 28),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3716⟩,⟨⟨(R u7 Z339 7),(R (R Z5568 u29 29) u53 53),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6969 u52 52),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z4200 u29 29)⟩,⟨⟨Z663,Z5777,Z663,Z663⟩,⟨Z1767,(R Z7152 u74 74),Z1767,Z1767⟩,Z2878,Z4704⟩,⟨⟨(R u90 Z899 90),(R Z6735 u74 74),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2012 71),(R Z7432 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3386,(R (R Z5115 u84 84) u100 100)⟩⟩,⟨⟨⟨Z164,Z5478,Z164,Z164⟩,⟨Z1212,Z6849,Z1212,Z1212⟩,⟨(R u126 Z2384 126),Z7709,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3828⟩,⟨⟨Z386,(R Z5604 u53 53),Z386,Z386⟩,⟨Z1606,(R Z7014 u52 52),Z1606,Z1606⟩,(R (R (R (R Z2635 u49 49) u52 52) u55 55) u59 59),(R (R Z4374 u29 29) u100 100)⟩,⟨⟨(R u7 Z722 7),Z5866,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z7210,Z1822,Z1822⟩,(R u121 Z2962 121),(R (R Z4967 u29 29) u100 100)⟩,⟨⟨Z938,Z6755,Z938,Z938⟩,⟨Z2049,Z7469,Z2049,Z2049⟩,Z3445,(R Z5146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5227 u29 29) u45 45),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1073,Z6784,Z1073,Z1073⟩,⟨(R u121 Z2126 121),Z7532,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3530⟩,⟨⟨Z295,(R (R Z5521 u29 29) u100 100),Z295,Z295⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z6893 u74 74),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u127 Z2443 127),Z7769,(R u127 Z2443 127),(R u127 Z2443 127)⟩,(R Z3927 u100 100)⟩,⟨⟨Z519,(R (R Z5684 u45 45) u100 100),Z519,Z519⟩,⟨(R u65 Z1694 65),(R Z7079 u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u119 Z2761 119),(R Z4490 u100 100)⟩,⟨⟨(R u76 Z790 76),(R u61 (R Z6343 u52 52) 61),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1952,(R Z7276 u52 52),Z1952,Z1952⟩,(R u127 (R u119 Z3254 119) 127),Z5019⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5287 u45 45),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,Z6807,Z1121,Z1121⟩,⟨(R u108 Z2222 108),Z7605,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3651⟩,⟨⟨(R u71 Z326 71),(R (R Z5543 u29 29) u45 45),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1393,Z6939,Z1393,Z1393⟩,(R u108 Z2498 108),(R (R Z4136 u29 29) u84 84)⟩,⟨⟨Z632,(R Z5721 u53 53),Z632,Z632⟩,⟨Z1744,(R Z7123 u74 74),Z1744,Z1744⟩,(R u119 Z2855 119),Z4614⟩,⟨⟨(R u65 Z847 65),Z6716,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1972,Z7398,Z1972,Z1972⟩,Z3353,(R Z5096 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5429 u29 29),Z88,Z88⟩,⟨(R u119 (R u71 Z1171 71) 119),Z6833,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2330,(R Z7671 u52 52),Z2330,Z2330⟩,Z3760⟩,⟨⟨(R u7 Z343 7),(R Z5574 u29 29),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,Z6985,Z1553,Z1553⟩,Z2589,(R Z4322 u100 100)⟩,⟨⟨Z693,(R (R Z5824 u45 45) u53 53),Z693,Z693⟩,⟨Z1773,(R Z7158 u74 74),Z1773,Z1773⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4907 u29 29) u84 84)⟩,⟨⟨(R u90 Z910 90),(R Z6740 u74 74),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z7442 u52 52),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3413,(R Z5125 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5492,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1224,(R Z6854 u52 52),Z1224,Z1224⟩,⟨(R u126 Z2391 126),(R Z7716 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3854⟩,⟨⟨(R u65 Z424 65),(R Z5626 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7028,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u119 Z2645 119),(R (R Z4392 u29 29) u45 45)⟩,⟨⟨(R u71 Z739 71),(R u61 (R Z5991 u28 28) 61),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1893 u45 45),Z7222,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z3046 121),(R Z4973 u29 29)⟩,⟨⟨(R Z967 u84 84),Z6759,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2070,(R Z7481 u52 52),Z2070,Z2070⟩,Z3470,(R Z5163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5233 u29 29),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,Z6788,Z1079,Z1079⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z7547,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,Z3575⟩,⟨⟨(R u7 Z309 7),(R (R Z5525 u29 29) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z6898 u74 74),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2454,(R Z7780 u52 52),Z2454,Z2454⟩,Z3947⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5691 u100 100),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u65 Z1701 65),(R Z7090 u74 74),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2803 126),(R Z4506 u100 100)⟩,⟨⟨Z798,(R u61 (R Z6455 u28 28) 61),Z798,Z798⟩,⟨Z1956,(R Z7297 u28 28),Z1956,Z1956⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z5034 u45 45)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5296,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u94 94),Z6811,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 Z2269 108),Z7613,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3665⟩,⟨⟨(R u71 Z330 71),(R (R Z5559 u29 29) u45 45),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u76 Z1426 76),(R Z6944 u52 52),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u121 Z2541 121),(R Z4162 u84 84)⟩,⟨⟨Z646,(R Z5739 u53 53),Z646,Z646⟩,⟨Z1757,(R (R Z7132 u28 28) u74 74),Z1757,Z1757⟩,(R u127 (R u119 Z2862 119) 127),Z4654⟩,⟨⟨(R u65 Z854 65),Z6723,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1976,Z7402,Z1976,Z1976⟩,Z3372,(R (R Z5104 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5441,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R Z6839 u28 28),Z1182,Z1182⟩,⟨(R Z2342 u125 125),(R Z7690 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3776⟩,⟨⟨(R u71 Z363 71),(R Z5579 u29 29),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u127 Z1583 127),(R Z6993 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2599,(R Z4353 u53 53)⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5839 u53 53),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1805,(R (R Z7170 u52 52) u74 74),Z1805,Z1805⟩,Z2916,(R Z4919 u84 84)⟩,⟨⟨Z919,(R Z6745 u74 74),Z919,Z919⟩,⟨Z2030,(R (R Z7451 u28 28) u52 52),Z2030,Z2030⟩,Z3422,(R (R Z5132 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5503 u53 53),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1231 u84 84),(R Z6861 u52 52),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2401,(R Z7741 u28 28),Z2401,Z2401⟩,Z3861⟩,⟨⟨(R Z436 u74 74),Z5645,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1638,(R Z7046 u74 74),Z1638,Z1638⟩,Z2693,(R Z4404 u29 29)⟩,⟨⟨(R u71 Z746 71),(R u61 Z6051 61),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1905,Z7243,Z1905,Z1905⟩,(R u127 (R u121 Z3057 121) 127),(R Z4979 u100 100)⟩,⟨⟨Z976,Z6766,Z976,Z976⟩,⟨(R Z2077 u100 100),Z7496,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3489,(R (R Z5174 u53 53) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5250 u45 45) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6795,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z7578 u28 28),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3614⟩,⟨⟨(R u7 Z317 7),(R (R Z5529 u29 29) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z6924,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7803,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,(R Z4068 u29 29)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5696 u100 100),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1712,(R Z7100 u74 74),Z1712,Z1712⟩,(R u126 Z2812 126),Z4542⟩,⟨⟨(R u76 Z803 76),(R u61 (R Z6551 u28 28) 61),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1961,(R Z7305 u52 52),Z1961,Z1961⟩,Z3323,(R Z5047 u53 53)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5310,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),(R Z6816 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7621 u52 52),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3707⟩,⟨⟨(R u7 Z335 7),(R (R Z5563 u29 29) u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1484,Z6960,Z1484,Z1484⟩,(R u121 Z2548 121),(R Z4178 u84 84)⟩,⟨⟨Z652,(R Z5757 u53 53),Z652,Z652⟩,⟨(R Z1761 u100 100),(R Z7145 u74 74),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u127 (R u119 Z2866 119) 127),Z4676⟩,⟨⟨Z887,(R Z6729 u52 52),Z887,Z887⟩,⟨(R u7 Z1992 7),Z7415,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3380,(R (R Z5109 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5452 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1200,(R Z6843 u28 28),Z1200,Z1200⟩,⟨(R Z2347 u125 125),Z7698,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3787⟩,⟨⟨(R u71 Z367 71),(R (R Z5590 u45 45) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u127 Z1592 127),Z7004,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R Z2608 u122 122),Z4358⟩,⟨⟨(R u7 Z713 7),Z5850,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1815 u100 100),Z7194,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2930 u128 128),(R Z4933 u53 53)⟩,⟨⟨Z928,Z6750,Z928,Z928⟩,⟨Z2042,Z7461,Z2042,Z2042⟩,Z3428,(R Z5141 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5510 u29 29),Z268,Z268⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6869,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u127 Z2430 127),(R Z7748 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3866⟩,⟨⟨(R Z462 u12 12),(R Z5657 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7060 u74 74),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2713 u100 100),(R Z4416 u29 29)⟩,⟨⟨Z758,(R u61 (R Z6095 u52 52) 61),Z758,Z758⟩,⟨Z1920,(R (R Z7255 u28 28) u52 52),Z1920,Z1920⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z4988⟩,⟨⟨Z1023,Z6773,Z1023,Z1023⟩,⟨(R Z2082 u100 100),Z7514,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3501,(R (R Z5187 u53 53) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5219,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1067,Z6781,Z1067,Z1067⟩,⟨(R u121 Z2121 121),(R Z7524 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3522⟩,⟨⟨Z291,(R (R Z5517 u29 29) u53 53),Z291,Z291⟩,⟨(R u121 Z1279 121),(R Z6888 u74 74),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2439 127),(R (R Z7757 u28 28) u52 52),(R u127 Z2439 127),(R u127 Z2439 127)⟩,(R Z3903 u84 84)⟩,⟨⟨(R Z514 u12 12),(R (R Z5680 u45 45) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1672 1),(R Z7074 u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2718 u84 84) u100 100),(R Z4478 u100 100)⟩,⟨⟨(R Z784 u12 12),(R u61 (R Z6311 u28 28) 61),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1931,(R Z7270 u52 52),Z1931,Z1931⟩,(R (R Z3119 u122 122) u128 128),Z5005⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5273 u53 53),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z6803,Z1114,Z1114⟩,⟨(R u108 Z2217 108),(R Z7590 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3619⟩,⟨⟨(R u71 Z322 71),(R (R Z5538 u29 29) u53 53),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1390,Z6935,Z1390,Z1390⟩,⟨(R u108 Z2491 108),(R Z7830 u52 52),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z4094⟩,⟨⟨Z628,(R Z5705 u100 100),Z628,Z628⟩,⟨Z1726,(R Z7120 u74 74),Z1726,Z1726⟩,Z2821,(R Z4590 u45 45)⟩,⟨⟨(R u65 Z840 65),(R Z6713 u74 74),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1968,Z7372,Z1968,Z1968⟩,Z3339,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5425 u29 29),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z6829 u28 28),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2322,(R Z7647 u28 28),Z2322,Z2322⟩,Z3756⟩,⟨⟨(R u7 Z340 7),(R Z5569 u29 29),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6972 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R Z4206 u100 100)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5779 u53 53),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1768,(R Z7153 u74 74),Z1768,Z1768⟩,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z4710 u53 53)⟩,⟨⟨(R u90 Z907 90),(R Z6737 u74 74),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z7434 u28 28),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,Z3388,(R (R Z5119 u45 45) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5484 u45 45) u53 53),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1217,Z6850,Z1217,Z1217⟩,⟨(R u126 Z2386 126),(R Z7710 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3829⟩,⟨⟨(R u1 Z389 1),Z5606,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1614,Z7017,Z1614,Z1614⟩,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R Z4375 u29 29) u100 100)⟩,⟨⟨(R u7 Z723 7),(R (R u61 Z5959 61) u74 74),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,Z7216,Z1825,Z1825⟩,(R u121 Z2963 121),(R Z4968 u29 29)⟩,⟨⟨Z940,Z6756,Z940,Z940⟩,⟨Z2054,Z7471,Z2054,Z2054⟩,Z3446,(R Z5151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5228 u29 29),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1075,Z6785,Z1075,Z1075⟩,⟨(R u121 Z2128 121),Z7539,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3534⟩,⟨⟨Z296,(R (R Z5522 u29 29) u100 100),Z296,Z296⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z6894 u74 74),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u127 Z2444 127),Z7771,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3931⟩,⟨⟨(R u76 Z523 76),(R (R Z5685 u45 45) u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1695 65),(R Z7082 u74 74),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2764,(R Z4494 u100 100)⟩,⟨⟨(R u76 Z795 76),(R u61 Z6407 61),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1953,Z7278,Z1953,Z1953⟩,(R u127 (R u119 Z3255 119) 127),Z5027⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5288 u45 45) u53 53),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1124 u94 94),(R Z6808 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 Z2224 108),Z7607,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3656⟩,⟨⟨(R u71 Z327 71),(R Z5546 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1421 90),Z6940,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R Z2504 u128 128),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z635,(R (R Z5728 u45 45) u53 53),Z635,Z635⟩,⟨Z1746,(R (R Z7126 u52 52) u74 74),Z1746,Z1746⟩,(R u127 (R u119 Z2856 119) 127),(R Z4630 u45 45)⟩,⟨⟨(R u65 Z849 65),Z6718,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1973,Z7399,Z1973,Z1973⟩,Z3355,(R (R Z5098 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5431 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),Z6834,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2334,(R Z7680 u52 52),Z2334,Z2334⟩,Z3762⟩,⟨⟨(R u7 Z344 7),(R Z5575 u29 29),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1558,Z6987,Z1558,Z1558⟩,Z2590,Z4334⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5829 u45 45),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1788,(R Z7160 u74 74),Z1788,Z1788⟩,(R u119 Z2910 119),(R Z4908 u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z6741 u74 74),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2021 71),(R Z7445 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3415,(R (R Z5127 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5495 u53 53),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1228,Z6857,Z1228,Z1228⟩,⟨(R u126 Z2393 126),(R Z7725 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3858⟩,⟨⟨(R u65 Z427 65),(R (R Z5628 u45 45) u53 53),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7029 u52 52),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u119 Z2646 119),(R Z4394 u29 29)⟩,⟨⟨(R u71 Z740 71),(R u61 Z6003 61),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1898,(R Z7238 u28 28),Z1898,Z1898⟩,(R u121 Z3048 121),(R (R Z4975 u29 29) u53 53)⟩,⟨⟨(R Z968 u84 84),Z6761,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2071,Z7490,Z2071,Z2071⟩,Z3471,(R (R Z5166 u45 45) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5239 u45 45),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z6790,Z1088,Z1088⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),Z7549,(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,Z3579⟩,⟨⟨(R u7 Z314 7),(R (R Z5526 u29 29) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1341,Z6909,Z1341,Z1341⟩,⟨Z2463,(R Z7789 u52 52),Z2463,Z2463⟩,Z3955⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5693 u100 100),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u65 Z1703 65),(R Z7092 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2806 126),Z4514⟩,⟨⟨Z799,(R u61 (R Z6495 u28 28) 61),Z799,Z799⟩,⟨Z1957,Z7299,Z1957,Z1957⟩,Z3317,(R Z5038 u53 53)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5299 u53 53),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),Z6812,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7615,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3670⟩,⟨⟨(R u71 Z331 71),(R (R Z5560 u29 29) u45 45),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z6948,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R u121 Z2542 121),(R Z4166 u84 84)⟩,⟨⟨Z647,Z5741,Z647,Z647⟩,⟨Z1758,(R (R (R Z7135 u28 28) u52 52) u74 74),Z1758,Z1758⟩,(R u119 Z2863 119),Z4662⟩,⟨⟨(R u65 Z856 65),Z6725,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),Z7404,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3373,(R (R Z5105 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5446 u45 45) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1193,(R Z6840 u28 28),Z1193,Z1193⟩,⟨(R Z2344 u125 125),(R Z7692 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3778⟩,⟨⟨(R u71 Z364 71),(R (R Z5581 u29 29) u53 53),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u127 Z1586 127),(R Z6994 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2602,(R Z4354 u53 53)⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z5843 u53 53),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1808,Z7180,Z1808,Z1808⟩,Z2917,(R Z4925 u100 100)⟩,⟨⟨Z922,(R (R Z6746 u52 52) u74 74),Z922,Z922⟩,⟨Z2035,Z7453,Z2035,Z2035⟩,Z3424,(R (R (R Z5134 u53 53) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5504 u53 53),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1232,Z6863,Z1232,Z1232⟩,⟨Z2406,(R Z7743 u28 28),Z2406,Z2406⟩,Z3862⟩,⟨⟨Z447,(R Z5647 u53 53),Z447,Z447⟩,⟨Z1640,(R Z7048 u74 74),Z1640,Z1640⟩,Z2694,(R (R Z4405 u29 29) u53 53)⟩,⟨⟨(R u71 Z748 71),(R u61 Z6059 61),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1908,(R Z7249 u28 28),Z1908,Z1908⟩,(R u121 Z3058 121),Z4980⟩,⟨⟨Z982,(R Z6769 u28 28),Z982,Z982⟩,⟨(R Z2078 u100 100),(R Z7499 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3491,(R Z5175 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5254 u53 53) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,(R Z6796 u28 28),Z1103,Z1103⟩,⟨Z2189,Z7581,Z2189,Z2189⟩,Z3615⟩,⟨⟨(R u71 Z318 71),(R (R Z5530 u29 29) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1368,Z6925,Z1368,Z1368⟩,⟨(R u108 Z2481 108),Z7809,(R u108 Z2481 108),(R u108 Z2481 108)⟩,(R Z4074 u100 100)⟩,⟨⟨(R u76 (R Z593 u74 74) 76),(R (R Z5698 u53 53) u100 100),(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨Z1714,(R Z7102 u74 74),Z1714,Z1714⟩,(R u126 Z2813 126),Z4566⟩,⟨⟨Z808,(R u61 (R (R Z6563 u28 28) u52 52) 61),Z808,Z808⟩,⟨Z1962,Z7325,Z1962,Z1962⟩,Z3326,Z5049⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5419 u29 29) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),Z6818,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7625 u52 52),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3708⟩,⟨⟨(R u7 Z336 7),(R (R Z5564 u29 29) u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1485,Z6963,Z1485,Z1485⟩,(R u121 Z2550 121),(R Z4180 u84 84)⟩,⟨⟨Z653,(R (R Z5764 u45 45) u53 53),Z653,Z653⟩,⟨(R Z1762 u100 100),(R Z7147 u74 74),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u127 (R u119 Z2868 119) 127),(R Z4680 u53 53)⟩,⟨⟨(R Z888 u26 26),(R Z6731 u74 74),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u7 Z1995 7),Z7416,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3382,(R (R (R Z5111 u29 29) u53 53) u84 84)⟩⟩,⟨⟨⟨Z157,(R Z5460 u53 53),Z157,Z157⟩,⟨Z1205,(R Z6845 u28 28),Z1205,Z1205⟩,⟨(R u126 Z2377 126),Z7705,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3789⟩,⟨⟨(R u71 Z368 71),(R Z5593 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u127 Z1594 127),Z7006,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2611 u122 122),Z4360⟩,⟨⟨(R u7 Z714 7),(R Z5853 u53 53),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1816 u100 100),Z7197,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u121 Z2956 121),Z4935⟩,⟨⟨Z930,Z6751,Z930,Z930⟩,⟨Z2044,Z7463,Z2044,Z2044⟩,Z3430,(R Z5142 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5511 u29 29),Z269,Z269⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z6872 u52 52),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2432,(R Z7749 u28 28),Z2432,Z2432⟩,Z3868⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z5659 u53 53) u100 100),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7061 u74 74),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R Z2714 u84 84),(R Z4422 u100 100)⟩,⟨⟨Z774,(R (R u61 (R Z6131 u28 28) 61) u74 74),Z774,Z774⟩,⟨Z1921,Z7265,Z1921,Z1921⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z4989⟩,⟨⟨(R Z1044 u29 29),Z6774,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2112 121),Z7515,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3505,(R (R Z5188 u53 53) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5222 u29 29),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1070,Z6782,Z1070,Z1070⟩,⟨(R u121 Z2123 121),(R Z7526 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3524⟩,⟨⟨Z293,(R Z5518 u29 29),Z293,Z293⟩,⟨(R u121 Z1280 121),(R Z6890 u74 74),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2440,(R Z7760 u28 28),Z2440,Z2440⟩,Z3915⟩,⟨⟨(R Z515 u12 12),(R (R Z5682 u45 45) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1689 65),(R Z7075 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u119 Z2749 119),(R (R Z4482 u45 45) u100 100)⟩,⟨⟨(R u76 Z785 76),(R u61 Z6323 61),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1937,Z7273,Z1937,Z1937⟩,(R u126 Z3207 126),(R Z5008 u53 53)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5274,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,(R Z6804 u52 52),Z1115,Z1115⟩,⟨(R u108 Z2220 108),(R Z7592 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3620⟩,⟨⟨(R u71 Z324 71),(R Z5539 u29 29),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1391,(R Z6936 u28 28),Z1391,Z1391⟩,⟨(R u108 Z2493 108),(R Z7835 u52 52),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z4114⟩,⟨⟨Z629,(R Z5713 u53 53),Z629,Z629⟩,⟨Z1729,(R Z7121 u74 74),Z1729,Z1729⟩,(R u127 (R u119 Z2853 119) 127),Z4594⟩,⟨⟨(R u65 Z843 65),Z6714,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1969,Z7378,Z1969,Z1969⟩,Z3351,(R (R Z5069 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5427 u29 29) u53 53),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),Z6830,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2323,(R (R Z7650 u28 28) u52 52),Z2323,Z2323⟩,Z3757⟩,⟨⟨(R u7 Z341 7),(R Z5570 u29 29),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6982 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z4237 u53 53)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5783 u53 53),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1770,(R Z7155 u74 74),Z1770,Z1770⟩,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z4722⟩,⟨⟨(R u90 Z908 90),(R (R Z6738 u28 28) u74 74),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u71 Z2016 71),Z7436,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3390,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5485 u45 45),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1222,Z6851,Z1222,Z1222⟩,⟨(R u126 Z2388 126),Z7713,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3830⟩,⟨⟨(R u1 Z392 1),(R Z5613 u53 53),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7019,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u119 Z2640 119),(R (R Z4376 u29 29) u100 100)⟩,⟨⟨(R u7 Z725 7),(R u61 Z5971 61),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,Z7219,Z1831,Z1831⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4971 u29 29) u45 45)⟩,⟨⟨(R Z964 u84 84),Z6757,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2058,(R Z7472 u52 52),Z2058,Z2058⟩,Z3452,(R (R Z5153 u53 53) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5231 u29 29) u53 53),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z6786,Z1076,Z1076⟩,⟨Z2131,Z7541,Z2131,Z2131⟩,Z3550⟩,⟨⟨Z298,(R (R Z5523 u29 29) u100 100),Z298,Z298⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R Z6895 u74 74),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R u127 Z2446 127),Z7773,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3939⟩,⟨⟨Z545,(R Z5687 u100 100),Z545,Z545⟩,⟨(R u65 Z1698 65),(R Z7084 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2770 u125 125),(R (R Z4498 u53 53) u100 100)⟩,⟨⟨(R u76 Z796 76),(R u61 (R Z6411 u28 28) 61),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1954,(R Z7285 u52 52),Z1954,Z1954⟩,(R u127 Z3256 127),(R Z5030 u45 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5289 u45 45),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u94 94),Z6809,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2228,Z7609,Z2228,Z2228⟩,Z3661⟩,⟨⟨(R u71 Z328 71),(R (R Z5547 u29 29) u53 53),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z6941,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R u121 Z2535 121),(R Z4150 u84 84)⟩,⟨⟨Z641,(R Z5734 u53 53),Z641,Z641⟩,⟨Z1755,(R (R Z7129 u28 28) u74 74),Z1755,Z1755⟩,(R u127 (R u119 Z2859 119) 127),(R (R Z4634 u45 45) u53 53)⟩,⟨⟨(R u65 Z851 65),Z6720,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1974,Z7400,Z1974,Z1974⟩,Z3357,(R (R Z5102 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5439 u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z6836,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2336,(R Z7688 u28 28),Z2336,Z2336⟩,Z3763⟩,⟨⟨(R u71 Z361 71),(R (R Z5577 u29 29) u53 53),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1559,Z6989,Z1559,Z1559⟩,Z2596,Z4342⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5832 u45 45) u53 53),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1791,(R Z7164 u74 74),Z1791,Z1791⟩,(R u119 Z2911 119),(R (R Z4917 u53 53) u84 84)⟩,⟨⟨Z917,(R Z6742 u74 74),Z917,Z917⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z7446 u28 28),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3417,(R (R Z5128 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5499 u53 53),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),Z6858,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2394 126),(R Z7734 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3859⟩,⟨⟨(R u65 Z430 65),(R Z5634 u53 53),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7034 u52 52),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u119 Z2651 119),(R Z4396 u29 29)⟩,⟨⟨(R u71 Z742 71),(R u61 (R Z6023 u52 52) 61),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1902,Z7240,Z1902,Z1902⟩,(R u127 (R u121 Z3055 121) 127),(R Z4976 u29 29)⟩,⟨⟨Z971,(R Z6762 u52 52),Z971,Z971⟩,⟨Z2072,(R Z7491 u28 28),Z2072,Z2072⟩,Z3472,(R (R (R Z5168 u45 45) u53 53) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5243 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6791 u52 52),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2164 108),(R Z7550 u52 52),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3611⟩,⟨⟨(R u7 Z315 7),(R (R Z5527 u29 29) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,Z6912,Z1358,Z1358⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7800,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3963⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5694 u53 53) u100 100),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u65 Z1704 65),(R Z7096 u74 74),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2807 126),Z4526⟩,⟨⟨Z800,(R u61 (R Z6527 u52 52) 61),Z800,Z800⟩,⟨Z1959,Z7300,Z1959,Z1959⟩,Z3319,(R Z5043 u53 53)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5304,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),Z6813,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2274 108),(R Z7616 u52 52),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3689⟩,⟨⟨(R u71 Z332 71),(R (R Z5561 u29 29) u45 45),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1433 90),Z6952,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u121 Z2544 121),(R Z4168 u84 84)⟩,⟨⟨Z650,(R Z5743 u53 53),Z650,Z650⟩,⟨(R Z1759 u100 100),(R Z7138 u74 74),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u119 Z2864 119),Z4666⟩,⟨⟨Z864,Z6726,Z864,Z864⟩,⟨(R u7 Z1986 7),Z7406,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3375,(R (R (R Z5107 u29 29) u45 45) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5448 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1195,(R Z6841 u28 28),Z1195,Z1195⟩,⟨(R Z2345 u125 125),(R Z7694 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3782⟩,⟨⟨(R u71 Z365 71),(R (R Z5582 u29 29) u53 53),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u127 Z1588 127),(R Z6996 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2605,(R Z4355 u53 53)⟩,⟨⟨(R u7 Z707 7),Z5845,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1813 u100 100),Z7181,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2920,Z4926⟩,⟨⟨Z924,Z6748,Z924,Z924⟩,⟨Z2038,Z7454,Z2038,Z2038⟩,Z3425,(R (R Z5136 u84 84) u100 100)⟩⟩,⟨⟨⟨Z247,Z5506,Z247,Z247⟩,⟨(R Z1233 u84 84),Z6866,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2426 u63 63),(R Z7745 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3863⟩,⟨⟨Z458,(R Z5648 u53 53),Z458,Z458⟩,⟨Z1649,(R Z7050 u74 74),Z1649,Z1649⟩,Z2697,(R (R Z4408 u29 29) u53 53)⟩,⟨⟨(R u71 Z749 71),(R u61 (R Z6063 u28 28) 61),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1914,(R Z7250 u28 28),Z1914,Z1914⟩,Z3071,Z4981⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z6771,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2079 u100 100),(R Z7502 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3495,(R (R Z5179 u53 53) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5256 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,Z6797,Z1105,Z1105⟩,⟨Z2207,Z7583,Z2207,Z2207⟩,Z3616⟩,⟨⟨(R u71 Z319 71),(R (R Z5534 u29 29) u45 45),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1369,Z6927,Z1369,Z1369⟩,⟨(R u108 Z2485 108),(R Z7810 u52 52),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z4082⟩,⟨⟨Z599,(R Z5700 u100 100),Z599,Z599⟩,⟨Z1720,(R Z7104 u74 74),Z1720,Z1720⟩,(R u126 Z2815 126),Z4570⟩,⟨⟨(R u1 Z814 1),(R u61 Z6611 61),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,(R Z7355 u28 28),Z1963,Z1963⟩,Z3328,(R Z5051 u53 53)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5420 u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),Z6821,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7633 u28 28),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3710⟩,⟨⟨(R u7 Z337 7),(R Z5566 u29 29),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1487,Z6964,Z1487,Z1487⟩,(R u121 Z2551 121),(R Z4182 u84 84)⟩,⟨⟨Z654,(R Z5770 u53 53),Z654,Z654⟩,⟨Z1763,(R Z7149 u74 74),Z1763,Z1763⟩,(R u127 (R u119 Z2869 119) 127),Z4698⟩,⟨⟨(R u90 Z895 90),(R Z6732 u74 74),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u71 Z2007 71),Z7418,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3384,(R (R Z5112 u29 29) u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5469 u53 53),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1206,(R (R Z6846 u28 28) u52 52),Z1206,Z1206⟩,⟨(R u126 Z2380 126),Z7706,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3823⟩,⟨⟨(R u71 Z369 71),(R (R Z5594 u53 53) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u127 Z1595 127),Z7009,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2612 u122 122),Z4364⟩,⟨⟨(R u7 Z716 7),(R Z5857 u53 53),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1817,(R Z7200 u52 52),Z1817,Z1817⟩,(R u121 Z2957 121),(R Z4962 u53 53)⟩,⟨⟨Z932,Z6753,Z932,Z932⟩,⟨Z2047,Z7465,Z2047,Z2047⟩,Z3441,(R (R Z5144 u53 53) u84 84)⟩⟩,⟨⟨⟨Z270,(R (R Z5513 u29 29) u45 45),Z270,Z270⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6875,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u127 Z2433 127),(R Z7751 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3875⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z5661 u100 100),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7063 u74 74),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2715 u84 84) u100 100),Z4442⟩,⟨⟨(R Z779 u12 12),(R u61 (R Z6195 u28 28) 61),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1923,Z7266,Z1923,Z1923⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4994 u45 45) u100 100)⟩,⟨⟨(R (R Z1049 u29 29) u53 53),(R Z6777 u52 52),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u121 Z2115 121),Z7517,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3512,(R Z5190 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21105 ok21105)
