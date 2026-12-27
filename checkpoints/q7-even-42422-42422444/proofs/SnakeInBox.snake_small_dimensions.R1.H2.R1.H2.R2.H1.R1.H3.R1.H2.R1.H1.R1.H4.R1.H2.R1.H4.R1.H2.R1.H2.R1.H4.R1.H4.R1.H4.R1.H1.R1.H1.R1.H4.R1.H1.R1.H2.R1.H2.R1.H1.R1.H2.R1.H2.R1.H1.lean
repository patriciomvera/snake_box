import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s32373 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 1035944469373550636) (lf 12013887651) (lf 12013887651)) (node (lf 14027448519) (lf 6493884492663606050824) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452495) (lf 118757188763668) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1400971) (lf 119852807651339) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 131948912230452) (lf 3288719399) (lf 3288719399)) (node (lf 16644833497) (lf 7305658325498614562824) (lf 16644833497) (lf 16644833497)) (node (lf 206716307161192) (lf 828753601236353050) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10403111059) (lf 819740897712504856) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 1117009263874195540) (lf 16711622839) (lf 16711622839)) (node (lf 123710025113761) (lf 6493929530858903093260) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277083) (lf 792726999885283370) (lf 3277083) (lf 3277083))) (node (node (lf 2214830093) (lf 819740897712701468) (lf 2214830093) (lf 2214830093)) (node (lf 125908377182341) (lf 1103469878763061256) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 675621314945531924) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 936857581124190278) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 123151744958475) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 1053962166686400556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 132506252353743) (lf 666607518621007880) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 738672809240461334) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 647215) (lf 136348770959412) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 1035953265466703924) (lf 12819226791) (lf 12819226791)) (node (lf 999920078253867210) (lf 999900281473581064) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1720444884563640414) (lf 101165808025632) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85771907383428) (lf 139646432804888) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216672799) (lf 9150666041026793046100) (lf 69823216672799) (lf 69823216672799)) (node (lf 7181459491) (lf 7674584201973245181964) (lf 7181459491) (lf 7181459491)) (node (lf 3326247) (lf 104465953521726) (lf 3326247) (lf 3326247))) (node (node (lf 2214846487) (lf 9371765730346996776988) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177349128326) (lf 134699570495500) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545428901930) (lf 7674584206371291693076) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3514795) (lf 122060287049822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 85767678558219) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 1117019159478976556) (lf 11879620745) (lf 11879620745)) (node (lf 14295916691) (lf 6051225685288554807304) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 792716004769005590) (lf 2007267) (lf 2007267))) (node (node (lf 7600842271574581133446) (lf 119852807929867) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174686353) (lf 9150539923744552026166) (lf 16174686353) (lf 16174686353)) (node (lf 69825498701903) (lf 8191246156226359771144) (lf 69825498701903) (lf 69825498701903)) (node (lf 3318163) (lf 7674593222366639472676) (lf 3318163) (lf 3318163))) (node (node (lf 100615985488019) (lf 1053958868151468056) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819308721) (lf 1117021358502264918) (lf 12819308721) (lf 12819308721)) (node (lf 130307497681093) (lf 7305703363693911605260) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162431) (lf 999913478834339920) (lf 3162431) (lf 3162431))) (node (node (lf 12819095703) (lf 8486529180390187106332) (lf 12819095703) (lf 12819095703)) (node (lf 7181393995) (lf 134704671260708) (lf 7181393995) (lf 7181393995)) (node (lf 16175177963) (lf 792714905257377812) (lf 16175177963) (lf 16175177963)) (lf 3506539))) (node (node (node (lf 1122439) (lf 119852807585803) (lf 1122439) (lf 1122439)) (node (lf 15772016811) (lf 1116992771199516724) (lf 15772016811) (lf 15772016811)) (node (lf 9003002018649834406084) (lf 7453205256490795139080) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147479) (lf 972886381230080022) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 1080987064931844192) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 9371954895824997842998) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708908190) (lf 6124985642184786214924) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244303) (lf 909828290939273254) (lf 3244303) (lf 3244303))) (node (node (lf 10404368998033204142090) (lf 1053968763756265496) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 13624729795) (lf 8855473108646722584676) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 909804097522712588) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260747) (lf 891820485338775620) (lf 3260747) (lf 3260747))) (node (node (lf 15100813471) (lf 136347495333932) (lf 15100813471) (lf 15100813471)) (node (lf 1495239061718728716) (lf 16443179112) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 110621361578709332299202606) (lf 882786897804951572) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 85770966892568) (lf 286731) (lf 286731)) (node (lf 29140078338083) (lf 1144030862041055276) (lf 29140078338083) (lf 29140078338083)) (node (lf 14966972619) (lf 630578721601978376) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762365821102) (lf 828750302432985110) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3020136461) (lf 125353654517812) (lf 3020136461) (lf 3020136461)) (node (lf 4228243499) (lf 1026940568519524404) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 8781397851398063046664) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905775325369) (lf 891797395594592282) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161240211) (lf 1053928081825431576) (lf 14161240211) (lf 14161240211)) (node (lf 12819259547) (lf 9371927890719907987540) (lf 12819259547) (lf 12819259547)) (node (lf 123709622460577) (lf 675616916899020812) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522845) (lf 909820590197129258) (lf 3522845) (lf 3522845))) (node (node (lf 88521223397517) (lf 1008892084880834588) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276495052932) (lf 1103496267042521096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032807) (lf 693635713455046676) (lf 8121032807) (lf 8121032807)) (node (lf 3391835) (lf 1071965570348154950) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 136348502523928) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 1026943867054456876) (lf 15503515811) (lf 15503515811)) (node (lf 131955422773392) (lf 6272568599774962565128) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507124990160) (lf 828753600967917590) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1302673) (lf 981884780365135883) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 1144039658134208564) (lf 1450033) (lf 1450033)) (node (lf 999919527894007962) (lf 7305766411889671651336) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204310388959) (lf 882793494874718240) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 954848892909928580) (lf 119852807651352) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732696719070564040734) (lf 1026940568519524438) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789603) (lf 6494001588452941152268) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 118760410644548) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 8855392004271011168284) (lf 4228112411) (lf 4228112411)) (node (lf 7047094343) (lf 134700107366420) (lf 7047094343) (lf 7047094343)) (node (lf 130307900334283) (lf 828753600833699860) (lf 130307900334283) (lf 130307900334283)) (lf 3457381))) (node (node (node (lf 13221568645) (lf 1053928081825431563) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 1144042956669141036) (lf 96768164659336) (lf 96768164659336)) (node (lf 46734814781461) (lf 828747002958528520) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 936849887629803542) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 125351037157387) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 1035927976699150390) (lf 3691405347) (lf 3691405347)) (node (lf 69825364418591) (lf 909801898499457032) (lf 69825364418591) (lf 69825364418591)) (node (lf 3547567) (lf 792723701350400036) (lf 3547567) (lf 3547567))) (node (node (lf 100066162565254) (lf 119852807929880) (lf 100066162565254) (lf 100066162565254)) (node (lf 104465954111648) (lf 8855446081551400173658) (lf 104465954111648) (lf 104465954111648)) (node (lf 1099008066820260004) (lf 792710507210866700) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3350935) (lf 122058139566174) (lf 3350935) (lf 3350935))) (node (node (lf 18144022470681) (lf 9150638988642703196188) (lf 18144022470681) (lf 18144022470681)) (node (lf 129207314800843) (lf 1103489671985922086) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 891813891221798932) (lf 1957999) (lf 1957999)) (lf 3342703))) (node (node (node (lf 1122313) (lf 128649974349835) (lf 1122313) (lf 1122313)) (node (lf 3288703019) (lf 1008922871206674484) (lf 3288703019) (lf 3288703019)) (node (lf 52232641372183) (lf 720650714149552136) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 972888580253368342) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027071633) (lf 1053967664244621323) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 8634112154473037873206) (lf 105015777091751) (lf 105015777091751)) (node (lf 1144036915530023070) (lf 7010429357724455305228) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195157) (lf 101166210678822) (lf 3195157) (lf 3195157))) (node (node (lf 10537361555) (lf 85765396987932) (lf 10537361555) (lf 10537361555)) (node (lf 15235375299) (lf 9150639028225121796196) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 118756651892748) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440973) (lf 8191291225207982391364) (lf 3440973) (lf 3440973))) (node (node (lf 15100813457) (lf 981884780365135916) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 134703328591940) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 8191246162823429537812) (lf 132507192090831) (lf 132507192090831)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060122648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 126450683002924) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040845519) (lf 6493920521460625080328) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913489) (lf 972865490508840982) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 702640716170477700) (lf 128651921014836) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449600047) (lf 1117012562409111604) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224209946) (lf 7305703361494888349704) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 136905573990584) (lf 747685506053357600) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 46731190542357) (lf 3490021400) (lf 46731190542357) (lf 46731190542357)) (node (lf 12752142490) (lf 8855464092651374805076) (lf 12752142490) (lf 12752142490)) (node (lf 1013431976446263456) (lf 828750301761896460) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277089) (lf 882802290967740464) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682645) (lf 1080949679992504348) (lf 121506840682645) (lf 121506840682645)) (node (lf 5839052867) (lf 1103466580496564236) (lf 5839052867) (lf 5839052867)) (node (lf 8121098345) (lf 7674566191972782178324) (lf 8121098345) (lf 8121098345)) (node (lf 3162463) (lf 999910174930747466) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1089541) (lf 85771235459100) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1117015860944044076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 7231799291609604079624) (lf 1728595) (lf 1728595)) (node (lf 132506990543024) (lf 747680008495218710) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1433739) (lf 1053942377423388726) (lf 1433739) (lf 1433739)) (node (lf 11216124826914795126800) (lf 1144040757645852724) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101305045) (lf 7674728314962298044424) (lf 15101305045) (lf 15101305045)) (node (lf 140204243271902) (lf 972886381901168672) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 47830433718291) (lf 128649974415384) (lf 47830433718291) (lf 47830433718291)) (node (lf 2089151) (lf 1117012562409111638) (lf 2089151) (lf 2089151)) (node (lf 15772442819) (lf 7674593209172499939340) (lf 15772442819) (lf 15772442819)) (node (lf 3211569) (lf 936857586492899398) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 1026906483659030556) (lf 6375858207) (lf 6375858207)) (node (lf 5436383241) (lf 1103475377529241626) (lf 5436383241) (lf 5436383241)) (node (lf 131407411962027) (lf 6494019607249497178132) (lf 131407411962027) (lf 131407411962027)) (lf 3424615))) (node (node (node (lf 11074183301) (lf 3490021383) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 954863182198259764) (lf 1400875) (lf 1400875)) (node (lf 186922681532436) (lf 7674539163777948139528) (lf 186922681532436) (lf 186922681532436)) (node (lf 1728691) (lf 972881983183503382) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 136348502523990) (lf 5435957257) (lf 5435957257)) (node (lf 1466531) (lf 1144014369366655030) (lf 1466531) (lf 1466531)) (node (lf 123710025195727) (lf 999917873659625480) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227913) (lf 891802893152731172) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 1008926169741606936) (lf 18143619768329) (lf 18143619768329)) (node (lf 12349472928) (lf 8855473103149164445786) (lf 12349472928) (lf 12349472928)) (node (lf 1892455) (lf 936849886958714892) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 882809987549134910) (lf 3260743) (lf 3260743))) (node (node (lf 53328528744465) (lf 116553870114860) (lf 53328528744465) (lf 53328528744465)) (node (lf 1053962173398212746) (lf 1103478677137915946) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856929839) (lf 101165002719252) (lf 62129856929839) (lf 62129856929839)) (lf 3457393))) (node (node (node (lf 79174032212100) (lf 136348770959404) (lf 79174032212100) (lf 79174032212100)) (node (lf 3020251149) (lf 1080980466318344244) (lf 3020251149) (lf 3020251149)) (node (lf 12618104422856248672278) (lf 828752500516749320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114800375) (lf 8191291199919214952470) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 1144039658134208523) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 8855491097756464660534) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520556818464) (lf 7674512144379207122956) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211543) (lf 882796793409601574) (lf 3211543) (lf 3211543))) (node (node (lf 14698111123) (lf 981870486713892892) (lf 14698111123) (lf 14698111123)) (node (lf 5704818755) (lf 9150666050922397696102) (lf 5704818755) (lf 5704818755)) (node (lf 131407143297191) (lf 6493929535256949604372) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 1071975471724216388) (lf 3375445) (lf 3375445))) (node (node (lf 2885984291) (lf 1053942375476805676) (lf 2885984291) (lf 2885984291)) (node (lf 7449747535) (lf 1103512763877933126) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058031) (lf 972888580119150612) (lf 132507192058031) (lf 132507192058031)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 9060401176) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 139646433148972) (lf 1368103) (lf 1368103)) (node (lf 794705) (lf 7453151213295266594824) (lf 794705) (lf 794705)) (node (lf 1657386792662138960) (lf 7231862349700968775702) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 253969) (lf 131950724382772) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 1053965465221333044) (lf 16040468655) (lf 16040468655)) (node (lf 121510733373595) (lf 891813890416492552) (lf 121510733373595) (lf 121510733373595)) (node (lf 16376496348) (lf 891813892027105312) (lf 16376496348) (lf 16376496348))) (node (node (lf 83418980732527781374738436) (lf 125351036813336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 434205) (lf 8855473099850629562452) (lf 434205) (lf 434205)) (node (lf 7181475939) (lf 6125057699778824273932) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 8191264192615101841456) (lf 3211559) (lf 3211559))) (node (node (lf 990878240020267148) (lf 819740899860201500) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 113263053914246) (lf 134702523580428) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076604459) (lf 6272631656766815633428) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408225) (lf 1071975472529522768) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630585349) (lf 819740897712504843) (lf 4630585349) (lf 4630585349)) (node (lf 12416589991) (lf 1117018059967332396) (lf 12416589991) (lf 12416589991)) (node (lf 6107586627) (lf 972859992011096072) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 7231916392896497319958) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 981901273039798283) (lf 1695879) (lf 1695879)) (node (lf 16174686383) (lf 1117024657037197364) (lf 16174686383) (lf 16174686383)) (node (lf 1826911) (lf 8781532959386884407304) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 936836690403262496) (lf 3195139) (lf 3195139))) (node (node (lf 47832446984211) (lf 954863182198259736) (lf 47832446984211) (lf 47832446984211)) (node (lf 17114325151) (lf 1053968763756265558) (lf 17114325151) (lf 17114325151)) (node (lf 1603338648727339076) (lf 7453250294686092181516) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391797) (lf 1071965575314260038) (lf 3391797) (lf 3391797))) (node (node (lf 14966595743) (lf 8486484144393913319452) (lf 14966595743) (lf 14966595743)) (node (lf 1477224662940811272) (lf 1103475378200330276) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 1071986469458690218) (lf 7231916391796985692180) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3359083))) (node (node (node (lf 73735) (lf 100064886702124) (lf 73735) (lf 73735)) (node (lf 10994736874783114616842) (lf 1026920777309929524) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 121510599237829) (lf 6125039683181291503624) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007253) (lf 882787997316579350) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 1026940568519524363) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 8634058111277509328950) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140202833862815) (lf 5534689831825006821388) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260685) (lf 828759099599880230) (lf 3260685) (lf 3260685))) (node (node (lf 1261025489527668744) (lf 1144037459110920216) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 13356277955) (lf 9150612004428334268512) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 7453376395475658784780) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408201) (lf 118760007335998) (lf 3408201) (lf 3408201))) (node (node (lf 10625756950164884619280) (lf 125351036878892) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5436432397) (lf 134703329247300) (lf 5436432397) (lf 5436432397)) (node (lf 69826438324327) (lf 7305793440084505690132) (lf 69826438324327) (lf 69826438324327)) (lf 3391859))) (node (node (node (lf 352267) (lf 116557292929076) (lf 352267) (lf 352267)) (node (lf 3020201997) (lf 123151745466420) (lf 3020201997) (lf 3020201997)) (node (lf 136354476007636) (lf 8781388844198808289288) (lf 136354476007636) (lf 136354476007636)) (node (lf 17114783927) (lf 118757322981398) (lf 17114783927) (lf 17114783927))) (node (node (lf 5570224147) (lf 1117021359777448042) (lf 5570224147) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 9372026953419035902006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025212113) (lf 8781316788803793485836) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490073) (lf 891803992664358950) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236557) (lf 1053928081825562652) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778691653) (lf 9372063014101892137072) (lf 6778691653) (lf 6778691653)) (node (lf 1108012517094375590) (lf 7453160227091591118868) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490133) (lf 909835983359918150) (lf 3490133) (lf 3490133))) (node (node (lf 12013838499) (lf 116554004594732) (lf 12013838499) (lf 12013838499)) (node (lf 6375989319) (lf 5460866824533992112136) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994831) (lf 972891878654083092) (lf 131407411994831) (lf 131407411994831)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 9059893259) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 1053958868151468076) (lf 15235113123) (lf 15235113123)) (node (lf 14966989007) (lf 828739306377019400) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762366017742) (lf 999880488116797460) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1663115) (lf 123151745187851) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 136347495612468) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007636) (lf 7453232278088559411208) (lf 136354476007636) (lf 136354476007636)) (node (lf 206716307161192) (lf 882806692369694746) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013723795) (lf 85767678558232) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 1144030862041071700) (lf 16711622839) (lf 16711622839)) (node (lf 123709890961617) (lf 7305586270103599759372) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293467) (lf 882806693443436586) (lf 3293467) (lf 3293467))) (node (node (lf 1946329101) (lf 954848888547082268) (lf 1946329101) (lf 1946329101)) (node (lf 125358554259650) (lf 134702523547656) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047274597) (lf 8781325800401094754324) (lf 7047274597) (lf 7047274597)) (node (lf 3473751) (lf 999917877820375110) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1204363) (lf 125353386082328) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1080983764853276716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 132506252353681) (lf 8781316786604770230280) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107185) (lf 8781388851895389683734) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81605370723245044590002182) (lf 139646432870407) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1053967664244621364) (lf 16040452263) (lf 16040452263)) (node (lf 999920078253867162) (lf 101164197412872) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1720444884563640382) (lf 7305766425083811184672) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954848892909928580) (lf 100059182432280) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1432179319744348190) (lf 9372026969911710318676) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15504023779) (lf 972867688861040652) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 891820490707484740) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 8412670146501176623132) (lf 4228128799) (lf 4228128799)) (node (lf 5436399685) (lf 1103472078591655956) (lf 5436399685) (lf 5436399685)) (node (lf 1630361895557480490) (lf 738671709728833556) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3375461) (lf 130856380121192) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9463472261) (lf 981870486713761803) (lf 9463472261) (lf 9463472261)) (node (lf 12416491657) (lf 1144040757645852716) (lf 12416491657) (lf 12416491657)) (node (lf 14698569923) (lf 6125012661583527231496) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 8781442895090918227990) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 123154362794070) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 981884780365398070) (lf 16174686353) (lf 16174686353)) (node (lf 69825498701855) (lf 891787499989942280) (lf 69825498701855) (lf 69825498701855)) (node (lf 3449251) (lf 972870989006585892) (lf 3449251) (lf 3449251))) (node (node (lf 819742003734659206) (lf 1080980466318344216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819308705) (lf 1117024657037197398) (lf 12819308705) (lf 12819308705)) (node (lf 125909316706469) (lf 7453277316283856453644) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 114361558171728) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 8855464061865049227292) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 134701181108260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 8781442893991406600212) (lf 15906726117) (lf 15906726117)) (lf 3162479))) (node (node (node (lf 1237127) (lf 123151745122315) (lf 1237127) (lf 1237127)) (node (lf 15771984035) (lf 1144014369366392884) (lf 15771984035) (lf 15771984035)) (node (lf 9003002018649834406036) (lf 7674566185375712411656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 8191246163922941165590) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 1117015861950873696) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 8634103147273783115830) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1144037465621479582) (lf 6272559594774731063308) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260687) (lf 936849888703545382) (lf 3260687) (lf 3260687))) (node (node (lf 10404368998033136959498) (lf 1080990361923141656) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161600707) (lf 9150621013826612281444) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 8191291194421656813580) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342667) (lf 8781541999571487998020) (lf 3342667) (lf 3342667))) (node (node (lf 10805813393) (lf 139646432870444) (lf 10805813393) (lf 10805813393)) (node (lf 182524299526156) (lf 1103490773510832196) (lf 182524299526156) (lf 182524299526156)) (node (lf 110621361574202983892762670) (lf 7453376399873705295892) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3375481)))) (node (node (node (node (lf 548875) (lf 85763786211339) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 119852807929900) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040714443) (lf 5534689829625983565832) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762097385646) (lf 7231844335302459260950) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 80999653353768227677749252) (lf 126452897726516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1035947767908483124) (lf 7449468971) (lf 7449468971)) (node (lf 50033349713947) (lf 6494019600652427411464) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905708437720) (lf 7305649331493499338784) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7748434236364146507923) (lf 1080949679992307736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819194011) (lf 8855446078252865290324) (lf 12819194011) (lf 12819194011)) (node (lf 1013431976714764496) (lf 6272586616372495335436) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178785) (lf 891813893100847152) (lf 3178785) (lf 3178785))) (node (node (lf 121506840682651) (lf 1026906483658752028) (lf 121506840682651) (lf 121506840682651)) (node (lf 1026937276495052932) (lf 134704671031304) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642341) (lf 828750302298767380) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440987) (lf 972891882277961802) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 136347495104523) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 1035951066443415596) (lf 15503581351) (lf 15503581351)) (node (lf 1080987069898670224) (lf 6493929528659879837704) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124990128) (lf 7305658333195195957270) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433745) (lf 1008906378532012043) (lf 1433745) (lf 1433745)) (node (lf 62125695688749) (lf 1053968763756265524) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101305051) (lf 972881982243979272) (lf 15101305051) (lf 15101305051)) (node (lf 140204310388927) (lf 8781532972581023940640) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 116558702747780) (lf 123151745187864) (lf 116558702747780) (lf 116558702747780)) (node (lf 1564855) (lf 1035947767908483158) (lf 1564855) (lf 1564855)) (node (lf 15772475619) (lf 828753600296828940) (lf 15772475619) (lf 15772475619)) (node (lf 3375405) (lf 999906881764573252) (lf 3375405) (lf 3375405))) (node (node (lf 6375596059) (lf 9150539909450900865052) (lf 6375596059) (lf 6375596059)) (node (lf 5436399625) (lf 1103478675795738646) (lf 5436399625) (lf 5436399625)) (node (lf 130307900334251) (lf 7305658332095684329492) (lf 130307900334251) (lf 130307900334251)) (lf 3506533))) (node (node (node (lf 10000375941) (lf 1116978477548142603) (lf 10000375941) (lf 10000375941)) (node (lf 101166211170440) (lf 1117024657037197356) (lf 101166211170440) (lf 101166211170440)) (node (lf 186922681647172) (lf 7010456377123196321800) (lf 186922681647172) (lf 186922681647172)) (node (lf 2023603) (lf 118759605059606) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 126452897726550) (lf 5435957261) (lf 5435957261)) (node (lf 1499315) (lf 1053942375477067830) (lf 1499315) (lf 1499315)) (node (lf 105784551419033653416149022) (lf 972891877848776712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3383707) (lf 882806693040783396) (lf 3383707) (lf 3383707))) (node (node (lf 819742003734659206) (lf 123151745466392) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12752191664) (lf 9150593986731289870426) (lf 12752191664) (lf 12752191664)) (node (lf 1099004218327990436) (lf 882806691430170636) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3547567) (lf 1071978769453793374) (lf 3547567) (lf 3547567))) (node (node (lf 53328528793625) (lf 9150666010240467468316) (lf 53328528793625) (lf 53328528793625)) (node (lf 129207314768067) (lf 1103490771497566246) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 936849887495585812) (lf 62129856929895) (lf 62129856929895)) (lf 3375473))) (node (node (node (lf 1677795333) (lf 131948911886347) (lf 1677795333) (lf 1677795333)) (node (lf 26941055131661) (lf 1026937269984591924) (lf 26941055131661) (lf 26941055131661)) (node (lf 65427317907479) (lf 8781370829800298774536) (lf 65427317907479) (lf 65427317907479)) (node (lf 7986798679) (lf 8191264178321450680342) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 1080989262411497483) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 8855473083357955145782) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 1071957877524906022) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 819740897712635932) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 9150666049822886068324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 999876090070286348) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 936856481612562500) (lf 3457357) (lf 3457357))) (node (node (lf 1008894837821505680) (lf 1008906378532012076) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436465227) (lf 1103496271203270726) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090799) (lf 891794097059708948) (lf 132507192090799) (lf 132507192090799)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 9328558104) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 128649974693932) (lf 15369281699) (lf 15369281699)) (node (lf 1712209) (lf 828743704423596040) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 720658410730946582) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 79174300680324) (lf 128649974415371) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879702699) (lf 1144034160575987764) (lf 11879702699) (lf 11879702699)) (node (lf 1558295504352788506) (lf 972874285662470152) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2007277) (lf 7305676353091263610912) (lf 2007277) (lf 2007277))) (node (node (lf 46732801155093) (lf 116553870049304) (lf 46732801155093) (lf 46732801155093)) (node (lf 12752076954) (lf 9150611997831264501844) (lf 12752076954) (lf 12752076954)) (node (lf 1013430876934635680) (lf 7305631306099873546252) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293473) (lf 7674737344151785357360) (lf 3293473) (lf 3293473))) (node (node (lf 720662262378037388) (lf 1116978477548339228) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5839118407) (lf 1103472078054785036) (lf 5839118407) (lf 5839118407)) (node (lf 13282196226605860044900) (lf 972865490374623252) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3318163) (lf 1071967769371410506) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 85770967089180) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 1144037459110920236) (lf 11879637157) (lf 11879637157)) (node (lf 5839167571) (lf 7305586267904576503816) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 8781397859094644441110) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 1053942375476805643) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795126800) (lf 1080992560946430004) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101304989) (lf 972885280778911752) (lf 15101304989) (lf 15101304989)) (node (lf 140204243271870) (lf 8191246169420499304480) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 30238650343447) (lf 131948911951896) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292335) (lf 1117015860944044118) (lf 12819292335) (lf 12819292335)) (node (lf 15772442787) (lf 747674510937079820) (lf 15772442787) (lf 15772442787)) (node (lf 3244337) (lf 118760544862278) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 1035913683047989276) (lf 10805829787) (lf 10805829787)) (node (lf 7046995977) (lf 1103492969715548186) (lf 7046995977) (lf 7046995977)) (node (lf 131407411765419) (lf 7453250299084138692628) (lf 131407411765419) (lf 131407411765419)) (lf 3457383))) (node (node (node (lf 13221666949) (lf 3490021387) (lf 13221666949) (lf 13221666949)) (node (lf 58827026571307) (lf 100061329932340) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311307530437) (lf 972862191034384392) (lf 119311307530437) (lf 119311307530437)) (node (lf 1108019663920054450) (lf 7305793441184017317910) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288604689) (lf 136347495612427) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 8265123229802647207990) (lf 1466515) (lf 1466515)) (node (lf 140202833862875) (lf 118756383457288) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260681) (lf 118758262505508) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 1035947767908483096) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 9150639022727563657306) (lf 1597507) (lf 1597507)) (node (lf 57731273482279) (lf 101164465848332) (lf 57731273482279) (lf 57731273482279)) (node (lf 3293511) (lf 7674737351848366751806) (lf 3293511) (lf 3293511))) (node (node (lf 10625473221738958618640) (lf 5771788332) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1053962173196812426) (lf 134704671309866) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826572574823) (lf 1071957876316946452) (lf 69826572574823) (lf 69826572574823)) (lf 3482023))) (node (node (node (lf 1138699) (lf 139646432804871) (lf 1138699) (lf 1138699)) (node (lf 3288703013) (lf 1117009263874179124) (lf 3288703013) (lf 3288703013)) (node (lf 12618104419007622332438) (lf 7305649318299359805448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130791) (lf 936831192845123606) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 1053968765970890854) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 9150639002936354357302) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457250336) (lf 972858892767887372) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227927) (lf 7453376409769309945894) (lf 3227927) (lf 3227927))) (node (node (lf 8043492070650799079562) (lf 1008892084880769052) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021443) (lf 9372063008604333998182) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108016365720846534) (lf 828744804740546580) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391829) (lf 999906876395864132) (lf 3391829) (lf 3391829))) (node (node (lf 2886000675) (lf 1080963973643681836) (lf 2886000675) (lf 2886000675)) (node (lf 5302214727) (lf 134704671621200) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735759) (lf 8191264177221939052564) (lf 140203907735759) (lf 140203907735759)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 119855827861528) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 1008926169741606956) (lf 30239724199971) (lf 30239724199971)) (node (lf 925777) (lf 7674512142180183867400) (lf 925777) (lf 925777)) (node (lf 1657386792662138928) (lf 7305649325995941199894) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 647185) (lf 136347495333895) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 1080987063388209204) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066907) (lf 909828288926007304) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 936849888300892192) (lf 2089087) (lf 2089087))) (node (node (lf 83418980840616371454885892) (lf 128649974349848) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 368669) (lf 9150621005030519259220) (lf 368669) (lf 368669)) (node (lf 6778806339) (lf 6272631652368769122316) (lf 6778806339) (lf 6778806339)) (node (lf 3227943) (lf 972891880533131312) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489035404) (lf 8412535038512355262492) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1035941177349128326) (lf 1103489670241091596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830516477995) (lf 6493992585651732906004) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440993) (lf 999913473465630800) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 954848891969896476) (lf 1409392645) (lf 1409392645)) (node (lf 11879637129) (lf 1144039658134208556) (lf 11879637129) (lf 11879637129)) (node (lf 6107586579) (lf 8191029983444245594120) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 7305703369191469744150) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 1026937272333533268) (lf 1433759) (lf 1433759)) (node (lf 16174686383) (lf 1144046255204073524) (lf 16174686383) (lf 16174686383)) (node (lf 53332690034775) (lf 7453376393276635529224) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227907) (lf 118757994070048) (lf 3227907) (lf 3227907))) (node (node (lf 84022336846697872777953286) (lf 1053942375476805656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17114325175) (lf 1080990361923141718) (lf 17114325175) (lf 17114325175)) (node (lf 1603338648727339044) (lf 7674611223571009454092) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359031) (lf 936859785516154954) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 9150566931048665137180) (lf 10671579287) (lf 10671579287)) (node (lf 1477237857751449608) (lf 1103478676735262756) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1071986469458493610) (lf 7305703368091958116372) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3391851))) (node (node (node (lf 188423) (lf 116553870049287) (lf 188423) (lf 188423)) (node (lf 10994736873683535806474) (lf 1035927976698888244) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510599237781) (lf 828750301493461000) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 8781532967083465801750) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 1117012562409111563) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 140202699612367) (lf 5682263784414951669772) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293453) (lf 855785095410728998) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1080989262411497496) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 9150639026026098540640) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 7674737324360576057356) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457353) (lf 7674737355146901635140) (lf 3457353) (lf 3457353))) (node (node (lf 10625756950164750401552) (lf 126450682724396) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5033730061) (lf 134703463465030) (lf 5033730061) (lf 5033730061)) (node (lf 69826438324303) (lf 7453367392674450538516) (lf 69826438324303) (lf 69826438324303)) (lf 3424627))) (node (node (node (lf 614411) (lf 116553870114827) (lf 614411) (lf 614411)) (node (lf 11068262641749675245580) (lf 125351037157428) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15034163412) (lf 6272640657369000624136) (lf 15034163412) (lf 15034163412)) (node (lf 16577781943) (lf 999881587628425238) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 1144042956669141003) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 981901273039814740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025212065) (lf 5903633720499123699724) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522841) (lf 909818391173873702) (lf 3522841) (lf 3522841))) (node (node (lf 15944730714125) (lf 1080949679992438812) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778691653) (lf 1103458883646619656) (lf 6778691653) (lf 6778691653)) (node (lf 1108016365720617126) (lf 7674521155976508391444) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539285) (lf 8781560015069509140550) (lf 3539285) (lf 3539285))) (node (node (lf 15235063971) (lf 981901273039798316) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 5534653800828964536328) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994799) (lf 8191291198819703324692) (lf 131407411994799) (lf 131407411994799)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 9060122635) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 1080980466318344236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040730831) (lf 7305541231908302716936) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762366017710) (lf 1071938082557460500) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1155085) (lf 123154631229492) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 139646433148980) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 7674593206973476683784) (lf 1794139) (lf 1794139)) (node (lf 25233924214) (lf 936849887898239002) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161207443) (lf 1026906483658555416) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 8265123246295321624660) (lf 2039993) (lf 2039993)) (node (lf 123709890961569) (lf 7674521151578461880332) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326235) (lf 891813892698193962) (lf 3326235) (lf 3326235))) (node (node (lf 10477894764999764770828) (lf 85767678754844) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 116561454579844) (lf 1103489669972656136) (lf 116561454579844) (lf 116561454579844)) (node (lf 66528037642343) (lf 7305604288900155785236) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490135) (lf 118760544206918) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335435) (lf 126452897726488) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 1117012562409111596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 131956429430990) (lf 5682272789415183171592) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507191877809) (lf 6272640665065582018582) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187979) (lf 139646432870411) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 1080989262411497524) (lf 16040583343) (lf 16040583343)) (node (lf 999920078253801626) (lf 1071957875511640072) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1720444884563509310) (lf 855771897110446112) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 116558702747794) (lf 116553870114840) (lf 116558702747794) (lf 116558702747794)) (node (lf 1432213954964602910) (lf 9372062998708729348180) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15772459235) (lf 738667311682322444) (lf 15772459235) (lf 15772459235)) (node (lf 3195179) (lf 909834889216999492) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 8486457122796149047324) (lf 6375612447) (lf 6375612447)) (node (lf 7047012421) (lf 1103478675661520916) (lf 7047012421) (lf 7047012421)) (node (lf 131407546245323) (lf 8781388850795878055956) (lf 131407546245323) (lf 131407546245323)) (lf 3391845))) (node (node (node (lf 10000343173) (lf 1008892084880637963) (lf 10000343173) (lf 10000343173)) (node (lf 12416589961) (lf 1080992560946429996) (lf 12416589961) (lf 12416589961)) (node (lf 14698569875) (lf 6272586614173472079880) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 882806692101259286) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 123151745466379) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1008906378532274230) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 8781541966586139164680) (lf 69825364451415) (lf 69825364451415)) (node (lf 3482023) (lf 765702103586127908) (lf 3482023) (lf 3482023))) (node (node (lf 86871553228934) (lf 1117009263874179096) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819243169) (lf 1144046255204073558) (lf 12819243169) (lf 12819243169)) (node (lf 130307497435301) (lf 7674638245168773726220) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277119) (lf 122060287705182) (lf 3277119) (lf 3277119))) (node (node (lf 14966841503) (lf 9371972895929856196636) (lf 14966841503) (lf 14966841503)) (node (lf 120410416439491) (lf 1103478676869480486) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177957) (lf 855785094202769428) (lf 16175177957) (lf 16175177957)) (lf 3285391))) (node (node (node (lf 1368199) (lf 125351036813323) (lf 1368199) (lf 1368199)) (node (lf 1053937981793255562) (lf 116554004594740) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9003002017000365523092) (lf 972865489569316872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800679) (lf 891795196571336726) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940553) (lf 1117015860944044043) (lf 14026940553) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 9150611981338590085174) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9371954918371161129118) (lf 6493920523659648335884) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293455) (lf 118759605190694) (lf 3293455) (lf 3293455))) (node (node (lf 10671595675) (lf 1117021358502264856) (lf 10671595675) (lf 10671595675)) (node (lf 15235342531) (lf 9371981942711529554020) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 936825695286984716) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375437) (lf 972888583340376132) (lf 3375437) (lf 3375437))) (node (node (lf 123705863938193) (lf 954863182198259756) (lf 123705863938193) (lf 123705863938193)) (node (lf 182523896823820) (lf 1103496271069052996) (lf 182523896823820) (lf 182523896823820)) (node (lf 132507192090855) (lf 7674737328758622568468) (lf 132507192090855) (lf 132507192090855)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 85771235328024) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 123151745466412) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 5682263782215928414216) (lf 14966972615) (lf 14966972615)) (node (lf 9372022478413690945710) (lf 7305631311597431685142) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 86321394720901) (lf 126450682724363) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228243495) (lf 1053962166686400564) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275530) (lf 828755799051681800) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 136905708437688) (lf 828753601639006240) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1220629) (lf 1116978477548142616) (lf 1220629) (lf 1220629)) (node (lf 12013887643) (lf 9371954912317672259668) (lf 12013887643) (lf 12013887643)) (node (lf 1013431976714764448) (lf 7305604284502109274124) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211553) (lf 101166881767472) (lf 3211553) (lf 3211553))) (node (node (lf 86322065875085) (lf 1035913683047710748) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358554259588) (lf 134699302060040) (lf 125358554259588) (lf 125358554259588)) (node (lf 7584161893) (lf 7231844334202947633172) (lf 7584161893) (lf 7584161893)) (node (lf 3473755) (lf 8191291228506517274698) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 139647037456408) (lf 1597603) (lf 1597603)) (node (lf 15503646887) (lf 1053965465221333036) (lf 15503646887) (lf 15503646887)) (node (lf 1080987069898670224) (lf 828744803935240200) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919390896) (lf 7674593214670058078230) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695889) (lf 1026920777309929483) (lf 1695889) (lf 1695889)) (node (lf 62125695672337) (lf 1080990361923141684) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832853205) (lf 855758702970912776) (lf 14832853205) (lf 14832853205)) (node (lf 140204310257855) (lf 7453376406470775062560) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1237015) (lf 125351036878872) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 1053962166686400598) (lf 1564847) (lf 1564847)) (node (lf 15504007363) (lf 7305658327697637818380) (lf 15504007363) (lf 15504007363)) (node (lf 3506477) (lf 107764488405060) (lf 3506477) (lf 3506477))) (node (node (lf 4228112407) (lf 9371900838335818137628) (lf 4228112407) (lf 4228112407)) (node (lf 7047012361) (lf 1103489670912180246) (lf 7047012361) (lf 7047012361)) (node (lf 130307900137643) (lf 747678908983590932) (lf 130307900137643) (lf 130307900137643)) (lf 3359079))) (node (node (node (lf 11074117765) (lf 1116978478823964700) (lf 11074117765) (lf 11074117765)) (node (lf 101166882275464) (lf 1144046255204073516) (lf 101166882275464) (lf 101166882275464)) (node (lf 186922681647124) (lf 7305604282303086018568) (lf 186922681647124) (lf 186922681647124)) (node (lf 1859795) (lf 999900282413105174) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 128649974693899) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 1080963973643943990) (lf 12282388643) (lf 12282388643)) (node (lf 105785658228184424395685918) (lf 8191291192222633558024) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178761) (lf 891813892295540772) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768341) (lf 128649974693912) (lf 18143619768341) (lf 18143619768341)) (node (lf 12752191648) (lf 8855464095949909688410) (lf 12752191648) (lf 12752191648)) (node (lf 9003074083391570215076) (lf 891813890684928012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 130854232637544) (lf 3211591) (lf 3211591))) (node (node (lf 18143888220177) (lf 9372062967922403770396) (lf 18143888220177) (lf 18143888220177)) (node (lf 981897982089117834) (lf 134701315325990) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826572574827) (lf 118759605043220) (lf 69826572574827) (lf 69826572574827)) (lf 3408241))) (node (node (node (lf 1677860873) (lf 131950724382764) (lf 1677860873) (lf 1677860873)) (node (lf 3020251173) (lf 1035944469373550644) (lf 3020251173) (lf 3020251173)) (node (lf 65426780905495) (lf 6272631650169745866760) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798647) (lf 909809595080851478) (lf 7986798647) (lf 7986798647))) (node (node (lf 7674638256168252833928) (lf 1117018059967332363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107859607) (lf 9150620988537844842550) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332689952801) (lf 7305577262904345001996) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277077) (lf 7305793449980110340134) (lf 3277077) (lf 3277077))) (node (node (lf 14698127515) (lf 954848888547016732) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 9150639029324633423974) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 1071933684510949388) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490125) (lf 999917877686157380) (lf 3490125) (lf 3490125))) (node (node (lf 1335331) (lf 1026920777309929516) (lf 1335331) (lf 1335331)) (node (lf 5436465223) (lf 134704671539270) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735783) (lf 8781541973183208931348) (lf 140203907735783) (lf 140203907735783)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 116557292929048) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 131948912230444) (lf 15369281669) (lf 15369281669)) (node (lf 6510223439) (lf 7231790284410349322248) (lf 6510223439) (lf 6510223439)) (node (lf 62129856716849) (lf 6272631657866327261206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85771571798154) (lf 128652189450292) (lf 85771571798154) (lf 85771571798154)) (node (lf 11879702695) (lf 1026943867054456884) (lf 11879702695) (lf 11879702695)) (node (lf 122610379350219) (lf 792708308187611144) (lf 122610379350219) (lf 122610379350219)) (node (lf 2007261) (lf 7305703374689027883040) (lf 2007261) (lf 2007261))) (node (node (lf 46732801187861) (lf 119852807585816) (lf 46732801187861) (lf 46732801187861)) (node (lf 11946770586) (lf 9371972926716181774420) (lf 11946770586) (lf 11946770586)) (node (lf 1859683) (lf 7453205258689818394636) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 972886382974910512) (lf 3195173) (lf 3195173))) (node (node (lf 990879889489084564) (lf 1144000075715215388) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6912925767) (lf 1103475376589717516) (lf 6912925767) (lf 6912925767)) (node (lf 1925227) (lf 720657311219318804) (lf 1925227) (lf 1925227)) (node (lf 3342687) (lf 999917878491463760) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409359877) (lf 85765396856843) (lf 1409359877) (lf 1409359877)) (node (lf 12416508069) (lf 1035953265466703916) (lf 12416508069) (lf 12416508069)) (node (lf 6107603027) (lf 7453160220494521352200) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 6494019608349008805910) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 1053942377691824182) (lf 1302663) (lf 1302663)) (node (lf 1369155862660497424) (lf 1117021358502264884) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14832803997) (lf 8191237149027105013768) (lf 14832803997) (lf 14832803997)) (node (lf 140204243140798) (lf 891800694129475616) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 47830836387863) (lf 136347495333912) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325175) (lf 1080989262411497558) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 6494019602851450667020) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 999907981276201030) (lf 3260721) (lf 3260721))) (node (node (lf 10805829783) (lf 1116978477548617756) (lf 10805829783) (lf 10805829783)) (node (lf 7047094281) (lf 1103489671583268896) (lf 7047094281) (lf 7047094281)) (node (lf 129207851638955) (lf 7674611227969055965204) (lf 129207851638955) (lf 129207851638955)) (lf 3309929))) (node (node (node (lf 13221798021) (lf 9328558124) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 981884780365135924) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311307530389) (lf 8191047997842755108872) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040053) (lf 7674728322658879438870) (lf 2040053) (lf 2040053))) (node (node (lf 5436088337) (lf 136348770959446) (lf 5436088337) (lf 5436088337)) (node (lf 29140480991253) (lf 8412697182392592056374) (lf 29140480991253) (lf 29140480991253)) (node (lf 123710025195679) (lf 999873891047030792) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293449) (lf 999889284209819684) (lf 3293449) (lf 3293449))) (node (node (lf 1261025489527685140) (lf 1144034160575987736) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4765294659) (lf 9150666044325327929434) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 7305793435686459179020) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 891817186803892286) (lf 3342663) (lf 3342663))) (node (node (lf 87046200935750735069642768) (lf 119852807651372) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8634058124478159274122) (lf 1103489672657010736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574799) (lf 7453340371076686266388) (lf 69826572574799) (lf 69826572574799)) (lf 3506545))) (node (node (node (lf 106507) (lf 139646432804875) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1144030862041055284) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248573974) (lf 972867688592605192) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 8781587010278994346006) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 1117019160754192486) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 9371999931821271629878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556703776) (lf 8191020978444014092300) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277079) (lf 7674737338654227218470) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 1026906483658686492) (lf 1286173) (lf 1286173)) (node (lf 696389) (lf 9150666053121420951658) (lf 696389) (lf 696389)) (node (lf 1108016365720846502) (lf 7231799298206673846292) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424597) (lf 1071964470836527172) (lf 3424597) (lf 3424597))) (node (node (lf 11208532131) (lf 1116992771199516716) (lf 11208532131) (lf 11208532131)) (node (lf 6375989323) (lf 134704133898320) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735727) (lf 909808495569223700) (lf 140203907735727) (lf 140203907735727)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 119852807421963) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 1026940568519524396) (lf 56628540137507) (lf 56628540137507)) (node (lf 7584096337) (lf 972858892499451912) (lf 7584096337) (lf 7584096337)) (node (lf 1657386792661942320) (lf 7674584207470803320854) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 385055) (lf 136348502523956) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 1117015860944044084) (lf 12819226795) (lf 12819226795)) (node (lf 122610245001371) (lf 936849886690279432) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826975096895) (lf 118759605141536) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 117108525670547) (lf 131948911886360) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 8855491114249139077204) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 6493992581253686394892) (lf 6778806307) (lf 6778806307)) (node (lf 3260711) (lf 118759067811888) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 8486322014807327686684) (lf 1302559) (lf 1302559)) (node (lf 126457193447558) (lf 1103490769752735756) (lf 126457193447558) (lf 126457193447558)) (node (lf 1630363545429098570) (lf 7305649324896429572116) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473761) (lf 8781650092559614853200) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483134469) (lf 954848888546885643) (lf 2483134469) (lf 2483134469)) (node (lf 12416508041) (lf 1053968763756265516) (lf 12416508041) (lf 12416508041)) (node (lf 14698586323) (lf 675614717875765256) (lf 14698586323) (lf 14698586323)) (node (lf 1666396739890462770) (lf 7674638250666331865110) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695903) (lf 1026937269984591883) (lf 1695903) (lf 1695903)) (node (lf 1450129) (lf 1144050653250650164) (lf 1450129) (lf 1450129)) (node (lf 69825498701915) (lf 7674737322161552801800) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260675) (lf 999887085186564128) (lf 3260675) (lf 3260675))) (node (node (lf 84023517438318590189256710) (lf 1026937269984591896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 17114325167) (lf 1117019159478976598) (lf 17114325167) (lf 17114325167)) (node (lf 1603336999258325028) (lf 972870987395973132) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424567) (lf 118760813297738) (lf 3424567) (lf 3424567))) (node (node (lf 12819095707) (lf 8412724189696705167388) (lf 12819095707) (lf 12819095707)) (node (lf 1477237857751433224) (lf 1103489671851704356) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 1062978719843958954) (lf 7674638249566820237332) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3441003))) (node (node (node (lf 319495) (lf 116553870049291) (lf 319495) (lf 319495)) (node (lf 10994736874783047434250) (lf 1053942375476805684) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311307415701) (lf 7231844327605877866504) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 7453376400973216923670) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 1117012563684425818) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 8855446061760190873654) (lf 34638307680295) (lf 34638307680295)) (node (lf 140202699612319) (lf 5903624713299868942348) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162383) (lf 882806693175001126) (lf 3162383) (lf 3162383))) (node (node (lf 10404098780955983101962) (lf 1117018059967332376) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14161584323) (lf 9150666047623862812768) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 891789699013197836) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490121) (lf 972886384317087812) (lf 3490121) (lf 3490121))) (node (node (lf 10805829789) (lf 128649974415404) (lf 10805829789) (lf 10805829789)) (node (lf 5436383245) (lf 134704134553680) (lf 5436383245) (lf 5436383245)) (node (lf 69826438324271) (lf 7674728321559367811092) (lf 69826438324271) (lf 69826438324271)) (lf 3473779))) (node (node (node (lf 1155211) (lf 116557561364532) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 126450683002932) (lf 1433647) (lf 1433647)) (node (lf 136354476007636) (lf 828753600028393480) (lf 136354476007636) (lf 136354476007636)) (node (lf 1144050661371723958) (lf 1071939182069088278) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10403094675) (lf 85764859985944) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1008922871206690900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025179345) (lf 6051207673089068548108) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195163) (lf 8781559997477323096102) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 1116978477548273692) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021381) (lf 1103463281693196296) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870067985174806694) (lf 972859992816402452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 972891882009526342) (lf 3359063) (lf 3359063))) (node (node (lf 11476983971) (lf 1008922871206674476) (lf 11476983971) (lf 11476983971)) (node (lf 7449862223) (lf 6051162634893771505672) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485263) (lf 936830093333495828) (lf 140203773485263) (lf 140203773485263)) (lf 3441023))))) (node (node (node (node (node (lf 155659) (lf 9060401163) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 1117009263874179116) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 7453115184498247565320) (lf 13893198023) (lf 13893198023)) (node (lf 8855513644349823500462) (lf 972862191973908502) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3020038157) (lf 125351036878859) (lf 3020038157) (lf 3020038157)) (node (lf 3154468903) (lf 1008926169741606964) (lf 3154468903) (lf 3154468903)) (node (lf 52232909905995) (lf 747672311913824264) (lf 52232909905995) (lf 52232909905995)) (node (lf 25233924200) (lf 7674737332057157451802) (lf 25233924200) (lf 25233924200))) (node (node (lf 12013756563) (lf 1035913683047514136) (lf 12013756563) (lf 12013756563)) (node (lf 12819259563) (lf 9150566961834990714964) (lf 12819259563) (lf 12819259563)) (node (lf 123709890896033) (lf 972859992279531532) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473693) (lf 101166479114282) (lf 3473693) (lf 3473693))) (node (node (lf 88521223397525) (lf 981870486713958428) (lf 88521223397525) (lf 88521223397525)) (node (lf 125357547602052) (lf 1103490769484300296) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584161895) (lf 7674539170375017906196) (lf 7584161895) (lf 7584161895)) (node (lf 3359067) (lf 999907975907491910) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 131950455947288) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1144034160575987756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123159329751184) (lf 6124994647185017716744) (lf 123159329751184) (lf 123159329751184)) (node (lf 132507057660081) (lf 6494001593950499291158) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187975) (lf 100061329932299) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 1117018059967332404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990912328639266970) (lf 7231979435594699227144) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1720444884026638398) (lf 7305793446681575456800) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 116558232961156) (lf 5771788312) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732696719070564040734) (lf 1008926169741606998) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789635) (lf 6272640659568023879692) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 936856486981271620) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 8634031075386093895708) (lf 2080595991) (lf 2080595991)) (node (lf 4765294601) (lf 1103489670777962516) (lf 4765294601) (lf 4765294601)) (node (lf 131407546245291) (lf 6494001592850987663380) (lf 131407546245291) (lf 131407546245291)) (lf 3424613))) (node (node (node (lf 11074084997) (lf 1026906483658555403) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275492) (lf 1117021358502264876) (lf 101166882275492) (lf 101166882275492)) (node (lf 1744981) (lf 6493947543058389352456) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 891813891356016662) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 125353386082390) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 1026920777310191670) (lf 3691421747) (lf 3691421747)) (node (lf 69825364451407) (lf 8191264170624869285896) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 972874287541518372) (lf 3514795) (lf 3514795))) (node (node (lf 100065692762246) (lf 1144030862041055256) (lf 100065692762246) (lf 100065692762246)) (node (lf 12416589985) (lf 1144050653250650198) (lf 12416589985) (lf 12416589985)) (node (lf 1099008066820260036) (lf 972874285930905612) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309887) (lf 14497022056) (lf 3309887) (lf 3309887))) (node (node (lf 1318945) (lf 8855473069064303984668) (lf 1318945) (lf 1318945)) (node (lf 129206509461699) (lf 134702523793446) (lf 129206509461699) (lf 129206509461699)) (node (lf 131957302051044) (lf 882806691967041556) (lf 131957302051044) (lf 131957302051044)) (lf 3309935))) (node (node (node (lf 1630343) (lf 126450682658827) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 981901273039798324) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834291348) (lf 8191075019440519381000) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800663) (lf 8781541974282720559126) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879587985) (lf 1144037459110920203) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 9371972910223507357750) (lf 101717107957911) (lf 101717107957911)) (node (lf 1144037465621381278) (lf 828743704692031500) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326223) (lf 999900283486847014) (lf 3326223) (lf 3326223))) (node (node (lf 120407194837147) (lf 1117024657037197336) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 8855491123045232099428) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 8781587004781436207116) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 972891881875308612) (lf 3391821) (lf 3391821))) (node (node (lf 15100813469) (lf 100061329932332) (lf 15100813469) (lf 15100813469)) (node (lf 182524299477004) (lf 134704671522884) (lf 182524299477004) (lf 182524299477004)) (node (lf 140203907735787) (lf 972886381095862292) (lf 140203907735787) (lf 140203907735787)) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 3489857543) (lf 548899) (lf 548899)) (node (lf 55528894275589) (lf 125351037157420) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040714439) (lf 6124985639985762959368) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 7674566193072293806102) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 128649974415367) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468967) (lf 1080983764853276724) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224275482) (lf 7305676339897124077576) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1121531563521802424) (lf 7305658338692754096160) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 29139004497941) (lf 1144000075715018776) (lf 29139004497941) (lf 29139004497941)) (node (lf 12752142506) (lf 8486529211176512684116) (lf 12752142506) (lf 12752142506)) (node (lf 1013431976714698912) (lf 7453178237092054122508) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244321) (lf 7305766433879904206896) (lf 3244321) (lf 3244321))) (node (node (lf 88521223348365) (lf 1053928081825628188) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 1103463281961631756) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 7305631310497920057364) (lf 8121032805) (lf 8121032805)) (node (lf 3490139) (lf 999917878088810570) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 85764859985931) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1080987063388209196) (lf 127005875298467) (lf 127005875298467)) (node (lf 131956429430928) (lf 7010438362724686807048) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507124760752) (lf 972868789043773462) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1302667) (lf 1053942375476805639) (lf 1302667) (lf 1302667)) (node (lf 1369121227842879504) (lf 1117019159478976564) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832853149) (lf 7305793433487435923464) (lf 14832853149) (lf 14832853149)) (node (lf 140203773386943) (lf 7674737335355692335136) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 30238247673875) (lf 126450682724376) (lf 30238247673875) (lf 30238247673875)) (node (lf 1564831) (lf 1080983764853276758) (lf 1564831) (lf 1564831)) (node (lf 15504007331) (lf 7453232280287582666764) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 1071964475802632260) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 1008892084881113116) (lf 6375596055) (lf 6375596055)) (node (lf 7047094341) (lf 134700241584150) (lf 7047094341) (lf 7047094341)) (node (lf 131407411962059) (lf 8781397857995132813332) (lf 131407411962059) (lf 131407411962059)) (lf 3408231))) (node (node (node (lf 13221601413) (lf 1144000075715018763) (lf 13221601413) (lf 13221601413)) (node (lf 101166882259080) (lf 1144050653250650156) (lf 101166882259080) (lf 101166882259080)) (node (lf 1531270608053633044) (lf 7453178234893030866952) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859763) (lf 101165136936982) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 131950455947350) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 1116992771199778870) (lf 12282388627) (lf 12282388627)) (node (lf 105785658223678075989245982) (lf 936823496263729160) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211529) (lf 101166076461092) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 139646433148952) (lf 13745439023113) (lf 13745439023113)) (node (lf 12752126112) (lf 9150612001129799385178) (lf 12752126112) (lf 12752126112)) (node (lf 1099008066820014244) (lf 909828289194442764) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227975) (lf 7305793463174249873470) (lf 3227975) (lf 3227975))) (node (node (lf 53328528777241) (lf 100059182432300) (lf 53328528777241) (lf 53328528777241)) (node (lf 1053955576127045770) (lf 1103512761730449446) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856929871) (lf 999900282278887444) (lf 62129856929871) (lf 62129856929871)) (lf 3441009))) (node (node (node (lf 9739988966106397196292) (lf 136347495268363) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 1053958868151468084) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672326) (lf 6493992579054663139336) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986667575) (lf 972891878788300822) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 1117018061242564708) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 9371981917422762115126) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520556818512) (lf 7453151215494289850380) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162391) (lf 972885282792177702) (lf 3162391) (lf 3162391))) (node (node (lf 14698143899) (lf 85767678689308) (lf 14698143899) (lf 14698143899)) (node (lf 565315) (lf 9371999958209550696550) (lf 565315) (lf 565315)) (node (lf 135805726941351) (lf 6051207677487115059220) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539277) (lf 118760409989188) (lf 3539277) (lf 3539277))) (node (node (lf 2617548835) (lf 1035927976698888236) (lf 2617548835) (lf 2617548835)) (node (lf 6376005711) (lf 134703462809670) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058063) (lf 7674755343157132083220) (lf 132507192058063) (lf 132507192058063)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 116557561364504) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 136347495612460) (lf 125355399856260) (lf 125355399856260)) (node (lf 7583965263) (lf 7305577260705321746440) (lf 7583965263) (lf 7583965263)) (node (lf 62129454063665) (lf 6493992586751244533782) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85771370446980) (lf 131948911951883) (lf 85771370446980) (lf 85771370446980)) (node (lf 12819243183) (lf 1035951066443415604) (lf 12819243183) (lf 12819243183)) (node (lf 122610379350171) (lf 882806691161735176) (lf 122610379350171) (lf 122610379350171)) (node (lf 1941725) (lf 882806692772347936) (lf 1941725) (lf 1941725))) (node (node (lf 83417800140907063963435012) (lf 123151745122328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434221) (lf 8634112170965712289876) (lf 434221) (lf 434221)) (node (lf 6913040483) (lf 8191075021639542636556) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 891809490222497840) (lf 3162407) (lf 3162407))) (node (node (lf 990879889489084556) (lf 7822239228152575868956) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 1103478675124649996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801099) (lf 6125057704176870785044) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375457) (lf 118761215295568) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483101701) (lf 85771235524636) (lf 2483101701) (lf 2483101701)) (node (lf 11208532105) (lf 1053967664244621356) (lf 11208532105) (lf 11208532105)) (node (lf 6107619411) (lf 7674521149379438624776) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 7231889371298733047830) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 116554004594699) (lf 1433735) (lf 1433735)) (node (lf 1450159) (lf 1144042956669141044) (lf 1450159) (lf 1450159)) (node (lf 1008927827197329564) (lf 882780300735184904) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 140203706269886) (lf 909815092638990368) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 47832447000599) (lf 139646432870424) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 1117018059967332438) (lf 17114325167) (lf 17114325167)) (node (lf 57731139018789) (lf 7305676342096147333132) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 108864000032838) (lf 3309873) (lf 3309873))) (node (node (lf 12819112095) (lf 1144000075715493916) (lf 12819112095) (lf 12819112095)) (node (lf 1477237857751449668) (lf 134700912672800) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 1071986469458690250) (lf 972870987932844052) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3342697))) (node (node (node (lf 1105927) (lf 100059182366731) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1008906378532012084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 8781343808202534502408) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007269) (lf 972885281718435862) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 1008926169741606923) (lf 5436219409) (lf 5436219409)) (node (lf 3557072917) (lf 8486484158687564480566) (lf 3557072917) (lf 3557072917)) (node (lf 140202833862863) (lf 1071931485487693832) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195149) (lf 828755801064947750) (lf 3195149) (lf 3195149))) (node (node (lf 1261021641035644936) (lf 1080987063388209176) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 5033746499) (lf 9372063002007264231514) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 972885281047347212) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375433) (lf 936853183077679166) (lf 3375433) (lf 3375433))) (node (node (lf 10625756950164884652048) (lf 123151745187884) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436432453) (lf 134701986414640) (lf 5436432453) (lf 5436432453)) (node (lf 69826572574767) (lf 972881983049285652) (lf 69826572574767) (lf 69826572574767)) (lf 3359091))) (node (node (node (lf 221195) (lf 100059182432267) (lf 221195) (lf 221195)) (node (lf 3288702989) (lf 119852807929908) (lf 3288702989) (lf 3288702989)) (node (lf 136904298930389) (lf 8191093033839028895752) (lf 136904298930389) (lf 136904298930389)) (node (lf 17114783975) (lf 999917874599149590) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422740499) (lf 1117021358502264843) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 9150666024534118629430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025212121) (lf 666609717644263436) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293463) (lf 972886382303821862) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236565) (lf 1035913683047645212) (lf 18143888236565) (lf 18143888236565)) (node (lf 827461) (lf 9372063010803357253738) (lf 827461) (lf 827461)) (node (lf 1071983720075411622) (lf 7305586274501646270484) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473749) (lf 972888583474593862) (lf 3473749) (lf 3473749))) (node (node (lf 11476967587) (lf 1144014369366392876) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 16443441256) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485287) (lf 8781559987581718446100) (lf 140203773485287) (lf 140203773485287)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 123154362794008) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 1035947767908483116) (lf 56628540203047) (lf 56628540203047)) (node (lf 7584096337) (lf 8191020976244990836744) (lf 7584096337) (lf 7584096337)) (node (lf 1657386792259289136) (lf 972867689532129302) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 647199) (lf 136347495333899) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 1144037459110920244) (lf 16040452267) (lf 16040452267)) (node (lf 120410684874907) (lf 118759604944904) (lf 120410684874907) (lf 120410684874907)) (node (lf 69826438225983) (lf 999900283084193824) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108525670533) (lf 136347495268376) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216672815) (lf 9150639019429028773972) (lf 69823216672815) (lf 69823216672815)) (node (lf 7181492323) (lf 7453223273088327909388) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 1071975470382039088) (lf 3309863) (lf 3309863))) (node (node (lf 2214846491) (lf 8633895967397272535068) (lf 2214846491) (lf 2214846491)) (node (lf 126457663250566) (lf 1103496267310956556) (lf 126457663250566) (lf 126457663250566)) (node (lf 1630363545429098538) (lf 7453223277486374420500) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3490145) (lf 1071971067906293840) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 954848892238331932) (lf 4630618117) (lf 4630618117)) (node (lf 12416589989) (lf 1080990361923141676) (lf 12416589989) (lf 12416589989)) (node (lf 14295916739) (lf 8781325793804024987656) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 972874286601994262) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 1117009263874179083) (lf 1695919) (lf 1695919)) (node (lf 1974449) (lf 8634031089679745056822) (lf 1974449) (lf 1974449)) (node (lf 69825498701911) (lf 972886380290555912) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293443) (lf 1071944679627227168) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279781031942) (lf 1035944469373550616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325151) (lf 1080992560946430038) (lf 17114325151) (lf 17114325151)) (node (lf 1603338648727093284) (lf 765688909446594572) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522871) (lf 118761215950928) (lf 3522871) (lf 3522871))) (node (node (lf 14966579355) (lf 8486511165991677591580) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 1103496268921569316) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 972874286467776532) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3457387))) (node (node (node (lf 581639) (lf 119852807585799) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 1080963973643681844) (lf 11745452195) (lf 11745452195)) (node (lf 121510330671253) (lf 7305631303900850290696) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 7674737329858134196246) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 1035951068658057312) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 9150593966940080570422) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144037465621479630) (lf 6051198665889813790732) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211535) (lf 891813892429758502) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 1144039658134208536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 9372063005305799114848) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 8781541968785162420236) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195211) (lf 8191246189211708604484) (lf 3195211) (lf 3195211))) (node (node (lf 123705863954589) (lf 131948911951916) (lf 123705863954589) (lf 123705863954589)) (node (lf 182524299526212) (lf 16443441336) (lf 182524299526212) (lf 182524299526212)) (node (lf 110620845065368920025317422) (lf 972885281584218132) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506547))) (node (node (node (lf 1269899) (lf 5771788299) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 128649974693940) (lf 3288719403) (lf 3288719403)) (node (lf 16644776148) (lf 7231871349203642138632) (lf 16644776148) (lf 16644776148)) (node (lf 2039929) (lf 7305631313796454940698) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 85765396856856) (lf 12013707411) (lf 12013707411)) (node (lf 1515703) (lf 1080980466318360660) (lf 1515703) (lf 1515703)) (node (lf 123710025179297) (lf 6272568601973985820684) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244315) (lf 972874287944171562) (lf 3244315) (lf 3244315))) (node (node (lf 2214830101) (lf 1144000075715149852) (lf 2214830101) (lf 2214830101)) (node (lf 125908377182403) (lf 1103464381204840456) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243941) (lf 8191029990041315360788) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408215) (lf 8191291226307494019142) (lf 3408215) (lf 3408215))) (node (node (lf 12013854883) (lf 1026937269984591916) (lf 12013854883) (lf 12013854883)) (node (lf 14027448523) (lf 6272523563778688778248) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485231) (lf 8781587009179482718228) (lf 140203773485231) (lf 140203773485231)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p32373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43f60248fdc9f5701947d550afa15e01ba87dc07701e605dc0ae50f98a6200ba87bc0fb028f018c0a35091819e424287ac5c10c6141e60da814980c60522048c07d0121050e03181b502851c8e391825c8e4b41e43924ff180c606d40a1801700c63fc27f0c5011fc101c6021806100e10e6e00e802b073543ce284842ca1e306e427f81ea8743019c1d050ef8de61d0a876c4ff0372139a34ec69d0d091d1e2f386b68e3f1e4c3a347038e061c7a38dc71b0fc21d0a875c6490d6943a625f8a0a8ec71d243b150e780ea032413a803d01151afe00886bf0e3d4396078814d0275438e03f81bf21b5413e0da80c0871700b41c54fcb80923f2a051c0a30c2a413a870c2750192414a111c05d0445437e2c390108dc71b8c05150dd81d6100406050db81d6436620180c0a1af0adc06046ed8f8a1bb286ac07921291d3637e874c8f5f15943ec87aea1830d5c8605073a0e6028a82ac28720a9434e07590cea1a31d343afc7f30ebd433e040829301810f4604183d0a19b039c0f55075814641d409e43d581060f52865c065052a0302864c1a900ee4322832c2df20c9432607a90c785be4252862c6d10e4d1b9e37380a286531a7c19450c380b2054409e50c18b320f0a36ec6dd0145413e82782b4a17f0afc1a75057a0ae088a3ecc7f50fb218f285dc059217542f63688732a17700dc03750b982a203341409064a0fb0164826506580b241f43c9871f044200340029064a0fb016436a86f720f941ce83982248e8b1f143a2506d8022028c83686b88e531e4c39450b781f642d603181c3028942ce07d909e8eab1d243aa47038f261c0a36fc6df014541be051906f02b942c614c8628a15f425c0e950ad886e12ec247425580f2095236dc7290f261b6a4d3c65d128312f439f408f80fa037404749099212043c08989a69213250408a89088d7f1e4c35f5067a0ce075a824c43520911b1e3638778a15719743414ff98ff61e263fa87888fcf1fa43f346e58dca028a3b9c7f50ee51c8e3918ff9055d42a617f834aa14f079c1a750a58cce12fc35250a38b023f0a0c7c0db031d1fde3fc87f72085428620280c0a1130364844509f80c607041758142a13b1fc4391509b83e6158411350998fc21c6a84bc70f0da31f84368509180ba424284ac05b014641d409f50938e4a41e41585091806a01ba36bc7f30dad414682882b0a0bf18f482f87a2811f0134047508380f201740f9908304ae1c64847c7f30e4941ce839871aa11b079c1a8508b80ba420a844c07d0086023a843c977131a08344e05085808601140cc46e18dc2028a3a7c7e10e9d420e0f98222a1030d5c2348396a0ff01147ee507d80de000c09d507b81160abc36b90798fe61cc283bc08307fe030239bc73701451bce3f086f2a0eb1bcc839c7e10dc11cde3718fef02751b063608736a09717644ed418f80fa063c82546ef8fe21bba826c06f0146413436647018f8a1c0238bc7f10e2d41c617f83508dfb1fcc37e506f8dfa41b63f986de8ec31c043e28760a0d71c2c0ea506981a6074c833c0a3209a1c2a37ac6f50f8a1c72832c13b00de418e37787f10d99418638686e98fe61ba282fc7f90fad41760699052a0b71b0438f50598ff61eee3fa87baa0af1c7c05186c10dc941560f98220a0a70abc828c0a3209f1cbc826c7f10db9412e025808e8fa31ffc30d86c58d8a1f42038c0d900e13ede7db86809f7719747dd500f8bda1aca39fc41f0b22403a364c6c90e7d412622690478ef21a14363c6c70fd91b2e36587f6a08b197c2c48680a087197435247398fea1ce2365c6cb0fc61a12820c66b072a11ba81fc0bf09cd40f633a865506021a3a346c6550d1940ee32e8684a0731dd422650378cd21a9239dc7f90e7540d627787730fea1e62819c31912e940c609b82e2a05f1954182868e8fb71f6c31e47758fd21dd2816c6710d6540ae26b901a8df31b1c37c5029868218ba813c7710f0f1fe43c35025826e3982811c1e70a251b0e361873d05c54086237901f8ee21df63fc877ca03b0c4418982d104c9406e16182bb01814066101829f04c9405e3379015826e11c2809c29b04c91a2e323864108ee1a2a808c6a10c321fdc3fc87caa01f1a04806c4ef085f1f9c3f4879a884b1094056842ea01710cc2255009802e00ac1c241f983f207dc18a500786220c54802c08103ee0a74132500386620c427ebc3611fad4006041840706c20f527ffcccb075232fa7fec2b11ff71c5c7fcc7f10e5d3fde0548ff5815a13823a0c7f10e813fce05680bd03d50e6603383989fe3038403847518ea23fbe3e286f49fdb02cc05c802e83f707e40fd86529fd7019c20383989fd319c426f4fe780c203a40384fe58c5218c414c8fe3882203027f0c4031fbf06e42704fdd81c23f6e03080708f231fc43c846918caa1a427ecc501080610b27ebc083080e0f327eac5070d313f4e27c86989f93020c1ad8fc89fa31004271c06706b20e6a26fc4e3017a137a7e7c1b90a02100c2724fcd80c210041cd4fcb80c203940384fc987fe0f327e3c40107313f161e085a09f871a0c29d8fc18fca1e963fa87a49f7f0f042494fbd8ae23eaa7ddc6831f731a8c7dbc7e31f6b1fe43fb4fb38cc21a127d8c10902e53ebe33186849f5b10fc220802e9f5707f414d82309f5312ec21b848c9f4f10647d2c395076d) (ReplayFast.packedGroup 6 0x14b433d8652a42302b405586af0c111c9613f82af0e4a0952907c1bb0202052a8f0c40723c148362cf920b863a094418752098f1e20043c687bf0b9a1674903c6330d41481606e8092a4071a5c0ca84ff094548061a681910d31176e19582cb061d131e26385db0d4147fe214850ea3f747ec1a851fd9f6a1a828fdd1470a2547e628b853aa3ef10cc22651ef886647ba8fac4bf214a47ce27891f18f3e20028f7d0a5089a47b63ba87fca3d70c1434851e989621a62095c4b108c1049609580170249479e26883cea3cb10f423051e38b821a628f0c3610741477e3d087bc871b171431843838706006c1c651dd86b60e128edc4ad087a118a8ecc7730f4a14e431b844aa3af10cc3b9844aa3ab10f423251d38cae1a628e8c16d0331473e15f862a86930afc1a4435d8c9a15242a3805506ba0e128e6c7e70d01472e2e685a0a39314942db51c783ce0d328e2c31d062146f625791bca3871ee43b251c18ee612fc8dfc79909dd46f60b684a2a37712f4248503980ee01ec8c0843520721e2a8dcc2bf06a146de3f28684a36b14a4293802ea36710f425051b18c7e1a628d7c5f50be603048d584230a1d46b62fa80c0a35707940ef80c0a3531644341519f8f821db48cf51a78b861a628d2c3310d6d468e1f186110b4146863f2876700f601d48cfc41b07c5467632085b6a33714942a4519383ee0992446c07b00ea464a433c867062e22328ccc07b00f2460a8cbc681232b1f9c3de5193883a0f8a8c8c6ad0621463e856918d8f16462e3f38684a3130cc435951878806461621180c0a30714642d15181886a124a383c07700f601d40c283e30ed61c1a3a9c05d0ea61d3c82d86e10012088a89dc07b07ee1b720e9c1d32276022a8bfc04f012145f60dc80e921b11d4602d84690fba1d4409f517b82fa022a8bcc283064545de29585b6a2eb0a0c8b9c6e50e3e0c8a8b8c4b3033534568b88c61018a34528b8c0cd018e301a8b7c2990c4a1014303516d89363ec28b5c08b227607528b4c1a3215d459e0d682df027544d62e1913484af099c0f88256a2b7051c8ad8fc6a2cb140c34c50f98c4a10b2299c53321f115b624284e08ad315a42b68652a2c715441cf5161809602428afc6590d31457625a8698a2b70b9c177836586ca0d8c329506f80f20a2483750c9a1920e128acc78b0919455e2f986b0a2ab0d647e3506b8dde41aa8a9c5250a8d16ee2f385baa09f018c82751518c4e1a628a7c0c5229b00cc037514b817e109a0aec0f502b9452619780c0a28f0a5c0e290da9fc707147f1514581c63f6a8a1c52b0b7945062f480c0a27f1b143eb513d80560e6289dc6d70e1944662089118a2730a042ab86130bbd3f8e1528fe2a26f10341cf51358a4a16f207dc0fb0289425e84b81d4a2670d64898c40d073144663579118a25f35642ac8d60a25b0c5c045512b8802109a894c3590731449e2a28698a24b0d641c25123842e44860168386a23f195434c4ffd8502155c3098ffd04454476234813ea2371b748355119854a182a376c029042d00463768010a22f0bac88ac1c10291444e35784e883f707ec10b5111881e138a887c0471fb5443607d814aa2170a94849c40f0181095e13f909304ad44263c2863ca20f1b44037510581be024a881c35907114316862806e8e4709ac13f807920e6001439150e580f2099c0f88722a1c303a40f550dda0c601ba864c35f06ba194a861c79f09dd430609384b5032d42e6140909b819200f413a9072a10703a4213508181920a040f78275044241ee38b872f055d0bee38c908f04b90bd617a864b05f51c8e13f8722a0e701d483d505780ea43823fcc05d20ad1fd602e90728fe701147ed47f185060ad23f4c07b21811f8614690c88fbf017c84d47dd87ea42023edc1a121c91f4e03390dc8f93068486147c7834242e23e2c287210501be02c806e82bb01dc0ae422180ba088212dc07904b5095e03c825682bf01dc0af416380ee058a045c07501150e5e02f839682c301dc0b0422780ba089a112c05d044904fe02d813e827b016c09e413b80b604ea3e1c41d07bd097603c825c878701ec1e1425980f209623d8c7e90fb51e9e3f487b08f031fa43c0473d8fd21cf23d0c7e90f4d1d9e3fa87668d771f8435d46eb8fc21baa36ec7f10db91d2e3f887c28e131d2c38446fb8e961bea3cfc7a10f3d1e3e3d0878e8f0b1e843c247798f421de23b6c7a10ed91d763d0875c8f7f1f4c3df47b38fa61eca3b5c7d30ed51d6e3e9875a8f531f4c3d446bd8ff21af23dcc7f90f711eb63fc87ac8e931d243e447b78e921eda3cac7490f291e4e3c987c68f6b1e4c3da47118f8a1c4235cc7f30d711c563f987148c7b1f7c31e47d78fba18f235ec7d70c79004635e80108d771aec00846b98d720042857c0cd00b242ba880c1a905120c8a82ac05d20a943ee0cf90faa033020480c50138102404a7e3c0671f8d3f660748fd8879b020c1e6409780fa025a049c07d0125152632b85489f7b01947de43cf81060f3a1e9c08307a508c6032823084cb020413244638cb2118a0a5c0630295025603e8094828b018c0a245478cae151a2a7c6570a9d152e32b854a8a9b195c2a644678cb2119a230c65908c1119632c84648d1f19543474fb180fe3ec20b9c07f02e50e76033839c873f019c1cf50ff8ce640ba7f5c3611fd5)) (q (ReplayFast.packedGroup 6 0x19c030812f25f232f2996c3a519614b9e4148685208a1a1c32d88250b1e4b9a2b1c5230a9104be05c80a70af6109c097455f8eba1fb2097d32b00c2332c030932b1e6a4cb465883a5199d03de14080570dbe1b9496786b920b6158c2af80f701f2088435e812f0fc61a0441453458ebe1c629a1c28d20c94d0605c80a71f2e3e849a0842c8af715ec99580b9014e019c9a1934507664d1c9a4c4271ef94d1e79a8067265a4be47ad534580ce4be47c05343a65602e405383a7075a4d0c2138f6aa6873cd42bd932d075a02e4053932b084e3e5a2bdd32b0172029c2bd83ad084e37f29a0c0b9016a4cfe97584e68af74cac05c80a700ce4cfa2bbc57b0c8e15da99fc4271bc94cf679983ad1e8d4cee72281511d2d4ce699c83b3074e3cda99ccf23075a3cb2999d151049939fe0538013012134366868e7f02f6344a686c17d02ee3432995d333076a4cac79a806709023e1299bc06700c638340a78d8ea66b1974350533380ce4cac0309329197d4cc60f792cea6573cd4995532f8042004c2e28386a65b1174241532b80c20ea41d5848119a54bae33b92eaa6533cd424053278d324c8e05c802126454c962568698a64717041e75321a606326298fc06700c232641d48ca2a63b019c030931b98420ea460b531980ce018c0308c3d075230ca98bc1511d694c562e28546a627145c29c531180ce4c441d583b11bb14c460338061261f305c1d18c149b17018c0308d8a825f04cc097906ca6070eac1d88f22a5f719d4180868c9e6b0c1497d80610d1a4c0c79a930d87560ea466a530b8226114210fd0bb0d9a087c36e5303817202d4981530980c23342981c67109cd4bee979930325f5362e6b98d8b1826018c0308e09829a30b26c5c0631ae6018462d4d739b1605440a98d729b17362c0a78e08a60f089c37a813ea60b30dc0a68c1aa60702e405a84e6a603170c1e752ff829e392297dc30525f54bf61d68eb2a5f702e405384271e813a7e0a88e9ea5f3029c05c8426a5ef174c7ce4f3580ce3cd297ad0c310014bce3389296a5e312bc0b68194a5df4b5480b4ea585be3a92976c15102a635ea975c06700ca17b42bd52e9a5c20e22973d2e1104520ce198834e902320cc40852e5895e1a62971c825072a2062970c06700ca4b7e2918578a5bb0e9c79352db8ce21a3296cc66b2212410296bc433208213bc96ac77d0f2d407e21992d3203e405a969c11323ed4b462d985b50ae545e60d19178a59f0a043fc52cd85960c42965c1bb02894b260f792c7851e088a962c40f07414b0e05680ab0d5e1832960c35b07994afe079817b02bd4af633c86b2a57712240b1432983620a4419452b9834e03d409f52b780b606bc37252b5814e02941ad8053005d4ace1438226a563014c1c3529d80f616640f987f904461f1439082ad0e92177a59fc40b0b5e0da41e746358cc2198c32d8acd0c6a2cbc269929c8c6b19843318acd067618d259dd1ab254118d633086350cb6198c32f8b3b159a1acc2e485f705962cfc187831104a2056c7df8fc5255f1efc3c6493d85fe0d32482c14505f920ee41d893d120a044c4d1493d821e045449e483b925a262c0888a6a9023202440a8115102120ce9578833022620ea957c111021e21e2734c7e50f4a14e2683c1371a0e39bc1ec8e68a55b19c481752ab8bda4aa633b86b0a54f197c34052a586f24a8e28c8538a54312cc287529f8cf24a7619a86b4a5370ddc2c78538a53312f494c86370c6a167482c86a0a53312f4904928c8a7b0de48ec44498c6e112429e5297860a1a3294ac6972527065c0ca804b01254a462c185170a720f7c947c76d0f5547762a4854700aa4772946c4bd09194a2e2e5851f0b394a260278096a287020c0409142a50f31f476e83a71dbd4a163d087cea01f19dc8075283821a1132940c41b0c3149fe041807f095e129293ec6730d1949ee7da86a2a4f312e42e486b68b7717042dd52778c7a49d63bc844aa4e70afc31852718b7a16fc2e0860aa4df1724351526589564992936c5c90d65498e03e807f24c549ae1fb85e18bc21e4c3725269895607aa933c5190a754996041807f09a61292931c4b303ce065a43ec3c1091920fe21a844c902f020c03f84ad24b9204e41f887d1026045440b487d8222043c43e483f901a20dc089883ea06319bc81852618cde04dc0888471203e113292fc3c10b45430603e8023002a01fc8608192a4bb10f4253525b8d2e065a2ddc083010216ea364c6630d911b0e36187fc8d930b8c34286c90fdd49663f68faea4af12f424752558f621ff2929c5e70c5949460278092840308041018652a49f194c1018314a49b1e243cc84f0a49701e413f86e4a1a30fcc1ab839721a20f0a924c3f706ae15841cb524780f60fd436e5245851a06c4370524380964812920c6650d4548fe0db80c0a47b3f2425184590a06120a91dc0e7247306e40605237881e0e7a787c34706863c3a3fbc7f70fc53f0e28c8fc2a46b10d424752338b1614fc918cfc10d0548be28c853ca45b485c060807f062948ae1ec83d719d548a630d92278d8a1faa912c7e50ee611327fccff9091d488e07480db19e1399e7328e670aae38aa910c26704a9487e13f82811a4d48760288126a43715c4118415d834e057290cc501084d485e040829d018141d602d9074a42b09ac0f98254a427) (ReplayFast.packedGroup 6 0x116e1d18c5e843b019c030812f043a32ba097cc95196e0e8c667403f9bb237f446f806700c200fc0978caf18be142410eccbd075e330a097c061025e31742848c95196d04be030812f0a120e94634412f874a0e8c0308cce807f37646fe806700c200fc4618c98807f4d246ec8dfd11be04bc0338061043a116c01f8caf1176330a467d355180922ee0308067075e32f40d28699016e019c030801f26c6189c2e08621264632441328cc519760a0464783fd0aae4a7201fc8df1bfa376422d812f038e4d2425c806700ca4cb428788bb08ee00fc9b7855908d2232c46885770b221884467403f91be37646fe845b025e12e40e3850f26aa3764030803f181122ee09784b9038e237c6fe8dd908b64cb428780612682305405c80a70852171445d445b803a004c28184b10966048c22d532d9bb2087434c5311874630da64ac3a92659116e030931118350876030801d002619640938b7c81ef489c30c403f9bb2237c030801d002600fc23b8127184100fe6fe8dd900c232dc0638075025e237c6fe8dd9269206949b7846907f2018402b8355007e116c11f8c9505021b9c07b87550439116e1d180b9014e01940308b8d1842333c124845b22a210a29b7c06300c230c41d28c3ca69337646fe806700ca01846408c7f074a321a84bc2df0f8d3bbe0a8909700dd116e00e801308b6048c25984829bb337641d98eef2692019c6f553499bb200e41d983b11dde237c097806700c600740098e651f0206bc97c931d09d63ad4066815100de1b4c38881d502ea048298ec50925f137667778dfd00ce37647add3491eb5376605c80a7084e019c6fe8eef11be37640318e53003a004c2848ea702a24c74411882908ee049a411c5890b22163c412882710464dae2e293698a46151a98ecdfd1dde019c7b04f1188d22062777c3ad07560e9c09783f91bfa237c05c80a700ca018c02b8f6b17d239647788427085206bc23485090a063aa40a88803000645447884dfd91be04bc05c80a700c600840098eef070a117498e83ab075a36046fe8469084e142440c81511b294c76030802100260e1422e84591ebe4c749b48c1aa6a711649bc421d872e003410e9094a69f233c99786989ddf019c0308eef26a637949a78c16a6a74d4c46f533f8ba61592777c8df1bcf4be428193768abf157c1db48df9dde008400e801311be12cc25883850246379a46fd2f911bd379e0338061183a379c1d38dde91bf3bbc033802100264dbc9ad8cb11efa0ec446f8f5c9ddf206c031937b26d60eb473c812f267e4dec97c936b074e0eb477793711ede3c749b2937d1faa054475d4eef80ca4ddc777536ba6f6019c9b5537d87f2015c0d78469100e000e06782810dba41d4366800300dd4dee0338061197e2e2c66983a526d232ca9bccf5f0d314dde7af9368a6eb0eb4700536f80ce4dbc6f383ab1bf14dbe0308c1ca67f018499f8c9f00ce4cf29adc06700c24db49ad533fa67e04ba9b0c469119e1644468535f9eba0ecc7c2535d874e0eb47b7533f89720d1c2869309a5f2206a658c06700c232fa40dd35d26da4d7a097d33f025e206c984936107560e9c9b78cb11eda13e47b3536fa6124d8440d936ea6e707cc3fc536f874e4dc49b7936ca6e33d7c5f3536f875a0e9c34c93651edd4db61d683ab1f2d4d8640d930900ce4d2c097881b26124d8403384f926d72fb47c283b326d23d72845c28721154da69b28698a6cf4d0c77c53658172029c9978428a6c7029c05c8428a6c3019c7c1535f80ce4d2a832c1ad20c94c2640d930926bb019c030935b9ffe334a9abc7f721554c26097881b26ae4c229acc0a7017210a49978fd2a6af029c05c842909f201845c58067197e1a64669932f074a32ca9aac01322094d462fb86b29ebf008400986590cae0e22658c0210026237e22f8384903704bc99f806700c20084009881b196213f46608cd5074a237c65a4cb1a67e206c7af8cb126a20e8c0308cb726a7117499453519ebe206c030933f1962333a45dc37506ee22ea658c0610042004c1d483a511be32c27afc81b267e019c0308021002632f47af83af11be32ba7afc81b00c2019c661481b825e4cfc033806500c63d7c1d883b3074e4d0423b93511efe3bd472f84ff1d5e03340a881a11052206433086810fc63ed43be846f086e206c269882d26861a929a8c06709fa3e1a7afd33f025e3d7c27e934108ba019c9a88f5b075a3daa9a8c06707564d261da8f60a683007400981269ebf019c00e801326823d7c22e8126a6830eb49a0845d1ee54d067b993298042004c1c248e3a12e42ea46fc45d070904be994812e9187328c1d28c96825f4d2409788e307560eb4461934111bd238e0978f3511c601849a888df0b12334a9a8c0b9016a029c03380612612139c66992eb085a3ffa461c39511854d26994806700c232fc9a880b9014e019c7ae83b126914d4699f80b9014e109c0108013070a11740338061197e4d2e7be83b51f094cfe03380612696305c99f8de5269f0ed46f5533fa69604bc0338de9017202d40538deb1bce13f479a88e3085a162499f88dea69702e4053934b07560eb47008dfd1c064d3627e8426a697018460f934b1e6a120460e534b80c2307427e931d18354d1e24e92c08af71b1c340412f8172029c03084eb265615ec0978427183504be275857b2656))) (q (q (ReplayFast.packedGroup 6 0x29c030801301263022408c71904451f8605a87e107520eac03083d919911f863f0839110074d4c99447e1817200840099301070d15b627e856c8fb712740b9475789d6109a394c1a101a641d235cc6f70e3e45e227cc2550e52492a0e9c0c703a5086e066818921ba086c7b941899ebe06221c8c0b526b60e4405a83ad074e3dbc05a9309007e0e440a78f1109f20e9c9b8935889f302d41d3937103123db21c9c79f09e90e461c8806107262e2c05a84f900c2319405a8ccb07461f84659881f0eae144a27cc18919660e946694393816a4d6c1c880b50172029c21380610a023c44668439180c202d401f814d18ca0e4465983a31996043497c850708ce20421c8c0b500c200fc0a68c6526b601845c593651035015e01f806100ae0e441c9814f193d0e4e1c880631c950e4601f810d00ae362c03080b500c60e4461683ab263a4bfa1c8c06100ae00fc0a7810d1b164c741c9405780c2015c1c88393a63e32721c8c0b9014e109c030806300ae30b405a8819193e11a427e8ca083134d9405c80a7084e1d5c34c4057816a02e4053806707560eb402b80cd267a3d0c4118ea080af00fc01a806f016a0eb41d580b9014e019c99c933d1e86208c36686ef0d9e00fc01a80b5021a0194031805710060e446f38e9d1c963b9446887db034203c479e83f306ae06221c8c03f00c6200c36686ef0d9e02d41d5803500ca015c74d8e491dc61f6c0d080f1027a0e441c9818983121ae210dc1af08d204f20c4c21b0db902d6412818900ce13e405a80b9014e3cdc1da88231e6120960338f3309f302d4033834709f23c5427c8825016a00fc4618188842309cc10848c391860434033934b11a2053c06780b9014e019c03280571dee3ddc14090910d9a48644678f8291a300840098fc923b60e12467c1af248d230e03380631cc113e601f8189016a4c7427c4827835e04ea27cc34709f2053c1a184f900ce01944138ef91f023c5c7aa828101a24192413c06700ca0ed477a8f131ea60a04067906489f3019c03184f8904b02d40c4806726be4c7440a481183ce2042411c509084d206e05c80a71faa109a40acf5b07620ecc7c0436f847e152210ec3b317c502d60c4803f00ce02d474c821d1d2a0dbc75a8067076a4d54757436f80ce018c70680f100ca3a3c0869337006a015c01080131a2601d40628815047e3a2c85d81ef0d9e1ae4374836f02323a9c2238384902b019c68980c500c638340328e8f021a4cdc01a8d0d102a3a8c0d69342902b019c1858e93102a09bc11f8e8a902b01940338e8f03e60a1c06290c504a9087601f806700c602d470680f100ca3a3c0868189266e424414086cd213a1bbc8b38ea3102a08746898d0d06164854749421d807e062405a821d102b019c0318e0d01e2043499b80651d1e424436786e9006a046422393291d4e0ecc75a44f99cbe0ed473240b5816a1f840c483b5102a00fc066803509f2206a3f0c4eb0fc1206e03380631cc902d640a80b5031200fc03180671cbe06840788153019a00d440d806f1dde1b3c27586e90232111c23d4815816a00fc0538067002605d40be88150122356a40ac03f02ea06241da817d00ce39fc6ae44f983423bba235c1a1019a3bba05ac46b0342018c03381a51cc6062401f8153021a4be427c80b526aa066c404446b8172029c2358426900f0a1489d446b831200fc0a980cd006a11ac34ed1070e1d11ae2758189007e054c06681d5016b02d40ba801d00ce00fc0c4821d1a1a05cc255817d08d64d946aa83b31ab911ae0338b9d0d3108760ba8e7e8313019c030803f00c6326461980f108d6062462f814d034204f4379870f043a1a7465e8807018e233a403c4eb00c2019c0318c33034205340ea817d119d1a76275806100ce018c61981a101e2053409e86f30e1e029c00980d50d3a07523f0c4ed2655105603c81f30d7106260338061197e018c61980f10172029c40a8189084e32f20c4c06100ce018c6198343195206b40328c81068e324414082df027e1bdc38f83270d36201c06b8415212a1f8403a8c4d0312301220ac06100ce2e1c05c80b507de10541f58417198232ec47084e5092a4c9a40ac06100ce018c61980f1197e079c403c06500ce01846408063186602d405390f103d633041a383430a1206bc6488ca9197a0a0406b82df07de201c84a446b80c2019c2358cbe82f700ec0bd81188eaf008400984b1070911ae030806708d632f410e803f00c630cc0788c99170e1d5c09b814d026a317c28284ff19821a641f7806500ce0184640881510460a041468f0e9047208c032806700c2320405b8057003e1b8c37087010e8a426482a8c8f04ca16b42d38cbb198a4aec1948c4d061632a2411c0b700ce018400f807900f6323c65d85ad04c92056053806700c2004c065809318091d5e10e875709620184033846b197a2e1c34c841b104e4cbc9918caf07ae32ea34ec17502fa0244602446b843a01840338063186600fc4618c5f029a32c427e8cc108d6018403384fd1982104c34e882908ee1d5e40a806700c20084009838506ea32ba34ec06700c2330c03288230b1216441b68825104e0ee42bb92eb0eae1d6c2e4882d1f6a1fac34e86a2918701840338509197d08760308067193201840338cbf060a120201fc0b9014e00fc2138dfd1bb2087245dcc5d18c6) (ReplayFast.packedGroup 6 0xd6c232486b848a18ba434c0190036219613280bf079d218e0b684a490c31a5c42bc16d094621263288314905f006c02591d507a51cae05580ad0e0f099401683ce85af061416b827a8b43103406044918822112614f80c085af0c5c434807b00ea21ac2e2872b10c9061613d85a1030a0c5c434418f863a429a0c2c18504f612e434b807700f60c5c383818f0eca3ed43c3849110c205b416b885d087a129c2d685db0626215c18e8331206e21d216bc5a105ae1122302c41d09dd063e2d0844900f601d41f2818f06f621720c7c07b00ea0f8c20983e506da2234431869700ee01e4476851308ce04ac0dc818f087a181468785ad1a15061613d85a1030a218c44687690eca1f9c7da87870e0e212441783310d6a0c5c6c548498d2e05b425184a50ca2400c1888315063a16b446690a511f520be18b807700f621d48dd88608edf192c187470985520d3a383c319105d061613d85a10d2e2324285850d0826071c07481e103ce1c1c47b807b00ea104c1f1876f0e121a5c03b8095109204340c2882f862e20ba424c07700f601d4231846723b63ec47e48d0e8e0f09ec22381250e0e02544248113022a202a424c07b00ea01e467185ad19dd1c1e42489090e0d23262d088ed11ee0b5c46485c31bb1379e96986c71f65376603d807508360dd41f187690eea402c46648c980f601d420d837507c61da43ba900b1191112643285c310d10b5e03d807506f60f943b487a10eea114422582d7089123de18b885c91db168403d807508ee23dc2e188ed0b1a106c1bb83e30ed21f9c3d085390a7e18cc106868110dd23b603d807511da232420d85910cc20f8c65accb50d0123de03d807511ee106c2c883e30d0e32d63f3876890c70c5c43145a18b420c5c03d807500f221d48cf91ca8b430c5c03d8079066232d46ec87ed0f82362c93685a09bb312e403b807b0eda1e3c446849110c6134c4304d8b8cb619dc338886710de16143414cb580f601e435b86b50b92196c33b86710b42219c43787bd0b0a4732441c1e7254120160b6881e8fab192c801479d862e21aa396c2cb05ed09ee429872d112e09ec3ce888706ee1f523cec07b00ea1cb444b841b07c61d943dc878700ee01e42e188930b4618dc7df879d11011f5603d807508360f8c3b487a10b1a09cc29f479d8e5a225c13d807b00ea01e42d0928b2396172430a8867114a0f8c954876b0972134c3ce84ef11051cb603d80750e5909ee03d807504f6225c396c5c10b8a224c443872ba3321f043b6837707c909ee402807300f601d403c8d8b112609ec39588670e5a16848e585a30b92229428a8677255215d42b986b304561f8420681c501823c0406e8d3e8e5b1cac433827b1b16224c03b807b0f821eec3c787cd0c3617242e688a5255212e4248888109a61f54441472b84f6362c449807b0b9632d4945427b9b16224c03a80790b1a221c429872b04f6081c396858710cd1cb603d807500f2148c2a5836d07ca1d943dc85a12396172468688a48e5701ec03a80790e561cb43dc876d2345362e2e188871b1615fc2c588671aaa227a6c5c5c3110e0ddc6c547d5883a223430f876d0fa9362e03a85c3110e01ec1f287690fce1e8429c86330a2e219c6aa8681113d355633992969a1b19dc8c44cc9866a4af265ac7bb0f9a186a658d1950d09324629285c30a9132160a89342985b187c9138686982b037c04a4c0988160a7c2d9860696c710440e286af09c923860f992b291bf0dec91748d186320c6c4f048cf8962118a465c58d0b0e16445b148c787562052416c82d1ffd230e669882da6da4d2a414c1ef051a0882412c97506f625b2411c4ab103f10f425148198a5e00ba401c65d1f6e1a823f0c1fd202518160c38fb08c07102424e84e488db040484f4393831649a40b9421b83ea08c20c4c603017e1812097c5d30d461ff439e87a705c218e42b340b580923f6a031c65f0a2e39a4341403f8ac24b1a009c03f002602d4031812f074e395c1d581891cdd04be0318061187100fe01f8013016a04bc1d683ab00c602e405384271ce504be030801300c600fc97c812e807f004c05a803f04360e9c1d683930a06018c34c93651cb10e4e0318f5f1759086e01f806300c2004c05a8b7f043645921c8c4891869086e9b2936e807f018c0308013007e04be98c8c36807f02d4009806307560eb47394013816a04bc1d383ab075a004c7b58391263a00fc097814f016a0e443f0803f025e053c05a83ad074e00d4009839101e213f410d8ea8825f00fc05a839100260e4c0a68061025e104c98e846d074a31721c9c391016a0e4c3f0c82909010e4e0098391016a0184097881909fa11a465a83a519a9015e21a844a80271f841c88057016a00fc4118013029e4ca41c9846d00c2200c997936518c6120427f936119990e4e3448f5f08b211dc79a84690726231c236858d269d11b60308ccf263a31a21c9c0b9014e019403092e1084e232c66785591909004e1c880b50726004c23b88288027015c1c883930d1202d4010801310490e4e41187e108da207c97383930fd9208e1c8882309d6120441184eb007e053405a88299e223cd2412d2e925c5208e01f814d103e11b61c880b500ce01940108013070a0e1c23b881925c620a4234846d0aee4b842e48677105a206e36586a08fc302d41d483ab0fc2)) (q (ReplayFast.packedGroup 6 0x188c205859d079e1f043df801b06b61db43ff812907ca0f7c35086a30196060c1f7831f064241446dc47698b8a27641bd83bf057e18bc20983df270a1da2809c5c513b2146480989db0b3a209641287bca74b12fc35048618d2e219443053a3863626329d0c31b13154ba62e28693077e27644e7837b05964e8433d92e908162cfc1e783670ca54ba61b092e8a74317144ec85192026276c2ce87bd0f4214e42c092fb13c143ae0b7833f21d6128a851c5170cbe428a9cfc2c70cda1af29cec2c10c614e6e11c868ca7330afc1a550b1a16218c28ccc79f0f0a1de43338433097e46629cbca47272b0c5c55a5393858203029c5c2bf0c594e163d0904aa6ff2af42ec8aaea097163c9525013a096278a4bac6710d611d968098764904b1e842c185388ecb209442b876512ea4ddc4c1537d94060c5c53749758eca25d28e1c04d012d25d618c937c8ecb209442b876523864e149bf8974a6f70c5c4be4975904a215c3b291c3077e4e2c8e18361062e0efc4ba897d12fe447c24c85db26f60c54189896b0ff6193c18e86690d4617242ec91b112ed4e2e18b885712ea25fc32e91b726f714643dd937b0b39470e1b08083077e26544c791c30cae4b2c1e780bf07fe102c9c5898d0bb249bc3df87ff24820c7480e84990d31470e1df91c3131d4e463259296a387262c1bd8519057e473c31885c9082616748e183de90af12bc42b47658eca4e3e18c9380a717158c2bb82330c5d1d9618c876526ff4b2c9aad379079d49be28f85d90b391d964128361077e1d94937849906260c5418e864f05964d7c28c831b11a2278c4e78669271617242ec91b113b549be3b2911f11a11d9641283bf26fe1264189831d26be0dec18d89e30cba1d941ef935508261fec9378628a6ff20941df86990c8a0c3c9af8519063a0dec18d89e30cba1d941f283df0302104c9bf938b8d4641642ce537f8b9218b41a2838317691d9632e87651f6a1a8c9bdc5c9239d4d7e18d89d890cb219443482d726f52096412937f27164d7a9c6c31714054e2e8399377862e25b29afc86526ee09441df8a6f130629ac25785192306447c3de935f14e54dfe18c882526fb0c6c4e8482590ca4ddc12883bf26fe41cc9c3907327164e0c8c187c1062e1db4412937ca71725a44c5837b23064e263de87c10f421db446f827907c94e1e4c79385862e25e29c1c31712e94dfe432937704a20efc18c937e8e5b19ec396537fa6fe4e0618d89dca6ff0c6c4ec837b23061f043b6937d87be104c939537b82da049c0cc537987fe102c3144865805200ac432537790d24b2c1e78fed040607dc1c2854ca6e31604953536f8a723f04855528f91be4a3c1f24fffa3b23ffa9b1c4ab0d3145ae1ff916aa6c311140b884a2a6bf1e8494d4eef88323bba809c33120261ad424c87d4a6bb1724315535b8a324a6a9acc3ff079d4d563b3877308a2060c1f253538596484a1b0c361080e0f3a839c4af02da41ca9a7c64b06291dbe3b786b4a6970c6441e5349822a40e29a0c3ff0a154cfe0418fad08c2118c1ad933d823a00ba99cc681215619843318ad0a66f1314246532f9f5e298a464c083005e0484464442f89e210bc340532d89761cfa995c4bf16514c9e00d835b264d462e32e918aa6530bfc17a532788ca4c7e07e8120a63b1e248df53198056006c09353098f7e460a05cc2c705b1008601080b8a093044c82453018f721f2a97fc577045a297297cc6630d054bae2628a78a5d308b42bb52e782ca065a05cc0b907a94b8e3bc87aaa59b19dc2be52cb86d20d6c2a351c994ce47245374cb18cbe32c4945518d8cba46348cd52c78b0a4a9a95dc5d30b0a3eea959c1bb253b04040b952998c761132604c33118114a460ad926d86564b32934c48d098a2a028e4d1c914e949865488e931579492e3f38686a48f1f943435245863a486e0ad8310a433148c8d85215858a0c428efc41f0c31473633285d30d4147265388e9314d146c63398572963317342ec8b1895f712f425f8afaa3470454089890ea33f17342ec8aaca33710d49465199889611bc1d184ee918719c48ab482d905a230a813c4352302409c2255195863a4d5a8bdc055071145e619d92cca2db0444824516b881618b23fbc7f70d0944ee1ca8564a20f17342c58802a1bb42ac3408661150943161bc900aa1231de43f690aaa0e7128c3218698a0df17347dd4dd38d9642926e7cab7214a29fa6e2cdc51ba61a7c6e750658ba6490280cc1b30181404e8d886b49fff1f948554fb7a3be14ea7bbc7e50d013dce14f862e9edb0a7c3154c098d6e1ad433b8c089ebf19c435a4f5b838e3cf618e834e9e2b004c06045a3a32a168a789c0c722d53c460d4906e9e1f032483940638b02018a77cc665267d3bbe1bb92909d4701749224751835e1d42391c0c90e453a7607287f2918f104c463439383660e4a0bdc0f302f5105602e8414992b0eb464a4e95a6ba4d7a749c5cd253139fe0d592ba9cd310cc9304e57807645ea3f8c0d30fe11fa61f987e88fbf0a2c3ef47dd80be1f72431c4af10c5201625688048c0706fc30147db837e1f6a6fec101259537662bf91f89b170a8c90d49098b8a466a47dc5c3239123de0df916c8b6316c480c482f8122013c41742d78e5621a4049418584f6061416b85c10f3923b60268216919b0f441e7843d1193) (q (ReplayFast.packedGroup 6 0x269c777528f8f161e0480b520b826e0c1472651b186b60f4a777d3cd07a20ffc205876915ea302418b8a471492355420e84bd25ee28f2604c31714892bd618b8a2094b711bc4dfc7810f15267618b899c8ed330243b449af8cba198c57a49a7a79a0efc1e883d3017e00b413285db062e28844f886630d0a1f943c48fa91425267652289a714911f064ce87c08fdf1fbc7d7499d8252201401088c313334e044c748c3900a4f62105c32b069504ae14787f8804304a4010820b096211dc28583ff277e0f3c21e835b0255082e105802107a20f4c00d8367005a0ffc20593f5042e02fc1b4900123624fcc11893fa90d34f9425e84bf105f0c5c5054565897a4caa105c021025219642568869025212b44028021087a128c9938361079e0ffc205820b0ce615dc9cd862e841704a421e84ad094605bc0108805264e0f3c1ff840b27ea02b40f5882f077e1db421e84ad094605bc9b08145100a230c10593c10aca2664777898c933326644ed8a5b14fa24bc04481cf026e33ea4ccd3e5097e0c6c4e94565952e159453c420b887a12b4251816f26c2051440293c313320c64105899d1366241c25f8419026e39c24ced3e5097e0c5c4b74999863226bc2b289be91874f745548a95154203e453d420b933a266407cc4bf27c9008609488c3004203e49df83d3005a00ac00d8367041503e607c88c3077e0f4c90592ab251e2a7455793fd1dde2a9a905c8c307a60d6c1b4836707a2102c07c9001025219641df928f15222a7455e84bd27ca2abc9b593530ae62a9c530864b15063ea43c6878f0f7e20048c1920b206d4a3e461812926f20f4c25a802d0042006c94753d5847615da9bcc0f926bd27be26284bd166503e646183d10816469446183d306ce006c015802d07a20ffc07c80210252082c9bc83d1017e0f4c016840b06d200ac05e900101060efc0b9901d13de0c749e893f927474e8c4ed53d193c64e2618d8994a6f312d4947c481267d46ee3f0830ea32f03f418a50eb9fb6093a4f7d3d50bbb0c54188829d04c903e6461802102520f441e983ff005a00ac00d836704164a3c07c420b8962220c46440f987a600b41e880bf081609942ed835b06d20d9c1a990eb200219641df9379096a119434c810d030a46ec28c8317271219748cb86850fca1f8c3f387390f761cec8c1859d0bba27bc16387d905b2082c10782550e4e426484582e500b603e435d49ef93de27a49e889eaa71327dc937cfaf0fca1e9494d51bba712197434283170fca1f9c50e8a290f7646ec937864b0ae628d29bcc3d107a600b41b3801b00560084464869726f14f469ea91baa6f7106427748c382522014461937b270723444c9537b918604a4402935f86324dea2b2c6670a32176493783950b061ef43d38564918704a421e84ad094605bc32c869911861714402938326be25a44ca898b077e4fc29afd383025210f425684a302de196434c88c30b8a4d7c28c93e727a14e0e0948659095a1a642e288050632501c32e94052705501e21e84ad094605bc32c8699118620149de53e78b1e4f9aa02c58f06ee4fa2958c4ad087a11848ed835b2561500e29482130a915006256843d00aa4ffe0288464a37712f43c587fd237649169229042a7fb171496553fb860a0afc12353f98bb249bc82c9240a7ef0c5c50453f58b8a18a29f9c655059619d432953ed94ce29d453493ed14d94fc62c7853aa7df10dc4fc53ed897a4f928cbc65d0b02465c93753eba01a42aa9f4d23125454f9e1bb936ea7cb49bc82c93b6a7c70de4952d2a524eb49d43d553e1886a4f7e2198b30a1d7171487553dd86324e0a947c3310d6e1dbc20585f5251e0f529edc31912ed4f6618b831912f14f5e18b8a34a7870c5c9e1412982521f061e883ff08161f029eac64b0ae54f4e18c93d18636278a9e7c11308994f3618b8a2ca797288418b8a8ca7932adc9e3c31714914f1618b8a46a78728cc7778a42a7832a7c5548eef15614efe1ff83d0a77b0c5c4bf53bb92fe0c5c4ca53b990024ede2ec86650d414ed618b8a24a7670b1c3ec91b6a7630c5c50d53af8d0a412e3f287a520954eb618b8a1c8e5b08b4396453b8a3242ac3f287a50f7614ec1369182a7570c5c52753a9862e28ca9d3cfa914314e2618b8a3aa70b0c5c51352e9817e4a3e0168264a1d74b2c9bc83d4a0a327dc50c8137124140ce132830e9b7328948cd8a3090c3044449b47658c7e19042b941299b721d94430812926ee0c646dc5013882618ba6dcc76510c204a44c1c9d10636260a094c76502521a5c87588c386624c8c04186b70ede102c2fa872b018121a63388f5f11861ac41e78b3f06ce128c1848652904b09448c1476986621dba094c76510c204a424fd38f270d04a6094831702521d9443088250ed221a44bf849f1aaa25f224fc7650d264c8c34b9361093e25ac33482c70a32412c3d186bd086625ba434c31902511da63b288610ed204a2412c3bf0ed214641bd831912ee25fc412926e8f830afc317476d8596176c195867506021f8417b47698b8a40ca094c76510c217141df812927420dec3b4918304e209b4947476986f64e2224fc67b010649b42ed849f10d208049a9802e82531d9443085c5077e27644f192e906f6404c0948d5513c104a63b283bf030a17144b489d90a3219a41bd88510d2e4d8430787690b92) (ReplayFast.packedGroup 6 0x400625a900128153f5e53f893114ba3f5c21b9016a787056ca1a5001a00215029b6c51f0b96167a904c6630cc2294a800c64906625054a064fd7951a12ec53f4541896a50242a04f8d8812139a7bfc5910b0e2aba6b1c5790ae608ac3044541a412150405b84b526f20c849cd84df084a0d9c20f8f69074a0ecc7bf8ccd1fae01c47c683db1ac50d9e9cd936d278619cc8008366a7872a3c55983c12785482605b84b50a824de4190939b09be1094904841f1f354e6e7378a9309762a129b6ca81151e2acc55d8aad09764e6a904ca81151e2aec26284191f3539be25f84bd14ed373e20d80f68a8312d46e784b50a82502a190ca8714f22a6454f8a9b07820c826e7c6512815150632685410a96056c80345419fea19443268649086202dc73892091cde373c2a5900700fe150499ecfb31501373e9048dcf063a0c440c3854b24c30d3411f834e911717740ca81990032078c0494541a58e1504970888aa4132a1c53c8a99153e2a6c93083c1098a4822930ca871f7e2a627fac4b50902119a2a0c2130a81373e3f18fb50fca1e246e78fbf14ee42945494e6f95722ad454883c124c1150610a8fac86d7164455940f98b222a6a05bc4b501f20dac05b843d100a05b426d93f1094d02de1b5838106fe12d407c86030cae39bc33886990a824ab499e865308ba4f1c1698fe9283e3fb4a178fdf016e25d2737d36d06d60dfc1e984b501f2180c24094251fea04740a38e6ea65b0c441898081266d39bea128481084a39bc9e28317265950d625c87d4a65b2894a1b8a4a9cdf0c5ca1a932d13d2282c48a8137083239ba996d32d286f0f0420e8f8aa65b284c330932ca86b285451184bb27f14db61b584b501f2180c9b6543380fe020418940b7816e4b84303536d86da50942638ac50902109434287eb0fc61d6c3be8317143628bc4f58917141a04dc21b8473083616449b683bc9feb0cc425a84630c9250343598ff5286310447ef542fa66e00bca15c1690bb950968bc816922f246ec0b281449feb066c0ca925102ca3fd2a10ca25215a285aa0fcfe9033606549288169014e00ba99bc2d105a600ba7f4c07f00fa06621b5c4b501f2507ca1084b9285e3fa479a942b278e509425a8465023e04740598409081a3fb499b836aa85f50ac25a940aa83b0c4c1888081283950aea1080f906625052a10c0f9284250aa3eac7d5281950b6198834ca85712d4a0580f928531924a06494d87822532a13c29304c950967ef84e12182508e0df855aa84319c4a06541f887a205c402816d09b6129c1e7802d0bba5076325941b866240741899419853e1aca562c6610cc62b12a0bc36b005d46ee165833b0cf246ec17e54158ca2192418881bf28271384a08c4110d65503e05f84e08b630c3c2d88652a0c3046483081d4a81b0cc435a540b8902118207cc4b501f2502621e8817100a05b425384090ab6139aa03c6630e7d3e762e686691f394f9e2e6841d27cd4fe64f98faf083240329f8c35b079d4f662e6933481f3137c07c53c78cae0b442948652898f0c5c51840f981f2131c9c2831714920f0420c91cb14314bd611a868ca41b164434351cb89764c747d44f9da5ea1a8251ec51f0bb2483492040f9a396131c25a80f9062e2884512876d26f227a45058a230cd212fc2e686a1083a4bd207cd1cb098e03e425e8e71278e0c5c5228a47083a35540c48a3d0ba610947ce51cb81f2131c73893d9062e472c51053e7a5ea4cd29ecc99d278f0f0425e8425278710647c653c183c60d3a9dfc67b045a148c2ba53a7862e288a9cdc3c127c9131e26393a8a6f3171488f44c7898e4ec299ec64908a640ba482c32b0596241299bc4b50c9a14a4293933d08c9131e9e68e71062e28bc1e084c68c6717341e08fc50c661674128831d0c6e0c4c0ad8fbea45348a4855532b8ba6161430c52e98af215d4886c40f073139c625a86038b8a474a07cc08301f2102430184e50ab702ec0e2901c8a43107c2c884f981ee42aa1b3c523265503e62ad87c1077e12d4402900109f20c5c29083d107a602f41ff840b06ce0da41ad921908ca4fcc88680f9149a289c50c90510976107473840f9a5d2282c07c8a1ea5d312f474993e5147d148618b84f9100a0efc2908a4f144e4ba44fb86630d0a1f943c493a68a430c5c27c88050ab61f042908a252397288c32e85cd083a1a143f586c50b221862290c3bf1d26292c32e86850fca1e247d48a1489f320142ad87c1077e0c5c50d8a2f1466131e5068321886e1314904848c863f173433490ab1f761f943f587e3063e0c843dd86c51f6a472c2ce861b0c32131c29080d709f14ba62ed83d125d20f4a995d2190af2102c1518608a64f10dc99b46758cea0b2c18783110fc205940b489048c6717342ce86330d45156e9ec87c10ed2156a97bc4af05ae06628cdc10d1187071c0ca455b8f82156c46193cd271a466c1b3835b237a0f4460483ff062e28dc5248a21083a0dec25e8f68a33721941e9518d897e13ba2add3d90f821da42ad49a786d2151a2adc8c30ab62196257886510ad156e3e088c3077e40049e689a707a20f4c05f83ff081600b413285db18124f1c9c6841d062e288452389f1086a12f48cd9219058e19a47bf8f9d0f1628f42ad87b0934f230c9e683bf062e280c510918d1491230e46189a69ddf0e5477c49a78f82))))) (q (q (q (ReplayFast.packedGroup 6 0x2aca596c5190c3609a41398fb728e11a9e2c691de8ceb51e45968ac30b9a19d418e86a6a8f3199c85286a1063a173433a8ad8a8ef199c3348ac6a1d312f487454758cce19a45295473897a12fc4a454718a32167a927d24f0bb951be257816d237a129c12f8f8ca8db0c141a6546b86f2015aa34d2850c3d519e25d90ad28cb26fc238546388121382849c0672125518622792e325455156a0e816d282949761bc89d5083213bc3cc87a50ece237c13c83e6a46b515491a5027896a05b492e482587820dec02b90270eee056c3df88250629517e21b928f89764a3c8564f65a5c614fa735ca9f14ae29e44958137098a39aa749c01900523a4a6abc3751ece3d941ec8d56a8bb106c1ef4865832a065c347c04b024d15f6542893714c64e6c80b41d38cd610cc93b40b783a6516c05b88650afa12bc88f816d04be02dc27380b3017e02b4204901d252a129c1a1864908f61a3aa2dc16d2839516652791ef142d3ee67dc8684a8af12bc0b6832f06861a6494a80ad0e56139c431540786ea11429f6c661231d4f9e05e842687c713b41f141d383a650542be52ef817e0a7c914525782ca1044270522989c21ada8e4d2ef09dd10ae05e842aa38326fc7d4463388120f420e9c63303a540062e692288d97470480546338d9602dc8008a9f14d22a1c1ba8a990782015c81387770ee2056c3df8fb50f0e495c3198a9aa0034f9c8008a6f07824724a0393eca7cf2a4c5338375083229dc7379035201532d623d86908d9702dc365816d10ca32d4257816d0ca20b4c2538409079e006c749c127286d1b2e9f392f3016e1b2c18b8e931442280c52484bd06ea1064a1dd03500ad3a4e05b93e70d960c5ca1d8a0913f612f41e08e9327ca2814a038a00a877511c18b92fb13d2289c33482c714160dd42199199097e49dca228801287551563c5877500ad513e18291b8a80f1714339936b2723158c9c8868ca79f50dc9e1c04f03314ee621b84bb202d32d665a85dd200e006401683850a954e4602a8523070a0d6411a8578922f1e3c9dc46cb8afa4bcc9d4857d0d96495c3b68cb5016e4f3418b89fd145e27ac16393911436219425c93f90ff61ce43b989170226114416c836d27854e4621a8917022611343bb87710f7e3ed43c386328f5b1eb43e552578b8a4e4492b4f9d8ba6186a365c0b702b605b49e68f95062e286c1e0843523021e2c3ba93cf122d15f60e9816d283a074c0b680b728aa4f9c2be8ab9153a107455a8abd10ca12e49368f9d14c115f60e9816d283a513c05b81d302da51549f38865097249b42be86cb28ae501c53146cba4da26bc39f457d82da32d42578abb0cba1b2c5599043276e4cd418e857d1559513e0e9816d283a513c3fe87e727ce49b47d78a56a89f02dc0e9945527ce2a6c54c8865289e2a7a9f3c0b703a651540b6926d283a219425c93e7098e0c5c5238a4f149627d420e8f9ca7f3173433486a08afb0c4c18885c90fc21944325857d06c2129a9f3c0b703a605b4a0e8865097249b4a2a9459062e516c9fc940727ce27daa2dc9af0e7e2912a2cc0b703a605b4a0e88650972515418b8a33145a28bca2bd3d90ffa1f9c2c890aaa83b0cc4a0e5455895e180aa29c409079d51461ba900a90cb05b425788650949513e25c93d8a6574cac91392c6a89b0c7485f42c9897213ba008c2c90022045aa25c1e3057a0d3aa24c113107d51061148578a87b07dca1353c3840e152a92cc5230a95472e2e28562a37f17142a741d383a602dc190943d237e29cc5489447156946fe0e980b7064250f48e591bf14aa0dd47d787e50ee6402c53b51bf886a0dd4a22805707821de492c8a5ca00310d41ba8419288a015c1e08773200246fa249c48d2786124a8e5c1d3016e0c84a1e8a67083229bc1e091cb14c950fe7d78a50a63b12f498e928ca87b295c54e8a69287e2a1a0e9c32102ea50f4a20831703a628945239447886a511aa22c375083251120e9c317289227a4331837508321a143f287ed0ece1dcc3cf83e708a213bc27a803b022606940e95449862e50fc21a89f1288f0dd420c83c1288b112c1ef94438ed61ddaa20c317146227ac50d943f86ea198c823543d816e3e5418b8a0313f60f0420c91cb13f150ee2cb86a0a08f411c02b543986ea015a806d00d0d090c8617f8320a86f06540cc80db01250c862ed87e124da05a41905435886a3efaa17c41d283f173430c540b803200b41c253c786ea409a9bcc0490491495e65a90070a913fa621a92569f2b0c5c4fe412f8cd204ba7c5c2c70cc60b8265ac64f0a5217722add0a5206e2b3a12fc0af0ab5081600f820504be0302577c31728411a261cc85768a831974331865f15dd0d9e93683218656059407cc14505e902de07c8541283e50542a084b501f24de4212941f07020dfc05b84df06420d9c9cd841f1e6a3e54229845d1fd250bc9e386891e8103e62a084b5283e180c212837f07a60db405b80f90902502c20f8f8b1f2e32d455a83c1152132d62c8940a81f32a1c53c8a99153a2a6c07c83c10cc2106c65a83dea83f12d421e880502da129ca0dc40927e1400655b84bd151915062a090010ce2507c40b816d2835508e1d38e5ea83f150480094158ce20cc4a06902d082213840579422a8172a045478ab3078210648e5540987a210242058974a00312d4800843d2815) (ReplayFast.packedGroup 6 0x198c56147858cba4eba096c01106e6222c6dc878524da05940ad85db0fc20cac97b9059144e10d49948905143204b432d9466a0b31e14936816502b6176c3f0832b25ee0c5c5498435265224149cd8a85025a196c90a4785a7921464825858f062e1e14549504b944e10d47f44db986e6222c0b68311062a401c9e4837328de190c2188db927c53fa64f191b713ed36e61b980110b1651e4461c7e1057e515c123488b86e64fdc53a4011a09613cc4fc84f320b20dcc0088a4f13c2291c28c888b0ca20b2c4fa946f144a10d48f7878b078236e2445c4f3149e222c5128435097a230c0ad8fe90f161dd4a24891ea3df0b1c33487b0918749b418889f5063a0b1c3349255206d222e279816d095e0c4418e8a4f28b2285c08688c323e9004682c837300220b2c162865109e649d418b84f3156a298428c866928de2a4421a84bd0f621e2c43e4011a0b213cc1b9888b272a13cc93a92f70a3200442ed87e1062e49b40b2815b0bb609445488fe90f1a1efc2cf937f0cf62412008c4f324ea0c5c279817514c22a448f7815b002147be25e8311063a40dc3fd877328d5222e93a831702da0c4418e84af111604348f78a82a4eb0c5c55e51bb8ca251ba82cc4f31137226c5034ac78b9a4fe450ed0590b3d0dce05b837322b246ec1b980b7283a056c0b69425158e28744f68663231e283a56ac5f324e92b1e9d98ad527da2b1a9d9c66310d2463c9c6c31714f54a3e3308663158d499e4ff831714d546ee1b9904b89e602dc7e0ca39062e2a9a717d04b1f5d09b62c5826c965b0c5c5484ac58bda4aac31591470c5109b659687cd0f4a1eec933826d28e129de7e0868691370c5c539437386e639aca128373113629dc2198ac51c5e0c5c4f54e2fa36e14649e64ac5913610cca0e816d284a0dcc53b8ac5241e056c19884f315322a1c52b851908fa24ac09b8fb31ca248543f284b90fb21dbc16e87e11c5d29de27989f994620c5c54e489b86e620be4fe831714d10dcea12941d02da27e41b9889b14ee20bc18b8a12905f14644178435236e0c5c4f351b78cc64eca53bd41d02da056c330918f279610cc330851927660c5c4f4489ba84a50740b6815b0662482444d8a7f14ee146421a91b70f121eec3ec848f058a12e418786b704a217242cf489ba31e29542198faf0fca1dcc1bd844a86e727e4a12941d02da056c279817500220dcc1bec317142d0dce2198139827214649e24139862e5084a1f89f480232a0c548889f11362ad45308433097642b428c866f251e48d490a878b06e60df409c87750f6200448fb49f9a84a50740b6815b285646ec4fc938d0a320c5c4fd89e5086e42b4a1fcf4b0f1546ee5338a65086e12ec33090ad242a1e2c09687e7237650faa15d41d02da056c279942528562b024fcc31713f13f067e09266a8cb3ebca2ad0170efa1f8a93dc66f24f550ae5808b0728be2512a0ac0b7251b171c34c527b826e485231ec66f058e18f293ac5f520364f040605215a8ca123a8f9d2e3245d1db693a88de89e71db427980b722b328a418b8a94945b49ec3e5476d89e61db43d5ca2d062e2a623b6d21509e6505426f93ad27621eac3e0876d1cd7283418b8a788edb1db428c84c522b20f0433a8e6aa2b310dc18b89eb07823d2c8ac47ab8eda14649d887ab13ae29e454d942b098a173413691f325191eae18b8a0d13d61eac517542b94f22a6c262928d0ff61e946aa8dd9152d4ec69d88a86a75b28cc18b8a9e9ff3199c21b84c51ff21a92993c3c1264d4bde014942a8f57199c21b84c50f554a3652b8a9f27f22a6a90ac16d283a51fa8f9d05928e1467e18e92149e970b1c33787b09477056c0ca47ab858e467a3aec75d0f551e1621a93e289e7515405b84f30afa1e1426f856510d21db433a8a3b062e283c4f6920b123128ee53d8aa314b224b421b90170efe1e241e0928c90d34eb45444785816e1db4a3b945528de194421e844502da177400c8311063a0c542578865024e071c97b8863097247ca2beca3b062e2aa2279c76d28aa02dca4084df09e615f443484bd0eda19d4a4484bd28ea522c3c248698eda15f43b68869062e3d2c25e948d13ce19a4a45548d897a199ca454f4b8caa171c8ae8f4a90d31db4a3a84bd10d2522e182944f057e071c1a5831d23e747cc3524675a41e051c01482d30bb915f69e485190cea15f418b8a1913ee248421b82c70cde442480b457d950a10dc1e091c10af9522618b8a1313e2482c48d4785897a51d45598a7f14ba3f5c49887850f0204dc400879b09de1a843088e7aa33f49549fc4f4b897a1db44348317233e17341828d5503123d2a9f2c0510dd9467e50a89f3123a407c5024869897a0c146aa8189233e3d2a353c137126519d625d939b062e2862279d45529021db4a428e6f2796146433a948709e60c5c50589e90cce355450f8869276e1fec3fe88010f4a1cf43c0879f122a0b1c09b82e508ea13bc2ac83d70a7113ce4ea8d5515164edc9f285d90ff620043d287bb0f3e51c4136944f245e071c1eb84f28ceb521473785cd0cea1ffc36286a68ceb4fe433a5487a74e2a3a737d0e9062e39baa42ca2729070c5c5495481a8aa05b4a3fc4af28de194421e8e939d261772a3eca7f14de466e8fa919b23dd51ee18b8a3ea8f32aec926c3171499481e903859e9f6f49347d44c099812)) (q (ReplayFast.packedGroup 6 0x12ec21b82550af913ce9c68a0e86e7004405b84f302520dcc2be856510d21a9c32e8a6b14f610cc12a47ab862e27b2353c65d062e1a144ff8a0f08662a2a279c0b7002204a41b9816d095e0c4418e857d0cba13cc18b8dd3141d13ce535919b14f504a605b801109e63f02008c12900221eaa2d1c331283a1acc0b28ad480231a9c2d1851902520044165831724de27aa18fc519236e162c8838487063d1a9e2d1812900220b2c52b86632809168e27989f90253004409487b11032222c16585a3135e0c5c5108a49097a1a14353899c9117194401048198f6204a427993c48f6304a42798ab50f62299c54647b1802246ec2d1c0110c96516c263453b857a0302296d44d0a7504a609480110596192c16286510042131c29683170b4614643c2865d097a441c40c89e7086e1ec41e0878b1f51206625e865d236e1a1421b86a714291e1650c84371fd1168e4458a268ab7412c504452d80221944010864b098e4e6c1658129241214b42ad91070b45156e52a8a628a5b4e6c9048a93220e294c54741298a32004416582c50ca213cc010812913ea285c512866f097610dc3ec877f202e247a094c4f300220b1416585190ca2008418b8128898f0cc4a0e940d24ae1aca094ca61150619bc54884bb086e1f643bf9017126900860b6941d28dd00460948021279a131c28c812900222b0c01092f70a5a176c936942504a21f840b289050cb619ec2ad8a0d143628cc51584c50bb22874350455b862e0082296c519062e283450d89eb086e46da263c021025213cc26342018a5a2062008c02102524f341008011004204a42ad8f950cba1a1418b93b115de28322adc373004204a49d4420186e651bc3218431002204a40b6926d062a0944188831d200e12bc28c8021236e2b842ad90ab0b16230c56e41398a5e5102010c12915321e14561812913ae04e41008a870d3629e426f8437098a441c54d82bf00420f042468f190f1a09a4984478582522a640948a6902721e141004aef886a287e2628a8a840304a454c8519040204e40948a9f14f20cc4a128437061e295c128892b0cc204dc34287e50fc61eec3be859f24f211c21b3c4b90d6d0806094820115862a1a100c12906e62a7a09cc12909e62a72094c129040204e41b38a1f097a197418b8a13086e095250fc3670252080409c8317149204b450943678252080409c8aef097a441c97b831706ce1c9c21b8a15143e279a393c65d04ab2a2c342420f8a3216748c1825105160c3c18e8f8b03e6095439390990d76422c107858123f12bbe28c8129040204e418b8aef143210dc7f4929127d92bbe1989425025a0c3c4f382511f5e1f943dd925e84db17341364129840204e40948a6695171f943f187891f6a49142474a6794fe19843428a7f090a1f943f187890efa42b49488fd6825b19840964129840204e409484bd220e4bdc1b384bd0cba168e2d18a5f14a71a9c34245a3897a168c50fc6a71f5d168e5408933086e5192094c201027204a4936815b284a4fb45424129840204e4904812914a6298c096c12d200504a609c92090a32080450f8a5520060cc4094815b061e403c8c7825114fa0f042d1937094ab2a1449b932f086e5152094c129096a1964a0a4a1f890a12e49cd83311f5e1adc18787e50b9209443dd94708d4f1f8c3f68fb50f3e410c278831d038e42fa094d2f702520d9e2ed87e105fe0d9a096c15b231d04a61b98201090a137c09c812d097a441c279847d0cea39dc094882514a104a6353812907823e3a353c6a71501282e2e486b093d319743fb48df8506035c829453b93aa14ec855878f8a7a1f9229dc65d0b162a3c15f837b0d0a1f943f187a50ece3ed446f86a304f2172480983e6840304e43c78ac30a76222c100491785fe4e62445d3cb0cba0c5c8748a0b220e288c34282bf0fc61fb47da879f214a3d6c278420182721e3c561853b270a04e43c78ac30a76400c198942502ca0c3c44592ef04ca4f2c12884b50cb2146418b89e9236e1a1421887e504021eec33b9471143e172c0318917144514ee52a939b15262a3428c89d50b1e14ec855936f0fda0f5c8614a55951a146425a9003066250941878a5504a23ebc3f287a50f7651c42e486b30c9219dc54585810b9614e4547891786da0afc2328187069d1e3e09c92f706e604b43c7891715de176c93687e102ca241433d93cb062e43a45338a1e95df4f2c28c831713f627a45058433236d245e9cd891694cf17642c08802922f2a3492e8a668f1f04e4096816d200e0c4418a878f06e651bc321831d08620c5c48b8a13214a462c3fe4917895e094418e816d24da14642ad91b72156162c46189f28f1f05b4128831d095e1974a3e86850ab71f943f187bb1f6a460c82183bf0972129209ccdb9090a13cc97b8139284a176c93687e102b60594482867b20b212f42ad89170f1e2bba48bc801062e291c9db8a408ab712f455a8a83155e245c85641399b7213cc8fa855b02b604e45418ff9215a0c743c6830f0f7e094490a455b897a0c4418a831d04a2156c3fd87fd0f76485418b8a4713ea285c28c843723dd485655a851924bd47d66dc84f323ea056c90a815b02730df42428437027148565308a8328be24d28fad00320b34eac55e4db9802213cc5618b2d965a2892561c16d0622196421e880528de1ab4927488b8cc2) (ReplayFast.packedGroup 6 0x11140b585a315f7514c25345a3895e168c25183cf02d63fb2096c12d27be2c1a577c16709452b8632592e1266d29563188a550c5525464a88dd695bb19ec166865285f30be456ac1050ca52b367c3930d1f35294e1d483b519310b361668a529587013c8824a99815602b43064a8b9f463d6434f8fa094ab10142134a53859e00ba51bc403084d289661e84691985287632e8fb89037197440d400380ba000a4fcc4bf1661255657d8954935f12ec581492992521314493495192a239424aacafd098a2c124a8c14f1955253ea398951098a252a482c955113b12ec4a747f78cfa194a3c2c053024d1db639e87fc8e5712cc88f4675859e0bda2d1c4af0941165e07e8196840b0cb48a4420389661a6200fc0110966080c32c81e70d32168c2e382050b2e19d400f872b0cba1a143f1877d0f0a4f2c3b6831713e11db632e83170ed91e1632e94048e574f2428c872a8ceb007c90487850d0a1f943f187a50efa4a6c28c8a5d0cea2a323c2d405156d165e00f80110966196434c81e7087a05b440286a70f1e065494a81970972097c16882d326460d8495a811f084603640a2933f0b2e0c743fb89e9062e41443c247f7a4121fdc5428a63126e04dc3c2c37712c91db6509843912351cae9c283170f0919d6498843914fd168e00884b30406196434c81e70b8e081400884b30406196434c872b0b8e007c0f385a30a26108c94a816d0ed9168e00f801108ee2414328889d0022079c23b86750966196434c816d100a168c3c79295032e13f422e836101b20c5c50b891f06ee25944cec13713e9259672a8c310756394a482c6a7113b4f149da93ab062e285c4fa8879123d14ee14c853a8e57004425982030cb21a640f385c7113a0814395489d8022498c0f384b30a261434210842322a2097c1a7832d1e291cae00884b30406196434c85c7003e498c0f384770cea2ad44f0889d150624d45308abd026e0ddc43c8a91087a05b440285a30d4e13443c79295032e097c22e82d120361cac4768e191c72099c71b48798cde10dc1e084c5087226fc24648658cba19845a248198cba198c57c45818b02162c556478f82da129a3b6c01109661434289825f084213a2353c011087a05b42ee802d096620148f384a68b4705b49014597802205b440b880509fe0044259819713f240722adc013230d14b61ac839c89e71084211922c864314642ce4247849a443c123431f8b062dc2101c321063e0c8400f843b04061db44d7937d27960de4823443b802226741698a2486430c84101876d087630249be89af0b16121e3c7868088771db4101937d283a056c0b684f30c96503425c93cb086a123c3c587e7103110e6262890484db1504340401f8022079c259801f0c8a192c107ca1d0d31080e0088203041e0b4c25981e7057e2194184834e841f004425982030c8a4a32101c5190022079c3b6899d0406007c18f826d0ab619749d7865d0a3227ec42d885d13a227948db843908761a1415f87e50fc60d3c3d287bb1f6a1cec18e820f090e1a92136c01125ee267400f826d146e520c0f383170a590c7e00881e7040909b6136865d24c6079c259831710f2219415f8165069e1a1418e832d0fc63ed435284b90b2e220a136c31714e9081619590be803f004493181e706622954187834f0c7e0aec2d1801f04c9080e4ce85190022079c3b68203064208141368a53086a25948db86a713e509b64ce8321040a38bc18f826d14cf0c5c52f431f862e298a102c519040a27ec502885b13a2279418f855a9433079c195893c840b0c5c50c8a708407004493181e70eda0cfc1989425061e0d3c12887e10526099440c820303ee1f943dd94710b921adc26b82bd04092956008926303ce12cc19f8331061e0d3c15d915104ca220c00f902a94a7288c513858b0e1341bc800831d0e1128de21a83790b1e4a92519c33b201d28661368a74920b10dc80a48198d0a1a1c33086630b162b323b6c01109661db416286450c960b4c165890514321a640f38a1d1136289451993c50a324ed421a8379103249dc1068a4f0cd227d2519cab514c22a4455e837b0a3210d43349276944b079c259816d10c92876198834f0c461aca50cc76d0c8a0044259928c93f302ac04949e786f249da4b2c6a713bd222e2e5913a904b292c1068ab8903347cc02b476d802212cc279890503ce222c4ce876d16822ddc5a9843306f6131422587710f0e123c0ad926d15e620644b2476d904a0dec5128b310eda2a42445c4f3120a2c045928b1f1116056c0b68b07025a13141e08fbf0f1a1efc8c182510bb62b0493d8944933b0044259816d1d25241600884b3223e171c461c1e7289d1db6219820d0ed9222e00884b31d25097e0b2825e903310cc337813724f611c40ad877f032a1dcc94147b1886e49ea353c3790b1a4a922cdc0ad09d1165e2109184867f0cfc0b283108acb0cf42fa86b289e7004497b84b303ce0cc41a7830f0526099400c9205024e066a263c4d70d6d0dce25991af0d61095621a93ee825b10d421b8b00816f0cf4a0c830e80434abc7df4011802202dc8ac80b70022008451b8317154504a61b08d62804302dc096864b058a194409480110042131c434857d09e619742b28685086e1f943f187890f761f647da8fa90b36165c903412d816e0dcc5618129002221a42798661025a))) (q (q (ReplayFast.packedGroup 6 0x26542c7820d1c411b6e88c92110aa216546b7817d1b2e1c8c36d8e25217238d2391ce150e46385a6cbc0f1236d1b6e0f8826f04b61b6c5654d6f80ea365c6b790e504de1f146d34d979b6a0f646d94d6f9ade365c6d08d9f1b3606848f2c1f307d64b3a8ebc02b070d16960e384b1016a0394289850f08ba114c07186590d3202b4258834f0d5e166c25385a5119946ee0e380b501c60d428dbc1a1029a05f401d9060a35f053467351ad80f209fc1339052a33707bc11151918b1a271a8c7c92b124e12fc49b518b836a0652022c045024d46160a481470152005c7ed400b8016460e00787f886d30da425384a32836152a7c3c3fd07e213ba408c5c5239d1a862e18f8685cb016c02e82e4882b105440844c18baa1304350517589a24d04250516d8546086a848c055042d113621990910899395e15f8e57069d0da632684a3094e0da4a29516b895e447a8a4c409079944ee30c92850a7106de0db911d81c207aa883c3770a7143a61eb8618a1b303a431750c3a2d617a42db48df87de06c446f455f8abe1a02852c2bf239618c431585490a9e1014292860d15320a8c05a824892e725cc18b8988a0b30c4c1a781b31fad319602a8c648f871f0ca21900a905320a481d504b8ac2155c79b46c38cd21b0c81b504784c20042821c0e500c2071486c501381e6067c0af4fe9835e44727cac0e51f1f13f451b4d7182a605446b84f878a4a16e27adc5e70c553c662f385b8903f12b440f47598ee61d62758c1511c3d3a9e33f84809d3f192c324816d232246f2726ce4d1d3e3282744c3bf0b6d39862d983ce9caf0c744f44d93874e3daa634d2270d052bce0a7814d18d12bc663e856119312ba6912868095c7179c47d4829a3ae1f9235fc1ef0d7e20a23bfc14d0efd2b662e08d928f1f12bc3c74acb818e395a55fc4ad23c9087e02e821e933f01ec935473780b61cda471c1a322e922d606688e28eff068409e471d8e3a1b4c0378005044514ee101801087733d6c1dc88b515b23e3c4cf92a1159610dc25c877f15e62afc3c5848f02b614ec8014abf8cc21f9c8d48af115c61a0245ac4ab1e311dfe1dc88b508ee2afc565843320261dfc7ad8e610a1e12e48208d5515d1398645a867109ee503249dc0532012048a45ac3b912763d6c2898511095612c425984b915b22afc4cf8acb086e044422687710f0e123c0ad941c9163404c3bf9040915f19c435882a51ebd0eee23f8bde87733fa4209893b1eb622d44588acb115e108c1dd85f30bda1364574839f072a19ac7308671205e11dc55f843306ea51443bb87710eb61df41dc847302a2053c7538d8f20121e12730c93b15963d6c5798ae31f0a3e1c75a847f1cc2483c7328151029a28943f98dea9cc33e1c744882315b20f442448f78915f0eec2e48af115963fa42098429115e02ac57988b39aaa181a457c5910f07186491386ad8cc21a021ddc3bb15e21ab4457859115e50eee7f488b51162108c1dd84fd1eb21ada1ddcacb1eb624ec4578af30cc20eec26c850d095612c42598ad9157e45b44cf43bb916222d47ad893b1fd22b2c4578af315c6198421184130292030419e86b7201e12e42698ae9073e2b641ca84371d62398423781510f061d6c1dd46ad8d5a22be338897509fa40ba356caf115963fa4209893b0d3622cc4578af30cc21a043f287eb0fc61e24362877d0c32187c14286ad0d6212e42698ad9086e11bc238848d07e604d47ca85e30e921b9c06184289f2b1df482046ad95e62b2c33086810fca1e2432591a50972134c3568ad9086e3e527f4c41312763d6c26b840508420ffc20086b112ea4aa45788acb0c92196c5798ae90b220e547f487e50fd61f8c3b9875b0efa410c1dd84a115b210dc98b8472a08712ac2588ad928722afa571c8b51162163c2c48ae315d240ae2e28ac5958a403a80bc0e5085140560298384a0271dcc1ba844a9fdb13642874fe98d0241142c88ae925562bc27ebc0e9214102de359829f016e0c4c08381729f7307a47ac4fa18b8a15227cad21b091d3d6e0f38f5a9f1f0c6452e45f38be646b27c5c29924753d6619c8337018114ee32588b511623d647ad84d709b20cc4359853b214d3d6e52e8319133d3d66325940c9e33134c2874eff9b9a327c0a78e4a9d8f12f481b4ec3809e014c0c94e95815602b43044e93817602f43044e778b8a395632b820295fb3a546598afd19a533467d08f83075a3342729c24510593946324864b021538e633d822d25d138de293837f0a8d38be0f391b89c33054c0a68c2a8d9f1bf43674e11815e139a2b7c56f0ca538260f391709baf19ec2bc4dd38b8a195c8ae85c50cae080c00885250a9208542a38dd3158648143184dd38cae171410180110a4a47742a38549040600442de9009057e29540f1926106161e140c949f98336065c07e921c93df27bc4fc8b4a9ae729a402b8a8698b735cc62d8e09182536e61bf843f08c9364e2f285b89a8f01fc040831498cb020c6324d3d838a0c42691cd231dfe351c1378ec69a47348c13382751a79348e691826b1d85358e05493e699572cc41e08b4098cb0d6c0174c0987a6149c1ad854c968b2d146c98c1d02a235f209ec0f102792d165a28c3902a638425a2c14d029e3192592cf03191a0e9c7824b058c9a129a2cdc0a90b352c0e152860c95fb0e9465f45a3895e) (ReplayFast.packedGroup 6 0x7c436b908f01160014019825b18d90a269b285c5230e009c1c341f1810a348a0bdc4b1038e046422e850d0cb2144c20189b70d32429c198936524c6115c0bd878f0b3608120bdc4b1038e046422e851300a619641ad8725234e0e1a08dc4b1038e046422e90b70a19046606380a3038e12c408c811b0a261434095c4411689046e0f880c70146060401d844709d6365c2658075025613f4899817b1bfa072485a80ef0512067c0eb870f0e1a1bac36b912d02350a266268c4918a2017c1f682eb05da312c62181a3051a419a0bdc4eb186e05ec0cf8c2505120f6461a428988124d1a0bdc0c703ae1c3437e83d9186a10249608485093a4afc612412b88a607c408c80c70146060401d844709d6365c26585a5038e01d425886590a1e45540bd8c3b1866316c0d2805f07f2075c386870b0dfa1b5c36e808b069230941448c29061630bc1488283187e04ac20289b685130a241358c2f068204aa1a4cc3b02b6404c91e839082f7071c258850f22aa114c0f880c70146060422384eb1b2e132c2d28dfd247a05ec0cf81d704131c3437e90fa82f7031c0518dfd03e2132c01d818100ea12c42758659088e31546268c4f034a017c1ab81d70e1e1c3437586d7011605ec35d811b03da08246209127212105ee6fe80ef24da051a08cc0c7014606040428e0903e200ec22384eb1b2e132c0e384b10cb2076c387870d0dd61b5c08c817b011603bc2e784530d3a143c36d8145028e07044ce82ff06911b6e4068809038e309436d84a10e4a0ffc34c89b70b5a30ac1358c288db705cc05480bd10d51a7627e90b5186e30941ec87db1869173e25885130a1a173c2208c248b4b071c2588477207a14340e48c38899713ac06381f1007606040a9869d03b507c606380a3030212c4265874f038e143c89986db033e06840f88dfd0b4a35ea36dc033038e143c89990af0e261b6a3a7c4b1018e028c0e384cb0a1e44cc98d8c1a8e2737f493681c8899b102496044cb8826071c06380a3010a38240c0836d09d61c4c6fe85cf08ee13f44118c4503ae240c387870b1816307c3a7879107f211a426689b50996197424286851f921fac60c875b0fba16241de490390460eb46fe8c0d120630760a88d80981b0eb46fe9155100f201c6c048239bfa455460b8d77006611aa389d155018e028c0c084eb181a067c0eb870d0dfa1c4c60e88231bd23f246238de2983b11040ae8d768e27031c0c084eb014630340cf81d70e1a1bf462b871301ea057c2428fc918a613f49ba8c1c8e271c4c6054c57818e060427580a3181a067c0eb870d0dfa11044118fc902c2314e62983ad183e122460c4c539c0612246fa4441896213f40e1846308820512623c48902c130368aa8c0d1b0a0eb46c44c45834a06846bf48079c0611a46f54713875a36022e7c4b11a09169e029812085670d7c1c34259a1664d940e280c709d6381c629805b03420764387870d0e261c2c368908f0d8245342018c4704b2311404091870b9e16b42d382b28b9f1c9430482b3989e201c62b425980ea09ac13f82590dba0acc2ca85cf0c1e182462b4d19a17a0aba629cc5302a2381a682c50d11ee118a608c387005604824dbd151134303ac214486b88520814435499d815202f4214486ba2a20d3a392c3ff27e11b6e0a892ed0b4b0eac6bb4415802e475a0f8cd851b0e0eac60641c983860522095cd711c32304206cc055005e0dfc84840a3838e02d407180a320e24612051c1c7096202d4072851301b21174704850f2266038c2758447237608f412181f110d6105405181c9025606847208e3d075238ea095c0750b4a36f46cd8dc11b4e36ec1f681ef0ab204aa2d2c17d1b2e075c7208e3b1c2e389c387855921324b220e4ce431b2e370a051c1c90b4a017414080a30e4a1b6c6f6472582fa365c85c8e228db737fc6d283ed20ad028e140805d00ea1b6c2b083fb259e028c82b800d1c3a46dc6d046db8502017436d817d1b2e42e470d46db9b3a37941f890568b4b169436d8dab1b2e38aa36dc28500ea017c1fd905701463b022d2ce331b2e36ba051c285014507262bb81a10db6169430a872503920ea471847258aee35dc733817d138d16960d0809d1c3a16946bd46db834202747118d830b4b05f484d41c98ac218544e381c912c510562bb84150e4a1b6c2d281a11a0a0ea468447259a6234cc1d48d2c8b4b16941f683fb1acd1b6e6818ced1ab635746af814d0c2a155c4b145a58b4a33dc6b28d6d0c2a15844b1814d1a1116962ac886726620ea469044159a8235141d48d4883e3071c25880b501ca144c02491bb04860bfc11e80d908ba382423b850f2266038c2758659088e16941a786af0d32166c185849d0db6105430785c1153215444ce87251a0235046a28d431a6a34a40d083ed00f607c414387f88e4b487c15a873321321c8c8cd8d268e4707c41338724882b446490885510b2a170c1c383530e4610544ceccfd1a3e346c6908d1d1a32068403d91e4882b01044ce8d011a6a34a407881f1050e10524ced0e51a7634dc67f8d391a4e0fb40d0807b26611c8e6728cdf21ca338a36dc6af063a12e40e386db0b8a35bc39189a1121e395c044891f133a285a4d0cd7907b235ea487c08920a11c8e4be89e90e4626844878137136d35be0be8d970e4625f64be831713251c8e4f4897f138a)) (q (ReplayFast.packedGroup 6 0x3e040918cc301a21704318819d038607140dc8e651eaa3ad40a88f3704724d9a091c08f0b8218c41228f36811f1704318808f01c63f6c12280491e460ebc798408f8026170431485e9216218c403e923b101220b40918cbd18be0ebc657808f223d05868ee8382811f165422c84f7092a32ec1f584df090a12bc24b8383189a32440cf8055011e0e14602835302f20f0c3b081608247004c2e086290bd242c4318807d247617944048655102a0ed475780cd0d32116427b838b1dea048c2728b63033a070c7a98c851cbd048e0668485095e125c80483831d0e32440cf8055011e356c019817902c21bfc368806f02a6048c6f24495892a13321c5c23319224bec1188019071520262e092ad0b76179c40489750c5212e427e8f34906320dc18c88308163107427a407d8162430403e8837906e0c6c42a407d863202c403e807f10da064c418486d8162008c00a886c90630c5c418486da1820482058cc6d18de02c418b886c816316440584c6f8162164444c4c6d815e029463681eb0d3b02046a3943300220cc4327869d11a931b663680a5002a009410b82bf28660d0c8754c6d8cae1714a1983451faa18c2600c34328652c16137826b1b3502c605880b3004e0e62426c64b0c9e15ca220c08907cd02c658288a101620c6442640b182ea02c403e8081286643041a1834518023c147858d4d04fe09ac2204c01875a02c25ffc51f086e4e7a5fec3ad10292c16040807f269e4a5a479c3ad1c1918268b2863085e702cc057881708ee1382058cb0511ea50cc19882f3010201fc18a80b10c9623ca179d43305e60cc430488a1062e21c2424cbff10922ff41338c00909309ac1378c6e816302c41798d2101661834012823110923202304cd21016602c490c8bfb0b8a1822424c55910912fee29186730af24bd42b142f3814a00547ed82f291eb029400a8fda91df337c29b8cea91bb139c25584a685e7237417988f525f623ba47ad2fb11e92c161658d4691bb0bcc66288dd160a21242ac88f3a52e23d2424c0b10166020403f88490c1a349c46a4849816200941188083190601fc0408849191215544798d270b7d2c16582855925e623d2582c0b1004a08c40138015074a0e1c63f48dd8c96351a46ac0b30162020c0409270909331ec2cc8c8885e7212458282f3198a00540128d55013a085c46a846918ed2126041808100fe237442484a891bb1f746368083010201fc2558849094d0bce6628027002a23741798b05102e0e941c48c30960b1f7469642f3a8661f7417948f982f20752179c0b3015e020c011807f0296139c27482f309562c146eb48dd97f650cc057802311ba052c04182eb19352376a1988dd015e008c1e0814b0cf60bac1798dd70a561a3447c48dd815e008c0a5808300fe19ec17582f31bae1934254868d11b92fee0418c3500fa2fec013801507b60e1c6184c6d8166384217bc67b05ed1f76040807f06620c4a17bc22d0af2193c17b474d8fba1d3473f4bff97fe31b413a8c8a9a5b02cc05784e89a53020403f88489a4f193c18a4cc5804e00541c3807d180a020c65d83db195d23be2c188ee990333142ab8c809a4710dc1e08f4b0f7a1672690c081010644d249cc37b14e5248e070910e9203248c49c81151201347e32a865908fd16062c08aa10b0a2a9268ec6570b1e16245504d1b82da49b268cc3ff085134165eb8bc3174242045e64c9f83ce1432649d05f0a7131e6140822298eb0e0c5f14c698a2e4e7a62bc1f718c931563228d4698a7195c32c838298a301248814c4f8cae196488149ab9356044c4c9494f8bea18aa482c94f120a256217ec67b05f9312e94f8ad9199120262e085e70c5220243154c479dd2393c16f8f20988b06cc8664c43837206cc3ea4c418b9643a49454c398f26178a61bc65922b930be2fb8d0c98570cc41a54c2980324482612c04b012d16862d08576981b17dc6644ad988223e2a4dbd4690a7d240e1ba858f1ffd222e0df8d3c90fb19dc2fb857490d7161c44548239a3242ea406c659264920264ba914720591e4625e93348e9f03c40d090608e27013488246eb80a6118236dd00b0866408236bc43710f91aee20883908d3b14ac56c463b809644122e7c4b508c9169e2bf85d30cca40422d2c5e522ed132e040829f1fad11ce34a819488af062430384110d690d26200839e86673d6435a42898c7611ca12cc50b01d214320edc477205d046e0e181c909d20ccc95e411982323bec7bc85611f25046608c8ef30aaa3bf208cc5590aae3dea051cc690c3d02764778871041a2282045c4b109d6196406380a30302046422e811b01160a2434c834903b6115c1a0809d04b1115e08c845d0962071c32c850d0a26100c4db834e8693014c1a4444180663c3a1c8c2a50c110d262a291228513327c0a88e4a84b7117428685130cb207c212ccc9302a238fa0f8c403136d076e7588c74813b031c873909b0db2027438881d68117022c0ae417b805204820aec4b122bd022e0bd84eb0302031c0ed870d0dae1bf408d81c70962046422e85130a1a100c0518659136e0d441a78331065a07c404590e71c7e057412c80fd0b4d022e2018053038a0a2421486fd08ba031c045830b04b2057470f41f180a61514608408b8dae096c1c385c3242207c4045897912f625fc01985cd18f1096e1bf85c70b2a) (q (ReplayFast.packedGroup 6 0x337467080d119e210046768561137207344a9419d8ade33a46bc8ce705d606726bcc0171b3e101c1ff8ced19e202b46bc4d9f8202336c03b810907d20d5c670805d0dc61c0405680ef002e33bc73f8cf5081a100c6768cf11af30eac7ed8bf89acf06a408480ef005607cc5f8908b02c60fcc38c848519de423c1ea859504b9356e9628cec991300740118c7701860344060840519e131b68c183968adf040418e8103062115ae1f883fb19e23f1c676435798da0a1e63b81488213008c13e801d18ee04241ab8cf900520a1c2b782310bf2030467b856b19da0ea463fccf101ca23761d68bf88adf0a1c6a28ce5050635e22b5c2870ad60d5c67c456b805635021abc357050d0426143810919f20d5e1428d66867739fc6774109821210142078cf1058332246764109804609f400e8c7701820a1c015801700522e3c99b8109051e08c4303860d05820cec63f8ce4851f15ac2b741098056008c00e8017266e0a1c13e80ef005231dc0828445021233641ea8cdb19de0a3c2a8857119da0c443a6911319e90a3e11891790c190a1e13e802919c20a1c671826519c20a1c671828d19d20c2c6ad828f19f231dc1ab870599ea0f0e35788dd088a13a21abcce1050e338c1478cf90b6633bc2ca828d19d20c2c66d80a101de00ac2448e7f0e0a1d8c1e18357221a33b26adcce1051e33e42078ced003a362467ec28f19f231dc2028cfc9a7b1ac432385b68e8706c40ce82eb19d11bd614784690ac21bd2174c69b19ba068416d80c3014a31dc034815101da339c1748ce91a7a0c9c3a186d1046a356a6cec2b119ba103c6cf855107420d646ce4d9f8502034c0f7822320b6367c67a83ef256e25b603d896c9b3f44cc6cecceb1b370ebc67b4d97853242826bfd05b11c131de6bf8bf918ee33b405e80a91b2d1d261d887489b2f0e646c1c01b1fb5034606880d51b0531de63b8d89991233c26b6c55919ed31de6b68ce51afe31dc5fc4d6d933a35fc5fc8b630c1e35fc5fc8fcb1ada338466f81ef1afe2fe41588cdd01a60a0467b80a919d60e946768fdb00363f342a8822321321ccc15a4d8581a6033c6c1ccdd05622fe26b6cd7f1ad9350e1428d429aff33dc05e83b319d60eb48948cec9af331346744d71896211926b7d16319d932de1fd83f7196d35b63db8bf89acf35146724d6597f233a414180cd12d2337c411826719c63ef46afc3ad19d9356e85d8cde9a8b08e46734d438c260ad2696cd2d20f92f3e1d98cea8e9344a4675422780ce01f4060921704fa0a8414b8ce319c233940f9822704461c843a491390b322f3c6774d418ae24b12696c0371a5934f6141829119ca33e40758405219523be073904e85630ac43dbc23d19cd0ac63db88ef056233b2477d0fd19d60e9467b47b7a1fa33cc67c8d3d19d633dc67085571246337c47792c9075e1c8467887b70a123a9c2c94d3d99ee184c63d4bcb87660e841ac8cea85633f7400d910c844f01f42ac855719da442c67c400d835a016c16f82b10dc2425484c800d044d0ac60038009260d035e30a80d704fa0a8414e8ce119c62f2c66f908b1ff60ac237ac2270dea4ae269dcd3703b12b560818ad49a730eac6784d3782a2320a69ac27f244134ce6768d31875a33da46ec1c50d5e16cc46e84e89a5b339c11a8cde9a4f2d8c66f40e380c2038c0604d01875633c427e8cf287d7026c04f83ed07d60fbc1f88ced19de33d467c808323c22b644e88ce499fb0a041438ce521a6338a662c4050d5e13f42734cb792da33b2645c3651f8d32261d48cf6990b31bc9114c83829633623fcc3f90ff233d2640c00d044131fe1418ce898f7339463bc24519cd31be1d583a317f243f46754707853e102c2d987068563099c1584c6d85da339a627c3a519d531361748ce697e301e49b94bcb87562f2a3fcc3f307da33bc678808320851e4e3098557060e177e03c807719c60c2c66d4307850201743fc86e503da07cc3c98ce30bbe0c2c2ca83070bb92f3e20380670c26155c140921719c6422c39087490bbe16541b04bcb97f22d8e1218ce695df3fac67649d1837210340338cf700fa27448be80c119e203841da8bf893a315c467082810aa20a7c2f88ce300f207cc3fc8fd919e226961f5896d9fd633ba4b4c23519cd244e1fd8b3f19f106760ce8148920f00fc67643558ac20d541fd839690db21b465983ab1ecd21b61d183a71995218610d824e90ab3ebc5734837906e09bc1338d00906f33f41358e16902b0bcc4a347618ec220544b6811312d12056087811113a11d8648988fd022a24422f4c4af15dd13de99d8c9689cb48ac6ee44cd899a37bc1ed8cf0899b0f741eb8cee892f125c2ab855917e1125e5e785551795125628484828717013c6274389862a06f418743538a0e420a091c907134a044c4c640278caa202401385c11fa6048a179d1a310c226520e1ce131d4a3a42091c4031ac6139a047d1ed00ad009e2e086290c62179489b808f004e048c22c911e8247170431485e5226e18c404786550d3213dc23d40278b8218a42f29137004e048c64a81791ed60e9c667417987560e8c65b41238b8218c431485e5226e009c12281231e860e8c7964123874a0ea4793408f9ca61a42013c08f0026170431485e9216218c4091882d1986205401381792725009e00a80271a420bcc1c44179811e) (ReplayFast.packedGroup 6 0x73467c8561020233640b1856f05be33a41a08ce6839b0674672810119b206bc11b8ced08d204240778299191200fc84a81cd05be33741a28ce8807f003c66d802b007d07360ce8ce5053232240808cd9035e08dc6768469021203bc83a8151235e09145fc419d9b0a058e0808cd9035e08dc67684690212038e6b6800a807f01e403d8ce319de102c2d9817107a9002e3a9800b072d003e11b8ced0202336402d810900ee069c1e78ce101c633940e68d850aa2003c67a846907f21b9c3aa8c6c801f038c0e683cf0202056c728823719da003c1f98cef122615e2007c00f19f2067467486af0046038c672803f003a31dc6c2833b0182040466c81a700ee016c08480ef0dbe1bf40b184850b3506760718ce5079e33840808cd905be0672071c00f19f20f3c670810119b2069c03b823719da0424077801d004631dc14c8c890676030407180e701d62fe466e8cf102a20fb4673873705be0d04674433b801e33e411b833b19d907360078cf9046e33b40e6833b880a36220e6c15b0056005c00e8023073608dc676810119b231dc0ad800f19f2339401f81cd079e338416f8ce9078633d42348023003a03046c281a7021201dc02d85690dce1e5436f86fd01de00ac19d869b099e12142448cef0b660f5219dca990b660cea1e1c023003a0304015801725864cdc1e183148ad3040466c83cf19c2073416f8ce919ca00fc0078cf902b608dc676802b002e00740118c7707d20fe41f980c119ea33bc96185b307374cdc18a41cd99ca00fc1e78ce1046e33b40808cd9003a008c63b819d19d207341f483ed0ff203049118bf90f8e33720e6cce5033a33a46c2800f19f2040466c81a700ee08dc676810901de00740118c77212a11a467a8cf31fc644649618cc521e9067601f8d85079e33842b5823719da040466c801d004631dc1f483ed018233c4072922317f2425c66e403f9b0a003c67c83cf19c2040466c81a7046e33b408480ef005631dc05f82a5053e33a467182df033a15a40b183f907e6121467a8cef07aa17fc274400f879e33840808cd9034e08dc67681090ac20fec007803f19ca36142d782df073633a201fc00f017e08dc67683cf19c2040466c81a701de31dc149829719c633a40f982df0dea1f7c2d78cf519e61c6406886fd19e215b40b1400f846e33b41e78ce10ac2040466c80ef003a008c63b800f018603440608cf108060ffc67a874d19dd003e11b8ced07f60f3c6708561020233640d3807700b6042437286e720b61d542d786ff19ca073401f8bf9001e00141cb813720991bfe0808cd9079e3384673823719da0fec0d3810900ee016c372905b0ac208fc9648cde8b5f08dc67683fb020233640d3810900ee0f3c67085610fe915be11b8ced02023364077801d004631dc06180d1018233c420183ff19ea1d4467743cf879e33da2b5c10119b201dc0d3810900b645ca2b4c10119b201dc0d3810900b61b9438f9100879f08dc6768ce7047a23721cdc297053a33946718d8517e10d5e3db8ce085d733a490b8ce2850f040466c801d004631dc8a380eb19d2432c16f8ce084bb0c2c6714237a27a100467880ad002e3f6c113cbf903570ed467b41a99a8a33820cec6ff213207cc082c2df0441040601581ab19f204146ad819d035633e41518ce102020a7c671905505b60a1a080c19d035633e41518ce100ba040466d829f19c607cc14c8ce51b0a06a405f8077021203bc01587192132423c37e86e104ba058c1f98595044d04160ce81ab19f20a8c670829f19c607cc14c8ce51b0a0a9467480bf0202336c082810302122e3c2a8856919da359c3818222835706740d58ce505260a546718ce1046e1c64175855121150bae11b8719033a06ac672829519c20a4c67181f3120e067405f839a846f040466d819d035633941498ce3052a33840f981a9017e0424077802b211e1bf412e81630b2a1664113c48507aa33ba0d5c22719da06ac670819d017e00ac11583a0844f089c5fc80590202336c6c281a900ee04241fd86e50d8236146a18cf6844f06740d58ce10536338c6c28723046e337a0e6cd850ac24cc469341ab805615ac6c281a90202336c03b8109033a02fc0158c77073233b42b087f505b605220d4c19d017e02ac0808cdb003a008c04f81ab033e06a467a8cdd19d23f8c1588cf917f2073467683ab1a0228dc67841cd98ee089c67b419d805606740e6839919d907360e68cf90046007463b819d0182030c2b78ce906ae33840808cdb021215841fd82ea839b07340ce85af0c16183c63b8101020615bc67483cf0e0233bc011801d0182030c66d810901de0c5480d8ce5056a1cc437e8e7f0e0916be5c78101020604141e7870119de15442b485af19d91c062d98314879f07340ce856f19d20414081802b171e2c0c2a8856919da16bc1e78cee8b5f008c00e8c77033a0304061856f19d20d5c670810119b604241f982eb85d6067c6428cdc85d701dc3fa82db22290736011801d18ee067406080c30ade33a41ab8ce100ba040466d8077020a040c08480ef00562e3c35586af0ca633d40d582eb19de0fd40e642eb8b5e0f3a0e6c6e30e0239fa0cec19d0ade33a41ab8101020a03446448cf108060ffc25481cd17f2033c0668ce5068a33720e6ccdb01a233c41ff8cef080633d4244840119f20ac40c985770562)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa040308bf91b0a31dc20081a919ee01f4060829f19c607345f88551076603ba0e6c1a902d633b4033840118ee33dc03e80c1054a07320d4c16b19da089c0d48cef19f205ac676840118ee019c11b81cd242e338c2cc801d19c207cc04c828105f6422a11bc1a919de01ec0b58ced080200340338099003a33841408d8518ee08dc5f8822505d508de0b58ced044f15441a44225801a026400e8ce1050236140058c770fea0b6c16f8c82839b33a42008c770362068c67a8cdd226e3f64280900f09cd06a60b58aee801b33cc0508cd907d205ac6768067013201845fc8c77196e33e40d48cf507de0fd46788cef20ee478400685f121e633720d4ccb719f2028466c809f02d633b404c8d8500c244cc6758d9b19e2003c4e89236833b0b6c0058c770266320a00ec01d00cb058c678401d803a0a6c67182a319f202646c2806117f233dc309896919be095c2ca859919de1c945e7401d803a05ac676401d82c633c40328c7708020074060416b80c234c45fc413f827e339a0b1c061044d04fe3a181af19b10266672809919ed042669b8cdc813306a404c807d18ee155c2ac8cf919da0a64849409980c22fe404c80671abd026609f8cf900fa018463b816b021233842bb8163219e03046718099052e01e48458ce9213201845fc83b319d644cc65b8ea319e904260308bf91abe01845fc829500fa31dc084416b80c22fe40b18d5f00c22f2c5fc416380fa01845fc8c77017e0eb467681098fa6042209fc07d00c22fe463b803f02130ed4678410186b20ebc67540d18e961cba030cc7b16c633dc0848cf900fa01840688cf101ca31dc08084010182337c1ab8cf70c2609f46c282b119ba155c0f782231ffa4264133873319c61fc414e8ce8821333dc03e806101a233c40728c77020210040608d85053e338c5b1872319bd040667680d119e233dc7e58c4e81a30d5c0058c7701a233dc08083a919d904061588cdd03420a0402e8cf70c2e36144b689a50dca1b043f88ce919ce1e4c1218cf91b3a337a077cfd119d5035e292854c81a3051466c40a1801631dc0a2409b8026132a04ccbf91abe2fe40688cf107664554675403f81d6365a007c013003a31dc007829921b5007603e8cf6801f33745fc8ce5001a0fa463b80c1001e338401f809905d2026c27e9187003a182a04dc3e918ee139a04ccbf902a2359467b403f99ba2fe40078ce107d231dc00686af09ce2fe463b84fd230e446400ec57126ea33b2007c00d02a2026c04f80a1001631dc3e3909705b633a400784eb230e34ec88c87110aa21c72007c6af07d2139a006c2a3054a338484b8ce8801700ac11b8ced001e336c00583e907f20fcc04c8cf48017003c66d810119b20424077801d004631dc0b18cf5039a00340058cf9007e104406080d719e2488c87180e519ba33945fc81510e51035e006816319ea06740e6816b19c208dc676810119b2042406b8cdd0342038a06bc23718de33b204cc32919dd002e11b8ced02d633842b0816319ea00340ce81cd02023364084801d0046002c0d08cdd056245f469c8bf8801b07340b58ce1046e33b40808cd90212089404c825d19f215840068ce9052e0a746728ce301ae422c67887210eaa49241aa8cef1f9233aa04cc0bf039a05ac670816319ea08dc676810119b203bc04c80d11b0a33c4672828705320a4c09f8cf919c61bdc2b08d7e84bb07340b58ce10202336408480ef054a0a7c6748ce3035a0b7c86a4225839a05ac670816319ea003c66d810119b20424077849d19de01ec112825d19f20a9467481ad218d0976112800f19b6058c67a849d19de12140e6816b19c208dc676810119b204242b0800d21a233a42cc829d19c5089605f81cd02c633d40808cd901de02640688d8519e233941438299052604fc67c8ce30de21d7c16041cd82d633840b18cf5046e33b463b8cf3039a03446c2819d19e2339405f84fd050e0a6414984e119f2338c2b088e1268a0b020e6c23719da040466c8cf302c633d400e8023039a06840d68cdd19d20ac45fc822522fa34e2112c0bf066e43b20e6c1cd19d208dc676839502d633840078cdb02122fc412e41cd846e33b40808cd902d6338416f81cd19f200fc1ca810902d61fd467041cd839a05ac670823719da04242b087f5046e33b40b58ce10ac217240b18cf5001e336c015801d004631dc03c807b10ce338c6778409093a0f54060859b0b6a4b320e6c16b19c2058c67a800f19b608dc676802b18ee02fc0e6807900f6338c677829f093a0f5467c84e90b6a15849668866839b05ac670810119b2016c08486e12132073467c829f20aa338a0e6c23719da04242b0822482d7058c67a81cd0536338c1518cf900f2042414a8ce51b0a040466c805b054233a40d686e70ec60b0436e870b0dca1c7c37086f3017e03bc63b816b19ba0c9c83a87c9235e08f45fc4327835a138427484eb0d36076409b83268583003c66d823719da121424e87e919dd05ae0e680bf0156058c67a800f19b631dc67990f109fe05ac27041cd839a08dc160433b875633b2194c49d079907360b18cf5046e33b400e802318ee33c420180c118fe33da0cec01d004631dc06180d10182100c678416382c60f3c6704163839a33e40ce8ce5046e33b40808cd901de058c14b8ce905be0ca48778fe882c70674672823719da) (ReplayFast.packedGroup 6 0x11c4555893108de04dc1c792fe873727740f3811b8636263a060c4d302363f84060411b89ae13644488895203620ca060c4ff14fe135c26983d109b2224444a81e903ce24c42f980c1012a332408d8d0714b9026604c8f7c872f277418d8011131d096612c84290a150da61758fab061d0d961b28b710bb22dd21b2c5cd0ba62db21abcb7316f2172c5bb4355880a43e2064c275019241ea19dc51f0bb2159a0d1c1a503464d5a194c4af02da50da193ca2d0c31019e2e98066863f1424841427f84fe20dc67f428f815a02ac147860a860f014c22e9009024d0bee7468e2902a231f2175c2a104610ba623b869080430f04010859c85830cc4143c2872819035e2e180d6857305b42cd42b3862e29c2158c2bd06a10a9608f845d282d0a760b684e88537188c34c42978cee135c30086b0850f0d341a58ad90d6509fe04288371c2a09d471a425d86ca0e62091c12304ba044408a892e84bb24fc0878a6c81b7036c04a42578cee1ad211bc3ff0799089e0cb804b03290666028804d0331089607e817284470d941ce4221937e41020fec69724e507d64f78b5e839b232c0e6858f0b122d820e6c8cb039a2daa0f9c41b185907b626a85e8839b14d4465831e835700242c79230835346d42a5419d8b82242402a91528327179c359416b887e38e20b1c2b9129d04fe2f5914082770dec29c41098d0e055437c87ec820300ac00d812081df0444089898881db03b40888113132103b64d4810f14e1039e525841d1461038e04184092471029e25d8fb68007000c6a48d2504ce34fa050c9cb021e2ae204fc1bf28c5026643683b1197d019e2bf8517227501962e088fb056616da006caab0b0a2aca005c6490c96002c735806500ce19dc0068317150d019673586490c9619dc006800b00ca286a033c4c5086e1c9a032d03b0c96018621b8a1e803b32441b4400f8126064a006d1bd0f1e222c7c6400b8cee4eb2004c58f0a7d001e152923e800b03c416f86be8007000c780826f1d91000e13a826b1d8900060008ce11a8a01845fc8ce5000634ca000c001001a029c67e8064800700041418ce904fe338c1428cf9050233846268fbc80030034053800100060fac911400380020184003800d01da000c677800515dd000e0508cd900c20fdc1fa8002800f000404f80a119b20034061806117f203ac0738cf119ba001c0a88ce119ce0d049a18ce8800f001467683ef07e233d467c8571226d00160508cd9001a01841f683fb07f233c4911800399f2003c67a40018002000c0508cd900c22fe40a88cdd0686339a001c0050002000c67085df001a030c0308d2d17f1000e0308bf90006337c0f7800d0186000400486cd0e2e0884005909d000e339469a8ce30446028466c85df0616087c0d38cda8017000c66f81ef00121b3438b822100020034061806117f201640ce85df0db900260018cdf00c22fe401b80a119b2003406180ad013201ba001c0a119b20034053806117f2002c001815119ba488c1d88ceb0012416c00e807900f6338c62b8cee803b01845fc800d014233640a88cdd24460ec467580c3256e33d4899833a801300340508cd900c22fe4001815119ba488c1d88ceb00aa00240738ce50002030c11182210aa2067409b801d19ee33b43c98101258a33e2004c06117f20ec4675800d014e029400581ed005e0eac1ac8cec800700042ef8003000b00340508cd90342337491181af19ea01845fc83b119d631bc8998cec8007001c67280a119b2003406180ad00c22fe402c86e1209a000c84c800504460e546b740078002177c0508cd9001a039c66e81a101d633c406180ad00c22fe402c904d0072019a000c00d018601845fc80590142336467481ad00021b7436680e3015a001c675800919c20b7c3fa80ef0aa20eac2718cec8013038c0508cd919d206b40308bf900b2003406180010dba1b340038ceb001200c401b8cdf03ea003405380a500c22fe4005802f06b234ca004c0e30142336467481ad00c22fe402c800d018600040058c77209a34dc66e81632445001e0308bf900720422000c0e319d2028466c800d014e002c03c807b000200246718cef000e337c0fb8c6519d604243668717020a25a46704109801a030c0308bf9001631dc1d8806f24460422003c07b19de038c674800d000e33746428aee800f01845fc807719b601ec67780070002028466c81ad001a030c0058c7702a245a485d81750d9a1b4c3ed87410dde1c4467a87c91a7612fc19240e38142336467481ad001a030c053806117f2002c16d80e319c204fc03c807b000e338c67781fd02d633ac6328cdf02c6488c66e81510276418c85d416b801a01845fc816b19ca03ac1d88cf082d704fc00382db014233640d6800d00c22fe46cd922319ba054435c813a827f0b6c0308bf9035603be00680c300c22fe402c8cf1244603ac66e88e319c9038e0508cd919d206b400680c300c22fe49a180a119b20034056806117f202660a88cdd24460ec4033cceb22520cea00ec00d0186038a006c16b19da003400e840d027e33d200ec06719e205ac67680610e922fe2006c06719e201845fc800d076233aa006c16b19da0d640b58ced0732019c678800d02d633b404c801d19c23614207840719f233bc30a807b073a1544112830719d1019e006816b19da019c04c801d19c2)) (q (ReplayFast.packedGroup 6 0x1bd67d68464888b1114221802e8dcf108c31646cf88ba049224dc49b0d9e0d92370ca2519a91b7e27e84248dbb102c730410b82e21114085449181021242215c0a908551b069758a9e8d7f0cc418746bb8f8211ba35cc1a5035e384a357c1cd1e8d1a767a6904b1dd1188e0008db704d636fa08ac0ed121604544994613863225ba305cb05000118067cc86131e3517863598ad90d690d9601a80cd02a601ba1abc36506ad177e06680c51a25176608088cc8bab134c95545b5a0161d641db45af8b06145c88345a5886e12ec96c45a38a2e279a2d0c41d0c3d16762fb91768b33102c1e6457b85e620544d6810f14e915be01181208adb15b44d58111021e29ca2b6c945121a045449a40a18142259a2b5cd9515e6384a2b4c41508c9041614081ef019204122b3cfab04620a8c350455f967e12822a8c6630cba2b422a6c43714b61b5a28ec5910abd146e4f78b568a2350cc80e43e1833e0f82003c0e9000d0cee332833a820b0a3408244e78cce4e920bcc3a902f1138e2e290a489c312ac8ba44d58b82430a21cc0290871007e29a801e87ef02ec1fb42238c82088a1aac0eb06a9133e931869c89971abc35d44c98a5621f224dc1772025123e2e08f1888df12b48d944498b86454a21fc5c10b490be606f917e816f0cf405b42cf859e0be221cc0170b45101e333843887ef0cdc97743f388020c7a1f8c5b70b7a103c22443eb90c2093204fc49d013d0f8606388f887ab1bcc84c8c8122cd0f0e0d8869f0bc1026643680991eb90e5e9908f308447191c327822287271d747d3413b8a2e43142bf92e302750dae3288649281a126c801430385fe0a1a084c1370211097e15e81e306a100360068396810f136c8ab406b8a7a491a006c06b156a0c14006806b0d1a2ad2006ca7f00d62ad40068087156619c43398ab703122aac89b85d30b0e0e547c44131896647ec8e3406b80d62adc00684d3151a29fc21b8661010e12e4a0e815b091e1e2c3f3836b0d0501ae043836b00d5046e259902281ef043451d406b810e2acc00684b91006174c5559357063a172444888951332079c8e3834f04720adc15e825f0b4100360068ab706062ad432e89310726021c559888f112604c485587e50fd61f8c3d287670eb61b143be861f0c3217542eb811b154614f453784b114fe0ddc88381ab077a18dc28d851d00d601b407b8471098a1324546905723660efc1f0439b845a4ca208dc303156a24c40068ab7010e2acc1c9932b155604c485587eb0d8a18642e489dd277e29743f1877d0cba0e6c5378a7f08722a34402811a8737003455b808715660c0c55a839326562aac4ee813121561fac362861f0fca1d9c223831b04ee263c1f384b31106079c1b6839a8263021c18181308737496438989f886070e6c53f847714de0f0c18187cc8787021c55983c3072600341ea8ab68787161c1e143d58c32174c1e1cd5515550e6e4cc83278966327a09ac5d30cca0c9a098c36b156903de09a813120d900360438ab3001a03dc25884b30956140c537898f151a24c4088883f0ee61f941cd841b151a263c5378931024a04446fd8def0912361c959929f1af6297409b8a7e81ef021c07b8ab5115e25d41e1840511650f0e1c9800d01ee2ad453f847714de021c55983c3052e2aac2c383cfa8a20dd43bb875b1f490f0e28780f7156a3d7c44888951f7103de07b8393810e106c55940f781ee4a7c52e40f7a34a1724331808715660dac07b91a8801b021c1c9850b082629fc1988ab31ebe1adc12b8ab50b9200343c14007880a001a1c9c3930a220cc435b825722de0d3a1c9c39312610e6e2558087156650241e88ab5052e4b1c5554393896229bc2558a8d086a12cc4c7808702220e4ca0483d1156a0a5c0068aab0cbe2ba21c9c4b303d20e6c048801707261f521cdc4b30a0e12ac94f8a5d0faa078494e8d0714fd069e33f847e810f021c4cc40c18706377a043c08711862ad2043c999010e030455b4087834e021c448889507860e6c44186990842108c31f83328787021c9558aab0b12197c25884ab14de2a341ba857b00ad0e6e04381a725562aac2c4929f14ba0f0c0f0839b1262142c53f834902920e5481243c3931e021c9558aab0a1e108c53f834913ba02541ca80891ab90e6e68f86988183069c6e98aa3120603020d3c5c515464e0400f898e81830574537408787362ad41e18a6f06ea021c26c8ab7105229fa043c895018222448c3827d078629bc1ba84fd0846104c1cd8ab50972183c44789dd079e1a6c26985f3151a29fc21b80570cc21ddc3b886db0ed61e1c3be839507ce0f7c24784711556021c0d3902b133e0e0c7b843cf956a2adc481831b1546374c4c740c1818218a42e4839b0182224444a83cf09b24e742f943cf956a12e440d8ab6878703040ae439b818212e4448889514fe47ac27e847714de0e6c5628629156e17241e18771218a402c551836d26d50f0e33391fc873729fc8f5847714de10cc25c88b115550c0e3b99450818312e434b85c5154627740608ab7073629fc33383c3156a0ddc181851321fe189c2118aab226e160c1ca8f611e2e49446148d5d212209d4768430386ee11dc53789310866431436d8771072a1df455584710ce604dc346830314b90f0e2e28aa3156e29fc33383770b1e4374401936f0fc6172431b85170efa) (ReplayFast.packedGroup 6 0x258e0f38010922f02eca07490780fa117408e81a88abf1934269855f0eb105064838140921b135c78a42cd809a01440cd416b86fe263a0a0c2cd0282245c486865702d60e462c88a3c85fb0c5c9ed42cd8b220b32167c3170e090b362c4891728f60504486865702d7148c0b593531c7105062c88963122e0e4455d8a3d121a324410a84490b86149432b807d0cf608b49df82cf25be17241ac8a1d13ce0b3418e814105f9258e2c88391122e29c433f890d122e0e4451e867b0a4608b49df92df1d2a38e47f5847f081e006c1ac80930852355a167c4490b86149432b867b045a4b7c167835913cd240e18b8a00872316441c84865862e28121c8c391122e219418b8589147d219648684490a4a19ec11692df06b238e21c8c91710ca24344b1839112060c5c18c90491476271c68d8b509207245c1c8818912c62c8c58e8b1915fe240c5858a1d10360c7425c82ff238e04940768dc492c70e4448b858912c50e4648b890d0cae19ec291822d277e4b7c20782cb072128f62c48aac9477197c34287e31f6a1f943dd877302264c2c3a4836d040e152c3278a4d147a2912516c9db063600444c64a0b862e0c64008897693bf282c4ef8011144b0c6c4c84a1f801a0f045474a0b862e004438249f9842a084c01749e780fa158ca018215005d1d2634287e50ee61ce494c82d885df48743c2854a82830bbc0a08748872319ec74983910e920bf24c7c5230702263a48bc90d00fa0bfc15f8811122e001c1c649dd84ca0a4c7b949d1a8a61f024dfc31d06824d7450e49bd857e0e32486c90d135b0cac48b4007800e0d424d5c58916c9059e0ee84af02ce4a4a4d4c1eb069d26963758120933f163c38549998cb210f4329498f8cb2189c447497b8d2618c24bac359221925b620a81728dd71bac23149698cba12f4806494f8d2e18aa4a2c05526f124fe2c78a7a9263163c55441fb887a07ea489c3191551243633f872d03990f1626884a111060f141e49358845f08bc6eb4909823a00ba0fdc659280207ea396c32b05fe1cb2483c07d0605240e25f881a91f326f418c8a94856307a415848e3826641723a7c14d0e9d1c8639088048eab17948e747418a020d3a098c1e724c604c419345fb8e824d5a2fcc5f90bf63c5201bc03708d517662ec9452898f105437a41938bce17040c987470c96191c3aa831085370cc4a19865909621c1c8f1941d0536131c85385699f6205cc112856885370cc426c8c430d6e0a6c1a747338cb212d439948e18bce18a222bc4570d65237621b8c68919f3f6c1244491866212d40f381e303ba233c0c387d520060c4c32584910d65233e2318649118523360f181dd1fbe12440b683128bc30d142f048cb8a6616fa1ebc8cb119a0f641eb8d4a919b3c941ee8d4e9197354479d83db1e4d232635a94310d6507460e8905291274ac4237416b8c9a05aa3f8c8930fe23c5406f9170918f02bc3cac0bb0f29131e16184c689ab0afc1989433069e4f0426a81dd1d3e17cc35944d5866250cc1a793c103ba17cc46192290c8e135400844c78f8e17cc26348c38662504ca0648b386d61da425048b1a86621f615e887c8b6323dc0b982d30b6122be0f48f14912b0cc4a1981e7096620cc15b847f064e144c26c87c88e0f134c383471f81ba0252009c0130e3d1bd600986f48923004c248470380261c0a222c01308890b0600982c08bc3004c2f043f180260fc2003c013000d04c60098130850f004c14342a580260a920d4c0130351038e00980e29127004c59d42018026080209fc013027d22460099076807f004c01f488f80262b7243ec01321ad21b60098c4a8667004c199486b802640aa06cc01301b1218e0098f5890c3004c7eb45f3802617ca42bc01315b120de0099058840b004c10244f3802613ca166c0130599205600993368ff3004c99647f5802623223f8c01323551fa6009917c8fbf004c7f147db8026438a3e4c01321b51f1e009901a8c87004c7f2402f802600ba313c0131f5912762598473a3c6007a043c013095e179c2e085bb23c618fc320808703261ac42db8f59093a0b0c0f18473032e18ec3164373802612bc269926511060dcc34c8627084610847ac90a686e7004c93284d30c8618fc0f683728f6f004c441803f21191e5600980bd133a2cea181c67906051e4e2c5806a8607004c19a83028f0f004c2e085e70c521d442dd8d3d0b6e451c32381928f0719dc9a847638cb2478a3afc65902da409c97285ad0625035e04b9289009a035a390c72123b51d7643190730b5a215a299c0130a651d6626986b08eab027c2db433d867a17fc3594753a10618b23a8c5c11eb51c1ea06864906621adc3b784ab0e0e12823a6c5f725511d2e8d485911b9d1d2656a81448e87147c435474189720c9a39bc60523be12e45054133826606c43644733a3c60042398c151029a2df2397c4ad23a9076e0ed84770c92233a394c48507991c9e2e5800c8e4706940ea472189fe4bc2363cfb30d8e47da2bfc5cb0c3114e628b857f0a711c7e32884450e3b098c18a471780a64f0a385d3dd27422762382c97b0632277a160c33128660b020bcc179199e364c7c04179918e05e46614617896a119a308c6110c2e3c7a381c07f20311b069cd86c1150d1c066a9817d1d411bfe03a807b1a1d1bde5b38b350dae2d322a8c6610aa1))) (q (q (ReplayFast.packedGroup 6 0x2bce05f8230934310044d048498452092213fc27f029e212256ac47f15a915ae2b58af318412c8e91b83490c51268e59189a2963b443c1208b1c96472c8c65383ad1e9d2c8e1d983a519512c164e2837516092c762118630963301247e5939d1fb52c5e90781c9103d235646a8464894749fc22284a2961705b425784430796129a582c5890b1e2c3a581c47915f927be6568f5707563d524e2c37706ea2c4a14ac24f052a092a4aec4ab26c112a625184a90d2e4d5246ac64d11aa189a4adc95d0b22163c4ad49138bf215da0fac4df03ea3d1228dc913138907d64f781f50a3612ec5a34aff9cb20e8c7324afb947216345254aa39f122a8c66b4aef82f21b3c41641f18a2607c428648c7880610a22b5c56b02a6307245dcaef187913964b288c71176053427248c7829e231c57d44e5a61e306a266c4cd09ca376a57dcd8d074e363a463c15302a235d41d38d76838b07144634ad595aa2bec1d783b119a52bee66583b31f2d2bce5798c3c958b3dbc57e8ac519a52bbe73983b11cb12ba661e82df190d0bd66fe82f492af106420d895695bb16b418a4ad99fd62b7255acfeb246e23ea4b3cad918f925964b28ab515d125764b3858d12b92ba69888c3295c308141a5455795c2155c2ac8f3895c33b7c2aa8eea87bb39cc72c83dd1a11232e2148405112202cc4654adda46e16fa56ccedf07563b8a56acf6f1ece0ed465945f383d217ca568c38301312b2606280cd1a212b161d88fc71f2d2ade05580bb03d51eae28f85cb0f5d076606681d882f31eac0bc4ab58762508a551c3ab1f3d2a1e0458ea08c2b2a1c30a83b5075e325a30acca307623cb2179c2f315690e5e1cb8aa325ba327202ec1ef00ba31e2300c6011f463c7430a8f96956b328c7a183ab1e6d2ace3e9850e9557109479f4aa3a6060e8c64b4a8d86f23d948624a879e8632741d98f26879f106c1e74a7f8b0e106c2dac3750b69223e21e8a3f06b6129a100d2130402223a537c06b14a129a620e91df0162181430f8f87050a06948344a6784ee028a52ec54502b9296e2e6928094a712b43014a3f887a2bec40f4a3b828e316a4a1c48714d1237e2e6900120de4f6446f861883a30a140e841158b5e2c5a076c11501da250a516c41b07cd289620f857e93d33a741d38ca2852b0a5411849c79c02334c0a98eba801f052490790f7015206d400748378292483c87b918a8dff147c9cf4439895e4742152c02b08710a0603b86fe81931154152405d85020322002c05d0009208ea198836816f02ec05b40cf819e208a3a1c66b0e8526c64ce8148934b3cb479b83a31e85268e7aa8cad074e3d42144c137051240c2308c2b7068240ca300c6110c010ae615c88828b2f079c25985971c11267e0e380b09337071c419496b907e2ca20b3c0a902cd253e0a49115036a0d32498c33104ad153625d854c920f268c8fb89b091fb0c644cd413980fa192409c86268937122424d42b38cbe0aca085c2d3021521ae15f824f049a086c150834a8d4f07741a743c387fa0f0a003c94f0696001c318455f86324dda1c8c31711f90d4e18b896a85fb358c43042b38cc2198c564429b89560aca094c5890b1e04a414d8aa11a3a0e442e2853b131a162418d89da853716242c8812928f616242c7812905360bf4259860327ad0bf62c4812905f90b66102834e8567191c2af429b825216245058a2c83fb0acc4d291da825321ac1a98931028207f42c8829b10d60d4c49f865909621a642e3852305b200344998abb150204a443c8a8e82532014353902709a2192c09442d983fa21ac32c84b10d320d4c0f3829b0b8e05042c88635058e1a143f28739062e291448e8a4d05b24bc450a887914450b660f384b1021a047c16c820724b2241c1bf811b0a1a514c4ce8403204e13a22cdc59b0a1d24fe53389f286a70a6c1a946358c6a2062498c1e7052e0cc4a0e883302ca22c244ac67706625074383940d0d6616c60df85b090d70a6c2c889de8f572ff464a8caf075e32f2179ca53193a0eb479842b382e20aca14dc2f3053607f4311c5c502b91166531831713ed0bce14d81fd26d60e042e28e37239601f4435865902821a64570880d08b2117c80382f309be483c2f785f1221a464c187832f0f8e0e348418fcb06e72d144828cd0856712c421e881f094e13442ec429b8b1e07f44cf82b30cc6271c34287e30efa188c49682bf214e0c741b98a89053624c4203893e86e70dcc49889e909721aea311c2b30cc6163c4cf89c70d0a1f8c39d82c7057e429c18e8317123240c450742b38b1e050452c81410b1e1eaa0fec62303fa16441598a048c47188c0fe867f0b220b3c44a801093cf0494000482982362b0c704462383fa16444148abb06ea188a414c3751051263e18e9260928f015c5474829862e29344148a148c4720a454043538b220b3e38282cf14490bce31582330c5245542bb41fd85e6263c8e5936b0cfe01f44358dd30b8a195c34c881103fa17bc1a99009127646e49308fcb213e11fc4df8b45128d0bce4c791cb26d619fc03e886b1ba6171432b869910220afc0fe85ef0be20be41a99193201224ec8dc92610486427c4df847f05e62d143118920938f00444cf498f931e163c2c88b11166a256c6f38aa4931f163c33f807d08fe0afc3858011131e0c9c08d832d065e156a4c7d0a70021) (ReplayFast.packedGroup 6 0x1c2a266c125029715ec266410781b610842848f1504fa041c18882d302960da66b48ed31cf22a2c78e890f2135041e0b981070052005c1b488ce812b025405d82bf118e0d3c0d985110b82358c31648c7857e1f6e0f0834e83fb10f425681fc812b0afc3ed89a9057e1f6c1a780950c5e1404284895d02963c746b48ed31cf22a2c13a90508fb70afc86c834e8e8f0afc2e0862d01d20d3a15dc7870ea2179c2e082bb058618a444883390d661d1c32587db200522be0358a70911f16bc1db4287a512305406d8c25012a1cbc14348798ba64a0241fc31b13110ede9bd841906ee4d6c25e84bf07be43441db448793ee121c50447b398e20e9c76646a5a1561f9431dc53d0abd176e0b6907325ca12e432291c526ad17460728a548b371f1c57042d98f8e0b62268c31b0632276a22bc5410d021f943d2877308ae4c4c8ec890314d9115e434805724cd0f2626883c908dd0d860a78e0c866b4a04a2e85c91d1109b678e8ed31c0235a413a87608237046c136832685eb079c259929284db03ac46340f985960cac2ed87e105e900761368c91003a0cac2ed926d284e1f8401482ff265206ec07c42878962166a136c01d065642a20d4c1e1115d03de19a8679050d007622b826d002209b422b80f71ce200745bb8361283a05a40d4803286c3079c1b0445784da03dc21dc5c3186d03de648826d002209b46488a0b0876079c07b443b9922282c13681e7003a2ddc1b0c93f05c60c5c006870914c50b8e4f8870913ed0a9618b89f2803b00741368c91002107c60b493ce82cf22c4419401d84da00740b38033023a06a608f926303ce12cc32b883303e20c1c0d44167983609b450581e7003a03de019941d066220cc0b482b70f0a49642a5864708ad00ce0f384b3032a0cc441981651162135c5748882803b09b460d8e5503ce282c5bb86630d021f943b3801d01ee00cc1528317144e29241e08cb128ba059c52142a58cc6282c60d826d03ce395400e80f700662ddc34087e30efa1c2418b8a211236101c509403396ee1a043f18fb50fd61b143ad87e50ece003413d89870e120f0465880331562059e1b6925881ef007460d8a0b01ee49345058c1b003a03dc18b891d1446291443c8a1481ef2a3c55d800d126621e4540401d84da03dc60d8e5503ce2ddc33186810fd61b143d98361003a0b1c3f1873b1f6a05b4402902724b612e416b831706260c7417186a520a1007613682a502ce052c21e81e70966198c0ba8b77001a1c244f18937150a04dc3a5841b0e86174430f8ab105524964853801d1c4239cc185909b04ce2b0c69f436184da0a940b3814b1caa079c5058b7706c205b4402902724b612e416b8317062646545264361896624cc540816d25e2409c09b925b111e0d8431d807112c903de1368c1b03ce282c5bb86630d021f943c48773096610ec4ea883f062e079c2598c1d0e12289c07b8a08983b2884a1c8a02907f003441f80f7130d27564ea8317151e29c407b800c887709b421d8c1b8b8639541364bfd8b863952505ce7704d927565228a0501ee288a4a3c94714e120fe538870914e903dea1a80f7107d261e54787091525260e1ca8a648eb3275418d898686a70c641a9459d852e17dc33b859d0eb24b024bcc5e70d41237e19881928be707842f9489583d204fa429c0490709214644a89888abf157c4c1426d84da46fc2e291cb09c60afc0b1940304622c621c8c56306320e422b1c911063623fa136c2cf04da158c6488b770e6f1a1c3f586c50e6e25cc9c3942f27751cde3f18fb50fd61b149e9831b0632214c42888de8ac70b3c5bb868704da2ddc3f587ed0d8a1e7c2b186770e6e25de4b9889586360c644eb45638fd61b141368c9116ee158c44a831714164a042e58978912b00344c48a251319158e6488b7706360c642b1865f13b5158e3f586c50fca1eec60e8bfc84db0b3c6488b77112a09b42b1925906da4ce42a887e50fd61f8c3b3875b0d8a3ed40c280338e96106c1f3851d0c3e0ef413b803300be0a14787831927a6237e46f800c84db22546488b7704da1fac36287b30fca1eec2a0897717f922566488657112a32445bb82b30d021f943f587bb0f661b1460d8977983a308418b896f12ee1d0c4bc4c21801a31044c64c1d86360c640068c4113b5306e1598bfd8d021fac362875b0fca1d9c3a5841b077a187c1f38033050a09dc7878319001a15fc4ed4bf98b86474a5f8c31913c52f3e2e1865723d12f2e19885c30a4a50b41b7834e971f170c5bec65726c52de60df8f148fef114c3fb4b77992204a25b9c3750db52dc669085fe95d3101420186b68ed32ba4656409f813e1da25b6c199286d17fe2ff85fd1e292bb63378aec96d701349024b67a3be49e43024b3d8b82494a576d109277119ae59e8acf0cd62bb259ec66d0cde2cf2278c4b11b7102260448a1686cf071c1a1836709e1113e9f0844e93d33cdc79689e913492c6658c824896372c041ca8b1a96cb3eac0014b63a5da4c1238fc2370c51025e8e1871f2112025404b82490156006411845e989ba17a21e3c3c70bfa16da5b0c60b1b312d7e35491490b6d2d5e340853f8fca1e941bb853e85eb0bd41884b5188fa3d1a5a6c2330c5525ae8fb896a890f198c2434b4789062cee1ce8afc844b17741128389817609941c44b3583820c4256cc22315b1)) (q (ReplayFast.packedGroup 6 0x60e001820724122d5a0c0c58f0006081c0c083530cc62d5a0c0c181132a060c2c581071321060e0c089951302198c001820703063f0c00641838006081c8518c2f131906062c78003040e14fc8554003803a000c3854107857604a201ec4b90e99000e01e8331000619fc2c786870fca1e949ad849f03260b3c212848108363e5a01ec107007904561bb8a2c820f163c083811506324ef208ad3d1020f000c85587ed0f3e1fac3ad87e50ece1e9431940db8b821d5204bc6870fda1e7c3f5875b0fca1d9c3d2888e8007000c04b82ff0282082c15481f3059d025e4d68003800600f600e870a8007163c00e870b022a007401e810700060b3c18b8319096219641c8835312de1a6433182c7026e3ecc2e386c90fca1f8c18e87a50efa1e0c04b91070e9618dc06d4115820e12c432c803d0006007434c85c7185e0e4400182cf022a4f420b3c9d30636261208ad2090d061f943b383770e96106c91985d701460f9c139909b0302060c4e7810913a5036e34f8470812f0c644bf406b80d629d204ac317090d022e2d78aac807b041c04a80db0006007433f86af1d9e025c6a981a91aa600f4258865901163d240f081e90a1205247a18e4f01960fbc02d81af02ce0d1434c81150d6e17f42e34095820e0a1c06d8003003a19fc3578ecf1aa602540d4c6df226e13fc54389a4812b150434087e50cfe1abc04a82871aa600f43f586c51e92022c0f081e90a1205247a18e4f01960fbc02d81af02ce0aa41a28f210d3e186c1674167848e3c347d591ad1e0d022e6a984b1088e13ac750850f0116031c4ce8349029227a47278dd10e021d3a06dc00303521a1c00e80db020e0a9c258826d1fda143c88c84d702cd0a9e0f081e9180205742ff85c684db025c3f586c50b92104c202899d0852186408a80e50e0a2d9412441a98a82036c00185c90e960b3a08ac2bd056e1f7478a410780060074167855f0f261c2a06dc107057a0adc12283412866036c35b84d91219036e00e8003068e0aa42a081150cb212c434c85c701b606a4287913715de15ac1c841a98826028c1674107803a19fc04b810704da0cc425886b70d66134c26c864b0ad2400a083c01d0cfe000c2a081150cb212c434087e5012a041c18e93570d3212e42e3867d0352207c23783090b5226620d4d357059e4aec26889b3098a26e2083c01d0a821a043f280950006045404b834f020e06a427f86011ad23c7476982750e0906a60f481e10962196400e80030d32171c0d4856906260c447d58651049241fc87e8d708353207c23783c923c216b438182a7047a27bc566869f1545041e7ec8509151502560a5851a8007000c15f812921ea108403e8423040a0afc09490f5084217048e785eb0351000e04a81070bde17b42f885e5057e000c2e48115050e154434087e503520c747dd84cc835350cc0d4834e820f0afc3178415020d045600e86a50cdd041e15f82d90c5e30541a781e10a02041a04ac095022a0cc415f94330be60d3a136c12508fe09b216cc62f06621d0435b4115812a007400181150962128c16c453188c61bac6088460894712c43b142d9a34a13642b4941c822b0acc34087e50ee6045441d890712d60c6453541158f4a07f429e935b022907f615f85c10b762cf4373842110c61adc26c82d88007007415f800300fa04a42e0875121ea18ac21184210b9217942f58f1503c207f42c789aa83fb3cf450e40038946175400e84a30a6217242f285ef0bb20afc255866f087a0a1c35d855103fa43b41e18681069e129c3f2830b0f4a000c28d935b149119be00e81250af6146c1c183771bc1176640d84b90d761a92298c2bf003a473c31785c1182a14c409286a50af6146c6d18dc1000209d4243453183fa13f435d44a38e0e02521eac4af09450b7e2568a3e851b0b7c14643c78a620f1a144c66f05110f4620888cc878710242ec40c9823a0322020c29107850016020800486d3498c3db428d851a0f5216cc50105b1025604a85c906d20f443a3851082971e940a547478a821a043f18fb512ee1e4431dc759062e0c644b845118a220c5c9c443d1803a02541b483d10e16150434087e50f4a052c2e4867f100612e4240889286d300741b444cd899a14465f8897e899b1eec18b8003152600341288fc486d31c2c2a086810fca1e940a583690d49052e0a583170999025604a8541003a1a043f287eb0fda1e943b3875b0f3e1c2c28884cd0c67223c4bb45118a821a043f6879f0fd61d6c3f287a5062e052c3b387a5111e20fa266c5af14850f462a086810fca18ec385414b8b5e2ac204ac0950a82007434087e50f4a0f4432c84b123c6052a1e8c5410d021f9420a87a527161704352851b06ee0f4220ac423084220c41024095812a0afc20a834f036602ec6b1938b0b82144220ac2bf0fb6025206dd0f7028e00a400b841511a9025626680db012a0afc00e863327161a5c2e0834f156e15a42884633a1c20d3a266c0db003a0da60ae85c106d10f46951931316dd0da62a086810fca1e940a5c70b26b6127a083c14903d20afca1984210a123c5413e836881b7025400e8125020e42fc06d81eb1fe61d1c074838307a21a940a54107812a0afc00e834f01b60e0c0838fcf2716170431984cc820f007415f8383069e036c0f480952866473c2e087c1020e133626686a58d4a) (q (ReplayFast.packedGroup 6 0x5e211bc1f7055e011c317823f212218520e8d0910b8208dc84188610b6e100432681d1160506762e085b30e3d009e1a985c50caa14ec224802704823f2c1c6402786a6171432a853b04c230dc1ae852527e64774224819d00ca0e141ac9009004e2024101916b01021e1465a847b047e0e340a38d6310c20dca1a9c2af00a201347048733060a32d2157c1f7042d08361068a6084bb097464582ae86570e240b985dc815702ac8a543239b22318c0a78e0e861b0e7c1ce80ad1b050a3e6a68c03074e352a116c05900be32620fac419083628ba0d5c7b31d9503e611692fb05fe03e423f8125060604c40d5814116a106ae17f813125f6346c0fa40f981f24bec17f81ab02820a3c2408f4683570bfc0d592fb05fe12044d6808b155508b697d82ff064611fc6e6822d05fe0c32116d2fb08fe0bfc2b683030262346c116432385fe03e4191828f89620a3a191d2fb05fe12048ed830303ea0c360a08f46845b137c7a289050d82044c4aa8b09135e2c320d3c4b10a1d03e619582ff069a0c3417f81e101f219ec116839b0cea051207cc0f905fe4bec85482bf0d5d03e649e92fb08fe0c340f084b105fe471c854887d24da069c07c430da5f6120419582ff0e5a4e6435742d981da15ec2e98122855f103428742ad89764b5a155c39516e50a9e28f87ae851f195c34c85c301f10a362c3887883574bec0d5425386764db4129871b20a90a1e008851084a74db4129832284e712e49bd426386da1122068c58701a1095625f81f389de47c48e641d78ba6437a0e8c21721224ffa0e5c5c1027e18a20e1c0010c1609d46d841ab91a20cac8e3897c834f0f242b440c18906271406041a3896a047c38b85ce8267160c099414b86ee0e4c2d7413388664f8a08dc41b136d03460688a24822b19941ca84bf0db503463d68742819f1064365408b883610645ae406d80a2085a035c0bb017a1832004c58f001100ce1cc8fc7081a220a00fc40d081e1ada004c3530a6a01ac3438009062e1fb43cf87e30efa1fac3628181003e30dc2e3803300da0cc43af808b16ce1e0c143408b923a28bc51193b9142901b64f989eb10b2046a019c3530a6a06040358009003e30dc2e380330cc6165434387e5062e1f8c39d87eb0d8a1d6c3d2869b06ee16bc0d5808b08364a0428e80a3077a0fec14280cf00da178c06882ae81170b1c48e8a1528f60a9c81840338302079c1a98317022a27ca00fc6870fca14f418b87ed0f3e1fac36287e3030205d450289e510b62174163801f13fa18142d091df016204cc534401f8a7a0c5c1988707003e1e0c4fd8a0104aa31a2004c18100d600cc61b83530a6a171c34387ed0f3e1f8c3be87eb0d8a1f943b3808b02960cc4a19800902371684154811a82670ff409981d08297060454d893314be0cc43af8a8f27722a02045c03306a601ac343818103ce022c08ac833055207ca045cc370a6a171c3f287a506621e0c045403386a601ac34387ed0f3e1fac362803314de22bc33181151285046e19893c1106630ac0ee85ff06cd04562d080b10552266a019c18103ce0d4c03586870fca14f45388a5110660aa415e8a65185a0bd40198925026e104c0b4920f031a1e141ee40978fda1e7c3f586c50fca1d9c4468a68802705b425791bd044e004a035c35300d6060404b84590cc61a0c3f287eb0fda1b143cf93ad0022165408a8317058e21cc52688751242477c20e85a1050a3e1c27788e309e904563d288a51146278c49b8abb0b42477c05882ab055a09cc7c381cb0dca376461c409786a601ac04b818102ea045418b8a2f21561f943b3865d0e960ddc20d85d703560f9c84d80a2822b42ac3f287670013275c54d811504f20022064d0b308da0652035c4470302498c1a9806b057a0adc08d82f502d2059478a81a70aa21a043f281a301920c741a0830b038612e4208840926ae16fc295814a8387220c1b48891119616fc08f864d1ae103260c0806b057a0d4c08d81a703460bd49078c3724c60adc0b28f1503ce471c12282390192220c206817883470c1c9288e088193154434087e50302059415484eb02ea19fc20987d3007e22446168913029624fc0e18769034603340eb870f0da20d94064830f0c9e16fa064c6590b56098c18687f70192268c2b58dad051a36020d3c06b03020d4c0d3811a80d7060493190a7065e01ac61b82d9015a0f7c2748181051e0c9a1efc72102da2c2c813811f102a2b72147c5510d021fac36287e50e7202b40c08659214e0cb4197831d06a6498c0f384b311061fc420980df01ca043408e8455023e065c299830906160f7c1df85bf0b920a3c30c8fbb04922be455d820701710f7e2a886810fca1d9c1bb83de85b30604853806b065a0cbc18e926306a6081417a81690616105444184b9082210249ab85bf0a56150416c4415880a224446585bf0032047c326852b05d625146b8406b863a060433f841500d502560df879480d7025403544719fee28da1a9c18106a613540c082bf06a6115e0f3883286a706041a98659096a11ca1a9c353088f007c0c0441588fe17ea1a9c18101b6150416c85c10a6a176c1bb845685b3052c7bb42a7863a1e0a143ca2b13d6283446e8a1a84db078444a41818b1e0602105c4650307014437681208303060418c8182835330a4848400986ee00243d487eb0d0d) (ReplayFast.packedGroup 6 0x31f201ac05f1dc2127c77180351dba0f6c695928700463a340218fe6806b3b7c0118e8d08da43f463e4023806a0244695802300b213fa011c0f1006a3b8c27680d500be3b841fa81a500f601946d48023007605fc88d403b80763b7407989751dd60a140638ed881e700d425140c7806a0244695803b1dba013c902403b806a02446958ee3076213fa01ac4e908b200d471480f1018e00ec5618d2a818f11a4063403580be3b8407883f5034a01ec0328da900463f2c63e8035019a03cc74081bb20fa01fc243827d1e2a101477582910516105476d40f398fa01946d4805f1dc2126c078cee51dce03c42518ee7090e3e3a078c48700ca03c4899840d07320d8c0798d7101e903ce89b927d090103c6206934c80bf12a40788d2b01223b947f5805e81e3121c92840cb8c4a2672063d1551dbd0246771850b085a032c77184ef1db9017e1ff805f063e3a3201dc0651b5203c40be803b00461dfc3788fef0dd20e6c08b405f9dbe0ffc2438091018e31f47ca84271dce017c69580430125031e0328da900d2033406386d30e2203cc0ba817d1a560be494340f387fe121c213802309d613f40ea81a51dcd031e03283651b5102460e380651b523a040798177033e024409e870d0dfa057c0639286827b071c0488c7d019a01946d48e81033e05dc1ff8023090e1d5c0ea40919d020ffc0328487084e140c0da8d2b0086065404840c7890a3f2202fc4eb00be0fbc746405f80ea0fe402f80651b52008c24381a5018e05f488d81d504fa1c3c44886f3037638a4234813c836b01946d484eb00463b942848e8d04120f820c8c38d04823e8207ac0f506b2214c1f68ee281eb3b9476e8ee3076231f423f927d0619019677283d900ca3b7422e81b480cb121c03287f318fa03d469584eb00460644771850909fa3a3477381a503b2008c38786d1229d03d624380f522c10f6676f84870fe611b463e40f581ea104476e40f587b234ac0259105090e03d405a8c7c81eb03d477143d980ca104476e840b07b2111c2058c7d08223b748aa8472888f4a84899896687b3102c03283ef1dc60f64770842d9fd6259a208c4870fe6111c63e42fb88223c52032c4870fe631f40328edd05f60ec477142fb80ca3a74243912b250d019624380b518fa11cc03281b580a64492032cee508ba3b740328ee30323121c3f983b118f90196243806522563a7494340ab929a2522032c487225611740298d63015610942138891080a019477486910aee155c09483dc80473b9417d8e8d090e008c77185090322358c0f5419185f63a340118ee30a1214cc5e381b503220c1c76e93330a3634ac0118ee3090e10b41ff84d4836b0bec74680231dc6142484182fb1d1a14cc63e8da9029e38a40da80b30a0114ce0118ee305f63a342438fcb1dca3a74284910f0a6614ec7fa84828a77142423d868d0c92173a299c50903d610ac9fd84808a370bec74680231dc601c463e8ee507e611ca27fc07118f90fbe2848ee48047008c03883ed98fa03d61da8ee8804713bc76e8023017a44a424f40cb890e02d2011cee5090e0bec74684ef1dba13fc0118e29016a31f40a78da9068a117406591c70249032e27f82fb1d1a008c7148bc7090e13bc76e80b518fa053c6d483451db6016c69580cb03d605d40c392011d0203d41f68ee707de0f647888ee11dae16b400843ed8196121c8998edf07da3c4476b829301c6142e1ec8ee080470bec74681b5028a008c280c0f9029113fe243824689df0ebc77442fb85f613a663e84d1890e02d476e80711a560f6c77084a99dd23b747f583a51dbd102e24387f285f712a403481c705f6134459a8069038e102a26ac3db1dc1134603481c71bfa0bea254c069038e054c6d482fb059643da243c4871dc602b42548ee9075e44a476e44cd82fa41ac3bf44a9890e128e771849f9dbe0ea4774448781ca31f4243915508b1121e63e84739dbe11b61d68ee888b33b74223c3b31dd1102e17d8153081510561858ed6881703ec6d443fd97521a621fdc1891e990f765208317155d023e0478ec687a7450c2fc43cd88162cfc1e69315079300b400d8216877b0afc28586970c610e6e36c831715950e4e22e878487132bfc739427f826e09fc186852d073a0d240158147117509fe732907921ee461475a8deb02a6330a0e1c27f03862d820bdc01902f50dce0a0800886d3362c0168d4086cf4d5c2be435d890a137a1a9c03f0822143a170c2cb1a8e03e2157c449055d09869af9382846f23ec29185c323b907960f3926083a319a4170876d206d03de18080f68397171419882bf10220e34a0181630ea20994411419d800e1a62041c0830b8a067496581d107a60f3405680bd0395077e078882683a317140e8849923a507462e281df0a9207440efc5c5259619342929453095107462e292cb262a01543fc419d8b8a0204292844907fe4b04529816081034d6439289a6808b066c0cb80fd008901b664d8ca109123122023c19d0f0d009e0fb80270966180c157801b00aa011c028804d059a10e40f281df00da1f848c989dd017e0a7c2848689167501b604085c123c6067409f919c804f374c008802703ee0abc848806d11da006c023843903a212d40ce843f168d07460fb801111da01b421c82af008e006c0139091208e020416681990366074411b85e5258a))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec8cc87ed012224d482290ab018e24ba048d1991002139c2e490ff125e045496b8379082602420bfc9270cce1a6c8c7892b1266107c39f81f3126a05de6aa892e82af14d408c892f0b06052c4934119925a042604b89350ce6025c94b8934819b11dc06690ff125d033649386670962183c0eb84b91252096421e84e08157025c9798934812f0b840044081a06a4312037c3910b2202043f586c52502172403740818b221ab4493406f8b2201bc00685cb14b624bc686893680df16440ba880f17fa24ac04b920c80d72ff40f3870900190166338847e80830e545a040378b8a2df401b4035a5f600d201dc2e7028d00de2e28081006e43fc23b803a806f02040cc817f02ae05dc02081db2012502c01b850d205e12cc325832a806f17145918059006e3e8432b823f0c1101660c085c50102195c348916505e501060cc817f02ae0c1c28684b30962049201bc19901021a2c804803725f6051a01bc0410332020434586570c9e191c864804f205e149c80a85230446150c294818102fe055c0bb85c509d600dc02c806b075a307c6058469015615642aa8c0f00de308a055cb3907822caa035cc17076a45946f2405989d617140bb815702fe060404085290a4606642a182230c8e149c34590150cae193c8648031009e010401b867f0a6a016403580ab018b317c0a68c328157054c1b0406b89d605dc0ab817f0302020429181990a861a2c1118527202a195c32786472192013c0208037075a010427585350b8a05dc0ab817f0302020433f85290a4606642a1868b0446149c80a86570c9e191c8648031009e00dc02c806b0ab21554055814d18b201bc63540ab987e309c037c2a325f608c2035c0810d16195c29185c50406048a02cc0ab00b201ac1ca89610782254a035cc0518be30cc639817d03423c4c1378109191d0166307805900d60eb403781a106ca1b4c38881d880df340c0be83650da2398c387872280d7016497e88f300f60fd423481af1d1641f4037827d0d9a1b5437787b503be164c16d821f04623a3a02cc5df019a031468b846919f500de2b580ab0dc2201c02c8ebd1ad639ec01b8ed480b31ae402c84691aba3ad4768803782fa00da02ccd091c2638840be88b480830204323868d03321a2c32b864f2192013c01890090a4e4054291822302ee46c40c0817f02ae183c2758d150082067c6fa8f911d6e3de46b0856b1cda1ae40ce4041809e34540a28dfd213e051c76182811ebe0bb40358119024637cc60c8dd51bee0164020419f833e06941d68ead1bc605f46ac41a5875a3ab42358e5c833f34546308cc7183232ec6038c35034a05340cec4690999066604085c50cae151c323902f22ca17149b58b23030205e2040c1770332055c0bf8081254206740bb85c5010218a40d3815702fe4a840cc850f096215b40928181033d069e2e28c0923620f320cfcdf51bde0ed460c40819cee06640408177033b06740cf83c1271d067e18c8a90810317140bb80810332188c2b6812508fe37c20cec9c9078226ea0ccc5c51ba606640c081770252055c0ce862308fe271a0cecdd3072106660ae8124831b0b1c0e9418182fe055c2e28b1d0a9246fc29380491f96069c1c2417f8b8a195c7e989bc82af171432b8fd50b8a055c8e94177857e17143158d210c62108c09f826d02bf0cbc1a741578a0a13ec1de413d8aae1a7208bc20d15c9042613294271ed903d62e28657057e0672079c56d13cd018e088810f14a101860cb8227220901160388044809b3eac151823103fe0c3a01ec06100c6003401e804d267a1f943b98263128d018e2ca8129009a287c0318abb0cba00f45388a8f086a1a0c3f2878924d1018e01e8a71009a2a3c21a849324961e2a026c2cf00c62a6c255804d025200f45388061003a05b40fc819907aa2a042698abb089a03c6086832880c7013427589de809b01345c78060809b018400e889900c644d40fb804d088a1e3c167404d80c20074028804d08720b3a031c3bf007a2a6c5388a8108665112030caa5150200f45388fb30fca1dcc862403d859e00f4552843b00c2277a01eca8106ee018454d8fb30fda1e7c3f5875b0fca1d9c3d2866100c603c4556858f076e4dec01e8aba81e3003409493e880c30b840798061151e297c31a80f515760a6c26980f1162e2a0423789331fd604dc34087e30e761df4084831d20620a241628395133219dc556410984ae2ab41ca8e6481eb297c0308a8f01e60074258865915021a642e1854502521cbc8558b17021a1f8c3f6893302121cec3be86f9026e071c72c8157074e263c14440f3954a002455281410d0e1f943d28061151e4a6c28a8517155a19ec165899880c303cc55d80f5154a40ec00482cb00c22a0207ac0f3157640ec3f28789059e2ff40069327150103ce0798a81086e12c432c80f5154a045c3c587e70d0e03c609480f11479045e24291a7143e124a07ac003040e06040a0868714ee1f9400687a5181a47e455640f3913203cc5528303001103ce25881e7186e2a0421b8bfd001a04a434387e50f123efc36b815b09724a540cb80df254103c62e1859d089103562e684f88097012c07e818d0241031e06d812881234fd44964065872a26d202fcaf1194900ee339939126d100d610d82a31699008e01d8ee3006a008c74683f31dc900ee77484d1076a) (ReplayFast.packedGroup 6 0x1d655b87e880e701d409284b102f609b4028862700e6118203aca5d024901ce0928051024203f408086cf08920b7c07f400b814e002c03c80750252044403992f9115901d6053809700ee01e400580a700f623c403a90aa80f7029c03c8073115a198c03b800b020e1a02039c0a70016069c0a0807700f201cc478407780ee073a03cc0d700ef029c00591a9014e198433188a7014e197c396886680eb16242e0875510cd01ce51992a710cd002e8d080d701ba002c088807700f601d403c88870632211c257816d030a1a645c8807317662ec458582d680171f943c480a700ee01ec00589ad0012033c46c400b8fca1e243dd80a702aa002c03b807911b223a47df863724bd05562e08c3705c2029c004815481bb029c04b88ea81af08840e7823f0a4a374c32b85c50d3201dc03a807901ae03749fe827b04aa1264685427b81ba16cc40840dd814e374c06b801d0a4a171421f85b710ce45b4224911101b908fe05385c5006e08fc13d801d200a50f48c9834f017e0a7c3a9427b814e04a403d80791e1108fe9fe89d0844326b40e7c79d112d05564238319110d044604b80a6821312ec7d48437044103de8f0813c819f460445e40a7814e09f406780a704fa03dc084827b00de20d488f8111095640e444041098caa06149b1810910164d2440e4109822640e418c884281ef029c13e91eb08ee4d2c43d40cf830a1caa053c0cf01ee042441580f7019e042446d889f030a055445f80a7039e30dc42540a7819e03dc08488db00f6029c4694155822640e2084c155047e04240c2807b04fe3ea48f5847b186e0c64420427f8f161e0418c8d5510ce09fc21b84bb208109fe45b8c371081042603b807b00de21fc21b84bb215a04243c588770f020c04820927d10cd08fe03d8077278d05564608881103a055445c83191086061461b415580f601d408992d30eee1dec3b586fb25f622a409b901f07c6055207bc0cf11ca235c462807725f608fc4558671281a12e407b423f91ce4bec45588c500ee131407bc7b11041033e07b827d0caa033c003818525ca08fa067c65504fe061488f92e50502213c0678840850312bc256883c84ff06144068319114a21ec067887e81bb01ec03a912f1a5d01ce0b684af00e601dc03d807500f21a64839864517622ecc5c88409040a1b7406e80df0c5909f644f831710dd03de07b833106d609f4425816d0f1e3a7c18986b30b66507213ec319113d03de07b806f0caa09ec97288350ce24beca06880d10ee12e443d8e6910fd03de0c2865500e64b9418c80f7101a20e441e880b0ce2503425c901f108108fe18c884484630afc61591b927320cbc118823f137a43d4317801103d6447454c824d049e08a42b89091072d08fe9cc832f237203a40f584cf0e6603d42cd847b070610047948f33074a3d1a118d399065e0cb48dc80371c5e0ac411884f30842142428386510b3614c411f4231857e18bc1589399065e0cb44d6824706d209f447a8fdb0b3600642f7823084fb0afc01b824f03520e5a136c0150add098e1ca937b25aa11d20ecc51f227e076212ccb630645095e34b846484ab16e42cc85bc847f049403e88131ba106de1a581b706a106e60dc82fa845f285c0048a0e844f23dc375931f08c508161028310844b06e488e422386ea4c2a031c90100c6265c0898980843f0e741cf802d15e5083621b91c882cf059c18b861281ff00a408e80ff0449082672d8cb902a23aaa0ffd45f0212122c57641fb9c5a158472f414f9c1631740a78d8c83ef27b400489f4823716341bb811a83bf0e547be40cf86ea033a0a5c5830295076e25583c483b3161c512403b820600ea0ebc52f045d07562e088e083a70acc33541bb807a2ae20dac64716bd06be0f383d0834f050485541a588be24ea005c9ad0011001e0058a9d25f6295c0038a9b034e2a5c2c38a79072a09fc4954007834a17040058a9d110a001a0d3c00b1aaa2a720cfd2db07f5001e32a8699057e0c14003400b90a2069c54d819f034a002c4bc80270039069e0cf81a5034e2a5c32f85850d061f943b986570b8611241b68c3725ca35ca005c097152a002c22481a4834f069c0cfca950cfe067a0d3c1a5034e002c22441a7985e0692005c00b034b0044428400b90a22a7c32e800b034a1a82005c1a706da2a7c6e98a9b0cba106c995851d152e0e3c00592d0834f14942e18a9f0cba16dc0d2cdd30b921d2c54d419f812e2a720cec3a10a5a149c98a4199833246444e041998b06161c4e14089811226d20c0cb8d17de0e9c5f4417f923e27840898a0682ef0c1423f41358e4e2ae208cc1fb0491045e08b89f4821347049dc40cd923e031e18b806e81570c6403740918c2e20a4008406f812201bc055892c80df01bc49981cb012101be037893525e602460848177126e024449980c71256107c12a8926818f031c0848091126624dc20d80cc821302444998935012e01bc49640c7926e2494063892d06f60244499841b00ce042449740c7818e04640bb8937012224cc20d8911063623fc09a831d060a471c65a4119818e0244499858702ed031e49a809100de24ca048c0c7124a24dc048892d023224bc4938157a18a4b8c2d74091806e0242063c0c7125600dc4968097126a045623b91ea818f055c49685c5186e158a048c17f124a249c34d918f1256)) (q (ReplayFast.packedGroup 6 0x1fc7d0931502c62c8c44d836d0436112c3b887790efa022404c8acf0dfe2d0204cc39520823e1477b84bb0aa618f456d408996662b7c5a58bff16b5021e0968587010e2ccc56f8b5b072a0b1c3d54087825a021c5678b41058e0762043c41f01a22c7c1568b5280ff2dd45ae8af716862d5428f82c70b4901d61ca8647097604241df80cf1f05016e5678b37058e168a02cc6710cee0f745418a7300b206ec02d813b154d016e33880250b8619c431f864b1796400c34c818b04c1016633888df00490136099800c804b0044130401f803e079c9798024803f4bcc00f804d00b20cc4a0681af0d65013600f833118864bcc86681eb1fe64474074805b201e01d435988c305c2072c026811880eb0cc480786490c96400c4de84810a620e7c256896d0131016e7f98015003e4bcc02d836b095a22cc1e184a70902089a02dc3310242232200fc0150022310c198801f0d6e1dbc04d829f12624bcc00a802b1fe604942b68607137a030200fc331286603e49798015002241e401580cd08fa0cc4a198c430d36433411281eb00ea04942b680c312a235f46df8df900b606b414183250e8a1cd40e7841705690056617802b002a0c1417f8c0106860f7406681d3011201fc0f381dd0bfe1adc25c809d06fa071c00a830505fe00ac1ee80cd03a601fc0f38343011230040ee85ff0d661adc25c8087013a007c57b8adf01621e643b992d31582016674f84810921007e00a802b00fe0d0c0448c0103ba17fc35980a7002a0c1401580cd026e0bfc1ee81d300fe079c1a18089180207742ff86b30d6e12e4043809d0c8e41e47ef89171fc2007c02c8fab013e0c5c073409f83f639d204ec02b1506027453040878b82021c0da409d800e04dc131407f80fe0052044c01503c601fe18280258056098200ac0151922248c96d802b019a005417085c32806159c224865707ba093415e869920f200945b881dd03c212040d28efe804b03dc47d40159856027c96d802b068a0054767809d10da178408b864b004a3eac35f402584963fc46234015813e0f241198b6b1aa601fc0128015042d01fe1a282b7057a00ac96d83dd00fe4b6c0158f37027a17f442b85ff11de3d240ee8e4f08d2022204fd2db0576073202cc6b701c616fa015c193003a00ac1989433281a1acc02c809f00220cf45e581e30371027e0c9801d00b200ac19886b3281a50cc32b80ef0b62400ca0e81f905a6170c34c84b701b2112202cc02b06621acc11f940d2866064c32b80ef02ca136405b85b11e2a50740f48bca805700ac0c9801d06624982015c193003a027c32580ef03ce07a40b986970b861514094802b0c92443c02c807308c9016602c8ac4805700b4015832a82e7027c0f081e70c9603bc0ce802b02e6400a0cec09f02ba064c00e82150c8e0e142a3409f832606740f280270c96400c04f88fb0d7e19dc33f8bcb1886447404d8481156a20b20f2c193033a170c32b86990c96400c0c58bca833b064c00e80ef0c961afc1fb91928327064c12781dd06720d340ce8009251e1a9c15480bd015202bc0f280ef0cfe0afc11c8245085608bc34283330d661f943f584b9037e17243c486c5252a30dc23e8255099244dc56842558252186c37b424f84aa08be32d86850fc61df432581e5033a0024077900302b6456400488690cfe093c9f68317045d09560f280ef1185093e52c8a8914f64ee4037423fa8221ad20dac6b30d6e48a41e381b483cb064c0f384b300f2064c01fc33103ce12cc93190a702ce135c01f419d8cf20bfc160419382de0c0c0128015042e000a0b7c0090e15059e458834e81df1c1c198819d002203bc3b786b7053e464c00140ef833a1c1c008816f032603bc19894330606002494784b909b621f41a781c702cd0676198943306060024077819d01de0cc4a198303001217f40b7887d0bfe4f04385416f89ba05bc3ea419381de1c1c1988129032607942fb858128660c0c004836b27ba17a4110d44b0bfd0796198943306060024077819d8d663a7c3854167885e23e2077c65701de4b9438385c3002103be0ce80ef0abe1b1c0b340ef833a03bc0e580ec81df067400e87070722157c19880ef02ce3ecc3f692610f3e267a0cec01d095a195c0ce9127157d067633f8707090100d615f80348323330473181511d65042e1c98a3a806b00dc2e286310ba200d42e286310c5610148aa936b033900d62e28bfb060a093401a824e80f701ec0df8642817f29f418b8a1081070c14118407f803e0e82023c5c5101a011a035c5c50a9200dc12085d10321011e03f803700d6009c0238037102226f415f86ab1ac621841a7407f8b8a203419880370d6a11c44de404780fe5072013c02715c64ff44bc8a53008d009e4bc80831922009c092408395c64ff42f38ae30a4a348464893f5017e1d444fc83ff02161f1c0e08082817f4c547e493f480d702ec05f83370bea48a201ec037007a01ac31d400b8016446a002c00b0009073e00586e2834f002c829418598b603320b2c33103c9055608987488243192c35f83f70cee0cc430386b7111648a2088c4251c91041e083826f04ea2f42083cbb904d62eea07fd10d0056347c8ad40dda7ca487206bc2af2325033e35485b6814f19c474f8260807f1adc01f850e80f7100c5bc407982ca057c0ca9243032d01de0dd83171495) (q (ReplayFast.packedGroup 6 0x1bec3f740058b92010c50e803900ea090c070907f1fb601c400b8031009208f40458143001202642c4807f000a2f045de8059075e2efa002c02d01362f545d58ba5178a0dc4002409b81360dd45e4409b83de31e438c8715042102660168ba117ae2f0c5e68105175d022e01682db02823412044c9211412044c4f1407580ea010a03fc6570cb21644094858f0b122c442f28b0e80eb00e434a86590486011400140658cb20492021c0390cae19640218bdd17c20ebc1d48bd918a22f6a021c4050072039421486570caa19645f0838317b22c144e285e5025100e632b865900ca347c0218d1f00ca02dc8aa8039005a25ea01cc03900cb347c5c540398072019468f8bf280cb0ec432a865918a611fc5f34039813200e401686550cae09240e68d1f0c821964349838315fa10042b8842901be01947f585b680cb195c32a81290fc22bec02dc02d020e2e5c5c982671729016632a86590929010e5f683a707062f9a01ccc53014e010c0328059171a02dc20086410c7e08d401c8575073d00e601c86550cb203fc5d7848309d614245db8151015611aa02cc06500860ecc02d8b8b01fe195c32a865912b6120c28480dd00b1019602186570caa19645c28be900b62f9c07f8bad12b6120c0a885091769016e32b86410c7e19540e682350ae9010e32a8659077500b662a8043005a0a6403f805b081e44a40328b85013e032c3e94065805a016c20780650c4a405a032c24517ba00b402d8245081e44a4032807e80b7016c03f802d0cae190431f86550af20734312809b005a195c32a807f039a189402183a900ea2e2202dc04300b501fe021808a805b010c016805b847608e45c1402d80fe195c32a869300b609140168b23039a2f82016c07f005a195c32a8089092e0f742c78a348113022402dc0430c821a4c02d80c10b6e2e340218feb170e195c32c8383013903060218129171901fe320863f0aea01fc3b2405b8086195c32a865900b501fe34986411fd616dc02186570caa196411d8b8d0252016e1c189c51709010e32b865907060302016c6570c8218fc32c802d079209048bd823325d20e74053402d805a016c021807f1f8e006c061910516f5030e03f8fc70036455406183b3220a2e82061d1051735030632a865908fe02de5f383b317ed01fe021807f1586029e0c0809d043a2e1a04ec3a5075a2e1203fcba1173a0eb45bd4043848a2e64021910480eb09145ee405b805a016c03880750caa196423f882c80eb195432c838b15a9016e32b8659173e016c1c18b9a80b70ebc5d0402d80ea195c32c807f013200b41c1809d013e016c5c2409f87660ebc5c4409d8cae196403a807f013200b41c18655048a2f641d7847f17e5026e32b865917d60ebc63a402d8cae190431f86550cb200b46298be307662e1c11d8579160900b61498c551f8e3fac3e98349005a267421f82648133195432c847f17ed01fe03f83ad074e314c5f4407f80fe022e5c68089848a2f82043c6570cb22fd41d1838317d101fe32b8659074a0ea403f838317c901fe1d2838f010a1a5432b86410c7e195432c80eb18a62e145de8be7047611e43f985090af22f245d3819b176a15640be908680eb195432c807504de11fc5e040758caa196423f8bd280b301d41d9805880eb053c5c28153174d01961d78bd880b70ed45f2405996fe1cc45c0404d8832001a013c2d10e390086015802100b219dc33883dd004e2a0c0ab8aa6804f19c4010867700b2009c1ee8a83006e06ec7bf83ce804300ac33b8021009a009c33885c3006e0f7402c863f04060c644da89cb00ca29fa026c6710cee008402d85c10c8e179c2db91e10cf2123c7d5804d07ba01644e28383072a3bb47b1855d02ae01fa02dc04d0ce219dc1ee80590cf207341ca89c50706402c7b08777246e087c3d48f751de24c4c2ae807e809b19c40138707025a19dc1ee80590cf2196c02d40218cf200ac010804d0ce219dc1ee8087004e1c1c09680590cb6271403f80750b06324c16382d5151a2b3a03fcae5031a2cda026c671005619dc1ee8021009a016203ac70700560de42c1844f28c21dc49cf83b8809b2a0c0268aa68043009c01b80590e0e19c433c867707ba04b40108b7503762bdc5a1851f273e1dc4a284021804219c45238671004e1c1c010812d0cee0f7433c865b13c2172c28f870713ea0b1c3eb87bf251632ac69180748043009c3838671025a19dc1ee80370c960c5c5488135001a147c010815b200501d65a98587072a0a9a02cc6710056226a013c02b004d010600f8832804f029c02c86710cee0f7433c865b0c8e04b40208b3316022cc41ba805b288e112c5a087770b86009c3b586c51686161c19a40418ce219dc1ee86790cb601045608adf15b612ec15540418ce219dc1ee808902960224338812d00822c1c58984bb0ce219dc1ee865b16360424820854d077e1e0458f8ae30f3618145904041811219c433b83dd00822d3c20c83950b6a161c5aa80270b8a01fa020c0590ce2010418b8a38808319c402c808909760b1c33b83dd0cb601d42d2851f00822dca03ac0890b8619c433b83dd08f22ad403a408980b219c4096867707ba196c41780890a2e147c5ac8b5b004e11e455a84250116077a044c2c706ea49da043c5170a3e2da203fc67108f204b402c867707ba19e432d8647010e) (ReplayFast.packedGroup 6 0x2782043c003132501fe0018b2080eb000c9cb407383ce096c704404980062af402481ba80df10f4002400385c2000a035c72f000901a6250800480cf207c002400b8516002a032c029098d016e7958f2509123a0a02ac01b226205e201ec03d000900060008c8a808f000412e40438002080201ec00125c900e6000820e8067000424e402b8002478a00ec0010405003e0009150801b000432940099506043c4da4003801e00ac00e8207001219fc0018591007206ea001c00f003a00240018033001900e640c886502aa0c5c48e4033805600cc40c8681042a1f943b9886506320dd4a1c930b08a20014078890a8067081c34387e30e761fac36287e50ee61d9c39c80390cba296c1468033062e280c4f2865d058e02e4172876100862ff4417403388360dd4a1c94510066434428e40398d0e1f943b9802b062e28241118920801b00ac004867f03761a1c3f28767007200344f18a6308360dd41f3866314cd0036004867f03761a1c3f586c5007a296c006403d8006170c292867f001206ec34387eb0d8a003c8ee88fb0b924a0201cc67f001206ec34387eb0d8a003c015800314a229d43318a5b0e960a3400685c9046e29b2019c37528b9003e001800f179e00ca007c0030066348400e82150426189c004800f059e00ac2c889770a22107c9f5896909720014237881f095a05c43fa4033801e0024015803302521cdc1674033896200740018213042a003c01980731ae234a437a40338002007400184b1224d003e001800f0b86007401c940307023484019403980061124007403381b2047401e400f803a04a4015800f0066003403786870fd61b1401c841b0afe187c30c8ab10552172453181290d0e1f8c3be873b050e42348538235063a15dc1c78289150900e634387eb0d8a4004a0f906f0552063c0264033803a04a401582070072198c34187e50e7202e40868033002100e6007812900560c5c4b182e2806712d40f382cd1c122db404991050571003e004867f03760a9433f8009037600741038129000600ac40c86830fca1ce425a80b913be0c5c08681e7123a13c470482cd186e00cc007910500e21514272401d803a000a009c0010d31002600180370056002409486870fda1e7c6e985c5137a0afc209897709ea071c143834f137e0d42004c0030a4a348400480370b8a007401c8055224a058447d843f0bd6011c1b7838d05fa49844df8012808f17ac292803700d60bcc1aa83ea8073112400140138056000c6e985108013000c2e282bf006e295405280f5000600dc0238dd30b8a473c4de84052106138c28885c5137e4982001c0130006002401580390fca1dcc18b891913fe4b4c50740038012004c015867f000600142be831703ee24647d787e30efa101c50740038012004c015800300721fb43cf83170e1628a41398804807340ec42a4003887a12b401c80030352082a01cc001095a1a6421e8817001200ac0ed81ed03ce0f7c4028167025212e418e83668027002452c866300722a948d487ed0f3e16440158aa900b6001c20f80d5001a004c4a080048027276418d898b1112181405884b9038e004a02dc039001229643318aa523521f8c3be87eb0d8a16440158aa902de079c384800d0836187c154834f00de0c749ab84b914f6101c3ae80048073000400489d90072016c2e082032741016e15f802b155204a418d898b03ce12cc853815f063a0cb49ab84b90a1e13cc18480608073276401c831b0022262a01cc0db154241143f28773274200042e08c3725ca29aca1c800580724bcc00240598e661092002c63b00b2019401c91eb00b611ec25a8837000a2b4c593813700ce106c0418b4880cf016c01c830501060442002d48500b6137c01c841900ce001425f8305010610947a040058072016c5948005006a10946aa8305017e161c7a140678832521401c837700d2355404180bf00ce2cba034c039290a016c26f8059097e052c0348d5515ad01a631d805900ca00e48f5805b08f612d441b920a80b7016c032c0c71229016e31d8039060a097c17a81e700b205a48e3830b096647ac41b8477008a316c08593190d1e487427b8033051e0dd459281ab04de27ea02cd2fb007101262e6800c807b084c25a8db90dea07c44fc403980722cb404b886880732cb431d803d0056374c547803917fa001ca428591083e39bc9f5403d965a00f42c88039165a18ec18b885f17fa286c01e802b290a010e32e90ab0fc63ed426087ed0f3e107c290873f014613d42eb84c301a6069a01ec63b1ba64e9a01cc63b0072374ca434039965a04a401594850c7600444b1803d0e122bd2016c1dd25cd00165948035165d000600080390cae190431f86551a3e00145fb81cd0aea08f45ef4005800200b4349862a800301240028043007200b434a86570caa1964349824300e201142b6806501e62e8c5d28275047a00041fe8b1915f50126002804300721a5432b86410caa196434980e1048641fc7ed88f500e20064024800102fe15b402d9085053e09942d981b307e204fc1e98861138a07340438be280031a4c01686950cae19541fe8ba3174a2e9c000853704ea28e2002c043007200b434a86590d2600ac03a81c70486001402c907f00e22e845eb8bc307fa09d404440598cb200ac01c80690cae05041b98b1512be2aa4573811302b2)))) (q (q (ReplayFast.packedGroup 6 0x447c1a582a90c361f343e787a50f4e011c41d85c3033d011e2c385170a720c5c77c8379130500ee0048001001a033c6aa812301da161c979857b05b2199401d8063060a07a435187ff0d8a186c154812f0432091a006c009000200341828d5525e615ec091866523720d441a682d901da0aa418e86a30b0e1f4201dc0090002204c07c400d8002033c004d26301f2043470484b303ce002428780df012600643898071032a0004907800d01d2355414a400d82ee0c9a004ca19001204340f384b3032a3824000920f001a03340388b4509fa09640198113083601fa019c41b0375003e0f384b3032a00349078e09068201c4074400d9c120c148f5825f09fa01c4049925100a9002608681e7096606549318e09001a06fc15f90a700e2003c38980090ab5003e0868e0903ce003415f8351214e498c007808d0fbe40a2007c10d1c12079c2598195001a024c05681bf003e0a72006c4b303ce143c00781e70966143c0868e0900e21c4c2108423032a498c85381bd1e2a00261508248800304540008037000600cc0294001821a00040298115096238240f38071032a37f4074400180d20bfc000803b1bfa445c0a49433015202f410240018962011c2878413022a0434066800d1ae21924326865100de0004a1480910142013c004807d048608f42a585790006169c07040919ae21944258850f0c9200043268115019a3824038871301be10a4202856b0ae6152c00b400d8962011c2878115021a03347e5800d0ad5002600484c5009d01f60c8807d18760534633407d821a0e9c0a9814e808f011c17f81c8808f043408a80cd00fa13f425880911ae219243288047012e096405b814f0762116a05bc153029a30c41d18c32812f04340488d710ca212c432480470c9a0454066807d09fa090c0388e090142152c04b8003029a16341c440978a96000c2c68eb91d520e8c75a4091821a045404880711c120362048c10d22660454066807d09fa09642b583b50752031203ec4b108ce144c2868fcb025501a60f38053822a0362027c09b021e025a01ace49029a3a6a017cf4109123a1200dc00d1aaa00d2006c01b00d200341c08053009e000c2c681bb1c1202da006c091006a2b0c1bf806900fa003407580e5018200bc2cb80d88183084c424400d8036024401a837f00d201f468c84290806100420281390aee213447d802d04521f8401780ff019a3f2c1878035080210142bb87e1109a01a414b8ac309620c7418a801302b603f42a28463001a18440e1808b1ff2027a048c0030b1a006c03b4069884a006e00d80d8805b0254034401b896a00b400d811f012203d406993ce812300b401a843f009e047c7048481012100b601a80c1045608a4083864b020a0d6c21f8ac304ca12d4399802d09e60c3a083c03522aa0414083835f0ae5041e3108c36820b39c41c340c1a2aa12d401a85770c42004a032c317013d00d601a8065084a005c6e980d8806b030401a82db1f96040a01ac065084a4bec01a4103860a21aa01ac065006a040c52c873311f9040e2c1810325f6020c57541038c1e03060328424816f0c6405b4065822a038400b8587006e01da021c317014900a6258806f01e601a427e80d3044d005e070858300050036174845d0a1203347e58c5b0182038401480170036051c33d800c80530ba403e850908ba3f2c0668c5b018203848aa802901fe114c258838700ca0d7c0a3804305e2375a07fc03702d626c2060c50908ba3f2c17480cd18b637f48aa84b10b0e160c0018037018206541ca80a11b910036284845d1f960ba40668c5b22aa114c014800d002e05140a381c105ed003603e802f020600342918386805300a40eb814681ef0eac7a140f587fe1ca2002c4a5000903ce253800481e30f2c00240d382da0012059c443000902be2578004812b12b40024085817a021203cc1dd00f1018634b8060810b02cc1a9407b815e025202bc03700f60362012c69b011209dc1388279010a036425a80250026079c0cb816d000a015c6e9807b8066000a02bc1bb0236106c00185c300ea01247e293010c39009606c808904ee09e401287330376046c21d80028073139c05f401f80ae034c0ea801f0ce2009200fc07b0d2e007c01c407b81a618c42b281d506625074a0682c3286601ea069c0d300ae358a069c7dd0662007c4198ae90f8d034621980be80af03c4079802125e600dc0018707000a01d428c83c101a203d435884b9091a1e2c3c687a10eea1dac3df925f01a60f94917826f00ae029a07ad2f30e0e001403a83c1006e000c2e485ed064203d407040f38e0e00149798037000603cc2e485ed0bce038403a83c1064203d63de87a10b5d03ce8c4815d0b8200dc979867701c2192c383800500ea000c28c85af0f461ee492f82510d7d03c62f381fc81df2014002400380063f02004c00300110096001802480ef000c03b40e980060612066c0030199039e001811681c3000c1ee40dd8006209206cc00304c10356001893881a7000c4e240d1800604b2067c0030ad9028600180a08197000c1ab40c78006039a061c003114103060018b42817f000c54140b78006272a058c00314c102ae0018a72814f000c50340a58006292a051c0031461027e0018a4e813b000c438409b80062af204cc00313e9025e00189cc8117000c50b40898006) (ReplayFast.packedGroup 6 0x2a007c001022a0162005c3971fd6061c007800a802f00041828001022a4bec93e825f016a21ac212852d0032001400b8f368033328c64c801b0009005600a889d12b100562628014802f0ed47984015897a252a009c06f012a061c0f1806701e6038c05d903e8003036400480010021002e22a8187001600b2007c05b076201b2002c005075a0ea464e400581ee328a001c2570a9d000600185c3003a30dc00280008007000418b8009000e02fc001800f00120b8439980cd086e12ec05891c9083a06ea007c0090022030c00940038012004400180bf01aa02ac80587730f32003c2e08014801f001c0dd813b083a0384617918d0135001618b80148003000405184190032003c04f8005002e029c05184bd06ea50ea00cc005002e00442e085c3018e000c05380a3011612ec0404005802e029c0518011015e00f401585c3014a031c001837b011643143e18773077e1e641648004802f12d4008801717f2000a00bc09d0022004c066801700320382009c0d300de068c00940198a2e0b8404c8089058e028c0ff808a802f004417080cd01461ccc0638099013a30bc04f8017002612f4106808a802712d40698013004e2424a1b4017802e034c03781a2802f0044617809f05c203340518733018e026425e8017034610c48e4808a802f028c04c80cd02b6517c0454015807a02ac21a8007001e026c25e80150376107400881f30c0a4c740708797077e14ac7da85b70b9200e200ac0070156003c04d8dd3000600540ad80d3097a035491a4015801e00446e98003013602ac01e843501aa49b406d80b101c219a428b8015233e49da00ac09b0156001c04780b0801f003c01e4013816603c4079400f986e008400e801106624624a19800f067e0882007c01d002201041548015186e00848c485c9002e003c00982e1058a2f2c07080030a2e163430d87cd0f4a1f646ec866d01cd005e00f8076802700746178010801f10d4011400b805e3cea002c0d3015e0012004c0130003002c02080010012007400590a7063a220c0f3806102b6034c00c800f1ff202fa007c019062e3fe404540018012015c0058009002e022400084570636021a000c009002e06ec00782ff0162022400084b90016033404d80130966079c85380c917fa0c7403a8049099640dc3fe873d017e04dc8188e430c7209a456340178012036400782ff001600240668017062e022a00bd0a7063a079c25c8017058e04dc18b86c31066027a00bc31701310006004800b0002115c06c40018012000c00782ff0972005c18e8029013602c481b87fb0ece1dcc000940706ee00cc055802507cd00a600b831d0012000c00782ff0972000418b80a5013e0264163903703a21fec3ff87a50e721d9c36280b906ee106c2c6853907ce017430f40178012002c85380d88027002406c400f8012002c84680d88017002c00982b7057a002406c84b324c60bd48e3813102d20b8403c87c910fa003c1c9840900960f5a005c0170012002c00cc0650135002e018801305c2253c00482bf00160af406680190962143c21489a107fe101401493d51c9a13140458317017d00c600481e701b10066004800108fe0c9c00c401380120afc00582bd04720d041a3943300261a5c01880bd23fe06fc17a80d880630adc43e80850aee10345594019824a11fc6e6400b8016005e00482bd057e036417a807b007d004e004801d01b1002e00480e100160afc2c380768017004c00482bf001612c400b801917f2032a00cc009019a00647a684b10012033400082ff068e09147028cd71f3e144c1d8845d21ee082200cc2bf00023d341a382451c0a335c75f899d02a203ec73e401797f20622005c0130002002c5fe85c30a4a04941b78dd080170afc00480cb01c2004c004800b0062005c00c40318f9a0afc15480090c3601da00bc00900ea0afc00582a900ca005c362861b0085005e3ff851f0f76167c128878924820c74004831301b2056ca1a80d280170afc15480090112026c0dd800b0cca1f343e787cb0ece1dcc3dd87a71f6a41948e681b1002e02ac018844900ea147c19d825305ba034435e403180020db42284017857e06ec04482bd0962005c1b69251006611040398086802f112403a80bf0a3e3bba009c00901c20afc15480030a2e004c0e68017013606ec00580bf0f9e1e9c7774017857e0aa40048065002e1ffc18b80a50116473425c84c501de036200bc7a90d8a47e47ce80dc80270384001801700260de4011c0ab00330c5c053401380064c4c3d287cd00160c5c04f8f9d0149002e04d8f9d0375002608a8d55060a000400492970c8e003409282ef04be03f417a4009801204546aa8305000213ac01b81750966079c9318045211a471c12f801301f2071441b82f50b8e0e0c43e81690616165456c83e9010a08b400c8dc71d2e325c72284f71e5e3c0c34781a11592002a00cc03b024e4874347801900620bac0118047191a017c6388c0304de1f12023c3a71d3211ac723403b98260e9c6e44037822a35541828001024a00366e8800d1b8e14b46e483ad0752304c7e58dca801b0ebc1d28dcb06923722004c1151aaa0c1400080371c5e4bec092886b1ba20e0c1868dc7074a3722000c0010012033c18282310012000400680cf23d61414979857b1aaa048c18282d901da161c01d831d0ec2)) (q (ReplayFast.packedGroup 3 0x9043f9800300d610941ae8013001a00d4026810f033225cc7a484ed1d41004e1ae842512ae00547a0400f80020afc008830525b64bec08a8013222a005c0358c5b06ba10944ab800e802f000415b92970c964bec6a383051aaa002c080817b052a060c02889f901ae465a009c00128da004600092970c96002c08a8011068a311418840118002002c08a8ab71aaa0c1497d81b707d5003e12c80150025002e00083050002003c25a80170d1a1924232811f24fa0454005834d06a24514902819706160e5c56c80108017000400784b5002e1a34324846525b647ac08a907f0015004e7b48f9b07663332005c01306ba) (q (ReplayFast.packedGroup 2 0x3a002c007000a000400580830e090016000800723d6000c6aa852d08ba002c08a860f05c207d41c88f31001a001487e91850069001e0008d550016045404182cf062e001c20c8f430b0e4e8a007c0011aaa040a001c001060a00441a8800100224a5c324830525b6355497d800b022a0af415f800f230a) (ReplayFast.packedGroup 0 0x400191eb001211ea001c001060a000400180051f960454212800125f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32373 : (runProg 6 (evenMask 217) (s32373,get4 s32373 0) p32373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h38 h44 h64 h76 h84 h86 h90 h93 h96 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32373 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z5272 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2010 71),Z6720,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2868,(R (R Z7168 u44 44) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5387 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6811,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7322 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4736 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1427 96),(R Z5759 u107 107),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2489,Z6906,Z2489,Z2489⟩,⟨Z3446,(R Z7641 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u30 Z666 30),(R Z4937 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1758,Z5970,Z1758,Z1758⟩,⟨Z2668,(R Z7051 u116 116),Z2668,Z2668⟩,⟨Z3719,(R Z7825 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4023 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z5288 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2064,(R Z6746 u116 116),Z2064,Z2064⟩,⟨Z2907,(R Z7213 u116 116),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z316 7),(R Z4308 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z5403 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2342 u125 125),(R Z6845 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7451 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4783 u76 76) u86 86),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1572,Z5786,Z1572,Z1572⟩,⟨(R u57 Z2525 57),Z6954,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3506,(R (R Z7739 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z710 7),Z4965,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1817 u107 107),(R Z6094 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7090,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3763,(R (R Z7849 u44 44) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4087 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),(R Z5305 u86 86),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2119 121),Z6765,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2951 121),(R Z7246 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4591 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1227 84),Z5471,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2409,Z6866,Z2409,Z2409⟩,⟨Z3326,Z7496,Z3326,Z3326⟩⟩,⟨⟨Z531,(R Z4864 u76 76),Z531,Z531⟩,⟨(R u96 Z1637 96),(R Z5812 u107 107),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2592,Z6985,Z2592,Z2592⟩,⟨Z3606,(R Z7760 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z748 71),Z5042,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1879 38),(R Z6386 u44 44),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 Z2800 126),(R Z7126 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4223 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1064 93),(R Z5325 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2183,Z6787,Z2183,Z2183⟩,⟨(R u57 Z3021 57),(R Z7274 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4662,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),Z5493,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2449 u107 107),Z6888,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3385,(R Z7591 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z623 u29 29),(R Z4894 u76 76),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1698 65),Z5854,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z7025 u116 116),Z2632,Z2632⟩,⟨Z3666,(R Z7801 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z5206 u86 86) u90 90),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R u38 Z1947 38) u54 54),(R (R Z6562 u28 28) u116 116),(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,⟨Z2850,(R Z7150 u116 116),Z2850,Z2850⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3974 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z869,(R Z5276 u86 86),Z869,Z869⟩,⟨(R u71 Z2018 71),(R Z6729 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2875,(R Z7192 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u38 Z267 38),(R Z4292 u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1143 7),(R Z5391 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,Z6817,Z2310,Z2310⟩,⟨Z3107,(R Z7381 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z431 65),(R Z4747 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1485 93),Z5767,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2498,(R Z6915 u116 116),Z2498,Z2498⟩,⟨Z3458,(R Z7676 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z680,(R Z4945 u90 90),Z680,Z680⟩,⟨(R Z1762 u100 100),Z6010,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2674 36),(R Z7066 u116 116),(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3735,(R Z7832 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4042 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R Z5292 u86 86),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6752,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7217 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4339,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5407 u90 90),Z1182,Z1182⟩,⟨(R Z2347 u125 125),Z6849,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3254,(R Z7466 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4791 u76 76) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1579 u29 29),(R Z5790 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2542 121),Z6960,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,(R (R Z7744 u28 28) u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),Z5018,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1824 36),(R Z6162 u116 116),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2751,(R Z7097 u28 28),Z2751,Z2751⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4107,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5309 u86 86),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2145,(R Z6769 u28 28),Z2145,Z2145⟩,⟨(R u121 Z2956 121),(R Z7252 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4599 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1250 57),(R Z5476 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2420,(R Z6872 u116 116),Z2420,Z2420⟩,⟨Z3339,(R Z7520 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4868 u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5820,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2608 u116 116),(R Z6990 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3613,(R (R Z7766 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z759,Z5052,Z759,Z759⟩,⟨Z1911,Z6418,Z1911,Z1911⟩,⟨Z2825,(R Z7130 u28 28),Z2825,Z2825⟩,Z3825⟩⟩,⟨⟨⟨Z141,(R Z4239 u86 86),Z141,Z141⟩,⟨(R u30 Z1078 30),(R Z5375 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2207,(R Z6791 u116 116),Z2207,Z2207⟩,⟨(R u57 Z3031 57),(R Z7279 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4679,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1372,Z5499,Z1372,Z1372⟩,⟨(R Z2453 u107 107),Z6892,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3413,(R (R Z7595 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4921 u86 86) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1704 65),Z5858,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,(R (R Z7032 u44 44) u116 116),Z2651,Z2651⟩,⟨Z3674,Z7809,Z3674,Z3674⟩⟩,⟨⟨(R u96 Z804 96),(R Z5214 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1977,(R Z6622 u116 116),Z1977,Z1977⟩,⟨Z2854,Z7155,Z2854,Z2854⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3986 u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R (R Z5280 u86 86) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2023 71),Z6737,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2884,(R Z7198 u44 44),Z2884,Z2884⟩⟩,⟨⟨(R Z295 u102 102),(R Z4298 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1149 7),(R Z5395 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6832,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7421 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z453,(R (R (R Z4768 u76 76) u86 86) u90 90),Z453,Z453⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5776,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2505 u128 128),(R Z6936 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3472,(R Z7710 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z691,(R Z4949 u90 90),Z691,Z691⟩,⟨(R u36 Z1767 36),Z6038,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u36 Z2683 36),Z7077,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3750,(R Z7840 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z35,(R Z4056 u86 86),Z35,Z35⟩,⟨Z969,(R Z5296 u86 86),Z969,Z969⟩,⟨Z2083,Z6756,Z2083,Z2083⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7225 u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4354,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u20 20),(R Z5411 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2386 126),Z6858,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7470 u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z497,(R (R Z4795 u76 76) u90 90),Z497,Z497⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5794 u107 107),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u121 Z2550 121),Z6966,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3546,(R Z7749 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),(R Z5023 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1831 36),Z6246,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2758,Z7107,Z2758,Z2758⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4189 u86 86) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R Z5317 u90 90),Z1023,Z1023⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6774,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2963 121),(R Z7261 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4614 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5480 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2429,(R Z6878 u44 44),Z2429,Z2429⟩,⟨Z3353,(R Z7550 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z551,(R Z4876 u76 76),Z551,Z551⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5829,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2613,(R Z6996 u28 28),Z2613,Z2613⟩,⟨Z3647,(R Z7774 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z776,(R (R Z5198 u86 86) u90 90),Z776,Z776⟩,⟨(R Z1921 u102 102),Z6450,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2829,(R (R Z7135 u28 28) u116 116),Z2829,Z2829⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4248 u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u30 Z1084 30),(R Z5379 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2212 u44 44),(R Z6796 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3045 121),Z7284,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4691,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,Z5503,Z1381,Z1381⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6896,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3424,(R Z7610 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u93 Z644 93),(R Z4929 u86 86),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u36 Z1714 36),Z5866,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2658,Z7042,Z2658,Z2658⟩,⟨Z3707,(R Z7814 u44 44),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z817 1),(R Z5218 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1987 7),Z6650,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2858,(R Z7159 u44 44),Z2858,Z2858⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4014 u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R Z5284 u86 86) u107 107),Z917,Z917⟩,⟨(R u38 (R u36 Z2041 36) 38),Z6742,(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7207,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4304 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5399 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2330,(R Z6841 u28 28),Z2330,Z2330⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7446 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z462,(R (R Z4778 u76 76) u86 86),Z462,Z462⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5780,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2512 57),Z6946,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,Z7720,Z3500,Z3500⟩⟩,⟨⟨(R Z703 u94 94),(R Z4957 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6062 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2735,Z7083,Z2735,Z2735⟩,⟨Z3759,(R Z7845 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4063,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1001 84),(R Z5301 u86 86),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 Z2100 57),(R Z6760 u44 44),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2946 57),Z7240,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4559,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1215 84),(R Z5415 u90 90),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2401,Z6862,Z2401,Z2401⟩,⟨Z3319,(R Z7481 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z509,(R Z4803 u76 76),Z509,Z509⟩,⟨(R u96 Z1589 96),(R Z5807 u107 107),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6976,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3564,(R Z7753 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z740 71),Z5031,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R u36 Z1840 36) u44 44),Z6354,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R Z2767 u125 125),Z7120,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4196 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u29 29),(R Z5321 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2173,Z6780,Z2173,Z2173⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7270 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4627,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5484,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2437,Z6884,Z2437,Z2437⟩,⟨Z3376,(R Z7578 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4888 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1689 65),Z5841,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z7016,Z2623,Z2623⟩,⟨Z3653,(R (R Z7792 u44 44) u116 116),Z3653,Z3653⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5202 u86 86) u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u38 Z1928 38),(R Z6538 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2836,Z7145,Z2836,Z2836⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4274 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1093 30),(R (R Z5383 u90 90) u107 107),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6805,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u121 Z3057 121),(R (R Z7288 u44 44) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4716,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1391,Z5507,Z1391,Z1391⟩,⟨Z2482,Z6900,Z2482,Z2482⟩,⟨Z3437,(R Z7616 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z654,(R Z4933 u86 86),Z654,Z654⟩,⟨(R u36 Z1726 36),Z5872,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2663 u116 116),Z7047,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3713,(R Z7821 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5268 u86 86) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1995 7),Z6713,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2863,(R Z7163 u44 44),Z2863,Z2863⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3895 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5273 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2012 71),(R Z6721 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2872,(R Z7170 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4287 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6812,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7354 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4742 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1429 84),(R Z5760 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2491,Z6910,Z2491,Z2491⟩,⟨Z3447,(R Z7644 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u30 Z669 30),(R Z4942 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5990 u28 28),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u36 Z2669 36),Z7052,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3721,(R Z7827 u44 44),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4026 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z5289 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2076,Z6747,Z2076,Z2076⟩,⟨Z2908,Z7214,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z317 7),(R Z4309 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5404 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2344 u125 125),(R (R Z6846 u28 28) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7454,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4784 u76 76) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5787,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u121 Z2535 121),(R Z6955 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,(R Z7741 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),Z5015,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1819 36),Z6114,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7093 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3775,(R (R Z7851 u44 44) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4091,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1010 84),(R Z5306 u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2126 121),Z6766,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),Z7247,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R Z4594 u107 107),Z334,Z334⟩,⟨(R u96 Z1228 96),(R Z5473 u107 107),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2411,(R Z6867 u116 116),Z2411,Z2411⟩,⟨Z3333,(R Z7508 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R Z540 u76 76),(R Z4865 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1638 96),(R Z5814 u107 107),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2596,Z6986,Z2596,Z2596⟩,⟨Z3609,(R (R Z7761 u28 28) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z749 71),Z5044,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,(R Z6394 u116 116),Z1897,Z1897⟩,⟨(R u126 Z2803 126),Z7127,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4227 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5326 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2185,Z6788,Z2185,Z2185⟩,⟨(R u57 Z3022 57),Z7275,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4666,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),Z5495,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2450 u107 107),Z6889,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3386,(R Z7592 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z625 u29 29),(R Z4895 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1700 65),Z5855,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,Z7028,Z2633,Z2633⟩,⟨Z3670,Z7802,Z3670,Z3670⟩⟩,⟨⟨(R u96 Z798 96),(R (R Z5207 u86 86) u90 90),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z6602,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨Z2851,Z7152,Z2851,Z2851⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3975 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,(R (R Z5277 u86 86) u107 107),Z873,Z873⟩,⟨(R u71 Z2019 71),Z6731,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2876,Z7194,Z2876,Z2876⟩⟩,⟨⟨Z268,(R Z4294 u90 90),Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5392 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2313,Z6818,Z2313,Z2313⟩,⟨(R (R Z3118 u116 116) u128 128),Z7404,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z436,(R Z4748 u76 76),Z436,Z436⟩,⟨(R u93 Z1487 93),Z5771,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2501 u128 128),Z6920,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3469,(R Z7690 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z682,(R Z4946 u90 90),Z682,Z682⟩,⟨(R Z1763 u102 102),(R Z6014 u44 44),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2677,(R Z7072 u28 28),Z2677,Z2677⟩,⟨Z3737,(R Z7833 u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4043 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),(R Z5293 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2080 u102 102),Z6753,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7220,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4343,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1186,(R Z5408 u90 90),Z1186,Z1186⟩,⟨(R u126 Z2377 126),(R Z6852 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3255,Z7467,Z3255,Z3255⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4792 u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5791 u107 107),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u121 Z2544 121),(R Z6961 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3527,(R Z7745 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z720 7),Z5019,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1825 36),Z6190,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2752,Z7100,Z2752,Z2752⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5310 u86 86),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6770,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R (R Z7253 u28 28) u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4602 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5477 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2423,(R Z6874 u44 44),Z2423,Z2423⟩,⟨Z3341,(R Z7523 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4869 u76 76) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5821,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2610 u116 116),(R Z6993 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3620,(R Z7767 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z765,Z5054,Z765,Z765⟩,⟨Z1914,Z6422,Z1914,Z1914⟩,⟨Z2826,(R Z7132 u28 28),Z2826,Z2826⟩,Z3826⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4243 u86 86),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1079,(R Z5376 u90 90),Z1079,Z1079⟩,⟨Z2208,Z6792,Z2208,Z2208⟩,⟨(R u57 Z3032 57),Z7280,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4683,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,Z5500,Z1373,Z1373⟩,⟨Z2454,Z6893,Z2454,Z2454⟩,⟨Z3415,(R Z7596 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z632,(R Z4922 u86 86),Z632,Z632⟩,⟨Z1706,Z5860,Z1706,Z1706⟩,⟨Z2652,(R Z7034 u116 116),Z2652,Z2652⟩,⟨Z3675,(R Z7810 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z806 u76 76),(R Z5215 u86 86),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1981 7),Z6634,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2855,(R Z7156 u116 116),Z2855,Z2855⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3988 u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z894 84),(R (R Z5281 u86 86) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2030,(R Z6738 u28 28),Z2030,Z2030⟩,⟨Z2885,(R Z7200 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4299 u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u71 Z1158 71),(R Z5396 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6835 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3204 126),Z7427,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z456,(R (R Z4774 u76 76) u86 86),Z456,Z456⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5777,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2506 u128 128),Z6939,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3473,Z7713,Z3473,Z3473⟩⟩,⟨⟨(R Z699 u94 94),(R Z4950 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1770 36),Z6046,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2688 u20 20),(R Z7078 u44 44),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3756,(R Z7842 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4058 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),(R Z5297 u86 86),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2086 57),Z6757,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),Z7226,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4355,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u32 32),(R Z5412 u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u126 Z2390 126),(R Z6859 u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7471,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z499,(R (R Z4796 u76 76) u90 90),Z499,Z499⟩,⟨(R u96 Z1584 96),(R Z5800 u107 107),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2551 121),(R Z6969 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3547,(R (R Z7750 u28 28) u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),(R Z5024 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1834 36),Z6270,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2761,Z7112,Z2761,Z2761⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4191 u86 86) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1027,(R (R Z5318 u90 90) u107 107),Z1027,Z1027⟩,⟨Z2164,(R Z6775 u44 44),Z2164,Z2164⟩,⟨(R (R u121 Z2964 121) u125 125),Z7265,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4615 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5481,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2430,(R (R Z6879 u44 44) u116 116),Z2430,Z2430⟩,⟨Z3355,(R (R Z7562 u44 44) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z557,(R Z4878 u76 76),Z557,Z557⟩,⟨Z1659,Z5833,Z1659,Z1659⟩,⟨Z2617,(R (R Z6999 u28 28) u116 116),Z2617,Z2617⟩,⟨Z3649,Z7777,Z3649,Z3649⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5199 u86 86) u90 90) u107 107),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1922 u102 102),(R Z6478 u44 44),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2830,(R Z7136 u28 28),Z2830,Z2830⟩,Z3830⟩⟩,⟨⟨⟨Z194,(R Z4249 u86 86),Z194,Z194⟩,⟨(R u30 Z1087 30),(R Z5380 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2213 u44 44),Z6799,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3046 121),(R Z7285 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4696,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,Z5504,Z1384,Z1384⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6897 u44 44),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3425,Z7612,Z3425,Z3425⟩⟩,⟨⟨Z647,(R Z4930 u86 86),Z647,Z647⟩,⟨Z1720,Z5868,Z1720,Z1720⟩,⟨(R Z2660 u116 116),(R Z7043 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3708,(R Z7815 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z823 1),(R Z5219 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1990 7),(R Z6674 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2859,Z7160,Z2859,Z2859⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,(R Z5285 u86 86),Z928,Z928⟩,⟨(R u38 (R u36 Z2042 36) 38),Z6743,(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7208,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4305 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5400 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2334,(R Z6842 u28 28),Z2334,Z2334⟩,⟨Z3211,(R Z7448 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z465,(R (R Z4780 u76 76) u86 86),Z465,Z465⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5781,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2515 57),Z6947,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3501,(R Z7723 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R Z704 u94 94),Z4960,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1814 u100 100),Z6070,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2738,Z7084,Z2738,Z2738⟩,⟨Z3760,(R Z7846 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),(R Z5302 u86 86),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2102 57),Z6761,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),Z7241,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4566,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1217 96),(R Z5416 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2402,Z6863,Z2402,Z2402⟩,⟨Z3321,(R (R Z7484 u44 44) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z514,(R Z4809 u76 76),Z514,Z514⟩,⟨(R u93 Z1592 93),(R Z5808 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6977,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3572,(R Z7754 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),Z5034,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6358,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R Z2769 u125 125),Z7121,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4213 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1048 u29 29),(R Z5322 u90 90),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨Z2175,(R Z6783 u28 28),Z2175,Z2175⟩,⟨Z3018,Z7271,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),Z4643,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨Z2441,Z6885,Z2441,Z2441⟩,⟨Z3378,(R Z7588 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z599,(R Z4891 u76 76),Z599,Z599⟩,⟨(R u65 Z1692 65),Z5848,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,Z7017,Z2625,Z2625⟩,⟨Z3656,Z7798,Z3656,Z3656⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z5203 u86 86) u90 90),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u38 Z1931 38),(R Z6542 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2839,Z7146,Z2839,Z2839⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1099 u54 54),(R (R Z5384 u90 90) u107 107),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6806,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u121 Z3059 121),(R Z7290 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4719,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,(R Z5753 u107 107),Z1392,Z1392⟩,⟨Z2484,Z6902,Z2484,Z2484⟩,⟨Z3439,(R Z7621 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z657,(R Z4934 u86 86),Z657,Z657⟩,⟨(R u38 Z1729 38),Z5954,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2664 u116 116),Z7048,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3715,Z7822,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z847 65),(R Z5269 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),Z6714,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2864,Z7164,Z2864,Z2864⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3911 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z5274 u86 86),Z859,Z859⟩,⟨(R u71 Z2013 71),Z6724,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2873,(R Z7172 u116 116),Z2873,Z2873⟩⟩,⟨⟨Z247,(R Z4288 u90 90),Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R Z5389 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,Z6813,Z2295,Z2295⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7357 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4745 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5761,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2493,Z6912,Z2493,Z2493⟩,⟨Z3449,(R Z7645 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4943 u90 90) u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5998,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2671,Z7061,Z2671,Z2671⟩,⟨Z3722,(R (R Z7828 u44 44) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4030 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R Z5290 u86 86),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6748,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2914,Z7215,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z318 71),(R Z4311 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5405 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2345 u125 125),(R Z6847 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7459 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4789 u76 76) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1577 u29 29) u32 32),Z5788,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u121 Z2538 121),(R Z6957 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3519,(R Z7742 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),Z5016,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1821 36),Z6126,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2748,Z7094,Z2748,Z2748⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4095,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1013 84),(R Z5307 u86 86),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2128 121),Z6767,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),(R Z7249 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4595 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5474 u107 107),Z1235,Z1235⟩,⟨Z2413,Z6868,Z2413,Z2413⟩,⟨Z3335,(R Z7510 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4866 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u96 Z1640 96),(R Z5815 u107 107),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2605,Z6987,Z2605,Z2605⟩,⟨Z3610,(R (R Z7763 u28 28) u44 44),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z751 71),Z5046,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1908,Z6406,Z1908,Z1908⟩,⟨(R u126 Z2809 126),(R Z7128 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4231 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u86 86),(R (R Z5373 u90 90) u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2187,(R Z6789 u44 44),Z2187,Z2187⟩,⟨(R u57 Z3029 57),(R Z7276 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4667,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),Z5497,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2451,Z6890,Z2451,Z2451⟩,⟨Z3388,(R (R Z7593 u28 28) u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u93 Z628 93),(R Z4899 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1701 65),Z5856,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,(R Z7029 u116 116),Z2634,Z2634⟩,⟨Z3671,(R Z7804 u44 44),Z3671,Z3671⟩⟩,⟨⟨Z799,(R Z5212 u86 86),Z799,Z799⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6610,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨Z2852,Z7153,Z2852,Z2852⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3976 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R (R Z5278 u86 86) u107 107),Z882,Z882⟩,⟨(R u71 Z2021 71),Z6732,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2877,Z7195,Z2877,Z2877⟩⟩,⟨⟨Z284,(R Z4295 u90 90),Z284,Z284⟩,⟨(R u7 Z1146 7),(R Z5393 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6819 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7413 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z440,(R Z4749 u76 76),Z440,Z440⟩,⟨(R u93 Z1490 93),Z5773,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2503 u128 128),Z6925,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3470,(R (R Z7695 u28 28) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z683,(R Z4947 u90 90),Z683,Z683⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6022 u116 116),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u36 Z2678 36),Z7074,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3738,Z7834,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4046 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z952 84),(R Z5294 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2081 u100 100),(R Z6754 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2928 u128 128),Z7222,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4347,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1198,(R Z5409 u90 90),Z1198,Z1198⟩,⟨(R u126 Z2380 126),(R Z6854 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3256,Z7468,Z3256,Z3256⟩⟩,⟨⟨Z493,(R (R Z4793 u76 76) u90 90),Z493,Z493⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5792 u107 107),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u121 Z2547 121),Z6964,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3533,(R (R Z7746 u28 28) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z722 7),Z5020,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1828 36),Z6202,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2755,(R Z7105 u116 116),Z2755,Z2755⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5311 u86 86),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6772,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2961 121),(R Z7254 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4607 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z5478 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2426,Z6875,Z2426,Z2426⟩,⟨Z3351,(R Z7524 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z547,(R (R Z4872 u76 76) u107 107),Z547,Z547⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5825,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2611,(R Z6994 u28 28),Z2611,Z2611⟩,⟨Z3644,(R (R Z7768 u28 28) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z769,Z5056,Z769,Z769⟩,⟨(R Z1919 u102 102),(R Z6442 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2827,(R (R Z7133 u28 28) u44 44),Z2827,Z2827⟩,Z3827⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4244 u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u30 Z1081 30),(R Z5377 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2209,Z6794,Z2209,Z2209⟩,⟨(R u57 Z3033 57),(R Z7281 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z386,Z4687,Z386,Z386⟩,⟨Z1375,Z5501,Z1375,Z1375⟩,⟨Z2463,Z6894,Z2463,Z2463⟩,⟨Z3417,Z7605,Z3417,Z3417⟩⟩,⟨⟨(R u93 Z635 93),(R Z4927 u86 86),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1712,Z5864,Z1712,Z1712⟩,⟨Z2656,(R Z7036 u116 116),Z2656,Z2656⟩,⟨Z3677,(R Z7812 u44 44),Z3677,Z3677⟩⟩,⟨⟨Z811,(R Z5216 u86 86),Z811,Z811⟩,⟨(R u7 Z1984 7),(R Z6638 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2856,Z7157,Z2856,Z2856⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4010 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z906 84),(R (R Z5282 u86 86) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z2035 36),Z6740,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2888,Z7203,Z2888,Z2888⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4300 u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u71 Z1161 71),(R Z5397 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2323,(R Z6837 u116 116),Z2323,Z2323⟩,⟨(R u126 Z3205 126),Z7437,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z459,(R (R Z4776 u76 76) u86 86),Z459,Z459⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5778,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2507,Z6940,Z2507,Z2507⟩,⟨Z3489,(R Z7714 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R Z701 u94 94),(R Z4951 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1773 36),Z6054,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2719,(R Z7080 u116 116),Z2719,Z2719⟩,⟨Z3757,(R Z7843 u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4059 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),(R Z5298 u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2089 57),Z6758,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),Z7227,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4356,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5413 u90 90),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u126 Z2393 126),Z6860,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7472 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z500,(R (R Z4797 u76 76) u90 90),Z500,Z500⟩,⟨(R u96 Z1586 96),(R Z5804 u107 107),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2560,Z6971,Z2560,Z2560⟩,⟨Z3548,(R Z7751 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z736 71),(R Z5027 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1837 36),Z6318,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2764,Z7113,Z2764,Z2764⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4192 u86 86) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u29 29),(R Z5319 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2166,Z6776,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7267,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4616 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1296,Z5482,Z1296,Z1296⟩,⟨Z2431,(R Z6881 u116 116),Z2431,Z2431⟩,⟨Z3357,(R Z7564 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4882 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u1 Z1663 1),Z5835,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,Z7009,Z2619,Z2619⟩,⟨Z3651,(R Z7780 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z780,(R (R Z5200 u86 86) u90 90),Z780,Z780⟩,⟨Z1923,Z6502,Z1923,Z1923⟩,⟨Z2833,Z7139,Z2833,Z2833⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4251 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5381 u90 90),Z1088,Z1088⟩,⟨(R Z2214 u44 44),(R Z6802 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u121 Z3048 121),Z7286,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4704,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,Z5505,Z1388,Z1388⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6898,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3427,Z7613,Z3427,Z3427⟩⟩,⟨⟨Z652,(R Z4931 u86 86),Z652,Z652⟩,⟨(R u38 (R u36 Z1723 36) 38),Z5869,(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R Z2661 u116 116),Z7045,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3710,(R Z7817 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z840 65),(R Z5220 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1992 7),(R Z6682 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2860,(R Z7161 u116 116),Z2860,Z2860⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4019 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,(R Z5286 u86 86),Z932,Z932⟩,⟨(R u38 Z2044 38),(R Z6744 u44 44),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7210,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4306 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5401 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2336,(R Z6843 u28 28),Z2336,Z2336⟩,⟨Z3230,(R (R Z7449 u28 28) u44 44),Z3230,Z3230⟩⟩,⟨⟨Z473,(R (R Z4781 u76 76) u86 86),Z473,Z473⟩,⟨Z1553,Z5783,Z1553,Z1553⟩,⟨(R u57 Z2516 57),Z6948,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3503,(R (R Z7728 u44 44) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z705,Z4961,Z705,Z705⟩,⟨(R (R Z1815 u100 100) u107 107),Z6074,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7088,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3761,Z7847,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4083,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),(R Z5303 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2115 121),(R Z6762 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7243,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4567,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5417 u90 90),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2404,Z6864,Z2404,Z2404⟩,⟨Z3323,(R Z7486 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z515,(R Z4862 u76 76),Z515,Z515⟩,⟨(R u93 Z1594 93),(R Z5809 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6978 u44 44),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3575,(R (R Z7755 u28 28) u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z745 71),Z5036,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u36 Z1844 36) u44 44),Z6370,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R Z2770 u125 125),Z7123,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4215 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5323 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2177,Z6785,Z2177,Z2177⟩,⟨(R u57 Z3019 57),Z7272,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4644,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1352,Z5491,Z1352,Z1352⟩,⟨Z2443,Z6886,Z2443,Z2443⟩,⟨Z3382,(R Z7589 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z620 u29 29),(R Z4892 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1694 65),Z5850,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,(R Z7020 u116 116),Z2626,Z2626⟩,⟨Z3658,(R Z7799 u44 44),Z3658,Z3658⟩⟩,⟨⟨(R u96 Z787 96),(R (R Z5204 u86 86) u90 90),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u38 Z1937 38),(R Z6550 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2840,Z7147,Z2840,Z2840⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R Z5385 u90 90) u107 107),Z1129,Z1129⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6808 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3069 u107 107),(R Z7292 u116 116),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4734 u76 76) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R Z5754 u107 107),Z1393,Z1393⟩,⟨Z2485,Z6903,Z2485,Z2485⟩,⟨Z3443,Z7622,Z3443,Z3443⟩⟩,⟨⟨Z663,(R Z4935 u86 86),Z663,Z663⟩,⟨Z1732,Z5958,Z1732,Z1732⟩,⟨Z2665,(R Z7049 u44 44),Z2665,Z2665⟩,⟨Z3716,(R Z7823 u44 44),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z849 65),(R Z5270 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1997 7),Z6717,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2865,(R Z7165 u116 116),Z2865,Z2865⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3939 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z5275 u86 86),Z864,Z864⟩,⟨(R u71 Z2016 71),Z6725,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2874,(R Z7184 u44 44),Z2874,Z2874⟩⟩,⟨⟨(R u38 Z263 38),(R Z4291 u90 90),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u7 Z1141 7),(R Z5390 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2306,(R Z6816 u116 116),Z2306,Z2306⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7378,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4746 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1484 93),Z5766,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2495,(R Z6913 u44 44),Z2495,Z2495⟩,⟨Z3455,(R (R Z7650 u28 28) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z679,(R Z4944 u90 90),Z679,Z679⟩,⟨(R (R Z1761 u100 100) u102 102),Z6002,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u36 Z2672 36),Z7063,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3733,(R Z7830 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4038 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z5291 u86 86),Z943,Z943⟩,⟨(R (R Z2078 u100 100) u102 102),Z6751,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2920,Z7216,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z319 71),(R Z4335 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1177,(R Z5406 u90 90),Z1177,Z1177⟩,⟨(R Z2346 u125 125),Z6848,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7461,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1578 u32 32),(R Z5789 u107 107),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2541 121),Z6959,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,(R Z7743 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),Z5017,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1822 36),Z6138,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2749,Z7096,Z2749,Z2749⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5308 u86 86),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2136,Z6768,Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R Z7250 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4598 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R Z5475 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2415,Z6871,Z2415,Z2415⟩,⟨Z3337,(R Z7518 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4867 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u96 Z1649 96),(R Z5816 u107 107),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2607 u116 116),(R Z6988 u44 44),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3611,(R (R (R Z7764 u28 28) u44 44) u116 116),Z3611,Z3611⟩⟩,⟨⟨Z758,Z5048,Z758,Z758⟩,⟨Z1909,(R Z6410 u28 28),Z1909,Z1909⟩,⟨(R (R Z2821 u86 86) u102 102),(R Z7129 u28 28),(R (R Z2821 u86 86) u102 102),(R (R Z2821 u86 86) u102 102)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4235 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5374 u90 90),Z1077,Z1077⟩,⟨Z2188,Z6790,Z2188,Z2188⟩,⟨(R u57 Z3030 57),Z7277,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4671,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,Z5498,Z1370,Z1370⟩,⟨(R Z2452 u107 107),(R Z6891 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3390,(R Z7594 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z629,(R Z4901 u76 76),Z629,Z629⟩,⟨(R u65 Z1703 65),Z5857,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z7030,Z2635,Z2635⟩,⟨Z3672,(R Z7808 u44 44),Z3672,Z3672⟩⟩,⟨⟨(R u96 Z800 96),(R (R Z5213 u86 86) u107 107),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R Z6614 u44 44),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨Z2853,(R Z7154 u44 44),Z2853,Z2853⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3985 u76 76) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,(R (R Z5279 u86 86) u107 107),Z884,Z884⟩,⟨(R u71 Z2022 71),Z6735,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2878,Z7197,Z2878,Z2878⟩⟩,⟨⟨(R Z294 u86 86),(R Z4297 u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u7 Z1148 7),(R Z5394 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6822,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3120 u128 128),Z7416,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z452,(R Z4750 u76 76),Z452,Z452⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5774,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2504 u128 128),Z6926,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3471,Z7698,Z3471,Z3471⟩⟩,⟨⟨Z689,(R Z4948 u90 90),Z689,Z689⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u36 Z2680 36),Z7075,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3739,(R Z7837 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4055 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R Z5295 u86 86),Z958,Z958⟩,⟨(R (R Z2082 u100 100) u102 102),Z6755,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7223 u44 44),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4353,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5410 u90 90),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u126 Z2384 126),Z6856,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3257,Z7469,Z3257,Z3257⟩⟩,⟨⟨Z496,(R (R Z4794 u76 76) u90 90),Z496,Z496⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5793 u107 107),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u121 Z2548 121),Z6965,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,(R Z7747 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R Z5022 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1830 36),(R Z6226 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2757,Z7106,Z2757,Z2757⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4119,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5312 u86 86),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6773,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4610 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5479 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2427,(R Z6876 u116 116),Z2427,Z2427⟩,⟨Z3352,(R (R Z7529 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z548,(R (R Z4875 u76 76) u107 107),Z548,Z548⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5826,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2612 u116 116),(R Z6995 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3645,Z7769,Z3645,Z3645⟩⟩,⟨⟨Z771,(R (R Z5193 u86 86) u90 90),Z771,Z771⟩,⟨(R Z1920 u102 102),Z6446,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2828,(R Z7134 u28 28),Z2828,Z2828⟩,Z3828⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4247 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1082,(R Z5378 u90 90),Z1082,Z1082⟩,⟨(R Z2210 u44 44),Z6795,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3034 57),(R Z7283 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,Z4688,Z387,Z387⟩,⟨Z1377,Z5502,Z1377,Z1377⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6895,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3422,(R Z7608 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4928 u86 86) u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u38 (R u36 Z1713 36) 38),Z5865,(R u38 (R u36 Z1713 36) 38),(R u38 (R u36 Z1713 36) 38)⟩,⟨Z2657,Z7039,Z2657,Z2657⟩,⟨Z3679,(R (R Z7813 u44 44) u116 116),Z3679,Z3679⟩⟩,⟨⟨(R u1 Z814 1),(R Z5217 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1986 7),(R Z6646 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2857,Z7158,Z2857,Z2857⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4012 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5283 u86 86) u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u36 Z2036 36),Z6741,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2897,Z7204,Z2897,Z2897⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4303 u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u71 Z1163 71),(R Z5398 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2325,(R Z6840 u28 28),Z2325,Z2325⟩,⟨(R u126 Z3207 126),(R Z7445 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z461,(R (R Z4777 u76 76) u86 86),Z461,Z461⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5779,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2509 57),Z6943,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,(R Z7716 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z702 u94 94),Z4956,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1791,Z6058,Z1791,Z1791⟩,⟨Z2731,Z7082,Z2731,Z2731⟩,⟨Z3758,(R (R Z7844 u44 44) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4060 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R Z5299 u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2095 57),Z6759,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),Z7230,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4555 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5414 u90 90),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R Z2396 u102 102),(R Z6861 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7477 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z503,(R (R Z4798 u76 76) u90 90),Z503,Z503⟩,⟨(R u96 Z1588 96),(R Z5805 u107 107),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2576,Z6975,Z2576,Z2576⟩,⟨Z3550,(R (R Z7752 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z739 71),(R Z5028 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z6342 u116 116),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R Z2766 u125 125),(R Z7114 u44 44),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3800⟩⟩,⟨⟨⟨Z88,(R Z4195 u86 86),Z88,Z88⟩,⟨Z1046,(R Z5320 u90 90),Z1046,Z1046⟩,⟨Z2171,Z6778,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7268 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4623,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u30 Z1305 30),Z5483,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2435,(R Z6883 u116 116),Z2435,Z2435⟩,⟨Z3373,(R Z7568 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4886 u76 76),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u1 Z1672 1),Z5837,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R Z7012 u44 44),Z2620,Z2620⟩,⟨Z3652,(R Z7789 u116 116),Z3652,Z3652⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z5201 u86 86) u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u38 Z1925 38),(R Z6526 u116 116),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2834,(R Z7141 u44 44),Z2834,Z2834⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4255 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1090 30),(R (R Z5382 u90 90) u107 107),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2280,Z6803,Z2280,Z2280⟩,⟨(R u121 Z3055 121),(R Z7287 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4715,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1389,Z5506,Z1389,Z1389⟩,⟨Z2481,(R Z6899 u116 116),Z2481,Z2481⟩,⟨Z3428,(R Z7614 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z653,(R Z4932 u86 86),Z653,Z653⟩,⟨(R u38 (R u36 Z1724 36) 38),Z5871,(R u38 (R u36 Z1724 36) 38),(R u38 (R u36 Z1724 36) 38)⟩,⟨(R Z2662 u116 116),Z7046,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3712,(R Z7819 u44 44),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z843 65),(R Z5221 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),(R (R Z6694 u44 44) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2862,Z7162,Z2862,Z2862⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4022 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z5287 u86 86),Z935,Z935⟩,⟨(R u36 Z2047 36),Z6745,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7211 u44 44),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4307 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z5402 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2339,(R (R Z6844 u28 28) u44 44),Z2339,Z2339⟩,⟨Z3231,(R Z7450 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z484,(R (R Z4782 u76 76) u86 86),Z484,Z484⟩,⟨Z1571,Z5784,Z1571,Z1571⟩,⟨(R u57 Z2518 57),Z6953,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,(R Z7729 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z707 7),Z4962,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6082,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7089,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3762,(R Z7848 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4084,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1007 84),(R Z5304 u86 86),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2117 121),Z6763,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),(R Z7244 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4583,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5469,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2407,(R Z6865 u44 44),Z2407,Z2407⟩,⟨Z3325,(R Z7488 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z519,(R Z4863 u76 76),Z519,Z519⟩,⟨(R u93 Z1595 93),(R Z5811 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6980 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3579,(R (R Z7759 u28 28) u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z746 71),Z5037,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,Z6382,Z1871,Z1871⟩,⟨(R Z2771 u125 125),(R Z7124 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4221 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5324 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2180,Z6786,Z2180,Z2180⟩,⟨(R u57 Z3020 57),Z7273,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4654,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨(R Z2448 u107 107),Z6887,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3384,(R Z7590 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z621,(R Z4893 u76 76),Z621,Z621⟩,⟨(R u65 Z1695 65),Z5852,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z7021,Z2629,Z2629⟩,⟨Z3663,Z7800,Z3663,Z3663⟩⟩,⟨⟨Z788,(R (R Z5205 u86 86) u90 90),Z788,Z788⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R Z6554 u28 28) u44 44),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨Z2848,(R Z7148 u44 44),Z2848,Z2848⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4279 u90 90) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5386 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6810,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3071,Z7300,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4735 u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5758 u107 107),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2487,Z6905,Z2487,Z2487⟩,⟨Z3445,(R Z7639 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u30 Z664 30),(R Z4936 u86 86),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1746,Z5962,Z1746,Z1746⟩,⟨Z2667,Z7050,Z2667,Z2667⟩,⟨Z3718,Z7824,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z851 65),(R Z5271 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2007 71),Z6719,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2866,Z7166,Z2866,Z2866⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32373 ok32373)
