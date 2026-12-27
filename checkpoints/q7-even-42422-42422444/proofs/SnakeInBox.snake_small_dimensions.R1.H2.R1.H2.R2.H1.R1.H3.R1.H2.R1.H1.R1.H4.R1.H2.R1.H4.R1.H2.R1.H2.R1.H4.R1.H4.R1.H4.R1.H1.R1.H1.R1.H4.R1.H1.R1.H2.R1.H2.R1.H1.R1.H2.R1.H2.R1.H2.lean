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
private def s21687 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117015860944044056) (lf 155653) (lf 155653)) (node (lf 7449468971) (lf 1103489669972656136) (lf 7449468971) (lf 7449468971)) (node (lf 1585320401457250336) (lf 7674737338654227218470) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375433)) (node (node (lf 81605370723245044590002182) (lf 8634112140179386712092) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 5033746499) (lf 972865489569316872) (lf 5033746499) (lf 5033746499)) (lf 8121032805) (lf 3506553)) (node (node (lf 86871553228934) (lf 1035927976699150390) (lf 86871553228934) (lf 86871553228934)) (node (lf 182523896823820) (lf 936825695286984716) (lf 182523896823820) (lf 182523896823820)) (lf 132507124990160) (lf 123151745187851)) (node (node (lf 53328528744465) (lf 1053967664244621398) (lf 53328528744465) (lf 53328528744465)) (node (lf 9003002018649834291348) (lf 7674584207470803320854) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140203773386943) (lf 1080989262411497483))) (node (node (node (lf 1597603) (lf 1035913683047710748) (lf 1597603) (lf 1597603)) (node (lf 1466515) (lf 134703463465030) (lf 1466515) (lf 1466515)) (node (lf 1859683) (lf 118760543928368) (lf 1859683) (lf 1859683)) (lf 3408215)) (node (node (lf 2214731789) (lf 116554004594740) (lf 2214731789) (lf 2214731789)) (node (lf 6778691653) (lf 972881982243979272) (lf 6778691653) (lf 6778691653)) (lf 1071986469458493610) (lf 85763786211335)) (node (node (lf 120407060603027) (lf 8634103147273783115830) (lf 120407060603027) (lf 120407060603027)) (node (lf 13893198023) (lf 720657311219318804) (lf 13893198023) (lf 13893198023)) (lf 2023651) (lf 1008906378532012043)) (node (node (lf 2886000675) (lf 8634103167064992415834) (lf 2886000675) (lf 2886000675)) (node (lf 1558297154224275482) (lf 999900282413105174) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293449) (lf 1144046256076603504))) (node (node (node (lf 11074183301) (lf 8043735265026314502172) (lf 11074183301) (lf 11074183301)) (node (lf 1515703) (lf 7231790284410349322248) (lf 1515703) (lf 1515703)) (node (lf 1603338648727339076) (lf 7674737355146901635140) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3375461)) (node (node (lf 1812127763) (lf 1008926169741606964) (lf 1812127763) (lf 1812127763)) (node (lf 7047012421) (lf 999917873659625480) (lf 7047012421) (lf 7047012421)) (lf 69826572574767) (lf 136347495104519)) (node (node (lf 121506840682651) (lf 8265123246295321624660) (lf 121506840682651) (lf 121506840682651)) (node (lf 131956429430990) (lf 972881983049285652) (lf 131956429430990) (lf 131956429430990)) (lf 8523800663) (lf 1117009263874179083)) (node (node (lf 15503646887) (lf 9371972933313251541088) (lf 15503646887) (lf 15503646887)) (node (lf 14832853149) (lf 999917874599149590) (lf 14832853149) (lf 14832853149)) (lf 3195163) (lf 125351036878872))) (node (node (node (lf 1138699) (lf 8486484144393913319452) (lf 1138699) (lf 1138699)) (node (lf 1432213954964602910) (lf 8781325793804024987656) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 108203214782563297027211302) (lf 936857581124190278) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375473)) (node (node (lf 117108525670547) (lf 1144039658134208564) (lf 117108525670547) (lf 117108525670547)) (node (lf 120410416439491) (lf 7305631306099873546252) (lf 120410416439491) (lf 120410416439491)) (lf 140203773452495) (lf 1026906483658555399)) (node (node (lf 4228112407) (lf 9150621005030519259220) (lf 4228112407) (lf 4228112407)) (node (lf 14698569875) (lf 8191291198819703324692) (lf 14698569875) (lf 14698569875)) (lf 136905708437688) (lf 1053962166686400523)) (node (node (lf 15771984035) (lf 9150666049822886068324) (lf 15771984035) (lf 15771984035)) (node (lf 123710025195679) (lf 7674737335355692335136) (lf 123710025195679) (lf 123710025195679)) (lf 3309873) (lf 123151745466392)))) (node (node (node (node (lf 1106053) (lf 1117018059967332376) (lf 1106053) (lf 1106053)) (node (lf 12819226795) (lf 1103466580496564236) (lf 12819226795) (lf 12819226795)) (node (lf 123710025179345) (lf 891806189405732906) (lf 123710025179345) (lf 123710025179345)) (lf 3375437)) (node (node (lf 1433745) (lf 9150638988642703196188) (lf 1433745) (lf 1433745)) (node (lf 15235326147) (lf 6272640657369000624136) (lf 15235326147) (lf 15235326147)) (lf 61030076604459) (lf 3416479)) (node (node (lf 18143619768341) (lf 8265123229802647207990) (lf 18143619768341) (lf 18143619768341)) (node (lf 6376005711) (lf 7674521155976508391444) (lf 6376005711) (lf 6376005711)) (lf 16175169744) (lf 126450682724359)) (node (node (lf 10625756950164884619280) (lf 1080990361923141718) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12618104422856248672278) (lf 7305658333195195957270) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140203706269886) (lf 1053968763756265483))) (node (node (node (lf 1409359877) (lf 1144000075715215388) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 1103490773510832196) (lf 1499191) (lf 1499191)) (node (lf 6778806307) (lf 936857586492899398) (lf 6778806307) (lf 6778806307)) (lf 3391835)) (node (node (lf 5435957257) (lf 1035944469373550644) (lf 5435957257) (lf 5435957257)) (node (lf 116561454579844) (lf 972885280778911752) (lf 116561454579844) (lf 116561454579844)) (lf 15906726117) (lf 116557292929048)) (node (node (lf 14698111123) (lf 8855473083357955145782) (lf 14698111123) (lf 14698111123)) (node (lf 16040714439) (lf 8781397857995132813332) (lf 16040714439) (lf 16040714439)) (lf 1859763) (lf 1053942375476805643)) (node (node (lf 8338730055520019054755) (lf 8855473103149164445786) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 122610379350219) (lf 972885281718435862) (lf 122610379350219) (lf 122610379350219)) (lf 3162383) (lf 85767678558232))) (node (node (node (lf 73735) (lf 8855392004271011168284) (lf 73735) (lf 73735)) (node (lf 12819259563) (lf 972858892499451912) (lf 12819259563) (lf 12819259563)) (node (lf 130307497435301) (lf 909834883848290372) (lf 130307497435301) (lf 130307497435301)) (lf 3506533)) (node (node (lf 10403111059) (lf 1117012562409111604) (lf 10403111059) (lf 10403111059)) (node (lf 7047012361) (lf 7231790286609372577804) (lf 7047012361) (lf 7047012361)) (lf 132507192090831) (lf 139647037456408)) (node (node (lf 121506572181645) (lf 9371927890719907987540) (lf 121506572181645) (lf 121506572181645)) (node (lf 1080987069898670224) (lf 972885281584218132) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 7986667575) (lf 123154362794070)) (node (node (lf 12416508041) (lf 9371981940512506298464) (lf 12416508041) (lf 12416508041)) (node (lf 1826911) (lf 7674611231267590848538) (lf 1826911) (lf 1826911)) (lf 3244321) (lf 136347495333912))) (node (node (node (lf 614411) (lf 9371927859933582409756) (lf 614411) (lf 614411)) (node (lf 1564831) (lf 828747002958528520) (lf 1564831) (lf 1564831)) (node (lf 1108016365720846502) (lf 1071965570348154950) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3482023)) (node (node (lf 116558702747794) (lf 1144040757645852724) (lf 116558702747794) (lf 116558702747794)) (node (lf 981897982089117834) (lf 7674593209172499939340) (lf 981897982089117834) (lf 981897982089117834)) (lf 8855513644349823500462) (lf 1116978477548142603)) (node (node (lf 10805829783) (lf 9150666041026793046100) (lf 10805829783) (lf 10805829783)) (node (lf 186922681647124) (lf 118757188763668) (lf 186922681647124) (lf 186922681647124)) (lf 2007261) (lf 1035951066443415563)) (node (node (lf 15906201765) (lf 9150639029324633423974) (lf 15906201765) (lf 15906201765)) (node (lf 140202699612319) (lf 8781587015776552484896) (lf 140202699612319) (lf 140202699612319)) (lf 3506485) (lf 139646433148952)))) (node (node (node (node (lf 1597573) (lf 1144040757645852696) (lf 1597573) (lf 1597573)) (node (lf 16040583343) (lf 1103490770423824406) (lf 16040583343) (lf 16040583343)) (node (lf 123709890961569) (lf 891806191687614506) (lf 123709890961569) (lf 123709890961569)) (lf 3490125)) (node (node (lf 1695883) (lf 9372062967922403770396) (lf 1695883) (lf 1695883)) (node (lf 15235375299) (lf 7453232278088559411208) (lf 15235375299) (lf 15235375299)) (lf 1630361895557480490) (lf 3441023)) (node (node (lf 1261025489527685140) (lf 8855419040162426601526) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7449731147) (lf 8781325800401094754324) (lf 7449731147) (lf 7449731147)) (lf 811091) (lf 128649974415371)) (node (node (lf 15100813471) (lf 1144042956669141078) (lf 15100813471) (lf 15100813471)) (node (lf 15034163412) (lf 101165136478230) (lf 15034163412) (lf 15034163412)) (lf 3449251) (lf 1117019159478976523))) (node (node (node (lf 4630683653) (lf 8264961085922410414108) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578646) (lf 134703462809670) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789635) (lf 1071965575314260038) (lf 15369789635) (lf 15369789635)) (lf 3162463)) (node (node (lf 9731940489) (lf 1144030862041055284) (lf 9731940489) (lf 9731940489)) (node (lf 125358554259588) (lf 7674737322161552801800) (lf 125358554259588) (lf 125358554259588)) (lf 1941733) (lf 119852807421963)) (node (node (lf 15944730714125) (lf 9150639002936354357302) (lf 15944730714125) (lf 15944730714125)) (node (lf 7583965263) (lf 118757188304916) (lf 7583965263) (lf 7583965263)) (lf 2007269) (lf 116554004594699)) (node (node (lf 15369281699) (lf 9371999951612480929882) (lf 15369281699) (lf 15369281699)) (node (lf 120410684874907) (lf 8191246163922941165590) (lf 120410684874907) (lf 120410684874907)) (lf 3293455) (lf 1080949679992307736))) (node (node (node (lf 1122439) (lf 1008892084881113116) (lf 1122439) (lf 1122439)) (node (lf 12752142490) (lf 6272568599774962565128) (lf 12752142490) (lf 12752142490)) (node (lf 9003074083391570215076) (lf 999917877686157380) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457383)) (node (node (lf 7748434236364146507923) (lf 1053965465221333044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7047094281) (lf 666609717644263436) (lf 7047094281) (lf 7047094281)) (lf 132507192058031) (lf 954848891969896476)) (node (node (lf 990878240020267148) (lf 9371954912317672259668) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6107603027) (lf 972886381095862292) (lf 6107603027) (lf 6107603027)) (lf 17114783975) (lf 128649974693899)) (node (node (lf 12349390984) (lf 9150666047623862812768) (lf 12349390984) (lf 12349390984)) (node (lf 69825498701903) (lf 891800691847594016) (lf 69825498701903) (lf 69825498701903)) (lf 3227943) (lf 1116992771199516696))) (node (node (node (lf 1663115) (lf 8855446047466539712540) (lf 1663115) (lf 1663115)) (node (lf 17114325151) (lf 7453178234893030866952) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243941) (lf 8781650092559614853200) (lf 62129454243941) (lf 62129454243941)) (lf 3506547)) (node (node (lf 47830433718291) (lf 1117024657037197364) (lf 47830433718291) (lf 47830433718291)) (node (lf 5436432453) (lf 936825693676109836) (lf 5436432453) (lf 5436432453)) (lf 1974385) (lf 100059182432267)) (node (node (lf 12819095707) (lf 1026940568519524438) (lf 12819095707) (lf 12819095707)) (node (lf 119311307530389) (lf 972862191973908502) (lf 119311307530389) (lf 119311307530389)) (lf 69826975096895) (lf 1080987065200279648)) (node (node (lf 15839084708) (lf 9372063008604333998182) (lf 15839084708) (lf 15839084708)) (node (lf 9371954918371161129118) (lf 882806693175001126) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424567) (lf 1053962166686400536)))) (node (node (node (node (lf 1335435) (lf 1144050653250650136) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 1103492969715548186) (lf 1466419) (lf 1466419)) (node (lf 1013431976714764448) (lf 891817184522125360) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3473749)) (node (node (lf 1695903) (lf 1026920777309929524) (lf 1695903) (lf 1695903)) (node (lf 696389) (lf 118756382998536) (lf 696389) (lf 696389)) (lf 130307900137643) (lf 116557561364487)) (node (node (lf 10404368998033204142090) (lf 8634085132875273601078) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 14027448523) (lf 7231844334202947633172) (lf 14027448523) (lf 14027448523)) (lf 2023669) (lf 136348770959412)) (node (node (lf 15100813457) (lf 8855446081551400173658) (lf 15100813457) (lf 15100813457)) (node (lf 136354476007636) (lf 82470351798294) (lf 136354476007636) (lf 136354476007636)) (lf 3178761) (lf 1117021358502264843))) (node (node (node (lf 13221568645) (lf 8855256896282189807644) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091735) (lf 7305541231908302716936) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007331) (lf 130854232637544) (lf 15504007331) (lf 15504007331)) (lf 3440993)) (node (node (lf 14026940553) (lf 126450683002932) (lf 14026940553) (lf 14026940553)) (node (lf 126457193447558) (lf 7674755336560062316552) (lf 126457193447558) (lf 126457193447558)) (lf 62129856929871) (lf 125353386082328)) (node (node (lf 1946329101) (lf 9372062982216054931510) (lf 1946329101) (lf 1946329101)) (node (lf 7583965201) (lf 891813891221798932) (lf 7583965201) (lf 7583965201)) (lf 8121147495) (lf 1026937269984591883)) (node (node (lf 1368103) (lf 8486529217773582450784) (lf 1368103) (lf 1368103)) (node (lf 990912328639266970) (lf 972888580253368342) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227927) (lf 116553870114840))) (node (node (node (lf 1677795333) (lf 1080949679992782876) (lf 1677795333) (lf 1677795333)) (node (lf 1564735) (lf 7674521149379438624776) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 972888583474593862) (lf 57731273252903) (lf 57731273252903)) (lf 3457387)) (node (node (lf 46732801155093) (lf 1035953265466703924) (lf 46732801155093) (lf 46732801155093)) (node (lf 1663051) (lf 675616916899020812) (lf 1663051) (lf 1663051)) (lf 131407411994831) (lf 981870486713761803)) (node (node (lf 4228128799) (lf 9150611997831264501844) (lf 4228128799) (lf 4228128799)) (node (lf 14698586323) (lf 7674755343157132083220) (lf 14698586323) (lf 14698586323)) (lf 206716307161192) (lf 1026940568519524359)) (node (node (lf 1342130966160039946) (lf 9150621013826612281444) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 105784551419033653416149022) (lf 1071944679626768416) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244331) (lf 1080980466318344216))) (node (node (node (lf 10537279629) (lf 8634103132980131954716) (lf 10537279629) (lf 10537279629)) (node (lf 1556664) (lf 8781343808202534502408) (lf 1556664) (lf 1556664)) (lf 7584161895) (lf 3408249)) (node (node (lf 84022336846697872777953286) (lf 8634031089679745056822) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 182524299526212) (lf 972885281047347212) (lf 182524299526212) (lf 182524299526212)) (lf 62129454063665) (lf 5771788299)) (node (node (lf 14966841503) (lf 1035951066443415638) (lf 14966841503) (lf 14966841503)) (node (lf 121510330671253) (lf 972865490508840982) (lf 121510330671253) (lf 121510330671253)) (lf 1720444884563509310) (lf 1144037459983581280)) (node (node (lf 3288719399) (lf 9372063014101892137072) (lf 3288719399) (lf 3288719399)) (node (lf 53332689952801) (lf 101166210678822) (lf 53332689952801) (lf 53332689952801)) (lf 3309887) (lf 1026943867054456856))))) (node (node (node (node (node (lf 286725) (lf 1144037459110920216) (lf 286725) (lf 286725)) (node (lf 4228243495) (lf 1103490769484300296) (lf 4228243495) (lf 4228243495)) (node (lf 193520556703776) (lf 972886382303821862) (lf 193520556703776) (lf 193520556703776)) (lf 3457353)) (node (node (lf 1187979) (lf 8855473069064303984668) (lf 1187979) (lf 1187979)) (node (lf 13356277955) (lf 8191075019440519381000) (lf 13356277955) (lf 13356277955)) (lf 8121098345) (lf 3539321)) (node (node (lf 100065692762246) (lf 1080963973643943990) (lf 100065692762246) (lf 100065692762246)) (node (lf 182524299477004) (lf 8781587004781436207116) (lf 182524299477004) (lf 182524299477004)) (lf 16175186156) (lf 123154631229492)) (node (node (lf 10625473221738958618640) (lf 1080989262411497558) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 52232641372183) (lf 972867689532129302) (lf 52232641372183) (lf 52232641372183)) (lf 140204243271902) (lf 1080989264223535204))) (node (node (node (lf 7158066364012550996100) (lf 1053928081825628188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557187621) (lf 134704134553680) (lf 3557187621) (lf 3557187621)) (node (lf 6913040483) (lf 108858631045168) (lf 6913040483) (lf 6913040483)) (lf 3424599)) (node (node (lf 3288473613) (lf 981901273039798324) (lf 3288473613) (lf 3288473613)) (node (lf 125908377182403) (lf 7305793433487435923464) (lf 125908377182403) (lf 125908377182403)) (lf 1062978719843958954) (lf 85770966892568)) (node (node (lf 14698127515) (lf 8855464076158700388406) (lf 14698127515) (lf 14698127515)) (node (lf 14966972619) (lf 738671705970737172) (lf 14966972619) (lf 14966972619)) (lf 2023635) (lf 1026920777309929483)) (node (node (lf 11208532131) (lf 8855464095949909688410) (lf 11208532131) (lf 11208532131)) (node (lf 1558297154224209946) (lf 1071957876451164182) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178765) (lf 1144050653250650123))) (node (node (node (lf 13221666949) (lf 8412670146501176623132) (lf 13221666949) (lf 13221666949)) (node (lf 16711622839) (lf 7305577260705321746440) (lf 16711622839) (lf 16711622839)) (node (lf 1603338648727339044) (lf 972886384317087812) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391845)) (node (node (lf 10134659219) (lf 1026940568519524404) (lf 10134659219) (lf 10134659219)) (node (lf 4765294601) (lf 118756383457288) (lf 4765294601) (lf 4765294601)) (lf 69826438324327) (lf 136348502523928)) (node (node (lf 86322065875085) (lf 8412697198885266473044) (lf 86322065875085) (lf 86322065875085)) (node (lf 123159329751184) (lf 7305793440084505690132) (lf 123159329751184) (lf 123159329751184)) (lf 8523800631) (lf 1144030862041055239)) (node (node (lf 8486322024707295297670) (lf 8634112177562782056544) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101305045) (lf 118757322981398) (lf 15101305045) (lf 15101305045)) (lf 3391773) (lf 126450682724376))) (node (node (node (lf 106507) (lf 8634058096983858167836) (lf 106507) (lf 106507)) (node (lf 11732696719070564040734) (lf 6125012661583527231496) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 131407143526599) (lf 999917877820375110) (lf 131407143526599) (lf 131407143526599)) (lf 3408241)) (node (node (lf 117108525670533) (lf 1053968763756265524) (lf 117108525670533) (lf 117108525670533)) (node (lf 129206509461699) (lf 7674584201973245181964) (lf 129206509461699) (lf 129206509461699)) (lf 140203773452463) (lf 1026906483658555403)) (node (node (lf 6375596055) (lf 8855491114249139077204) (lf 6375596055) (lf 6375596055)) (node (lf 1744981) (lf 936830093333495828) (lf 1744981) (lf 1744981)) (lf 1121531563521802424) (lf 1117012562409111563)) (node (node (lf 1925291) (lf 9372026978707803340900) (lf 1925291) (lf 1925291)) (node (lf 140202833862863) (lf 8191246169420499304480) (lf 140202833862863) (lf 140202833862863)) (lf 3375413) (lf 126450683002904)))) (node (node (node (node (lf 1138821) (lf 1144039658134208536) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 1103490769752735756) (lf 16040452267) (lf 16040452267)) (node (lf 123710025179297) (lf 891813892698193962) (lf 123710025179297) (lf 123710025179297)) (lf 3391821)) (node (node (lf 1695889) (lf 9371999917527620468764) (lf 1695889) (lf 1695889)) (node (lf 13624729795) (lf 828753600028393480) (lf 13624729795) (lf 13624729795)) (lf 1630363545429098570) (lf 3359103)) (node (node (lf 13745439023113) (lf 8412697182392592056374) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449747535) (lf 972859992816402452) (lf 7449747535) (lf 7449747535)) (lf 974947) (lf 126450682724363)) (node (node (lf 10625756950164750401552) (lf 1117019159478976598) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12618104419007622332438) (lf 747680008495218710) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195139) (lf 1053968765970890854))) (node (node (node (lf 4630585349) (lf 7822239228152575868956) (lf 4630585349) (lf 4630585349)) (node (lf 34638307581975) (lf 134704671522884) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181492323) (lf 118760544862278) (lf 7181492323) (lf 7181492323)) (lf 3440987)) (node (node (lf 3288604689) (lf 1053958868151468084) (lf 3288604689) (lf 3288604689)) (node (lf 125357547602052) (lf 8191237149027105013768) (lf 125357547602052) (lf 125357547602052)) (lf 1941739) (lf 116553869885451)) (node (node (lf 8043492070650799079562) (lf 9150620988537844842550) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16040845519) (lf 101165002260500) (lf 16040845519) (lf 16040845519)) (lf 1728691) (lf 1116992771199516683)) (node (node (lf 1351717) (lf 9150621008329054142554) (lf 1351717) (lf 1351717)) (node (lf 121510733373595) (lf 882787997316579350) (lf 121510733373595) (lf 121510733373595)) (lf 3211535) (lf 1026906483658555416))) (node (node (node (lf 188423) (lf 9150539909450900865052) (lf 188423) (lf 188423)) (node (lf 12819259547) (lf 8191020976244990836744) (lf 12819259547) (lf 12819259547)) (node (lf 1099008066820260036) (lf 972891881875308612) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3539301)) (node (node (lf 12013723795) (lf 1144034160575987764) (lf 12013723795) (lf 12013723795)) (node (lf 7047094341) (lf 7305577262904345001996) (lf 7047094341) (lf 7047094341)) (lf 132507192090799) (lf 85770967089180)) (node (node (lf 720662262378037388) (lf 8486511196778003169364) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 131956429430928) (lf 882786897804951572) (lf 131956429430928) (lf 131956429430928)) (lf 17114800375) (lf 123151745466379)) (node (node (lf 12416491657) (lf 8855491120846208843872) (lf 12416491657) (lf 12416491657)) (node (lf 53332690034775) (lf 972885281986871322) (lf 53332690034775) (lf 53332690034775)) (lf 3277089) (lf 139646432870424))) (node (node (node (lf 1155211) (lf 8412724189696705167388) (lf 1155211) (lf 1155211)) (node (lf 2089151) (lf 7010456377123196321800) (lf 2089151) (lf 2089151)) (node (lf 1071983720075411622) (lf 999917878491463760) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359091)) (node (node (lf 116558232961156) (lf 1080992560946430004) (lf 116558232961156) (lf 116558232961156)) (node (lf 1053955576127045770) (lf 747674510937079820) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 9372026984762365821102) (lf 1116978478823964700)) (node (node (lf 12819112095) (lf 9372026969911710318676) (lf 12819112095) (lf 12819112095)) (node (lf 1531270608053633044) (lf 1071975468502990868) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1941725) (lf 1053965465221332999)) (node (node (lf 15906201741) (lf 9371999958209550696550) (lf 15906201741) (lf 15906201741)) (node (lf 1144037465621479630) (lf 118757994070048) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3522869) (lf 1008926169741606936)))) (node (node (node (node (lf 1204359) (lf 1117021358502264856) (lf 1204359) (lf 1204359)) (node (lf 167129056133136) (lf 134700241584150) (lf 167129056133136) (lf 167129056133136)) (node (lf 123709890896033) (lf 108863999754288) (lf 123709890896033) (lf 123709890896033)) (lf 3375445)) (node (node (lf 1302663) (lf 954863182198259764) (lf 1302663) (lf 1302663)) (node (lf 8338874188302428700867) (lf 8781397851398063046664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13355938164155175485482) (lf 3473791)) (node (node (lf 1269787) (lf 9371927874227233570870) (lf 1269787) (lf 1269787)) (node (lf 6375989319) (lf 7305604288900155785236) (lf 6375989319) (lf 6375989319)) (lf 811059) (lf 128652189450292)) (node (node (lf 10805813393) (lf 1117024657037197398) (lf 10805813393) (lf 10805813393)) (node (lf 136354476007636) (lf 891795194289455126) (lf 136354476007636) (lf 136354476007636)) (lf 3482023) (lf 1117019160754192486))) (node (node (node (lf 9463472261) (lf 8412535038512355262492) (lf 9463472261) (lf 9463472261)) (node (lf 11437512780695877238806) (lf 134704671621200) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789603) (lf 999913478834339920) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 10805715085) (lf 119852807929908) (lf 10805715085) (lf 10805715085)) (node (lf 6912925767) (lf 972886380290555912) (lf 6912925767) (lf 6912925767)) (lf 1957999) (lf 123154362794008)) (node (node (lf 18143888187405) (lf 9371999931821271629878) (lf 18143888187405) (lf 18143888187405)) (node (lf 794705) (lf 81370840170516) (lf 794705) (lf 794705)) (lf 2007253) (lf 981901273039798279)) (node (node (lf 1351813) (lf 9150666044325327929434) (lf 1351813) (lf 1351813)) (node (lf 999920078253867210) (lf 891795196571336726) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195157) (lf 1116978477548142616))) (node (node (node (lf 1237127) (lf 1026906483659030556) (lf 1237127) (lf 1237127)) (node (lf 12752076954) (lf 7231799291609604079624) (lf 12752076954) (lf 12752076954)) (node (lf 1099008066820014244) (lf 118760409989188) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359083)) (node (node (lf 1220629) (lf 1080987063388209204) (lf 1220629) (lf 1220629)) (node (lf 1477237857751449668) (lf 7305586270103599759372) (lf 1477237857751449668) (lf 1477237857751449668)) (lf 140203907735759) (lf 954848888546885643)) (node (node (lf 990879889489035404) (lf 8486529211176512684116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6107619411) (lf 8191246162823429537812) (lf 6107619411) (lf 6107619411)) (lf 17114783927) (lf 131948912230411)) (node (node (lf 12349374600) (lf 9372026976508780085344) (lf 12349374600) (lf 12349374600)) (node (lf 69825498701855) (lf 936836688792387616) (lf 69825498701855) (lf 69825498701855)) (lf 3309863) (lf 981901273039798296))) (node (node (node (lf 1155085) (lf 9150593952646429409308) (lf 1155085) (lf 1155085)) (node (lf 17114325175) (lf 7674539163777948139528) (lf 17114325175) (lf 17114325175)) (node (lf 66527500755045) (lf 1071971067906293840) (lf 66527500755045) (lf 66527500755045)) (lf 3539315)) (node (node (lf 30238650343447) (lf 1144046255204073524) (lf 30238650343447) (lf 30238650343447)) (node (lf 5436432397) (lf 76972793659404) (lf 5436432397) (lf 5436432397)) (lf 62129856913489) (lf 116553870114823)) (node (node (lf 14966579355) (lf 1080983764853276758) (lf 14966579355) (lf 14966579355)) (node (lf 117112149942421) (lf 7231844335302459260950) (lf 117112149942421) (lf 117112149942421)) (lf 69826438225983) (lf 1117015861950873696)) (node (node (lf 15839084684) (lf 9150666053121420951658) (lf 15839084684) (lf 15839084684)) (node (lf 1144037465621381278) (lf 891813892429758502) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3522871) (lf 1080983764853276696)))) (node (node (node (node (lf 1597579) (lf 819740897712701468) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 1103489671583268896) (lf 3691421747) (lf 3691421747)) (node (lf 1013431976714698912) (lf 118760409694256) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490133)) (node (node (lf 1695919) (lf 1053942375476805684) (lf 1695919) (lf 1695919)) (node (lf 827461) (lf 891813890416492552) (lf 827461) (lf 827461)) (lf 131407411765419) (lf 9060401163)) (node (node (lf 10671595675) (lf 8855446061760190873654) (lf 10671595675) (lf 10671595675)) (node (lf 14027448519) (lf 7305631310497920057364) (lf 14027448519) (lf 14027448519)) (lf 2007267) (lf 139646432870411)) (node (node (lf 1008894837821505680) (lf 9150593986731289870426) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1794139) (lf 1071939182068629526) (lf 1794139) (lf 1794139)) (lf 3211529) (lf 1117021359777448042))) (node (node (node (lf 10000375941) (lf 9150404801462079504412) (lf 10000375941) (lf 10000375941)) (node (lf 101717107859607) (lf 5534689829625983565832) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772442819) (lf 7674737351848366751806) (lf 15772442819) (lf 15772442819)) (lf 3473761)) (node (node (lf 14027071633) (lf 128649974693940) (lf 14027071633) (lf 14027071633)) (node (lf 126457663250566) (lf 909801898499457032) (lf 126457663250566) (lf 126457663250566)) (lf 62129856929839) (lf 126452897726488)) (node (node (lf 10477894764999764770828) (lf 1035944469373567060) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7584096337) (lf 936849887495585812) (lf 7584096337) (lf 7584096337)) (lf 8121147479) (lf 1035944469373550603)) (node (node (lf 10846928735012479320070) (lf 8634103170363527299168) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 999919527894007962) (lf 972891878788300822) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293463) (lf 5771788312))) (node (node (node (lf 1677860873) (lf 1116978477548617756) (lf 1677860873) (lf 1677860873)) (node (lf 69823216672815) (lf 972859992011096072) (lf 69823216672815) (lf 69823216672815)) (node (lf 61029808136231) (lf 909835983359918150) (lf 61029808136231) (lf 61029808136231)) (lf 3506539)) (node (node (lf 46732801187861) (lf 1053967664244621364) (lf 46732801187861) (lf 46732801187861)) (node (lf 7181262915) (lf 6272586616372495335436) (lf 7181262915) (lf 7181262915)) (lf 131407411994799) (lf 1008892084880637959)) (node (node (lf 6375612447) (lf 9371972926716181774420) (lf 6375612447) (lf 6375612447)) (node (lf 14295916739) (lf 972888580119150612) (lf 14295916739) (lf 14295916739)) (lf 206716307161192) (lf 1026940568519524363)) (node (node (lf 10994736874783047434250) (lf 9371981942711529554020) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 105785658228184424395685918) (lf 7305793446681575456800) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178801) (lf 1117009263874179096))) (node (node (node (lf 10537246853) (lf 8855464061865049227292) (lf 10537246853) (lf 10537246853)) (node (lf 12752191648) (lf 7231844327605877866504) (lf 12752191648) (lf 12752191648)) (lf 8121032807) (lf 3424633)) (node (node (lf 84023517438318590189256710) (lf 8855392018564662329398) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1495239061718728716) (lf 7674737324360576057356) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 1657386792662138960) (lf 119852807651339)) (node (node (lf 1318945) (lf 1053965465221333078) (lf 1318945) (lf 1318945)) (node (lf 9003002018649834406084) (lf 720658410730946582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204310388959) (lf 1035953265466703883)) (node (node (lf 4228259887) (lf 1103463281693196296) (lf 4228259887) (lf 4228259887)) (node (lf 193520556818512) (lf 1071957877524906022) (lf 193520556818512) (lf 193520556818512)) (lf 3547567) (lf 1035951066443415576))))) (node (node (node (node (node (lf 286739) (lf 1053967664244621336) (lf 286739) (lf 286739)) (node (lf 7449468967) (lf 134704671031304) (lf 7449468967) (lf 7449468967)) (node (lf 123710025212113) (lf 891803992664358950) (lf 123710025212113) (lf 123710025212113)) (lf 3490121)) (node (node (lf 1187975) (lf 9150620974244193681436) (lf 1187975) (lf 1187975)) (node (lf 13624713411) (lf 720650714149552136) (lf 13624713411) (lf 13624713411)) (lf 1925227) (lf 3187075)) (node (node (lf 100066162565254) (lf 1116992771199778870) (lf 100066162565254) (lf 100066162565254)) (node (lf 5436465227) (lf 1071933684510949388) (lf 5436465227) (lf 5436465227)) (lf 132507124990160) (lf 125351036878855)) (node (node (lf 87046200935750735069642768) (lf 1117018059967332438) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 65427317907479) (lf 8781388851895389683734) (lf 65427317907479) (lf 65427317907479)) (lf 140204243271870) (lf 1117018061242564708))) (node (node (node (lf 1089541) (lf 1080949679992504348) (lf 1089541) (lf 1089541)) (node (lf 3557072917) (lf 16443441336) (lf 3557072917) (lf 3557072917)) (node (lf 7181475939) (lf 118761215098928) (lf 7181475939) (lf 7181475939)) (lf 3490135)) (node (node (lf 2214731785) (lf 1008922871206674484) (lf 2214731785) (lf 2214731785)) (node (lf 125908377182341) (lf 7453367386077380771848) (lf 125908377182341) (lf 125908377182341)) (lf 1071985919098699946) (lf 85763786211339)) (node (node (lf 10671579283) (lf 9150611981338590085174) (lf 10671579283) (lf 10671579283)) (node (lf 16040714443) (lf 747678905225494548) (lf 16040714443) (lf 16040714443)) (lf 2023603) (lf 1035927976698888203)) (node (node (lf 11476967587) (lf 9150612001129799385178) (lf 11476967587) (lf 11476967587)) (node (lf 1558295504352788506) (lf 972881983183503382) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195149) (lf 1144050654123114616))) (node (node (node (lf 13221798021) (lf 8486457122796149047324) (lf 13221798021) (lf 13221798021)) (node (lf 16711622839) (lf 7453151213295266594824) (lf 16711622839) (lf 16711622839)) (node (lf 1603336999258325028) (lf 8191246189211708604484) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424613)) (node (node (lf 10403094675) (lf 1053962166686400564) (lf 10403094675) (lf 10403094675)) (node (lf 7047094343) (lf 999873891047030792) (lf 7047094343) (lf 7047094343)) (lf 132507192090855) (lf 136347495104523)) (node (node (lf 121506572230797) (lf 8855419056655101018196) (lf 121506572230797) (lf 121506572230797)) (node (lf 131955422773392) (lf 7453367392674450538516) (lf 131955422773392) (lf 131955422773392)) (lf 7986798679) (lf 1144030862041055243)) (node (node (lf 12416508069) (lf 8855473106447699329120) (lf 12416508069) (lf 12416508069)) (node (lf 15101304989) (lf 7305631313796454940698) (lf 15101304989) (lf 15101304989)) (lf 3178785) (lf 128649974415384))) (node (node (node (lf 221195) (lf 8855419025868775440412) (lf 221195) (lf 221195)) (node (lf 1564855) (lf 6272586614173472079880) (lf 1564855) (lf 1564855)) (node (lf 135805726941383) (lf 118760544206918) (lf 135805726941383) (lf 135805726941383)) (lf 3441009)) (node (node (lf 85771907383428) (lf 1080990361923141684) (lf 85771907383428) (lf 85771907383428)) (node (lf 129207314800843) (lf 828753600296828940) (lf 129207314800843) (lf 129207314800843)) (lf 9372026984762366017742) (lf 1035913683047514123)) (node (node (lf 6375858207) (lf 9150639019429028773972) (lf 6375858207) (lf 6375858207)) (node (lf 46734814781461) (lf 8781587009179482718228) (lf 46734814781461) (lf 46734814781461)) (lf 136905573990584) (lf 1026943867054456843)) (node (node (lf 15771984035) (lf 9372063007504822370404) (lf 15771984035) (lf 15771984035)) (node (lf 140202833862815) (lf 891800694129475616) (lf 140202833862815) (lf 140202833862815)) (lf 3391797) (lf 128649974693912)))) (node (node (node (node (lf 1204357) (lf 1080990361923141656) (lf 1204357) (lf 1204357)) (node (lf 12819226791) (lf 1103489670777962516) (lf 12819226791) (lf 12819226791)) (node (lf 123710025113761) (lf 882798992432857130) (lf 123710025113761) (lf 123710025113761)) (lf 3440973)) (node (node (lf 1302667) (lf 9150666010240467468316) (lf 1302667) (lf 1302667)) (node (lf 14161600707) (lf 7231871349203642138632) (lf 14161600707) (lf 14161600707)) (lf 1630363545429098538) (lf 3383707)) (node (node (lf 18143619768329) (lf 8486484158687564480566) (lf 18143619768329) (lf 18143619768329)) (node (lf 5302214727) (lf 8191029990041315360788) (lf 5302214727) (lf 5302214727)) (lf 974931) (lf 128649974415367)) (node (node (lf 10805829789) (lf 1080992560946430038) (lf 10805829789) (lf 10805829789)) (node (lf 136904298930389) (lf 8781397859094644441110) (lf 136904298930389) (lf 136904298930389)) (lf 3227907) (lf 1080990361923141643))) (node (node (node (lf 1409392645) (lf 819740899860201500) (lf 1409392645) (lf 1409392645)) (node (lf 11437260579116744491030) (lf 134703328591940) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15504023779) (lf 999907981276201030) (lf 15504023779) (lf 15504023779)) (lf 3473755)) (node (node (lf 5436088337) (lf 1080980466318344244) (lf 5436088337) (lf 5436088337)) (node (lf 1026937276495052932) (lf 882780300735184904) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175177957) (lf 9060401176)) (node (node (lf 1286173) (lf 9371981917422762115126) (lf 1286173) (lf 1286173)) (node (lf 1712209) (lf 891794094777827348) (lf 1712209) (lf 1712209)) (lf 1108019663920054450) (lf 1144014369366392839)) (node (node (lf 55528894275589) (lf 9371981937213971415130) (lf 55528894275589) (lf 55528894275589)) (node (lf 122610245066907) (lf 7674737329858134196246) (lf 122610245066907) (lf 122610245066907)) (lf 3244303) (lf 1035913683047514136))) (node (node (node (lf 319495) (lf 9371900838335818137628) (lf 319495) (lf 319495)) (node (lf 12819194011) (lf 666607518621007880) (lf 12819194011) (lf 12819194011)) (node (lf 1099008066820260004) (lf 8191291225207982391364) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359079)) (node (node (lf 12013756563) (lf 1026943867054456884) (lf 12013756563) (lf 12013756563)) (node (lf 5436383241) (lf 7453151215494289850380) (lf 5436383241) (lf 5436383241)) (lf 140203907735783) (lf 85765396856843)) (node (node (lf 990879889489084564) (lf 8634085149367948017748) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1728595) (lf 7453376399873705295892) (lf 1728595) (lf 1728595)) (lf 16712130791) (lf 125351037157387)) (node (node (lf 12349391012) (lf 9150639026026098540640) (lf 12349391012) (lf 12349391012)) (node (lf 69825498701915) (lf 7674737332057157451802) (lf 69825498701915) (lf 69825498701915)) (lf 3293473) (lf 954863182198259736))) (node (node (node (lf 1269899) (lf 8486511165991677591580) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 7231817306008113594376) (lf 17114325175) (lf 17114325175)) (node (lf 1108012517094375590) (lf 118761215295568) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391859)) (node (node (lf 116558702747780) (lf 1117021358502264884) (lf 116558702747780) (lf 116558702747780)) (node (lf 1053962173398212746) (lf 7453250294686092181516) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 9372026984762097385646) (lf 1144000075715018759)) (node (node (lf 14966595743) (lf 9372062998708729348180) (lf 14966595743) (lf 14966595743)) (node (lf 186922681532436) (lf 999880488116797460) (lf 186922681532436) (lf 186922681532436)) (lf 16376496348) (lf 1053965465221333003)) (node (node (lf 15906152589) (lf 9150666050922397696102) (lf 15906152589) (lf 15906152589)) (node (lf 1008928926708908190) (lf 1071944679627227168) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359031) (lf 1026940568519524376)))) (node (node (node (node (lf 1597575) (lf 1144042956669141016) (lf 1597575) (lf 1597575)) (node (lf 1369155862660497424) (lf 1103475377529241626) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 123709622460577) (lf 114361557975088) (lf 123709622460577) (lf 123709622460577)) (lf 3391829)) (node (node (lf 1695879) (lf 100061329932340) (lf 1695879) (lf 1695879)) (node (lf 1613893) (lf 765686710423339016) (lf 1613893) (lf 1613893)) (lf 131407546245323) (lf 3506559)) (node (node (lf 10404098780955983101962) (lf 8412724203990356328502) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 7449731143) (lf 7674539170375017906196) (lf 7449731143) (lf 7449731143)) (lf 679987) (lf 136347495333895)) (node (node (lf 123705863938193) (lf 1144050653250650198) (lf 123705863938193) (lf 123705863938193)) (node (lf 16644776148) (lf 936831191234248726) (lf 16644776148) (lf 16644776148)) (lf 3514795) (lf 1144040757645852683))) (node (node (node (lf 10000343173) (lf 8486322014807327686684) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503480342) (lf 16443441256) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15772475619) (lf 114361558171728) (lf 15772475619) (lf 15772475619)) (lf 3375457)) (node (node (lf 14026940557) (lf 123151745466420) (lf 14026940557) (lf 14026940557)) (node (lf 98531217821735768159698950) (lf 8191246156226359771144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856929895) (lf 123151744958475)) (node (node (lf 2214830101) (lf 9150666024534118629430) (lf 2214830101) (lf 2214830101)) (node (lf 925777) (lf 1071938082557001748) (lf 925777) (lf 925777)) (lf 2023543) (lf 981901273039798283)) (node (node (lf 1876133) (lf 9372026973210245202010) (lf 1876133) (lf 1876133)) (node (lf 999920078253867162) (lf 8781541974282720559126) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227925) (lf 1144000075715018776))) (node (node (node (lf 1368199) (lf 1035913683047989276) (lf 1368199) (lf 1368199)) (node (lf 11946770586) (lf 7305586267904576503816) (lf 11946770586) (lf 11946770586)) (node (lf 61029942616135) (lf 999906876395864132) (lf 61029942616135) (lf 61029942616135)) (lf 3391851)) (node (node (lf 29139004497941) (lf 1117015860944044084) (lf 29139004497941) (lf 29139004497941)) (node (lf 1477224662940811272) (lf 7674521151578461880332) (lf 1477224662940811272) (lf 1477224662940811272)) (lf 140203907735727) (lf 85767678558219)) (node (node (lf 2214846491) (lf 8634103163766457532500) (lf 2214846491) (lf 2214846491)) (node (lf 5839151123) (lf 891794097059708948) (lf 5839151123) (lf 5839151123)) (lf 16577781943) (lf 136347495612427)) (node (node (lf 1400875) (lf 9372063005305799114848) (lf 1400875) (lf 1400875)) (node (lf 69825364451415) (lf 118757993611296) (lf 69825364451415) (lf 69825364451415)) (lf 3162411) (lf 1026937269984591896))) (node (node (node (lf 9887580933094851559428) (lf 9371954881531346681884) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 17114325167) (lf 972862191034384392) (lf 17114325167) (lf 17114325167)) (node (lf 7047274597) (lf 122060287049822) (lf 7047274597) (lf 7047274597)) (lf 3252619)) (node (node (lf 47830836387863) (lf 1144050653250650164) (lf 47830836387863) (lf 47830836387863)) (node (lf 5033730061) (lf 891813890684928012) (lf 5033730061) (lf 5033730061)) (lf 62129856913457) (lf 116557292929076)) (node (node (lf 12819095703) (lf 1144034160575987798) (lf 12819095703) (lf 12819095703)) (node (lf 121510599237829) (lf 7305631311597431685142) (lf 121510599237829) (lf 121510599237829)) (lf 1720444884563640414) (lf 1117015860944044043)) (node (node (lf 15839035532) (lf 9372026982006338224234) (lf 15839035532) (lf 15839035532)) (node (lf 1144036915530023070) (lf 909828290939273254) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162431) (lf 1117012562409111576)))) (node (node (node (node (lf 1335443) (lf 981870486713958428) (lf 1335443) (lf 1335443)) (node (lf 1499315) (lf 134700912672800) (lf 1499315) (lf 1499315)) (node (lf 1013431976446263456) (lf 107759119401008) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3539285)) (node (node (lf 7600842271574581133446) (lf 1116992771199516724) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 565253) (lf 118759604944904) (lf 565253) (lf 565253)) (lf 1071986469458690250) (lf 125353654517767)) (node (node (lf 120407194837147) (lf 9371954895824997842998) (lf 120407194837147) (lf 120407194837147)) (node (lf 14966989007) (lf 7674566191972782178324) (lf 14966989007) (lf 14966989007)) (lf 2007251) (lf 981884780365135879)) (node (node (lf 2617548835) (lf 9371954915616207143002) (lf 2617548835) (lf 2617548835)) (node (lf 52232909840411) (lf 936849887629803542) (lf 52232909840411) (lf 52232909840411)) (lf 3227913) (lf 1144042956669141003))) (node (node (node (lf 11074117765) (lf 9371765730346996776988) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669463) (lf 5682263782215928414216) (lf 135802102669463) (lf 135802102669463)) (node (lf 15772442787) (lf 891817186803892286) (lf 15772442787) (lf 15772442787)) (lf 3490145)) (node (node (lf 1543675923) (lf 136347495612468) (lf 1543675923) (lf 1543675923)) (node (lf 1035941177349128326) (lf 972891877848776712) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826572574823) (lf 126450682494987)) (node (node (lf 88521223397525) (lf 1080980466318360660) (lf 88521223397525) (lf 88521223397525)) (node (lf 132506252353743) (lf 101165002719252) (lf 132506252353743) (lf 132506252353743)) (lf 8121147447) (lf 1053958868151468039)) (node (node (lf 10847144907794593103878) (lf 8855464099248444571744) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101305051) (lf 936831192845123606) (lf 15101305051) (lf 15101305051)) (lf 3490073) (lf 119852807651352))) (node (node (node (lf 9739988966106397196292) (lf 1144000075715493916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 69823216672799) (lf 8191029983444245594120) (lf 69823216672799) (lf 69823216672799)) (node (lf 108203214782563847118798918) (lf 972891882009526342) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539307)) (node (node (lf 83417800140907063963435012) (lf 1080989262411497524) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7181393995) (lf 7305604284502109274124) (lf 7181393995) (lf 7181393995)) (lf 140203773485263) (lf 1008892084880637963)) (node (node (lf 2080595991) (lf 8634112170965712289876) (lf 2080595991) (lf 2080595991)) (node (lf 14295916691) (lf 909808495569223700) (lf 14295916691) (lf 14295916691)) (lf 25233924214) (lf 1026940571136852058)) (node (node (lf 1433771) (lf 9150639028225121796196) (lf 1433771) (lf 1433771)) (node (lf 123710025195727) (lf 972885282389524512) (lf 123710025195727) (lf 123710025195727)) (lf 3211569) (lf 1144030862041055256))) (node (node (node (lf 702640716170477700) (lf 9150611967044938924060) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1556640) (lf 7305631303900850290696) (lf 1556640) (lf 1556640)) (lf 66528037642341) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 9371900852629469298742) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1495239061718728716) (lf 891789699013197836) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 1657386792662138928) (lf 119856096297012)) (node (node (lf 18144022470681) (lf 1117015860944044118) (lf 18144022470681) (lf 18144022470681)) (node (lf 9003002018649834406036) (lf 738672805482364950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204310388927) (lf 1053967664244621319)) (node (node (lf 7449485359) (lf 1103464381204840456) (lf 7449485359) (lf 7449485359)) (node (lf 193520556818464) (lf 972885282792177702) (lf 193520556818464) (lf 193520556818464)) (lf 3211591) (lf 1053965465221333016))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080989262411497496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 134699302060040) (lf 11745452199) (lf 11745452199)) (node (lf 123710025212065) (lf 8781587019075087368230) (lf 123710025212065) (lf 123710025212065)) (lf 3195211)) (node (node (lf 1302673) (lf 8855491083462813499420) (lf 1302673) (lf 1302673)) (node (lf 14161584323) (lf 972867688592605192) (lf 14161584323) (lf 14161584323)) (lf 61030076801099) (lf 3219847)) (node (node (lf 819742003734659206) (lf 1144014369366655030) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5436465223) (lf 7305586274501646270484) (lf 5436465223) (lf 5436465223)) (lf 16175186128) (lf 125351036878859)) (node (node (lf 10625756950164884652048) (lf 1144039658134208598) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12618104422856248672326) (lf 747680004737122326) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140204243140798) (lf 1144039658134208523))) (node (node (node (lf 872488965) (lf 1116978477548339228) (lf 872488965) (lf 872488965)) (node (lf 1387137825643986964) (lf 16443179112) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6778806339) (lf 14496366640) (lf 6778806339) (lf 6778806339)) (lf 3359067)) (node (node (lf 3288473609) (lf 1026937269984591924) (lf 3288473609) (lf 3288473609)) (node (lf 125358554259650) (lf 7674728314962298044424) (lf 125358554259650) (lf 125358554259650)) (lf 16175177963) (lf 9060122648)) (node (node (lf 14698143899) (lf 9371972910223507357750) (lf 14698143899) (lf 14698143899)) (node (lf 14966972615) (lf 7305658332095684329492) (lf 14966972615) (lf 14966972615)) (lf 1859795) (lf 1053942375476805639)) (node (node (lf 11476983971) (lf 9371972930014716657754) (lf 11476983971) (lf 11476983971)) (node (lf 12765570287405265141786) (lf 7305793441184017317910) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260685) (lf 819740897712504856))) (node (node (node (lf 1105927) (lf 8634031075386093895708) (lf 1105927) (lf 1105927)) (node (lf 2039993) (lf 7674512142180183867400) (lf 2039993) (lf 2039993)) (node (lf 1603338648727093284) (lf 891820485338775620) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457381)) (node (node (lf 12013707411) (lf 1080983764853276724) (lf 12013707411) (lf 12013707411)) (node (lf 5436399625) (lf 1071931485487693832) (lf 5436399625) (lf 5436399625)) (lf 140203907735787) (lf 136348770959384)) (node (node (lf 121506840682637) (lf 9150566961834990714964) (lf 121506840682637) (lf 121506840682637)) (node (lf 1080987069898670224) (lf 7674728321559367811092) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 7986798647) (lf 119852807929867)) (node (node (lf 11208532105) (lf 9150621011627589025888) (lf 11208532105) (lf 11208532105)) (node (lf 14832803997) (lf 7453250302382673575962) (lf 14832803997) (lf 14832803997)) (lf 3211553) (lf 131948911951896))) (node (node (node (lf 352267) (lf 9150566931048665137180) (lf 352267) (lf 352267)) (node (lf 1564847) (lf 693629112627183624) (lf 1564847) (lf 1564847)) (node (lf 1108016365720846534) (lf 999907975907491910) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457393)) (node (node (lf 954848892909928580) (lf 1117019159478976564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 129207314768067) (lf 7305658327697637818380) (lf 129207314768067) (lf 129207314768067)) (lf 9372026984762366017710) (lf 1053928081825431563)) (node (node (lf 10805829787) (lf 9371999948313946046548) (lf 10805829787) (lf 10805829787)) (node (lf 186922681647172) (lf 999917874464931860) (lf 186922681647172) (lf 186922681647172)) (lf 2007277) (lf 1035951068658057312)) (node (node (lf 11476967565) (lf 8855491124144743727206) (lf 11476967565) (lf 11476967565)) (node (lf 140202699612367) (lf 936836690403262496) (lf 140202699612367) (lf 140202699612367)) (lf 3473717) (lf 136347495612440)))) (node (node (node (node (lf 1335429) (lf 1117019159478976536) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 1103489670912180246) (lf 16040452263) (lf 16040452263)) (node (lf 123709890961617) (lf 7674737340853250474026) (lf 123709890961617) (lf 123709890961617)) (lf 3457357)) (node (node (lf 1433739) (lf 9372026939125384740892) (lf 1433739) (lf 1433739)) (node (lf 15235342531) (lf 7305658325498614562824) (lf 15235342531) (lf 15235342531)) (lf 1630363545428901930) (lf 3408255)) (node (node (lf 18143619751945) (lf 8634058111277509328950) (lf 18143619751945) (lf 18143619751945)) (node (lf 6375989323) (lf 675621314945531924) (lf 6375989323) (lf 6375989323)) (lf 974899) (lf 128651921014836)) (node (node (lf 123705863954589) (lf 1117021358502264918) (lf 123705863954589) (lf 123705863954589)) (node (lf 136354476007636) (lf 972870988067061782) (lf 136354476007636) (lf 136354476007636)) (lf 3318163) (lf 1080990363735162982))) (node (node (node (lf 2483134469) (lf 8043600157037493141532) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503578662) (lf 134704671539270) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772459235) (lf 108864000032838) (lf 15772459235) (lf 15772459235)) (lf 3490139)) (node (node (lf 5436219409) (lf 1117009263874179124) (lf 5436219409) (lf 5436219409)) (node (lf 1026937276495052932) (lf 7453376393276635529224) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1974509) (lf 119855827861528)) (node (node (lf 18143888236565) (lf 8855491097756464660534) (lf 18143888236565) (lf 18143888236565)) (node (lf 6510223439) (lf 936830091722620948) (lf 6510223439) (lf 6510223439)) (lf 2040053) (lf 1144014369366392843)) (node (node (lf 1351843) (lf 9150639022727563657306) (lf 1351843) (lf 1351843)) (node (lf 122610245001371) (lf 972886381230080022) (lf 122610245001371) (lf 122610245001371)) (lf 3260687) (lf 1053928081825431576))) (node (node (node (lf 581639) (lf 981870486714236956) (lf 581639) (lf 581639)) (node (lf 12752142506) (lf 5682272789415183171592) (lf 12752142506) (lf 12752142506)) (node (lf 1099004218327990436) (lf 936856481612562500) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424615)) (node (node (lf 14161240211) (lf 1035951066443415604) (lf 14161240211) (lf 14161240211)) (node (lf 7046995977) (lf 7674512144379207122956) (lf 7046995977) (lf 7046995977)) (lf 132507192058063) (lf 819740897712504843)) (node (node (lf 990879889489084556) (lf 8855446078252865290324) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5839167571) (lf 7674737328758622568468) (lf 5839167571) (lf 5839167571)) (lf 16712130743) (lf 126450683002891)) (node (node (lf 11141415048) (lf 9371999954911015813216) (lf 11141415048) (lf 11141415048)) (node (lf 69825498701911) (lf 7305658338692754096160) (lf 69825498701911) (lf 69825498701911)) (lf 3211559) (lf 1008906378532012056))) (node (node (node (lf 1400971) (lf 8634085118581622439964) (lf 1400971) (lf 1400971)) (node (lf 17114325167) (lf 7305604282303086018568) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720617126) (lf 1071975472529522768) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424627)) (node (node (lf 1237015) (lf 1144042956669141044) (lf 1237015) (lf 1237015)) (node (lf 1053962173196812426) (lf 891789696731316236) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 9372022478413690945710) (lf 1144000075715018763)) (node (node (lf 10671579287) (lf 1008926169741606998) (lf 10671579287) (lf 10671579287)) (node (lf 119311307530437) (lf 1071938082557460500) (lf 119311307530437) (lf 119311307530437)) (lf 2089087) (lf 1080987064931844192)) (node (node (lf 11409850508) (lf 9372026979807314968678) (lf 11409850508) (lf 11409850508)) (node (lf 1144037465621479582) (lf 936838889426518052) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3408183) (lf 1035947767908483096)))) (node (node (node (node (lf 1204363) (lf 1117024657037197336) (lf 1204363) (lf 1204363)) (node (lf 1369155862660497424) (lf 1103486372645683226) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1013431976714764496) (lf 130854232637488) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424597)) (node (node (lf 1433759) (lf 1008906378532012084) (lf 1433759) (lf 1433759)) (node (lf 6778560579) (lf 891787497708060680) (lf 6778560579) (lf 6778560579)) (lf 131407546245291) (lf 9059893259)) (node (node (lf 85232590831888008332066826) (lf 8486511180285328752694) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7449862223) (lf 693635713455046676) (lf 7449862223) (lf 7449862223)) (lf 1666396739890462770) (lf 136347495333899)) (node (node (lf 15100813469) (lf 8412724223781565628506) (lf 15100813469) (lf 15100813469)) (node (lf 16644833497) (lf 118757322522646) (lf 16644833497) (lf 16644833497)) (lf 3547567) (lf 1080992560946429963))) (node (node (node (lf 11074084997) (lf 8633895967397272535068) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957911) (lf 7231754255613330292744) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504007363) (lf 1071971072872398928) (lf 15504007363) (lf 15504007363)) (lf 3408225)) (node (node (lf 10805715081) (lf 125351037157428) (lf 10805715081) (lf 10805715081)) (node (lf 113263053914246) (lf 891787499989942280) (lf 113263053914246) (lf 113263053914246)) (lf 69826572574827) (lf 125351036649479)) (node (node (lf 2214830093) (lf 9372026953419035902006) (lf 2214830093) (lf 2214830093)) (node (lf 7584096337) (lf 882806691967041556) (lf 7584096337) (lf 7584096337)) (lf 8523817079) (lf 1008922871206674443)) (node (node (lf 15369281669) (lf 9372063002007264231514) (lf 15369281669) (lf 15369281669)) (node (lf 999920078253801626) (lf 7674755344256643710998) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162391) (lf 100059182432280))) (node (node (node (lf 1630343) (lf 1053928081825906716) (lf 1630343) (lf 1630343)) (node (lf 434205) (lf 7453160220494521352200) (lf 434205) (lf 434205)) (node (lf 61029942616103) (lf 1071964470836527172) (lf 61029942616103) (lf 61029942616103)) (lf 3441003)) (node (node (lf 46731190542357) (lf 1144037459110920244) (lf 46731190542357) (lf 46731190542357)) (node (lf 1477237857751433224) (lf 972859992279531532) (lf 1477237857751433224) (lf 1477237857751433224)) (lf 140203773485287) (lf 981870486713761799)) (node (node (lf 2214846487) (lf 8855464092651374805076) (lf 2214846487) (lf 2214846487)) (node (lf 6107586579) (lf 8781541973183208931348) (lf 6107586579) (lf 6107586579)) (lf 2039929) (lf 1008926169741606923)) (node (node (lf 1342097980609806346) (lf 8855473108646722584676) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 69825364418591) (lf 87967909937184) (lf 69825364418591) (lf 69825364418591)) (lf 3195179) (lf 1035944469373550616))) (node (node (node (lf 9731940485) (lf 8486529180390187106332) (lf 9731940485) (lf 9731940485)) (node (lf 12819308705) (lf 8191047997842755108872) (lf 12819308705) (lf 12819308705)) (lf 66528037642343) (lf 3375481)) (node (node (lf 47832447000599) (lf 8265096208204882935862) (lf 47832447000599) (lf 47832447000599)) (node (lf 5436383245) (lf 7305793435686459179020) (lf 5436383245) (lf 5436383245)) (lf 62129856716849) (lf 116553870114827)) (node (node (lf 14966579351) (lf 1026943867054456918) (lf 14966579351) (lf 14966579351)) (node (lf 119311307415701) (lf 7674566193072293806102) (lf 119311307415701) (lf 119311307415701)) (lf 1720444884563640382) (lf 1144037459110920203)) (node (node (lf 3288719403) (lf 9372063010803357253738) (lf 3288719403) (lf 3288719403)) (node (lf 1843297) (lf 936849888703545382) (lf 1843297) (lf 1843297)) (lf 3277119) (lf 1144034160575987736)))) (node (node (node (node (lf 1597587) (lf 1026906483658752028) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 134703329247300) (lf 1466531) (lf 1466531)) (node (lf 1013430876934635680) (lf 936857579513495600) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359063)) (node (node (lf 1187857) (lf 1144014369366392884) (lf 1187857) (lf 1187857)) (node (lf 6778691653) (lf 7305766411889671651336) (lf 6778691653) (lf 6778691653)) (lf 1071986469458690218) (lf 126452897726475)) (node (node (lf 10537361555) (lf 8486529194683838267446) (lf 10537361555) (lf 10537361555)) (node (lf 16040730831) (lf 972865490374623252) (lf 16040730831) (lf 16040730831)) (lf 2007219) (lf 981884780365135883)) (node (node (lf 2885984291) (lf 8486529214475047567450) (lf 2885984291) (lf 2885984291)) (node (lf 1558297154224275530) (lf 118759605059606) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260681) (lf 1117024657037197323))) (node (node (node (lf 13221601413) (lf 954848888681562140) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651925158) (lf 828743704423596040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 8781587032269226901566) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 1812111379) (lf 139646433148980) (lf 1812111379) (lf 1812111379)) (node (lf 5436399685) (lf 936823496263729160) (lf 5436399685) (lf 5436399685)) (lf 69826572574799) (lf 131950455947288)) (node (node (lf 88521223397517) (lf 1117009263874195540) (lf 88521223397517) (lf 88521223397517)) (node (lf 132506252353681) (lf 1071957876316946452) (lf 132506252353681) (lf 132506252353681)) (lf 8523800679) (lf 1053958868151468043)) (node (node (lf 15503515811) (lf 9150612004428334268512) (lf 15503515811) (lf 15503515811)) (node (lf 14832853205) (lf 8781587010278994346006) (lf 14832853205) (lf 14832853205)) (lf 3522841) (lf 123151745187864))) (node (node (node (lf 79174032212100) (lf 8412697168098940895260) (lf 79174032212100) (lf 79174032212100)) (node (lf 1432179319744348190) (lf 675614717875765256) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 108203214782563847118798886) (lf 8191291226307494019142) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3285391)) (node (node (lf 83418980732527781374738436) (lf 1117018059967332404) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99740291233317385788735498) (lf 7231844329804901122060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203773485231) (lf 1008892087766876188)) (node (node (lf 4228112411) (lf 8855473099850629562452) (lf 4228112411) (lf 4228112411)) (node (lf 14698569923) (lf 972891878654083092) (lf 14698569923) (lf 14698569923)) (lf 25233924200) (lf 1035947767908483083)) (node (node (lf 1400995) (lf 9371999957110039068772) (lf 1400995) (lf 1400995)) (node (lf 140202833862875) (lf 882793494874718240) (lf 140202833862875) (lf 140202833862875)) (lf 3260721) (lf 119852807929880))) (node (node (node (lf 385055) (lf 9371972895929856196636) (lf 385055) (lf 385055)) (node (lf 1507488) (lf 7674566185375712411656) (lf 1507488) (lf 1507488)) (lf 7584161893) (lf 3473785)) (node (node (lf 819742003734659206) (lf 1026920777310191670) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 182524299526156) (lf 8781541968785162420236) (lf 182524299526156) (lf 182524299526156)) (lf 1657386792259289136) (lf 123151745187847)) (node (node (lf 53328528777241) (lf 1035953265466703958) (lf 53328528777241) (lf 53328528777241)) (node (lf 9003002017000365523092) (lf 7305649325995941199894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310257855) (lf 1053967664244621323)) (node (node (lf 3154468903) (lf 1103469878763061256) (lf 3154468903) (lf 3154468903)) (node (lf 1585320401457250336) (lf 882796793409601574) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227975) (lf 1080987063388209176))))))
set_option maxRecDepth 524288 in
private def p21687 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f22fec16d017617f26a8c3c502a500ce019807c9a9f0eb40674d37895234da11ec103047a324a6a6c40f0ad934b621e8d2c88cb0c741f9446388c611942964d4b8a6615b2147c3c70ad908f611b823d051b0a3c146852c9a93051c2b64d478c8a18ac1cf4d458506324a6a1c42f089535060138048822b030408a4d3f84d20272652c179194934f627684eb1a7710d425144c989920272652c211194934e619382ba9a6f10bc2514d099a12061269ac283064e0ada67dc283056d008601082aa8d1b14bc2b64689847205d60ba81048d0f07b42b64037806e327a061c1750186041a342c423191d19f62ce804883b70a0c156400383ee019c2f0800303b519d605d819a8b6f16dc02446738c7a0fea338c0eb078e053a337c1f90cd3028c01785e08cbf02ec1a141db83ee076a2f0c0630bc116be03185ae8b6301342d8415f8406057a02ec30f19f50126024805c822b019408a411780ca045a03ac06300e90ad602782b48233019408c40fd809603f207dc04b01f5193e19b82f885bf01a416f41d980ce0762322c67d0cdd18fe33e864e8c4719f431145f18cfa17c2305c67d0c8917ee344860a8b871a242e140078cea001a2dac6750b6916a634285a88bd717ec2f545bf8bf616fa31ec63f0c7918be31f862e8c4b18fc312461b8c7e186a308c63f0c21181631f86048cb319a432c46518cd21942307c6690c1d180e33486028c8f19a4323458d8d1a1632329c68d0ca51936346864c8b97197c2e5458b8d0e162a28bc6730a2d19ae33885168b1b19ac28b40078b1a001a2c5c58b000d348e05280491a4534ce0248155014e043c014812f1a4534be0aa8d2e9927015c6494c9d81763272174c07105d11136298844c85d701c417542ef80e20bba0e1c05503850df6299837c820f014c083410180a60402225c5310895114e2988452889f14c422744518a6211421c0c53307010dee299837a86ff14cc1bf45638a5e158a067c06d019d04ae036812a8573015c15c42bb80ae0aea698c54d199d329e1458ca6840f015410341838b92060a691cd2300b934be03280bf025e0452696c43b00453416061810380a6040a2eec0a71a0917560b4810580a6041203ec06b00f9076e2ea81da8baf17742eb405f8066014402f4d2b82da102c0cd42bd80ae0af22b8c5710ab934a625581f28c67131c2c445f98c6617e267ac063014600bc03a4c978072325a303c20b09dd16be0518cea837b01340de40818b5e02022fec31d0139174e2fe86870c0d0bb603882ec8b5b02042d680fa82bf057c03285d28cdb0c741fa4005845600122e9c0c10456341a2d4c5a9010116c62d881bc83771a24336851681f3029c6754005809203e431985d3037600140018cf481f301242d085bb01f117de32f85f68b57001c04085ab0b15349e061805302ee0402692c0c301fd348e68481829a430d4c1e583a09a3f0f2c4e041d780ce075a68ec537079a17ca333c667030d346e1a88ce88b2b165430d4d1986960ff268bc5370ab532be34786298d1218a233dc67d0cf5185634486148bab175465782129a2b090413c4d13832e09f2688c541079e15e2687c473191d1a2e346868b19c1343618f809c81ff014c0ba823901fd342e34285d48ba319d42e84d098b92167633a859c9a0b01346824d07809602042d680fc9a0b00a402e45a58d0e1692681cc830c8133c628b8cf10c81340634385d699ff065c13f4cfd806600d40a845ff8cea17fa67dc28107060ad207cc05d000203e22f0c075042616942eec6870bb916e633a85b88b5b16e433a85ac8b1f163c2f04cf9848209fa2e0c6870b8116ae34385aa99ef02ac0c186678102199c2e24cf581f201742dbc5b70d0a1662679c5c70b671a1c2d94cf18d1a19aa677c0ab19d533b634786558d1219522d8c5d30102163c2d84ceb842602042ed86678d0a16a22c9c5930ccd017e058805e990b32142ac4c898a6e322265dc4cd0b0917ce19d84831975165e2cb85f299d30da4673c61b0aba16562ca868099cb05fc1fe4ce38a7211ec2ac4ce18a6e15e22f2c6890bc9337e2a282b3070d31be25b8c6e99bb153c29782430ac51586297856099b714dc2ae4cd98c2e0da266bc5430af117b634685ec99ab0fec30a86890c6d334e1a983a099a303dc1184ccf8a5e091c2b1466f8cde145a30bc67d0c2d16f62ca85bc999b184c313c68d0c4d332e0cc809c999303dc5d74cc7832e107a2c8c5910be208c2662c3871987184c30fc68d0c3d33062a48cbf81ee0e2265ec57509f61a2c34686609977156465cc3fb069719ec33e863886830d04045834a996f0d3c1b34cb5801a007c1544cb384d6094264dc28b193532c655e82c5156532be34285da995b021c04583ec8beb1a142fa4cab811602640cd42b780ae0ada654c091012a008a653c05706420ada652c32b0139328e0b683ec994302dc64fc05100bd18c634286308acb14bc2b24c9d881a0c741a44c9b80e20c841744c99882615b264ac4050ad90fbe038828519290fae1f7809907d5325e02880b900bd325618c82e899270c6c15b4c9185ba123a647c55b0886323633c86438d12190a645c2dd074932262ad8c878aee321633b8c838d1a1a2a640c53b0ab9033e067812a98ff14f42ae435b86b60d740114207834e081c0e14c7d879631ee1a9839e98f30ccc63bc2b305a5) (ReplayFast.packedGroup 6 0x363614282a8848b091439d806900c60a646b6cd6d06013616063868d0f212bb66c287691b1a18ac30b829915d93616034806306660a6417d8d6d8c1a185c576ccb70e9d09160ca879500ca01a4031869f0ebe09141e187690ac70ccc6c7862d0c1e0bfa122c69f0ebe06543ca837d069a2bb43a7862b0a820f5431183890a46031c3c88563018e1e4435e80f7048a1c926adc62d0c1e0c0234fc3bf06b20df2063c0c70cf236a2063c655018e356c314806500d235b43b48d8d0ada1474299869f1b0935b62fd8d6c818f18a42fd80c71b1a35b43b44ce98c2a190c220851106cd031e674877b0f1a17ec063806900c636e439d82a1060136e631485fb00d2018c576837f052a0cd417e4db5869e18541b34ce99b5219e432a8ce91b6706543ca806900ce12b42548db30f1933a66d486790c5233a43b48d8d1aef14c42b64ce99b5219e431485fb018e33a439d82991aed36b609181509aef36a433c85fb00d2018c1804ce9832a1e54032806900c62bb46c7875f077e0dfc14a833305f5285e2fd86368dcb36746d840c79b06285c372875f018e1da406983c50ada14cc66c873a8dcb1b9450bcdb51aed1b9667480c70ed20ef42b6869f877a1a7c030806500c61c2c12b86e51b5a048c50b83b5141209a413383dd00f202726dbc1e304a936d60ca87950a6e01a403384ab0f1236c432b867b0ab211f4258877a99d3034c0ca87950a6e0d341ac8ce90e7536ce3c48db1896e123a6d7c42f093936b612c83bd024609446d5c51f0ad9031e063806900c636a433c85fb05fd170e1e085c29b53065466d87949b3b194c3044d9b8c2a0f3c6c5c63707f5170e09183b482770d2c2ae40c7818e1cec06981950f2a14dc34f806100ca01a46c585590cf219dc34085e50c521954641863d15da04ec1d1857907fa366c3af825902f61b941df80e101c61c2c091814f0772094c12882190a52087c113802303560b9c142878903d635bc228877a8277031c39d862915da170c06981950f2a019403183c9079a0fe43af813b077e36741da4d8b832a1e546c5832d032a1e5429b855d0cf219dc32a8c830aea12cc279878d1ab614026cdcce50d79363e1e683a295db0194034834d06b22bb2063c0d3018e18dc30a865506d20db42888d9a818f034c66c875f1b1e031c6c14cd980ca01a46ab835119b218aa6d3c4ab0ad9031e1e083f902f606543ca85370246053c01d80c70ab9366e14a806900ce0cdc150878d09221dec2568d430f11031e06981950f2a14dc34f806100d2019c33c86770c2a195464183690af20d34288825907720944063821f00460b9c24887889b1f0ff40ca87951b170f3c3a74d7b8cf215726b8c6370c72185433d83690a1a1572219c4330862008a6b1c359076506560ca862d0cb2358c6b88d8b0ada1e242988d7a9ae3065431686591b1e35c43bd4d8f9b1e065431686590c5619ec034806709521e24248850b1b36357a6b1cd631b461da26c7cd630ed2363c6d1c3c51b05363e0ca862d0cb212cc6be87890956362a6bec06900ce123a1d3c5190ad906560328069032a0d341d38aed874a1d7a1d3cd8f1ac61da41d381950a46160c26384d31b1a1a7c030806900c6019c1af8aed05d60eda576c5230b06134c26a8587076205c404e833f049a106c6aa8aec832b019403481950e76355c3af8d7d0dca363c6b18769074e363434f8061076a04746d385830a32368a6d3c4d509a602740c7833f0835369626a809c832b14cc6d1418f832a063c04e4da39b1e358c3b48d8d1b4312bc2b64d9d82461b926c8c4830ab50e9e032806907920f7c3af874f06a60e9a6c7c78d1ac61da46c6806900c6019c6c7875f07be36441db83b30a46161c2c184b31b3a1e242478d938cb618446c94d9d82e208446b187690d3e0184034806300ce137404e8d8b092e2bb405a8d55083536466c8873b1ac61da41ef8d9d1b42160c24a8d8a9b4301a403185190a6a152c3c8855d0cf217ec18082a10ef6367e254856c9b3b01a403387891b3212cc192848f09d2195c108867b0b0e14d46cdc54b0aba1e426ccc26b0b1136463c68d910a6a152c3c884830ab6365e33c85fb1b2b01a40318d93866a0bfa6c8cd630ed20f7c1ac83b30a66161c2c18211064a13a424a856c9b1f019403483a506a61d3a6c6c06500d20ef41e18d858ebe355c39d4d7583c6127a6b1cd630cb618446b6c06900c636126b1cd6d0f12358c03480671ae93606217844c9adb36046b68d8b84d615b46c4c51f1b0f078c1274d8586660bfa6c0cd6304d61614263878d1b02360e6be86e49b03019403483c707821cec3af8d571af235fe307862c9afb095c3854d6d9ada35de257878c9adb358c6b68d769af735bc3bd4d7980d2018c6b24d7780d2019c6b8877b09521e246bac48f1ae712cc6af4d719ade12ac3c44d6f80d2019c6ac4d6d80d2018c32d8d6b8c2235926b4c4910ab2359e33d86569ac7358c2a587910a6a01a4031855d0cf217ec32a8d5b0f1a359619b82fe8aff15fc1284d638e9e152c3c885350a3214940328d630ebe34846b0cd610c55358e3a78cb30ada048c1df86e50e760d3c2ae86790c2a0da406b86bc9ac319ec2ae4d5f84d616126aec31d067e02726adc06900ce12b4253877b0f12356621284909aaf0d441d2431180d20c442d44d5580d602cc04e4d53807e)) (q (ReplayFast.packedGroup 6 0x2d442048c2d0ee60d2423d8ae10ecd393e04a80851c9e0b1c1648b6916c62db420483429c9f01445258e4f185a0e5c5244e4f80a229242048e35148d39361d7898c9c8316542ac446f812a021402883f716ea11bc7208343148d39061fb846f16ea015c0288e411c4a2ac2724c2c1154d3916216844c9c830254042846f06862dd40288abd00a22dd46168e41154e0b0455f4e3f840600125e2c095010a31b463a8bc5069111be2378b75012a021402b8e3f1c8a0b3c7248e4b86863172724cc2d00ae39047128c409c8b015c7128c609c7f2dd404a808505860b2471f8343189d38fe616846f1c820b2404a808516ea0d0c636446f96ea0254042846f05920d0c5b14bc5812a024c570ce1b07e511be5ba8095010a015c570446b88de14842354ae186862d3a56ec085001201f2098cadd178a04c45704add826604bc56e4b759c8a0b4471f8c2d00ae0e5c6324b1b80ae014c5ba810b1635391e29b85749c8b015c71f80511c7a2aca707c19d1c1d38fe6168e3e9c87005400484ad055539061bb83989c7f014416282c7072e2b0a70dc5511c3538f661683969c7715b471bc095002a38da71cc3bf0ad938de25382ea9c6b015c0288e33949a0b145214e3180ae014c0288a5f058a2952714c4ad0895389e21184409483015c52082c7059a2d0a520c05700a2290c15f8a408a9f153c1218560985b091c71380510ac238a461682c7058a2b12717c0d906d938a604a80931c5138b60288ac09c53152c1f94e279c4238a47134e2b94b204245234e29812a024c1f94e27848e02540428343186538960428095068530b602b8c2c9c4715e4339c6730d2938862a58dee9c3f0f04091814c9c3b04340878b089c37015c02a84cd08dd1b2e135827c8d471b2c3514e19878215b270bc4b108a538562a585609c270d3c66f83fb0c3e18d2661c34f1c22330c6604e1181b21c2a707c1f90b61383610e82509bf305bc0804c91833a08140de498d850a0ba205fc0bf0262045a481c04305551bd629d853d0a6a240c37a897307be37e237ac53b0a7a240c13986f48fab063c6fe46f58a76143429a853d0a72262448185850966135c10e898d049e09440ea811319163244368c6590c591a9e35386d10f56036442146d181aa036c3ea46a78f82207c06b88a68d471a8c35480db0d4d1b2e37a86cb01b21b4237ac0d701aa1bd25dcc6790c86110256bc0f715ae2eec1798bb89c17152c6674e09899a15442c14e078a721562702c29f06da186430e86470bd61114701c513044d380614f8dff884a11026fec3c5083537ee2a98df984da161a6fbc29b090211026f9c3cd1be614442868df5891633b42ba4df3879a1d7c6f44df1853e33a21b2c51106ca11126f7c2470ac137b623a842308820be46f5c6110c913636226844b008a36326f4c3cd073d379e25a842b091534ee038806f1a75199630586649bcb035c3854cbb8aa232ea6f1c33509f53786038806d07820eda6efc54d0ac1377664185769bb70f2425985889bb319ac30d83669baf128c25284a709d9375625985769ba706d40f74dc180d601bc6e04dcd80d601b46e64dd1877a066a6e7c425088537361e28197029d372e16e848a9b930b741cf4dc786a20da2668c54919a137162a480f701ae0e2466183688ce30b74248414b80d6005c005806d0ce2052a6e1c56b029d370625781f28d0701bc03581f28ba714f42e945918b221a422cbc5970461174e118855d0b2f165c341430d8c8a1a4216fc4c70a090ad6314863707f90a061868281056a174c16f430f80d20c3c2d44dbf8a7e15da6dec16b013936ee0b6809c8d171a2c33b4db9884a323a6d9c47d1b53111c646cc8d0ab5368e21284449b2b081c0e7420984120274036825495930bcc1788ac89b0713f4657c5930cfd2ed633c861506d1143e65783a0846b2ecc5da8457171108b6116850f04691e561668ba882bb0104075411582ba04523c8c40d06850826037820901391e3625783468b5b012c2d647898342075a3bdc19f03ad175e0fb82130bae075a083c16f0192041a158c32105611da612c81d5049d1d7e31786950c5a196425b848b0a1615d23a7c265043a093a39dcc830ae91c9621184428e170d3c1b4464d88be1934320427b869e09ea35ec3cf1a220ff42b2c63d0d2909ee68883690c2e1a42122c2470ac903b61e1856c81d303b400680e8832b12dc2bb40c79b0609143bd875f018e1e440ca879500ca01a43858769079a363c315862f0c52188c34a863707fa05ec3a786bd06a6344466082590e4a090c13d470b818e1e443bd875f071a1af439d8cd901b21c2a3bdc0c70f2214bc1e0856d0ef61e340ca879500d2019c25587891b62361632d86111b292bb61ac837a8ef70f0406387910ac714bc6d042b185160af2122c1950f2a0194034806305621da41228aed0e760efc2b1875e848b0ac412280c70f2214bc2b684b1095e0d043bd878d05360cd462542b19b46031c3c8852f05621dec6b6c4b10ad90ac66d180c70f2214bc03480630ada12bc255878d0f120a6c15842fb895a1422158c33505f509161228d6d06f20a5406387910a5e01a403183010c12194c15882a30ef635bc6d3878885630a541228d6d06f2010c15582b11b0935b614a806900c635b439d42b180d2018c6d98d9d06010a9e153801105610bee17d8d9d1add) (q (ReplayFast.packedGroup 6 0x2540428013068503f60fe83108027039c000810f014a00a400980938cfa1722009c3f701ce000408780a5030a024c096801300ae000407380fd026204ac1de813305aa32c457b82cf15f90b5602b8a0b0ad903f60968adc81cf015c028800115360b5455980fd14fa039c1828ab1081e014402b8a0314810c161fb805100ae014c52a8157017a042407d85b90b92021400480ad070a0612131c3f916e9057e03381a10b1503f602b80511566014c52a80bd012a02142b880fd06862ac207ec05100ae014c52a8277153e058402a8a8f152e07e411580fd0b7617e4131856f082202bc1828d0702be018c537813f14710c160288057140602540498309065e0c141988ab5155e1dbc1f883a91c7515c6028805700a6295405e8ab3032e104602a805700a22a3c0298a5501260214695819b156a09dc20a8163152e2a7c55881f9015e08ac184869b1a0d0b56028805705aa2aca1bcc01500120f0c15442d580a2015c16a80e70002014c52a8a03002a00242b8810914fa10442b684b105560de22b8c0e70ae20f0c028805705aa2ac4501856d066a1afc7218e3715460bc45574385825a04cc03e8a3885ab039c028805700a6295400085ad14fa04243578409156a0e14028805708122ad419682d50d860e342b8c6a900ae014400a800905520a6455142d580ae014455b80550d7211ec24182950d761afc16a846b1c36180430184b30d92320c33f85710aed16b60288057082a2aca073c05100ae2a6c02880571566091c1cb4001812a021407383430b5a00041bc4bdb857e29f21bcc05700a20d245ed8aa28693309c55682bf157d039e00085ad06f2015c02880e706922a8c53e841517b72ac41658ab6869301441a48a7b082a309c556434980a20d2420a82c115090d2616082bf00a22afa073c37900022f6c2d680e706920f240bd841b148302540428da10689039e0098009081e0f0c1e280e71481309e1628e48948301445208a4697b7014400980090a6603ac4fd4bc5995e13ea3a4c05300a2294c1608a5e8b3f0434684804880031d2416780010b3e015c5aa459f8e9200ac16782cd00020de41a4805700a6004c0048bb318c2058c7128ba707ee2f94052810d0092167c2e58185025a03925d3c4151c491d2600085ad00ae1d245a1cbc518811d2604a80850686015c2d6800106f22d0c0298ba70026002420a8bdb021a1d2435c86c3071a03aa35cc47b0906120435d86bf0d7230762568bff885a112a3a4c5ad0002015c623469787061ab2000c2c9058e0b0c1a483130b5a0de404a808500aa014c0238c4f17562ffc1a18163070610545ef810d0d2e000460e45ad86f20d2404a808500a6005400485ad05520ddc3a482c705922c3c5b1838306861054356810d16411d26028801500120aa41bb8375055a38d47168a468b5b015c02885ad0e922d3c7288a428e931d241bc4b51897a11722d6c3791c4a103c63243798b5a0054009800906f20f141e182a901ce2d421bcce2506f12d4602b805114922d441618b4886f316b402b80150012317c55386af18ba0b341bc8c428b5b11bc0298c671c7a0b245e1834918ce389471e82c3059238fc7298c53184e32c42d68c99021a2faa71fc05518ca2ff271ecc6700ae38f22d6c313008e058c1c1869b0003029c0fc85a90b5a1664000804898cf015c0288ab3140a2b0c1608e2d155131961568e2c96d30b245b44c5f80ae317c5a882c716bd317e0288a48954f015c0288e3f154d2f8662182cf18c92b8616182c918a51d9e712846e8d5f015c0288ab288df2f8471f8c5e86932b841a4846f0ece319c16382c31c961abc62884051895392e3b38c6708de0b0c7298e4b1c7d394e1568a2a9c970b24161856d1962314a71fc2c9058e31b2633c46f0ece015c727834908de1d9c6338057080a38f65178c65059e310c716c56d196302540428e430689319e02b8c6298bf015c7274c4582c200123b3c46f0ece2f8602b8051154f32c4561468b8d16345a3b3c34908de1d9c7164773810a02541a28e4319291d9e0428095068a10140288a0500ae2acc2b68ac31c860b0455442ad802a0024299853105591abe00a800906f30de4154446f86922b8402b8051002a0024357876708122ad456282c108de2aaa3b3cae10d5e1d9c3b98aa7057e0144556874986ee1d22553c7670d5e01445708abf0ee7014400a8009058a0b042378aa68ecf1abc570805700a200540048ab10ece0b2c2378aa28ecf1abc0288057156d1abe1a48ae100ae01540298767059a0b3c1618773071a311462f8c01175a102c5f080a5021a055c36186ad0a76156433b8c830c3e0e1c1a986af07be1b2471f8578988b015c2048c668ecf2b841a4876708121dcc1bb8057188a31041648c4e988b015c1638bc585a2311a3b9c013001203aa3b3c057002600243b38c4506ee03aa3b3c2c90ece0ddc62a476798aa1d2600a8009055111be1bb82a8869338f4725846f06920b1c1648749178a1d9a1a4c46f185a1dcc02883490ece11ec5614349812a024c042805700a238b41f98ac31c360d24658474985661d22725ce3d00ae01445598e53012a021402b8c43059a392a729cae1012a02141a1801500120aa41bb805700a22acc727cc5d05a23192570c05700a2393c5218ae1169e39461688b5495c3393c237805716a60254049808516aa) (ReplayFast.packedGroup 6 0x9ee4688823115623bc45d827b026a1af2351c6450cad1a6e25e8dbe8d2f0e9c2c3467d9af6185432a83670a221242326c1b503e9183623f8e008c0316242c38551060917e62a585868bc3095c43745dd8a6e14f444f45cf80020272051c0a30bc1004e2388012800b11cc00245bb8a7e2d422dcc29b1bd9000e0518002825f0cb4097405582ce0152014c4ab0051057e026815e8b6f0b2461345b395c22f822d6c4b71be516861a78dc480bb013c02e448f8782123a208c3bf0821015e0b980568b3703246fc459988e21c922c5c4a91b5d139e0b98d4e86f312ac1bc44e585da0bac1ac828506fd123e09183b68753048c1da852b04a90de61d4837887ff0cac105809c86f30ffc0348063096212bc1bc878087ff12bc3cb43a9870a15ac032806900ce0ea427283c9095616641d1876109ce18243078c830c76162c091859b091e0cdc1ff817b029e07ac03c8bc717920c8c3c6459b87920f7c3ce87510a8215e412c8d1289cf0ea4034856b00c6139a2ccc3a90ad601a4031862d0c1e139e6bc82ff091e0cb42738599083d15c619b83fa89cf0ea4273859b0e7d13961c283a90ae2123c6bc860d0c12185c31385a10b5a15ac03280690956139439f82a11aae1d8409183b5069a0d9a2d6c3a91af2183c2d0863b0c12189c19b856b00ca01a42d6841109561e746c787608b5b1b2c0bd84028b430ea42c5459f8a4a093a2b8c385075215ac2b884190b33065c2c5c4ab04ae1b9a2b8c3a909ce15c42c585990952166a2cace110b2a32022cdc06900c60cd414c82ff0c1a185c65b87508b3301a4031833505320bfc3068617196e1d322c5c06900c60a84180860d0c16185c1b68367044a0d922b8c4ab0e7d139e1d4838d095601a40318799066a120c17f855f0cf61832272c4b109561dfa247c4ab0ed90ea61d484b11b0a01a40338d6f1b621e1a1d4c4b100d2018c03383a91b261242237c1971bf9104609180fa880b149465943a980ca01a4033851108561094063855104d616142c384b3091e196c308862f1af20e943b283df0eb508fe10e823e870b01a403184b109561c4438383799ade196c308829b06010dd62a68dee869315446af432f885e12a4226431189fe32bc2af430f82f61002182c3250416126c27442d5865605e42c083f0855b0a846d141bd87860df20d1c47f08f2120c4ec412f858e098a019c0b1006503fe1de80fb86b20ed2054c4390045025629b8c850ae9021606480fe80ab05046e8812a80a70f146d040518346070a023c4e50136139a014c1e303e1005625e85770d2217c431f822f0a26117a009c4230e4a12f432640098072327a002c53908462ee42ad400180120004002805300260b0c5d482c7008e2eea009c05300a2296a004c0090002001400982c9058e014c04a808506862ef2009c0510002014c0048e250025002600080050012005416182c90052103c029856d19622eaa014c053055a283a00ac00900a60144000800513fa353465887488013014c02880010012004e7188a58801300140008053058e0b245de4001800a02a416182c7059200246278055174e0004054810b000a015400a80010152042c00282c9058600a40048055017a10240098bde815300040028055001203ec084805106920cb45d380a9058229ea07dc055000a03ec00ac015072d03ee0048055000a01441a486ad08120e0c55582c11589039e1a883668153014455f8ba71509005634b8c2c80130154156801500120aa415583751ad9029e2e781bc80af0ebc0954013814a011c2db801318a9011e156804680ab00145538055000a0b241618c53000a1d9c000805502161a5c02b82c31ca61dca02bc0050586394c0238c5080ab01540288057140a001405380511502001455e82bf025e2aa43598379083d029e0238aa905822b0a02bc005154e01540028095010a0d0c028840d0d2e2b0202ac051000a00040848a8100aa2aa415f8abd01a638942098381062101560028051000204245408aa700a2281465882d4808f32c404a808506860de42b6401382c60e0c07d4005808e039c02b8013000a02540428c2f05a20c14614404780ae30ac009c05700263084009832f000a000407380a901a6015c72783850216029c04a808500ae01540238c0318b207e42ee85990f220c3c6314385802a00241f7869f05510c3e0b1830e8153015c0298bae802700040738005174e004c08582770026015c02a8385180a31846118c3d03f202a4622438580ae01541688c01183e30ec0fc80a71889004e02b805300250cbe00280e700ae2f845d382628623065c3514305882a0d0a16ac095010a32641a1426396860b341678c6080930b3c514400580ae00145e8800101ce001402b80d3163601545e785dd0b42163c0fc80a70425004e5d682d117650016009812f01ce0b440028001014a00a416a8048825f0fdc131404980ae014c5d94013800a004c073800100a6015c5d68157017a043c052802908de01242cf859b07ee16cc06f83630721001600980e70002043c052805700a604bc1888bad179a055c0298057175a01546008c1f060a177400285991876342c1268789181d0c46000812d01ce0b44099805715ba2bf2182c05703f2080c0ff8c19049a302216ac1570b3d04c60ab80a50b3d004e009815700a6015c0ad8bb1142238942028a408027)))) (q (q (ReplayFast.packedGroup 6 0xad615a8c7c9d1f0f341e787de8d531aa4746c42509193a2e61483889d130c8c1f64e879aae3a16368848a9d070b7417c4e81866a0be273fc14d029e39f601d80ea9c4b38941dc4c87990e157273dc29906d939e604c834287f30fe417f4e778136082c73ac3ed0b1139ce2a885849ce302641a34e6f985231f2736c32305d9353e25b8d4e9cd7189c0898e489b37366c65b4cd585320ccc66a80e69cd3091c13f4e67879e1e22731ce451cc6158201fc03f02a139961a983cb1981398e022842d05520a0c0e2846c9cc30b746f34e5f896a272272ec4b70a8615d272dc32305d534ae14c8cb68bb334ac6578a9e83af03646e34007833e001c2ec81d69cb310b42274e57895a391272ac4ad08a538061cf8e010749394e1a8829906660b741b382f91ca3183c30c4ce78532339c0734e4f8532039a725c537079a0ccc65cccb90ab939261a88c8a9c870cdc71fc4b709f51d2614c87488ea30b743a840158a860052117c21b0a7a08ba71ecdf3049d38ee1e78cc2925b14dc29e8539125938de1918d8a9c6b0bb41918325183138c61a98cc09c03044c7004e2d885612d424648958a7a14ec44a4e2586460fca459c8b311960f2c45f48b3879e0f344594e1b866a2f12684c2dd1a11383624188ea9c0f0944129806f1be538061e484049bf301b403782529bef0cac6514c2587f230926f9c21f0442008a6d7c3c71b5d10162028dbe9bdb148c6df4dd1841616126e2c293004533ce1f681858656161206fc0df19e606126dfc26b0b0d36be1cb837a9b2714f42f94d8b850a0baa6c2c4b71c8d35ee0e2856097530f2c5d48c7c8ce7150433985749adb0b742d64d61832609f26a7cd831a2d34ae25e847709f50ca619482b69a370f1c68cc4ad1aed343e5e28d169a130d4c1ea875f073d2f261a98bc89a0f0874139824e99c30a442254ba181ee091c5d04c298c4618aa300c6011851323629b853d126516c610285b097730f345dc4c858286094a61ec3d5079a25f213dc27b1879319e19983fa98cb0f544bb4c5f8a52093a62ccd190ab909ee629827a98ab0a6c6224903877e0d641bd869f050a240a629c533095e38e24e2c9c519c1314612381cc8aab130c2aa8ced1b7d311e2568500988b32346ff4c418aaa33b4616427b84f630f61768319064a141a61dc31905d930b6261853f0ae908fe10d81bb1af507060e0823e86cb0d941764c2b81ae1f2a13dc4af04f530a6135859e8cfb19f43244c27879e15d2611c4230a72343a296c21b0a8e16321c3c63d0c4a186c2a0834f079e0e1a1d8c3b10a5930662a5858298130c046f58444980b0cb4259850487530f041d448a186ca0baa2aac42b0986122a11fc555047d1dbe01e807c8d8711cc70346a38632106a13dc27b18021a5e0f881f30a1206cc05a807c8cfb186c1b6427b84f60d9417582911b19124e1de856c86cb0c64361427b89261a5c60083650cfa124c13d876f03aa300416c84251ab2095c32b884b0c1637da1b2c49306ca1a5e1ba8c048b730ccc2dc43658cfa124c13d81d518020b6460482a10d2e222444585370aba19e430a836d044a157433c86430c2a0d941b346978926095c13d467d892609ec600867d04ae21e233ec49304f6300433e8257108519f6249827b03aa300416c867d0d1a0eac520837504ae21fc419887704361a8c1a788528cfb124c13d81d518020b6412b887d0cfa21fa249c26b0d2e161c1d5840484f7075416c849304f622ac4588d590cb21a4c60c88af0d1a0ef41d588a51482228460fc4b30a05228644985430aea0f3c4504c1985b207544558d590cae182c190c4251bed09ee6008c19104623bc1508c1f11da1a341de88d111de208c16c83210c6e09ec13e817b07fa0f3c45d427b84b209ea610c31905d5307e150853705b235ec190c5fb0c2a0c8260cc1d505b230266ac86570cb6182c30882a1055a0c040d5807303e9124e16c88a711c2302446f868d077a2334249837511b1124e46d81d50986124c29f86590d2615d4607c3cf116d302647088db03aa0b6433ec537053219f2602c5090a060c64303432186da04e4180428b85160c841754c038a560942600c3c10a3b048c28e4be1836a07c25e8c52504a9167e2cf8586979f095c3694bcd81b633623b0c76119112f261ea839e978f14f441e434b87fa0d2c2ac4bb9879e25c25d6c0c501c92ea63148d8a974f007c00880ea96eb130c4cf4b5187aa22ea5a1c21b044d2cfe06c8d1a963714f42ad4af787aa22d2570c0bb029d1a8e215853f0d452b7630d8648958b0a44553c28508951d4629b8d610ea12a7e23b8e06953710b4233416f82de0326064812a952f14541b4460184d61802547c47d09f929061328e0c94530c942754a1184ae2222505c6790abd271612c811304a11ed612b887a8f3b044c12c8645043209423cbc6550f23198c27d478d867613ea3c4c53f097a15d23c3c25710fd1dce59f84f716751dbe12b88468ecf12dc26189c48ecb036c06c87b48ec312dc26188e48ea30d446f4438786ce0e1c15f83fa8e930d446ab8ccd06cd1cfe67486788d931b244e646e784e63832364c3cd135d1b0e19285048d7f339c1b646bd8696157a351c6a309251aee159845c892710ac26184928d73191432b84908d670a7c65b451d876a14742b646af896e3222356cdb1096e1aa632c86930aed) (q (ReplayFast.packedGroup 6 0xc342bc4c7387821a32628c32305d11b0e19a829b08c313ec332844082d7118462886c310e6091c734827903a605ac547c0b703351b6e14d84408d8711842588c7310da1184257887108ee12f436e86db10d636041208c890d8620c412e825b151d360643584af1b0221c2639c461095e1184438837510e614dc639886b08fa345c33c867f0caa164c255886f1d4312dc6228eb71caf0bc427d4c7390e215bc1ba8873095221bc25b834109060cd46398eb11dce3b4c0cd4d818a6e11f468b8677190612ac13c8ec110dd31460d584b110d63144436837510e614dc6c08871053636ca6c0cc5110da0dd44398537094e21bc2128ea498a33144257887098a3108c29f8f1f08e20964647887310a3091c13c46df8612059475045bb8b2611042dd82bf09f5118678c867f0cee194464186df06ea091c436853f1b0221ac2118e5708c221c4792869a88c30dd44368c510a0606e425984610566214272bcd8110d606ac7904d81848e15842908f1c8dbf15bc36f8f2310d6395c78c8e1b0966140c43881b5096e36044374f2584b209e2791cf2310e21b7c4398f190cee320c33f85930cf2190c7938f291e492a3e33b8c830cfe164c27d8e471e2e2a3a794c4b71e0d3c9e29b86dd0db606ac2218dcf084221bc0f18d750e9e12cc41884fb1c8e15dc547816504b63c5a792c02910dd3c8e43985371e3219dc64186790caa142428184b30aee096413e80bb0336059c12981d503c63a3443746df90e614dc78c8677190619e432a86df00023c8c435847308fa21b443885090a0612cc26284d10aee21bc12c8e8d03aa3c6a791c8730ade3c8c72bc871036a395a791c47710da10b478ec1b50899395e72b85090a061134229831f085e13bc76d820f0012073a78dc25304fa059c6864f199e3221ac78e81ab1e423c6c4394f218dbe00041ba824710da09e413f825902d63c7c43885090a0608446864f1f8d36340c2cc4f1d83e23c740e688729e3b3c644358f1b8902345a78cc1b503e207344398d17089a10b423d886c839b0dd4123854f040e073278bc0af061233aa783c4250c8e196478384428f2f1e5c2454b1f808a2c7a327c64f1ca232da6dacdb519b530be22d8457185d335e3218615088e08941b545918a86164466b4f15885e127a789c4c70a0503ee1df80fa9e2304345c14f0f886a35d2601c123180515fe2928523024615fc2e14f0d817a0d541c44f0b85b21272784c2c3189d32be657855a950b042c0848a84976b2ed42ac4f079d1a06ac0ea81f09e0b12bc2814db59b6a19e2781cd7503c6317a6bac4ab1ae9004e29f80129d770f0475d412187820482576c3bf15d90d9e1b3862119bd3c062a58583042217e277fc39514493bf61ba84e89df713ec6578ef98a76156277bc55109c616121b3c61505320d9a686c0bb1a193bd60ee82529ba316141058dd104a603340954ef383323bc26d2c4d31b493bc6138826f01393bb67768eef84d6344a776c89b04ae20da775c3cd19ad3ba603c81f49dcf022404584ea9da7025c04c84ea98eb12b4631c5311d892f560368071077116ce2d98aa91da62b0a560cc7518c60b24560444b895a14c40da8e45089a10bc5ea42a388620a8c2254ee588a6113421882a897ab3b145ea4ee3832e3542770c35106d53b7e0a9814f018a0572767c023023e381a73cc06d00de095258fc071163d34ce0bc825088cb11941db412182423b3a612c3f3076d2f760438e7897ab2d0476d850296f330945ea4b1f850a008a540ca81163e29240868b0a95032a0452d810f16f12a06084810b15012f2e5ee8aa918362d246998bca852714ac29482929d53021c7544edd842213ba769c2c115650bae1e0836102420bac654ce5b07710bae1e08ed3076a0bac0908ca89db304741da4b418a123b6428145978a6e165c66d4aa195422d0276dc089011613ba76cc31f0685321e29b8c868a1b14341b34e8f8666100a550cba502162a823f0ce8f0fd60f543f047e98fee0f2c3f44ed7808603aa76ac3c50d193aae29b8eaa9da70f041d94ecd86663b32768c079029d3b3e1b083b49d9b0a646254aa789562a9c765c5311c312a9e0f1842f0956128c24f8325154e0ba269fc2671a7d3b2608d82529d8f12ac762c3c50ad93b0e03c81f28ed31da40ca4ec184b2065275fc54906a60b741ea8cbf18520e7a75ec5370a7a24da75dc12307710a4e1498df29d730a0c15c4209867a0cfc1044eb7884a122a01bc1d1006e073275ac47513d93a7e74f8558997f0f5465f4eb3832e33e2758c6af04b209f23b4c7691d1932fe1a98cbe9d5f048c73f46bb896a1aea702c0d91c091e4632187909d5b065c7344eab8a82150c4824e9788ea3a5a6eec3531bb9143e2a083d506a6143c2ba4ea981160fd274dc4251d35374613a8dd1049d1b463688c8a886f190c19040a9886e02a2753c12304a13a962408c8e938b0f544e24ea3879216224e2c6790cee18a464189c507413a860fd80af19d53a7e6f886789d3b01cc1804ced896e3974676848c91ff14ec29e88fe899b1334281423f8a7a08fa74dce950c5537762a480f71bb93a662a4821b0cd53a2e26a8e5f9ac202726eece8b074135fe6bf82f88cc3377433049d38a820d4c1ea850f0af11d9e3b38e5f13a53a5e1ba89a89d2b086c2a486449d27044c0a646058c0a1922748cd031b9d) (ReplayFast.packedGroup 6 0x3c010423583fe07643fc87ff06820a6c23f8335189d07fe1358cba83b310b40c5419d96361f3a0c5c1b5096211320c4c1731a65061e23c86ba82b314cc71c4155879a391a08bc04306f5040665b834f198903fe1a98dc881fb12dc24640cd8762095202bc4ab03c6094c1278529019a015c25140c18656045205ec3c706fd02c623884bd0a7e32f2050c06f0416343203fcf1f103101d602384e90656161a02ec31b057500be1c68cce805b32bc27f400382f60f0c1fb853300e602840588137005a0ddc20c805d017a03040a7856d03b2000c01780fc800705ec13e810102f6107c20c831d01420fdc0e2826b01fe12bc25581e900ea061c03f8157022a000c013c0270145000e5288a570006298208ac21109d501d60f480ff0142171c2d2811500ea07dc0fc8027151104562e6858f01fe028410940c1814202c4016837700ba02f41e1813707ee14cc2b6802f018203f2017c0a1005e01d42d185a71a16172c0c3807f02b205540ab84570ef62e3c1268ba482032a740868b9e81ff2a640868b9681fb3c4454340bd817a02fe1e18d4a817b02f41fb81370142062c2e385a50b8201740bd83c3005a0ddc20f8419016209fc13e826b04ce030405f8cf5172e045407e80c5031102fe2e08377017e093407e8115170503060218449062902fe03981ee817b0f0c0bd802d06ee1064299841f063a15b4689826b196237341b980bd1d763aa469f40bd878605ec0168377083e010c29982850616367c155405d878605ec01683771a4e1062016c0a1016205ec1e18117005a107c20c804f82022a02016c05d014202c409b802d06c60fdc05e80c100c606742048d35017e166c0be804f02aa03fa027ca6f14d229cc0278307047208ec5358a6302b2080c33340bf87ee296405f8155149e07641798a5683b30c8c72640bf8142061c2e385c105e6295c191898d07360ebc05f8a4e833b017405080b1026e00b41b183f7017a03040ec819d14b9076602e80a1026e0fdc0ec8155030e171c2e08d2e83b30284058859b00ba0304016813707ee29dc0cec15b01ff03fc0c34117814204dc02e802d07ee062c07fc5c70b4a01d2060c3f7014201740168137021e024e049818a80bb028405881370786017407f817b083634d4060815502ae06742cd81ff16110306013817b083634d469180c1046903fe1e180a1016205ec02e841b1a6a38cc52340c18b3629040be405d865a05ec05080b100e63b8c09b829507ee03042cd81d9071a102407f846b030e045c2e485c51476292c2ff863106260e0c1ed885b07b214dc1cd855d07de19fc522860300ba11ec16b411781fe0b242cd81170f5204660868b0e822f0b242cd8d4508b62c3a07fc59b1a8a290c5838027026103066a280a1016204dc1fb849502aa061c2e385c10182045c07f8b5307de125c5a641178202045458340c1814204dc1fb80b1092a05540c385c70b8204641b780c1022e0e6c1f7849908122da4524436f86de28ea08cc0a1026e0fdc058849502aa061c2e385c1020203fc1f78119093312641648a4b073a291224ccb6d073a2d72080c3c3081205dc1be835d0201125e1ce8118892b351451e8b1305922c5a235c15b02ae2c3222dcb6d07062d521b7c2c9161d08561cd812a83b30f0c1b741898086039207ecd25196205e405083f716e2115c0258157031217242e385cd0b8a1674680858f1a820c7453381d914ca01bc6ae82150932125c07e4215861613ac07eca7101fa29e20ecc06303ee07642d48215090a12e427884eb14f1115e53a810d16e10dbe20c84e706f90c56155801f01c90c2e18c8d8a846b043470e81ff858e2c1a0cfc00d092906765898b15058e28f20bec177020902c60bd80b119f23c52099c06700ca2b6a058c17b0786002405c841f01620ddc771841b1a6a0fdc1b18f1d0392072c0cf850703fe05f411a813302ae2e645ca82c5172504ce0318133165e2c8c5998b25165a0c1c0ce84590b6104ce09980bd030e2e645c98b7d170e172422c85d1192108d65cd80bd166905f60be8235009a07e4185836f062a2d5a1b7c133017a19bc5c2431596ca0c1c2d7430b83f2013418a81f9009a0c2c09980bd0cde2dfa185cb4f061616ba11ac23506de2c9c05e8b8886df07f40278315862a16ba11acb8d017a2ca20bec46b02ae115c1b784f7046a05f41628b8a846b11ac58382350266220a1b7c15700fe2e041b78b0888af055c03f8b8516220dbe099866882fb116c27b888302fa20320ffc46b03fe2b2c22b836f02ae2b54568c2c515b12b2e5748aeb058a2b9a1b7c36f060e0c54581445795a62b2c57d8afd15fe042427b845710190dbe1b78ad116022c1427b845b101a042456c436f88b2031c70782c515c507fe5778af1058a2bca0cfc17b00123c740e580b106de09f412681ee81bf067c2eb40a783fe029a05ec0bd01bd125600f82aa86df05ec1e180090172107c20d837706de14cc2b6808b078609f42c08ea9077212542724f1d82f609fa06fc157021204cc01680de800712240014f198f7e1eec1e787ca82d305a40a64035806a03aa78ac1050206021c0068c9e9da70c5c18583fa9d8312a478a415f8096013411940a782be029a752c4af03e10f4625f83d10ae9360630a8e108d0b0ed41dc8323050a34fc70345798a721a12148c527076a0ee41488e5a861b))) (q (ReplayFast.packedGroup 6 0xd8e1b185570729158e3e288ef10ea15ac2b1487590ea208c39d88ed0a5e0d9c2b680ed077a22ac07488c501ae00645a88b66917f0a9c5a445638e76158c47648758e763ab4476473b8e7621d41b38e0911c611ec29c83c3077a22ac46282991c82039a43ac367095e38244718dfb113622fc0c888750f8a105c45d805d020a0acc66448bf86ce1c3c389841b067a0cfc778827c90eb11242b6473b8e76217626688aa8e770a6442e436786ce23b426688ab05321cec1f2885c8e771334455829906ce23b439d88c507be21764778db511751cee26688ab05320d9c47684af0792039c3098c830e7623bc60f8e468e771e9c389870f067e12bc6d28502899b12bc05f4367895e0f2445d824508120e344558367099a140447784b30e76184c3598cb711b60a5460e473b8a821cea1b3c8bb048a0e34455834f07920d9c47148278c2a34aa22ec42308ea1172361c6c318b920762588be0902320444f684c313e5204625b84bd13d120364f889f9096a27da3c8c4b70f2237fa330c66109f51ffe25e84608ff703dc11947e980860ddc65a80ea8fc308340e140a78342029a368c2dd0da2122a3ebc4bd0f191f3e210850b1baa127a335c0e306ee37122c1c1790b02160c0a7832b07eb048c1fa458387820f1416a42b78aa20f8c2708582851b0a3415b45a58b4a19ac06b80db0f8519ae3eb80d5115118966818dfe8c0f12dc74645a98aa2161a0a8c14f00760532020c041007a0542248c6071dba093a200c0c502550e96062816702550d261a485a904ae22fa1a4c4010b520efc1e187e106920e5c3e782dd06a61fa41e589c908560acc2a287fb074a044c520891d01ee0e2c31086250caa12440ea8255043219aa3fdc545056618ac311838b01ee153c48e47e986a603fc31586290c4618dc66f8ce513910d263fb834910220d4c07f8c2919bd1f861e18375072d10062d483bf0786273c4d8881513220ccc0bf83cb06a6100431b86390c52188c6908cc10226290449947cf84ae232a2d4c88b078621d419983bf10d20b745d4885c8347068c2d4848108f6275a2d4c1a30f9e27821f0c3e10b511f3e21f81a31d691f3632185e51c06110a3dbc9a716ea26823d6c4af036607d23d4c4c70b091e9e25785088993132c26445bd85421102072c55f022216f43404011803e0044072478f8f1e035c06c88248f1f212406a88ac8f171e2c42080d511451e2e06b80d910391e0e03883231b750ad61e582b48ef7223406a88f08ecb05cc74446c3858e0b3455943a385ba1d7c1d1446188e2108c23046bb85ba35fc07f466991c611dc4754667896a11e427d464d86a62712318c0f70b2d17fe25581e3094508461088dbc8ba3011c27683250945173600080a08b9712ac0fa45c98b06148424e45c78022327a2e2c3c306fd126e1468c92860b0c9424d830505da0eac6d0415380f2054a163c5c515520b1c62545c5857e0b0c55e45c180a2074a2d8c5a30fb916a61e08ed8811b0d4c04645a795922d1a17bc2f716b20bd456742f785ee0bc4566417184aa05c412745a58f5a211406c88208b471d946158828813b06ac014401b87e2006c04e43f383120fca2cec2c7057e2ab22c7cd8d054d13be19b840286d30d4406b83688017002c6e084ef0b1e11ec0ec878e8b1f3704277800b09021e0a277c48300151296258864c81bf02bc06f44678a6212b464c850888ab09dc6fc41f780d601bc694408d85ba3a141cf401b81220234038806d1849002e005809100360ada0a5c4ab1a750456292852908cd009e69e84a08017045438c800b04ae1baa005c12d001601ac0378df9029609dc22a8c0b18262bd40fb802688ab0b2400542638592098a08ac06f00da2f446f740199a9a1422005c0190015020e216854d08da35ec722401980d601bc6e9400b8106002c64f8019022a11542a7858e88ab153c3c942ab843a39e200cc1150b3a16a4155801908b237bc3c94019811e0244037806d003213bc2d185a68033023c00c81c300e22a44036806f0b4a2a4c22a878b0b461292155c2ab08b238843c942ab811e00640e1801b00160b041558a8c8b53149473c45a78122023c038806f1bad1696544848915250456037806d17a201bc03681150b46119a08ac5a51b8237e4048808f00e201bc69e84ab02291696037806d04d6094a2d1c52904a9167600d800b055601ac51c8071155e0bd4551458f88ea1e122bcc35305ba3a5432b848a89af135c0ef8e3c89af008c0948e06893312c46bb4497885e007c0f182211aea34dc12a832502520ba224ac06f00e234da235c47f0d85116e19b880088af1edc3e680db0f4d1126297853307290fbe1818deb088d0f6e0918a40804300843fd43d9816a0c641a243b1844a15e21cdc19708310e0e0f1874e86e733c4220416b82d621d20edc5310a660a9a01cc03903b50dbe42580d9104d0d263f087e910050c4e7488194860f10d424f42f3894e3c4a147c16d02ce10120cec4b51cae379a010c55103b21fe40ff87ff04720dd4400847d0482067433f8d5f004207643fc84b309ae3c1c3fe42898a660a3a141c4d7069108ee1368278847309ac13c423583be0952010c23503fe1ffc0ec87f9068211fc19a8021008601143df8bef044a2d8a010c1d9046a0aac141828903fe1ffc0ec87f90aa211fc25587fd08ce109425986c2801f) (q (ReplayFast.packedGroup 6 0x10f40f0849e8cf7058c78b466983c634a2326c76713950ffe03783fe8c77021c738463995ee235a245cc6513810bc6178848a8c6b09ac1274605953e359c71645f998ae30342448c4881b71e3c3d880db0f8d17664f889f908e227922e0c3bd07ba0eda2dac811101916c60f18ec089cb0a8433e85bc8023004427245af8b56108c67845ab88ea108c36d45a3866e13fa1d0c1b51caa0bec1d081f48b3b168c2d8884d01aa22c22c0c1af0366008a2b1c78b0fa6036c3de436f8ac60dbc06b80d5115d158e3ed87b301b61f222b0c77b102d14765908a8516f5135e26b8bd309ea2fa226bc4f909e62f62254c42f031511760cf837e885314f429b8906884f3aac2a48938882f0f2c19986ba842302ec1084349878e0d22207c541184d0bae162859c803b0074175430f812e0c3a060c58101810f96120823a87af12bc0fa43af877e358a1d6c4a91a8504ce0318132874302d46a9427584ea37421c4c47f1d2d0bae00682ea86c7150465f430f84de39da163c5c103a109b61d7876483070b1c3618c428153038c07080a882cf1af467241578e7e157a07ac60518f102861e78e2280ab12bc1444031806223ac05088ef01ea23b402a88d111760f3c2a085f281eb028447788bb006223ac02a88d1079e0cdc1fd86351906399c07a40a182ae0284476854b079236fa0abc03111d60284476841700aa234401888eb066e0fec31d8593014223b42a58d730f19039629585231b7e0eb465940dd81ee0392050c0a1117614ec02a88d1006223ac19b80dd0ab21a0431e83fb0792366206ec0311c19028645d853b00aa234401888eb0966383419d85628063015446884af117600c413e827902f602846b0818d0f8a03741fe86390cf6188c64088ed048631cc44d8e311189037602a88d10e1e1c4c1e483cf11de36942c440a180aa00c413e88bb11a21c3c41180dd07920f3c47784050b12167c0b380a10f4d037602a803104f209f40bd88bb11a20ff431c867b0c463204476824311361f142d08cc111560d4c62988c4806322ec02a88d104b200c4411826b11de0f3c68886950c7a33943e24031895e037446283c100620f2428e403180aa12bc63988ed18a622ac09688bb0062234206ec8bb00aa23441e580dd07f60cb43d340dd91760d4c02a88d10796096431c86350c46320c68888ef04da226c66087c4815b37c45054031869e14ec2ae8c590cf219dc34086150c3e18f43858cb707123c341fd803102ae042406e80ad0b6a060a064c50704fa0cb41874055819223b4123805501921584476405591760324476805506c623ac2a5854d11de011c4718d39097a11e41598c6881930d8c02a83c90e1e1c4c06488ef07be0f941f188bb118a14ec1a98e0d0ab619e431483a1022609ac129827d03ba332a1d2cd830ab503261b18e0d01910bf61e28cc682df0cac27540f181a63a4a064c36311d601541e48095097a238c34582591a2e1c3c3898d1303b2236c13e8407081617e40648aed0d3e010c00884d681931c3c462864d06fa0dec00883a50086381a02dc2bf08b9015602a88ef019223b429b87c510ba0d8c475870d0e2205bc68b86790cfe19dc32185fb0c06164c30f84ff09f612fc260840f11b637c445583c311760a6c36d82d70a22109c214805900b603c41c483d507ae23142d78d6305b20bf2207c85d06c623ac02a88ef019223b42ec81d911c505be1b1840f0193032445d838d115605bc413866282df0d8c475841710ba01540b788ee882f11e407a416f89f612f407ac37511c503263e2805506c60e6c41180c911da03d41e188ab01d2035c1ba816e81eb03244768cdd0736208c3e28419032203d445580e901ae226c3e288bb020a03dc58540f58832064420b805511de03244768cdd11361f1407a88c51176041407b83d51781032602a885d06c623ac47780c90bb2238a064c7c50736208c02a80c911de14dc2d5841703b2236c2fc80f5118a1f1441185370b56236c2fc8d170c9a0dec0de804306291936295864d117517e629b88230f8a22ac06b8d17176a19e428886430b7916ae1e183bd115623141a880d7176903261b188eb048a0324476439b878a0e6a209c4bd0a7e1982207ce0d11d903d6576830b1ac503c607a80f10b5505be47788eb11c6011c25e8b6a819311f4209866880ab0d8c47580550bf20f0c1e283bd081e22ac41188c50f8a035c6e386150cf2032419a88c5104622ac3e280e901ae2d845ac839d162a05bc6fd8b09113603dc45d45f986c61cec4768f01183217e418f8efc8bf3217402a873b11da22ec1c688ab06c623ac2fc82b711c611e469582990c32180c63b45f988361cec47685f90e1e1c4c779473b8e7621761b1833511d51cee39d8dfb11351cee6cc84b30a7a0d8c4758e0d0ac72f146c8405586c6015420b832d117609ac47585f90b1216a447684b30cd23bea108c31f0421015602a86ca8827076446d405580aa1f12064c3bd06c623ac71a82ed11da0adc54f88e280ab0f0c45583bd118a0d441e2882306c6035c02a8e3505da23b415b866911c614e45da4055878a0664064807d001a015420240c9878a104c1de8dfb113610140c880c915ae22ea1b1c56306c61cec70588ec86c70d8c42e4367895e03b21b1c7c506ce158c70488e306c623b445d834f1a56151415986130c3e0e2c07b854f1135) (ReplayFast.packedGroup 6 0x38421948a59d3e229236fc4b71a9e1abc6c286df09f524062d5895c8f1f240443c40db81b61e3c3ec48c5866a0c0a0b4c105020e34140b446678f56095c3e0412584ae00c202dc4b500b6199a00bc01702491d9e6f08766884f14ec213466b878236b200ec01f00390dc61b8866a8d0b2f5434240a59bf22312049c0a5012509d604b8274830f15140c3490180163a7c423404380860aba42cc26b00e906fe424870b10b106a60df81a891d701cc181435d93c611cc4f741bd820634141ae81bc8353077c0d4482782fe35c427747ad84d616a2019c0331b291dbe421870b10a51bd612b883289d70c7c275448b9772122a32fc53d0a72247a229c07b0f59049e0938453076e14ac0c44453824e0ee2092c01f001a23ac44d81dd024a173a13dc27b076d0d0e29c8342841b074c0e88051041a09e2222c51108890e86532827914e614221a1c53b0a7a2402151ce510601002e0058343090211ec1518a8111b2346c1d042a388f6120c240800b068629d432f89d71252279c29e86f5096206d41518453054a0a5400e89a905ba157433c85fb1d3a129237ac34308f6120c528865f801601541a1865e8c6312c437a43678ede07c2005c3430902120c23d800b13ae239425881b50316114c210829514ea24a410d853d12be37641a7898880170d0c3188367095e0d0c00585030a120cfc19e8d1311c63b721d0c4af08f612041d088d88cbf12bc1d0847b09022922318c65f0c611bd654381f48cbf0d0c2578f0513623b6c5a0463186860d9e1b385b7895e0e821b3c47b0902292a1a4c34916810d0e0ec83670686120c2408a751246201c46e821b04ae21ec0cb8d1304b2260c31886cb13c51386754841a87e31bd475e436783b20d0c2408a4f0686120c2408a75124614f4413800b06ce278c2a8855d0d0218f41358dbf1dee161413e83c9100e13841478ce511da21ea1b3c483090229d44918c7f0d0218f446e825710f60ccc6338a67079210444d14343904e14cc1b381d906850d2605a81f284c7098c2db8aa305962ac21a1c7a71e0a133c4138c53095e07fc240853300160d0c6d08b4117ba197c05a80b907e209f40d781b303e609241ad8463069229dc5608a61134e0f2c4c3434994ee0d221a1cf05099e1e9c1eb80b50685296625680be904f07644134a5781ce231a413ca750902120c52b898312ae248c63f88270cf1295e0ff8a570902120c4ab8983100e165446e4a578902295c5388cdb0cf21a0430a863d0f4e0cb478284d1095e002c53b827d02f6236c2018191031a25dc3fc8de510d5295e4c38a5914c6165452b4a71914e095c42184af00163c145388a771513063413e4a8780f63b92540c48308f62392113c55d0cf218542f28a97044d29e60ae8ed7089d1dbe3b781f294ef096460f8c86854b002c229844d054a10ca108cf050f4e084413c4a7584ca3452539c21104fd122e245899694e312cc26784d1190e173c12c8d6094d7159c2844a69833e04aa08bc11706f9299e29b83cd197129962b5850294c712044704a618902270252cc48112b5295e240880a94a3095c44142e584ae2382170c3dd076611bc17082e51841138e27184e10b9d070613282410381293e24189bc94972364524c25710ed10f621e887a948f21ac12b88cc948b05fc2774a3d8956078c7878ec31479290e7878a3d89b2136c45d8ec90b9d1ea626285028c670e541cd459181ee0f542c8445d89b2136c2e740118022396a136c4c7094e1ea431985250a4209b412840cf819e04ac200845c947700a4018407580ea161251cc6410ca63a32505c26b078e065c0c9818d141604f42028cb304a614941ff858494170df4291890693f7064c0c68ca307fe048c12949c984d607ac365813f04a527162c38df70b09240e0c08cea8fab240c1d7418f8faa063c2e780b51aa1073e02f81ce93633bbc4c8c26b1bf209f46b08991031a15fc4688584932309ac6fc827d1ac206344688e751267162418e8506920f09ac6798dbe87bf039430083b2860b06642e741e587be0c12000c00103c91b0e00086c287ff00041ff469f80021a7a2c0c0010b0102a600080a884230004108466b800219aa3c1c0010f051f5600087d48993000426448ef80022c7a476c0011cbd10ce00084328037000400d48eb800238f2471c0011de1236e0008d0c8d0b000434248d180023692462c0011e3523060008ece8527000414948bb800234fa104c001041122ce0008e8a915700046f9489b8002381a43ac0011aa9063e000818e8bfb00042fe485d80023292011c00100450d6e000835a90471dec6ba480d8cca1e323e9c47d015916f628885bc8f8b078c62f85fe8f63300c75d478b8a563aea3bdc0011a5909b6136849c860b36fc28c852304d616a42c4859f080a0ef418283b28ecf00041d485c303be1a7a2e9cd910906386a0c3c42b030d03ce07981650ba51d96255849e8e7f043408489fa89cb035c27243a588ee0e9239dc4b105110e9629c84b507491c4e25a84fa8e23064c76841e58a561a7c0f28254807f010c01f470f895636ac6db42eb87ce03ea097c12f157e3c24630412f825e0bac55b470d85e213ea31cc8b30c722302214c53b08511b0e1ad837e8d7b26fc4f289e113ba16b44d2469f86c20d7c01143258bfe0c946ba467d937a260c1e789e2887b095c46e41e18956))))) (q (q (q (ReplayFast.packedGroup 6 0xc8412b8eed1102215c0f284230a5a0d4c43141bf87fe13fa02dc55f0cfe164c33c864300b6095c190888b05a6220202dc92d0abe19dc641867f0b26194433c86550c8600c46228d6f125a1ca402d87090dbd055e321815704ae16ac44141578b562392002c03f0abe19e430a80050d4e011c12b876e808f1a9c453870b116d00160e780470abe19e430a867f0b26190c33b81bf000a0cbc29c8257065e108c39282230b1a079441f400582ae001432a819d147506fe1f881be808f073c02341bf81b606fc12b844a865f055c12b832f1089055e454830902ad011e49680e9007e0a9c01984ab008e134417286a716962dbc28e84b70b4d13462ac86790c861d82019c1f5006607c20e7c1cf1b821e9c782833f067a13441bdc5cf04d2039e6fc80e704f9073e75283d7040e073a18ac37d022e0c541bd47619be20c8448041a9835e06a2142c3bf05091d461df898885c710ec1714473865627ea008c32300210dc60708370876311cc1d8472f83da073a269c4d3116502862a080a08ac704b42b147298b5623a2393c29b1bfe389c4f5471d93721e344eb44bb83c6015c2cf44b984d6077413e828f10ea134c4994311866e157c188867f0d02164c31e83570f1a15c427784bb0972056c48143e187822572170cdcd078a0b841f046af8052211a182c64306091a161268dc287ff14cc1ff467b9af21db21cfc511073d05c625581e31aea05c422e849e8c9b05546028a668a1b190c27fc3210061138605688ac88a712dc386444b9d3e22b2219c86b10f6390c43c43ff895603b2197c2a10a1a3a7a140c5ab05010c2615088a885cb0b9443f42d3897a378a140cc6706660a6c19083cd079e0be414082d2860b0a8427f42a981722d02148c05508a50a1e65683fe84bf293c20f422f9bc63a04102c4b31e1502f6293891f0179075e1e184e0828f38dc576403f94ea00fa073c191060900fe54b873b152e00fc29884b1050d03460ea8604807f03441978aad01ce2a5c01f8147096204b4549855f0cf219fc33b86810c2a19542c98c830c7a08140eb8d4f1b0a1abc25b81fb02ca35f427d81f104be02bc18481d50bee36c404082dd0e39075e48e88fd113e1cbc396891303ae0d5a102c0310e4e23e43948c8d121e246459f8356828f23ec497891b126e1d4448840e7955a2a5c4c8844a81a32a5c2588289152e12c4298828701ce13c4549853d152e2acc2ad86770bda12c40ec881d03ea075403781df00f6051c22785270a5210c421988c1023e096453880d101de08c410d80310ec218144744147952614f42ad86790bf60a5425881f500e62312073ca97096214c41438a97155a2acc55884b10a6215b4258844b03ea01ec039881d00de0764549853d0ab619dc2f68149028e051413e82590492039c2278527086603440778231043600c43b088f281cf14f42ad86770bda19e430a85fb0aae0a5452b80e7043608bc18083030b2e1a2c644815f040a01a4196867b0c9a0e645bc42878ada07d40a386ca807f12c41e08ee902460a44227803f050a0aa4143868495672a9c54b4aad89622ab2558c201152d2ab66318a9681cf26d4073896a95471a7c3424a5794ae22b2078ce4901e2371a54ec1fd0156056c6754a998332132254bc4b103ea20740ec8032952b09ac13e8cab051e21d2285c53109250fa61f485ce89cb13942858e9e95270cbc0054a9180f22b82546c985134a03fc4ee4a8785ba1fd218ec31f063a162251cc9a505ba277226fca391b9d137626f84dd0b9d1f6649e87d91cca2512542ca851229252e74f894a950b3a7c47b46ab8d560d5a427c78d1bb615c216fc4a705bd21061378ef6907f213c41f835310812a060bf86810c7a13ba427c351069e213a482ca81120a15144954a818a8e15244c54a7382f609dc75183fc8ba3122413e438f854e0e3c1a085d0893b387471542e385c6137424e4a7182921262531c57b18a21272528c559149b19e4321829b088d1f7606f84fc887302b43ee41a9887206a21f0c3e10b9d292e4ca881901ee24e24a9c813102e12dc40c41198232294452645d18ba215ac62545d98ad60a642ec48a182460f041af82e7077113b6044808b09d9176623d848112a515ae14d829912b101fe40b880f00fe20221aec35d0bb10eee1da83bb0ad622824edca4b09061204403435d86ba11dc23e89da94c3347c4d349579c4a0ed24aacbab057e2eca2d3c29912ad147614c895482331474087811885ef0bdc2d38b4494b72f7c556810d17551e565dd879514b5297e409881718de2062528ca8514bd0846108827e9497205c23f8808902b1f9c3fa83d51031174619a89691d9a274224fc5d1093d1f965f58ac3021a2f0a33acc990ce908466e082108bf31f943f883d51029122604480970335098e24485f90586292a097c263025d122655d8a9509122b1a527c31d0831292e6348c5b09123042524c985134a0f544f249ef932626cc1ea89f88cc312dc330417582ea05f42c3445998622fec22c8c3890072e8c5ce84f717210a161ac8989050a0ee2010c0211005279e05688928b7b0f04091829089ff16f466b4357866e1e34277857109fe3b4c0fe815b19ed08062588eca800f0d5c6b78eb71ab208040034453895a114c77249b1896e378a4d4c3bf1a3126261ac8ca901f5257e2598e7292bb0074757491f81c6) (q (ReplayFast.packedGroup 6 0x2a46e18711029a07ac45d825503420c9c294821f06e20bf2054c3ff0166344c133818f1cda09641e4868b1b9a065c12581a105fa075c45d8429064e156433c86430bf61c9c0d482e50152098c14a8dff066a27d20d0c0b31a26099c0c782690cd9063e1e281230e220b82007c0b31a2605c4133826907fe37341e2846f0852156433c800f063622ec0c780791522034c12681ef03561f340d0400f82e20ffc059841108de30ec1cd82891b9a065c1e280ef001e05446e1814d03d61fa4149c29304a9003e059839b0852156433c85fb0c86344c1ff846f082230ec196824b001e1c9c172cdcd035202a4771826300e60a54181400f8166344c125824d07fe0e6c21485590cf2190c133846f09d6104461d8289078a065c67f808504b23734345800f035202a4771826300be0a546ff81190bf102a6054837084c737341e286c300f63b8a007c429087e02cc52881ab03de017c39781430fc2046400782630bf105c607780b31a26096413382e507921a2c2af86790c8605c46f8832112cd05c66e684ab1d8e078c28f851b1d8605c2172c0b30aae18ca042cd25010a0532170c35905c103be05980ef132202cc77780ef8166015419780b3095e155c1cc836b037e10e4172853d0436156433b85ed074a096411880ef04221e9c5a0827701721f921d2c4af1ac22d021b5c32f016612bc5a08a771ac10cbe05983119a26014c13482670a3e08243d3430583c63b0a172c0ad11f90816210832483ff096478f41cf844216020b3c155040a37a20abc191153102ce24080b304ae00140d5889514a102ce24080050356055c0598167039e07fc00281ab107a20c461188350aa209ac1418cbb0b0a20dc41c84b3101a373a0e7c0050356073c0ffc53d14a1073e0d5882d0a760ffc6dc883682cf00140d581cf02ce14f42ad8c8f0cf210941828846839f00140d581670a7a308c0e7855b0cf20c141418844839f21341508da882cf20ac15084470c92186c359882c82af02cc414816708fa055c4124167816620a440d853d000a06ac0b381a19b7200c20b3c0050356308c14188208167120400281ab149a345a046c2d91bd1016e1ea808c80670a841b54005800a00fc02d80330342291c0ff826b0f5a0a0c13e83c900160a3c0cd80b30cce07d40b3837910f61b8418888788343001401f803300b6291c1f2865f0aba1a0431e826b047200a413e8489195629cc54a83d709d1055e179800a8067073c02d83e5006621042a88005050609ac3d68a950b0a09f41e481ef096605ec2af81d50cf21a0432a863d1d1a0ff42f08030806700cc02d800502ae09ac014823904fa1224655855f152a13a434081ef0c7a075453981a104ae21b4438860510dd068646788d30c0a00c20abc05b1d4a12e41eb4033801612ac019405b839e00fc0ab82e502ae00fc0028d170cfe19dc2c98c8300b6068438388dd0e0a1b7c51d41a184ae068202dcd170cee320c0ab803f000a016c629832f095e1934523432f9186095c42f416b884a12dc23541578902001419783a502ae095c0b5888f0dda1bbc01483111115055e1d2832f000a23cc46b815710510e96197805b074a095c0148a751d4a314c445883d03aa21a4212853d05ba35a21d2c02914ea00c42ee8c54867307f4677432f800a0cbc12b833902d50cbe68b867900521432119c4a70f51055e2af8a810f95016e53a81cf00b60014119803f04ae157c33f859302ae0b940d0c0290865055e002823300b6095c2af867f0b2605ac0ab81a10fa621320d0ce430fa61aba02dc005046600fc2ee805b0342233446e87c1103e1a9c41388a6834311f406d81a11159016e2ee8005046600fc02d855b0d0218f419788cd0f82291440f432f807e08cc02d80df147508ce197823304ae00fc2af86790c2a0e94353876e874b001412b855f0cf205ac19c830510990ce62af86810c7a19fc3018679050317ec3218280846708cc197c00b094e140c262803284671774002803f0ab61a0431e8233119a1f0440f817f1d1d08ce2ad867f005212bc0188f0709663c12002ca75000a073e014800a83430a8435f4005834200140e7803f046610f447f83ff0ab619fc33b8593190617b419c82570f5620cc37186e110a621e410d8cd10dbe096419782e4867323fc2ad8677190619fc2c987050e0e00c436f822311c10cbe15b884101cd08ce00282230342073c19783ff06720f0c299856d06f210a42ad86790c86095c1198321111508ce2ad8677190619fc2c9825704661a8436f87ae8467095c2ad86770bda19fc2c986790bf6190c4d886db05360cd441b88570a2636cc016830301ee19bc119433984ae0fc42ad83ff0cf210dc443432f83420ffc44a8c5500610686002803f034200a4197833904ae210c3d5859510a50ce635388a7113214f414c86be865f0cbc1118257067214dc5e3433984ae156c33c86430f1e109436d432f8062037c111c2b7108209ac07340df884a17740df855b191e12dc6a786790cfe19542c980fd01be13ea0dfc0ad116106860e7803f00b61ed40abc257015a212202dc8dd115a209427287c6800b073c01f800507fe016c32f85590cfe19442c9843d0342095c43b815710f106862ac867f0b26194446c803102af1c4c25a842b0c0a0e9419c845f0342175a02dc1cf000a0ffc2af86790cee190c0ab805b037e) (ReplayFast.packedGroup 6 0x29d4495825904ce09ac4f8854306e227640d089e9032a1a3c32a881d03aa03f4210818a834312c40f181a086e309ac133879306e212ac0f1849f0a52095408f836b11cd0dc64f6826b13e229d4495854304b2239c10d89e9102210940ca868f0caa06ec75b834d05b2239c12b82dd110a3aec4d54313832a1a4c2c986a906261f74330414184fa05046d0436b84ae22121abc5470a7e24e219cc25710f90cbe1e7867286430ddc76b431992aa2ef2112c2251d720ae402e801f02061e5218bc8d308e22332185ca75000d01ae42e806b0b050c2649a800712450bc60058c8885d3162c64d8a9a85cb09340a742d78b1600c2169c35307aa351a11dc24304750ab60da803e852f091c10841638016353a022c071095a0a5c562804505de0ba4045809902c501162568045075635da022c4ad055a113402282ad895a2b14293842f1cb60eea022c4ad158a38a4022889a852f12b4146842f075a0c644c689a90b1d0a36610830b19c108fe11f848b130d0a166db85290bfd0a062128c8b0da218ac316860b0c1e11042798e8284c711fc14d8de30cca111a125c2a1055a06ac3d38f051d4a0f5c19684b303aa01cc7468d9d060508fe2458a6084070a3424d8202845b2c7453f810b16ed089615d82b90116171a10fc7731655084e1e18498840b0f044ab4203864e106a0fcc4d717ce2fb427b8bd683ef28e435e41d788b6205a0dfc1d51c5906be4c58d2b12c106a623c82d2834310bc24f419d879e063e1fd85650f1105c623c841282c7129c2648500823f10ec08f877b0b0201ec2e5401388e21c9425e8f1f0026190432182031906198c3c484fb09fa0f4c78b415f83f2028a0aac2570f6504761cc856b117d040625b857708fe189207ac3531a8d03be14d80f50b55037e1de83dd0d46170206ec53f05660f3c08040ad8666366a055c2a112d902a678c85710f7d013608f8254800f120400340218f4e1734782400f9d8622ea003c04d001e03bc2af86810c7a19fc2c986790caa190c05980ab000e0a24255826b0d9608e44e4817b031a02a4056884f04d615bc06f84251b9e37fc0ce870d004212cc112858501ba15444bc40df8ffa25ec06e80d30cd6241c1d88551138502b62af86790c861a0431e80ab01660a2425586cb02f63a3c0d040a98152213c48c84251bfe0674386895f122d02a60bd891b125e29cc20184251bfe12cc178400781de003c2af86790c8619fc2c986770bda01346f880ab0d0218f430f8655016609ac3658df9015235840c680ad0a7a086c0af80df109e2504079894d084a373c6ff82dd047e06b414b800681e7137478140df8fb2253a056c8fb109e23da055ceef016501362af86790c8602cc0268289095613fa026c00f016603bc2af86790cfe164c77789e70a7a229427086810c7a17ec6f885711af2168c3c684ef0de60c5c54e400f815a03bc007855f0d0218f433b85ed0cfe164c33c85fb01be0474079857109de168c6bc878d062e056c0fe80ab042633ac2ed804b009a1cb42fa8261045903ce059855f0cf2190c3bc80f30642273a08ec55f0cf2190c05987a101e60c844fa40f3895600a40f1817103563b0c45d8205088502b6077800f01be06fc2af86810c7a19fc2c980b3025a02b44b587430e8a254447e857109de168c3c6835704360c5c079833881f3048c1ac82851b5d037e68b867901be1a0431e867f0c060a0206fc0ef001e037c0aa81a91a2e19dc64186790bf6190c059811d031e246433d876b043606bc3458c890b2e13040b180f8835f04740598d170cf2190c33b8c83031e1dac2fd867b1232097412d80f99a2e19fc2c986030a6e0a6c19a8de3005a0b5c25f80f8831f07dc0c741a99a2e19dc64186790c8602cc3b8818f03430c844e5418f895600a40f181a902e30f1c01481e30cd2361c3e281b3035e094c11088ef02861b0a0aac00f01de02cc06f83c71a2e19dc641867f0b2619e432185370e06234c37f87010dbe00c4255802903c619a40d581b3035e36cc22182950f9e1b0c12c8c84823b345c33f85930cf2195429b8ea081bf037c00780ef016605c408e81548153048c1e087b11d4e02a412987110a5607743c185c2823b345c33b8c830a6e0f44340863d0cfe164c33c85fb025a37c419b8e430ae213bc08e8a67079205ec34c873d00021cca0aacd170cee320c29b80ef02aa09646888e9f127905560778d170d0218f433b8c830cf2195429b80b31be223ec0aa8963084a311411f834d031e1a2c77583c90b8625120c7c42504fa05ec1fe84030ae60bc20aac1e31e06094c259812302aa25120b8cd170cee17b464186790c8614dc059843f150a086c0af8171034212ac0fb802903c6063c0d4c1ab04b21f3c22141a19a2e19dc641867f0b2614dc74f87370dbe25320c7cd170cf2190c29b84ab0052078c78181ab1d86094c2cc811b08ba252a0b8cdf1129d059e340863d0cfe164c33c85fb1af20d5a08ec7d30b4635e43c6857109de063c35540df9a2e19dc64186790c52190c29b80ef001e02cc27088a501be00c401481e3095607dc0d58ec31b6616642218309084214443e78f0f02ce096422e8171023a094a0c7c1fd07a6240a000c1230782170c0a880008153048c1e080a882e302b445140a984a2088473f400f8166344c6e68197078a03bc0b883ff0512099c007818f1cda))) (q (ReplayFast.packedGroup 6 0x48c0f180291b6e04cc01e88aa876301a403180670dca359211ac23504d6039411d86e90afe170c2c282910d9508ee12b8716846b08d4022852f070a3864366854b0a9e36fc0ac86f107921bdc2d086f8846b0de42978e1904ae08ec0ac86cf0da61a942a58dbf0792330c36a422d84ae1b72112c3c9080a20520deca8911d9023e13385d080df0e340de8225175d009e0378071011e02440134177893a08b2011c023115608d20b6c16d02ed0df675584271329045e2738117175a0df21d6c8bb04a10e860b68a8e870f0a64717430588ae0c1441580d910350e0e0fa868503dd0d2606c87e2850f09641a442738aa61b9c1398d071bf605cc143858482172dcc53d810b16310dc630a8ce9196e214a174c54d05d103ce21780f30ec9022613588590d961614044829103350d5e0918356869311fc1a4869a83631cec53c4163892a06c2081c48502c502b614c80ac81df11d407740cb8196040a1a1c4831df10c5e1a18904836f06dc47842ed8a42298a148c19708e50a362db81b5052108be2158dca839b05ac46a82ad051905ae068829711a5034606888cf06ea08ba068c0d1119a05ac46a81cd000d05ae0b58693048e214412c869b0472235a068c0d105d905ae0b588d5039a001c15688cc845f23540e6800703b223320e6c0d1070600c20b5c0d1006205ac25488cc82d7034401884ab062e164c30786470db60a6c210822e81a303440b5854f11a905ae14681d9119e034440e854f03aa181446a40d182d623340e688d503b2207406888ce839b05ac4668175903a06d40e6416b912e13c400388d5116a0c5c0b588d70a9601140ba80f7066a0d045de4317887e13c418b8375119d03fe3af80fe8693108c25e868f0d221a4c321863f0b750b5e297856d048e0e82146c8cd0aae0a3215ecd6104fa05b4271428d861623520d8c1b1005108de15e8eb9086238a2107c3490f4d081e53682c114dd063e5038a31058628b209dc4b7065d03b67378e6481bb1ecc054c257008b011405482370f8102a615687c91c4201160768044805f1534017404581ba01143e387c9061602a43e040dd8f961ee406e87c1054201143e383350ffe0a343e140dd81ba03b63e5804501da1f1a06ec7c90f9614dc02287c7066a120c2e9822b096616c40184045808a1ee43e580dd0f820dc43e187bb0d662b742d540dd80320372022c0450f7e00643e0830b0f9202861c68244808b1f2c1d687c1066604ec3e487bb06ea0cbc05087c309660964261804505ad04ee29b813b18ce0f3462987bc81bb063c3dc87bb0ade3c643df8391070e1a0406e87c919c6345c10787c281bb0e1c34a840f096634c43e180dd1c260a7c1968206831f1eec2a0856f1e321efc3e3833b0be6063c3e483750f850eb621f83710f8611d407787ba86e31f04146c30b0f9215341858def0f9108de1858e210f91068619983031bd616aa0b8c0730cd103b619a837510a21f0c12c817081531eec29d855709e2120c19a85d3096602a413586cb0b123274636840b072d02a624187bb1df21a0431e8531015212c40764019895a142c00c415782521d42028c54f00a1040e11b8102803312b414680191a620e340d04019851a12b41b8846702ae006420e8e0b199e0cf429284910a050066256853100310eae53e810914a90a36256850918ea0ab4146815707560eb416e8124875b095c464428d895a055c14682ad14b20dbc074839516b50eae44482dd10cd0e96543881286e312b42988c9505f5055e2568503092a142419f84c902ae0dae134827c86af1e2c12a4313896e0c4a15bc1990322210415b85ce85cb0b940f9434788ba3c3a182c0d701aa224a0bcc17907e90bb62548030836f0ab417641b1885e17fc0d881b7092e0b9c01142f583ba099c12942ed86162372115c4b71a1d083e119800a840f311c3e0420580de01c425584a2835f01ec0f941a18a9a398c5ff41078782041a028c051041e140a0c5c53906ad05060a08c2f08b105de19585ce828305040048bf100be2b9417a8bf517f22fc465382c117e505060a08bf7011605dc5fc82cb19f62fc20bbc14117ee2fcc1628bf8828302e454581771a8a05020bbca8b17e60b245fc414197e20b3c5fc410782461c3a03ac8e700ea0daa07ec26b0f4e3c1418f88bb1dba02d4334407581fa09ac03a84af0f261e9c782831f11760c1476e40fd80ea3c1407e8075020e27a40f1813d89960292083c0fd00ea09f44738793090a0dac18f818d09a6173424882530a3e050207ec7a700eb239c03a836a802f005c2e7812b1de9015e25581e31e061f1402b860101e713b41b3407581fa27b453a80750112026c0ee82531a26048c1a389c713560cdc079813d027e203c0838d2903de27a4176827905ba2edc0e58b5902162ae2079c0fd04f901d607e89ed00ea026408d82511a26094c29289c70c76078c19d84e90b0a03f408d825303c629d41038d13138e0944295892b13e216d46038c3f04562efc0bb85c318e20f344d5407581fa01d407989e90956361c0f18529093d03ce03a818b01e627c407e89ed138e16b44d58ea7024614ac10240f381fa344a03ac18b01fa29d449588e704361e4c476808b01e627a403a85250a6a15fc31a89ab131607541a986b91c02109431589d90c2e1cec0d7418b81fa0b643e287b113d20b744d540fd93da) (q (ReplayFast.packedGroup 6 0xf44f089f3084a3a62021c1230085018e4c9834f08de0cb46e6826b04ca24d41be821b1a560a6430c86131bb2183c641842104d627e412c857705f203b424389f280870f140a783d9076d005e6fc8016806b223444484b7112100960228069004a00d4021835904ae1ecc2088ebb072e051a021c0691026010c40b802510021fd46b68819074a00d402282570f660f1c24c82730fce20243e883531d3631f2021c035008a095c02a87b2806b01140aa803500d2010c10083a480870094021803505b201a40eb83a507823aec0918127091e039417a846502de0e4c52f40439012010c324861b0fb61acc3f340438fb601a41258812806b01140aa8043102e00d40ea87db00d2204c03188091ab2195c305824a80c7009440080691026080472987f4808701a4409803503aa1f6c02186570cb6182c3088063094a18344044063804a20040398d64808701a44098d591c5a019440440358fb60094400803503563a9440b881d10120a8432787e6806b20743ed8069102620242128035095e0a840f98073181100d63ed8069102620242128045006a09ac31a82530a4a044c2c2825709661ecc74381230fe900d63a787d1102e01a44098425004a2004022881912a6150c2d68df50fea095c1e483a90f65009606e801d803a080400e8019102e031c03488130fea0e9401287db006a010c72c80748087065c1e28de70cae196c30b862f01e100d63fa80250fb601a41d2801d0032205c0cb83c510260a5465a8e811cfe39ac304402580d20e9400e8019102e065c1e28813006a0a5474086090c4e194c0128de7022601d40a6842d01c206c201ac01d018e1b1c05e844e803b202414d803503ca206400e880900d2204c3f38d130a8209640808c53102d00d60348197078a1fd41d28035029e01cc18086090c4e1f9c1128c7a806b01a41d287f500c6202406388130226050c012862b0c5a182c30786591bfe3a0c75b84f307ae205a012c0690fea204c0338c8a803b018c0698809032e0f1403488130fb60a8400e8073029e044c01287f51dc233347244025832e0f1400e80730246053a00ec063174e010c40487db0542034c0cb812d07ee01a406b801d1cfa00d40758adf146e009404940d780d21fd41d282a31dc1018e40483c5032e05340898ee300e601a44098e1f0fea0e9406b87db051201544e48063102d035e1508d5b1c91031e0228155018e190431380d701a601a440983c5032e3b8c0a68e1f03da044c3fa82891c921f6a06bc1ab008a031c32585eb04ae1ecc0cb8cf916861f42063c0c7101201a440981ab0536368a063c53109620114762815480d301140aa8069154e2022034c0691032011436382570f6601fe135866903c6167c781807904a605cc26e40698956006c2b7843f00d2205c02286c70d82095c3d981e300523b0c0d5806b00ea01fc12c803d00262002035c1e3148501a6035843500ea12a4404806910020a6c0b881a080d712a44048069100208cc03a85b905b217fa034c019101201a43fa823300ea0bcc40c853f0846011453a87d1043611d414d8373094e05643ed834f0fcd01a653a82f31032006402287d10a86086c1198075101216bc033c3530fcd01960ec807480c71f9c40988190fea0e9440a80fe80c312242fe401b8036018c030806519021d4a032c01b00c2019454f80c680cb006c53a800700c207641a1874c80c729d40b5801b000e0184391853d00c6002c23d84a70f52031a031c55b003501866cb816b02fe01ac06b806100ca01a403180670e0e095c37183c102460de42b68a091802147c50c8a1506463a9c45d81e71dd101ae33c862900360194034813314ea001c035875a826719e43148655003604cc185806500ce1d6c3bf8c8b0a2219c2099c4a7051229d400d8007026505fe00d830b0f0105ae156801a82671b8c12b870681e7078c07940d78616006a056c21b0b2101ae6ab87388037006c03580ad003601ac099816b070a0114366868d01ae0ef466c86fa82d714bc1bc849302d61a945e686b082d7036466c82570db104ce00d806b048a0e345e786f6815b0de476a406b80d608ec374406b80360184056806b0f323b1c28d80ed864a003e25581e3001d01ae056825900360f140cb806900ce09ac134826504ce1e8c39585430d5a1e7c6d084af0a3e0b9410480791bfa01ac28240ad9a26006a01ecd891d8d006e00d803d015a1b1401e801b015a1d8c38b837901da1d04099817f05121ba2099c01b007a02b43b18069056a1d52076c0d919b102b6056813301da0de4034816b18fa09141c8828904ae1b520b5c62b0c46095c1ba80c702d60d4c1e58cde82d71cc414486d481db019403480450df20d4c1e58d2101da18ac37886230486337c6ef80c6826701a40328748815b1d1c37d86b1015a1cd412b86d906f20a22056c06900c6036470886190c3a183c2df854f0e3e03dc66183f9022100f600d87750eae1d2c032854f015a1c842a58dbf079200f2056c7770a9e1c843a5806507aa00f66ee86b4803708d400d852f007a05ac1bc8e19045900f6297803d06f21a3470c81330dde02b436a413387820efc369403d86f2056412b871b0dee02b437c401b807a1e6411d86e907821dd411a806500d2048c17a871102661e7c6d0827b0a3e28640c48323003504ce1d887a2807b08ec37480611142) (ReplayFast.packedGroup 6 0x72451240498072159c2814039807200ac2b381cb00be07d201cc02b0a6214cc0248a23144e0b2c1628a1f00722882024c31f005602e41a285310a5e14cc51382a7143e17642b584c5001500ae298853300c61124024844900c6020c6a28a6b0056018e2248a04805700ac03184491465018e166852f0a66076c1ca8a2a805700ac29884490a660a9c2d9831b068a02d42b381f4809328bc16182a7145500ae0ed8049011202440408a0701060c6c28d8519038a00ac23482ba805700ac297853300c6284c1cc83f7082a287408680a902610206048831b01120b3c0478a0500c615a4298852f0a66276c1cc84150102057407480c515220d12048c0890a6214bc2998a01145a023c5158063141e276c1cc810d082a286a047c5310a36146429781a3038a11a2044c52f0a663bfa041ca2b059e28d2024c18f01060124501408385820b24500408181060b3c0404083821628040878a0c810327f439f89fe80ff0ccc14c807d06da186430a860f0c6e0c0c09b840280fb0ccc09a81391d1e285c1814069954e03ca030c4b70cae1a443b4404b83b220740df8074801f003c21a8324801b003436540118a4214940084017896a15e2008cd870afa35d2006c26b1bf200440f28197033200346df858504ea05b2006c011032e388400281e500fe09ac0cc828f0a4a32cc200812b001a007c03e82ef00960dbc00b84a5063a0abc17b404b83ca02fc1e184b1019d0046710804b0022020c1358dbf05221612008c07f009609ac1478e21033632ac54780bb002232ec03085850112241a030c26b1976148c2928cb305f60e5c18a82bb077e29a40c14011995601fc0258e2100c203941df83df00220ee41cb811680c309ac03489c480973884002804b080a02044c8806081030a3c135804b0b12167c2e6820b0f5a388403f8005195603a41b784e905f60472025ca751c420014135804b13220a442c285251966018609f84a5071d012e2ea8005004a0e4c1358df9051e15bc1d0819b00c203a41b7809f15422c2c5988b5f009605840fd82610bee177c0408331042d01fe141807e810715fc1cb8a0a80ff01fc0488277011e11540c684dd0b1202941e083e70105029603f8091032e09dc0478455031a137425581268123023c03f827708aa02440c884dd0b12101c1f180828123023c147819a811f01fc05d82df08aa019a03fc0051c2a01d41f284ab0d0609e41378271058e02dc47184dd03c2070c0a082b1011d0016156800480430e5417e4005800a00841388a8880430084135812e8043024403f8021120d0246048807f000a00841358991063a01a2048c07f004209ac36589c5004201fc13580911cea12cc00283e5025e1b2c0c9817b0016001c2ab85350aa2156433c867f0cee1a046fc86550b26187c31e80a50e3a050c4cb822f1375024600283e500fe09ac09786cb032605ec00580070042155c0488133014a15442af86790cee1a0432a861f0c7a050c4cb89bd137639844dc414389de0c2440389a31cca260a099c1850b0d04be13e8005095601fc01081931bf21374093c5850b1239d417182ec814b2344283408f864e172203fceef000b0084047806f04d612ec0938525196618d428c800503d209f403f812b001a007c0cf82b90cea0292093c27510b10296650812e80df1e9c78284af00de09ac05286cb00fe1732047c22304d600842a885850b520cac03f83ec810712ac34183a709ba238c2c2402184d637e40f28021001609b4033402184d609f40bd83e5000e079415688ff004216142c4857f024d00861358df90042131c033402184d609f403f83e501ca0ab40f281330106170c2cf808f195600842744083800e23fc0bd83c90522020a044c07f03ca0efc62983df0af60222099c2ad04d637e41f2800703ca23fc13e817b0f5a0af4093c3c901070d2c5234051956a2ec40868be28033006425685090552014425685090a060c7c6a28c1d046d01462568083048e074402881d281ff37043d38bdd003500fe01f803d848e00f201fc0ff12fe00fc45c84b104ae0a2442a403f917201d449d80ff12fe29d418b803f03560d2411340ff861601d2078c2c905822aaa00dc7a711b63c12009c01b002503ae00d86de81bb006c78b40818036020206bc01b19d5031e1e081230e222a9c2de84b1103a12940da81df00f62a8c22840bd860e01d2049c56f1c4200ba03fc28f0d9501be26a850280d3149431a830f0aa209ac2748589031239d2033c26b00fe0a0c02b402f805e26dc156830b134d00be3fb88cb12ea00bc4a4834f06ea26b46c08545056618841c580f714ea244a017c02f133a25d43fb88cb048e08444da833b14ea244c07b825710d20f1c0b4806586822e72017c38d005e33744ba89ad05661fdc48980f700dd018e194801f089208f2021c043182e13e461b404389e613d460a403d807a09fc2a78ddf04f2017c02187e1034e071c0f74043816e00da01ec54f1bbe083201dc1b7007a10440cb86cb13de26cc4c98025078a00ec0a78113008500f64b4802501b200f201dc993004a065c1e2803b029a387c08989b30d9627bc021cddd14ea24d201dc993004a00ec0a18a41080a1d9c49a89f913663afc31983ff13e500f64b48063132611bc0cb80431366371c30b803d0c5624d46fd8a4113de044c669403d9b8e186c1a783c50932)))) (q (q (ReplayFast.packedGroup 6 0x1a3c0898629011a0a12016c09f0059029609183c10242104473f409f814626fc03280a501ca027a052c0a50782048c2e18ebb020e0bd4388878307c1029605189bf07821e1462981230b860bd404f871105d60fa2051ceb3124a0f1403f89dd11be086c023800d13c227942a18d1304b2065434885f10462202407b8984813f278419b89e5020e277409d898480cb12bc0324095812a027c1ce8206813f03c455a4095954a0b045574045808a3b7a049c6550c8610942298dfe81230794017402b8056126a047c02b040502260158da680ff00ac763406580563862031c02b08c5014e01580cc809300ac6a4404780563682022c02b0d0d00fe2a487fa807320ec2a4885a805b0ce446f400b917a035442d4007805615b2002c2ad000300fc0058001000a001c3c3800704ae336c340863d10d6319c1e78852800300fc0058557000a001c0008927138214f4199855d197219e430a83c910160e1c4ad83970faa08fa000c02b0016001c29b8001095e3864017855d0cee320c30f8049122a1fe41b18976800314dc0058007000a000424189bd066619f465c40018016001c0028d170d0218f400089bd0cfa319a000c00b1a2e04b40038335008a08ac68b86810c7a19fc2c985370352378c01684b3097e13040238d1d0ae213bc01c802f079205ec34e80010ef9011e4dd8f0f137100e62b884ef0072056c06b40458d6e059c3fc400b80560114763800b078a065c01f80070aae011c68b86770bda36840298eb10612086c689880704b233444c1405380563b1c00389210436344c402825919a22602023c045000e001418889e30056001400389270a7a3b1c005855b0cfe164c33c85fb13be0f140cb8dcd066a378c01681fd1a26011c01781230e22037c45d4047866a04b416e8e8305fe0a740514045807e001c0028787008a00fc12b802b0016001c43c8d170cf219fc2c98047078626c46d0887a808f210c005829906e10116015803f000e001425583ff092600bc3c38537008a339c421404584ae00fe0158007000a1c1444c88e10a7a00fc46e84831b2219e433f86770c2a164c64180eb006212ac0238ec707fe124c022881f114e0da40174047800e23740688005000e238460780d1000e364c44c403f800a001c47084af00c608cc46c8ce30cf219dc30a8c83007e014c0e6864d005e314c0234063800a001c470800b1a2e19e433b8c8300ca073400288e10092018a032c02b000e0014470800b1a2e19dc30f84af1132124c022802f06c622da031c02b103e12bc30a856d00c600bc6298493114e01fc0e64063800a238472788a70786392c0e64053805612bc249802f000e0ffc72788a6809300ac257864d1c3200ba01fc02b094e0a2470c88a71c9e00be0298e21009202240478053048a02441c883c702d200bc484896f01ee00fc19a8297133100fe0488053048e0a5c032402f805e02441f580530666024c01f83cf048e0a5c1a08c32807f014c048897100c600641a08375048e00fc23c8c3481270ccc01780530536024c1ba8297007e1ffc4b9409380a600bc04883eb01120f3c077809306ea2432049c0490112023c029824501220e441e381691741023e3ef80910fd6014c1ba87ef01de1fb46f7808f0a9600ba048c0491d5a014a047c05300321fac3ef87f3066e0674197813b0fde12cc17487f08113153c0294081896e00c2029c08100a602243ae82ab000d0226029830b00a60014017808f0016345c33b8c8301120204024899f0f6e26846168c8904b2344c11f408f805602240408053000a00bc024830b14ea3b1c014890b1186267c4cb81ab0122345c33c867f0bca164c5a1808f0fae268a047c8c3011e0122048c30b133e078c25584771346140c3d380fd0279022601580530382001c04080891342002c4858759000a00bc024809103ba025404989a31b4229942678a770379024e68b8677190619fc2c98537012502560298005005e345c33b8c830cfe164c04087590a6e0252048c053000a00bc68b8677190619fc2c986790bca02043ac85370122025625789a3012706540818e3f1cba097412d80dc812300ac02488c31d8a07c44cb81ab1c862d0c4d1808f80aa1fb406c8942811328f40244081855a014e0448081134a014c4d9833508fe0a6c0d5800d005e1e4401489ae80a701240d5802b095e07d403c80531681022604089a5053602244d9847f066a098c1f780730cd226bc25b800d005d022604089a51192012402a89471c0a0092041c19707360bf41b5866c810300ac2588049154e0a344d789b31d8a266c19b81b5094a012c039865b0c220c0c14a8e1680fb12cc25e80bc80670a84222803280c725c400c89728093018c12b8049118605d415688c88093018c12b8049119209140498081118e020c1c681cd066a0d041f58639053601f4626837716c1020e0318257009223240408389087e228c14f856301d20a9c5a5408180c6095c02488c904ae1bf425782d6809310fc024406380c6219c0ba885f01020dd44304081812600bc14b8851050e2192031ca750166217c03184a910c5018e53a80b310be0a344328005005e20bc29e86d7090a040c25b800b012a0bc42ad816504b619fc2c980dd1c7d0126024830b10bd012612b830b118500e60578181080500ae01c802b0a62146c28c852f0892012451a81a308d2) (q (ReplayFast.packedGroup 6 0x14ac047800902ee005c08582cd17b5005e087810914a60afc52a400981a6000c2e2852b0786148c04785270142009402784090396017c77180d7089e0024016810908fe0c62004c44f005a11fc5f38bdf057e2f92001c0d3014200940278409078634d4037800900be3b8c06b8017000607e40448ee6800704240018ad515a22b4a037c0d31a6a0284012804f081205dc08c82d1058a0eaa027c3c30702107c20c8c97009d00e601c8197002d00e60cb80a101ae034c012800b003602841ff80310786342419a804709320dfc016829508fe1e4200bc0170142004200bc0a10786005c24c802c802f028401280d514ea01ec10d803900de035c048800b011617bc66882590142031c04883ff04fa00c415b8425002e01d2045c21b014200940058353037610941ff80308037022c06a80828033006c0ec8018803700b423f801b016a032606481b6817302a463e80bc816b006c1a04055808e025200cc019017202d41468340803300641148c9700a9006605c83410a9e006202ac2470419006600c80cd1132015437a40cd88ea03342a782971251033627880b9068103260008257016502e60508213016b01d423a802c815f033c04f83cb014502b61a88280805f0ed40174097876e00ba04ac3b9005d01a6173802e80cf048c017406386be00ba02dc361005d01661e0802e80a70ef4017404b8a820b4a007c14b001d01160ba804a803f052c1a3401380da047a008c00d002613c400f802d0022014c022401f851a06dc0ec84b1011613c40348075006210ac25e80b900b600bc02c86190d261e241e4801f1a5602b200fc1b50962007c1d782a505b20cd43cb40598ca2061a026c42b0a7e08bc16e83510cae3a1c3ce855480230044009c007036d004625581e309e203340098067011601f453a80af0a86004401780571e1e10d426d84d90bfe0b64026868f0aea15dc1e6825901ce073202bc0290356078c40e802d09e201d40ff80568027033427884ab03c60324553802d00023b0c0338029039a01ac04581ab002601d2026c4f1019a0134033808a809b18a4008802f179202e2022c47f066a022c6f186630bf60a6c3c8803104c606ac47585ca802300a402c8011009a08142ff804505ce073a026c1e30a5210ec73c804c80b301640d58163005a35d4259826280b312ac278802703c614a421d804d84aa04a42c0401f803e055a024c2210099001e2578007000237043d38f050d2e0cf419f820b06f5001e00d828d095e00941cc8063025a001c06f82a700b201240a4814500be2f2a02ccc1b04220f5c57c81cb038a2aa45fe805902bd018e00d8399051a036407488bf005a0a7c056825700c9006e266801b00c60f5c6e087a71e0a0c7c05a88ba80c7006c6298211012e09340ea802f051a00b46e084af035606940e581b31e0a0d6c25982d501fa09240f1806300620d9421284df091a195c3058da3052a0b3c04a4097895e083a00dc0551b8209f404b84890035025e13e809701fd0076018829b082e03e40174005800a0072016c005005900e6002803880fb001403e400b800a002a025c005009500d60028034804b001401240e3800a0df203ac00500e902ae00280aa81c300141c740df800a15aa06ec00514950366002836e81af00142b040d1800a16d2067c0051879033600287188193001438a40c7800a1baa062c0050f4902fe002893e817b00144c940bb800a25f205cc005117902de00288728167001444640af800a2272056c005115d02a600289d0814b00144fc40a3800a265204fc00513a9026e0028938811b00144b6408b800a23d2042c0051269020e00288908103001442d407b800a20ea032c005109500c60028031005e00344fb808100022734364833319aa259402a834107d60e5c6354031806200145088005001a27dc00083db139a24c4032807b006219ac071802512ca38ec4c74065800a1e6c03283571d76077c34f4065800a048c17a8065001a1d9c0b783c907821c444f98001139a020c01689f70f360c8c1d6828b066e02c408a8074810700143cd80c701030014092888880ff00144988935096e24e2029c00511ea02040db404786b200ba002ca75000901162ff81e300a500ee1d9802e804303ec017401d926a35b44984001878a12640cb86cb19fe091c0cb8cf9000200740108d1304b201fc1e280450136022c1708047005e00ec1e48085000200b4212837d05ba020c4fc8309036e264c10d82d281070cd4041408593ee263c49880ad006100ee01080450116026c170802f078a344c0cb8cf9000e011c12f8cff048e00041be802d00fe09646e6846f007630ec18d80850226053c0a6815103d603841908292810b0a6c042810105020d4c4ca408593ee274c4c740838536040435d8994808b33fc123819719f20004016801d078a344c04280450e22054c03c8047018a05e41c180a5010600ec0e5832108fe0a6c52d40459a26373445d402199fe0f140cb8d13048e011c022838300f202341a28020811b0f140cb8247072a097a016c02d011a237c0068a49130a027c4df89e503ee2a3431786290d2a18dc688840f04b212cc064409f81460ce2046c8df130a003453a8925043600b4524808d01460ffc43e89590b422022046c02f0956078c00689e50a8226fc04684b309420b646ba842105a502361a9840f0a1e) (ReplayFast.packedGroup 5 0x78c00782528033005408d801903c6007c03c8d288033019c08980a5013e005c0168031003200740514019811a02ac0564015803601640338075002e00b400380a5002a009401880d10032118416c80550155006e00d8031000e009600b802d095601d421180c5014a00541ae80250cc6190c2208289015500960f18049095613ec25981af1045006e00b82dd000e0066242802d00ea108c052801501a20d743cb40178e7606d43184015814a0cdc04f400b80ce016404b4003802e002c0088001002a000c00d8a7500f600640058001002e00340418007006200d4012802d093207641e1805300ea01340324025802e002c0038001001a00d40188a7500f6004421280250af20202012c00b0062005c0038001004a00540068035010629d403d8543016600440018053005216fc01586590d26065412c827d02f6020407b8110805710943038eb703aa0b643a7803b00f60d34295821b0a8619140304029884a19743038eb703aa0b643a78028803700040068083000e02cc00885e70bd6196400d8031006a011401684250c0e3adc0ea82d905ba1d3c029802980f600ec10d8543069a145a00dc5e90c36179c323800100060ffc01484a900ca06ac019802c802f002c12b8010802b002c008800b004a005412080170002001c1e48003003600c4006802b00a61264071802d006e178c64182570192397404140378062109410d8257168603240418035010206b472e8df519da1a3c348869305b606ec2f8859306aa00fc0498471014d00ae0058025002a09040008017003600c4006800707920b7412b80c9010600d42a1875f073e37d200dc21b00060ffc044840704fa096400c85e30bd217b430d8cd11cf602fa00cc09d1685005e000825700f50056005821104f2000c13f8407081a022401880c1093208e4064802d04b2087c0218a750186200c06e80e30625002e00080a106ea091c00180e9167a002c59b8eb916720b241628a3f192e2cea005c2cb05822cec02e8b388007000c00080d9048e0844000800301b2091c79280010006002c06c83750b4a036c23c8e210b3a29d41828247033200540dc8036801739a4001800101b1002604186950aee12cc7878034800702840038003007209fa001c0390482000c065859b0d1204146fc808701320eb2001c3c30006106c19680a101a6009400b85c50a46149c2958047005637b400080d70036002c00481cb0392113c236802d016201d200bc3c30006106c05080d3004a325c00c81188017002c1ea801a801301440048a5d02122a0a004c0d30586043c0854003800609040be400381a60284012804f08120f0c00185c50a46))) (q (ReplayFast.packedGroup 4 0x2dc040833b065d00162558027000a078c2558366800b078c127822104a61f140438077042a01a44554001801a00040038017005a004c0188425000a0164033800f14823aac00a82590032002c04a83c9069a14ac186825503aa1aa4008821b00fd006600a800500ce0164388801700e222ec191802101c100560098031000a0164033800f1bf209442958095005e006c16c83c9188201d2009c00500b20222002c005002a078c1428db704a601c40094015800e005c01680310032001400780a905ba0054042821d04aa07546ac865b0c5e02e200ac2dd002e00b421280150a2a08646f482510c5e096434a8eea8033003c00c8031003a342405d401d9ada00c200cc4f1000a12ac0f18db7004e094c009c52901d900160078113000e00140548013006212ac0f1807d0a1e02ea009c0cf07450016003800f002e00b453a8011002600c42128031000a086c6b6801585ba012c05e401394ea003c1e6811b022612ac0f180130f8a3c0c16c84b31b1e18bc34a8575031601d4761801e802701b400980ec801f001c007805900320054062801b0a56018c02d8251004601040a88cfd04ee074a00dc05905ea1c440358095005e0a2c5148323022a0fca007c019002e00b40078031084a0b74520809b0022086c05780a301c603d2007c019002a) (q (ReplayFast.packedGroup 1 0x95c03d800d0106150c00380030016078c05b84f100ae34a421a8073000a17fc12c82d91ad60022003c007036e095c00080b28017000400380350106) (ReplayFast.packedGroup 0 0xf40088a750002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21687 : (runProg 6 (evenMask 217) (s21687,get4 s21687 0) p21687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h38 h44 h64 h76 h84 h86 h90 h93 h96 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u22 := (R u86 Z1076 86)
  have u88 := (R u96 (R u86 (R u84 Z1219 84) 86) 96)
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
  have good : Claims4 f s21687 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4887 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1145 7),Z5998,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7613,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3652⟩,⟨⟨(R u7 Z317 7),Z5047,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1672 1),(R Z6789 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u36 Z2680 36),Z3863⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5476 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R Z7029 u116 116),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,(R (R Z2925 u116 116) u128 128),(R Z4287 u90 90)⟩,⟨⟨Z776,(R Z5803 u107 107),Z776,Z776⟩,⟨Z2188,Z7210,Z2188,Z2188⟩,Z3257,Z4683⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4947 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6542 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2507,(R (R Z7714 u44 44) u88 88),Z2507,Z2507⟩,Z3718⟩,⟨⟨(R u7 Z336 7),(R (R Z5373 u90 90) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u38 Z1729 38),(R Z6852 u44 44),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R Z2769 u125 125),(R Z3973 u76 76)⟩,⟨⟨Z632,Z5495,Z632,Z632⟩,⟨(R u71 Z2016 71),(R Z7080 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2955 121),Z4343⟩,⟨⟨(R u1 Z823 1),Z5824,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7254 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3357,Z4728⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5013,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6740,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7798,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R u1 Z398 1),(R Z5390 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u36 Z1821 36),(R Z6878 u44 44),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2834,(R Z4041 u76 76)⟩,⟨⟨Z682,Z5761,Z682,Z682⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z7141 u44 44),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u57 Z3030 57),Z4583⟩,⟨⟨(R u84 Z952 84),Z5842,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u126 Z2384 126),(R Z7287 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3443,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨Z194,Z5031,Z194,Z194⟩,⟨(R (R Z1577 u29 29) u32 32),Z6763,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2639,(R Z7825 u116 116),Z2639,Z2639⟩,Z3826⟩,⟨⟨Z473,(R Z5407 u90 90),Z473,Z473⟩,⟨Z1908,Z6939,Z1908,Z1908⟩,Z2868,Z4097⟩,⟨⟨(R u7 Z722 7),Z5781,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u121 Z2128 121),Z7164,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3119 u116 116) u128 128),Z4635⟩,⟨⟨(R u86 Z1056 86),Z5860,(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z2431,Z7469,Z2431,Z2431⟩,Z3550,(R (R Z4869 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4892 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1169 71),Z6038,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2485,(R Z7636 u88 88),Z2485,Z2485⟩,Z3671⟩,⟨⟨(R u71 Z321 71),Z5052,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1695 65),Z6806,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2735,Z3875⟩,⟨⟨Z547,Z5481,Z547,Z547⟩,⟨(R u7 Z1986 7),Z7048,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z2930 u88 88) u116 116) u128 128),(R Z4293 u90 90)⟩,⟨⟨(R Z783 u32 32),(R Z5808 u107 107),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z2212 u44 44),Z7220,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R Z3261 u125 125) u128 128),Z4695⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4951 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,Z6602,Z1341,Z1341⟩,⟨(R u57 Z2516 57),(R Z7749 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3735⟩,⟨⟨(R u7 Z341 7),(R Z5377 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6859 u44 44),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u126 Z2803 126),(R Z4010 u76 76)⟩,⟨⟨(R u93 Z644 93),Z5500,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u71 Z2022 71),Z7106,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2962 121),Z4355⟩,⟨⟨Z859,Z5829,Z859,Z859⟩,⟨Z2323,(R Z7268 u44 44),Z2323,Z2323⟩,Z3382,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5018,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1484 93),(R Z6744 u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2605,(R Z7806 u116 116),Z2605,Z2605⟩,Z3782⟩,⟨⟨(R u65 Z424 65),(R Z5395 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u36 Z1828 36),Z6893,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2854,(R Z4046 u76 76)⟩,⟨⟨Z696,Z5767,Z696,Z696⟩,⟨(R Z2081 u100 100),(R Z7148 u44 44),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z3034 57),(R Z4594 u107 107)⟩,⟨⟨(R u84 Z1004 84),Z5846,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2401,Z7338,Z2401,Z2401⟩,Z3471,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5035,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z6769 u28 28),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R Z2661 u116 116),(R Z7832 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3830⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5411 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1919 u102 102),Z6966,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2874,Z4115⟩,⟨⟨(R u71 Z736 71),Z5786,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7168 u44 44) u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u126 Z3205 126),Z4655⟩,⟨⟨(R u86 Z1109 86),Z5864,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2443,Z7482,Z2443,Z2443⟩,Z3569,(R (R Z4875 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4897 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1175 71),Z6206,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2493,(R Z7671 u116 116),Z2493,Z2493⟩,Z3677⟩,⟨⟨(R u71 Z326 71),Z5056,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1704 65),Z6812,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2744 u54 54) u61 61),Z3883⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5485,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u7 Z1993 7),Z7052,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2945 57),(R Z4299 u90 90)⟩,⟨⟨(R u96 Z794 96),(R Z5813 u107 107),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R Z7238 u28 28) u88 88),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3333,Z4703⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4959,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1364 u28 28),(R Z6646 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2541 121),(R Z7753 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3750⟩,⟨⟨(R u71 Z361 71),(R Z5381 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6864,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R u126 (R u86 Z2816 86) 126),(R Z4019 u76 76)⟩,⟨⟨Z657,Z5504,Z657,Z657⟩,⟨(R u36 Z2036 36),(R (R Z7124 u44 44) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4555 u107 107)⟩,⟨⟨(R u86 Z897 86),Z5834,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2339,Z7275,Z2339,Z2339⟩,Z3388,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5022 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6752,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2611,(R Z7812 u44 44),Z2611,Z2611⟩,Z3789⟩,⟨⟨Z436,(R Z5399 u90 90),Z436,Z436⟩,⟨(R u36 Z1837 36),(R Z6899 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2858,Z4082⟩,⟨⟨(R Z703 u94 94),Z5773,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u57 Z2089 57),(R Z7154 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3055 121),(R Z4607 u107 107)⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5850,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z2409,(R Z7437 u88 88),Z2409,Z2409⟩,Z3501,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5039,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1589 96),Z6773,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2667,Z7847,Z2667,Z2667⟩,Z3840⟩,⟨⟨Z497,(R Z5415 u90 90),Z497,Z497⟩,⟨(R u38 Z1925 38),(R Z6987 u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z2878,(R Z4255 u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z5790 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2166,(R Z7184 u44 44),Z2166,Z2166⟩,Z3230,Z4664⟩,⟨⟨(R (R (R u86 Z1124 86) u88 88) u94 94),Z5868,(R (R (R u86 Z1124 86) u88 88) u94 94),(R (R (R u86 Z1124 86) u88 88) u94 94)⟩,⟨Z2451,(R Z7589 u28 28),Z2451,Z2451⟩,Z3575,(R Z4879 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4903 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,Z6270,Z1235,Z1235⟩,⟨(R Z2503 u128 128),(R Z7698 u88 88),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3712⟩,⟨⟨(R u71 Z331 71),(R Z5321 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u38 (R u36 Z1723 36) 38),(R (R Z6835 u44 44) u88 88),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,Z2755,Z3934⟩,⟨⟨(R Z623 u29 29),Z5490,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u71 Z2007 71),Z7074,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2949 121),(R Z4308 u90 90)⟩,⟨⟨(R u96 Z804 96),Z5820,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z7246 u88 88) u116 116),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3351,Z4715⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4963,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1373,Z6724,Z1373,Z1373⟩,⟨(R u121 Z2548 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩,⟨⟨(R u71 Z367 71),(R (R Z5385 u90 90) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6869,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2828,(R Z4026 u76 76)⟩,⟨⟨(R u30 Z669 30),Z5508,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u38 Z2046 38),(R Z7130 u28 28),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u57 Z3020 57),Z4567⟩,⟨⟨Z917,Z5838,Z917,Z917⟩,⟨(R Z2346 u125 125),(R Z7279 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3425,(R (R Z4789 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z5026 u107 107),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1553,Z6759,Z1553,Z1553⟩,⟨Z2623,(R Z7819 u44 44),Z2623,Z2623⟩,Z3806⟩,⟨⟨Z456,(R Z5403 u90 90),Z456,Z456⟩,⟨Z1871,(R Z6915 u116 116),Z1871,Z1871⟩,Z2863,Z4091⟩,⟨⟨(R u7 Z713 7),Z5777,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u121 Z2115 121),Z7158,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4625⟩,⟨⟨(R (R Z1047 u22 22) u29 29),Z5855,(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2423,(R Z7443 u88 88),Z2423,Z2423⟩,Z3521,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z5043,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),Z6778,(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128)⟩,(R u36 Z2672 36),Z3859⟩,⟨⟨Z514,Z5469,Z514,Z514⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z7012 u44 44),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,Z2897,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z5797 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2180,(R Z7198 u44 44),Z2180,Z2180⟩,(R (R Z3234 u61 61) u64 64),Z4672⟩,⟨⟨(R u7 Z1135 7),Z5872,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2463,(R (R Z7595 u28 28) u116 116),Z2463,Z2463⟩,Z3611,(R Z4883 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4888 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1146 7),Z6002,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7614 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3656⟩,⟨⟨(R u71 Z318 71),Z5048,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1689 65),Z6790,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u36 Z2683 36),Z3864⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5478 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z7030,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,(R (R (R Z2926 u88 88) u116 116) u128 128),(R Z4288 u90 90)⟩,⟨⟨(R Z779 u32 32),(R Z5804 u107 107),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2207,(R Z7211 u44 44),Z2207,Z2207⟩,(R (R Z3258 u125 125) u128 128),Z4684⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4948 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1293 30),(R Z6550 u28 28),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u57 Z2509 57),(R (R Z7716 u88 88) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3719⟩,⟨⟨(R u7 Z337 7),(R Z5374 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1746,Z6856,Z1746,Z1746⟩,(R Z2770 u125 125),(R Z3974 u76 76)⟩,⟨⟨(R u93 Z635 93),Z5496,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u71 Z2018 71),(R Z7084 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2956 121),Z4347⟩,⟨⟨(R u65 Z840 65),Z5825,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7256 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3372,Z4731⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5015,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1427 96),Z6741,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7799 u44 44),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u65 Z415 65),(R Z5391 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u36 Z1822 36),(R (R Z6879 u44 44) u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2836,(R Z4042 u76 76)⟩,⟨⟨Z683,Z5762,Z683,Z683⟩,⟨(R (R Z2078 u100 100) u102 102),Z7145,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u57 Z3031 57),Z4585⟩,⟨⟨Z969,Z5843,Z969,Z969⟩,⟨(R u126 Z2386 126),(R (R Z7288 u44 44) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3452,(R (R Z4794 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5032,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1578 u32 32),Z6766,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2651,(R Z7827 u44 44),Z2651,Z2651⟩,Z3827⟩,⟨⟨Z484,(R Z5408 u90 90),Z484,Z484⟩,⟨Z1909,Z6954,Z1909,Z1909⟩,Z2869,Z4099⟩,⟨⟨(R u7 Z723 7),Z5783,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2136,(R Z7165 u116 116),Z2136,Z2136⟩,(R Z3120 u128 128),Z4643⟩,⟨⟨(R u93 (R u86 Z1058 86) 93),Z5861,(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨Z2435,Z7471,Z2435,Z2435⟩,Z3563,(R (R Z4871 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4893 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1171 71),Z6074,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2487,(R Z7645 u28 28),Z2487,Z2487⟩,Z3672⟩,⟨⟨(R u71 Z322 71),Z5053,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1698 65),(R Z6808 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2740 u54 54) u61 61),Z3880⟩,⟨⟨Z548,Z5482,Z548,Z548⟩,⟨(R u7 Z1987 7),(R Z7049 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2939 57),(R Z4295 u90 90)⟩,⟨⟨(R Z784 u32 32),(R Z5809 u107 107),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z2213 u44 44),(R Z7225 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3319,Z4696⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4956,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1358,(R Z6614 u44 44),Z1358,Z1358⟩,⟨(R u57 Z2518 57),(R (R Z7750 u28 28) u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩,⟨⟨(R u7 Z342 7),(R Z5378 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6860,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u126 (R u86 Z2807 86) 126),(R Z4011 u76 76)⟩,⟨⟨Z647,Z5501,Z647,Z647⟩,⟨(R u71 Z2023 71),(R (R Z7118 u28 28) u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2963 121),Z4363⟩,⟨⟨Z864,Z5830,Z864,Z864⟩,⟨Z2330,(R Z7270 u116 116),Z2330,Z2330⟩,Z3384,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5019,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1485 93),Z6745,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2607 u116 116),(R Z7808 u44 44),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3783⟩,⟨⟨(R u65 Z427 65),(R Z5396 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u36 Z1830 36),Z6894,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2855,(R Z4058 u90 90)⟩,⟨⟨(R Z699 u94 94),Z5769,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7150 u116 116),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u121 Z3045 121),(R Z4595 u107 107)⟩,⟨⟨(R u84 Z1010 84),Z5847,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2402,(R Z7373 u44 44),Z2402,Z2402⟩,Z3472,(R (R Z4798 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5036,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6770,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R Z2662 u116 116),(R Z7843 u44 44),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3833⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5412 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1920 u102 102),(R Z6969 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2875,Z4116⟩,⟨⟨(R u71 Z739 71),Z5787,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7169 u44 44),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3207 126),Z4657⟩,⟨⟨(R u86 Z1112 86),Z5865,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2448 u107 107),(R (R Z7484 u44 44) u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3570,(R Z4876 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4899 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),(R Z6226 u116 116),(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨Z2495,(R (R Z7690 u28 28) u88 88),Z2495,Z2495⟩,Z3707⟩,⟨⟨(R u71 Z327 71),(R Z5317 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1706,Z6817,Z1706,Z1706⟩,(R Z2745 u61 61),Z3884⟩,⟨⟨Z599,Z5487,Z599,Z599⟩,⟨(R u7 Z1995 7),Z7061,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2946 57),(R Z4300 u90 90)⟩,⟨⟨(R u96 Z798 96),(R Z5814 u107 107),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7241 u88 88),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3335,Z4704⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4960,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1365 u28 28),(R Z6674 u44 44),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2542 121),(R Z7760 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩,⟨⟨(R u71 Z362 71),(R (R Z5382 u90 90) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u36 Z1773 36),(R Z6865 u44 44),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2825,(R Z4022 u76 76)⟩,⟨⟨Z663,Z5505,Z663,Z663⟩,⟨(R u38 (R u36 Z2041 36) 38),(R (R Z7126 u88 88) u116 116),(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,(R u126 (R u121 Z2997 121) 126),Z4557⟩,⟨⟨(R u86 (R u84 Z902 84) 86),Z5835,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R Z2342 u125 125),(R Z7276 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3413,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5023 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6756,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2612 u116 116),(R (R Z7813 u44 44) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3801⟩,⟨⟨Z440,(R Z5400 u90 90),Z440,Z440⟩,⟨(R (R u36 Z1839 36) u44 44),Z6910,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,Z2859,Z4083⟩,⟨⟨(R Z704 u94 94),Z5774,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u57 Z2095 57),Z7155,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3057 121),(R Z4611 u107 107)⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5851,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z2411,(R Z7439 u88 88),Z2411,Z2411⟩,Z3505,(R Z4860 u76 76)⟩⟩,⟨⟨⟨Z247,Z5040,Z247,Z247⟩,⟨(R u93 Z1592 93),Z6774,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2668,(R Z7848 u116 116),Z2668,Z2668⟩,Z3841⟩,⟨⟨Z499,(R Z5416 u90 90),Z499,Z499⟩,⟨(R u38 Z1928 38),(R (R Z6990 u88 88) u116 116),(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z2884,(R Z4273 u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z5793 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2171,Z7194,Z2171,Z2171⟩,Z3231,Z4666⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z5869,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨(R Z2452 u107 107),(R Z7590 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3579,(R Z4880 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4937 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1239 57),Z6318,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2504 u128 128),(R (R Z7708 u44 44) u88 88),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3713⟩,⟨⟨(R u71 Z332 71),(R Z5323 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u38 (R u36 Z1724 36) 38),(R Z6841 u28 28),(R u38 (R u36 Z1724 36) 38),(R u38 (R u36 Z1724 36) 38)⟩,Z2761,(R Z3939 u107 107)⟩,⟨⟨(R u93 Z628 93),Z5491,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u71 Z2010 71),Z7075,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2951 121),(R Z4311 u90 90)⟩,⟨⟨(R Z806 u76 76),Z5821,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2295,(R Z7247 u88 88),Z2295,Z2295⟩,Z3352,Z4716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4964,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1375,Z6731,Z1375,Z1375⟩,⟨(R u121 Z2550 121),Z7777,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3761⟩,⟨⟨(R u71 Z369 71),(R (R Z5386 u90 90) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6872 u116 116),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2829,(R Z4030 u76 76)⟩,⟨⟨(R Z674 u46 46),(R Z5756 u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u36 Z2047 36),(R Z7132 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u57 Z3021 57),Z4571⟩,⟨⟨(R Z938 u20 20),Z5839,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2347 u125 125),(R Z7283 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3428,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5027 u107 107),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1571,(R Z6760 u44 44),Z1571,Z1571⟩,⟨Z2632,(R Z7821 u116 116),Z2632,Z2632⟩,Z3808⟩,⟨⟨Z459,(R Z5404 u90 90),Z459,Z459⟩,⟨(R u38 Z1877 38),Z6920,(R u38 Z1877 38),(R u38 Z1877 38)⟩,Z2864,Z4093⟩,⟨⟨(R u7 Z714 7),Z5778,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u121 Z2117 121),(R Z7159 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4627⟩,⟨⟨(R Z1049 u29 29),Z5856,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2426,Z7461,Z2426,Z2426⟩,Z3545,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u86 Z290 86),Z5044,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6785,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,(R u36 Z2674 36),Z3860⟩,⟨⟨Z515,Z5470,Z515,Z515⟩,⟨(R (R u38 Z1946 38) u46 46),Z7017,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,(R (R Z2899 u54 54) u64 64),(R Z4283 u90 90)⟩,⟨⟨Z758,(R Z5798 u107 107),Z758,Z758⟩,⟨Z2183,(R Z7200 u116 116),Z2183,Z2183⟩,Z3254,Z4675⟩,⟨⟨(R u7 Z1137 7),Z5958,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7596 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3620,(R Z4884 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4890 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1148 7),(R Z6014 u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2482,(R Z7616 u116 116),Z2482,Z2482⟩,Z3658⟩,⟨⟨(R u71 Z319 71),Z5049,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1692 65),(R Z6791 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2719,Z3866⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5479 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u7 Z1981 7),(R Z7036 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2928 u88 88) u128 128),(R Z4289 u90 90)⟩,⟨⟨Z780,(R Z5805 u107 107),Z780,Z780⟩,⟨Z2208,Z7214,Z2208,Z2208⟩,(R (R Z3259 u125 125) u128 128),Z4688⟩⟩,⟨⟨⟨Z35,(R Z4949 u90 90),Z35,Z35⟩,⟨(R u30 Z1305 30),(R (R Z6554 u28 28) u44 44),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 Z2512 57),(R (R Z7723 u44 44) u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3722⟩,⟨⟨(R u7 Z339 7),(R Z5375 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1758,Z6857,Z1758,Z1758⟩,(R Z2771 u125 125),(R Z3975 u76 76)⟩,⟨⟨(R u93 Z637 93),Z5497,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u71 Z2019 71),(R Z7096 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2957 121),Z4351⟩,⟨⟨(R u65 Z843 65),Z5826,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7261 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3373,Z4732⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5016,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1429 84),Z6742,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7800,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u65 Z418 65),(R Z5393 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u36 Z1824 36),(R Z6881 u116 116),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2852,(R Z4043 u76 76)⟩,⟨⟨Z687,Z5765,Z687,Z687⟩,⟨(R (R Z2079 u100 100) u102 102),Z7146,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u57 Z3032 57),Z4587⟩,⟨⟨(R u84 Z998 84),Z5844,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u126 Z2390 126),Z7300,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3469,(R (R Z4795 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5033,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6767,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2656,(R (R Z7828 u44 44) u116 116),Z2656,Z2656⟩,Z3828⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5409 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1911,(R Z6961 u28 28),Z1911,Z1911⟩,Z2872,Z4103⟩,⟨⟨(R u7 Z725 7),Z5784,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2145,Z7166,Z2145,Z2145⟩,(R (R Z3123 u116 116) u128 128),Z4651⟩,⟨⟨(R u93 Z1067 93),Z5862,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2437,(R Z7472 u116 116),Z2437,Z2437⟩,Z3564,(R (R Z4872 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4895 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1172 71),Z6138,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2489,(R Z7665 u116 116),Z2489,Z2489⟩,Z3674⟩,⟨⟨(R u71 Z324 71),Z5054,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1700 65),Z6810,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2741 u54 54) u61 61),Z3881⟩,⟨⟨Z551,Z5483,Z551,Z551⟩,⟨(R u7 Z1990 7),Z7050,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57),(R Z4297 u90 90)⟩,⟨⟨(R u96 Z787 96),(R Z5811 u107 107),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z2280,Z7226,Z2280,Z2280⟩,Z3321,Z4699⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4957 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1362 u28 28),(R Z6622 u116 116),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2535 121),(R Z7751 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3738⟩,⟨⟨(R u7 Z343 7),(R Z5379 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1762 u100 100),(R Z6861 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z2809 126),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z652,Z5502,Z652,Z652⟩,⟨Z2030,(R Z7121 u88 88),Z2030,Z2030⟩,(R (R u121 Z2964 121) u125 125),Z4365⟩,⟨⟨Z884,Z5831,Z884,Z884⟩,⟨Z2334,Z7273,Z2334,Z2334⟩,Z3385,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5020,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1487 93),(R Z6746 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2608 u116 116),Z7809,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3784⟩,⟨⟨(R u65 Z430 65),(R Z5397 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u36 Z1831 36),Z6895,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2856,(R Z4059 u90 90)⟩,⟨⟨(R Z701 u94 94),Z5770,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z2083,Z7152,Z2083,Z2083⟩,(R u121 Z3046 121),(R Z4599 u107 107)⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5848,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z2404,Z7378,Z2404,Z2404⟩,Z3473,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5037,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1586 96),Z6771,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2663 u116 116),(R (R Z7844 u44 44) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3835⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5413 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1921 u102 102),Z6976,(R Z1921 u102 102),(R Z1921 u102 102)⟩,Z2876,Z4117⟩,⟨⟨(R u71 Z740 71),Z5788,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7170 u116 116),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4659⟩,⟨⟨(R u86 Z1121 86),Z5866,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2449 u107 107),(R Z7488 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3572,(R Z4877 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4900 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1206 u22 22) u32 32),Z6246,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2498,(R (R Z7692 u28 28) u88 88),Z2498,Z2498⟩,Z3708⟩,⟨⟨(R u71 Z329 71),(R (R Z5318 u90 90) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1712,(R Z6827 u116 116),Z1712,Z1712⟩,Z2748,Z3885⟩,⟨⟨(R Z620 u29 29),Z5488,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u7 Z1996 7),Z7063,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2947 57),(R Z4305 u90 90)⟩,⟨⟨Z799,(R Z5816 u107 107),Z799,Z799⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z7243 u88 88),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3337,Z4707⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4961,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1366 u28 28),(R (R Z6694 u44 44) u116 116),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2544 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3758⟩,⟨⟨(R u71 Z364 71),(R (R Z5383 u90 90) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1791,Z6866,Z1791,Z1791⟩,Z2826,(R Z4023 u76 76)⟩,⟨⟨(R u30 Z664 30),Z5506,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u38 (R u36 Z2042 36) 38),(R Z7127 u88 88),(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,Z3018,Z4559⟩,⟨⟨(R u86 (R u84 Z903 84) 86),Z5836,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R Z2344 u125 125),Z7277,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3415,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5024 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6757,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2619,(R Z7815 u116 116),Z2619,Z2619⟩,Z3803⟩,⟨⟨Z452,(R Z5401 u90 90),Z452,Z452⟩,⟨(R (R u36 Z1840 36) u44 44),Z6912,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,Z2860,(R Z4087 u107 107)⟩,⟨⟨(R u7 Z707 7),Z5775,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u57 Z2099 57),(R Z7156 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3059 121),(R Z4615 u107 107)⟩,⟨⟨Z1023,Z5852,Z1023,Z1023⟩,⟨Z2413,(R (R Z7440 u44 44) u88 88),Z2413,Z2413⟩,Z3517,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5041,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u93 Z1594 93),(R Z6775 u44 44),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u36 Z2669 36),(R (R Z7849 u44 44) u116 116),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3854⟩,⟨⟨Z500,(R Z5417 u90 90),Z500,Z500⟩,⟨(R u38 Z1931 38),(R Z6994 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z2885,(R Z4274 u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z5795 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2173,Z7195,Z2173,Z2173⟩,(R (R Z3232 u61 61) u64 64),Z4667⟩,⟨⟨(R (R (R u86 Z1128 86) u88 88) u94 94),Z5870,(R (R (R u86 Z1128 86) u88 88) u94 94),(R (R (R u86 Z1128 86) u88 88) u94 94)⟩,⟨(R Z2453 u107 107),(R Z7591 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3606,(R Z4881 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4944 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6342 u116 116),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2505 u128 128),(R (R Z7710 u88 88) u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3715⟩,⟨⟨(R u71 Z333 71),(R Z5325 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u38 (R u36 Z1725 36) 38),(R (R Z6844 u28 28) u44 44),(R u38 (R u36 Z1725 36) 38),(R u38 (R u36 Z1725 36) 38)⟩,(R Z2766 u125 125),Z3950⟩,⟨⟨Z629,Z5493,Z629,Z629⟩,⟨(R u71 Z2012 71),Z7077,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2952 121),Z4337⟩,⟨⟨(R u1 Z814 1),Z5822,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2310,(R Z7252 u28 28),Z2310,Z2310⟩,Z3353,Z4719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4965,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1377,Z6732,Z1377,Z1377⟩,⟨(R u121 Z2551 121),(R Z7780 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3762⟩,⟨⟨(R u1 Z389 1),(R (R Z5388 u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1817 u107 107),(R Z6874 u44 44),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2830,(R Z4031 u76 76)⟩,⟨⟨Z679,(R Z5758 u107 107),Z679,Z679⟩,⟨Z2064,(R (R Z7135 u28 28) u116 116),Z2064,Z2064⟩,(R u57 Z3022 57),Z4573⟩,⟨⟨(R Z940 u20 20),Z5840,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u126 Z2377 126),(R Z7285 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3437,(R (R Z4791 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5028 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1572,Z6761,Z1572,Z1572⟩,⟨Z2634,(R Z7823 u44 44),Z2634,Z2634⟩,Z3809⟩,⟨⟨Z461,(R Z5405 u90 90),Z461,Z461⟩,⟨(R u38 Z1879 38),Z6925,(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z2865,Z4095⟩,⟨⟨(R u7 Z716 7),Z5779,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z2119 121),(R Z7161 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4628⟩,⟨⟨(R u93 (R u86 Z1051 86) 93),Z5858,(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨Z2429,(R Z7464 u44 44),Z2429,Z2429⟩,Z3546,(R Z4867 u76 76)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z5045,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),Z6786,(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128)⟩,Z2677,Z3861⟩,⟨⟨Z519,Z5472,Z519,Z519⟩,⟨(R (R u38 Z1947 38) u54 54),(R Z7020 u116 116),(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,(R (R Z2900 u54 54) u64 64),(R Z4284 u90 90)⟩,⟨⟨Z759,(R Z5800 u107 107),Z759,Z759⟩,⟨Z2185,(R Z7204 u88 88),Z2185,Z2185⟩,Z3255,Z4677⟩,⟨⟨(R u7 Z1139 7),Z5962,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7608 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3644,(R Z4885 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4891 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1167 71),(R Z6022 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2484,Z7626,Z2484,Z2484⟩,Z3663⟩,⟨⟨(R u71 Z320 71),Z5051,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1694 65),(R Z6802 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2731,Z3868⟩,⟨⟨(R Z545 u107 107),(R Z5480 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u7 Z1984 7),Z7046,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2929 u88 88) u116 116) u128 128),(R Z4291 u90 90)⟩,⟨⟨(R Z782 u32 32),(R Z5806 u107 107),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z2210 u44 44),(R Z7216 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R Z3260 u125 125) u128 128),Z4691⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4950 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z6562 u28 28) u116 116),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2515 57),(R (R (R Z7728 u44 44) u88 88) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3733⟩,⟨⟨(R u7 Z340 7),(R Z5376 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6858,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u126 Z2800 126),(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u93 Z641 93),Z5498,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u71 Z2021 71),Z7100,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2961 121),Z4353⟩,⟨⟨(R u65 Z849 65),Z5827,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2321 u61 61),Z7265,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3376,(R Z4736 u76 76)⟩⟩,⟨⟨⟨Z88,Z5017,Z88,Z88⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6743,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7801 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u65 Z421 65),(R Z5394 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u36 Z1825 36),(R Z6883 u116 116),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2853,(R Z4044 u76 76)⟩,⟨⟨Z693,Z5766,Z693,Z693⟩,⟨(R Z2080 u102 102),Z7147,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u57 Z3033 57),(R Z4591 u107 107)⟩,⟨⟨(R u84 Z999 84),Z5845,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u126 Z2393 126),Z7337,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3470,(R (R Z4796 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5034,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z6768 u88 88),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R Z2660 u116 116),(R Z7830 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3829⟩,⟨⟨(R Z488 u76 76),(R Z5410 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1914,Z6964,Z1914,Z1914⟩,Z2873,Z4107⟩,⟨⟨(R u71 Z733 71),Z5785,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7167 u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u126 Z3204 126),Z4654⟩,⟨⟨(R u86 Z1108 86),Z5863,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2441,(R Z7481 u116 116),Z2441,Z2441⟩,Z3568,(R (R Z4874 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4896 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1174 71),Z6202,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2491,Z7668,Z2491,Z2491⟩,Z3675⟩,⟨⟨(R u71 Z325 71),Z5055,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1701 65),Z6811,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2743 u54 54) u61 61),Z3882⟩,⟨⟨Z557,Z5484,Z557,Z557⟩,⟨(R u7 Z1992 7),(R Z7051 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2941 57),(R Z4298 u90 90)⟩,⟨⟨Z788,(R Z5812 u107 107),Z788,Z788⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7234 u44 44),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3326,Z4700⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4958,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1363 u28 28),(R Z6638 u44 44),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2538 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3739⟩,⟨⟨(R u7 Z344 7),(R Z5380 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1763 u102 102),Z6863,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u126 (R u86 Z2813 86) 126),(R Z4018 u76 76)⟩,⟨⟨Z653,Z5503,Z653,Z653⟩,⟨(R u36 Z2035 36),(R Z7123 u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u126 (R u121 Z2992 121) 126),Z4367⟩,⟨⟨(R u86 (R u84 Z891 84) 86),Z5833,(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨Z2336,(R Z7274 u44 44),Z2336,Z2336⟩,Z3386,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5021 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6748,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2610 u116 116),(R Z7810 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3787⟩,⟨⟨(R u65 Z431 65),(R Z5398 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u36 Z1834 36),Z6896,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2857,Z4063⟩,⟨⟨(R Z702 u94 94),Z5771,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u57 Z2086 57),Z7153,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3048 121),(R Z4603 u107 107)⟩,⟨⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5849,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z2407,Z7416,Z2407,Z2407⟩,Z3500,(R Z4806 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5038,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 Z1588 96),Z6772,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2664 u116 116),(R Z7845 u44 44),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3837⟩,⟨⟨Z493,(R Z5414 u90 90),Z493,Z493⟩,⟨(R Z1922 u102 102),(R Z6985 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2877,Z4119⟩,⟨⟨(R u71 Z742 71),(R Z5789 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2164,(R Z7172 u116 116),Z2164,Z2164⟩,Z3211,Z4662⟩,⟨⟨(R (R (R u86 Z1123 86) u88 88) u94 94),Z5867,(R (R (R u86 Z1123 86) u88 88) u94 94),(R (R (R u86 Z1123 86) u88 88) u94 94)⟩,⟨(R Z2450 u107 107),(R Z7559 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3574,(R Z4878 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4901 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6258,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2501 u128 128),(R (R Z7696 u28 28) u88 88),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3710⟩,⟨⟨(R u71 Z330 71),(R Z5320 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u38 Z1718 38),(R Z6832 u88 88),(R u38 Z1718 38),(R u38 Z1718 38)⟩,Z2749,(R Z3895 u76 76)⟩,⟨⟨Z621,Z5489,Z621,Z621⟩,⟨(R u7 Z1997 7),(R Z7066 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4307 u90 90)⟩,⟨⟨(R u96 Z800 96),Z5817,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z7244 u44 44) u88 88),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3339,Z4711⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4962,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1370,Z6723,Z1370,Z1370⟩,⟨(R u121 Z2547 121),(R Z7762 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩,⟨⟨(R u71 Z365 71),(R (R Z5384 u90 90) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6867 u116 116),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2827,(R Z4025 u76 76)⟩,⟨⟨(R u30 Z666 30),Z5507,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u38 Z2044 38),(R Z7129 u28 28),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u57 Z3019 57),Z4563⟩,⟨⟨(R u86 Z909 86),Z5837,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R Z2345 u125 125),Z7278,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3422,(R (R Z4784 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5025 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6758,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2620,(R Z7817 u116 116),Z2620,Z2620⟩,Z3805⟩,⟨⟨Z453,(R Z5402 u90 90),Z453,Z453⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z6913 u44 44),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,Z2862,Z4089⟩,⟨⟨(R u7 Z710 7),Z5776,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u57 Z2102 57),Z7157,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3071,Z4623⟩,⟨⟨(R (R Z1044 u22 22) u29 29),Z5854,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2420,(R (R Z7442 u88 88) u116 116),Z2420,Z2420⟩,Z3519,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u86 Z285 86),Z5042,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u96 Z1638 96),Z6776,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2671,Z3858⟩,⟨⟨Z503,Z5466,Z503,Z503⟩,⟨(R u38 Z1937 38),Z7009,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z2888,(R Z4275 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5796 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2177,Z7197,Z2177,Z2177⟩,(R (R Z3233 u61 61) u64 64),Z4671⟩,⟨⟨(R u7 Z1132 7),Z5871,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2454,(R Z7592 u28 28),Z2454,Z2454⟩,Z3610,(R Z4882 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4946 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z6538 u28 28),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2506 u128 128),(R Z7713 u88 88),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3716⟩,⟨⟨Z334,(R Z5326 u90 90),Z334,Z334⟩,⟨(R u36 Z1726 36),Z6849,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R Z2767 u125 125),Z3955⟩,⟨⟨(R u93 Z631 93),Z5494,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u71 Z2013 71),(R Z7078 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2953 121),Z4339⟩,⟨⟨(R u1 Z817 1),Z5823,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7253 u28 28) u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3355,Z4723⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5012 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1389,(R Z6738 u28 28),Z1389,Z1389⟩,⟨Z2560,Z7790,Z2560,Z2560⟩,Z3763⟩,⟨⟨(R u1 Z392 1),(R (R Z5389 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u36 Z1819 36),(R Z6876 u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2833,(R Z4038 u76 76)⟩,⟨⟨Z680,(R Z5759 u107 107),Z680,Z680⟩,⟨Z2076,(R Z7136 u28 28),Z2076,Z2076⟩,(R u57 Z3029 57),Z4575⟩,⟨⟨(R u84 Z947 84),Z5841,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u126 Z2380 126),Z7286,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3439,(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5030,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z6762 u116 116),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2635,Z7824,Z2635,Z2635⟩,Z3823⟩,⟨⟨Z462,(R Z5406 u90 90),Z462,Z462⟩,⟨Z1897,Z6938,Z1897,Z1897⟩,Z2866,Z4096⟩,⟨⟨(R u7 Z719 7),Z5780,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u121 Z2126 121),(R Z7163 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4631⟩,⟨⟨(R u93 (R u86 Z1054 86) 93),Z5859,(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨Z2430,(R Z7466 u116 116),Z2430,Z2430⟩,Z3548,(R (R Z4868 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5046,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),Z6788,(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128)⟩,(R u36 Z2678 36),Z3862⟩,⟨⟨(R Z540 u76 76),(R Z5475 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z7021,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,(R (R Z2904 u54 54) u64 64),(R Z4285 u90 90)⟩,⟨⟨Z771,(R Z5802 u107 107),Z771,Z771⟩,⟨Z2187,Z7208,Z2187,Z2187⟩,Z3256,Z4679⟩,⟨⟨(R u7 Z1141 7),Z5970,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7610 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3645,(R Z4886 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21687 ok21687)
