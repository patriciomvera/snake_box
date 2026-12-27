import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s36569 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12886007908) (lf 286725) (lf 286725)) (node (lf 783718705347707014) (lf 123157382725728) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121509793849485) (lf 1130525562596212762) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789224625) (lf 7453340371076686266388) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1663115) (lf 136350717411356) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 136353670496340) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623764) (lf 1130522267014070342) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244301) (lf 8191264178321450680342) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 954875282463555660) (lf 10403111059) (lf 10403111059)) (node (lf 4228177943) (lf 117654455795798) (lf 4228177943) (lf 4228177943)) (node (lf 15101305037) (lf 8559982879317617229832) (lf 15101305037) (lf 15101305037)) (node (lf 3490135) (lf 8191246172719034187814) (lf 3490135) (lf 3490135))) (node (node (lf 14832345237) (lf 1008900880974168108) (lf 14832345237) (lf 14832345237)) (node (lf 1630279) (lf 1130507969201946632) (lf 1630279) (lf 1630279)) (node (lf 16644964585) (lf 8560289124092278980616) (lf 16644964585) (lf 16644964585)) (node (lf 98966516588572) (lf 8191291225207982391364) (lf 98966516588572) (lf 98966516588572)))) (node (node (node (lf 1204363) (lf 116557561413716) (lf 1204363) (lf 1204363)) (node (lf 1044931881915957412) (lf 954868686601748538) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449747535) (lf 1130512369261789222) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 7010456384819777716246) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 136351522717724) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 16644571238) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 1130531064717836382) (lf 1761367) (lf 1761367)) (node (lf 3227941) (lf 7453340374375221149722) (lf 3227941) (lf 3227941))) (node (node (lf 954848892909928580) (lf 128654135607386) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126002723126591642) (lf 6845923418) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123160269340878) (lf 8781397851398063046664) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391845) (lf 7969849217236121141290) (lf 3391845) (lf 3391845))) (node (node (lf 12819095707) (lf 1117024660526858284) (lf 12819095707) (lf 12819095707)) (node (lf 5436399625) (lf 1130496974353940492) (lf 5436399625) (lf 5436399625)) (node (lf 130307900137643) (lf 8781316788803793485836) (lf 130307900137643) (lf 130307900137643)) (node (lf 11275395172) (lf 8560289163674697580624) (lf 11275395172) (lf 11275395172)))) (node (node (node (lf 9463472261) (lf 1080981567373705302) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 8855392020763685584954) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 1130517867088445482) (lf 16040845519) (lf 16040845519)) (node (lf 16712130775) (lf 8191102048734865047574) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433735) (lf 963864889532268588) (lf 1433735) (lf 1433735)) (node (lf 97318390276241) (lf 112157031956556) (lf 97318390276241) (lf 97318390276241)) (node (lf 8191327264458147414166) (lf 5682263782215928414216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326257) (lf 7453277329477995986980) (lf 3326257) (lf 3326257))) (node (node (lf 729111) (lf 98967589961772) (lf 729111) (lf 729111)) (node (lf 12953575601) (lf 1117021365481586784) (lf 12953575601) (lf 12953575601)) (node (lf 15101305049) (lf 7231979435594699227144) (lf 15101305049) (lf 15101305049)) (node (lf 3285391) (lf 7674728336952530599984) (lf 3285391) (lf 3285391))) (node (node (lf 123158188507280) (lf 131954281709680) (lf 123158188507280) (lf 123158188507280)) (node (lf 12101532535098593280008) (lf 1130512368053829652) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1957999) (lf 7231871351402665394188) (lf 1957999) (lf 1957999)) (lf 94567060422700))) (node (node (node (lf 1368199) (lf 131950455947364) (lf 1368199) (lf 1368199)) (node (lf 11068316686594672508964) (lf 8855491099955487916090) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1080987069898670284) (lf 1130514569895690302) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7449862207) (lf 8191210135125922136086) (lf 7449862207) (lf 7449862207))) (node (node (lf 14026940557) (lf 16644473000) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 1053958868151517268) (lf 12550840499) (lf 12550840499)) (node (lf 123709622509781) (lf 7010438362724686807048) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293515) (lf 7674638259462424887334) (lf 3293515) (lf 3293515))) (node (node (lf 102815008792731) (lf 105564659728428) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235375299) (lf 137999850315814) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 7674737322161552801800) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3187075) (lf 7674755366246876266558) (lf 3187075) (lf 3187075))) (node (node (lf 15235113123) (lf 1053958873117704276) (lf 15235113123) (lf 15235113123)) (node (lf 1053955576194228362) (lf 1130517865746268182) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1974385) (lf 7674755338759085572108) (lf 1974385) (lf 1974385)) (lf 954865384912748602)))) (node (node (node (node (lf 548883) (lf 131954281341040) (lf 548883) (lf 548883)) (node (lf 95668720124038) (lf 136354475704416) (lf 95668720124038) (lf 95668720124038)) (node (lf 130306155323533) (lf 1130496975964553252) (lf 130306155323533) (lf 130306155323533)) (node (lf 1085498367650955440) (lf 7969876226739257507860) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 81000833945388945089052676) (lf 8633850931400998748188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 1080981571198910550) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237843) (lf 1130517869235929162) (lf 121510599237843) (lf 121510599237843)) (node (lf 3211535) (lf 8191327228716233981974) (lf 3211535) (lf 3211535))) (node (node (lf 7748434236364146507923) (lf 112161461141580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 8634085150467459645526) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 7305649318299359805448) (lf 14832738461) (lf 14832738461)) (node (lf 3473755) (lf 7969930279830390702118) (lf 3473755) (lf 3473755))) (node (node (lf 1302559) (lf 136350985306156) (lf 1302559) (lf 1302559)) (node (lf 118211393151171) (lf 1130514566271811592) (lf 118211393151171) (lf 118211393151171)) (node (lf 136355549880488) (lf 6051198665889813790732) (lf 136355549880488) (lf 136355549880488)) (node (lf 85771235917852) (lf 8781695121958818873412) (lf 85771235917852) (lf 85771235917852)))) (node (node (node (lf 1597587) (lf 116557293076564) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 105565599334458) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1130517866820010022) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 7969687076654419230742) (lf 2056403) (lf 2056403))) (node (node (lf 385055) (lf 954868684588482588) (lf 385055) (lf 385055)) (node (lf 8781505959783715651750) (lf 8265096220299510841420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12617996333166656897094) (lf 5534653800828964536328) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3227943) (lf 7674755346455666966554) (lf 3227943) (lf 3227943))) (node (node (lf 954862087519248516) (lf 1080987067146436704) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094009373) (lf 131948912361562) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926440472734) (lf 7305676339897124077576) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3539301) (lf 7674728333653995716650) (lf 3539301) (lf 3539301))) (node (node (lf 14966841503) (lf 102266661797946) (lf 14966841503) (lf 14966841503)) (node (lf 5973352517) (lf 1130514566540247052) (lf 5973352517) (lf 5973352517)) (node (lf 9224444023324234498250) (lf 7305586270103599759372) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 128654135877738))) (node (node (node (lf 10000375941) (lf 9328967770) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 102261427224634) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7583965263) (lf 1130534359763107882) (lf 7583965263) (lf 7583965263)) (node (lf 136905708437720) (lf 7231889371298733047830) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1695919) (lf 1053936882079842348) (lf 1695919) (lf 1695919)) (node (lf 132503030833297) (lf 1053954470105104460) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 7010429355525432049672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3473723) (lf 7453340379872779288612) (lf 3473723) (lf 3473723))) (node (node (lf 729097) (lf 1053941280394788908) (lf 729097) (lf 729097)) (node (lf 5033730115) (lf 16643833956) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 7969849198544423469064) (lf 1859683) (lf 1859683)) (node (lf 3408241) (lf 8781650074967428808752) (lf 3408241) (lf 3408241))) (node (node (lf 2885984291) (lf 112162266366028) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 1130525562193559572) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 7305676342096147333132) (lf 7584211023) (lf 7584211023)) (lf 136350985674796))) (node (node (node (lf 756683911430455428) (lf 128651921014886) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 95119232770189) (lf 963882483328925772) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898653840) (lf 1130531062570352702) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 210014103650366) (lf 7453367393773962166294) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1450129) (lf 102265856507962) (lf 1450129) (lf 1450129)) (node (lf 12550824083) (lf 8855446078252865290324) (lf 12550824083) (lf 12550824083)) (node (lf 123159866687700) (lf 7674521149379438624776) (lf 123159866687700) (lf 123159866687700)) (node (lf 3490125) (lf 7969849215037097885734) (lf 3490125) (lf 3490125))) (node (node (lf 837755303000948874) (lf 1053947877464555564) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5704884293) (lf 138002266234954) (lf 5704884293) (lf 5704884293)) (node (lf 57731273252903) (lf 7674755336560062316552) (lf 57731273252903) (lf 57731273252903)) (node (lf 3416479) (lf 7969930293024530235454) (lf 3416479) (lf 3416479))) (node (node (lf 99517145063587) (lf 1008923976355545174) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535388921925) (lf 1130493676758532122) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662138960) (lf 7010438369321756573716) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1008908580441292858)))) (node (node (node (node (lf 1138821) (lf 963882479772155980) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 16644472932) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707800064226900869260) (lf 1130514568150859812) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 8560181044298291658772) (lf 679987) (lf 679987))) (node (node (lf 112711552966797) (lf 954862087518715932) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 128655746220122) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 1130534361910591562) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326223) (lf 7453223280784909303834) (lf 3326223) (lf 3326223))) (node (node (lf 99516339626131) (lf 116559507570772) (lf 99516339626131) (lf 99516339626131)) (node (lf 11584834534455803985946) (lf 1053959967663243350) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510338139) (lf 7010510420318724866056) (lf 6510338139) (lf 6510338139)) (node (lf 3318163) (lf 8560262118987189125158) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 94564845912108) (lf 4228112407) (lf 4228112407)) (node (lf 117661570228358) (lf 1130531058946473992) (lf 117661570228358) (lf 117661570228358)) (node (lf 1630363545429098570) (lf 7010429357724455305228) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 12080971911) (lf 8560226107782356140102) (lf 12080971911) (lf 12080971911)))) (node (node (node (lf 1409359877) (lf 117656804606038) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 136352328269882) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 1130534359494672422) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 7674584207470803320854) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 1080949679992913948) (lf 1187975) (lf 1187975)) (node (lf 1369155862660497452) (lf 8855392030659290234956) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 119311441748167) (lf 6493884492663606050824) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195179) (lf 7010510435711887654948) (lf 3195179) (lf 3195179))) (node (node (lf 963857191810515078) (lf 131952670539878) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691405487) (lf 136355548889178) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457315920) (lf 8560054936911655288840) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457383) (lf 7969903260431649685546) (lf 3457383) (lf 3457383))) (node (node (lf 12953297041) (lf 112163072409676) (lf 12953297041) (lf 12953297041)) (node (lf 5973254153) (lf 1130534357749841932) (lf 5973254153) (lf 5973254153)) (node (lf 9224444022773874507946) (lf 6125012663782550487052) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 837764092583575559))) (node (node (node (lf 13221666949) (lf 123154362826848) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 8634085135074296856634) (lf 26941055131685) (lf 26941055131685)) (node (lf 7584096337) (lf 1130514568956166192) (lf 7584096337) (lf 7584096337)) (node (lf 2056379) (lf 7231916392896497319958) (lf 2056379) (lf 2056379))) (node (node (lf 3288473613) (lf 116560313516116) (lf 3288473613) (lf 3288473613)) (node (lf 7084346957107568115856) (lf 1117024662674341964) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5973401685) (lf 7674512142180183867400) (lf 5973401685) (lf 5973401685)) (node (lf 3342661) (lf 7674755351953225105444) (lf 3342661) (lf 3342661))) (node (node (lf 50031738724379) (lf 7896044227642150830124) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 1080992560946430054) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 7305793433487435923464) (lf 15772442819) (lf 15772442819)) (node (lf 3506545) (lf 7969876249829001691198) (lf 3506545) (lf 3506545))) (node (node (lf 11208532131) (lf 1053954475071193164) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 1130494776001740822) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192090831) (lf 7010555458514021908492) (lf 132507192090831) (lf 132507192090831)) (lf 116560313245780))) (node (node (node (lf 92368641532038) (lf 136355549077616) (lf 92368641532038) (lf 92368641532038)) (node (lf 130304007577741) (lf 1080976073640771660) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 1130517868833275972) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 8560172038198548529174) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 116561118822484) (lf 1812111379) (lf 1812111379)) (node (lf 1098977826827436180) (lf 1080980466318475348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909905947) (lf 8781325793804024987656) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391829) (lf 7305793449980110340134) (lf 3391829) (lf 3391829))) (node (node (lf 33537051025429) (lf 1117004869317263404) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926681115943859833552900) (lf 1130480481410842632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13208364209916567371814) (lf 8781559980984648679432) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3539325) (lf 8781623061066245931070) (lf 3539325) (lf 3539325))) (node (node (lf 99517413499013) (lf 1080981570393604182) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495239061920104516) (lf 1130500273828397082) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192107241) (lf 7674521155976508391444) (lf 132507192107241) (lf 132507192107241)) (lf 1080966174479351866)))) (node (node (node (node (lf 1138823) (lf 1053954472319729740) (lf 1138823) (lf 1138823)) (node (lf 128104984289445) (lf 1080992565509881962) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695823) (lf 1130496976098770982) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 8191327227616722354196) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980976582794) (lf 98966516301852) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 131954281152612) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406036) (lf 1130534362313244752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3277083) (lf 8560036932408750424090) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670533) (lf 117659019296854) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911211163) (lf 1117024663345430614) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087583) (lf 7674593206973476683784) (lf 6376087583) (lf 6376087583)) (node (lf 3473761) (lf 7969786166841337839658) (lf 3473761) (lf 3473761))) (node (node (lf 1302679) (lf 1053936877919060012) (lf 1302679) (lf 1302679)) (node (lf 7047012421) (lf 1130485979237498892) (lf 7047012421) (lf 7047012421)) (node (lf 131407546245347) (lf 7674512144379207122956) (lf 131407546245347) (lf 131407546245347)) (node (lf 112161461428300) (lf 8191291228506517274698) (lf 112161461428300) (lf 112161461428300)))) (node (node (node (lf 2483134469) (lf 117656804687958) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 8633995063081749282874) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 1130511270018580522) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 7231871356900223533078) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 837764099965665324) (lf 1302667) (lf 1302667)) (node (lf 132503030849709) (lf 1053954470105006156) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441649815) (lf 7453115184498247565320) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522861) (lf 7453250307880231714852) (lf 3522861) (lf 3522861))) (node (node (lf 188437) (lf 105565197271084) (lf 188437) (lf 188437)) (node (lf 105565935583390) (lf 136354475049056) (lf 105565935583390) (lf 105565935583390)) (node (lf 123710025179345) (lf 7453277314084833198088) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457387) (lf 7231979457584931782704) (lf 3457387) (lf 3457387))) (node (node (lf 105563720745104) (lf 123158188687456) (lf 105563720745104) (lf 105563720745104)) (node (lf 7047094281) (lf 1130496974890811412) (lf 7047094281) (lf 7047094281)) (node (lf 16175177933) (lf 7010501415318493364236) (lf 16175177933) (lf 16175177933)) (lf 918828891312324652))) (node (node (node (lf 319495) (lf 136354475335776) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 136351924912186) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 1130531061630828592) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056413) (lf 7231979443291280621590) (lf 2056413) (lf 2056413))) (node (node (lf 5436219409) (lf 12080971876) (lf 5436219409) (lf 5436219409)) (node (lf 8855301943827497287824) (lf 8634040113371674230868) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6510288981) (lf 5682272789415183171592) (lf 6510288981) (lf 6510288981)) (node (lf 3342663) (lf 7453250308979743342630) (lf 3342663) (lf 3342663))) (node (node (lf 85232590831888008332066826) (lf 8633913990591875072044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 137997837049864) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 8191237149027105013768) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473779) (lf 7674737351848366751806) (lf 3473779) (lf 3473779))) (node (node (lf 11476983971) (lf 116560312877140) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 1130511268676403222) (lf 129206375243971) (lf 129206375243971)) (node (lf 1080995317913600174) (lf 7231979437793722482700) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 16644472971))) (node (node (node (lf 614411) (lf 837761900137103388) (lf 614411) (lf 614411)) (node (lf 1062946280693907596) (lf 116561118265428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 1130531062973005892) (lf 14430134467) (lf 14430134467)) (node (lf 3482023) (lf 8560181045397803286550) (lf 3482023) (lf 3482023))) (node (node (lf 10134659219) (lf 12886278246) (lf 10134659219) (lf 10134659219)) (node (lf 516135) (lf 136353669759060) (lf 516135) (lf 516135)) (node (lf 1558297154224275482) (lf 7305604282303086018568) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359063) (lf 8191237165519779430438) (lf 3359063) (lf 3359063))) (node (node (lf 10537361557) (lf 8855392013067104190508) (lf 10537361557) (lf 10537361557)) (node (lf 954875284410613892) (lf 1130493675550572552) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274597) (lf 8781587002582412951560) (lf 7047274597) (lf 7047274597)) (node (lf 3441023) (lf 8191246189211708604484) (lf 3441023) (lf 3441023))) (node (node (lf 810742502000967812) (lf 12080431194) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121510062301387) (lf 1103492969715548186) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507191877809) (lf 7453232284685629177876) (lf 132507191877809) (lf 132507191877809)) (lf 117660630179926))))) (node (node (node (node (node (lf 548869) (lf 12886007910) (lf 548869) (lf 548869)) (node (lf 783718705347707014) (lf 123157382742112) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121510062301381) (lf 1130531060154433562) (lf 121510062301381) (lf 121510062301381)) (node (lf 1085498367919587536) (lf 7305793440084505690132) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1155085) (lf 864785696924467228) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 117660629811286) (lf 3288719399) (lf 3288719399)) (node (lf 102762974708232082422267924) (lf 1130525565549002822) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260685) (lf 7969930271034297679894) (lf 3260685) (lf 3260685))) (node (node (lf 12013723795) (lf 963882481718313036) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 117654590013526) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 6272631650169745866760) (lf 15101304989) (lf 15101304989)) (node (lf 3359067) (lf 7674755353052736733222) (lf 3359067) (lf 3359067))) (node (node (lf 14832345229) (lf 94564711612460) (lf 14832345229) (lf 14832345229)) (node (lf 6912794691) (lf 1130511267736879112) (lf 6912794691) (lf 6912794691)) (node (lf 16108036264) (lf 8781695088973470040072) (lf 16108036264) (lf 16108036264)) (node (lf 837755301926486044) (lf 8560226106682844512324) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1335435) (lf 1008922873824018516) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 963875885856505914) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214727) (lf 1103492970520854566) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 7231817313704694988822) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 864793393505976348) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1080992566315188330) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 1130534363252768862) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326245) (lf 8191210137324945391642) (lf 3326245) (lf 3326245))) (node (node (lf 954862087519248530) (lf 131952670539866) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9224227823600260169882) (lf 128649974808666) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008928926440472734) (lf 6494019600652427411464) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424613) (lf 8560145027595900534826) (lf 3424613) (lf 3424613))) (node (node (lf 14966579355) (lf 954865387664212026) (lf 14966579355) (lf 14966579355)) (node (lf 7047159879) (lf 1130500272888872972) (lf 7047159879) (lf 7047159879)) (node (lf 131407411962059) (lf 5682272791614206427148) (lf 131407411962059) (lf 131407411962059)) (node (lf 11275395174) (lf 8781650092559614853200) (lf 11275395174) (lf 11275395174)))) (node (node (node (lf 10000343173) (lf 136353804247126) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022243) (lf 1117009268303364154) (lf 129205167022243) (lf 129205167022243)) (node (lf 8781650092566125297862) (lf 1130522265135022122) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16645021910) (lf 8560036930209727168534) (lf 16645021910) (lf 16645021910))) (node (node (lf 1695879) (lf 94569275015212) (lf 1695879) (lf 1695879)) (node (lf 132503030833321) (lf 1053954470105088076) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571222) (lf 6124985639985762959368) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3359035) (lf 7969786163542802956324) (lf 3359035) (lf 3359035))) (node (node (lf 172041) (lf 1008905284121002028) (lf 172041) (lf 172041)) (node (lf 12953567408) (lf 1117024664016519264) (lf 12953567408) (lf 12953567408)) (node (lf 15101305041) (lf 7305766411889671651336) (lf 15101305041) (lf 15101305041)) (node (lf 3309935) (lf 7969876242132420296752) (lf 3309935) (lf 3309935))) (node (node (lf 123158188490896) (lf 16644571316) (lf 123158188490896) (lf 123158188490896)) (node (lf 1663051) (lf 1103492969312894996) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 7453232280287582666764) (lf 62129856929895) (lf 62129856929895)) (lf 94567328858156))) (node (node (node (lf 1630343) (lf 16644104292) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 1117021362931449914) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 1130517868430622782) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 25636487262) (lf 8560145016600784257046) (lf 25636487262) (lf 25636487262))) (node (node (lf 1187977) (lf 105565599891514) (lf 1187977) (lf 1187977)) (node (lf 12148170915) (lf 136353669660756) (lf 12148170915) (lf 12148170915)) (node (lf 136903762043093) (lf 7231799291609604079624) (lf 136903762043093) (lf 136903762043093)) (node (lf 3342667) (lf 7231979452087373643814) (lf 3342667) (lf 3342667))) (node (node (lf 6862900449933387776138) (lf 1008911881190768684) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8338874188302428700867) (lf 138000521404464) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604255219358924836) (lf 7969885227341442498568) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3219847) (lf 7969903271426765963326) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 1080980470881976404) (lf 1351717) (lf 1351717)) (node (lf 1053954476615417994) (lf 1130522263792844822) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856913489) (lf 8781559983183671934988) (lf 62129856913489) (lf 62129856913489)) (lf 963872584167505978)))) (node (node (node (node (lf 548899) (lf 16644571271) (lf 548899) (lf 548899)) (node (lf 97318121824421) (lf 12080431204) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886822541) (lf 1130500274499485732) (lf 130305886822541) (lf 130305886822541)) (node (lf 1085497268139327664) (lf 8560172037099036901396) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 81000834017446539126980612) (lf 837768497206870044) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 136353804714070) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 1130522267282505802) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244303) (lf 8560262110191096102934) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 1053954474265886796) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 1117015867252277334) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927826794610844) (lf 7453223270889304653832) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3490139) (lf 8191291208715307974694) (lf 3490139) (lf 3490139))) (node (node (lf 2080595991) (lf 1008900881242652716) (lf 2080595991) (lf 2080595991)) (node (lf 963883583311200390) (lf 1130517864806744072) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 6124985642184786214924) (lf 1925227) (lf 1925227)) (node (lf 1053928084040663068) (lf 8781560015069509140550) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 1597603) (lf 1080980467862077524) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 105565599350842) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1130522264866586662) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 8191048005539336503318) (lf 2056371) (lf 2056371))) (node (node (lf 647199) (lf 1117004868243521564) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 954875277900152908) (lf 1450033) (lf 1450033)) (node (lf 12617996333166656897046) (lf 6051162634893771505672) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3309863) (lf 7969903251635556663322) (lf 3309863) (lf 3309863))) (node (node (lf 5838659603) (lf 136354475606112) (lf 5838659603) (lf 5838659603)) (node (lf 1564735) (lf 16643833946) (lf 1564735) (lf 1564735)) (node (lf 122609909481630) (lf 7453250292487068925960) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359079) (lf 8560172049193664806954) (lf 3359079) (lf 3359079))) (node (node (lf 12953313437) (lf 102266661814330) (lf 12953313437) (lf 12953313437)) (node (lf 7047094341) (lf 1130517865075179532) (lf 7047094341) (lf 7047094341)) (node (lf 9224444023324234498218) (lf 7453160222693544607756) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 131952670761072))) (node (node (node (lf 11074117765) (lf 128649974726663) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 1053944574500356154) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510223437) (lf 1130507971886301232) (lf 6510223437) (lf 6510223437)) (node (lf 1121531563521933528) (lf 7453250300183650320406) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7600842271574581133446) (lf 136350985945132) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751733905) (lf 1080976068271980620) (lf 106114751733905) (lf 106114751733905)) (node (lf 1777753) (lf 7231790284410349322248) (lf 1777753) (lf 1777753)) (node (lf 3522875) (lf 7969849213937586257956) (lf 3522875) (lf 3522875))) (node (node (lf 1269787) (lf 136351522848812) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 1080992560946430052) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 8191210127429340741640) (lf 6913040483) (lf 6913040483)) (node (lf 3441009) (lf 7305793463174249873470) (lf 3441009) (lf 3441009))) (node (node (lf 2886000675) (lf 1008918478797406284) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 1130534358286712852) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960551) (lf 7453250294686092181516) (lf 7449960551) (lf 7449960551)) (lf 136350985707564))) (node (node (node (lf 79174032212100) (lf 16644104294) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125925) (lf 112163071672396) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 1130534361105285182) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 7674728322658879438870) (lf 3187075) (lf 3187075))) (node (node (lf 1712273) (lf 1053944578661236794) (lf 1712273) (lf 1712273)) (node (lf 99517816152213) (lf 1117015867118059604) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354006221012) (lf 7969669054559328321544) (lf 136354006221012) (lf 136354006221012)) (node (lf 3178833) (lf 8191210143922015158310) (lf 3178833) (lf 3178833))) (node (node (lf 837756402512576650) (lf 1080969475228827692) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 6778626117) (lf 138002668888144) (lf 6778626117) (lf 6778626117)) (node (lf 56631493189671) (lf 7969903241739952013320) (lf 56631493189671) (lf 56631493189671)) (node (lf 3441021) (lf 8560226103384309628990) (lf 3441021) (lf 3441021))) (node (node (lf 99517413499043) (lf 117659824586838) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921869) (lf 1130494776270176282) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138928) (lf 7231799298206673846292) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 102263910350906)))) (node (node (node (node (lf 1204357) (lf 112159514902604) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 128654940913766) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854109071898132620) (lf 1130517866685792292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1666395640378834994) (lf 7674755343157132083220) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 6346382602072256233604) (lf 963869286773473308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 131954281152602) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 1130522267685158992) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227925) (lf 6272640667264605274138) (lf 3227925) (lf 3227925))) (node (node (lf 117108525670547) (lf 1008922876038611028) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584825526706189451290) (lf 136353803976790) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510338135) (lf 7231871349203642138632) (lf 6510338135) (lf 6510338135)) (node (lf 3375457) (lf 8560289140584953397286) (lf 3375457) (lf 3375457))) (node (node (lf 6375596055) (lf 1053936877919043628) (lf 6375596055) (lf 6375596055)) (node (lf 963883583311200390) (lf 1130534357481406472) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630363545429098538) (lf 7231790286609372577804) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 102265856811066) (lf 8191327255104513048646) (lf 102265856811066) (lf 102265856811066)))) (node (node (node (lf 2483101701) (lf 117657073041494) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 918836584605384762) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1130500274902138922) (lf 14966989007) (lf 14966989007)) (node (lf 9224480056518695862450) (lf 8191093041535610290198) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302673) (lf 8855491083462813499420) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795126800) (lf 1117009269511323724) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881991) (lf 7010393326728413020168) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244331) (lf 7453232293481722200100) (lf 3244331) (lf 3244331))) (node (node (lf 117657878806662) (lf 16644374630) (lf 117657878806662) (lf 117657878806662)) (node (lf 106115691405471) (lf 123152148234336) (lf 106115691405471) (lf 106115691405471)) (node (lf 193520556818520) (lf 8781415865796572561416) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359083) (lf 8191264189316566958122) (lf 3359083) (lf 3359083))) (node (node (lf 15100780689) (lf 116561118920788) (lf 15100780689) (lf 15100780689)) (node (lf 7046995977) (lf 1130485979774369812) (lf 7046995977) (lf 7046995977)) (node (lf 16175177963) (lf 6272586616372495335436) (lf 16175177963) (lf 16175177963)) (lf 837764098019508268))) (node (node (node (lf 13221798021) (lf 123154362843232) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350187) (lf 8855446063959214129210) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510223377) (lf 1130517867491098672) (lf 6510223377) (lf 6510223377)) (node (lf 958525) (lf 7305703369191469744150) (lf 958525) (lf 958525))) (node (node (lf 5435957261) (lf 117659825143894) (lf 5435957261) (lf 5435957261)) (node (lf 8855301943827497320616) (lf 963886874530332756) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510288983) (lf 7969660047360073564168) (lf 6510288983) (lf 6510288983)) (node (lf 3211591) (lf 8191264186018032074788) (lf 3211591) (lf 3211591))) (node (node (lf 50031738740763) (lf 837764094731173932) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 136355146186854) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 7453367386077380771848) (lf 15772442787) (lf 15772442787)) (node (lf 3359091) (lf 8560172060188781084734) (lf 3359091) (lf 3359091))) (node (node (lf 11476967587) (lf 1080976072835465292) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 1130496975025029142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090799) (lf 7453277316283856453644) (lf 132507192090799) (lf 132507192090799)) (lf 117659824873558))) (node (node (node (lf 106507) (lf 136355549110384) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 136353133625420) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 1103500669115629636) (lf 14430150867) (lf 14430150867)) (node (lf 3252619) (lf 7674737329858134196246) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 117660630450262) (lf 1812127763) (lf 1812127763)) (node (lf 134152566636692) (lf 136353669742676) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232909840411) (lf 6125012661583527231496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424597) (lf 7453367402570055188518) (lf 3424597) (lf 3424597))) (node (node (lf 33537051025421) (lf 7896161321232462676012) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747289283) (lf 1130484879457419272) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208337187768711561254) (lf 7969930263337716285448) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 3359103) (lf 8781695118660283990078) (lf 3359103) (lf 3359103))) (node (node (lf 810742502202319010) (lf 136353804615766) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1495237412451287052) (lf 1130507970409906202) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192107185) (lf 7969669061156398088212) (lf 132507192107185) (lf 132507192107185)) (lf 136351925231674)))) (node (node (node (node (lf 1204359) (lf 136353133158476) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 136355146793066) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465227) (lf 1130500274633703462) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 8781623037976501747732) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980775231620) (lf 98966516318236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 16644571236) (lf 16040468655) (lf 16040468655)) (node (lf 9002984002601856041108) (lf 1130525566756962392) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326235) (lf 7010528444612839030810) (lf 3326235) (lf 3326235))) (node (node (lf 117110136348821) (lf 136353804517462) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004372998078634) (lf 123152148201562) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 105784551419033653416149022) (lf 7969741112153366380552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490145) (lf 8560081977201117233194) (lf 3490145) (lf 3490145))) (node (node (lf 1564831) (lf 1080958476085936172) (lf 1564831) (lf 1564831)) (node (lf 4765294601) (lf 1130488178260787212) (lf 4765294601) (lf 4765294601)) (node (lf 131407546245323) (lf 7969660049559096819724) (lf 131407546245323) (lf 131407546245323)) (node (lf 116559507939412) (lf 8781587038866296668234) (lf 116559507939412) (lf 116559507939412)))) (node (node (node (lf 4630618117) (lf 117656804704342) (lf 4630618117) (lf 4630618117)) (node (lf 129204361732267) (lf 1117004870256787514) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 1130512369530224682) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 7305658333195195957270) (lf 2040053) (lf 2040053))) (node (node (lf 1433739) (lf 105564660367404) (lf 1433739) (lf 1433739)) (node (lf 106114751783081) (lf 136353132789836) (lf 106114751783081) (lf 106114751783081)) (node (lf 135804653068487) (lf 7674476113383164837896) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178801) (lf 7969759141945038684196) (lf 3178801) (lf 3178801))) (node (node (lf 5972877333) (lf 918833291573428268) (lf 5972877333) (lf 5972877333)) (node (lf 864796144299262110) (lf 1053965465221382240) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321433) (lf 7674638242969750470664) (lf 15101321433) (lf 15101321433)) (node (lf 3506539) (lf 7453340386469849055280) (lf 3506539) (lf 3506539))) (node (node (lf 123155906789520) (lf 12886376548) (lf 123155906789520) (lf 123155906789520)) (node (lf 7047159817) (lf 1130500273425743892) (lf 7047159817) (lf 7047159817)) (node (lf 16175177901) (lf 7453223273088327909388) (lf 16175177901) (lf 16175177901)) (lf 954857688331354156))) (node (node (node (lf 581639) (lf 136354475368544) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 1053944574500454458) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353743) (lf 1130534360165761072) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007277) (lf 7305766419586253045782) (lf 2007277) (lf 2007277))) (node (node (lf 9731940489) (lf 12080971878) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827363070096) (lf 8855401042256591503444) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6510288981) (lf 6124994647185017716744) (lf 6510288981) (lf 6510288981)) (node (lf 3408201) (lf 7674611237864660615206) (lf 3408201) (lf 3408201))) (node (node (lf 85232590957989897477251082) (lf 1116994973712465964) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 137998105485324) (lf 14161600707) (lf 14161600707)) (node (lf 13134604255219359170628) (lf 8560172030501967134728) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3506547) (lf 7969885257028256448574) (lf 3506547) (lf 3506547))) (node (node (lf 12013854883) (lf 1008922876843917396) (lf 12013854883) (lf 12013854883)) (node (lf 129206509461699) (lf 1130512368188047382) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080995317913600174) (lf 7453340366678639755276) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 105565599621178))) (node (node (node (lf 1155211) (lf 105564391833628) (lf 1155211) (lf 1155211)) (node (lf 1062944631225090188) (lf 116561118281812) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 963886882651390098) (lf 1130534361507938372) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3383707) (lf 8781541974282720559126) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 128655746728042) (lf 10403094675) (lf 10403094675)) (node (lf 516119) (lf 8855491114249139077204) (lf 516119) (lf 516119)) (node (lf 1558297154224209946) (lf 7453178234893030866952) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408215) (lf 7453376409769309945894) (lf 3408215) (lf 3408215))) (node (node (lf 10537361549) (lf 1117009267363840044) (lf 10537361549) (lf 10537361549)) (node (lf 112163408068740) (lf 1130494775062216712) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584161895) (lf 8191327221019652587528) (lf 7584161895) (lf 7584161895)) (node (lf 3473791) (lf 8560181070686570725444) (lf 3473791) (lf 3473791))) (node (node (lf 810742502202318980) (lf 128654940913754) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 130306155323595) (lf 1130514567479771162) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057856721) (lf 7453250299084138692628) (lf 132507057856721) (lf 132507057856721)) (lf 117660630212694))))) (node (node (node (node (node (lf 286727) (lf 128655746220039) (lf 286727) (lf 286727)) (node (lf 92370185240710) (lf 1053965470187470944) (lf 92370185240710) (lf 92370185240710)) (node (lf 130306155323589) (lf 1130534358689366042) (lf 130306155323589) (lf 130306155323589)) (node (lf 1085498367919587504) (lf 7453367392674450538516) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 42334217805837) (lf 774704903854850076) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 117660629893206) (lf 4228259887) (lf 4228259887)) (node (lf 12544308434414017740820) (lf 1130531063107223622) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293453) (lf 8191291199919214952470) (lf 3293453) (lf 3293453))) (node (node (lf 14161207443) (lf 112161461059660) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487963) (lf 136353803878486) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832804045) (lf 6493992579054663139336) (lf 14832804045) (lf 14832804045)) (node (lf 3391835) (lf 7969903258232626429990) (lf 3391835) (lf 3391835))) (node (node (lf 121506572181645) (lf 94564845830188) (lf 121506572181645) (lf 121506572181645)) (node (lf 6912925767) (lf 1130512367248523272) (lf 6912925767) (lf 6912925767)) (node (lf 16644907176) (lf 5534689831825006821388) (lf 16644907176) (lf 16644907176)) (node (lf 954848892238331932) (lf 8560262135479863541828) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1597579) (lf 1008922874092453972) (lf 1597579) (lf 1597579)) (node (lf 1044931881915957384) (lf 105565599252538) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989323) (lf 1130514568285077542) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 7305604289999667413014) (lf 2023603) (lf 2023603))) (node (node (lf 253963) (lf 8633913981795782049820) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 136355146891370) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 1130534363923857512) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162407) (lf 7453367395972985421850) (lf 3162407) (lf 3162407))) (node (node (lf 954862087049461892) (lf 16644374618) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094124077) (lf 16643817562) (lf 4094124077) (lf 4094124077)) (node (lf 123160269340830) (lf 7010528434717234380808) (lf 123160269340830) (lf 123160269340830)) (node (lf 3457381) (lf 8781505956480817807402) (lf 3457381) (lf 3457381))) (node (node (lf 12819095703) (lf 963872586918969402) (lf 12819095703) (lf 12819095703)) (node (lf 5973270537) (lf 1130507969470382092) (lf 5973270537) (lf 5973270537)) (node (lf 131407411962027) (lf 7010438364923710062604) (lf 131407411962027) (lf 131407411962027)) (node (lf 11275427942) (lf 8560289168072744091736) (lf 11275427942) (lf 11275427942)))) (node (node (node (lf 11074084997) (lf 123154631229530) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 963872580879171642) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 1130525563669954602) (lf 1712209) (lf 1712209)) (node (lf 136905775456473) (lf 8781397859094644441110) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1433759) (lf 1008900885806055468) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 1080976068271964236) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076770979996205891734) (lf 6272559592575707807752) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3391803) (lf 8560081973902582349860) (lf 3391803) (lf 3391803))) (node (node (lf 5972860937) (lf 98967590043692) (lf 5972860937) (lf 5972860937)) (node (lf 1597507) (lf 128649974825060) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 7453340364479616499720) (lf 15101272273) (lf 15101272273)) (node (lf 3342703) (lf 7674755358550294872112) (lf 3342703) (lf 3342703))) (node (node (lf 1335331) (lf 954875283268862028) (lf 1335331) (lf 1335331)) (node (lf 50032947060803) (lf 1130514567077117972) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584211051) (lf 7674593209172499939340) (lf 7584211051) (lf 7584211051)) (lf 94567328956460))) (node (node (node (lf 139273) (lf 16644137060) (lf 139273) (lf 139273)) (node (lf 97318390292621) (lf 1117024661466382394) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080978823360118928) (lf 1130522266477199422) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 25636487230) (lf 8781505945485701529622) (lf 25636487230) (lf 25636487230))) (node (node (lf 11879456905) (lf 918836589839876154) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 1008922871475208276) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930391) (lf 7305586267904576503816) (lf 136904298930391) (lf 136904298930391)) (node (lf 3391821) (lf 7305766428382346068006) (lf 3391821) (lf 3391821))) (node (node (lf 711654513434574986) (lf 105564659810348) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1613893) (lf 138001460928574) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 8191246156226359771144) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375485) (lf 8191264200311683235902) (lf 3375485) (lf 3375485))) (node (node (lf 1315075282931302404) (lf 136353670398036) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1053955576127045770) (lf 1130525562327777302) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856913457) (lf 8781587004781436207116) (lf 62129856913457) (lf 62129856913457)) (lf 102263641817146)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954875280248963148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 128654940913764) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132676) (lf 1130507971080994852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 7674737328758622568468) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 105565197139996) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 12885721178) (lf 7449468971) (lf 7449468971)) (node (lf 121510330785989) (lf 1130525565817438282) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260687) (lf 8781623039076013375510) (lf 3260687) (lf 3260687))) (node (node (lf 5704491029) (lf 1080976072030158924) (lf 5704491029) (lf 5704491029)) (node (lf 11584834534455804051498) (lf 1053959967663226966) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1826911) (lf 7674584199774221926408) (lf 1826911) (lf 1826911)) (node (lf 3211615) (lf 8560226090190170095654) (lf 3211615) (lf 3211615))) (node (node (lf 4228112411) (lf 8634085127377715462188) (lf 4228112411) (lf 4228112411)) (node (lf 113263053914246) (lf 1130522262853320712) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076604459) (lf 6272559594774731063308) (lf 61030076604459) (lf 61030076604459)) (node (lf 136349911932956) (lf 7969930297422576746566) (lf 136349911932956) (lf 136349911932956)))) (node (node (node (lf 7158066364012550996100) (lf 136353670029396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747488291) (lf 1053947878404079674) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449862223) (lf 1130525563401519142) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 6125057705276382412822) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 1053928081826021404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 954875278034370636) (lf 62125695672337) (lf 62125695672337)) (node (lf 12617969311018801217558) (lf 6124949611188743929864) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3326247) (lf 8191264180520473935898) (lf 3326247) (lf 3326247))) (node (node (lf 712727) (lf 16644374628) (lf 712727) (lf 712727)) (node (lf 516155) (lf 1080992560946430042) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 7674611221371986198536) (lf 1843297) (lf 1843297)) (node (lf 3408231) (lf 7453376411968333201450) (lf 3408231) (lf 3408231))) (node (node (lf 15100797085) (lf 1053944579466543162) (lf 15100797085) (lf 15100797085)) (node (lf 5436383241) (lf 1130522263121756172) (lf 5436383241) (lf 5436383241)) (node (lf 9224444023324234301610) (lf 7674521151578461880332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 16644374663))) (node (node (node (lf 13221601413) (lf 128652189450330) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 1080966172667232314) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965261) (lf 1130511270421233712) (lf 7583965261) (lf 7583965261)) (node (lf 136905574121688) (lf 7674611229068567592982) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1187857) (lf 12886376616) (lf 1187857) (lf 1187857)) (node (lf 132504104607913) (lf 136353132888140) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287348821) (lf 7305577260705321746440) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 8781505953182282924068) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 864793394579718188) (lf 32437673631771) (lf 32437673631771)) (node (lf 5570650179) (lf 136355146186852) (lf 5570650179) (lf 5570650179)) (node (lf 7181475939) (lf 8560145008904202862600) (lf 7181475939) (lf 7181475939)) (node (lf 3457393) (lf 7453367415764194721854) (lf 3457393) (lf 3457393))) (node (node (lf 3422904355) (lf 112162266447948) (lf 3422904355) (lf 3422904355)) (node (lf 99739700883462732043010058) (lf 1130488178931875862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960527) (lf 7969759128750899150860) (lf 7449960527) (lf 7449960527)) (lf 102266662117434))) (node (node (node (lf 756683911430455428) (lf 16644137062) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318390243469) (lf 112163071754316) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1130512371275055172) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 7969876227838769135638) (lf 3195139) (lf 3195139))) (node (node (lf 14027202705) (lf 1080966176425508922) (lf 14027202705) (lf 14027202705)) (node (lf 134152566751396) (lf 116555078467668) (lf 134152566751396) (lf 134152566751396)) (node (lf 136354476007638) (lf 8191029983444245594120) (lf 136354476007638) (lf 136354476007638)) (node (lf 3342673) (lf 8560145025396877279270) (lf 3342673) (lf 3342673))) (node (node (lf 1286173) (lf 918828888695078956) (lf 1286173) (lf 1286173)) (node (lf 6778691653) (lf 138003608412254) (lf 6778691653) (lf 6778691653)) (node (lf 61029808136231) (lf 8191264170624869285896) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473789) (lf 8781587032269226901566) (lf 3473789) (lf 3473789))) (node (node (lf 99517413531813) (lf 117659824603222) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 765696606900404250) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792661942320) (lf 7305586274501646270484) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1053944576446644282)))) (node (node (node (node (lf 1335429) (lf 1008918476045942860) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 131953475846246) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854107422429315212) (lf 1130525563267301412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 7969903248337021779988) (lf 2023669) (lf 2023669))) (node (node (lf 7526974222789667537028) (lf 98966516219932) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 16644571226) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 1130525566220091472) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162395) (lf 7453232287984164061210) (lf 3162395) (lf 3162395))) (node (node (lf 117110136283283) (lf 116559507652692) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276715) (lf 8855491115348650704982) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338079) (lf 7305658325498614562824) (lf 6510338079) (lf 6510338079)) (node (lf 3408225) (lf 7010555475006696325162) (lf 3408225) (lf 3408225))) (node (node (lf 6375858207) (lf 1080958476085919788) (lf 6375858207) (lf 6375858207)) (node (lf 5436399685) (lf 1103463281961631756) (lf 5436399685) (lf 5436399685)) (node (lf 1630363545428901930) (lf 7305577262904345001996) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 12886278279) (lf 8560262136579375169606) (lf 12886278279) (lf 12886278279)))) (node (node (node (lf 4630585349) (lf 1008923973335646294) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 918836585276473402) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 855777395541000234) (lf 16040730831) (lf 16040730831)) (node (lf 2007157) (lf 6272640665065582018582) (lf 2007157) (lf 2007157))) (node (node (lf 1433745) (lf 1117021360918183964) (lf 1433745) (lf 1433745)) (node (lf 1369155862660497424) (lf 963882476483821644) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122610110881943) (lf 7231754255613330292744) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260715) (lf 7674593222366639472676) (lf 3260715) (lf 3260715))) (node (node (lf 117658348609670) (lf 1080992564704575594) (lf 117658348609670) (lf 117658348609670)) (node (lf 864796144299262110) (lf 1053965465221365856) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 193520556818512) (lf 7231916385199915925512) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391851) (lf 8560199070791429079082) (lf 3391851) (lf 3391851))) (node (node (lf 15101075613) (lf 117660630548566) (lf 15101075613) (lf 15101075613)) (node (lf 7047159889) (lf 1130488178797658132) (lf 7047159889) (lf 7047159889)) (node (lf 15906726093) (lf 7010456379322219577356) (lf 15906726093) (lf 15906726093)) (lf 105564659351559))) (node (node (node (lf 73735) (lf 1053965467436007520) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 102261427306554) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 1130522265537675312) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 25502318652) (lf 7453277321781414592534) (lf 25502318652) (lf 25502318652))) (node (node (lf 3288473609) (lf 12080971866) (lf 3288473609) (lf 3288473609)) (node (lf 8855234388183685070992) (lf 8265105231896812109908) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6510288983) (lf 8191020976244990836744) (lf 6510288983) (lf 6510288983)) (node (lf 3227975) (lf 8781650068370359042084) (lf 3227975) (lf 3227975))) (node (node (lf 50031738707987) (lf 837764095402262572) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 136355548889190) (lf 14161584323) (lf 14161584323)) (node (lf 128658095751330) (lf 7674728314962298044424) (lf 128658095751330) (lf 128658095751330)) (node (lf 3391859) (lf 8781532989073698357310) (lf 3391859) (lf 3391859))) (node (node (lf 12013838499) (lf 136353133527116) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 1130500273559961622) (lf 113813212455107) (lf 113813212455107)) (node (lf 131957436268750) (lf 7969786150348663422988) (lf 131957436268750) (lf 131957436268750)) (lf 117659824906326))) (node (node (node (lf 221195) (lf 774711505353801756) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 963886881375436884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1130522266879852612) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 7969885235038023893014) (lf 3318163) (lf 3318163))) (node (node (lf 3422773267) (lf 12886278234) (lf 3422773267) (lf 3422773267)) (node (lf 516147) (lf 1053958868151615572) (lf 516147) (lf 516147)) (node (lf 50033349713947) (lf 7010456377123196321800) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473749) (lf 7674728331454972461094) (lf 3473749) (lf 3473749))) (node (node (lf 1279055281468424212) (lf 8265096202707324796972) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 117111747289221) (lf 1130485978969063432) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 8191291192222633558024) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 7674737355146901635140) (lf 3383707) (lf 3383707))) (node (node (lf 774711505958748292) (lf 123157382692954) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1495239061920055308) (lf 1130511268944838682) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192074449) (lf 7453178241490100633620) (lf 132507192074449) (lf 132507192074449)) (lf 112163072041036)))) (node (node (node (node (lf 1335431) (lf 136353133191244) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 136355549446256) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 1130507971215212582) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 8781695095570539806740) (lf 2007219) (lf 2007219))) (node (node (lf 139275) (lf 1053941279321047068) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 128655746220134) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 1130531064315183192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3440925) (lf 7453250302382673575962) (lf 3440925) (lf 3440925))) (node (node (lf 117110136283269) (lf 11275108442) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998078618) (lf 1053965465221333082) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025162959) (lf 8191102041038283653128) (lf 123710025162959) (lf 123710025162959)) (node (lf 3514795) (lf 7231979454286396899370) (lf 3514795) (lf 3514795))) (node (node (lf 1826975) (lf 136350985404460) (lf 1826975) (lf 1826975)) (node (lf 5973352519) (lf 1130493675819008012) (lf 5973352519) (lf 5973352519)) (node (lf 131407546245291) (lf 8191020978444014092300) (lf 131407546245291) (lf 131407546245291)) (node (lf 117659019567190) (lf 8781650089261079969866) (lf 117659019567190) (lf 117659019567190)))) (node (node (node (lf 2483200005) (lf 117654589980683) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431523) (lf 8265096210403906191418) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 1103492970789290026) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 7453232285785140805654) (lf 2007253) (lf 2007253))) (node (node (lf 1695883) (lf 918828893258481708) (lf 1695883) (lf 1695883)) (node (lf 132504104607919) (lf 1008918473428697164) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976533143) (lf 7969624018563054534664) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211569) (lf 8560054952304818077732) (lf 3211569) (lf 3211569))) (node (node (lf 188425) (lf 954862088592457772) (lf 188425) (lf 188425)) (node (lf 105565935485086) (lf 1080987063388258400) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321425) (lf 7969786148149640167432) (lf 15101321425) (lf 15101321425)) (node (lf 3211631) (lf 7969849220534656024624) (lf 3211631) (lf 3211631))) (node (node (lf 123158188507292) (lf 12886376550) (lf 123158188507292) (lf 123158188507292)) (node (lf 12101532535098593296452) (lf 1130507970007253012) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15906480301) (lf 7969732107153134878732) (lf 15906480301) (lf 15906480301)) (lf 963864887586111532))) (node (node (node (lf 1122439) (lf 9060532324) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 1080966172667330618) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 1130511271360757822) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941725) (lf 7453340372176197894166) (lf 1941725) (lf 1941725))) (node (node (lf 1187981) (lf 128654941421674) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 1117010369559838804) (lf 1466419) (lf 1466419)) (node (lf 729173) (lf 6272568599774962565128) (lf 729173) (lf 729173)) (node (lf 3490121) (lf 8560054953404329705510) (lf 3490121) (lf 3490121))) (node (node (lf 85232590957989897410068490) (lf 918839888643194924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 137999045009434) (lf 15235342531) (lf 15235342531)) (node (lf 13134604255219359170596) (lf 8781532959386884407304) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3252619) (lf 8560181067388035842110) (lf 3252619) (lf 3252619))) (node (node (lf 15235080355) (lf 116560312959060) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 1130514567211335702) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436039342) (lf 8781505939988143390732) (lf 131957436039342) (lf 131957436039342)) (lf 105565599653946))) (node (node (node (lf 1269899) (lf 918826693429919772) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 1053958873923010644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 1130514570432561222) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 7674755344256643710998) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 131954281611376) (lf 12013707411) (lf 12013707411)) (node (lf 319511) (lf 1117021364676280404) (lf 319511) (lf 319511)) (node (lf 1558295504352788506) (lf 7674539163777948139528) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424599) (lf 7674737338654227218470) (lf 3424599) (lf 3424599))) (node (node (lf 86322065875085) (lf 8265105209906579554348) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561454579844) (lf 1130496974085505032) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584161893) (lf 8560262102494514708488) (lf 7584161893) (lf 7584161893)) (node (lf 3506559) (lf 8560199085085080240196) (lf 3506559) (lf 3506559))) (node (node (lf 1368103) (lf 131953475846234) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 1130517866014703642) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856689) (lf 7453277320681902964756) (lf 132507057856689) (lf 132507057856689)) (lf 12886040666))))) (node (node (node (node (node (lf 286739) (lf 128655746457706) (lf 286739) (lf 286739)) (node (lf 95668787273862) (lf 1080987067951743072) (lf 95668787273862) (lf 95668787273862)) (node (lf 114912724033677) (lf 1130494776941264932) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085498367919390896) (lf 7674728321559367811092) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 80999653353768227677749252) (lf 774704904660156444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 1053959973434638422) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486509076) (lf 1130534361642156102) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162383) (lf 8560226081394077073430) (lf 3162383) (lf 3162383))) (node (node (lf 12013756563) (lf 1008918477992099916) (lf 12013756563) (lf 12013756563)) (node (lf 33539064422427) (lf 1008923971121053782) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832803997) (lf 7231862342004387381256) (lf 14832803997) (lf 14832803997)) (node (lf 3440987) (lf 8560199068592405823526) (lf 3440987) (lf 3440987))) (node (node (lf 990878240020267148) (lf 1053936877918961708) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 1103492968507588616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549880488) (lf 5682263784414951669772) (lf 136355549880488) (lf 136355549880488)) (node (lf 963856091493089308) (lf 8781650085962545086532) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 1335443) (lf 116557293060180) (lf 1335443) (lf 1335443)) (node (lf 1044931881915941000) (lf 1008911882130292794) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449731147) (lf 936839989810561062) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 7674539171474529533974) (lf 2056419) (lf 2056419))) (node (node (lf 647175) (lf 918839887569453084) (lf 647175) (lf 647175)) (node (lf 16040583343) (lf 136355549544560) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 5460866824533992112136) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 7453376403172240179226) (lf 3211559) (lf 3211559))) (node (node (lf 7822230220957683957892) (lf 1053965469382164576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094124061) (lf 128649974825050) (lf 4094124061) (lf 4094124061)) (node (lf 123160269275294) (lf 7231889363602151653384) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506533) (lf 7453367404769078444074) (lf 3506533) (lf 3506533))) (node (node (lf 14966579351) (lf 102266661716026) (lf 14966579351) (lf 14966579351)) (node (lf 7047012361) (lf 1130512367516958732) (lf 7047012361) (lf 7047012361)) (node (lf 131407411765419) (lf 7231799293808627335180) (lf 131407411765419) (lf 131407411765419)) (lf 128654135844970))) (node (node (node (lf 13221568645) (lf 9060532314) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 102261293006906) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465229) (lf 1130531061228175402) (lf 5436465229) (lf 5436465229)) (node (lf 136905708437736) (lf 7010528442413815775254) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1695903) (lf 94569275113516) (lf 1695903) (lf 1695903)) (node (lf 132504104607917) (lf 136353132871756) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061472918) (lf 6493920521460625080328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3440955) (lf 7231979450987862016036) (lf 3440955) (lf 3440955))) (node (node (lf 729109) (lf 98967590060076) (lf 729109) (lf 729109)) (node (lf 4765294659) (lf 131948912361572) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764496) (lf 7674701293364533772296) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375473) (lf 7969930285327948841008) (lf 3375473) (lf 3375473))) (node (node (lf 2617548835) (lf 963882482523619404) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1130517865612050452) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211047) (lf 7010528436916257636364) (lf 7584211047) (lf 7584211047)) (lf 1053936880133685292))) (node (node (node (lf 92918464454789) (lf 128649974824967) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304007577771) (lf 954875284074168396) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080987069898670224) (lf 1130525565012131902) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 25636356158) (lf 7305793441184017317910) (lf 25636356158) (lf 25636356158))) (node (node (lf 14026940553) (lf 1008908582387449914) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 8634085149367948017748) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 7453160220494521352200) (lf 136904298930389) (lf 136904298930389)) (node (lf 3457357) (lf 7453340380972290916390) (lf 3457357) (lf 3457357))) (node (node (lf 837756402579759242) (lf 105564659826732) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 55531042021443) (lf 138001997799494) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616103) (lf 8560181037701221892104) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391869) (lf 8560199081786545356862) (lf 3391869) (lf 3391869))) (node (node (lf 1315106069256880132) (lf 117659824504918) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1679437) (lf 1130534358420930582) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 5682272796012252938260) (lf 62129856716849) (lf 62129856716849)) (lf 102263910252602)))) (node (node (node (node (lf 1106053) (lf 954875280517398604) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 131953475846244) (lf 128104447402149) (lf 128104447402149)) (node (lf 8117504253868195217548) (lf 1130512369127571492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 7969885233938512265236) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 918833290499686428) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 12885737562) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237829) (lf 1130531063375659082) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293455) (lf 8781695096670051434518) (lf 3293455) (lf 3293455))) (node (node (lf 10182981046450943836164) (lf 136353133428812) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11584834534455804051482) (lf 136353803960406) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690034775) (lf 6272640657369000624136) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277151) (lf 8191327237512327004198) (lf 3277151) (lf 3277151))) (node (node (lf 6375596059) (lf 8855446056262632734764) (lf 6375596059) (lf 6375596059)) (node (lf 117661100425350) (lf 1130525561388253192) (lf 117661100425350) (lf 117661100425350)) (node (lf 58830516477995) (lf 6493920523659648335884) (lf 58830516477995) (lf 58830516477995)) (node (lf 136349911965724) (lf 8191291226307494019142) (lf 136349911965724) (lf 136349911965724)))) (node (node (node (lf 872488965) (lf 136353670062164) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 1080969476168351802) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 1130531060959739942) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 7010501420816051503126) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 1053928081826037788) (lf 1187979) (lf 1187979)) (node (lf 1369121227842879504) (lf 8634031101774372962380) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12617996333166656798742) (lf 6272523563778688778248) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3162411) (lf 8560199061995336056858) (lf 3162411) (lf 3162411))) (node (node (lf 86871553228934) (lf 128654135607398) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228341791) (lf 136355146186842) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457315920) (lf 7969759126551875895304) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424615) (lf 7674755355251759988778) (lf 3424615) (lf 3424615))) (node (node (lf 15101075615) (lf 136351925567546) (lf 15101075615) (lf 15101075615)) (node (lf 7047159877) (lf 1130525561656688652) (lf 7047159877) (lf 7047159877)) (node (lf 9224435015574619766954) (lf 7969669056758351577100) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 16644374667))) (node (node (node (lf 11074183301) (lf 16644137050) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1008908577824047162) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1130512369932877872) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056427) (lf 8191120063133374562326) (lf 2056427) (lf 2056427))) (node (node (lf 1140957193) (lf 112162267005004) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607889) (lf 1117021364139409484) (lf 132504104607889) (lf 132504104607889)) (node (lf 5973401685) (lf 7453151213295266594824) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 7674728330355460833316) (lf 3547567) (lf 3547567))) (node (node (lf 50029725442067) (lf 7527109346167288709164) (lf 50029725442067) (lf 50029725442067)) (node (lf 6644392003) (lf 136355548889188) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 8781505937789120135176) (lf 7181492323) (lf 7181492323)) (node (lf 3482023) (lf 7674728344649111994430) (lf 3482023) (lf 3482023))) (node (node (lf 6644129827) (lf 112162266464332) (lf 6644129827) (lf 6644129827)) (node (lf 99740291179273090748661770) (lf 1130493676490096662) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 8560054939110678544396) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 12886376583))) (node (node (node (lf 92368171745412) (lf 136355146457194) (lf 92368171745412) (lf 92368171745412)) (node (lf 130304007577765) (lf 1053954475876499532) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 1130514570298343492) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 8191237156723686408214) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 112163072311372) (lf 1204243) (lf 1204243)) (node (lf 134152566751380) (lf 1053958868151599188) (lf 134152566751380) (lf 134152566751380)) (node (lf 136354476007636) (lf 8559964864919107715080) (lf 136354476007636) (lf 136354476007636)) (node (lf 3375445) (lf 8781505954281794551846) (lf 3375445) (lf 3375445))) (node (node (lf 15944730714125) (lf 8633995055385167888428) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 138004682154094) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208364209916567371846) (lf 8560199052099731406856) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3506557) (lf 8560262132181328658494) (lf 3506557) (lf 3506557))) (node (node (lf 99517145063557) (lf 1053959972629332054) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388872717) (lf 1130496975293464602) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792259289136) (lf 7453160227091591118868) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1053944576715079738)))) (node (node (node (node (lf 1597573) (lf 112159246549068) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 16644472934) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854109071898083468) (lf 1130534359360454692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056437) (lf 8560226080294565445652) (lf 2056437) (lf 2056437))) (node (node (lf 7527046280383705464964) (lf 1008905283047260188) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 128655746220132) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406084) (lf 1130531063778312272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195163) (lf 8191102050933888303130) (lf 3195163) (lf 3195163))) (node (node (lf 99516339626117) (lf 136353670299732) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015911276699) (lf 1117021364810498134) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087639) (lf 7453232278088559411208) (lf 6376087639) (lf 6376087639)) (node (lf 3440993) (lf 7453277332776530870314) (lf 3440993) (lf 3440993))) (node (node (lf 1302683) (lf 136350985388076) (lf 1302683) (lf 1302683)) (node (lf 5973270597) (lf 1130484879725854732) (lf 5973270597) (lf 5973270597)) (node (lf 1630361895557480490) (lf 7453151215494289850380) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 12886278283) (lf 8560289158177139441734) (lf 12886278283) (lf 12886278283)))) (node (node (node (lf 1409392645) (lf 1008923973604081750) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 918836585410691130) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 1130507971483648042) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 7010510428015306260502) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 98967590600748) (lf 1695889) (lf 1695889)) (node (lf 97318524526761) (lf 1117010369022967884) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804250415303) (lf 7305541231908302716936) (lf 135804250415303) (lf 135804250415303)) (node (lf 3309867) (lf 7010528450110397169700) (lf 3309867) (lf 3309867))) (node (node (lf 1543675913) (lf 136355549347952) (lf 1543675913) (lf 1543675913)) (node (lf 105565935583406) (lf 1080987063388242016) (lf 105565935583406) (lf 105565935583406)) (node (lf 193520556769360) (lf 7305703361494888349704) (lf 193520556769360) (lf 193520556769360)) (node (lf 3441003) (lf 8781650071668893925418) (lf 3441003) (lf 3441003))) (node (node (lf 15101075601) (lf 12886376538) (lf 15101075601) (lf 15101075601)) (node (lf 5973352457) (lf 1130494775867523092) (lf 5973352457) (lf 5973352457)) (node (lf 15906726061) (lf 7453178237092054122508) (lf 15906726061) (lf 15906726061)) (lf 105564660097068))) (node (node (node (lf 188423) (lf 1080987064931844192) (lf 188423) (lf 188423)) (node (lf 33538124898341) (lf 1080966172667314234) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085573325) (lf 1130525564072607792) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056429) (lf 7969786155846221561878) (lf 2056429) (lf 2056429))) (node (node (lf 5435957257) (lf 123157383282784) (lf 5435957257) (lf 5435957257)) (node (lf 8855301943827497320592) (lf 963886875335639124) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 729175) (lf 8559955857719852957704) (lf 729175) (lf 729175)) (node (lf 3293511) (lf 7010528451209908797478) (lf 3293511) (lf 3293511))) (node (node (lf 85231410240267290920763402) (lf 837764095536480300) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 1117024664687607914) (lf 15235326147) (lf 15235326147)) (node (lf 57731139264581) (lf 7969876220142187741192) (lf 57731139264581) (lf 57731139264581)) (node (lf 3424627) (lf 7453376422963449479230) (lf 3424627) (lf 3424627))) (node (node (lf 15235063971) (lf 963886880570130516) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 1130507970141470742) (lf 129206509478091) (lf 129206509478091)) (node (lf 131957436268718) (lf 8560081960708442816524) (lf 131957436268718) (lf 131957436268718)) (lf 16644472967))) (node (node (node (lf 352267) (lf 98967322066972) (lf 352267) (lf 352267)) (node (lf 1062946280693907620) (lf 116561118183508) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 1130525565414785092) (lf 14295916691) (lf 14295916691)) (node (lf 3416479) (lf 8191246163922941165590) (lf 3416479) (lf 3416479))) (node (node (lf 5570256915) (lf 123158188589152) (lf 5570256915) (lf 5570256915)) (node (lf 417831) (lf 1080980466318491732) (lf 417831) (lf 417831)) (node (lf 1558297154224275530) (lf 7231817306008113594376) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490133) (lf 7969876236634862157862) (lf 3490133) (lf 3490133))) (node (node (lf 1279055281468375052) (lf 954857685714108460) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 116561924366530) (lf 1130488177992351752) (lf 116561924366530) (lf 116561924366530)) (node (lf 62129454243941) (lf 8560226073697495678984) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408255) (lf 7969885260326791331908) (lf 3408255) (lf 3408255))) (node (node (lf 810740302977712260) (lf 12080414810) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912724082885) (lf 1130512368456482842) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192074417) (lf 7453223277486374420500) (lf 132507192074417) (lf 132507192074417)) (lf 116561118552148)))) (node (node (node (node (lf 1597575) (lf 963886877818667092) (lf 1597575) (lf 1597575)) (node (lf 792726454291169416) (lf 918839889582719034) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376005711) (lf 1130511269750145062) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 6272586621870053474326) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 1080962877085319196) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 131954281152614) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834291348) (lf 1130534362850115672) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178789) (lf 7453277323980437848090) (lf 3178789) (lf 3178789))) (node (node (lf 810733704834072708) (lf 11275124826) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998013082) (lf 136354475016282) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025162911) (lf 8560036922513145774088) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375461) (lf 7453340383171314171946) (lf 3375461) (lf 3375461))) (node (node (lf 10671579287) (lf 8855491092258906521644) (lf 10671579287) (lf 10671579287)) (node (lf 7047094343) (lf 1130494775330652172) (lf 7047094343) (lf 7047094343)) (node (lf 130307900334283) (lf 8559955859918876213260) (lf 130307900334283) (lf 130307900334283)) (node (lf 123156577706080) (lf 8560262142076933308496) (lf 123156577706080) (lf 123156577706080)))) (node (node (node (lf 4630683653) (lf 1053959969877868630) (lf 4630683653) (lf 4630683653)) (node (lf 129204227498147) (lf 954865382295502906) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 1130514568553513002) (lf 16040714439) (lf 16040714439)) (node (lf 2007221) (lf 7969741119849947774998) (lf 2007221) (lf 2007221))) (node (node (lf 1302663) (lf 954857690277511212) (lf 1302663) (lf 1302663)) (node (lf 106114751766697) (lf 1117015866581188684) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002144061571270) (lf 5534689829625983565832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309873) (lf 7010555471708161441828) (lf 3309873) (lf 3309873))) (node (node (lf 5972877321) (lf 963869287847215148) (lf 5972877321) (lf 5972877321)) (node (lf 105015844126878) (lf 8855491120846208843872) (lf 105015844126878) (lf 105015844126878)) (node (lf 123709890961617) (lf 8781442887394336833544) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244399) (lf 7453367408067613327408) (lf 3244399) (lf 3244399))) (node (node (lf 1008911880251736208) (lf 128655746826346) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12101532535097922191368) (lf 1103489670777962516) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1080994218401956012) (lf 8560027917512914272268) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 94564040146951))) (node (node (node (lf 1237127) (lf 128651921014884) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 136351924928570) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178579089) (lf 1130512370872401982) (lf 132505178579089) (lf 132505178579089)) (node (lf 137455329968348) (lf 7969849206241004863510) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 11879456909) (lf 131953476305008) (lf 11879456909) (lf 11879456909)) (node (lf 483379) (lf 1008922871206723668) (lf 483379) (lf 483379)) (node (lf 794713) (lf 6493929528659879837704) (lf 794713) (lf 794713)) (node (lf 3195211) (lf 7453277330577507614758) (lf 3195211) (lf 3195211))) (node (node (lf 87421711769747) (lf 954868685662224428) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161633475) (lf 137999716098084) (lf 14161633475) (lf 14161633475)) (node (lf 13134550210374361710628) (lf 7453376393276635529224) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3449251) (lf 8781541996272953114686) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 116560312975444) (lf 12013887651) (lf 12013887651)) (node (lf 8634004080183119200394) (lf 936831193717538838) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344681134) (lf 7674728317161321299980) (lf 131407344681134) (lf 131407344681134)) (lf 918836587893719098))) (node (node (node (lf 1400971) (lf 1053934682251280412) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 1080980471687282772) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623812) (lf 1130517868967493702) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195149) (lf 7969903249436533407766) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 16644571304) (lf 14161191059) (lf 14161191059)) (node (lf 4228276263) (lf 1117024663211212884) (lf 4228276263) (lf 4228276263)) (node (lf 15101305045) (lf 7969687068957837836296) (lf 15101305045) (lf 15101305045)) (node (lf 3473751) (lf 7969885243834116915238) (lf 3473751) (lf 3473751))) (node (node (lf 10537312397) (lf 8634040091381441675308) (lf 10537312397) (lf 10537312397)) (node (lf 116561924366468) (lf 1130500272620437512) (lf 116561924366468) (lf 116561924366468)) (node (lf 136905372803241) (lf 8781623031379431981064) (lf 136905372803241) (lf 136905372803241)) (node (lf 774704907143184412) (lf 7969930296323065118788) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 10847144907794593103878) (lf 16644472922) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 1130522264061280282) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057660081) (lf 7231979442191768993812) (lf 132507057660081) (lf 132507057660081)) (lf 123158188318816))))))
set_option maxRecDepth 524288 in
private def p36569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ce2e58946a1632fc40c58bd4a15f2f5409c8bbaa15b01ec0bf9072a1571b7c1e750a98e821a62853c19b019523a6328822b0b9623a2852c64f1192172c4635099854641f284ac19b067d029632b86510c9e029484a807b2132424c151907504ee07641265093a132029432b86512126062483a827721470a7c19f5093a12641d462d50a1857e01b2849d0991862425403d80a5049e195c328864f055609dc14f824d002a009c19c8c0500ea424c84e80d901aa32647e18b92a13f12fc09850938ca20a7c327909500f6093400e9093083241c406581a919454276141805920f142660cd9098a13705ec3df5099a1322e4c328906d067e0a8c61882fd17ce04bc07c81431795426684a804b00ba424c035509780ba01a284ac0a520ea424632b86510c9e09e413e807f053e4242849c0a50cae194432780af016602d419d82c501ba09e413e909183a60932052c8851892029483a8c5b04aa2ec406e8885189241d462d80a504aa2ec403d8251182e012c836809302fe2f2c025814300d62e4a847c64f20320ffc1fe8c8718f60e5464c508d8d2e421e3b18688a0eb066c328829906820cea3e0c04100d91efe328807d02cd0ce60d0903e845f03e409740a58336221462486510672254c3278987045e1f043df80a500ee3fe405a829918b641d464c8fc7194641c484690788673221419c8c48a10b1dd43a948858ca2193c03f88848673066c05280770672328c7fc827f05460a646188c5b00b2421219cc0770672066c0528651210e0cfa846c0d101aa2ec45c9908b808201aa843d0710c9e02ec064827f05460a6483d8c3118b6301402c907909e641d40689087192142261fe83e0a10f0f8464c83fd17610ce619c8ca317ce015c052907d04fe0a6414f8c5b189201dc842d0751f8e326283ec19b1ff3194419f497f81023fe219ccbe700ae066c3289071067201e42798c05067e01f43288167014a09fc14c8c5b20f203440bd8bb092fb194419b49518cea1aaa19cc5110a2e14340cd833916de194432786290c3e3244040901920fa1324624897d12a225fc2a685910e6619ec3b29085180a059c0b5802907ca03240da833aa10b0c1c32a50838b2242063bb87358ed21cd283fc6ab015a19d4347507b8ca241ea83ec6510c9e221614f824883f732640f9cfc7194502963288189014a0cfa054c1f3002a07ea052c1890ca202ec06482a305320a7c83e8c3118b6312465181cb0a4e0cdc0c480a9014a027c83f82af180a1aec33586af036a08c40a9814d110941fe32881b502cd41f63288193031e2f9c602907b820205aa83cc2af20ef02b435d87610d0d41d632780d9055e1aec3358687015a106c20e906ea0e7012404950718c9e10a4212906f990e4064648506d8ca202fc060833ea0d719440599069816a0cfa037c05d00dd419e30f86170c8d419603082a320c70744101474d8ef617ac33cc6790e9941860718068a07f19444c9c07d02d52556314861f071a0e3c21e84c28cef10f42a3433992aa0cac4cb83390eaa19dc4c1c7770cc925564c1898b0a2240fc65143398ca2255416f89830c9e264c5b7861f0c2e26442a7861308de25dc2738648866f0ce40628336a0bf10d42ef505d8c7a138c324505b83b6077431950598c7a197a0bac15102e9415e33d90558eca1952829c57f05a14146826852e89530e14254504f8a66413638a87678cee1d9c32a504b9ffa00b2824c5330c7211b438b86f30901411e02581f4a08b18ec23984e302361262821c52f20831bc43b48714a07f265c290850d13160cac33387730cf61c4c320903b207b132c299503b8c7619223abc7570c251a7634e86f38ebe1bca81cc0eb019540de02781f4a06b1bbc381c7750e0540ce37786f98eea1be2818c651063a0c7c1738246a05f0b3c15e80caa05b009c0148554a0571354814c12d0955409e14f824488d3198c2f487730eea1d1a230c461016e11a2812c639099e11b423f5023802600a41bc41d583aa074c1905021863a0c8480fc07f03a60a7c123501b89fe406a80ec501203706f40dd819b0685131e1ac84c6a033020421b835907c9405e31f82eca02b40546b9839f1ac540568068d7707463582809c2b30d4a40463b086ba86431944190500f816e031c0dd500d876a0e746b3500b80c60e32804c0e300d5401e17082eca00b06742935003817a030c01650018c6e158c7ffc6550e461d7c3b54ffd83aa075c3194ffb80c610dc1c54ff988720f927fbc6410a413fd62dc85bd13293fce071819903713fc622080ca9fdf14042094fed833a148a7f5c41b08a93fa6071819903753f9e0718fe580ba01aa7f1cfc71fa13f8607c81208387140420b41bd838602cc0de4fdf8b7a197a326c63b0c993f7629e8fdb8866119a7ecc05d01ca085c0364fd781d20b5a7eac29b0bb9131e040843707b91306263862309813f4e2a1865e9fa32e242798b8e9f9f3f342604fc181020d4c7e04fcd8862149603183510719148629280c70a413f2e21884669f930174073806c9f8f067429e84330a4d3f1602e843107193f0e02e80e700d53f061fb842f07b93efe218838a9f7b142432f4fbb8eea1d92390c7690e413ee6314861b1f6f16f47dac5010cbd3ece1e384fc9f631dd43b94faf88ea11dc0164fad83b20a741044fab8a1e11c427b4fa989a6112c7d3c3850779) (ReplayFast.packedGroup 6 0x32340c7815701e242b45e245c9834a41ec052809d050e426432b90dd0c9201ec352824f04a2094c2e488870c0a181c2ba80e121121cf42c68c7d1822012c10d80971712101c1cd8c6e8e7b43ec03b90d30c9e173c5a2873d0e7e19bc33986df0d5225bc6108c2506960f3c1b590008b930944127807721a60a1c32785e722020ab41158b2712ae17240709089133202b40a985191f8e30024ccc07b00ee434c344868b0cde19cc36f86a912de30846128c0706960f3c02590ee92af01dc8698c2918fe2ff44b7842b21f21aa2443c6510c9e439c5a846a58c92437403b909921a6069483d80a5013a0a1c32b888717d6072c4b786a50d4e19ac33786bb0d6208cc2c68bfb2112181c5fe80d90bce435a443c65721ba08a4443827703c6192403b909921a6029404e828712ae181c56489991fc6179c61481cb12de1a9c33786b10b8a08ca7f1c07b0c9e22c404883e10192436a4ccc0770ca2322487d8c2501b2179c84e8b2902a629724abc65721ba08a4443827703c6192403b909921a6069483d80a5013a0a1c070908913322b2461281cb12de1a9c33786b10466171445890ff12ad2b26328864f0b1a296c5938b51168a0c1c0a885e5200222bc1b580911591266632b822904ee0a1c32785e10c0a15fc10d89570b1a2d4a4abcc25171225bc06a9012910f192486e80772132069483d809d014a195c328864f130a255c4cc90d10b1a173430380e1211230945fd815302a2427444380d521fe3f8a324c1a5013a029484f8649084210b42158c7f1f8e320a84fd07b00be18a430f80cd01b203540688bab16e23f1c87f806b1fd2004c2a2909e8c93192405a90da8c93424486e9099034a41ec04e80a50cae192430390d104aa2e9c5cd8bab0bce0e8445890ff16e1434632789990b8a4342324d0d3034a41ec143861f0c2e3f1c87b8255221619244ce50f780ee2e7c5cd8baf21ee25ba86ed09921ba43c461d8b7d220e0e841d28c41188603ac885c1a520f6017c32c8545037608bc0c351098d0e1d8433e5107a20e437484c90f116fa30ec03d83a10736310461c80e1080e013404b5107a1ba42648788b7d187642441d083a5073631046218c3901c2101c86d80c90a8a118a878c6510c9e01fc14f824921e2424286ec05f0ca2193c86e807f053e09241269091002a440e06d806aa1bb426486981a520f6029404e82870cae42dc60c8bef187610ac86e80e721fe440c4588605043609dc60481c703fe1a9433586bb220a2e84068825d0565441603d80410125440e14386570c9e1794623821b04ee30240e381ff0d5219cc3459101220617144575103829a054405682ad13094406328864f0b8a296a458c651165229740a888b0a1ff017c03590fd8cb201040218186a1bb30ec02f8c4121b60e5405a90dd187142262179088a1f7109c2158c7ca1f319cc0a990f2a1ef1aa40c790f58ce643ce34580aca1e301ec328864f053e0924134821ea1d31d7436a50db834a3fe286bc6510c9e2d4452e822b0565434e02c805b184142e621c852a92df072c0ff409da13202944b790d3019a42e402f908b183606948748c33039641ec5f8805f019a027414880590ca22dfc06b8c531f8e087c62b804b21ae19bc35381ff0ada0cfc62780c91f9a0e4462684b90762315286bc07b21b61ac436f90d7211231442c684f304660f4412790ef87ce025a844c07b0c9e422285ccbd5217225bc86980cd21db017484550e784562972870c34b094e0e1a869d0991836434c0d290d4a1a725bc03d90991836029487390e918663fe406080c921aa072c86d829100b2193c83d8bf121a607fc2b68c4f2032438462880ad0b1a1a2433786df21be315c27983d321d70d141c650d3a0f62fc486d829100b21aa4339868b015a063c62b8fc721a6314a874c07b0ca2193c14f824904d2093400a801d01ba01ac10f50e78ca2193c03a807717e230cc81f829f21cb009c12650d585fa2f5262cc29f049925be05290db2132306c14880590ca242445d1888500e630cc19b896f18b2066c056833f019243545ea90b103261efc62b90e3836a149a86ac1cb0522016483d90e117e2313c0c7856d18ae07fc7e390d518a5438683d8bf1031e315c86fc4bd0a55316683681cb00e60a4402c864f0d121a2c33786730d621aa40ff85670ada3164627901918a2163411982591816086c5bf82fd03362f540a48135097231524b7d091110a30cc5d190991836029406980cf18a62dfc4b780451f8525be5d1862b0c2e0bb4605825912de313c2b6894692df2e8c32c86570c9e40647e68c51189a10542c683ed12dd4376023806aa1b7193c213842b21b3314480c8c4ea1af10b4217843118a2313c2c6834b09e60f4a83dc07d20f5435602c807308420a4435486730d16034c05681890d4e19bc36f90d3087210f46288c4f0b1a0fac1a583cea1a7149c295853b097a31541ce8c4ea1a3193c4cd85cb133d433e0218fe6800b01dc12a80d10009433680c8c82a1972fdc80c8bfaa193038c022806ca18f021c15790c58cfe430e3b186bca183010c03750bf810210bc06550bd80c2080a35fc06100d919d633a86bea17742ec6008193179942ee0c5818f17c942e609e8b7e800b0a1c32782af20f21aec002805700b619ac5e98bdb0d5e4064119858d17b942de03a807717dd42d606c80d51715)) (q (ReplayFast.packedGroup 6 0x2e48394867815a421c35845158a2a219c5d046738c9e30fc80c8c3a8cd7016414380ad0d1619cc35486870cd61aec4ab896e959301fc14f86510c9e0924127909c9333193c1f083fd07ce00bc044451584ba0954604409f8b1a309204ec64f084e10ac61290191841001684c80a5013a145404f8bd9184a193c80c8c2108562f4402b90b5050e194419b819b20fa032414f89991832001403b8b9f015a42243438c290cd6179c5644bd98a2a193c836906b20fa02ec06490f720320f9400b835305fa2f6c5ec839b00d62dd287bc515013e0bf45ee50e38b8a0ad285dc7750d85427e2b3856d1909404e075854503812f3e063833e96c3129c588498782722f121fec64f010240641f08ba707fa31fa337c6b121860aca04fc66f014a109c28a809d0ca20cdc835819b20fa02ec064829f20262f4c2c6809f000a2e6484d8bcd16c2093c1288bcf0096024c0da852717ca13cc4c34b618b1a01e4143909f0d4d261e327862b0c2e05fc17789fa813f029428a907d053e404c5e9858d0192066c3288337013a193c04f87bf213606d48488b990a4e09545f28519130d027e04f80a50a2a41f414f901317a61634337842700f202741438657179a42ec7e3860717c2179c5b0501385fa19ba433c251173919be0528515013a426432b864f0c3e185c5e8866f18321634433813d16f6086c3028c2f0c8e17945ab49998316064c5f58c2d21c61efa433cc190cae193c315861704ee301c1768251129119be14f907c8a2b4264328864f10ce1452324cc250ada31f228ac515034a41ec0529099216e2664337884b0c9230942e59012a18b431404550ef8ec619fa86ed0770565404e84c809d216a029432790191842159461785c7202542d606c80d1185242245cf5013814a42643279019184210ac869809d050e195c80982b30d7619ac8778987165a4244845d0890c0d404e32790191842094412a8c07173e086c8448b7b074230a2324c0a52132069483d85150cde212c4cc90b7013a193c2b3901320321924647824f04a209546088ba904362e2483590ad02862f12809c0a50ada072c04e828718fa404c84582330d5e19ac35d82b1055e179c0688c7f21122e9a845c5cb0149404e052856d0ace321404e82870cae094412a8c0f174e086c844860718fe42d421085e70b962d860e580590c9e2cb486e8b158cd62b2635d82b49097193c5f58bfb0ada40645fb466f9332069483d90b70a2a027484c80a50cb2195c327858d0cde2fac2b3856d18062fdc3528c01109609445f4821b16ee171c5648607165a145c2888b15167e12e42a34ac980be10c47e6839117ea12e41d88bfe9097072c845466f814a26640d28515013a4264195901320f642dc2c6866f16c2163432b86510c9e436c129830712b209dc0f689ac8cdf109c02f82870cb2195c32786290c2e063c27985c7165a181c591866f184210c47e68391183e12e41b68ac88cdf193c425834b070a0f4c36f866f0d121c34056851b019a03542968b7b21e343fc7f450ef8d0e1abc11982350392054c60380ad043603545bd5013814a26640d2907b216e145404e832b0ada404c84f825321b62d9c3528b6c9f77184c32a8fbb0ea5437634386af015a054c11b50db8cce1dce32a8fbb0ee519ee38f867b0ee6199a86bcfb10e3d434663f86a5192942ae5d386a5175d427e0e5858d21170a1c11986af0cd61aec2e382b0a10b184c842871ea027145405289990b1a195c32784f30b8e2cb4302857f165d3f8e7ff855c8ed71dac32a4ac9892e2b824ccc1a520f642dc28a80a5013a0a1c84c864f18322fbc02c856d187640643528ac9187e3114213818f015a1a1c33586bb12af171c15a45c98096024a28ac1a520f6029404e82872132193c2e490190d4a14544ab8c19188a2fbc61f842d00f22b2402c81a50d4a31140c7899920f12b2602f80cd01aa03445be908b174126660d286a5188a13cc0c7807900b241ec1278999015a033406a80d116fa2e8487f91049333093c03c80590ca21a24345866f0ce61a5c36f86a903fe001c005906b067e05641e680bb02da0f9c04280991741255e328864f10cf01fc14f824921e2424439ec05f0082440a28ac1a50b921a9483d80a5013a0a1c84c85150c9216343538beb0e7a30b2353c07700b2072c4b782330d4e1cfe3b186b08e7b029484c809d0b92069428a86490b1a193c2798b268c9301dc0d286a50c9e406483d805f17f63094646818f085a427406680d501a22e248458ba88a2b01dc352864f203241ec143824f04a2095432485e10bce0ab428a8bfb184a32340c7805912de10b483f45158c9e109c2c6873f0a2a016439e884a8a2b109c2c6873f00ee193c87b807b0a2a19cc354896f18522fac60380e1086213cc025846710ce2a4228ac07b0c9e1a2c056818f0a2a14645f48bfd163a2a4402580e110cf06d4049473f80ee2ebc60a8c2d192a01ec025805901c2025c4b783e7080e1a9c63b866f069242aa324c6a520f60a1c32484270b1a173c39f86730d52219c616888780b225ba433c64f10ce2c9c4b7873d89e62faa324c25504a2093c03b86a50c9e406483d828717522fec6128c11191a01644b7804b085a063c35386a90cde19cc34b868b0e7e02b42e780d90456192464446a5887a437a324c07b0c9e406483d8bfb01c210c404990df02da) (q (ReplayFast.packedGroup 6 0x13cc18491bd23260a848df9106a387176c06585f92383038413e51bf8ca201fc32782a1049a00ac21d83e4a20f193c8838c7ca37b0c24279815102a601d48a980550c9e10a48dd844501d610d48dc8c3f235a02041f080cf005e032c1f3808904fe44b28ddc4f322a6196432b864f2366020421d83e107ca0d4c20b80dd0742032c1508c40a37310d48dbc64f236b0a842ef51b3874232228d8cc77076632828d7cbb1211232628b6cc6718c62e94279916ca35b31145d08c4109e6422461f51ab874e325a8d4cbe718d603cc184815ca34f2f5c5ee83cb22fd450e3309142a34b45ec61b46918d2202b28d1c66119194616184858d09e613d411a823716da0ca48c251a197ca13cc5ee519f990e1984641519d97ce109c5ee5197a23e43e48cb519ba3360a2c14690f918d5466e88f8c3721f245028ccc75d0ce1465e33984271891463e8a0918ea0df193c83751958c9e317c633901909e631828c9c67309e631128c8c5cb1491463e61b828d18d546361cd835318b945ee8bd8c48a3170f9c1f05189a23e42d28c3c39b18f546160e781cd1f75460e0349113180946065d48bb109e645fe2c683d2a2fb1984648517b8cc231128a0c28b228145e61cd8c38a2ef0f9461f517586523eea1e5c28b06120024005815d079608da8b9c66118ad45c680c8c8c86170c2c7dd50fba1f6321c2118c90a2df1a1c056516da11231828b5d145050a30da865c64f084a10a486551698c9e10942148c6122cf406462f5165a2ca0a441498c1ca2cb30c41478c6aa2a706648a950cda19a32328b1c3e519060d4c1cd8c76a2c30d4c8afc39b17e945763308c36a2b730e41cd8672a2b30e8462f51558b1a292c1e98307860e0c2c8aa42ff85fe3eea8abc58d149541fe83f81fea2a704f406380c50c9e454c09e819d17ca0314330907d17ad45561a6834f1f75454e2ef8be6a2a3163461b514f8ed21d563aa8612a29b072c184824f0461452e30082d8a29319441968a24a28f312488e8c16a28b0a2c1408c4aa287163464651418526312289fc2fb18c144f606380c521f141c62169070a277312c1808bd48d1f1a3c11886b78e221ada89cc5f70bad44de14d85dea26b44d4602511d83a6447289ac30918911b6636686d8a26301ec327865104ca0922896d1090159423618480ad211a055a892cc330612312a88fc07f0f4d4476327865100fe098c125511b861208c2839c4710a1e13e210bc061042d418e59083c71581404603b8230977b051409f8bb28f4f193c32887a68d8b1da436246b58e821ad247dc233010e1a1635b87110d09172603d80df04da17223d3c1d9053a0932100c29704011c1603e91248de3066409743398bf2176a10bc29720c5059e3bb813b8ed21c12034c64f042e23ec03483390c9e085c3d3813d02721bc2034cbbd0672193c10b89210f4e1ea4328819702d6059c00980fb036a06c449380690a224044299813f02762dca808c5110e361c743be8666977b193c3288217065a23aa19cc64f0ca2085c4758339065a2d7219cc64f042e2374315861705de042c3d3819b045e0ce25dac68f01592d765f9907b17ad1bc65da8b770086418219ccbcd06722eca361c7690de1085e10b86c316ba446c83990111896193c328819702d6059c84d802701f605b45d28bbd00e6034401b80870cfe1d8c35e82af04fe0a041268c36a2372d745f986c320230d0c85746af8d5e404415750af8c9e194485751198bce298288bc64f12d142be1968a2ca0e7195c327807f00f609e43e34b5d8d8644748398bf08d87085c83a8b5d17e60cb43614b5da0f601f43618651032e0cb4898816a8d87193c3288959057e28b210bc64f0ca2085c3618b5d223642bc0d0833b059a298452d85d7223142be5ae911b0d86194410b90af222e069419f50af8c2e18ac3278651041642ba88bcbcd05fa2faa5aec21716ba2fcc32786510c2e18ac516911f215f0bb44d64b5d8c9e194431587ef0c2e065c0b580fb05de26b2361c2170d86193c328834314591d9615a85e10ba91b0e12788850eca2fbc5f8825104aa2fa45cd804b0d851d9683d8339222e42ba10bd12d223a085a361d0ad176a050c7f38b76842f085c36187750eca0c945ae51338a26199a5aecb5d0ca944b61968bf3225a0cb45f9907b22632f5c07d8139177944be630842718d544a603e864f0ca244a2896c197207d44ae0d0833ea253092c1248027018a40fa10bc32d042d44960cb80fb02d5447e195834304160c4617c8bea842f0c94188911f224a44745bb91271736096412a8be9042e2fc2893c04101b63f92892c24f17e62e048928ba501b605ec882512584b2095460682171895447e328911f17e601f483d8bd72247065c890c16b01f604dc5de507b833e41ea88fc6512236447488f819b0675447e1a0824f17e209545cd90ad02862ed288ec1a1067241ec88b9075215d446e1538299000944662e380a4a22f068432882ab000a4456153833ea15b03748565057a0ae1b0a852d07320da4294052511397de16345fd5111808a01ba7e8cfd116ed443e1538ff88a33054c28c8c00a21b195c3278fc70882182c2ed510b818e177a883c43f0bbd440e022806aa1f3193c2ef50f7886a032a85ac3a11881421e2208526a0e70aac002906d854e41f2835c34b0019302606d9104867303ec19c4bd98166) (ReplayFast.packedGroup 6 0x9345d7824f038a00bc1e2cb6d010e0f1417fc14f001908b600c822d05fe22c46428ff9019e035c84c916c9ff30bfc00c822d11623214635828d010241c40c7807500aa193c05686870ec219f484e9099189646541d08c631ff245b2647c255191d427600c82ff045a22c46429153052e45e281cd07518c532160c78075190a0a5c8ad8c85052e4272642d039190a427633090710516015405686870ec219f43279019190e316c1d080810c9e46bc64c8ff984aa10bc647d18b16d932163308c8e916308b400c8ff9190a22c406a80cf01ae45b414c91069163006411682ff1ff2321463580810c9e03241f2835304fe4064838818f00ea22c414c918921ea307e2b6839b183d22c64589194990b020432780c907ca0d4c80c8c84a073033c06b8661235d3fe61168ff92072035406780d722da41d4883503985fe00647fc864f045a40640409071031e01d48a9918723120e8484e842f07ca007c81c518998d630843358c4ea30f3fe4116915322f331bc84e864f20320e848b1d07518bd31be040864f18dd42768a98651067e318a7fcc019045a0bfc0c78075061219847fc508f86a6037c20b4ff99ff2033c06b91ae9ff330c40e5828b0c9e4064040907100aa02b434487630d6208c46478c5b18f209541a98bb107fe0f8a647c64f2032321c040915307423264637c42f01da19fe84e83e485ff0bfc33f911f213230da33fc2ff045a02043278c8f0cfe032414f83e5231a4652458c39b18b919fe647801905fe31ac1168c6f0cfe4594143829120ea306a33fc64f01021944126802b07c60f9c1f2842f0492093c80c9071031e01d402a8657015a1a1c3b0867d0dd62db433f91310122181c2888ff911621154614856d18fd3fe632785c50b8e44040a888ae98d702946354c8f85fe30dc7fc822d0102193c06483e506a6323a7fcd1531ff10bfe17f80c9211d456e06a80d7220f2e8c8448c52a11f0064327822d203202041f28353190b198463cd187190d0bfe1168c6f05fe447c8c991891f8245e2637c08122a6193c32880cd01aa033c06b91ad049a0074065842f18a644c45d542ff80320cac8b2822d20e2063c03a8055015a1a1c3b0867d0cc20bfa5b6c02f011519fe5d583a1174d0bfe04080750c9e19446248249049a093c01581d307c6305c1f3908f0066022c5d8422d89e60064838818f00ea324433f822d187e31bc63082a305322db417f4c6f89e600648be422d8cfe0064279822c96db03548de467f803213cc8a9865122fa0cfc63042ff984a19ac628422d99220a7c3308c6082ab0be461240198c9e055400c8081203210ec8b1401982aa01d402a8c8d003208b413f829b054a0a9c1508c57185a319c62280d50396063417f8c83086a193c2ea8fcd0bea46c217fc4350c9e108c83f85690baa17d4650422d8cfe00660aa8c8d09ea2db400c807500aa193c64a80d7083608b4064827f05360a9415382a118ae30b46338c450396063405686890baa1d8c2f086b121ba08dc129858f05fd08b687c8155192a10fc1d08c8282ab055411680c9017613cc3278c6f20320f841fb84f10bea31e463683b3190931e61d3839b18f143d602a842921ea441a5d1c0d5019e2e8a883c0550d520e6c4b78c1e991f13cc8ad4c6f819213c42fa8c8f074e31f47e683b318dd2da61298fba89e3193c2ea4155845a0a9c0aa91950742318a0aac22d054a0a6c13f80c9017613c4279818f003201d4327815516d240641f28353220e0e848bbc3ad18d9441e8838c7e96d301543278b691912314461280d7083e072c056907f0d0e1a243b087630baa1aec35885e1056608dc129854f05fd055611682a1018213cc0aa5107873631c2116c67f045941ae327865100fe093400e86570c9e194403f8249049a032c0e991c0845b193c116843b0bbd08b632785df09e6322421f83a118f905568dd86728033055400c813d17c900660a8815300ea015400c822d088a41ac13f829b054e0a848b68c3722d2312c067802f04aa44b4043509d803e032a835c22d0cff10d487c422d8032196432b864f045a020421d83e107ca0d4c20b80830cfe0a9c8b683a1232919fe116843b21f108b60aa813d23410066279864f0ca20c24883801d0032007c06080c3049a45da0aac15502a6454c328805f045a19fc88a8c668cff01d48a986570c9e19441848c4500fe1e9c1508249237e09346168c8d038a074c1478c15006619fc64a8435238519fe02a864f01ae106c05686890bbe1d8c21f866d20d6320a116c05f220e08b48ca91cf00be441c1169195054e454c27986590cae193c8e3808108760f841f280cb06a6037420b422d80be441c279815502a2054c03a80550c9e10a484e91c9088a10d48e7916d18c2033c017808107c20f941f3834501121a0433f875d0ec619c4344800d045a02b28e7c435239b193c8e5c2a70bbd4726279805f220e196432b864f238e020421d83e107ca0d4c20b808323920a9c1d0916ca393195c32784f3238e020421d83e10cb20f941a9841700be454c8e251c7a2a6194488a8c60a13b017c8a9864f213a10d48dc8c3f186e02041f082a70bb6117c065509d80be454c32c86570c9e4274040843b07c246fc1f28c3706a60a9c20b91c581ba032a84ec0750c9e194461f8c61191201fc14f87a70492035c612824f213a46f683a8c50a20f)))) (q (q (ReplayFast.packedGroup 6 0x1a243b1866d0cfa072c180800d17b6053c25a899918e30edc64046eb8742073e1d2839b18ea14e463841cd8032454c0e684190a56073c3758c7d0d4a12cc6458bdc8dd700640e681cf0836454c20c852b0a1a454c60784b31f8e431409f8c92839f108c20e8c76839b0acc145818d003201d48a98055015a1a243b186970d621b7c0e786eb039a31f4352843d17ba14ac2598c8b827e322a375c1cf0032454c3d38c9d22f2255437591aea2f3193c89b4c9da2a61e9c2958c87193a12cc09f8c9e9fd70a5c87c46eb8032454c3d385270a5a0acc1458075031a015405686890ec61ac434387610dd60c24286864f12aa072c11b83c7060232742ea85e11fd643467e390c5a1a22f8264ecc870d4a2f9a3d3c43d0882321a0e7c2b3051601d40c68055015a1a243b186df0d621a5c00c91530f4e07340e7852716bf0e941d08c8b0a7232220e7c2b3051601d40c68055015a1a243b186970d621b7c3d381cd003210cc8d941cd86120a2c0c680750c9e194427a83cb0b1a0f3c11b87ef046a0f9c00381c9039e0734127815702da0ca40428fbb16b62d7c025809a8f4f327400c915322f203241528527074a0e843d34c9da18a0acc114832b0032454c32783a105fe307c29382a9074e0e942ea91890a7217d464e51898a76324a8bcc0190742307a862c01922a60e8417f8c1f0a4e0a6c64c90b58a720e9464f4c1fa2a6193c17f8527074a177c3d3cc990a72327a17fc43308823262159c18d003201d4327865105fe0f0c040901908720f841f283e700560d4c3d3869f237e09341258295049e307c8378c4f18da108401a83fd218a0aca60fc64f203210ac63c47a7a2a610e429584a10102193c1f28353068a007c015901906560154328869f0f4e46fc1269165052a02b4345875d0daa31e460f91891841307e02a8c1f070d1a7e21c83c30d3e19ca17fc01922f20bfc210842718ef3f1c64442ff8032454c17f911f078a30ec352843d17a614ac259813f18850f1688f83c50d3f454c29383a5074231da1e2c43321690bfe8bc8293031a006465082ff078a1a7a8d7cc7d0d4a30ae1808bdc8d3f00640c680750d3e25568a98c210d4a10f45e8852b096604fc615469f80fe0a4c02a80ad0d0e1d8435d91530c9e194434f80c1019214ac8c486a50966464c4aa91ad8496093c1574955805625528c9cc55027e2f528c4c07f0d0e1d8435d91530c9e194462782b3049e092c0138301025e2f6a159c2930566179c607cfc718fd1a7e03f91530cae193c3288249049a093c00e81c503a609f434f843d23891a7e34387610d3e462460743c580fe0a4c03a818d00aa02b4345875d0d521b548a9864f0ca20e041e28c250c9207fc0e2800b060209341c38bdd018246362508134878b01d402a80ad22a60f1460380c90a4e0e941d0918b985614e46144c0780fe1a1c3b0869f0c9e1944124824d049e07140e98c07231300cc0f243c5869601fc02a80ad0d161d7436a91530c9e19442b68387094214ac064824d038a41fa17fc07f00ea0154056801922a6193c3288295223a22c4124824d049e00740e282ff230e0f1463e5187887a2e7607480ca878b1a243b1866d0d0e1d8433e807500aa303c5d3803307890bfe03a8055015a1a243b1866d0d0e1d8433e8b9d006630446128b9f06960bfa608c0550ada41fa5cec6890ec619b434387610cfa01d402a8c11173a0d2c01782ff85fe021a650c29300ea063402a80ad0d161d7436a9153187e30648c38c3b0d4a32828c3d15300aa0d2c2b683870742128462084330a5545e600c8c85189201fc3d38c3122a645e464386a5230b0c045f35179a2a60e941d08c9f193245b621985390a4d456e624807f0f4e30c48a9864f0ca20a54126801d004e0c040978be6990b193c2208c85226f0a942ef5131988604fc5e95107a1ea31f461d841b237231fa87ac423083a30fc8dc8c88a13b0a141478c1a990b454c220864f190a3fe48da8c3a9ff3110435291b7183232861808bd2990b454c22085270c9e0e941d085df054231de620853918851fb661f91b923651466220822d8c9e44da00cc22d00320286327901919060e6c1d08c771f82325200cc019045a328c03a91530c9e19446468519019a035406780d718ae2ebc64a907500f6319c4588c450b1a0c243f680a1052e032c2188c83190a32842b28a5a990b193c328821311d50286327865101aa315c0678baf1162311406b8c950142328c61681cb046e1acc3ae86a9190a171c2b38a610c023282642c0a100aa25ba5b6cc2d1946193c3288c83162b15b452d48b1852a44c228cc019045a328c64684271162319c58a8c450b1a146484c8c2c8a3300641168ca3162a311403a814b0c9e194483a8c57000a19ac28c88ea962b454c32890a2916300641168ca3084e01d402a818d052602b434487630d2e1ac4458911f188a16341849185046e001c0ab48b1803208b4651842700ea063402a8293015a1a243b186b1185a22c4622858d0612072c11b48b1845a30b400c8ca3084e01d40c68055052602b44588c57162a17842f38c9516da02d4064846507ce109c05686890ec61b7c2e285c7079e002c83f4b6d80fe454c02a864f0ca2093483581c5086241fc2b68c82962b0a4c0568b150d0d22c603f86890ec619b434387610cfa08b403a80550c9e194414a91310492) (ReplayFast.packedGroup 6 0x8c41f3808502da093c04c8bb0869f459400c91530c9e19448cf856b0ada211c5938a49061219842e28c45069e2ca22b5c6890ec61ac434b818d003201d43288b6f22b60c240e5815b02ba08c452480f701ea0ca42b58fba87ff0c2c1ff916521d6467c2189189992a198464c50eb9916006432890eb229b15b41968a48a1d7063403a8055015a1a243b186b10d2e0064327865119462dbc64c915b085e45f418490d58396292c0ad815d0462325e2c780f701ea45d21ffc0c901860634185807522a6015421d8435087e322464a8c2918fe0d2c14780ad0d161d7436a83ff21c20e1c8c68be087ff193c2b485d70bee325a185c3ff0616454c86a852b074246ba86ac43d22b123b63b186de87ff0ffc20c841d0842106c116906e87ff0634185801900ea454c02a864f07fe08b48b280ad0d121d8c34b86b10dbe0e844768c9d12aa018c80c86a50602469c65080e918e301fc14a80ca91db454c29583a118420c045ed84b518e11bae04083e087ff0c2c21e844122ca0ffc1d08c2087ff01d40c68055015a1a243b186df0d621a1c3b0867d087210f406480bd0032193c32883a10f4e31f437583d1079a163400188ec8617006403a80550c9e0e841858c9b07fe319c62f818f00c6406463090d522ca31ac05686890ec61b7c8758ac8a1ab193c14d85db0bee462264dc64f083e106c86643ff86160e841169165233e193c80c8075031a015405686890ec61b7c00c83b707fe326c86a818d00ea006434487630d2e0c240ae80ef00c6454c8d48c9f097204c264dc6890ec61b7c00c80751936456a1ffc06321d50d3e14a834d8c9e194403f82490592032a185c3a1003201d402a864f017a032420c83ff18ce2d9462f818f203210fc630916518d602b434386890ec21d8c33e86970dbe2b240018009069a0d3c0ae8159064e45341858c36a29b193c32888b104922e9412783eb01152b268bf83cd186e0fac4588ba487ff10641d0801900ea0154327818d1592459405686890ec61b7c8cf9019174e0ffc64d90d5a2fe468a64dc661191a31141e688b107d62eba1ffc3a100aa0064564841900ea06348b280ad174e467c8a986890ec61a5c64583b70012057418480c9018602f43278651060219845f28c451936093425c83fe974f1a243b186b10d2e063403a906f22b60f2c5d34c8b985a19846184ba78d121d8c36f8697031a106405b80bd003201d4837915b079a0c241f383e907d6056c63d8bb102da013404a4ac9831a106406480bd00ea193c328843b087e31f4610828f015a1a1c34487610ec619f434b86b10dbe1bac1e68003079623b661d88b104922e9c127808a8dd70a3c05b80bd00ea0f9c1f483eb18da2e9c458804d1876453404b466b974a22c461b43ff804e04c201ac18d003201d4004834b02ba0c243f64019803200d41ff80d501ae458c83a8c8a87ff46ec47683ff0032143437591b121aa3f1c03a91530c9e30a46298c7f218a40640c58c89084e19ac5648c408dd71bac01a91b318d523b647691bba13246c286ad075236123b622283ff0032454c375852b006a195c32891bb18d646c483a8607000a24d435284b320fa0a7c86a85e7237a054c47651bd884201d44aa83b70cd6310a86ad0d5183524d622286570c0e193c49a8c4ea3771bac8d9d1cd23630ffc00c91530dd614ac01a91af98be1a942598bd7027e31928c4c3b918d10ffe00c803507420ffc84c9162a2030e9c63443ff874244043758035003201d402a918918d610ac51c81cd0daa1d7434580ad02a63f1c32b8c290c0e15b41ff518b8c9e09fc2ef5189874200648a986eb0a4e00d432783a52396318c29c8c64a2c73f1c6315101806a00641d090399f8e40e251cd1530a4e28e41a2834b16be324e3278c7781020f9251cc42b22a614ac250852700aa0e1c1d2856d231528de2f085c707fd1bae01a80190cae193c219843d088231ac3758c5f056628dc6278607000a24d62f389319262172c49a4a37806a006421e91630dd700d400c844118d610cc32b864f0742318c375860721320014614856d125e171449846eb806a006421983a120710ffe328910114b9073614382911835020e32c865701060fac209864f0ca228e42e58a36806b00648a98035019a035406780d71916324c03d81cd056644dc7e3850d218a0c0461442b3886610f463f41cd803200d406780d7192601ec06a8c8b18ee0c2406691530c9e0acc2939137039a0f841ff86eaa26f018414b80ca8567006421c82b299273f1c5d541cd845a3f1c6448c990b1a0732645cfc718a531de7e38bab1162310263acc4911622ec2159c03501ae033c06a801908660bfc6448c53175622c462083090b1a073406a80d718a6193c32883a711d6084c64b41cd8c9e194458a8c28806b073401a82b2981f193c210913720dd0ace040864f003210e41f28353203231b41d68c0e806b00d400c81cd083a073e040864f08720f941a99153039e149a0a7c539074a0e6c63a40358032454c0e684390a4e020432783e506a60f841f3901905660a2c0c6807500aa02b434387610cfa1bac6368035029e25544cc8c4f075a0ff412a808a9333020432783e506a6007c1f08657052e31bc06580df0385053e0e680810c9e006421c83e506a640648a98527068a14ac159828b00ea063402a80ad0d0e1d843758c6d006a)) (q (ReplayFast.packedGroup 6 0x1d8c36f86b10d2e111404e86570abe181c1d0801902961944636cac90cc230868378c49226a0f2c526844d07992da65d38c868e5b02742af83a11896313c62d872d16cf45cc8a9852b097a12cc8c9472d813a10f48b9455fa2a6194488a83a1088a027400c807500aa193c328872d0abe447c8bc916b088210ec21f814f16ce31f462f8c3b015a0c243448a4b0ec6163c34b86b102ba001c07b80f516d208c22afc44507421cb48a98c210abe06340c5814f18be291e86f8bd68abf0e84222872d1842006403a80550c9e157c62f8c1d203246dc1418c61186e02b434487630bbe175434b86df017602d42f090dd049e09541288ba5181a012c04b809307ce05b41e8822b02b5157e22283a10e5a170404e801900ea015432b864f0ca20a1405686890ec61a5c3588c6d0c1615d46408309149605741d6800704620944524854f0ade1cac3ba871f0abe291a640c44507421cb461091b71876018c1d6838d06a230e2636c44507421cb42788c2180ea015432780c9088210fc0a78c2118be0a3c05686870ec21aec2eb87558bc20ad2396c5c1013a006403a80550cae193c3288c4b189e2d8c0c69019087e46dc62891791866449484e8a4b015a163c2ea8a490d12182c3b185750ade1a5c396815d0ed203dc07a8754983f17145934ba78bce0f125b7cc4b22e6316a4cccc610b1a2cb2491c5c514990f163278b2d0b962ca2185c5e712450c1e625866118b507368b281cd2125027600c91530c9e0274030911f052e0c1c20c830b1332465c87c907116de31ac21383c501da032c2e6884c96df41c400c91530ca22b24184856b0fce461a4ccc30b08320a5c1c0842308520f14637833921f50f1664a8c891332149a185c419083a108420d917920dd0c1e183830b031a41d481c814e861741d41858307013a0a5c88f80610032454c15990f9183e2e9c5b783c4983f318c63580ed18de31b40654b6f8ca232021e2d15d18910ace159834f078a26145afc66115912616631843118bd0f161a78c990862321a1a7c435087e31fa185d075060e027414b911f003201d48a98055061626148c780ad0d121d8c36f8b6f069e02842938999078a2d7c5478c1e869f027414b830706162614030801922a619441a78c8186121f9c33080cb01da32624c2c64f0bb60ce42fb91aa86170c1c04e911f00ea01541858b6b231e02b434487630dbe0c1c5b5809d223e006403a8985014210cc21c82ff151e32225b5c441086a3252185c307013a0a5c88f801900ea454c02a830b231e02b434487630dbe2dac5b7cc3718c631ac6378a8f18c12dae03a8055015a1a243b186b10d2e0c1c00c864f0ca20d3c1848a4b073605740ad866118f6001c07b80f516de32647e0823122fa0ca42c78fba869f19848ad430b80ea193c328843b086a32246318b6b06163102183d153069e0c1c0c6818b20ea053c5eb852b097a4562183d075069e027414b80610032454c32783a1060e45e45d38c6b18ce317c80c918718db0ffc6304ba7852e447c030801922a6193c3288ac90a56149c64e899916ca0c2452587e70b1a461c63e4b65987612f425991309593193c3288c83188a328c80c830922ae3232183c07500aa0d3c04e82970742466c05686890ec61b7c88f80190c9e19445b28ac9060d2d961a78feb0139028600c8075194631140508a8f19192b261a7809d052e447c03080190296454c32880e901961f9c3309134869f41d41a74a8f869645fa1a7c3a1069e06340a7843d18bd0d3e1d0809d223e0d3c8c7801900ea01543278651015a1a243b186df151e0c1e5b28c3718be31ac80c8c610b1a2b241838a4a951f027488f834f231e01d402a80ad074200643278651174e198454783092322292a547cc45087a30ea4c2d11f078a31121a7c09d223e006403a80550c9e1944220843b087e053c1d08c5f16ce30ec63e830b86120a2c52580ad0b1e1a243b186970d62056c0ae800701ee03d48ba8230829f06340c78c66813b41d400c91530c9e0c2c04e8c6301da053c20c8339225e0d3c8b3414f861602740a78847a2c6319a0a7c30b013a318c0768b65003201d48a980550c9e19440c7814f0672459463580ad0d121d8c36f834f18be018c80c8c6107fe032c14a9155186d0ffe327807f22a221321a7cc6b183a193c328856d108e21245938a490196171414a8b29186e0ae411589848673193c14d8338829f0c2c04e8c63183a00643278431086a317c635856d164e171459486012201027618591530c9e0d3c20c83ff045a053c2b590190d4a467464e8301013915ae20c91530a4e43ec63f8fc10a7231b41d88c80829f10648a98527070210ac87d8c991f82053a1ffc64f07fe41c4651842b084e45c48cf43ff883208b21a7c18d061601d402a834f07fe08b48b280ad0d161d7436a856b147225541a7830b07fe063403a805522a608b48b280ad0d161d7436a856b1472143418090d08ad7454c2938c99216a32721ffc0190c9e194405e80c9086610e417f82b3185232242b68b270b1a17146508a8f16520b1c124434f87fe08b4645818d00ea015418583ff045a459405680190c9e19441a78381203215ac8d783092286292a8d7c06322a6198464a8c4521d703b4638456b831a01d402a80ad0d121d8c36f86b10d2e00643288c9922b641bc076830903960f2c1e687e702b6) (q (ReplayFast.packedGroup 6 0x10cc21780a1230219840498bcb009e305a1c5c6510c9e292c32b860712463262185c09f039a0c1c03a80550526027401a911f22d602b434387610d760064624916b0c9e0d0c8718a90813f0734183807500aa0a4c04e8035223e45ac05686890ec61ac434b864f054a027c185905f18c50c2e15281cd003201d4327865106121f9c0ae815b000e03c40b68231049e0954128905f178e2eac6099179009e02dc049409f854a447c327905f188100d60e683070526006403a80550c9e00d48b280ad0d0e1a2434587610ec61d7435d86970d621b7c354830b0716027c6318c5f18d64064630917f06923f3462e409f8032073411482b322ca0c1c03a864f0ca20c24525815d000e08c412a83fd0e5a027c618472d839a0c1c03a80190612057407786510fca454c02a896f12ae04bc8d4438b86160734183807500aa00d48b280ad0d1a1d0438786890ec61b7c04e801922a6193c1c58c6318be261461b8063203241ac63080b51f9a31741a483cd07620f9c1c88c6508c61284259852d0a36319a1c5c30b006a0e2c61889551fd50e2e18581cd060e01d402a803522ca02b434387610d760a4c04e80190eaa1d941c5872d018203244ab8c871f9a31ec1d883911902327a3b2c30b006a00646248673078632845af47558cae31043038c990e5a171c1e2472d80fe02b434387610d76193c328907f038a46b21c5c07f0526193c328903886170734183807500aa00d48b280ad0d161d7435486890ec61ac434b8293013a00641c0838b06161cb41848c1d18d615b44b7472d803201d4327865114961f9c0ae815b1492001c078816d0b9608c45e58c79049e09540288bb109e30384049430b806a45940e683070526006403a80550c9e19441858c1d186e31ac03f856d164e41fc0e285c50496093c86e430b839a00d4183807500aa4594056868b0eba1b541858c31183213c451c8fea89e30324603430b803202740e6803507160c1c03a805522ca02b434387610d760a4c8a984f10e5a41ac05a87550032193c185856d183e0f12185c019013a07341c5838100ea015405686890ec61b7c63c8fc119220d2c185472d8ca2453462444f1803202740e6803507160c1c03a805522ca02b434487630dbe0a4c3278651017a0324219903918924574050438b8cae193c6148607193215b460f8b28869f015405686870ec21aec1c54035839a0c1c03a8055013a13c48a280ad0d0e1d8435d8035069e0e2c14944f1839a0c1c01a834f09e246dc61b44f1839a0c1c01a829300ea015414280ad0d0e1d8435d8755039a0d3c2784307831a458c0a74035806a0c1c04e9145052601d402a80ad0d0e1d8435d84350717193c3b24307813a073400c865118c60c241a18a24806b006403a80550c9e0c1c21a91b9231630dc0c680ad0d120e9c1cd8763188e30e434b86df0bea3f0401a85db0fda02d4185c3cd07ce1192183c293039a193c3288c291882318c147807f054209240c68c9c8527073404e801922a6193c6298293060e316c002838b189e0c2c218872d18661634490472d853e41aa1c5d0991836001462d856d123d0c1e14981cd013a473c6294293839a0274629838b0526313c2188c4b16ce316a149c09d1896063403a80550716316c14980ad0d161d7436a86890ec61b7c0e68c5322a61cb488f8307074a02848b68c548e5b316c6298b6f086628e21c5c09d039a314c21a9179039a02746298435189606345b1801900ea01543278651213a306c05686890ec61a5c358838b061646dc619912521a90e2e04e8c4b031a0734629801900ea46e4892815d02b60e941cd80ef01e205b462a8c4d177601442498120839b454c32781cd08321074210841b193641bc60791cd071640643528c610abf30ac612438b883a106c20c864f18fa02041f2835322ed0c2e32790d8839b111404e80190cae157c303838b2132424c002830b074202742af838b2132424c0028935039a111432b860700ea052c8a980550e5a02b40c790b10d4a315a396d1530ca21a243b186df0e5a428c619472d8c9e4064628801900ea16341e8844d16590e2e222809d0cae157c30383a10032454c328872d18da0e2c88f8999148e179c3308a4d15920c245b2852a948f157c1c5911f231e01d402a80190742111404e86570c0e1cb44cc818d015a1a243b186df0d621a5c0a5865118410e2e636872d088a027432b855f0c0e0e8400c915316d20e2c0c6818b148e053a1c5c55f0e5a111404e86570c0e00641c58ba718d50e2e2af916500ea015405686870ec21aec396838b216b179c15a438b8abe00641d08445013a195c303872d16d2018c6368c31076e0eb464f8c7b06a20e2c640c4b9230931b63968445013a195c2af860707420064640911f231e26640c68c6c9333193c6358c5f186e179c80c899898db01d402a80ad0d121d8c36f86b10d2e447c222809d0cae157c30383a10032052c32890b5087a31b285ac651190e30ec2f38309149932063968445013a195c2af8607074200645b4843d029e193c00c83a10abe111404e86570c0e1cb45b4901922ca032405e807500aa19446408c6b18c2179c59690dd0b1a093c1248c36990300641d0855f088a027432b860716d210f406480bd0c9e19446409039849232761278c9c9fd719846164c9d80ea322e02a9078990301d402a80ad0d12) (ReplayFast.packedGroup 6 0xc466288c330b1a316a17fc38100120c4483d838b013e0bfc491438b827e0c44328807d22a605ac07d80270c3e41ec1c086290716247c188807d20f619448a9816b01f61b5409f80a122ca0c4483d86490eaa0e0487d83ff227644a434fc24f19151926314861f0702132403c8c9117ba323432484a710790ffe1888755070243ec02a86ab22f61e9c03b81cb0c9241fa1c5c64f0ca2032434f431180120c4217fc3a105fd04fe1c59179027d0c2e29584b3177a2f8a09fc38b22a602841ff813f00fa41ec328816b003603ec014838d06150d3e5ea8137177504fe84e800922a62fec5fb834f0a5612f42598bcd027e2ffa1a7c00900f22fc406a809f1802432c1a743ff871645e41c5838107fe41ec49180a10eaa194403e915302d603ec87c82a10d5607ca491c00922a6187c314809f123f14ac3f285268eab454c84d8ba28d570d2c2118079213a194403e915302d603ec83d8055015a1a243b1866d039e1aac36acbd1026e2eda355c65100fa454c0b580fb01de41ec02a81cb001a00c41808bb287ff0e2c004864f074e300c2ea85f507c30e845fe438ba2a6194405e843f071641ec0b580fb07c20c2a1fed14522d630ca1f0c651017a454c1c5816b01f641ec21a83a107fa2f821c5c009086a10fc5fe83a117ed028600491530ca202845f98b5d00fa4482050c38b22a6196432b864f01421aac88f829707fe1b54067844501020f841f2908f226d1aae050800922a6193c32886ab0eaa020480c83e517ee00a40b547558d560e2c05091530eaa0ffc14a87ed8ca201f48a9816b01f641ec3d381f30b9b194403e915302d603ec83d800900d216342e647a78ca201f48a9816b01f641ec34347558012454c5fb8c05019e018c03f8295230e1cb2355c0a10012454c32787a70142454c3aa852b0942149c1c0838b22ca187c31486ab20f61f9629d84c48d570e0487d800900aa30145f58bfb019e15b41a5911d070e2fa436b81c70e221aac0ff4755814200248a9864f0eaa1e9e04083e500520d4c81f915e8eab0e2c050800900d2454c3aa83ff052a45ec8a1907b17ce1d961808c308eab0024602872d8cc230021ffc65107fd033e00491828143028406780c901860e2c88f86d50ca202f48a987548dab0024034915317fa30146379112819f002405082ff019202f41c591530c9e1944067872d20f605ac01380fb049a1b5480c8c6f18fd1cb65fe843117ed0bfe06480bd001201a48a9864f0ca210cc17f843917fa32240b5858d004e093462040cf871602840649153019e31bc8c440cf8012027c1c59165019202f48a9864f0ca2033c83d816b004e03ec34fc24d0da9033e20c80c9017a0024034864f0ca230145f58bfb222601e4458824d173607140678c108143032406180bd071600248a986510742028404f872d223e450434f875582d6009c10442938cc20a4a396c0090742028404f838b22ca1cb2050c0c9018602f4004806922a61e9c8c384390142163463e472d819202f48a9864f0ca21a7c83d816b004e03ec12686d520320c2e1858bda8dab002403485cd0d0e16340f9469f81ae106406480bd001201a402a864f0ca22fdc602901922262fec88e88b1049201e45f48b9b049e02b401983eb2212022a345c58d17a51a1e5f38673826e2f2a0f9c1f317b917360e68bd28ad70a3c60c44f196ba2fcc328807d22450ffe03e816b00362e721c5c64f0536177c004843f017a03848a9865107160e845fe907b02d62f8407d83fd826e2f1a1c5c00922a6194419ccbf720f605ac5ed80fb061704dc5e041f3826e2f120e7d07b17a6194403e915302d603ec0e6c1371771038621a8338814300248a9864f0ca22fdc61d90e502d5027e0c8819517ca41ec600409d983a31ac3278c5f0ada2c9a004c0650011006663182f91851002600c809d0142027c050800908324732050c0090032193c32880a1039e41c407081cd0612292c2e681f2839b00240e79071039a193c8978c6b18ce4064215856a839f073c004830b22d23f1c633430b80320274183c3432291073e0048419039a454c3278c6322f230a40e78c7f2032322421283012189073e00481cd084610a464481cf1929028600480a120e203840f9842b084e3f1c149c64f219903860049071039a193c64c8c950856109c2b59019191102860048035186e02843398425190a3112050c42921ea1a7c6224035883246da004c09d0032002401a809f814a001432789210b96247a01ac00922a6443a004c293039a027400c807522a601543278307006a447c8b580ad0d121d8c34b86b10dbe027c18580a10716318c6358c5f203231841ff858d22fe0f44004800b07ce0564119816d049e09545d280e101310e2e159916b060e01d432786510612292c3f3815d02b60e2c00380f101e605b4118824f04aa09441fe84f1234e19842c68ac90d4a31f2050c30b013e0734183807500aa0a4c04e8035223e45ac05686890ec61b7c34387610cfa006432780a118c631ac5478c61010242242178c8f17490286185809f039a0c1c03a80550526027401a911f22d602b4345875d0daa1a243b186df0d621a5c00c91530c9e19441848a4b0fce05740ad8009000e03c40b68231049e0954128838b0e5a13c433085cb01420e1c250852a89e32f2c5d88c17009e13c2396c65100320c243f38075016e))))) (q (q (q (ReplayFast.packedGroup 6 0x7140528381000e062406280b90c9e1944185911d11620924126824f005602847e283e4814301d40a781cf0141071689e8006814b001c052815b8332056a0a9c2fd1839029600380c7045a054c003819d0106001c063822d0166031405f80b90c9e194405283e5234a09241ff824c82a730946488c2b013f069c8d140838332001e0038beb17e6054c3244007813e1944003864f00fe0a54126801d000a195c0418b8118d6039406581c50702461c17f81cf232a26143018c690bc60f120e2c0070452020c335911d181a00e460e8059013e44bc6358c6100ea4594328864f00fe0a5412681c518be0d2c2b6815317ae03cc0c5800d0cda1d8c34486d3015a43840698846810701d404f8651000e193c03f8295049a0074124824f116244740c680830702461c17f83e102a6073c05082931921028632b860307961d940508301078a30a42f18c2e839f039400e8015039d0f86002814f17110bfe07684310195053e0028b93084e2dec02c814e8107027c32880070c9e01fc14a824d003a054c27884530abe22c403f82950c9e1944124824f049a434c0e2822907c20bfc1808be117320cb404143e180ea2f9c64c8c75228e321c07983e089e3027c0fd8651000e193c03f8295049a007488e88b10492093c04f8075031a13c4072815307ff005405083fe89e343ec86980051712053c1f2845381da10cc06541538ca2001c327807f052a054c12643e5800a2e4c19cc661171d027e32880070c9e01fc14a824d013e2fcc5f581530c91027e0038339087e110432b86591162038420986510c9e01fc14a824d0452187c314809f18c2318c3358c6718be054c1f584f317ae13241a6c4a715690ce6328864f00fe0a54126801d069a176a04fc075013e0384327800700fe0a543288249049e0934458911d0452434c883833902a6157c28c822d016e434c03a88b101c21944327807f052a09340e2801d002a0924127911d079603cc1f284f307ff42848a443e5992a320c60a8baf07c30d2c01c83eb01a6022c00691990d010f2e32b8659082619448d08be117320d3e1f5832d14650ce6002814f1711054e013801d025d053e0028b7b17162de45b8828f00720fac069809da25a022a003c64f0ca2001c04f9183031a062c0a78c61183a30dc6358bd70d4a163462f809d0ada054c52d409f86722fcc28c809e867314640a74007800e056c188c2f905fd0c2e0508ac90cc2073217fc2fb17a1073e10e806c814b0c2430f86290992029427981cf1945056e60e80cf85fa2f5a052c651148a04b417c8bd08143468427983011859001e06780072306029405080e50032039402f812f0042004c06582bb20c1028605b8007019e196405280f5014210f421884b90a8e43c2050c0a501ea02dc02f815b1f8e14747f481c121fa418410e82cd0142193c17f8c1d18c631ac634909f0b1a178c5a842ff8c9e194418481cd0b1a0ace51b8a60839b0be4618415b888611140ad81cd18c207ee8be8c8c839b07346338ca30612073e2c68b6c839b13cc15981cd013a163463541cd8ca20c243308a49186215a4652415b843a03de3008582814b0014327865116f62e045c48b93061216345258fd10d4a2c545c24007845a03a414d805f000a193c0038b77003204bc00980a520c1001e22080a1000e002463340a182aa318200cd0ff1fe5001e21f90d3083203a406780a1216e13cc00387630d121c34056801901ea12840e6851a81eb017c09a401989e61064070805f000a2e2c229918d0a35001e279843f0882106407086df039e001c6318c5f06960f341f591271749001e20c8441039e1b7c358869709e603a4070864f0ca20c241e58019000e292c0ae815b079a093c2c780f701ea05b419483eb220a2d6c7dd41cf8d621a5c279800516f62e045ac81cb061208dc003815d192e056a0e6c52d21e1033e60c82f9186d029616685d6814302841458289183902862b58c3680130be461640078462001c0e5815d184a13cc6164005814207ec05091530c9e19440678081000a05ac01483e5019241f2002c0a10012454c328800521462fba002c1cd0012193c067901917ee0f0c050806905fe0294002884b11d2231c848908907c1033e05091530c9e1944067807d02d6009c62c80cf22a60734050800900d20bfc05283112136424485281cf0b1a09545d442ffa0da0282067c0a122a6194485180a122a6194406741fba2a619440f9c2a3067d033e88a80ce839b41d4050c009014213c209fc44122f1028632780a12032020400491530ca20ce4050813f0c9e02048a98651039a05ac01483e5074210bc21c9188839b00240e6916119250736004842f07c104fe32790190012454c21d8c9300520d4c81f8bf507362fda050c13f0142447c067865100fa454c0b580fb20f607cc09f80a1223e033c328807d22a605ac07d907b001201a488f81cc81430bfc09f800922a619441ff807d20f605ac07d80a10322027c5ed843d0615028609f82ff07fe194403e915302d603ec83d81f3027e459405082ff07fe17341a78425084e106c0fd434fa252194403e915302d603ec3aa907b069e01e434f45cd8ca201f48a9816b01f641ec2e6868687ff00246028bf717d600241ff864986022f321ffc00922a61a9439642ff827e0bfc88f87ed019d07361c581cd0b1a19ca1c5c68b17cd) (ReplayFast.packedGroup 6 0x10641c68ea68717037403d830902a605b404a8093037616f4280865f0c7e18642d789ac839b0cbc1598d171d2a066402f812f01f237e407780130612063406a80551846037403b8285069e05b40ab86970ec61a2435e80ad056a051420c85e108923c140e68f02869f037403d809501263edc0dd433980be1bc2197c2ed05650c462de827686171abc119415380ee0634184815302ad0c1e86186b085db017c0cc812f0026017c80442b3819e3b9c17e8e5c842301147f34207805607e2101c5450379073e00d8029071907362a2846682d7067429d81ba82b7018c1c94155833a14aa0a9c23701c31ad434c40cf85f20bec71e40a1a0ea001a04fc00516ea0bf45bd406b8d9a1b8a004c67d0ec21a52003c00720f600245ee81970f7e05e44c34009800e052c034807d0ca2065c0b5802700360024035911f186e163463582a5041101ae00380090296054c5ae4009800e41ec0358343032e426c3df8179029601a48a483c9078e027c88f83fd05f6195c88f827900f219445ea8bb317322f4c01b80d104aa00244a6832f0139027e003907b0621002688f864f00b620145ed8009071501ae0358006810700a4009837c80d741ec0cb807d0ca205ac3df81790106004c00d80e900d5020e0028b7502722dca036c0451fb1001e00286170c56195c003911f00da2ddc5f7808317e2027c106834317d209dc17682511271027e0028b7717e601841a1820305f62f32041c06d000e447c8c1800917ee03840e68bfd073e300a036c007223e001430b862b0cae020c5c08c61186e027c625806d042a0834606827705da09444a084f318ce0284635858d02a901b60418007013e312c88f8c3718c2195c327806d18d616340678c0d04ee094446440cf800a073c5c0406d800a2e040718061054a01b204fc00505262e02041c007019e056c184809f010608541a186170c3e191c3288a3081430a94886409f82b6001c0308083013e080c0fd8207014244fc5ee420785f62f9a101cff321fa41820fdc2a5027f0184103409f819e0d0a041c15b0612033c003911f0ca2020c1a18a25000a04fc7e84083800a2dfc5c486571726020c7e38607013d056e003911f019e0ff40c690b7000a195c5be8c33187e056c106834304ee449c5d0851501a2445c4b087b5079241e20adc005000e447c5be80e300c21f04003911f019e30cc1a18c3f0cb2195c5d0815b189219846228fc70c0e310420985e707d629c20adc00700c20a941018005223e2df407186be819f001c067815b05260c2400286570c9e19445c48b93010616347e381fb0426180c15941fb800a2e4c2c6864f0ca223aa0adc0e9000e447c030800516fa08443e08007223e2e840028b7d187e196430b862b0cae07ec176815b008643f40238bb9187210540b783ed111d033e00380cf0527084414b806102b6080e00a8202845b066406541fb8422073e03090c8819f00240028b8501c22e2c06781cd852e193c89c415b842203a435f415598d6447c61b8c4b000a2e0432b864f042a08343028c69181a09dc2f28251133d053e030806d80da080a067c39f172100664338236801310fc8bc4007800e2fac17c8bf2800f001c0048c1d068600145c080cf01c6006201ac0471f85002601a80070cae00247e38607068607340a78651065a28ba0a7c5c5215d0286327865106120282052c4f51f75027e002864f0ca22df45c583090b1a4462004c03503f6001c0a780088107001419c4035800e42740c680750cae193c328808300fe0a84124824d049e00740e9827d01ba055401a80cb013e10d421f8c511912434c05241558c9e020c150910a813f195c003864f010601fc1508651049209340e9827d01ba0074127909d031a01d401a80cb088210fc869809f060e13cc5b580a581b241e2041c64f01060314885408382aa001c0418fc7014a073c0ad822d046301047e1422d9f8e001c0028fd1060d056e1848007213a063403a86570c9e194413c815b04aa03444a987b112b213cc1e48c2d015a072c34741cf9f8e027a052cfc70149071634680ac813f053c62b4083800e020c04f8c190612449c60d8c191852196432b865104f2104c5cf83eb04aa253a04fc0070106027c89384410a4e14ec28686590cae193c32882790826071418481cf18a62eac12a895912a60f1c4a741cf839e2eb41808b99073a42aa0e7c30901c6017432883eb129e095412c9103181507166208c431ff20e7461d409f80b242740c6809f014a0c240e5814f192a106c071807518ae036405686890ec61a5c3588231049e4414856816d179203c40ab40a5829e311204fc6590cae194413c8413013e0c240ad80a518a6325412a84f312a5056e5d7814f89e60c1a052c65107d6253c519825509e6315a04fc6511742311462084f3069d020e84e818d00ea00145bd8b8b16fa2dfc02c80d908360c240e580ad0d121d8c34b86b10462093c12a825116e22de403d804b215a03745b9809301e205b40ab4007800a193c32880070172031405980c70312020c5f98bfb16ee2fac03c8059051e44f48c18c05223a22c4124824d084e2fa45cd824f002a00e404f809d01a63f0c5fe409f800a2ddc1f383eb17fa3f2416184648107020c0ad800680db005403640838106309461581c50106324404f80068107001c0ce80828143163451640838106)) (q (ReplayFast.packedGroup 6 0x72c002825501a20c2a002c031000a36dc5fc8bfb033603740708df5028643b467d444784b2111a3a9c3ef01111d3e282849881173a540458ed88e8b12f40ad47438862118a398c5fb0cbd1cbe1a88378881300ac1bd43358c76197a139c2a70bb908de08881e90059055e11b8303066900160028273011610240e58157027a0e4c6d5471d89260df2204c08b039609cc0ab80050811055e06a828100ee055a204c1431b2d0d3e0e087310371001613980d50116072c03b80310e3a050c06a814d1bee066c0028bc300960d3c0c180dd01aa072c03b830b0cbe093c39280971c0a10241d68e128e1f10fc2924273811609cc39780cd01a232e437b8dbb0e1e433c6cb472f839601dc397874319711cbe07186f70e5d1d0e12a830a8e5f072c39742738062066c06e874301b2449c1e48b871ad20384667870f1a16012c1a7818304e6197a3a1c0310336022c89383c9170e0384667870f1a16012c3a1824f0272339c0cd8711025d1d0e0e58077061509ce1398409012d1d062db82768e7f0694117473d83361ce60e087318a06061a397c077029a0c2c12a8dba8e3b42b4127830a8cdf0a0433782328e23009c08182ef03f11ba61a8837c8003095414080770dd2000418546858b6e09e2223c0390392021e0438685046508d6127816d1811053603b82510e5d022e01887111b861cc4759808b1bf2084438e408b9b86433c68b87311d66013c0cd802f00aa034412a828100ee0abc37486bd0d7605b4877873f011608d40a4813d029a3c1471e86af01f23f84098844709c23c0c399c0eb03751cc6068825500ee1cbe0e4830a8e5b14040df472b86ae0d543194725809609cc20580968e4709cc32f471d8286345a38dc18f0d5d1c468938d170062066c6128c23028603846fc470f8502094401e86b3839208cc0f286a10d6500c600380308e1b1dcc331470b82de1bb2380c6a50a5d1bf607584628def01147f240e180920382378c1431c011bb6078815286170a041854207802e081a374c073218d0276039809c8dcf016483f46e580863f920a9c28b02a51b8e03b911a8dbf01e454746dd884a438236ac57520291b4e284901c8da3141c80d46cf8ca2408217fc06305fd1a9e14486a68d9b0edc80645618c6e1582045c073011508ce03b823282b301d40ac415d80ea0572043c073010d0f3e03c83ce870f016c1c341ff80b207fa1e6c07907990f4603c83d0811301cc04444838c72120a243c639090d121631c8484890318e4240423780ee08da1e9c07907a511fe31c847e846b01dc11a45638c6e158a2adc6370ab5157631b855c8d971d7c3ab46bf8ebe1cba35cc75f0df91ad63af87228d631da4372400d8eba0032350c75d0d411a4e3ae86928d5f1d848b746ab8d9e1b2a354c6cf0d711a9638e871a8d3f1c7438546998e3a1c0234bc71d0ded1a5638e86e88d1f1c7436e468d8e9e1ce2345c74f0e611a263a786e68d0f1d3c39245e38eea178a33ec7750e6519ce3ba872a8ce31b343a2466d8d9a1bb2335c6cd0da1195638887428c971d0438746498ee21952323c76f0ca9185e3b686548c271d6c30945e78eb2184a2f1c7530c250036338800c8b9b036c02090968403018410045b18a0e41122d7c64120b916b603f90268b57018c7df45a981ce3f2a2c7c0eb1fb90f7604083dc813701ec04d409780f6025a178c63f05e10f7e04083de87c702041f1456b8c9e16aa104c061041108160308204849b01fc126424580fe0912123c07f048d092603f8248849701fc125431d8ca20c7224cc63d093115a632785ae825f017c097407180ba01c204ac07b0129024e03d8092813301ec04c413380be04ca098c05f0261127e31e849e893718f424d44978c7a125a24ec63d0939157e32785ac8a33193c2d845158c9e16a2177c63f05dd0bce31f82f289eb18ec32344f18c76192a18fc651063d0c6e328831a82cb01f40b2416380fa058a0b4c07d02d10e3e031838e8723018c1c840a187860282224c63f200d101e1ac8ffa87ff011c7f343fd80c23eb21f2c005171d0f860028b8c879700145c543c9800a2e221e2c00517090e0e0028b82865f00145bf4323800a2df20e6c00516e105160028b80826b00145c840e182fe0d3a056c2a721ed00c615980e11dce3c7c0e58ea100ea3cec14183931c0200c46ed80d104aa00dc0b788fa80630e4c7008ea10e7a351479d81991e3e017c09a8031031e3d9425a81451ec500c601880d501e2072c03a828300b205147b184b9096a3d5c0568f6481c30acc19781cd064603846958393028637ea056c429015a41fc34487630cda0e0c00640e1850a01dc0708e9519f636dc0e580d502af095418540e187260a140c6830905f201dc6e18df904aa03c40b7823501c2055a1c9c199045f017c11741cd839a0c8e17c8ede839b0cbc15981cd1d3a0c8c695438d8aa200b21c5c5b50cbd0c8e76c819900be04bc07c8dfb002604d406e8059031a01d41428323028a3cc2191c0d500f612e425a8f2d1e6610a483c824f012e0e841cd8f2f080e3c9a0e6c32f056607340e5819900ee0a1402f812f026a009c009802901de040c07c832307162fe467d8df501aa00c41c9838d04660bbc127825103f23a421c9c1951d5a12f425a8ea7074a3aaa1c6c1cb00b201dc35986b10eba1d8c33886a90d1200344b780ad0706) (q (ReplayFast.packedGroup 6 0x9e25b7c281055e0c1c8084b6d819202dc0a74b6b833e040409844b389662da621e839092df10dc4b74b678b260cac114831a96cb1a7c3be8b638b8a198a16dc0df012d0b4e16d80b505a52d7e11585c51e492d760c0865e96b711047ea4b5988a211a2594c4cd20912c5617d8e3e9593152c2ae4ab588da13342404a8f8a96171c2ae8571149b19cc38f4a4b8a662926352877c948f1bcc3bc4a4589fe197a51cc4ff092d04a607d8162824704a40098122946f17143324a33865644ca4ccc0fb02c9261e14f833c930b16cc32f496f86b2402a4abc49712ab188c81d49538d6a1cda4a7c1e3202d0dfe2de837786ee005c1bf49398cf217ba49ac6970c8d248e320903a923f144429948fb85c20c82464c6c30e42156c306847e91630b84178486785c20bba2cad0550cfa1652423c617107b1a342cb480588e612623d3c63f0cbd1dc62e285948d8f1bcc363475f8d86144c3abc7150a5d13ee28884fa8e7b1bcc24041198232127239cc6150cbd1c760d981ad01951bc608d82f08ddb16d482c46b3848215aa349c241063519be170831a8b9b0b1c303455983a6091a29ec11b05e513f615f8342871b15342cb434f8236126218cc46f09f90c0614f8319225508d603c84270d5d087603d91c4832b1a2c2f341918dd631dc1a981c2821f06440c5810e8323064471081931d4506460c8818d032a38aa0a9c0eb0a79043e0c7818d1cc1033e0808338811716f420a4087820e0b840b1406d815207d417182ee80330a240e58086801b09440e4866e800b001400c8ed9001a34ac0a4813d02863cc47258dfb033203e409884b91e5a03a461f8c3d07420e9c1cd8f2f1e6a3c9c300854508c206ec28488c8807b014438e400d807a3cbc00680d3046a372a01ed0cf1bf604e47258fc300260ce2006c06d1d72071c02c8e9d1e5e1d5c0368eb900ea03c401e83ff1e4e08d46e5816f07de022434086930d420034045810e803300640328301003203341a78289000a033c67d8df500da3a4401e83ff0d661d7c752824f1b6e30240c185cd00820bcc10e8fc30ab2025a067c019019a0d3c00281530de20e3406786ec8de31514376834103360702376c289107a01b47e18041108d054e00286ed02a6033e0cc8341019d054e002834f051220f40368847000a0d3c41e806d0dda1bc40b6818305e6054a378c7a71fe51bb63788301869e001418086ec8de30d3c00283010de20be472e46f18272219a376d0cf10790e361c68e15027239fa1c6c147028237ba0abc55307190066002834f0032055c18082f9027a0e4c72e45ff81d242b40bf804904e209b404a8769088f141482c415782ae0c0614c83410313066c19e415785f21bc201ac5070cbd00661a78289000a03a400c8157219e0f245c38035031206e40e0816d02fe32e47e984470bfe342c137883d04630a6416b4189833606646a2830119cd055e07481cb02ae33ec667818902da1bb41a0819b038215140a38d6a831303a43b8883c82af01b407488fb02ae0d040cd81c10a8643b40c34157846222c200cc005069e072c02c8019219e33ec6b48189006a20f4067c299067900d61a080cf1a89006600280e9069e072c02c80350e7a33ec66781890272051c6738d6b00be00640b686ed0682055c39c4019831203a40b581b91ada0d040c7841f003235122acc40d0ab23aba39ec00500da0d3c07488fb100a22c41a0873c900b08d40024153800a173410e804100da03a41a782890396219c07881531d923d9c01e8805012e0ffc2068f4d0ab316d42ac8a0c91f701b407482350ee222c61448846831306240cd819d1a8a22c46b6403581d20a246b48ea91c2601b4768803d0d661d7c1278de107fe302402080350306025c7b0840d05320d042dc82d691d30d741ad8632869f0014074834f1a2e309461181431bf2052409e8f051c7a03e40cc813109723bec1d0839b074e3c0c7798f070a8a18040dd846103022326202865e9163107c00c488780ee0a2c846434f800a0394372834e803301dc145830900311c2e280840c869f00140368eb31bf23a540e480e5046a370c3858ee70682066c1a7486785f23802425c4312015211e17c8e011bb61d7c76446ed9a8a1bb466747a78f4e302241ec2f91a89201612782f90d663b223f6c43f20151f06076914a8f7f10846f147b5834e04ba185c5b50ad1055e1a08299051201ec065841902ae063c6b6830b087a35c46af856d0d4e221c12786ad05ae19c42f085ce8f6300447f241578512072c03b8059176a1adc0ab422d80be08b23d3c2bf0b991dd62ff865e8a7b14f40df40cf8726033a3b9c5050cbd1dc61a0876f833606e23b6c33301951da6090812901fa405a3b2c0e51fc91d7e01b875e8ec7174406542ed894204c211ac0e521d900d60e4828b01e200f40a982350d6500160028e9f006a34e409e81431caa0e4c6fe40359dbe0bb40668f170512449c01a42ed9e2e449c6e98edf05120bb47f341a581f204c2056c1a500be02b23b0c02902b500d66e980d31e8a00d479f803b1fca0114760875f84b21aca176c043008a37f4760816f088d001600282ed1a5604f40a18e4b072637ea3acc72b06f90bb63ac82ed1c951d7619c875b80263f923acc1390eaf433c6fd4755a0ae0c321b3c35102b50c2e1538ff081170d9c0f340318b6615a2002c08b00ee) (ReplayFast.packedGroup 6 0xd942228fab030e302428487de8eff14fc5f086ed97520204010801100fa06d45f887830fc61bb427387e1024211b4086812d1776379c6f784f30fcd1bb65f887e3180a2ea405e80bb017240ec40787eb0bbe0cfc3f785cb025a152673282f91c8914fe5d48549036a1bb45f88c050a7e1ef43bf903b101e1e143e3477f8efe0204010801100fa139c09087bb08da04340968bbb1bce37bc27987c28f0b162c5d480bd017602e43e285df067e172c1968e6505fa3bba29fcc05036a2ea405d80b900fe14fc3c2878b04560cfc196878e8f0b2fc43c380af004a0084008880f0f1240ec273878502423f941be812d06da37ac0a18ce28a7f30145f88ba9017a02ec05c807d0a7e05443e5903b101e0cfc2958bfd102208ac28b883e902301fc03e8e9305f23a6a3e5c07d00f62fa4042807f09ce15042a2853b17fa1f2c3ea8819102208ac0968e1e8fab020403d802500222fda3e5c0af00223f94040802500fe01f42c58bd7000a0df4408812d181514fe6028bf1036a020403f807d065a1f2c1158005109a203c81d84e7175201ec012801106fa1f54280853f1066204c0968c088fab2f5c3ea480f817a02ec040807f0c422f723eacba900f600840088121106620844098085021a04b46c247cb980a2ea405d80b900fe0cfc3c747b9821a2ef23c7ced705fa391a376c549036a2f143e5878f0dda213c3e58325036a1e3c16f81510f722f2c43747b98a0216d482c8bd68ddb2ea405d80b900f601f440e8085101e213a2a4c7b9178a0b7c2a486ed109e1f2c03d807d104a1e3c28387d4904b20745d480bb017201ec03e8085101f05446d182fb067e36d2376c505101e1bb4437480f8f9608ac282884f064a01ec03e8bb702a21e3c3eac18702361f622a4c7b90f960c9416f8ba9105e18e43ea8825108a1524437887310b602f4057846700fe11444074549810201fc2da85690a923eea422c7b90faa216c41787cb09b216e4040807f108a1bd4343881f10de15a4432854910da0db42bc855a908b209423f836d10c92096237884e903f18e416f8815865a07823eac7b90f962ea43ea480f85be08ac0f082fb1c991f5640e882f10b602f405d80af00f60094008807f00460de4231844b06d220dc7948ddf217a095412c8f4104163b3a3dccba9017a02bc03d802500223014601884917c21f5440f8641124613d42658c0708c60de43dc8825108a2054237836908fe2154377870309ee0fac60482fd1de91ee640f8ba9180a300c5f087d5004a004432084f5180e0de405e80af08c6203c19287bb106e1ee2407c81f17523014601884917c21f54491864109ea301c05e80af08c6132c5ed880e906f112c1b48ef505fa39aa407c80f089614bc38a876717be0bf4613481f980621245f087d50f7a20dc40f832509b62f6e31c904e8fab01ec03e85070b5e061c08d87d490ab369c17e8dc0909302e405781bb17b62fe42848507180a2ea405d80b901020cfc1598855181a1f0c19688211092303e1928639130530361e385111029215642a851110992f6e5fc865d1806303c27a80bb0172020403f855f181a17dc5ed4c0d817a02ec2ee4bf99806303c27a863b178a01ec03e81870cbe30445fc850d181e13d46088ba9017a02ec012807f0bba402c5c5862d09923032608c0bb017217f45ed4c0f8c8230364198511106d2fe65e2863b0cbe02f4057808100f640ec2df846717f2124c2074c0b80f601f4604881309e6336471383ad1c45300e5ff8c02981330246d683e91b4d30261f583ed1cd5301e2848bf8980712846028ba9017a02ec05c833f0a52300a602c0bb00460822601c07f00fa2ff46008309025a393a600ce6105fa3baa5ffc5170a2621125fece2b05fa3a5a5fdc44f20a12fe605e80af010201ec012801106fa103c20a85fb08cd2fde1be840e97eb112c1b48f8097e704f46aa4bf189ca248a5e4c50117912fbe7d8866497af020403d8025002216d45eb4bed865a2d7a5f5c36f0ab52fa66d182fd1b61184e3098be78d2e11fa5f2c6970c252f8e284841297c302e405781ba97bb15a428c85b30bb92f6e19f8342979316e45e44bd786fa10525eac07b00fe0b1c5d94bd389fe13844024bd184b209446e84bcd9b72095475f4bcb84562eda5e4c08100f611742094bc78a9a15725e2c0bb0172020419f80069787136c5e0c46f09012ef623684d109012eee09684d1021a12ac81984809773185c33c85e8976f01fc03e831317da415a5d9c5bb04f12ec611583130b261b2634686c8975f185c343855a83c30c940f04bad88ce104a5d5c51109f12ea601080b9025d2e9e05e80af08cd1cf639e876a926b24d423f4915922a0dac48049838b961d563b3898283c308ac3aa41df83be07843194ba58a7614a25d1c427069615b41c34ba181d2429a5cfc0e9033a032a5cec43f07212e6e14a82631733074c1224b8980be2e221a7c50309c211cc1a74b938a9a15825c8c85f10d215e42b14b8f80a61d625c6c36906da205a0b3c16709f12e2e28c85b507b900662c680189713018c2604b8781d603746cc45679cf239ec2b38e3a8f7f1efc6f284271bc12e162c6800c970713cc1e64b81876e0eb473647bf88361efa5bfc04f02492df603f829f01952dee80c84c716f316d42b54b77820e264a5baccf10b1a339a5b9c05300592dc616285bd011e)))) (q (q (ReplayFast.packedGroup 6 0x1eee2e287ba8fab14043ea415d831e05725d0c29917412e962368bba8dc706745d2428b85161b8a36fc4230dbd1b7602d86dc9853068c614485b8a12216a5ebc50117ad314e2bb8ac898a30a941044153833a054a627c64f0182007c0618c7720fa001a422c4e310892f163288bc4989b091c013816498970d4c24e4c498a9e165a623c4390dd5255e32e8956988b139c81d4c438aea13d2620c36b0ab530fe14b813e987b07441024b8b971615aa10bc2e10639082e1058216987711040d485269153288419388a898730dbc5c94c378652252a619c4ff0931051e0a38cbe986315f42bd8b4897970e8460646d596fa1b52366cb7d1aee1b346be4b7d97962df2566caf906de2b32617c1d303e930b6190833e9857038c0384c298872149a613c5b50aa20f6428a42d985a216ec16c4c2581d206e40e082d105b2308e28188268baf074410445d58baa03242eb4c21809a024a60fccd3027a37ca60ec0471fc9306e2a587150e261c847d8855b0aca198a0ffc56d03fd1e8e06180c10b721e8a602c05f180a0e6c1d08e6a9833141424e4c17872a35d260ac46f08fd304e38a85369823413429b4c0d981a0eb41d98f90981b3dd41dc8f7a8e5b02fc05885090e5900fe2838804801300fc0044c0b89de13b4603c50508e61272602c05f00ba338c601c39519d12d961cf8b6497ff171c2b74bfd8c622fe631284c897ef0e6c7364be987460ebc6a84bdf97be3ddc1dd8f7a97bf0ec41d98f9497b70e6c1d383a51f092f2e1d283a1074e3e7a373c1cb0dcd2ede06180b1080a213c2324b8d9ace0e5c6ad48278b76197a1e4c4931049028605083c887db35a41f68cba901b2e34406836b104d2df65be83b707723e525becf8d07763e425b2c3991aa921ce00d800f024a0484437c63f1f79216e2de8091082d213e00f800f0b720dea417c36d08da2084254482b8a96156a3f9c13919c91e6e031879b07420eb4701479b80c60174294cccd072a332a1f2c82f07ca018c02f879b0a520e841d68143027a37b42498e668a5320bc3cd84e30fe60f944158451109e04b4294484f908215fc3ce4529905e138c06180bf00be01742948cec9057018c02f805d106a04b4672838510a51e6e3f9805f00ba007c007884f10b60df43cd882310de21423cdc01f001e0f941be805f00ba1144415857f0f3621bc3d0482b80be0174415886110df0db417e8ce290b70f941d6801f001e0df409e806300be21561d08e66909f0f94030805f109e0eb409e88251c71213e030805d00c6345441283951a25209600f800f06f91fce1f2805d09ea1fcc412884d87420e7c6c048498c8213d2417c84907ca018c02e882f1af60e847c9484987ca20bc1ce8824907f20fc3208848908b1904422483f9092211441f484989ae137c41a484580c6017c23984c4907f137426f88228fe7030c05f86410a511e8e2da85d887cb0f94417805f00c6130406180b10c9a1e8c2bf84670fe51e8e3ce87a3070a2092417c0c3017e248c29443e587ca030c05f852687cb20bc02e83e50c76030c05887f308c61dcc41bc0c30162119c419c5b908c520be02e83e50c76017c274864109ea20bc05880c308ce118c30086d30e6120be742813d1ae91fce030805f0fe52096031806100be39dc17e8f008e03199c380877c902320448154821a06611fa40ec12d0f39206609082f290271ecc3ab48118df21c4a3f9cf0b05fa3a123a9d033205503c625c81308013034c0c7816f09e61d4c00480f08fe3071c0ffc29103fd01be023806e81e303c40b781588fdf416c85e415d89e605723f5c05703262ed23f4c4790d4f0d84319467181fa0054171811e855b15b403c858d03961b9c0ff86a70d5a0ab433885ce8fcf18fc7ef45a38876168c1b083de8fc7185c34685908fc31a3438447df913204344ee47818f0204343e847cd80c242f401180ca82ef021419481768f97194432f47c786da1f162a6855a8f8725bc26447bd83362df23ddc5110f7618342c890810cc51eee2888b650f1d1ece26c857d0f570db446447a58af2152c2ad83f10d2a1c9a3c9c2e5022a0bc23c7c51109ed1e2e0a485368f0b16f4048827882ef05dc34e848486131e142988ba9017a02ec05c878b0f4a1e3c407833f0bbe0c2419685c705fa39923c7c7af09ea14c45ea85828f0f0d0c15585ea861314c45ea80bd017617643c287870f5e1e2c01190bd175202e4012864102b60cfc1848645065a38dc7778ee51dd2170c251883e861301fc03e8edd1d320c24776478b97aa1eaa3c4c58309e91d2e35a874a8f0f14c45ea87ab0af61e923c2c5310f261f343bfc07b00fe0afc376c1ed04e914fe31890168a6314fc3f9853f180a1bb4298877f09ea1e142bf87928f0b1ecc3c987f10fd202f4057807b00fe119c22882fd1db6371412a82591dc2086475a478385f63ac23bfcba9017602e43208ff70fc60cfc5ff82fb180114c6602853f175202f405d80b90a6240ec40787eb067e1fbc2ef85cb0a9114c629f86ed0fd230145d480bd015e009400885310fc619042d784f50fc22f8460387df06f2118c41b4531899614fc37687e9175202f405c80af00f60094008807d09421dfc3c185310fc2141c291815b1fca061c73b8ced09260e6c73747838a1e1f9a298c46d00f601f425586fb0d721b0c09d8717090211fc29887e70216) (ReplayFast.packedGroup 6 0x13d22c8c54f0b96164249dc6391306153449d836f1b5a0ca48598ca09b5b1534323876b0fc61a5435a85c107e236b42ad4983928a0ca44c18a0a9943420c332493b8c7224ec350c3291941079635081e49b8315d43e34dbb8c761f2a6dac949065236d26dcc0c9085e10ec64190530c0536d631c8949141a27441b780850c8e1a541f94db1809602526d6c4450aea180a6b8c697090d32864e689cf0aab172c3f1436186c21552641c42f1905269e22587a492a70cac1a14653911e22641b789528803144c82741bf837e35c4650840104f209ec15c82c3134e0cf406381a118ee075432949a786360c7c17389a703ed32860df8d711941368e28890da9ae31944163827704f23214200872318ee18740148321063606840b24d5f8a9a3f8a3f1c54d0fc5328632883351385323628283f7085e125c23a8c769913181c161858498af31dc217841698970204016811f18952dfe063833c9643144c58049a78026005c0b280c718ed046628283750231222e39b86b50f89221e31b8a10908f114429b4239818e04ba0dfc1bf0a12024411c8847110e264c0c38b7f024a09f400a82950499221e0138029049a032463b4847818a031c64447d182761d5a3b8c5cb1641194e00b81f68bcf007c2f34313857e09f2182c479005908e60df865104520f0c11c83050ca627fc3b8831313c91dc62cb854d0ee2283a329c50906690c4e23780910a120f0c39b873b0de61a7c18c814b030e042c242836510b610bc3294239847208a41828847110e1f4418989b2910f142432883350786221c22e86030aea325450848878a12194419a83c3110e20f6508883d1411221e2848651066a27fa423c6510a12020421d8c77003e0d4c42d845f0196197c0b0861d03360c72329cc77030e00a400b81248bcf030c63b43058ca20c12189c0910a12020416385cd190a0fdc22f8c8d02c2032a182c509066a286a0dfc1bf0626269c443865304520f0c4238c5708de15342cb873b0d1a1a7c18c8ca111160c142f34d2b8a020cd2650c3c3134e08a44438c570a9a165c39d869f06321cdc379846f02e232824d3c9a7064e2252685c4e519f7190425f4ca186da12124d4c6970e4d0c4e0df82290786211c31c90550e06328462c8313135227dc0a88898994326b44fd889d02a20c62644c24d005631da31ac9d9191227822cac0eb08cd099623787370e761bcc34f8d2a837f09940df9019078608a465085010ca2197c31a86151942286c2ca89e51f72342c4508fb913fe11bc3b887370e761bcc34f831909ee05c428b848119f627ca685c9fd113e283c237854d0b2e1cdc39d86f30d3e0c6427b81710a2e12044f88cfb899612fa650ca1b194228246858cfa9a570c640b884809a171eec4ff4cfb93fa283c41ec83d19392fe62288c1084cb099406380b717f133c616e831c8fc31f8464e4cd38e9217a2665c4510bd132962e3866299432764644c9e30f76276a5fcc6510c76197c28081ba858b0b1457d460f8b8e284a132c1bf0c76194432f850108020fe4132860e953b2a8c2e38a9c8c1f31dc1a9860f191226ca162c5c715e9099663b835f003e40640408265058a0afc6388583032e2fe4274864c84cb09f41328c6f89ea193432084e884cb078c63b8029002e049c1b0835f0c1e18ec3288229078615d4652821b06860c541998633025e19146508265140232546374ca184ca31bc26c86d51941329663b8017047a07da651c5c50b962cf257bc5c50b962bda569c5110a262b4a650ce1b1d1a04dc6bf4c9f86be00a43208c8b825e132236ac5c518b5099650c8a1313f628142e3851108a23e8a0dfcc8b04ca1b5428081be993b11bc3c741bf818e02dc0df4c89936e26fc4dd89b9137a14441b685cb1f0d1b5621d84591912181a366c6d50d99325e2378c970631326e3c78c97a06a11fa644c2c31911254e2a689530ab5322632883350b0a180a583c517160d0b26029837c84cb322c64b8c9b04ca0fe416183c3136626fc11482c9236a180a164c575192a2362132cc7706a6099400f82c90ca2105c64487749937322c64d8269192206f25fcc23901961ef40cc8bf90639326e63b8c97003e09f404784010ca2197c644c7bd1911326628b8c00992f31dc0148c86992b15342cb87370d6a1f1a648c45d0321323e27d883d8a9a20f43844c8b847202041638c8518ee007c0148353190e322c64683f9236a181a646c6510cbe105c30e845f0eda0c72645c2c7190a1944040808f0802032c32f83331913187418e4c87832e0592642c459190710ec3034c8198e20d0a4a9c9530b2d31ee1c2856e8b2b316463d859498ff0db48124c7d899640ea63dc5c5141d31e6346877b0cc931d62e386648627192430b86ab0d1a0c4a637c9dd13c627842a6857d0b2e31b64a9855c98d718dc62c4c6988a217ba633c4d315b1318e163834298c3076414e824c908f277444889a313c218dc2a68327108d316e2e58a1498b31534423460f8542176a189c5970c1e153418989a898af26a41938898910f26b4193889c855b0a04156423783de08da0c6c18d110d1c4607c8710951f15dc5474873989e21ca62ac65701c12f4614282b4979b2f445e647a586d61e925d8c32517612f7e06c90b48ec310fc3b0400181a200025edc0e70dc92f2e2228bca82eb0c9c0ba4b65874e2d925ddcbdb17bd)) (q (ReplayFast.packedGroup 6 0x11bc1e384d907e30da4225847f07e21a2437a4e4588de13e258fcabf1c2a2c7c7d98b409c7b061c06e8096975711bc5d54e39a03212fa715c2e70635389e1c98fce9c2b2c7c2378aea9c27282426c89e4835302e40d44bad80f6020405780bd1759381602e80610449380e28889fa9bfb27bc6fe8e0188e240aa6fec9fb0a1e27ba6fdc57b142d37e61708df782360bba6fac5c51f46279e289851113cd37be1e38b269bd701f403f831e9bbf02bc05c81c09b7701f403d8186847340643758239099136d61e38e809b5b061c06e81c098af315c20a4d2b852a091a685c35307bd33ee1e387ba8fa3143c3e88faa96cf153c2e58b670cc9327e2898a82993b11cc2718496993710fc0ad41a9818a06a48184b27a0aa1c0c30b868d0a2213ec3c7814b0c1a165c86d8229164d312e2378c9a97eb144c299493b870a2ffa3f0c7070d7240aa2f3c473193d0fe635c8706824f0204093863d0bce0fe427f87370aaa1bac1f180c9018e00ac014801706be0d4c6258bf5093a05e463543f987f224ec1e187e097cf3ec451948978b720cd22aac5bb0f950fe60938be707f213fc27386530a8d0fe60938be70e6e1bac1f1835f06a610bc80c8c9f078632742aa83f90a220e344e7836b112d32861c689bc964314445904555940615544f44c9d9402282c64e89ea993f138c67d4c9d8a260e325f3c1270c7a194404085e7193a13fc39b86eb07c60324063802b0052005c1af835317ea2f9c6254c9d878627fc504851119230e3450b4c598092313606f809298930c8418e829f048d2fd627f81b518952f9e24e81790cbe16ec6354b2786560c7a0dfc0c7037d24ee09387378c7a16e428287ca8b230ed41d783a31ee915562a685cb0b220e142bc87370d7e15ba1f9c365172506fe05b81b8824f049c4f0812707e624ec2dc863b0fc622440df893d065227744ef86370786155258ec57f059a088249dc6eb07e6031c1f19019024e0f0c64f89d913be275c28b838c8b9b16ec2e646a18b962be21f9c12713c90e362c8908111910c661b681718f8e2f9c3934127a032049c2dc83e306be0d4c18c893b1a1605c44fd8a0d142627bc1b68517070a3de20b8c127063216e437583e30b7603240158247078616ec0b8838d036a1a846d68c5907e60ca46ef493b94360f0c80c81270b7616e437583e3019200ac123842f0cba0c642a3835f0052031c0b881b502ca04bc1908625099213aa18cc1270b720f0c3f081270b720f8c375843b0b7603240158247085e0f0c0b88c49189a15d430482cd07f20c6446d43f9939227d44d389f8871b250418c894682e326dc18c89bc824f0fe41c6863b02e2049c3e5850311390fe60b8838d0c76049c49d889d0fc61bac217901907861bac1f180b7018e3284641801706a60b341fc493b82e20e3431d901907861f2c64e86eb07c602dc063842f1906005c1a982c307f3425c1fc893b06da2c7428b8511193e2c2258ecf811ef20e846ac493b966a2b0c2888bf4912f112c7c047e1941a28144e889a714250fe65918b1d1572269c593438d943605c61fc81270ca20e343f0893b02e206d43758c83059a21da3f0c63b19221f8c1e18897112a1f846ef47e38ca23ef218cc46f0c72153c2e5859106321cdc3bb86cb0fc619921c6c3f90c76049c1e187cb193a1bac1f180c9018e10bc21d80290b9a180c64885750a060e3264ec509037d32461e186eb085e10ec3018575189b3124626871f0f8d3136381867d1bdd312650089cd13ee282c288844b0b963e8a0b8c1b502e1194e2178c4c87f30fe409388a1036a270a1c6cdf50452194a18cc54f08de18e409d8735229e0c641c68c489193172c331483d86de23221fcc639078628444ff8a09107a15342378c9d0a2208a4383869f0efa199c19583f90d9531ae19e90308fc70cac1fcc2dd0635049e3f1812707f205b431c83c313f625246da832902e2415450287031939313622e86ea9277328469586ea8fc705b40df86eb085e10ec2e683f9824e26fa1c6c2291bd505c6040850102e21f2c06480c7190a18741a09031189a0c6a132c0dd012505ce320863282e331dc00b8c91036e024a093c16d0786049c0df817104ca0ca40b98591128d099631c83c30ed61f8c35a85c11b82180c1fc8dba82e3049c0b681bf18d60e34093c16d01020f0c37583e30192031c217843b0052005c0b2812702e21734818832b127505c60b686eb016e0f8c00b809506a600a406380c9078605c44dd41738652250439d82650d3e132c0b98dd38a02374a6f5c14b05ba0c82635c32912890e3631c83c31bd505ce4a08c9d128505c60b882291be905c61c68c6b0e7626dc34f8319136205c40b9836f1b2537d60b28d709bd71dac82a86f30e0637aa6f7c59113f232745014deb82da27dc2378c9d1402140422e854709961f7c2404d71867a0c7a447c22907191a566b8872687e70dbc39b873b0d6a1a5461c825f07e51a8631c85b90d42223a6d6c639141636b444c4de7942215e450b4de58a9e172c63d4de3859a0d0a168c0e905a2378606281b89bbf164444d49358c7224d26edc2cd0c0d36ee6dd8dd09ba711742a34dd18b96285a6e2c45d0c0536b61948dac9b87012c04d4db98c4a13d262cc36f0c72191c3b58c590d2a1ad41f9825918711a9e1af86a69b5b185c3468590994302dc6dc49838afe) (q (ReplayFast.packedGroup 6 0x23bc3288112863318dc05288ef06320e347018eab0b5e27821c6c637014a23bc18c86511042185c343838d1e5a37bc42485751dd60db44f18a3313890e3632089d91b8213d2052c651014a23bc590853513ed029631b83190ca223bc4f3838d14661d9c37d83f10c6e1d9c3bb80a5119227e2052c6370a9a37bc59380a5138d0e3631b876720aa1bec3bb87030cc60e341f8cdfd13f50e3631b854d0b8a27f44f88471014a1e3a18cc651071a23bc18c811393ee144450683f1141e28cc08986b087e319042e284f50aea2d6218cc38d11de190440988050632044c4c18e9107e22342089c6410a0e11cc2718c9d093201441bd811306a2179c3da84c487e30fd41f888ce86330e344778813100a190431d85bf0f96141c31a84f50aea3a447588941063120163208511100a260c46a49b18d1e1c9a409c38d11de19442848897100a26c450c89230b5e132c40989e0936323bc3288509112e201432084f50b5e15d44d88941063224f24d8c9fd1da2278a4a0c6410b8a2d8c3bd8679188631b2402c5111c0627f42e285af19a62762344c4e310090e361c688ef164227dc328853593d62834238902b0df61a6409d877d0f1e2d8c1e38a0f146627321c6c6890a420e3447789c914de29c428889411362049c54188cf0a6a36d24a0ca710a2225040938a8301523b4c53d83c7138d2a0e166857f0686193419584cb1497292c3334a7b825a38ca538cb6b0266009c1748c4893930e3447789c914df14444f78dfd0d721354536c7170a6527261c688ef0ca2142444b894113631b5428886630eee1de439a86b91de6095c700893e9283144436a86630eee1df439086a5178e15d481e864c8bdb435c5e34535825a234a1f9c5110f7617141e186691c9a17b43bb84450e420fcc207438d8ca223bc4f389fb136227f45198941139227e4464838d0b961ddc3be87210e6a1a94779825717260fa429a4a338a12225a4d8c9e71dbd23be17087e19d4205e417747d19de64204334468995121f843e88a8d137616c43448a788fa31f845468a89152e2a1453683c709aa112c3e847e195121f8447789b10a2226fc1e38ca0814b415438187670eee44cc83980a50656052c67848ef8fc226da410c6410c6e141c2718c9d09e20d942ba8eea8fc31f845448821146616c428888ef14de3a5453e48ef8a220b8447783c7071a2a6453d48ef8c8229c4533898311dd28ce410851114662a1c238902b0a221bec34c813b0efa41cc752866694672084544851105c228cc1e3838d15320bbc08d8a7a946729a4238851120563b3c34c814b0efa28cc10b4821951229ac54888210b6229dc1b78a83192e2e4a541c4db06de0b8474d87269043327c54184d51bf229dc236836f104240aa3f0ca890fc226dc69589be8fc32a243f085b118d614442f08f171e4e29bc551836f1d252a6626d888e8fc3327c7838a990bc22a1c55187e109aa14bc0a5871317ce085a54cc2e10f760f1c5348e9f0fc12a263288509112e391454c8e451376391454485b105c22a3453c851109b611442978ead0e2939162848651112e3c7c4e086510a12225c54485b11e3e2a4c2888a7f09b60b841b68e9f1c893cb631b87670eee3ca62888b629e4f144476f4f1f8a122a2478f8f270a223b7c4df4f27952217147938cd314ed3c9e64e83650afa332c3a587c49e3f2a242d88c6b0a223c5c26d881298db15342f5825304b631b47794f1794fa3b7e2e28e4d199715f46654c6b952229dc2e28cd2951331ac0a586510a12225c5448c9f1e0e3b7c3f089b49513327c54487e115253b7e1708c9f1e0e1f8476f82ef023629d23f0c4710fc13c1e64f8a83152213542e28f059496198a781c6371dd53c0605a8efb818a07026fac209043d327e2888c9e98d73bec1708ddf0ca2142444b8df518d602d40e04df5937e148406280b3018e119c2ed89c108a237d277dce55063931e663c8ef38a9a164a775cfff0f893b9e12d85ea928b0db460a43199292250423783191289204e228881299a711442be87b319a53b861b6857d08de05c21fcc3f909553b7e23784f91d333a643834e9193f6274474a89e08d6327744e68e9513ed0fd61b684d90c6e25044e4844b0a5e1c5439086b10ece30e412f83f49c8b3a447224edd8af22b22344ca6d0d122a5a76dc7270d1e0f0276cc44b0a6d325e0f1844891df1a24477488f878e0dbc60a8c970dea052c346888f06413b46237831989b20c62767ca690a1e1f863f090729d931c0c38f4ec18c6e357a75fc9a90ac53ae61b78c390e4e1a5c23f846d15053ad626184c5087a149a740c9e9025a145c7404e97802a009c74b4aa39546113c537417d82fa0bba759c0c708c53ac64fe868913a5041608281329d5f3a342974811902214ba756c6c317853a663798bc39d322f0a755c4db209d3aa621786ea9d4f2eac752c14b0656085a74fc14b1d3d3a8e3a385e88c6b27144ec89e1078e18d2750c2e11d3f1b3c2244e9d8a2e1c0c27c475f89b21d7c8124e9b8d2e121c74cc10b05dd0fc626c83f09d2f049471e4e9586d2112c749c4d920863052748c7070de63052746c6a50ea1013671e804d030d39de1b489349cab066c4c3c321130e0c72727c6730e8d39363a38fb10cc5392e1b490249a5733ec4d8475783a634aa1f8c46f06d2112c1f88c15078e1b0c70187568d13) (ReplayFast.packedGroup 6 0x429412a83229513074c1254a87983e050c09c8cea950b0d4c0164a83a3960a9c5e74a818192091253dc4590c0d29de649800694e31274537c63105dd29ae15190bc82bf10f4805410982be06640844a698732358a4e4c35112c126de79e8ecb04a23c824c4cf97109a3e824c3c5690ba609124b9c1110059258617182e50059254e05a80b70bbd25162198462928733bc2538d6691c70cb44714941865a28c2409cad3102524f626e84df15d5223e23186069117298c2e58a5e895311c428b84a890ab02445f14821889a3e9a409cad50a2e2b7a402c6430c651f861968a208fa3140c19a476d81fa03fc319473b8a12022a255c3310ed911a62e28468823302940da811887e7137440242e989ba1f820b0c1611fdd05ee57f84d1163104660b384cb014a140c08c85b908ba12ac2a3861d035a261c0bd841302c306441ea897e82331f444e181670996029408c8c7d0a06188c31286630931046608c87d102ce137449e4119814a140c328833502ce132c1f98bf102321cec05241198c620b9c1748119092e0dcc20290030a8e0584295473b8cc61cea1f9c0a517e21f440b384dd13c2135c1f9480589ae2b623f0c4d715b91f4605282e10cc60bba3dac5590cdd059e05281b502cd1e3e735885519c512fe26287b5097d1c26281865e8e0f16043664663835a05e44c341678cc6270c38386cb014a059c383870902f21cee4aa8c328e6b02d4059833c8e1302940d689868e0f198c052816709ce270a365c62520751ac61a8838e8cfb089437b82208cc737e40b3464b8af22d520d4c5170351184e0be901688ff11e43f48362835311c4814416782ce02940da82e1137e0b8416e86370a9a06a44db846f06da184a0d4c2e1136505c62e18c7a82cf02940b38171035206d455241a988fe06a40b38171014a06d454a888f14e518d62df865e88ff059c0b880a5036a2a020d4c16702e219f455286b115022a547708aa682e32fc4052416782ce02940da81a902e2052c54886630c6906a60d489b70d9605c40a584710a2e192c4d941a982e2052c0d4847f0d9729d44478a68835329dc535894f1d7105c605285030d9e312480b8e9682cf02940b881b502cd05860b081a882cf2a940b386b18ca216e443789c282cf2a5455385c502ce2a2a0b8c67d02e119fe12d85ee8c6b11fc56c43f387e62b6a23fc517022711c408941718c6a05c432880a50a06225c53e846f0cc60db40a5847f063a1bbc1958a9d17dd198e237836d08fe1bbc74e8a8682e319440528503112e18d4331867f08de0db40b8869f8af22a7a33fcee10cc719440528503112e29fc2e2816712e60fce27d8ad682cf145c0b3866302961ddc1f9832082cf145c23881670cc518d631a867d836a029231ac0a50a06194444b8a93152225842e286348c9713e438386f3128913ee2bb85c30bcd094e2838498824f074c82340a5824e029450882e109f5049e052812704a60b845044127824e094c17080a5143514d616689528473311c11c412784a60b8405289ff1296049c288853513aa0f1c64845358e6e287479685c50afa14d231ac57d0bcd094e12980a509f62822308c05306f6165e01581f489f737dc09344f78c2213e21f9c2290e6a3bca129c7e1014a049c1f9863d0a22286c2cb814b04a608a418d832b0cce1ddc3bd813b0cf213ec1e3858d13aa12ac6658a1c84a7286c2a6851104a613dc50e873b0e6e1a7c4ea83c709f5165e50d831d06420cac1148dd10fa113de50d854d0b2e094c1e38a1d0e6e27521f9c0a50fc227fa0bec1e903de00b2093c0a5024e2bcc59c8b250c962842093c0a502fa049c504417d82fa049c1f9861d05ba029431b8a1b0a9a27fc23785110d961c1c3bc84f71e520f1c50e84ab13a90fce0be8127014a286c05289ff07e6052c5d587090d3e1a343be8b67142d0fce288831d0656199c3bb86c309b62512093c2e10c7e05f405283f31682385422481e30d9e052c0938b4309562afc58f8ec91871049e052812716810fce17080a502fa0fcc4c486350dde2f0a1f9c17d014a0fcc597864b8a22136c31a87130a6518d62888fb10e063a9c33343f382fa0b841f984490d9e052c74c8baa87e702940be82e105de136c22481e30c7e042c1f98abb09562cc42e285e70aee2caa1f9c36f0d2a30e20bec0a513ca02945758ae30a2218fc57e854d12f63a840a5817d065619bc114825315fe12ac55983c7191d094e2e28b632102164a0bec14b0a220b8431f86370cce436c3bb813b09f60f1c559850909562bfc2e287d104ae094c0be83f28bcf18dc29a876720aa357c3a4867d0bd60944779453598da1d243908735178e095c779451b91163bca255c5b90fc50fe635c84aa822704b41fc84f8814b044c05288ef14010fd65f787468227029408988ef1409044e052811307ea23bc2d789f50a9a18dc4e589db06de11bc26e861305ba223a271c1c50c96146a1fac113014a1944284889711de16bc50389f513b60c6623781278afa0db426e81708227029429083f511de27d4089812713960f1c5388e808227044c18c43f5814a1424328889711de044c4fa83198c6e27a482a8fb10a2e0c62089c9f5128627a450383f50a2e171412b811306310fd64f48a070a2e0c643bb872118a6280a1f8ce55042d0e36040867e86332d8c5034113a1023bca052c319014a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36545cb80e302d60d1c1ca8d98868f215c7ed8a331815053e0988d84808b01146d080e3054a08540a740459d72038c60e8d93094601146c483471b1608540384347868e15b436b89510fe1128e25084a31d763612251c4a7094636742198eb69d77066409880131d733f0c75bceb11b31128e25084a3094e366c3718d9c9a170ffc6854eb19d620e846534d0b8732364a373c0770dcd0fde1fb8d0a9d6704f46c24eb1872a0ffc6c943478ada0d1c21583869d4f19846ce47e58fca13226f5cdeb1aae0e847bf4deb872a0e6c6b94db9809e04826bac5bb05863a9a6b8c32d145112c625b84b10c653416196894c9a0704fc2eb8226995f14242064acd959a2d22600c0172015159e2b38c00985b0c840d0831a82c718bc2d28c2c820f041c0b14a47948e305264cc3a1072a356a5d9c3ab1f192dbe6ba83a71f1d21b6166822690cb046c2838dba8ffb113c29b47fb88de043424047dd81b22dba3d7c0bb01720cfc68147978b7a3ef23bfc8fb0efe14c2011c797004621b43cb802310c90cee03d807f1765008e2ba87af00fa1f7405d80b9067602f40118ba909ea0cb432082090a561fec64c87fc80fb02ec05c807f00fa35c2606c575074e30323d7c0bb017201fc03e84f51a06189461647978f5e1e5c18480b9017615d403f807d1bd636e46164cab995e341465582511961341612a82591a091ec605787b096eb2dd466e4bdd817a02ec040807f17b9343e687858d1a413ab623984e10989340e6f584fd0a6123ee03f807d11f532be6578d0304ba348a432c57910c93aae2dd83349d4f07b413b4c6b8afa31aa752c3290ecd3a7e74f89e49d4310fc1164e9f86de275274ec6010b113a6e842855a82df05bc0444e998c2a186c02f806309892dae06c8b6a9d2f0cb419387548bdb17b451b42438482090c0fa4e958a0a31ea749c2c104f900d631e80348fdf0a8c3f74e918c6e3ffa130c32504c1102600a840882e30eb47a1405b8af605c202bc05500ae016c67240db8cba09e2020c04101b529de53b8353000d3a065e984ff09c2395602884969ca70cb416f830c9c9b141c24e470b88ba1c2a722c07f05422c9a589cb1309a22be2720c32d145538e62d6886703f138ce150824c9c5b10c41c84e298afe193270ac0eb0a8d069e0d3852a800305bc0004e03925a15f449b4e018c7a29126fece5719be0e947294df7804a0dea6f7c1df04890abe12a8281055d37561ab837a9ba3077c2d64dcd99b238a41d28e249b8f02cc06384649a1710bc6854dc1874237b26afc0131abd36f616f830e9b6b069c07a4db380ee01d46d94b6b850e41dc5b54b6f839209445b74dad9b1e36240a68d8c9abf00a41bd4d2b85f238b2678ced70b1a3bba411c2fd1045332e0738070994316dc3e841d983b20a7485e4c9f833236b23adc0f5026602cc3ad4c97a24e087a648c5bb04ed32062558c810cdd323e2878532990736e480b4c7d8c6218942614c7b8c9e16d419a4c6d8b8e2b245e887210f0f0cac3a4878698d711341b5874b8bd21d2c2ad4c55859a15fc6f182271787066c07181ba951f2f0c51b456f951e0be45e84195832a15ba621cc830ba2145261cc5d10ad5307e345877a97870cac5e14be78cf2156c5ff83950bd12f4663a90d718a51a361fe82208abb1534343868d17a215725f1d0bb061d25fe4bf8e3897bf014c5424b89884a107c2168f9a928b19b4360485980fe0a74065485781ce14e44a2485380c20174007801d059a07e410f48518d861b6a3b9c5b90ee51e7e3cf83e4906b0bdc40583e50c82144c3fc44a5894a20c617b87d70fa6144c1f2482385f63b923ffc39b1f051e7e17b85130a2220c22b3c2fb05f23902252c6410fad0bde42c82f707ca1434031806100be017400d800f094a159c41a8641108a2e242648823099611ac3188139027a330c24081250dea405c27a868703c621442ba8ac910a5129617b806300c2017c02e8cdb1c760e9c2528e428acf0bdc1f2806300c20174253813d1a290bde17e879f018602c4031805f00ba0bdc2bf8467094a39cc67283ad02860edc7338ded079239d2252c79f0afe030c058846710a6007c0078c05070a0df4422883485ef0f943cf80c30182018c030805f00ba089411181e310a218dc17b87ff09ea0b34320885310ae177441a854b18a6159c252908497a33bcc0f1822904ed2f362dd82c70c092f0e15583428d6716dc3594bb18dd616e432981909757196c62a4b6b850e2f7a5a0c64116811cee048873a96cf03e409944118c6e413a207c4110cba103a5b1c285176a19d45e84b59821a1cf25a1c051204604825a0c4e509e12ce60f6901689f3054427c4b2f85ca0bba593c0eb21ed2c860f185628d3b07b4224417588de0434240869d02e92c7e28886668bb702d405b85da95d701ec040841494d32eec6ab8a691af92b8e0af84c295bf3e947c983a71af5036e06d809695bb065c4c94ad3896e23a255fc0b10186118a552c47906c52a4e4ed8c1513e90ae613d827d05720932197c17907e10c8e2e98a930c0d09861158260839b0cbc19181cc9547402c54fc52709912a7603e807f06412a665e68f151b8e097475b4a8581022a1254aca951e32375412c8ec2952b2a54128825d1b992a566de82551d752a4e14a829b0ad52a4614a8244951b153c2e58bb0951702cc7594323910a) (ReplayFast.packedGroup 6 0x5346cf414f8766364a0a6c1d1008a329c06b80bb00c2002c1d98d9300a600b41a8815c81e3035c14e8d8d054a368407780f11b2a25bc6cb858d029a083c61e414d9b1a1b5c0a68d8881e303c40a78fc11b2d053e06b829d1b1a0a946d080ef0dae0aac2c6814f041e36b20a7c0d7053a36341528da1019203bc36b8c3d1b122e142f081a681e301140ee8ca681af018415880f11b3242fc6cb814f01ae36520a7c0f11b32018415884310196009442540d781e2366403080ef05620f0c0a78d9d086621640658d8d0046035c6d0858d038a10cc0228ca70a72119a0e2c02301ae367c6c686d70bc217ec006855f1b12083c3d4414f81e236640778045194e002c15883a7074a035c6cd8da1038a0a1c1a5842300f21b5c0228ca700aa002c15890f321d2076c0a7838683b70a1c36b8079008a329c02a869100d608d435d82870a8a0ad42f085c308c20f9c1e741c58326129a078c0f103b503be0e28d991b1e03c407741c59b1e03bc1478d9f008a329c300843103fd03be1478d9f1b2a03bc0e28601034d073e23281cf1fbd07761cd8d92834f011465383a503ba119a077cd9501de0a3c6cf8045194e03240d383d10f8210da1e8c28f0192030c05e82b1068236441e88da11d6236642298ea6834f032406180bd1b3e011465382b10432084c6c48d8b07a236843f886ad0db20e846cc8453085e36746cb86dd1746069c6c243d1808a12cc65340ef851e011465380ef1b160f446ca856d1b4212ce06b8437874236621e8c28f1b3e03c46cc8601086238b42338bf10b0103c60228ca7076e366c759800b056203c207bc0630196009480540ef851e367c10980ef01ee3662077c28f1b3e084c15882970f9a03bc0edceb11b2903be14b8045194e076c077428f808a329c147815d008a3b0c653428f8046011465382b101920e9c6ca82ff051d0d2600582b10261076e750821303b642f21a3c3a507620d1a06bcd9f0bea10d406b85dc85db10d42ee41ff88ce05240eec5451b35073e232850108cd072e2738580834f002c15882ec82bb0e9c6ca41018b4e38ca077c4311b31002e00585d8815b0bf46c5400b9d6602b40058da101af0a946c582a71d9d002e056800b1b1e0a5c6c582991d9d002e005815d1b29002e0808d87015a002c6c582a31b2203bc03a8045194e01542158b6b0cc236647e38d9c80171b5c06b8d9d085a03bc02c81011b0e01d40ee90f321d22ed44a882b102ba36542b681ff00160e1c25080f482bb02b406481ce81af00a40ae84210856366406b8d9482bb016436b80ef015a04046c3807503ba00a45da89511d9e032414f8d8d039607fc3a28d9481df02b406481011b0e00a40c78d9d008a329c3a28d95074a366c25a81a681af12f42d540ad815a035c0e78d9481af008400d82b1015a032c06aceb1170d02b62598d8b01aa03bc6c6841900b204046c3807503ba02b46ca843d086e10fc6ce8d971b42063c279858d0d2201ac1a440ad815a3664009815c815b03540778d8d083202dc5ca8d910966362c0808d8703ba008421880ad086636546d08d9d0ada063c37340d5972a364415880d71b32011465380d51b1e0d048098d0b1b3503be0808d8701de063c6ce843d0866071675b8d9481df004c0778437085e36546cc815d816e173a077c1011b0e01d40ee84190966362c02c81c521521a440358857016e03bc00980271b2e0f44126830302ba367421e84331b2a36642e7c3a116d90f466cb8da1083201d40ee80590d2201ac5da86550b160d242798d9d087a10cc6ca8d990ada0d2c2e7844d079d0d2620c802900260f4c1e8834907ce0dec6c94857883203bc013843f088210ec6ca8d9d1b2e13cc0ae834b10ad2e562598eca90af0f4c181885683bb009c13f820903b912ce0138208851f0ee46cc41dd9b160a3c6c882831b1e00840ee801b174107766c582911b4210fc6ca801b1d6e0a446d082b1086a12ca0edcebb172e2e540ed81dd0962366c0158015201602dc1db8ca7042a425a75dc02b071d3a861dc8d9e9a1701140a48ca681af035c2ec4b7385560882535c1df04990ac602282b08ebb031c05984668daf03542ecc045194d0d1e6c98fcd1b290ac61588ca6860f36140228eba85630664759422d81d208b2149c3a11b290a2e1d68d92850b0a9421f85d8808b0ffc6c980450dae3652022c75d008a0a4c6c7404581c601146cf80230eba0d1c5b98da107fe1794145828518550a2e6cf8d9308623b22142c75d041a36245358d91050a0664071805d10b2363406782510392361c158830705152dce1528ea0868f36143ae8a6b068e364236bc0450732367a022c6d71b2a342c0228d908daf038c5b98d8b042a1b5c00b90969da7005c7f24347868e05046cd4ecf85f23642022c0451d970be46c54d0b8eba29ae0718a6b212e08546cf8ecb1a163652535c04714d608547678d9e94d700545354ecf9b263b2c1cc8d949d970174071819b00460a8c06584311b320ffc1d58d929d930eac6cc4ec38766402c1a88d92868f0d1c75dc13d194d0d1e07183471fca367400b86610fda368275cc01719352dce0fe875d81c6362c17e875d1b092db67f28ca6894f04bc6c2414f8942129c0a748578b16093236bcb6d201514e61d083a51b3214e46cd44b385060a246c790eb1b19128e3958b72868f0ffc6c9853b0966)) (q (ReplayFast.packedGroup 6 0x1e0a4a8cf891e5616347be494985fa398a49cc99713422f444ce40ed81da119a48ac63108ea11dc0be86f086df0dbc34a8bea921300a464948dd882630842064851899e409442883bc914715e42a58c4089c700446fb442580ea13cc21284e2912f3f1c44b409d87d6027244ec4731471027620d809c912f11cc7e78a389107228408689e490b3449c0378ccb082d215e22e860a90ab084c6308274905f189430e862b0c6229aa3b9c63d0ee513e607584f88c1f185430746c98aee1b22413c39f19310abe06882ae8dcf16cc621443389fe1b9a1e8c61907a10dd6280837484d3193c219412784d2049a056c0ed0159073684881cc8e1716e438547f18c9e32823f1c2c71921108e0bf8422885f05e421747cd80e636ca3e0c4731d011d8e62f80070c9e4062215c5b3130d0ae62dd82b8855b10ac156471180261c42191c5b306451d2e2dc8c848e330d441ad849c8b4f013c82545598432160a1d2c2a10b4e15620e8c1d11bd60e941ce83971aa907460e8871907620ea46b047199eea0edc6a841d183a23dda313c4ff09ce151a1e8c6210c5e189c1e8413f854604fa29bc9b11f510f361e685368dbb16ec01a460f8c1e0292034c069137d183e2de87e2879b24e438c406980d2281430789ef09a60f32307c74b143616bc4f08069140a1b7450c8451182601a450287b314190f3636e8a190c1e01a450283cd13f51b76506874b143623744c1864113de18dc36e806908022812389c44b0e991b7603486dd18c627ec3b189ef09ae01a45028c8f0ec627bc0348a0506561c4c7d891328ec7286c320898311b91d36620836b1db51d2e03484df140913162e383f480d301a450d84c50a1a2fc481d89ef0996139c4f08a0d105e284a034ca1b0c8227bc262850d00d22864509857b070a1b24506473d8c721cf2373c4e7093113963a58c7e898b286c26284e509ce27840348a19141a0db40c28a128d1318e45ac44c580d226fc0da889d098a13fc4f08123021a137437344c5937e286c0da889d035e13144f08123021a2fc44f780f5025a13446f944c5937e06bc50d89fb098a27bc07a812d0a2e135c74444c5993a13143444681846a0dea0f2c1e50d01131623984c489cb111427289e109fe151c2738a1a8e0716f43e544e5888a01a450c84e50a8e140422689d08dcf286450985d50b8e386a272c6e713a21c0c4f784e514351c0e28084cb0c7211b4381889d021a12043798745129216f43a68a1a8e0706d44df46e780d2113450c44f9886a03ba0bbc4c5147101a60bb89bf143606d427c865d0dce1d8c4e88a0d06d6227450d89e102460ddc08684dd1c1201a4272846d13dd13e60da889d143618ec32887630cbe29144f08123021a13742a089d113c20da427c4177937e06d450d89ad02ee1b9e27386e682ef227450d876313a22784091810d06d2137424386ef0e0605dc4f784e509f30ddc7044177913a11b427c89fa80d31d8c4e8836900d2227450d863b104e05dc4a447a9a06612b23b8c6370af2152c7ff8c408ec7286c28085b9137e06d43a6c06906691d2e4d4855a8e8b0ca43b54069913a194403489ad02a227ea373c64d0afe23720e8c1d11f191b764a48325065226b4052889c8db3385423285468daf19841fe831a8d971b2c5aa85cb16ad1b2e2e285c716a51b262a58ca5183e2ffa1fac3f50bd106162e381848d5b137c26e84d715a91a6e2828496898b389c2a340f9898a03e425f41fd83fa2dca341c21f0cc30a8c10446558d96405a325c4e70c9913de2e384f689f3145c27c46158b6a1f8a2f9c157006117961b6836b156113de3a68668896b17cc32f430f896a36d209dc7770d8a04ec27b830e8bb3220c19288a28b9f0ca4193895a84bb10e412e459380c6272225ecd5507d6354a253cc091cd100ee25384bd121100be01780390076341a013c015004e048229cc0b51bc112f61b48914896701443ac44a786da2452229c89b021a277a21bc0dd01310c1607f8304861b164c364830c886716dc19a442f81f6321a211c0dd009202521fbc2e502650f46474838e879b144478243878b6616dc16b434d98620d345a743758c2a187c7ef434d9862192a1a5c02b048a092c1508c268693009c00981f4868f113c2f443078a0a225a158c5b91f690a763b88b228527193c4c2428f8b760b1c305428b8ba61d8a143c37518310a062de827c84bb0d4c63b42358052005c08f40d581aa375c6df82511b9d07fe0ff8df1028633a20ffc139027a33420eecb030a262c6a0edcd7b1afe19846a441d19bd60eb46b141c580e60a0412a90dc834f16ec2de8464830b15dc2a5874a82bb16cc6ea851482b308ac16f832d064a0c320a7c365164105362db82410ad1051e2de885481fb405c17980fd0092061404a8505024103c654381410292051a077c2a7214d000e20f80d307d613cc0ac869b215201ac34183cd0006022206bc4f30699035606a8f1b04b23b1206ac25d04aa3af2056c29b0bf20b5a022c5d50bba10ec2b4400b860e0d240058d950972366c0228ca7076e36641a4800b1b2a12e46cd8045068e329a005c0d500150036474900a8017002c15884a7015a0114653800d1b320a4c0068d9901ae03240228ca70a4a0a2a006c0d7053a36341528da101de1b5c0228ca701e2367c2f2814d1b1200342c5858d1b2e0fdc0a7414d81e2) (q (ReplayFast.packedGroup 6 0x1bc405880bf00be01743d680f1023606ec27f87a70c9a40ec3118a3906ca15d40f1801f001e2edc1bd884f0c4e3a543d185590a1a0d0c195867b0ac604b442f88608f5b1e7c378849d017e02c427387ad170a219a3d6c6f1093a139c3cf8c4f017e02c43d6811b0a0e1fdc17787a70e4a2ddc0c347ad817e02c40dd479f8de212840b3849d0036003c41887b72076188c0da811f18651bc637884a10f051bc63788825093a40ec5b585450f2b1e6c09c8b1a8de31bc43128b6b05dd1bc6250805f00ba006c0078831024a1bc43c080f10a8a2db23c6c39b1de91e0e3cf849c8e0f1c1c265883f09391c1e2658167093a006c007864d207618940da870705de048427f8783003a160a3c1cc4f02ce1c1c24e84cb003606d4007903b0c4a0bbc09084ff0f4e19343118a3906ca15d449181e3003e38a410c837b176e0d0c63d86270656143433387770ef21c8435f878d1722218442e883900b7153c02d470782ce132c0da882c8a871e0c6958e2e893b150c0b387d70e0e046c24e47078e0e150c0b3805f00ba03c4396c1b509d91c1e3eb854302ce1c1c24ec1b5093a059c3d682cd0186018c02e80ed16a91c1e2a1849d02ce1eb416680c3069e046c076881a8a87150c00d800f0fae1eb40b3872d024212741668c4f017e02c4031805d0376138427f889d0f4e2edc383472d8162017c02e82ef01e205ac5a745438fae12740b387ad059a017c2a182f3043221c44218863025a20041a088351cc5150e00d800f0242059c24e8c4f00c6018402f8843025a2e1c26b84ff0f4e0d042a1872d05f238fc5908e3a8e5b150c02f87951642397a2a1c06100be01743968cda893b12740b38543106e06d43fc84ee906f12742a180bf016215140dd45438f5a20dc2a1849d02ce313c06180b1036a20c42338abf1d321e5c42948378a8620b602f805d0036003c08f80f08f93017c02e80f08a8712743e487ad189e18fc70285430e6216023e4c49d0f921fe66278837088e2afa3e4c2f70f5a38142ba849d088a218c41684d90f56304a3e2c5b50a021e9a3c6c7c5105621a224ec16700c201745ac8b9509fe1f243d681b5044a087c3c6857503c61f5c3fc886705de218c2e78631093a0d9480047c98f5a059c5ca81b50f1a003c00d811f0ff21f24194805d00c2087c431863703c608942ba886b1ffe2b2258dc06300be0174602878f163639ca5cbc7f703752e565ca8b5910370bdc627805f00ba07fc228844b10e21dcc40d4b9596b202fc0588b850fad2e1e05f80b110622e1608d81ba96d7059c00d800f17092d665b581670036003c5ac8b85836a04825b5cb6b00be01745b9c4ef01e12dae031805d16d620940e84b6b82ce06d45b5878116db20943cd4b6b80c6017c17786310c4a1f942754b5980c601745aac82509de07423cdc06300ba1e6c7068e0707363342396c2f90e591bc60da816683ef046c378863109310076627800f003a07dc58181f4969f018c02f8bfc92930a4c05248738b721e9a0fbc00f003a07da40ec46f0d111e8625289830f211e66627863b17e221cc158879d09ae1e6440e805f003e003c1bd87a106d639b440e89488a3708ac28d47f982ce018402e82bf0ff12c8602f839b0742050c4a48493176e37c258dc3ad19c9217e031805f10ba217c1c285c31cf52526031805f00ba15143c744e586da152c272487382ce02c403082cd0afe19f2404c6311865201e08d8e4c893f046c24f48018aee21aa140c09105011fe60f6821e8fef046c5378e4c8feb04f473a47db8a9611b41b68e9a8f2b018c030805f0f291f3e2a583850ab629345ff47b789ce211441847959046396a396c06100be017468882fd19c1059e3e78795017e02c402f805d10021f6c0b381b902361fdc41284dd06da39b409e8d5682cf007c43987db007a132c3fa87f9101220042be81ed0f6e02fc0589013037242b4396811b081e105c3fb83c30b6a201c0b3894919291f6e43987f50ff22024400857d03c6313c05f80b110ce1f6c0dc886f0b6a201c19685ec90e71fe406080b100c2017410f82d7130e1fe405880c105ae1fd42de88728feb20043fc8809018602c4031805f00ba007c00787f508ca0dec1b5844d17e61e3a439cc4f088e21ca581c5bb0f4d252611587da906b018402f880b85f60be4721480392923bb23fcc0c1017e018c030805f101620d45f887f9067a200c1c288231cb60be471d4835901620d427a857f0f292b562e185e89583152c2bb855a904f24b42bc89328fff209c6bb87ff1f212ac6029806c955b1b2c7b94a878a2a15a41508dee94370a7c4174a1981920cfa509c575051e380a413cbcb104e359a24fc507093d28367b98f670b1a3c8a3e1c12f0f8527d65a6857d16ad256e4f3895b13e910862108b6a8d5303645c242618d520982502c085001510b6210842d084e3e624fdc399176527be7c28f95072a3e7a106c20d222101e603980791b6d278631b863915e501de03b807300f2372a253cc09094e36ac1f78e7c8dbf399472d8e470dbe3972359c41d0842106c7c5419d833a151a0a6c14d08761aca4e8c1e317a1272619388a08aa7250c6c0423f8b6e154c11f856a937f04f409c8cc8935b37a40a18ce08d0b0904342498783da0bca38dcca3167d0c5e03a871a820f068418b8106930b2ab41b68ac092b7145c4f4478385fa) (ReplayFast.packedGroup 6 0xb0e0f682978b760b0c0844277852e0822084c27704fa0ff464b4103826603d40818108914b16ec0f682c304fa18f427f8e010aaa0cdc00388eb211522262a5893a8f8b18c45aa479b8ca21e6a08cc5090231185632787c483ef141c0fb407990ca185203ac07500f10c5618a8a1a838b03440e24163854e058a252c8fb0949000e0c78002910b22146e8486180a21da23dacb67165e04ca376c6ed06520c9445246ed92b20c9c444431190ce0b8422486cf0f6a266215bc987023a1a7415f83110dda0adc6308860807f046c01f470392be0c94510425382361c0c129496992d20c945164b0186d2392c60a8b00914f287c19388a696b316f40478e9291630dac557482f8092010c42a821e856f0afc4c381ed0a7a0474376885501ba0252060c0c105020adc126431183da0c4463086ed967207b410f91271fca1bb405a882e90c307b443086ec829f053c3fb425da032097426444b385c218fc3ac84b303de22c25aac2e3101a0a1c2354a8f8b8a1d243bb8a8f0bd511de318847710f311d4031486390c621e419488b8969f0afc1134b2787a60c6a16dc0a510e1056657d897902b22902136c26d05b52c860998b6708ee30ca58dc89b0652251a27cc5bb09f21f8a583cd0304492afe0d5826083bb07742888b068b4f112417085a6950b0b34537c227044a175c15183428343041c0d0812982520bba513c325144d295e4b981ef03d20072517c02908f212fa515ca2905e2045c18280f8945318c417284be92e7405c179811708d50076235801d05dd25ae80b82ef12cf0d246dc4965818a091c4b246c785c61b1a4b2c3330cdd258600b80928d1b35d40f682c30d19253627c82769293037413c4921885e1b3a48ac5bd088d23ae5818d75237e001a28fc51f02ed22766068b651aa20eac6b0487f88d62034177487192d60c94517486b8246002a434cc1513f91ed606283330f6904ee49388eb10fe04ec4904863864e0c9443a4861a24e089a42fc3691589217640f8a5690af02dc16b4853853608923b6c76d0241213e4a38325065226ac052889a89f336c413c4023804615d4147cbcd051e13e4631484588be1164065484392ca0c94514484192ce0c94515483fa0c62d1241dc9a90ac117662ec83270652253241cc02b002e07d241bc2a50cf920d623984c890630f2c1d58382905b02cc05b8526905302840e6480d823a203240bc5b91b891f063e08816904b395424c481b8cba181240bc37b1139203608a802c8d1311b43444801887e03ba3fcc2e1202e07bc36788670faf03ec090413b864e0cb458f851102a204ea3e9c19b20d206ea3e4c5b910ad05de23984ff02ed1ef6270889c82ef2f4c27081768f6f16e443747ad8a021f9a3d1c49105dd077e0ef824a8f3f18dc5d7479b8dba1e6a3cec05302cd1e6e31e85071291169e2d386ce8f330b2c15d80ca8f2b04f409c8cd68f23066407a43ed816214621f4c4a7027a006e00d83ed07d20fbc65c47838346264a3c0cadd030d1d966be813d1d151ca61ea80ec8e3b088c3b282208e0f033c64f4703823629ba378c581044d1b1e01382f08b4f05944cc83491161037e06f8098801f003c2d34615801e245227cc00f09f117ce00785f2860b003c182428b801e0a2a309c00f217d128e00784a28ab3003c5ef40ef801e03ba25ec00f1c8912ae0078b26894b003c640449d801e2a12240c00f095511ae007896082fb003c0be43e5801e1ef21e9c00f18e10f260078b9e85ef003c5d0421d801e087213dc00f0e3908de007823684c3003c81740cb801e032a016c00f0059059e0078fae82331c0c30a811882af18fc14941258b7a0cd208fc50918f503860a887fb0d8e36f205fc0bf178d030e19584fc818316f4048827a817f098439440b1801e055a031c00f0c250186746834680bf01ac1e9405d832e05e40dc401f83a638e200ec00f022e25ca00dc4bd1969003e24e801d00be003c179865509ce2daa007c05f003e003c00d816700ba06d408f87c880bb127400e806100ba19141118790803f127481d800f00be127400d84e7024a059c00f81b50a8a1e041be879a80bf127402f801d202e0f942868b4f0caa0bcc05f80b107922e5c274405f893a129427a849d018602c400f801b001e1e442bf846710622114092837d0f2900760f18167093a156400e8bf10f32210441d86271071007637885590e0e1274031805f05ee0f94286879f0aea1e743c1864109922d3c23582ef02160074060880d1052120438381e30dea1b0c34387150ac63b6440b40c18de2006c2ac879d001e12741f2850d104a1e0c5a782ef02421e8c31d8c4f018602fc00f850918f631dc070840e803b007400d85590de21e740078167093a0f94286879f0f062d3c17781210c76030405f858304320d0c3d6860f067d1eb6378849d003615643ce800f07ca14344128783169e0bbc090801d0f462c6c40680c30182018c030805d0bba04f46ae8d130ada354200ec01b0ab21bc43ce800f093a0f942868783169e0bbc09086411306060400e47a3893a313c06180b108ce28cc55f479d8f3e0bdc24e80bf0162017c02e88450ff21e740dd857f023621043d0c45103fd1e7e24e80bf016231bc27a8625170a0bba378c5590fa612745f88845001e006c0928825018602c43d084670f29189e2bb8c6c8ab3313c0b3879f093a)))) (q (q (ReplayFast.packedGroup 6 0x152667882fb0a92163471a46898d120bf417c8e5e8d132c5477445679a363bfc1d08f08806f00dc1088bde87e72bf41b48ace806f00dc2b383f30d1213ac64b46898ace31c4344864d09ea189480b82ef03de2f42344c03707e6159c2748c988acf159c2c046278f1a304a2b3cc710c4e1a2480b82e30d06084c4178655006e112437687b505e6042c2ba83410a761cf456c8ae10a2e159a39ec3f3115e1cf4586847116451a263138037089213a432a8b09169a22d458b8afd14c60db423683271269189e63881e303da08641a1832b18e21fe401b83f30dda22cc58888ad14b61a2431348b391662bec53080e1165931c601b83f318e2325464cc64d192f27d43ab4c958b1231c42c1864c98e313ac6388c8fa02e18943c44c8788922db463b8c6098e313ac6388583190b13d4640c62512d531c60f884eb09d2160c27a862506ea31b61778377024200a45e54c67871e1ffa630c3e91215165e2cb837c98bf105c3754c4f841641941a14c4d8c4a18bc021876c98873e146be8a69075a38b47cf4c4186a21b32568c029002e0482513cd7d1f0a0eb456a8f9e8eaf1ed43b245ab816a16aa233cb6d0eba41a423345ab818a06ea094c2fd1d1500de01b8a2702520bcc3b484eb05d21ed4021834d0ec904a610880370f6a0ba42758a2701e2042c027812100520df43b28e0303da1fe48568a69080e16ac094426384c61d5a1bcc43101d904a61f4840f15662b440948378944f00dc2c045cfa19e0bca074c0e90376031416a43799566173c4554037806e2e5c620864d09ea189480b82ef009e31bc0908029071e151451383790ffd310601b85829863342468683951a0d304e6098d18984300ec09e878e9827344c1ca8d14981b34fc2c68d2281ff00ec07f4c0989d206dc2a08093039a197a3c6c78d075a0e84778478d8f1a3bf2602ccb519760e5465b4bff9a5e35fc2c68d6a97fb16545fbc39103a12fce6878d1697d70894330834297bf0bcc0218768971b35cc0a08ce8806f2e340db80370c9a13d4312901705de07bc37b8bd1824200a41be8bcb871e22762a287ff913a1ffa01bc82f0ff200dc32a903b0f6a08640f7820f04362a2431285d506860bbc5b68121072200a41be8c77179605245e7c13d17ee39d25e5c0ff11da33ac1cb8ce491db050417e8d1a806f2e342a2803681ff349c6ae858d1aa500de5c681b7006e1b945c68037004e23b432281b701fe005c027838f0f6a1a0c1098bb38682208e4118b83827a1af43c7482397062ecc1ca882319c92ece3c782fb1a81035e6b08d6919fa035c6744b839a320be46a346bd875a0e6c73946838d060d0a07fc82f0c7e024c090876905ca03fc81682190c660e360e68342806f23b45c6882f0ff206dc31f82ef05e618ac17287b50efe08640f7821b151205f404981af0a8214ec0b4865f0f9a16fc1f3840f080e0f541c6827f176a07fc00582af01a61af433a841d21de00dc66648ed971a15145c68bb706fa00a409082f3043214ec3da8377105e1fe41a9816906960d140db809307ce3074358816e855f0abc005416f976a002c0ff80d3055e1af447690ef006e333c20d8b82806f04e401b816f19b12e0e6678cd517063302157cbb3027233741578cde978f050c09e8dc0976f014402982f2976b050c09e8dc103fd2ece66282af198d002e654813900152e362748c6f0caa20bc5c6441d872a10743c787eb1ab12e363fc8b3184322c963e9834294ab35e46b4858d1a5926462bd857d15da264440f8a54963335bc698858d1b0517be22885ee92372eec5c6443d89ae246a1b3c5470d9a10f41b34933923624cc0968e789267246c1c28932960b16fc626840e8aa735bc2a98d0109e62c121e5c3cb07060e541e24b0f963215f4587851716492c6658c851716612e9e37b8fe5023a0bca1fac5c507e92e8e2498a2d86e628b2585c4df09ae2c2a5d0c461174e2e7e28284770d3612641b9811500c71f140314b97a182444417946cf88c20742338c58305de0adc10c83430fa6066c4cc86ce8403082c10090170ce20bca5cad00f07210c4615b8310924b18bc1b1490fa1ce266a1e3c90f078e24923a6c44d0e992e460868b84970f28fc1158976970b0db434a87c68b9f173c39e412988da2c3c2be836d02522a3a5bbc22b12f52db60648bce8bdf3abc2f74a3d92ea2b9428d8a3c96d7405c177804f1fc12cee433844905c2266459d85a696cb0c9c07046278c4e2c32588caf50c4e2bba52dcb1114b60c9c3444b0996ca13642678b0896cb319c5734a199432119a5aac36d1d7e31fa59dc26b064100f6028803d0052048256ad00f0b29218643082f2890b41547d88bf9167612145284aaf8c72185c343836d0ab6183449a482f857e261c34e81ed105e1da2457c36d0c721fe43768617126a1a1c306855a915b22b431388ae8e1711343854a278b0613d4312837512d521462bb854b06dd1c2e1b4838510a106762808dd308ba1c2c0ce90b882c311740b08dd2890b0cb463a41298e421b0c2ad860d0909021e043812892c32584207494f85ba253a173c54d1d3508f6173823d064230b44cc4963944e258a516c7c505dd28860528a3c829f053c29e4a1f88d6405a50dc4ef097d257e31284ef1451216e42d849d028d257629e811b15621fda4accaf511462aba49dc45115a923ae4ae8325143d) (ReplayFast.packedGroup 6 0xf44590876487a30d0c0cd801f0a8a0f446af813111c90f462c183d111db101c3ff48e58d62160c325882712650f461a1819b003e13fc53883d11472059c59d830887a32d9c2c1864b104e151463087ff173a0f42411c1f103d6007c15b80eb0b06208c040840710fe0d4c45a859f0b7a232a075c2c70b76318c0cd81bb01d6254c303482383e207ac00f82b70b06208c47288b50d621b3423085bd0ead239600f82b70b3e0d0c0cd8b3b0fa522d632688270dd9167e27690670b3d208e00f82b70b0607c40f5826f0142167c32688270dda1ac43ab87a388c21b323abc50506e62eb443f46ed9616310a2cfc4ed09ea0cd4262c6250f45107624a8373175a20321e8cb1912a20eb409e8e8681f72c2c51340379a3a0eb477c401f8c7e00dc327801f01f6405c62682f281f7084400f40d7890216b40778518803f18fc07d801f0eae00dc2d9887d03da378c0f78c0903d2035c327819b086e181c5ce81d0803f1d5c07d801f0d8e1a0a00fc0fb006e07bc0f481ed01ae007a18bc2fd19d50ab668d814119b50a860a4813d1c7d035e1bb837d06a616d461380290aa215a41508822803f00dc07d875703de07b400f84c501ae074200fc407071e2e741e880290a32048400f834281af03ec0f48757006e193c31f84eb17d60d0c32280d70e7a0e3c17088e881af18fc3ab84eb01f607b40f78343181200dc2748615013607a45f586450a76066c32786610efe06dc3da858b00ae189c45a827f053e0a9c198808717061f3460288af0dda034406b859f0eda0abc0ff86bb0cea107c18b87eb083a389206bcb83115e189c1f4800501ae0ab41ca82fd19c90ab63c78d5119ee3574693818b055922d6327863f11ca167c45a48e58c9e18fc06584430b3222d63b6881b90ce0cfa262ce2d15aa151426282e90b0229a2262c0fb15aa1d5c1a1832b0a8a38b422287b50c9a15d440d84d709ba2b6c2628ad6904709140908866903729a41078bcf11da33aa3abc0fb0f6a00dc16682bf05761d5c3638861202e1124179862f15221da400b88b30412088c2c0865509d2151440d88229167101c64d85188eaf03ec1668219116613ac174834d0ead22ce07d821903de00dc27a864d18de189430a8c6c90372a445b6827317151fd61bb849d06150fb623284350c2602f41f647e3973a14623b0c3a10fe917e62fc8d1907623bd22fcc3b70752344a07fc2fd1e1d03ee5cb876101f6320c17484eb10c20bcc3b48a69002e0e3a07dc761006e18fc07f829301f617e440d83430ba642522fcc76101f603fc14780370b662e6c64287e309d62e742fc86cc8fc715ac317896a8ec300dc07f87610fc621f62d9864f0c7e405c22483430c5e21f23b0c0ff006e16cc327863f0ec2219c177862f0fc60d0c43ec19b086e0c8c19f47e381fe00dc2d982c7116622d42c2476181fe00dc2d9864f0c7e013c090802100521f8c1a1819b086e181c3b0828b036e13a453147e3858e259a07fc87d01fe1f8a43ec58901ff03fc64742439842006c472890510fa2d9448040fb806e0b84433804f024203ec1218320808b01142b548cb88c21ffa457cd59182e359207fc58301fe1f8e17484eb1c061d5a0adc56b0abe020405840ff806e193427a862505de013c27481210a8209a41a4403782b6173c0ad86c7006e03fc33bc2cd0d0503fe0ad844901fe00dc0ad8c830cee0ba427588cb02b603fc64182e909d621844574677806e056c36380ff0cee1f8c7198bcc9197182c2dc837700761e3233bc15b01fe320c01b82cf05d213ac33b86cd0d621b34203878d007616e420786031d72024a3c6cf851efe0ee46ab467787c218fc3ba878d115d03fe0ad844902b603fc32a82e90cee1b1c12587b505e642b44c28a95119526161a082010d1103fe33b815b0d8e092c01b84e9035e15143da88b305e62eac2dc85f10bfa1da41a180170e7a0f8c1798769002e21846438c2101fd0146028876c921701441be467782b600dc1efc7e318c60c5480b415b84220f7c33b803702b6378c16687f9044a0a8c84a415b87be19dc485898514c219744b582e303ea005c0ad86cc94c326141ef8677121600dc301896b05c607d400b8c9b0d9926161ef8677121619341748037130a16e41bb88ae930b0f7c33b890b0c9a0ba41f0863f0f4e10dc7e98a8b08060ba4457490b806e13ac27a8625150a25aa33bc3df051e00da0adc15b0cee403a399c37703a10f7e1ef80370e66242c17483e1130a18fc3da83430336296c53081ef150616e40788377024200a41c781d0950700dc3da8ddb173a03c4090802914c70df40e84a6187be1ccc3da896b05d603c252dc5fb086d242e71488b48e6707b42c280370b7607c41ef89850c7e40ec1a1861f0c4a066c177812100520e3c1be81d1086f3f4c39943df930a00dc27584e90afe15042a287b50686296c80f88b312d616e42f882e105c610dc1bb873d03ea2db400b83df07d20ddc61080ff1215296e31f85bb0f962a0c2e64985806e0b3416385fd0f6a22cc4b380f0916b320481d48b389d613a42a0896b0c560cd2457ce2d14d105c60b88f46851f2f5414748ad85fa33ba2b2cd1f1a3a34546908cdb17e615945b0482fa02e0b8c34142918522346a3c6c40306ed0a4677b83ad1e110a2614482911a651cf65b683908ddb34d469d8d371a7e32c41f7856d1309)) (q (ReplayFast.packedGroup 6 0xbcc8568705035e0d0c171824b0a5a17c45b6833f176209fc017801b18c100be05580a3014e1efc2168b89005e3b547d18f371f3a3d24128809c812b071c00f8077202e18c451c854504d60bcc85684e709fe025206cc093003e071c03b90170c6228e427384ff0c561e9c179811d04d60b8c224824b0f6a18fc2a280d9056212d42fe809b0ffe209c203839118c22db450682b305f2152206cc26b038e01dc00f90170c6228e42a284e70c560bcc27f85ff012b0adc0e38077003e405c3188a3909ce1622049c01f038e01dc80b863109fe18ac3d382f3023a1894224826b0126025406c8343035e07ca06cc2cd04261d8204ac63f04021fbc1a14093803e071c03b90170c62151451c4077803e071c135863f012a0fbc0b081ef03d2378c16681b708ee21fc04981cd05120fec112857f00ee30cc17586430e5501de04a81611bc60b340f7826b038e06dc04981cd003e13fc31f83ef07f608943988e010be21ed40f4887f05120d441a98029035e0c442f0852d092614ec433844302d2032c13f81ff0d66015c03b8bc7055e002c35d86c101a619b4357845501b20fac6b643fb9bc607a4330428982c2007c13583ef08ee071c51c84e70c860a2200dc01b027a0dc625388ab147625c455d822b02a2387a144c01f038e13fc53882eb04d602540b083ef08ee28e4166863f03d2378c0f781b7012607342a2866110fe1ed447481e78512189a0b0c26b012a007c0e381e704e2014c308806d215a05820f3c1c7003e079c51c8623207616144138367887a310a144c2fd03271e3c35e83fa82c316e40b040d9831e064c66c4037806e3c2a00dca5500362fcc144836701b20ad44a2845486cf303469c428587d22b3a0f3c01f038e139c13588390b0a2f2a04ac26b07de007c0e381e700a60a1427f836703d206dc5cf887f012a16fc1a987a7000e0d040e64367850a13fc30885830c96380c09a87a7080a0d9a142c4ff09260bbc1f7862b17460a120f3c01f038e13fc1358a71215a079c51c83ef08ee0dc21f7c8fb0a610dc651c84750c4640ec27f86290f4e0dc4627838f0f6a29c408e8e03185e0adc2df8c8d08ae17540aa8bbb115a15921b8c5890b7e1dfc5cf4311848e092c05a80c50192129215bce03026a1e9c2df88ed081d079e0f3801f038e13fc538826b215a0adc27f87ff080e103c2df87a7106204d215bc545038d079e00f81cb038f09ac00f82b7202e1124179862b05c614c408e887f03ce1dcc0e3849306a212543d383110ace1b32188c5fd1649071e15b90170c56007c0f3877304d61124171824b0c6218fc0e38655092e2c2c32e831114d210dc5ce860286230adc224826b202e0b8c12581e7038e195433b8584838f007c179811d202e18ac3b9809b05c61124298887f068a18bc31887b508fa18fc276849118aa320c19a8731040a17f41a1873d06c60f0c0e38b83195622f446289a7118d079e00f82b7202e0b8c179811d04d61124298887f0c56079c24a8373050b16fc3d341e784d60adc80b82e30892092c318801f03ce195434d8b0b08c20744203831106e2088c3c68285144e27d41d98bfe86e30adc0f386550b010c462c48e030f1a35f41d68f9e83cf007c15b901705c60bcc08e826b089214c443f862f0c5618c43da863f09da1244641865f0622143c8568683042616fc20784071765071e3138b83186230140e3802f03ce1a8c33582fd0f1e33a41f783708a1f0adc28743fb98063392188c4610b2a0fec2188362856f007c18882b709da2c2c1f087730bf607bc0f48de3201e066c37e81bb015e21fc37683510d9a17ec1078311003e07a40f78de3033606ec057887f0dda0d440148131056e13b458583e10ee6403c37e83de8ddb007c18882b709da2c2c1f08773201e1bf45fb45fb8622007c15b84ed16160f843b9826b0c2217ec15b867189da22d22fdc2b70b090c1e2fd8436856f0c4415b857f15090ade188826b003e0adc81d861f0c4a20e418382ef071e04741bd895703a218fc21bca8b086d0ade188826b003e0adc27a861f0c4a0c1c17784931072319c2b3d00f0df90ade1358839071e0c441358567003e09c4322863f07960adc00a8ffd091601b215bc83904e20f2c18383e303ea012c3da8b830036403c7f682b68acf007c30083430b56403c37e907d060d0c4600f83110ace2c2c3388ba1069a16043768d7d0d622df2338c3110ace09ac2c388b50d62161c585882706921b343ae81310ec9159e188801f0c9a40ec3128670862309ac00f863f09da159c0f781e90622086427a86230c3e1894310877f05de21fc248865f0b7e124c391876191da2c12391ce2d07f60d8a188c343003e0c443e9430991f60c222b3c01f09da09ac80785950b0609c427a862505de04740fa802b18cd0f7e2b383d1862e0c563b0813d1d050ade1e888ae84e3014c249806c84d7007c31f82b704d6405c17983df0f6a18ac17182050e4629143d685831906209c21e83150eca124c1388267068217542a287ff080e31844a88a0d16320eb417c8f0c8e47405c17182f3023a1124184887f0a1e19542c388b50d620dcc3d1450f991e13b218ac34308460c5413a43d1920e240c287890484d7007c15b882304d616ec700828f0c3e31142c2426b803e208c27f81f103d60adc31f85830c96209c09a8a450f5a1c8c135826f087a) (q (ReplayFast.packedGroup 6 0xf7a02cc0932076193432a805f0b06086431282ef000a05fc0bc820f036a046c35687b5038e11840e88407173a01d4148805902c204f40688b8c82c33a0c5c08cea812707dc0b7800503e609ac0da8b0b0f6a014c1be83510126017c3b2852102c109ae432811b145907de0b78bb7000a07dc04982e907c207cc1be83510d9a101443741f382de071c00241cb84ee089a0e3c16706ee138c204811b03ee1e7424c419388c2062e1ea859482df00140da8005093e0ba404980ab00be001424f82e9012629a406cc4310b2902ae3c680ab07560eb46be40ab9ae60ecc7cf40938b02017e055800500be0364098816710ca046c049853d17460bbc2bf86110c563aaa02fc0ab000a017c81d861f0c4a28cc177811b06ed017e055800502de062c08d81f700be12620c5c0ab05d20ddc1f0887282df02ac00281678a0e14241bb40ab815600143fb8131836a13a206cc72d000902ae06c828f015604c47168167059a2e74304416790720e3a098c0d9000a19343fb82e914d102ae055800501b219343fb82e907c21e9c2dc8a691c5a1e34436803a81b3036405580050fee06d435683e10f4e17f41a1863f05262c0c052873c81b302ac00287f7036a1ab41f0863f0e620742055c0050a0e140c27480ab0f6a03c2055c1810009029e0c082f28137101c32987fe80bf18a423a80530ee60dea017c2e1189225944cc401f9d0e0eb4738401b9a860e546a34005803e00140718ba6800b007c31f801b0c9e00bc00285b305261dcc1668de31c021b4443e819b201e1bf405781ef03d2182c6ed887f0afe2e7401484ed026203c424a81d0800b00bc00d801f000a026c0538bb700be1e4c80b844905e6089c3bf82e30b2611ac548849305760b2c1b980ab0d99017e0178005003e029c0f480d900be2faa0b0cb0f15be0e8c0a4814119c903ee3b28149028233ba06ccbb701020d4c43f405f805e07a40538bb700be006c327801f0c7e1dfc43f802901b20b8432184a281b300bc02f801f0036001405382bb05961ed43bf81e9176e21fc1a88373069a15440148b9b0a3205a405586cd09262d6c4c48bb50aa502ae6e383ec814f00bc00280a7202e089c11182e305760822053c005005e07a45f5802f03d207bc002801b003e0b2c0538081080e21fc1ed83d908ca1ffa053c02f03d207bc002809b00be006c327801f0c7e1dfc23b887f0aa20d8c0558a9105c2201204dc1ed169d017e002802f0036007c641864b09ea3a5404981ef03d211843118621101e21fc4768b9506c500162c080a7003e001417984930ca900160538bb7005e007c00d8e9506f60d146af84e3016211dc204849d0d62193c2c581ed041e086404d83430f6a001481d862505de125419a80d90a5a06dc06b841916da10bc190859d00ea017c005c05700162e34068816119d503460a08d3d19fe35fc0c5842080bf163c02b805f055a0c5c26b81411b9a37f46738ced1952063c14180d10849017e03a805700ca0a840a4813d1cae373473f8e890506063c279805f0d21036623080d901f60ab41e8814102c30e7467240fb876e0c5206ccb8d0017052418a40058336357c31f84e70926191423085ab201e219c6f781690a4600145da81ff00160fac0b740a78b0200bc00d801f1d2a029c80b844905e619543da862f05c6124427384610d0609a41098a9103ce02ae20387e2814f007c00d8e95005e193c0f681ef03d20fbc0b387b510fe15440538a39201e2ff2053c63f09ce1914230900f0c660e44175809583262ed409c852903fd00be00d864f003e18fc01782f3012a16cc1498e010922125432a85851169025600f802f05e61ed42c18c831c060254249843d0ec9025601785831906380c80b8631003e025451c80fa812b00bc04a84490036160c641901705c618bc27685450ffe028e2038b9d07222a0428c4095805e006c2c18c831c06193c00f863f0b6e29142cf80fa805f006c327801f0c7e00bc2d98293012a123424a848f10ce0bbc312862f05ca0b8c81d8559150e02762c2828e812b00bc00f801b0c9e16cc700863f0526025433884f5098a193204ac5850c7e007c00d864f005e1dcc2d98e01060e0a4c04a8839071e07442d9864f0ee618fc14986450912124443382ef0c5e0c8c5438def18720f7204ac2c718c616ac368819b01ba01de342833e805f006c00f858300ee00bc1f7809300a609c43088e03069220e461786150b6a02c42b488b316163f0404a402f803e160c03b809300a6006c327863f0b6e07ac0178a450b3e380c3ab82ef1616138c2308593012b2df46be409389ea1934312849305dd01de2c1801f0f6a006c03b8e0301260fbc1a488390ce213fc538811d185e02c4459889d06cd024e327863f0b6e29142cf8b0b0ec901de2c1801b003e192c27a864d1d2a1184312862105de04742488269185e20e445987fe805f007c249864f0c7e16dc0f58a451c061074585846106f635f41a88b7c8037007c13581c709fe01dc80b82f307de18ac171811d0f4e21fc00d83730b7e19dc03b82f3003e006c24986550f6a161421e88270ec9006e0e38077003e405c00d8093043e13fc31587a7044617f431881cb1471006e049801f038e01dc80b86311472139c27f862b0f4e09ac1f787b501b20d0c0db853b0a8a025400d860910021ffa00dc4490c7e405c31582b10bc2) (ReplayFast.packedGroup 6 0xad600282cd1bc60ab610e85b900aa30ec53d9004843b257c17740ed856e03b2047c937122e24ac49686cb19a5022e002895f202d017e007805f069a1604277893d16d61d9202fc95f0009003e01780050a0a21cc02f800f027625bc15a808b05de05c4603408b800a25bc28288730c7e0874282837310720e24156808b011e073a15ac50502760014179901702e21f141c48595055b103420785bd215904ee47d813b0a61003e02f802f0a0a21cc00284730c7e1dfc5cf8ba3096e302c08a82ad001e0bac47442ada02e0b8c2c08beb05760ad202fc05f061200bc282887300be161c56a82838d9a2e8c3ff413b8b7a2eb202fc02f0a0a21cc002877f173e2e8c605811500be07a40be858117d60aec16587ff0eba3f6c0978613106a1884552405f8efe2e7c5d1800508e6405c31782e30f8a16041b18beb0e521ffa017c02f000a017c32084f50b06017c09d8283000a190427a863f04320d0c80785ab0336402c47482e1067d0a0e00285af05e61da400b821da01e402a09dc05f000a190427a802f0276160a0afc6410f1104ee09d805f000a190427a85af005e118410c820f06ee0d0c0cd807503cd04ee02f80050c8213d401785830b5e0bcc3b48017202e18bc36384490d060aec15f8245201e3f545c585bf0a160cd202fc02f08c2087402f82bb02760c040f7821909de0ab209bc4ef0ed2005c0af900b026e130a09dc21d00be1dfc1418005064607a40f7887f06ba0d44017834d0432118431f81c7096212e4175813a8647087402f82bb005e0c062c082b4850700bc2308301050600bc2c04301805e11842c0830105de1ffc16a86cc8603017c10e82bb005e160415a81e90efe07bc43f8029000a11cc15f84610c7e189431782e1145237bc3ff8559091e0c0428c8634860f347c17c8d4c86033f545ad80c7025e20d215ad01704460b8c104428386ee1ffa02fc05f05050ace15b81c4843b00bc10e846106ee16041b34283805e09e6277893d06450876017805f043a090e0f982f2843b017c017821d05c60bac10f85ab0411087680b81f383d203362c08bea80bf403c017846100be03345098589012635dc0a18e16819b0334179405f97c2017c1718625005e1184002880d0b0e07cc1a88e030126071c6bb84b9040304f400f41f3822a11cc25f849303e5017e0178461000a18fc80b8201142607ac2c48be1101a024c02f8f9f09262b4c0f94201a02e00bc066c1c50c2207ca017c02f000a19044c185af019a0b1c4b583ef0c620b948078163002e20e440c4163857a09848058164819b0d0c2d5819b103600bc0028641130616ac1a1819b201e087427a863f060e248c26585af02c618bc066818f98021db20b1c3430c7e405c4b5804f01d616ec2e682790eda0c040b140cd8686066c03a832b06ee001431882e105d6132443e8c47048501561c984ef098100c61e48c7c805f00bc01880550a161e9c1bb85fd06cd00c6807802f000a11cc16782c707de0af40658199019a0bbc312816512de00c209dc795003d00c6177862f10ce0bcc5cd8031059a08041a0813b078e0aca0b8cbb70b2505960cc83c90991033601782cd058e0af416783ef0196066400280550c7e047408a8171032e0f2410b818f019a0594124828305aa12443d384b50bfa209c09d801f05f62832141cc7d202e071641c900a819b0334260418f8dd6131c1498491098105c61a0802e82cb17cc805802b1521033616a85850ffd015601782cf151606ea000ccbf19be2dd46548cd900023372017c5ab0686066c017833e806f04f402a803703fe0eb420d8e491b4e388c7288e6f031e071201bce7d075a39a2004c0371a32330c6798d17195a0024689402f805e13bc31f82e110ce11242488b0305262482017c343033616ac017833e80eb0e4c597812e805f1124433900f0dfa18fc1d7869d03d201d4149802e80eb219c32e8075092a0dda03ad00f0dfa181c1a1819b0376219c224804f075e2a14107869d019a16ac10e85e100ea0484014900b03a101d64338449045e0b8408a81650a4e0c841d2807502e20a442fc8283056a19d41da83b1076e04f473543b5971a0ea46718d59083e1faa148c16105fa0a420b8c171076a0ec41db8f40876b34ec1d48d3482e305c469e43af8686066c1d185bb0b66169a1d1c5850c150e6e7018134807f00fc49e83e0870731041be4317862e0d9e27781c686471624144431788e6201a18ac3c507960e0c1cc8e9d02690c4680c84bf005225fa11cc23900520f8a16ac49316850ade06480b705a90abe7b483ad1ea10ab6366872f038f071c05583bb075e0ed46aa42a194d22eec5f4891a80370a8400d839b075a3d62150cf4f1a820e847a5401f803e33ba144c46106ee02aa138c5b30c1507de214841f1ac107ce2c288ca81c3230c45f887510c6038445c41c78156071c1d883a91aed071e6ad83b71f0505be26e897a826f031c11741318b721e9c201870f0c0d03460498d771c2e04dc74340938126112c228890c812724a4226890680bf137c49540598422173a002c059000a08441794059a19e0016002805900be04c44328ba30fed017e00281b5000a0164274850702361fdc29e8df905de357c31587a703621c943c04059800a024c0da903b0c4a0bbc08d86ad0f6a1954326805f0c7e160c10782190686016430784670e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x25cc15d82cb006e023e1c481ab01ed01fe59b836d15d101ee20783e9157901de1b5836d155100de00090170c4a00141f7853d089225cc1798111001613d410982cb057615d449184cb05c62a44317863102160aac31f81ab06820e4c0658b5d099210e4220850d0a320d8c1b285ff006e17bc02f8a4f16660cb427b405f8c6e017c4c68485064a294202fcca3170a28f201bc5bf001e00dc2a1805108220c9412f82570a66297460d8dc880a32bc442e8b4a806f267c4bc8b851fe9003e59b871b14a6263c28d8b3e80171894318893d09de286c1bc81710b0202aa000c0010c56405c002800f17e2002c0f6809d00ed007e1c987e48017003c000862b05de42b41c680050c3e193c01790190016000432790190c56405c177804f000a003c5f8801f00be165c18a401f80fe01da005c51f045e3ab2000c00f000a2fc431f8051003e000400585bb1fa60e8a005c00f003e18fc02882b100160d0c0d7800100ea001441c86110f7a25ac318862505c202843f2400b801e007c1a181af00ea014403d800508920bcc80b8b6d0c62189417287e502e21ef460081208003003c00f81af036e014403d83430c7e0ac4002882f1b6207b40f481ef00020bbc1fd867d14b6002c240851d02ee1fe42d9828b1bb5002e00781af00ea0d0c0d0833f16da16b415387cd006e149416a800a806f003c00287bd024200a4004d00b03cd0006002800f003e20bc0f781ed036e18fc02882b11b6206bc03a807b06861784318862505c20bac083846b07f61f94442833f06a219f44b782a714b603c40b5803700020bf4004401f8c7e003c02882b1000a0b3416382bd01be0fbc0d782610a3a05dc00f845b0a3a01d431f82b117e218444b586310c4a0b8463e87e51bde1504263843f05261614413803b12a2318200fc00f000a014416383ef035e098428e817708b601d41a0863f05620b345f888610b0a209c00f803b05f63d4a028c00f000a2fc4028808f0f5a07b42c48e03035e01d4066837701b90336270889701aa1b32010c0210241023e028800f000a023c1a181af00ea038443382ef0c62189417187e5019a2db40e240cd800a2fc406640e1801e023c0d7807500a20014175804f01c22fc431f858903ea25ac0eb847309c205dc44b863309761b32070c00517e207ca047c3ef011e038417786250c6201440078005035e01d415987e481c3001400782ef036e0aec02882e502fa189431881af019601d41c487e4811f023c02882eb07de003c002839317e2162441c896b09c2225c3e082b30505023e1f780510682023a050cb6d2015023e10c82bb001e06dc027820b000a2fc41c981af019614740bb812100520df4047889d0981023e17f834d04020c1a028c00f202e1894318800505e60e4c3f280a10f5a18fc047862f17e2162470180d500a2037601d8e71027a356a06ac4e10f7a0d443e040a1811e405c17186250c620bcc224800f000a2fc41f780a106860cac2d68393215a1f940b887bd0b12380c06a816f01c1028617990170c7e023c3128631056e0fbc317800f000a0e4c3f281710f7a063a047c82f0576003c0028bf10601022e32c86570c9e001c53b8c5e80ff08641a6813480bf18ac177901703da42b416681cd1bc5003e007862b05de405c0278651000a2c94050805f0b5e403c484812080bf003c31590170ca22c942e482ef000a017c5e286590c3e195c3278629005e08e4188901909de124c20b845902ca0e3202fc00f0c56405c02f81ed00ef16241cd405f801e2f1431582ef202e013c30f864f0ca218a400290ad00be07a4017823906224064277849310fe062c1e5402f9052001a007c00f005e022c439807f058e318c36985ab01ba066c03b80ea80ff0014320898310e616bc074808f000a19042d7898312d60b9431880fd06861b4c03f819b043a1f0a07ec0050c8213d42d7898312d618c418482cf0c02403c0b2816320322582074c0050c8216bc4c1896b05c218bc31883090b7218fc543896f07ae0594592408f976e165c430408b801e00142d7864109ea00bc2c1808f011621842598b30811f04940f685bd06262d6407e408b800a003c32084f50b0600bc3bf80050c8213d42d7863f01160b8443384490ff22dac01381ef04320c143b683430aa2403c1998aa281171dfc002864109ea16bc80785950b561f4c2ee8343059608641e4822d03760bcc80b86c717b218c43178a91081e2dec264406d92261444488405f81d22c92007c06d001e00bc439805f026225bc369807f88be0374207407b91f60cec298400f80da017c01782cd058e0fbc4b7800f05e60bbc2e481710116103a007c06d058e0b34017805f001e316403d804f00fe022e41c884a80ff25bc2cb840e80f7017c002800f026d01b602f800f005e022c03d896f01b201fc17982ef0c5e05c4207804b048601b409385bd0ad2023a03fc07f0b0e0ab402786e906cd01fe0f9882e80f701fc03d88fb0a62036c09d408b80be003c017837906460ad417982ef0b920b940b8840f06b205f404542b5805e003c02f837912de0ab42e4804f05690c8e008807b01020ad6374840e855b001409bd0170c62189409b408b8b120d9a02fc00f005e001402f808b055a0d0a10ec5b918763f1c303408b801e0014045821c82cb0af40b282608117003c02f802f056a0b1c04582eb12d5) (ReplayFast.packedGroup 6 0x124c5b385390a8a05a485681310492250400d8407081e00fc14241318c7e42b40008337037e022c29c80b105263f5c37882eb100901b6716806c824f18dc06c857d0c2e179434385608243009c0008b6b045e0bac07e410781ce002a07ec0c50166024a07dc4b904720d8a07cc0b5041103de00081bc81db0abc6a440e58c7e002c89380e5016a0022075c4e909de19044c140e98c8203e202fc2e108d60d2c02f40df8afe31ba06ec57d0d3d036e72085791ae1036631b8fe281af193c22340d58b6610ac28a40d1893a10ac0ae40ab818a02cc16b40a1819e1cfc18e409d8192024e16b8df4811f177428c407f8b02072c38e406d9d520d8a02fc62f006a11aa022c2450089010e1f48a3b11562acc0ba8aba807f0dc41f4812d156d00de2a8815b2006177201ac3d9061500be2a88518803b2cac5e08af8801f26845ab8a65103e2bfa005c6f71fca010c179400984ea09f42db8a6a8003016400040059ce20e5473c4001800206d40028001001218ac177811b001621240078b390b060b1c0bf838c801f001400080090c560bbc08d800b022e405c32c861f0cae193c314800f1306165c41c817f005e315c11c400f800a0004004862b05de046c0058849202e196430f86570c9e18a40d5807502fe00bc1c6825d047208640768416801713bc01f4009800200240058b03058e318c0c0818301b606ac14f881a8017002c3bf83088017001400780091092002c2c1400f80120004002863f001e004401280af017a1dfc43281cf0b120df418b400f8012000400e802b0052005c0078df910ce1a742c084ef04f2380c42d875d045e03ea007c00100120074005800f006900764b981eb03e2007201ac001035601d40d880090c7e00ac0148017006a1e1442d84bd039e309c064824c806b380c2c4846104f2046c068400f8012002c000863f0f2e09e429e826f0069002e0008a5703da0afc015868280130fbc000800b001e0d0c0d8805516da03bc004860510661822004c00b001e0d0c00280010356015419f82a303622db403a8575006e16c43208a3313060ddc231805f00120bca02fc34307de00040d8800500aa2db407784630c0e16cc2d886411306248c0d5833f054601d4195817f00bd002641c800880bf042c1bb84cb00be25bc03f8a4b0a222474288808f170a01b2047c3e9157101fe055807a80bf0ddc0f3405590ce02940c08156806f15d4000800b001e06ac03a83430656001419f82a3006e2dcc177862505ba18c40d5807507de141c3fb877302ae05c402684c90296143402a8b4d132e2d245468a5880ab19ec0a74037800206ac03a863f0236060449e84ef10e61cc41bb8290801f0fbc00080050c7e003c17790170222046c08b8037014a02c402a893d09de1604307828880ab045c31f86410c6605e40ea8304806f000400782ef022e046c0028037109213bc02f85950b1e10c402a405f8706071a01bc001001e0bbc08b811b202e002c1f780050c7e160432083430eb206ac0d8818102fe286419a8037046e160a01bc4790fd218cc20785510b7d003e17286250c620fbc0008005006e003c4248a1b02e2036418b400f8b0615d401b82e305c2002c1f78001000a295c34181e305d616041a181ab036201d450c892306860cac265862f05ba2db4025838106b2035c007805f0f42014202fc05f0f560db436d8563077a0efc38f872708a242ec34b80e880bf18dc3d08afb148207844bc400f801e2b94599898b166a303c527400f80fe003c2b1805f0e4e1a3c0a183be80ff01fc1b685ed15cd01de06a85630e3e1c9c85d868f0d2e0ef41df845101d1012e3128631153d00de17082e50c4a0fbc00080050a0e046c3fb826b02e2013406787831069002e0008005006e023c00582cd059e012c17781170b2e01dc42484ef0c7e0c5c15087430a121dd203bc00b0002012c177863f0139012e00083ef001600dc1668839157e031c31286310692023c002812f009621242778ae31435012e01b800b059a0d2400083ef05d620e4235804b157e031c097800505c22ac4318863f057a18946f7862f011e078c15586010bee17f4437856b04723ad42658575012a0e0403b809301420fa405fca351586207c4b640a187d22aaa049c03b0ac61c9c34786a5077a112c48f890480ef01ec06f88e700ee158c3938697124e305405f8980801700dc0478001000a002c17781170126165c076815f0b120c5a049c2ef000a0864424820b127a13bc1a68f110eca1cfc17c8f6e801700dc07583ef011e002c07682eb15620b8c0fa804b081e189431782e101420e0441c8b9b03c60aac0028279124613d426584b90aea1fb428c80dd01261b6c34787210ea2158c03d8c6900a103ae01b862f05c20bac1f7808f001603b455880a110722e6c3f68b7a81d305640a1848681c3293c59a8bed13150146028899481bf28844ba80bf15cd024e04983bc81bb035406e80df08a20f3206fc85f15e103765728369157903562f287a100ed02862c187fe80170b943128005043213d4005408f8002141c08d87f71bf20bbc5db826b05ca09b43c0403787de0004002863f0a7a0bcc80b8973022218c43128037057a0b3c04780a0819b2bbc1b48ac2815731845c289128143286c27a809d8bfa2d7201bc001202e1894179811107de14f4002800b09ea160c000800507de)) (q (ReplayFast.packedGroup 6 0x19a201ac5b50a122bac39d8a570aa20d2c01a40d180120034284863f023a1752033c00d0012019c0688a330c3e260a068c009000200340408a5706a61fdc4a080670b720cdc277893d18ca21ba033c0090102295c1ec85d4801b0024033800d017738a44c1862505de046c07540759ae21f84720816b08da152c41d8482806f398409e8d4a801b003400485d5006e2ce40f680750a7a0dda01bc009006e2edc1bb81671abe046c058cadd1c7900de0338079001611840008337001a001c004803703a101e605a80b70bb900de2ea863f0fee13a403a901705de07a40f78111006e2f740af8a56806f175405885a50b3202ec01b40758c6218bc1b18bdd14ad019e03381ed052e019c59c86250c6207b403a8001066e0034003800901ca094c1bb86ce80cf002403a806700f20342083c55101a9034612983770542041c0b1407984a617d41bb81d1001602dc0b8406780ce002403a825308c20ddc0b14067801201d4129800d08c21ccc10d800b05e6405c05780b500ce176c08886310c5e0b8c52b82450fea0d8a03ac0010012377c52b807503da14f427740758262005c014802b0012000427784ed02361fdc283807905de01d41ab80d11c7a18942648953034607020b4c169054a214a0b4c5dd10ae2c1a098c009000213bc276811b0a0e01e42c082ef0e0e1894264844116b6177405a8836820330a4264400d801a00240408a57005604046ba81ed087617547ea85b702110036004808114ae0d4c3fb843b001a13a40b840ad8c6e04c2006c63f0b4600240408a5702d20bbc80b83530fee05d4277800d030217d400080ad08761bac2e98bdb160d06060e8821b02c5003621d85dd018a003484384c082fb1a9c32786ea82eb0d7c1a9815f0c82193c11c41698012020452b816906a610ec0b8c16f08c2118c2fa80e7054105be02c81d082d305a4004808114ae0d4c3fb843b01d61774062908682d300240408a5706a61fdc0b484e882d70cb451140319ed600c47ae41698c4a00240408a5706a61fdc1af8029005610ec2d184c9025e1bac062859b01d601120b2cb6f077221346b2416382ca16440b18f83073a3dea0b2c9ef13f63dfc1cf8f7682c70ea41cb8f9082bf190423f4129869a04a4788415d9a9a3dac1d08f5c82b3353c7aa83ad1ed905562c0834d155902e605580b915e5054e4a0809481b33b0480080d906da152c57a41378c6e1dac76090010d6a0db44ac41318c7230d45c38aee817f1dac3798a79160202fa093c1270c6e18342a686490d5604c42be8557126a0562098d001155e22c203fcd7100fe3902090c22704ee088a04aca59169a0b7c04a40f19ea203c479040fb81563b745c98b5281e30fcc0558b8701730da41b68ac681570dac1b68ab2813b207c5a6409594b207844cb403d807a25ea047c7110265022e06280ab160d00fe07e8527105a0272004c059001100c61ca8f52805b0e7c1cc8f4e801b1c4409740098002002439a876e80130024170831d085e219a004c001001202bc05c81b88013000419b863f007e00340168b3903da261c3b48655009201d44a086250c5618c40af81bf0a720ba40188008805b00b4006807501e1010e09980f0805b00fc5688001001a03dc485802d17e238a4090838f008606fc29c81530bba0cdc04584dd09ae29d2045cbcf03b5010e568838f12160742016c001007e2b440068337005a01d40a9804305d225040af40439096130201ecafd03c2290a016c001007e2b4400681d1037e402a006c03f000203dc31f84cb001a2ce40f689870c6218ac312876910c2042c00b8049037e14e42a2854100ea002432f87e705820e1c63b804317e213d41c78575066e006c6b88e41022a152c454836f114d003601f800101ee06fc2a2800d05e60bbc0f181e903de1894172802d00ea00f45f884f5072215d404a83650bb20cdc09890011ae100f603a82650a8218c431f862b0cbe18bc31285450a7206fc27587e50b2600f203ac19900e900f619b803d023a250409a403d9732132c6e1803d052603ec5d88042807b0cdc2df89410036131c047400d807e003401e8027000214e407b82090a8a06fc19b90ad0116150431f8137056204742078fd706c2087c58381ef0c8a1db209bc00101ee06fc5f883910a8a176419b81150035007e805801e801b03dc01f90ad0a82151400083370c7e003408e8941007a04d620790190035003607b803f0c7e15042a28001037e42b41c984cb06ee003414986eb008500361bb800109d606fc19b90ad011614e431f8fd712821bc400d82eb096e003208ec64f071504566b88e4101b601fe74880638a96156c451836d14cd00fe00080f7007e2ce40f68987114a0b8c08e80630caa01fa031c03f130e2ce4315800101ee13fc27084e709262d9c0df85450fce1e9c21185b70dd60fa4539403f81ee00fc031880905dd018e01f80f709fe000419b863f022a047409a849700c60dec1a88353000e06fc1c9813702aa05740b183351c5216fa0b1c337128204ee09d815f9cbe04f46a4415d85261b6209bc393066e2fc444b8941026e04ee0a0814919c104de7b48d4907423d6a09ac63110f1018e1b98062807f03dc27f800109c2139c01f82f305de29c40f782e508d60d440998545066e2504098c9bf03fe2f1c670403f81ee139c27084ff00020cdc08a811d0916) (q (ReplayFast.packedGroup 6 0x35c431b87e11c820db406d8f89105601fc7ff402f801e0024015800d184e018c1a58001066e15d403a804b04d602b4062800d001e309c004802b00c6012c2c0835506a209ac1b280750aea0004017803980fe01dc8008aaf03c6132c040402f86ca15d4613802b00c6000419b834b1e4a00e40f185630e421d24343821b1a9e0d447af80ad074217a4017403986a6001c1f3816d1d9a0724437840b080a37747b680d30072022412c81e481a32bf45bb8a42809700243fb80750aea003c015800d184e018c1a58001066e02b402580c59086014407086170cf211442f480c18b8a2a5a04aca3f15de2d7c4bb404b80960024033800d001e309c01580630b021fdc03a857506960f9c0008345066e02547aa8f1d1e9a01fc03b858d051a109c1e786e10d6e03045848aae81830e043b1863f0c8223a4060821b05d635040a18dfe81830bcc76381c9046609640bf8dd8812b0024006800f184e1fdc03a802b00c60d2c000809506da0cdc05680770261025603a804b001a003c0048389184e1fdc000833706da01dc03380950b52449c20740958b2a056203bcaf70589012e000833700121fdc03a85810052012c0689017043601dc3208a2f00361d748094077826613a409d404b801216043fb807500020cdc1af819300ee1904025801a80ef00243fb84e902dd012e01480250056002410d804b145501d62ba80090056003c0068c2700c6000403a8365007d01d60008009001a003c6138d710aea00ac03187f70fc20db401f406383da030201fcd710c6e3904682882b0d0e00bc31b861709f625a2017c2db0c2d003e0078351007e00243fb8001066e019c003835b00560034017806300ea2ce40f680d480eb0cdc125807500ee01ee028857b13222d1203bc4610afa15e456585e5167a112c7a740759ea63dcc50680cd06da0b12031c00101b601d44c3810b00c500be007835d007e0024033802b001a145401785b7048a2a441fe80b50cf900fe004800d001e019c1a887f70aea000419b835b007e160403b89870216018c04a8067000e07b459c862501ca261c3fb865508c2132c27484b90216056414e80c517821bd433c80d902fe0fa403d8ac512762b0a06cc83f168a2d1c3dd8b32818b2bb42e38af0812b0004004800f06b60d443fb8575001a019c01f858100ee261c0858337000e07b459c862501ca195403184e90972025205fcd4f027a399204ac461066e056404a836d014f350409e8e58812b29f42e28a7e80c71f8426e806280ef0024006800f00ce0d44000803f0056092c03b8001066e002400685810fee15d403a84610caa078c10d8095026e01440708a7909b203b204ac07f02b101de004800d001e019c1a887f7000200fc2c085bf0056092c2308575066e001c31f84cb0c8a23a432f8075015a029c0f1821b05d6056403b807f024e02fa03fc87112d2170c4204077866e01d405684cb070212e403b884300a22fe4070407788c2036403b896280eb341403f832510e2258c4b488eb19f6289201fc35d005600fa018c7e102d6134403a400f801200c40008337018a001c007863f01d1011605a8b06801f01140628031001a002400087f701a20bbc085800f012a13c4311862106c502562308337099600b406d8062801f0004365894113c20cdc0688f551672405c566800f13a20252022c001066e03140038031001218fc02280e982ce0ddc08d89870c69011623080c501a2405c022821b03a103463188924808b00242c0864509961fdc2308575018a00040148337008a006c10d853f009501160228063154a042c31782ee818b00241a987f706be00ac00080d1018a2ce40f6862b01ab18940728120818b118419b802d02c60f0c26580c481a3118400483530fee0d7c01880d1167207b4315862501ca035427481d081ab0d7c11c40d188c20d4c0b780d108c200241a987f706be0f0c0008029066e132c32280c50096006a068c353006200340008941066e11843658f5f1eda0e547aa4031805600340008551006200fe28a802f0b6e3c0412240359ae21f84720816b0c6e152c2368be5177900c601f803500120d4c3fb8031099613c432086ac8063118401f800906a61fdc1af83c30c9e1ffc0188b3903da1894072403188c2000419b80c5005b00c40168f4b07563d62062cd710fc2341408a836d064a258c6258a24807f00d41a9803f0d9e086c32a408185e603a4356403f806a11842ba835300121fdc1af800100520cdc2658645009600fc4c3810b0036018e6b887e11c820db434a80628097002c27480b3105a322a022cd710fc205ac2728e40807f18fc1ed80350c8a05f400483530fee0d7c00b800109d200fc17580450cba38f43838100807f00a401580fd007e322a01ac353006a0022022c3db0aa200a40158045018a04bc02540358fee11842c084ef02c5003600083370012003403380070102377c52b8351006a1edc2ea4081801a1fb4004800d00ce10fc015835106ba31443fb808101a203544c1857f0c4a0bbc4a985df0dca214a06ac02b1c6635d40008941005638cc1a88017087e0cdc05c8f4d1e3a254c2ef8743012e0a6c7a78dd91e720fac12a897081a30b0c06a4081801a10fc00080791df61772033c08106b2295a006c001066e00240068067000e1edc068409d94b2265c04e8af282631c0c3b387771026) (ReplayFast.packedGroup 6 0x17841bb836d1d8e3c747a680390e6217c42fe8f4f01121aa479c400b80160b8443380090002198c006400b80120034281801914ae36ec0858011178a2ea443280bd015e003c00083372016002c0178bf10fa20df400f8035034e006a01ac5bf0faa00ce2a2813a805f2ea42ea833712821b2c05f401f9ae239042bc801d129e00ba00cc00d003e2fc40148001066e0024281813300320bbc3c0863105ba189489384f5086615d40178025937e26b200cc00d003e2fc40078001066e0024085811b00b2006459c901703c600740a287d10b7e009432684f50116188c31080350066019c1a8817f081d00d62028722806700a44c98133066e05b4018817f0a7600dc016835300060ee41d38f58804b000419b800d0012140c00f8bf100b20064085811b202e078c00e81450c7e00945b488e91c5a19142a340258012003400f801900020cdc5f88059001e2ce4085811b202e078c00e81450fa216fc10c802b0496175410782a9005204cc012813b0a76151413d83d5088500660068009003e2fc402c811b005204cc015800f00020cdc16e862505d640ec27a85750032018c1a580fd132606cc04980c904fe0e44295802f021e015c2ea816d006e05fc2a287cd026a01d41a9842d000604f40198e5d09e63882001cd4519c233d46a38cb301e6000a019c065027a1a4403586de805f1f846b88e4102d618e43ed4019801a007c31284f5001218ac3e882eb0c5e0b743188bf100b2046c08580290266003c0008377006a16fc036817f049e215410f826706ee1754000833702da006c033815900ee00bc00c813d1c5d00be1bb8d251a8a35042c6836d019900660198065027a39747238da5003238da00fc00f0baa000419b894102a9003e0008337001a0024327803f202e0bbc0f181e903de042c088811b001e1f445f885b506ee007400f8a572006402c057880f001600ba00fc001066e002401f82ef0236003400790170c9e1f442da837717e207a459c85510146078c085801d00b2007c44e864c8063398c09e90cf1a99007e2a885b506ee086410d820f003e0d8c311802f80aa40ea00fc02507b6166c2d082a904f500763f08d7106da00c2007c009007e0bbc00f811b202e2784000810b03c62ce44a08939001e191c30b86970d0e2a6c00e8b1318a605ea00ecaa718a6007200fc009007e0bbc088901703de07a4006802f14ae400c5ee862d0c42007a017c009007e0bbc000811b16720cdc2c0834d005e2504613837701723d4a01fc0090c5e2f7452b8017001a140c01f804c808309b404b80410089013602880090c5e2f7452b801705c60b74006800105e614f4085804d0fe2195402f80a3006a01641bb833700ab151400d404d809a0022028c0090c5e2f7452b8017001a140c01f8009001a2fc4026c62f17ba295c00b82e30b0200e201fc2eb03da0b943c0805f1c7a025c05989928073048438e80f9001500be000802e801f0c94518400d801200341708b3900aa002400682e1167211240f488670002003c36b80390e6a08c433e400f801a00241708b39014a23ec52b800f184e154443384491bf21944000863f043616041bb8461007e13a401c8bf7009703245bf403f88f205ca017c079001605a2007c009001a37e400780df000200fc13982a716fd003e00680090c7e183c006800905c22ce4052863f000237e42248867014213bc49e800f005e17441bb803f0e6a002c23181c6807f0034170800910ce00e60bc831c805f183c144820d0251003e004800d05c22ce402a8580801b00240068a570002377a006c02f001e1a340008009001e02ec006802f0072250400b802500560cdc125803f06ca0d441aa804b13c20274026888b012a02ac2a5857900f62eba026cf731e4a15e406880ab14bd012e0b38365023612645d182ef009a0b740a58fe700960204445863700fe15e44ce81e116a5012e7b98f5f074e353a01fc02b0496000419b87f701be250404e8089111602541b680ab0af23d4a01cc68d007100be007800d00020cdc004863f0aea15fc01782c30072014428485b9007e0d94135835306a2278404e80070e62104c0468c1d00ea222c04a804b0157267440f8b52807f003c02885b90012142401582c30002003401c824b005e15fc2ba83370c7e1fdc04e8089012a0db462e8731195e0d647a5801b007e15b410a8ee2812b1a8457e40899eaa3c941b680d080a3002400782c30002003401c802f0afe15d419b863f00a20d941a9835106ee059c003811b0a7a1cc4177804d04360b740a5807500fe02065a485cb169901fe445814f007e1c7c5f1807b8b9625a203acf5f1eda0e846a74051866e1fdc4f0809d01563d5401f804b9056172c34389690c2d00fe4208f0316a500e600b80290056309c2d9810702b60f6c1228a91016a223a017c0010afe2502007c02b001a000419b8009001e309c031834b005e012c1b2826b06a20d5401f815500ea014403b80390afa15e45a8899b103e297203ac3371ee63c9403f807a807f39046b88579007d012e006800f001200bc025807480a30304028407580020cdc0158c2700c61fdc1a580ad00ea210c02880e1012a114426c8c1080eb1fdc0158c2700c60d2c000833700ea01dc1b68f531e3a01fe2bc857d121e2d4203ac001066e03747b9404b80121fdc006800f184e00ac031802f0002)))) (q (q (ReplayFast.packedGroup 6 0x21dc46d88d300122342005c00500a2193432584cb0016000c43d88f311f223c406c87b9070a11b43d4400b911a26cc4da89bd001311b43dc812d070a1ea2002c005036a01443268545002500160da800500a215143264005816e0324281802d09ea06d430f8625000a002c19a83fd00123f9403880150cfa099c1c38246801300b427a81b501921894002800b07fa140c30f8335016e00241c382d904c6088a004c02d09ea06d40648625000a012c1978866800b00b400f81b5018e2d0407a80b7019200ac0028b0711c6015c3588008800b2d0406b83ff0009012e58388cc805700b427a861f0c76140c32f802d09ea187c064801f036a031c31d8c2500062d0407a864b016e012c002838f01ae00ac090826f040d00160da87ff0dca0012025c0b7019202ac1bf82d6805b06d4028401f836a012a009c013003e06d419b401f802613d431281b5153a1cd40368299054619f4466801f10cd004e27a8625036a004c03e831d06360ff413d81b3085e0a54433867d1199004e5a08791036a004c5a08391005a07fc012816b1c820e145e387f3199900b65a0864b0c9a132c1c88013035a06cc37181b502da042c0bf8705021e02fc02b802d1c81015e0ae80db1eb20e9c6a3402d8ffe0d9402b816b0fc211b41c284830dde1be4256813d0256250c65b81f71ac233e42bd807301a62d8c0c68d3707a634a2009d0cf09ea189400980e318550016002802d027239046b885790261004e89385031fce004c3c040e3a24e1ec42818187032e038c7f38211002a1b5c11082f7164d04c670b8e11072a0ffc705412f930638a42bf8a850c4603ac7f286e5050d045e08b812f11c643041c9813a822f219c097821711fe04c409781170d1104c60cf8923034904be39a8337119a219c170801e822f045c1518188822f23fc61e8655187a30fc0ec812f136e22dc0fd82051ee208fc08b8c91126104be471820503b238aa094cbc31bc503962a785cb01c9049e489800313b5039611582df01c9045e2e385c5125d045622091ca820f041c550400d946e1dec33c8c790bda00341fa4111948e2c7a083c001142d0406389814306dd03f6469800111e503ee0d79115068503c621a827305da0a94078400581f603f40028e8681fb0e641cf8e6a81f739e473983ab1ccd00a606b86b1071e38b4014813302c102e631b80b881f315f42bd8a0a81e7023c50840f19016200a077cc37114103b62e38fb10ce631d417c801881d3136c068405f8b96017a072c32d061903862bf828e81bf074c0fc8003185d02260448ca480a3014447f40dd88da133c73b4021899a144c782401f80ba0fc2008c01100410026004801f1a8e0eac6a040db87720e7c6a140d9825a23ca06bc391071e02dc76940a381460e3a06ac34112922532068c91f20822f02062c513018900be2e3802e819b144c05ec451017903164648c1f1bc903068198bc0817f05944c440bd8a5e292465240bb8a2227da05cc63913b902d624e8412816718dc82a40b18a2611b42998b290e2e04e41fc40af926a18343cf40ad870a12ba03ac6db0e2a01d2055ca3306ed028e11a8718814315f45c2409d8a8209a204dc7471dcd025e1b58184803b18ec00e40958b6a02dc1eb845711b900de166845d006e181a03ac4dd08a201d2049c5790f8e29346f2409186d614dc451408f943a15dc50b408d939226ba045c94b064a26ba044d0d715810206225875e80ff1d2c46e407b9e0601a203cc451030901de36a806880eb1e2c1e0406d809609ea035c1b1035616f404882bf06261e1411d80cb07ae1cec0a384ab184e0b22033c61f0e71019628087af0b6a193c32f84fd036e18645b680ef07ca2de2031c45d1912205a030c64f0b7a14045eb865f0c3a1864030405597aa117402a406184821a4c0a68b71090100de0d7803680bf2b245f7871e80ab173463185d1036e03ba028c0031385013649f83291125011624c88250d02125a020c2c709f100fe2be84e4807b18f432785b7148900e643489e2806f06dc145403589aa2fd2018c00312b900be03087fc803b140408e401b89fe06f200cc54b0ae1003e2da80d6801b1f742f5400b863630b419e40099a9a3d4c1d68f6a800f139c4aa8a3880070024006800b0006140c31f82930aaa23ba001c0090002003431f800b066e006c00182b11792187c315800714ae260c1778353023613ac0ce40038002003400485030c7e002c149800f03da078c0f78a890036023c00c857f0c96260c31282ef0216007408883770c42188c0208e2903d20cdc0b680590006400c80580548007078c085801d06ee0cdc036853b15ba026c01880370006007e1d983b91e9d006619b89410032046c3fb83ff0049006e0008009001a140c31f800b05262fc44a08337003616e41588bc908ba001c0a28a5707aa449c0c8401b800200345f8800f0012140c31f800b052625041a781ed1512078c19b837701723c74068801b05de042c05c89e102a603ec393869709ba121a00dc1ef03da140c17282eb0161003e000833700120034281863f00160a4c80b853d0c6218ac3128c230562260c0ef8941001e00661bb84eb05d203c2007c009001a140c00590170c5614f4312898313c2000431f829312820ac43848c2305ba18c419b823902a600f480b86310c7e18ac31281df13060b8c17981170a7a) (q (ReplayFast.packedGroup 6 0x11c44fc406789aa204201bc57d006e31d2005c57f0015019617c857280c718dc1734061821a03a202fc3690101016e2bc809080ab15ec41040518afa1d32025c4dd172100f601e88fc80830c94072403d8002237a01bc54b0b8e1ddc3bc877b0e421afc5f34023806e281c501857b141228042a58023099600f42d7812706da156c3938697152500f650189e9070a280401b8a0712b61b22011ca030a9600dc5038a09124627a42e38023070a00f426b812d18d60d940148e750096272a01ec03f024d00de50488d70afe0022016c6d50bd500ae2be85c71112393c2f440238afa1f3a00ccc7f1352228a009c0510056000c50880130b02016a009c0030026275400c8051004606d40778771020d008e0018013141201440118de30656006431b802d13ca384c74f811113fd00b6504879b01de00f2009c0510046000c3ec802d1412004c01b8de30b721cdc3e5806706660cc44f28e1301d6186c422836d0162376c63989f30e1e020c50d4013805a000c00c85090a0a004c07789e51c2620744ff4037800600b400c8a09129627fc2888a1d0c6e041c07985c70ade03b404d870c805b014401180030032252c3ec802d143a06d400285750a0201440db8003006e0d0c15d81af0196025403485c50bcd00de280830306561204006809500d100b628081b7059a378c2dc81b508ba01fc24040238006006404589af1296008c50e8107065a171c2b7857718ea03b43bb87470d8a17ac1288e528047008c0018019011626bc3ec80510b6600b401b832d0c6e282401ecda313fd00b60288023020e16cc00189af065a006404589d511461c7c7d890bb1ca608a433285c10abe376c1e184450f49008e00189af05be00644a58637102a01a200cc00300a228444438019000a06d42ba84fd004600b450e803d011a01040348767151d010627e81b500ca16dc06a403d86560c0c00680690b6e00f403080d4801b1714006402d803200142ba802300a206d400984fd036e000c50882bf0b76010403180550b8203ec08a80690aba1cdc6e989ff0dea279426587fa8047014427e832b0336000c5088229053e0cfc120802300d1006602884fd00320144016805f0b76066c06a8b710375017e00c832b0006004c4438a11143a017c03485c51d2e01b4006405f800601445088019005a0afc3a081e30ade041a016c32b00062844114802300d209044d7808d1ca642ec059402398f2172c0834019803201b40114019800600644d78a0900a2318c3cd832b1c2600b45254023800628240288a11057e287408380ed0b8e15bc3a381e3068e0a044ea40198006014450880190046023a00cc0031422041c2a5805f00d6160400c406b8c9e000c504805114221f6436e89e51c2601ac08089d480bf000c196805114220afc03480710b76008c084810703c6017a038c00300a22844034832d14120afc50e8a370b8a1dec63c867904521e144ea834700db15d402dc019020d012e5b381051831011e5b38105020500b628889fe803f137c0044019800628742e3801f18ea1de43bd86bf0cf200b450885c70ade00640f181fd0bd500b6001857b1439007e001832d135e0be417d832b143a002426f8dfb08a2007c067831f07fa3c4418789ff0a223c4a00fce8f01e23a1a004c00500122824001892a802f31d460f805a801713d43108005059a2a1413886e701ce04bc2314009801200144dc88d700162a1427a864113d204b4501875b01ae0e1473c85791401002e00280091406281c2e384f50c8227a409683850af61e4473c8b9d1d1d00260018005000223da002c01f00122d043ec80091682007c02881b7000a002c89386e51fca2f4c00b80471106279401685010096070c20a8457192601b45df836d1421012e32b865b00d900b60048b41003e01440db86e517a627940029127005a220c7f28047002627541b480851c16252c147834c801700245a0801f00a223840db8005001601c4025400b80122d0400f805111c20014005807189fa0afc038400b94de002c5a08a11143a01cc0d7879880e7140428e809502ee27fc034831913c901c611282270546175a036c501023a0ac426e8069143a0284508404b9296004c04c89d5010a00b40258bd30a3e05040a4822f1951012e0168bd309c2147c1178cbd027a36ba016c88310d5007e0048b4100020142005c2cd0f910026004800b003e00ae00088e0803f002400189f3025a041c00280130016135c1c2802b09fe028c016801f0286012c50e8dfb1cf21d6c6b3404b80060a3c1668a8512961f24893875b13aa02146d4402d800a000c08389f3070a00ac27f80a316ce379c73c401f820e000c4f98385003e384454280f2805713ac44181230052383a009c8a100062202004c0050c96002c00081230c9a132c004801313da224c4eb810d0c7200ac4f8857b0b8e38742ea802d173a02742438e11009a0e545dc402d8dde1bcc7d886650e8a0cac27e893e8057000400288930c96048c166828f150a1f2449f9127140a271a00fc0d70eb637b2009c0050c96002c000864d099613d400486250026277c44889d90a2e12a40898699029605443be89a3194a0c844f181b707fa2a1437b8b1c80270014005800100260e1400ac89b174a145c4fc401388da04b4002864b0016000432684cb095a1bec36187b9112a2f0463f87de8013) (ReplayFast.packedGroup 6 0x7e00b81de803b005c7fe40198012000400188f4802f18fc004400f8012000c478400d865e1124433804f05c200043eb83f08017139c01040098026003c006857f002e2a1407089830c820024296800b00d2007400c89ed127e01044d2401d81c2029409440198012005c007800d0a26006400e877d0a6a199a00ec00d0026003c2bf801f0d3206a44fc40198012144c09680170026003c006800b00d215fc00f88c90ef21ae40564017801a004c007857f003e260c3208009137a26d40968513070a12bc37f86990d161df44dd86670af2152c032400f8012003c4e089bb0afa114400b89bc801f0024009800f142a00644f88513025a00842658385095e1ae438b80348033004c0078a150012283c2a586370042132c2d789e306da278c4fe8039022211bc37782f50bc5003e0098021099600240078a0b017602f2007c0f9001e0024009800d08a2017c00c85af0c6e0084265801713da144c02180c30e0100664ef80178b8e03b4751400f81f2004c004801700d2017c00c85af001e277a00cc00f1dbe144c4f640178026047c01084cb001214b4228846100be005c00c85af008a00bc4ef401993da025c4e340178026047c3278021001214b4250812d09d2011c00b8e73070a019c4e7401796d2279c742400d801214b400988cd0042132c0068017007a114400c84e911a6141c096804700da23642be851308d201a463d8269119e118445b80a917f638c412d85ee8033002400b803d002619042d784f511a215d402f88d8802f003400988cd0042132c00488db11b215e42a5801701fa16bc4688101119e047c0348ed111a9005e03888db004214b4250805b09d2233c2838a330b722164023809e801b21dc00688db11b215e400988db119a008426580090a96005c467805b020203f42d788d0802f002428288d100c22352006c8d90026236c006806910ee00242bc804b11a216bc06288d2801b21dc009863b04d222dc149803d0012013438a806d1d490026009802317e2003446688d30042132c00486fb03522352004c00d119a004c46c80230042139c46884cb17e2234c00485750e421b0c41e87c70f72233c034811f10ed0036004801300462fc42bf800d002e27044dd89b509ae0e140968019007e26ca00cc4e7164200a473a4017802e0064009801d0045006600980230042139c004800d0afe15d45f88019141e27ac4ee870b13990066009802309ce132c00680090afe2fc42a580190056275c4e3805110a100ae01f8055138900664f189f10032274a00bc013004600842738009001a15fc2ba8bf100d2153c05c802b005a283c4f589dd002e0e1423682f5032900b600789e3012627c2007c03701da0cac3a38343055600b2006c009002615fc2ba802317e226f44f68a151416003c26b84e713be0db4236806b060601bc034800d05ea018a037c00f09ce277c5f889ed013a00744a389cf089a20f406e8b550e9219fa035c009002626ac4de800f004615d45f889ed1416139c4ef836d08da0b7c0318069013a251c19284d7015d017e3d9836d00e901561b588a313620152026c4df108d01162d789c48057170c62d402192461934010857f000201ac46940218002248c010800f008a01bc039805f001e171c2a586370c9a15d4491863b006e31ac195832d138e13f44d28119009a00aa039c00f0042248c02f89ea80df017c4694045808a01ae00780211246017e096838509ae00a473a8b671c1d0116491800113e100ae3aa87670f0d005648a8044801f0004505802b002a277c81d862314720d9427f81b50c9a15d402283751636003c03d402b8002282c00080230056134c000903b0c3e00ac00a89df00be273c033889b0c6e008c28980210c4a248c0218401064e26ac2908e19072608f474486d701fd019e31b80230a2618ec283806709aa285420082931d56213a02fc001004600ac289801513be40ec30f85051416049426986370086047c51980691dbe2852021cb1b080100ae49189ed0006246200ac923002a00044f64015800200542368021036a008c28987531569008681d862502160bbc015806b0086277c02f8a1500de06d401185130042019c03b811f139d01be015903b0c4a042c177804308a5017e015903b0c4a042c177804308a640ec312810b05de00ac02189df00d6187c0da8a330046017c4e74043a076042c311864d12461d3c24d806f0afe010a037c02b021640ec3118433124607743a7806b0c4a0bbc4e78067142901ae015903b0c4a042c177892313d900ae326802b0afe01ba015c923005601cc81d862502160bbc31189d70866126c1b289f113d6256c044402b80e6042c0378e2920761894177862312460e1401584330936008c290895b0d62134c7c9402b870a278c4ee85c700d6152c364802b18d6008c2868445138a14042a3406f80e640ec312810b05de2344085806e80e304fc038407380e601e40da903b0c4a042c177810d10ed01e603c8073036a40ec312810b05de38a4086889f007e226203cc073036a40ec312810b05de248c086889280e740ec312810b05de248c039802311a6248c71489f113d60db403c407388da40ec312810b05de008c266851320561ae45364071987e0d0a037d03b0c46248c3a7849b0087357c037804280db18dc46c405182860142035c4d30199019e011844f00ce))) (q (ReplayFast.packedGroup 4 0xd2409980050037444401240058026002c001903717e20d2409980050029005e01d80a6800b004c0018bf10016016401680130006139c1a48839000a191423d801c802b000c860813a802304cc5b382e505e1002e009844900020cdc02c8bf10022139c00a800b0275004600084490006238c0098003000201640168449066e2fc400b810b0022405c3e885030c62189417184f502fe0064010801b0572160a00dc3370006006c00f8a990bfa0b4a010c00302ae160a00dc003118200c445f401785e20b9409980248023004c00b8003000201640168449066e2fc40138ad100220e3c101854100ae287c02480350a72000c19b82d1048a2a6445d40178caa004a006c0070017000400188e2800f001c00580f6800f001c002400b9bf20032003c8670002001c01482e1202e013c001805909be00341f888f71bf2065c02e800b0e6a037c01740078026219c17090170ca2191400b8013000200346fc80070379005e2498016802b00545b381050931005600980210a0e006a005c01309ce002c27f80372076004c27f84e70c46187c00a40378026000c326802d006b3aac2c1403189a203040d4402f806219bc043402d8ca225f44718144805716bc00940298006045a006c00105c20034433402386ee014c04185010b7a02d200bc017171d) (q (ReplayFast.packedGroup 2 0xce2005c013002a00340018b670016004200ac003172e00340028001027600940de811b09d1004e0008012800b003400080050027001c19b400b8f22006a002c01300162fc4001800505de0fdc00d40058026001400581eb17e2000c5b3801509ce016401680330f5a108c0118016800b004c0058bf10006) (ReplayFast.packedGroup 1 0x90006001400088f7001600ac00784db000e042c0688018800f01640008007066e0034177802505ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36569 : (runProg 6 (evenMask 217) (s36569,get4 s36569 0) p36569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h27 h28 h36 h46 h54 h63 h64 h76 h80 h91 h94 h100 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u26 := (R u28 (R u27 (R u12 Z1397 12) 27) 28)
  have u32 := (R u28 (R u27 (R u12 Z1400 12) 27) 28)
  have u20 := (R u28 (R u27 (R u12 Z1402 12) 27) 28)
  have u60 := (R u28 (R u27 (R u12 Z1404 12) 27) 28)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36569 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4446 u32 32) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u91 91),(R (R Z5397 u26 26) u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1959,Z6284,Z1959,Z1959⟩,⟨Z2923,Z7139,Z2923,Z2923⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4919 u20 20) u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5615 u32 32) u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2159 u46 46),Z6640,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3375,Z7280,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),(R Z5138 u20 20),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1358 27),(R (R Z5790 u109 109) u114 114),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u126 Z2388 126),Z6777,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3722,Z7615,Z3722,Z3722⟩⟩,⟨⟨(R u80 Z691 80),(R Z5285 u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6881,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,⟨(R Z4058 u26 26),Z7809,(R Z4058 u26 26),(R Z4058 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4560 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1018 u92 92),(R Z5511 u32 32),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1987 7),Z6424,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z7179,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4950 u26 26) u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5645 u32 32) u60 60) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,Z6704,Z2189,Z2189⟩,⟨Z3491,Z7364,Z3491,Z3491⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5168 u20 20) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1498 u94 94),(R (R (R Z5823 u109 109) u114 114) u115 115),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6817,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3776,Z7656,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z745 71),(R Z5310 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1825 36),Z6056,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2755,Z6900,Z2755,Z2755⟩,⟨(R (R Z4166 u20 20) u114 114),Z7846,(R (R Z4166 u20 20) u114 114),(R (R Z4166 u20 20) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4610,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,Z5548,Z1058,Z1058⟩,⟨(R u71 Z2023 71),Z6476,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3047 121),Z7224,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5064 u20 20),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1220,(R (R Z5738 u114 114) u115 115),Z1220,Z1220⟩,⟨Z2237,Z6732,Z2237,Z2237⟩,⟨Z3551,Z7516,Z3551,Z3551⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R Z5200 u26 26) u109 109),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u80 Z1640 80),(R Z5848 u60 60),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2493 80),Z6848,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3823,Z7707,Z3823,Z3823⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5349 u26 26) u32 32),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u36 Z1844 36),Z6144,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2825,Z6963,Z2825,Z2825⟩,(R Z4222 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4682 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u54 54),Z5581,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z2077 u100 100),Z6580,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u63 Z3231 63),Z7262,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5086 u20 20) u26 26) u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),(R Z5764 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2269,Z6755,Z2269,Z2269⟩,⟨Z3668,Z7583,Z3668,Z3668⟩⟩,⟨⟨Z628,(R (R Z5239 u32 32) u109 109),Z628,Z628⟩,⟨(R u65 Z1704 65),Z5902,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2585 u54 54),Z6864,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3866,Z7782,Z3866,Z3866⟩⟩,⟨⟨(R u65 Z856 65),(R Z5378 u26 26),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u109 109),Z6216,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2878,Z7022,Z2878,Z2878⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4458 u32 32),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z5401 u26 26) u60 60),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1966,Z6356,Z1966,Z1966⟩,⟨(R Z2929 u128 128),Z7148,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z269,Z4933,Z269,Z269⟩,⟨(R u7 Z1141 7),(R Z5622 u32 32),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2163,Z6656,Z2163,Z2163⟩,⟨Z3384,Z7287,Z3384,Z3384⟩⟩,⟨⟨Z436,(R (R Z5142 u20 20) u114 114),Z436,Z436⟩,⟨Z1461,Z5798,Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z6799,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3738,Z7623,Z3738,Z3738⟩⟩,⟨⟨Z705,(R (R Z5290 u60 60) u109 109),Z705,Z705⟩,⟨Z1802,Z6008,Z1802,Z1802⟩,⟨(R (R Z2718 u100 100) u114 114),Z6887,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨(R Z4100 u114 114),Z7817,(R Z4100 u114 114),(R Z4100 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4570 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5515 u32 32) u114 114),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z6432,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),Z7184,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4981 u32 32),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1177,Z5710,Z1177,Z1177⟩,⟨(R Z2210 u59 59),Z6714,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3501,Z7383,Z3501,Z3501⟩⟩,⟨⟨(R Z492 u76 76),(R Z5175 u20 20),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u62 Z1520 62),(R (R Z5829 u109 109) u115 115),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2452 u127 127),Z6822,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3783,Z7662,Z3783,Z3783⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5334 u26 26) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1829 36),Z6080,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2766,Z6910,Z2766,Z2766⟩,(R Z4176 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4632 u109 109) u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1073,(R (R Z5561 u109 109) u115 115),Z1073,Z1073⟩,⟨(R u36 Z2036 36),Z6492,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7230,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5069 u20 20),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1224,(R Z5743 u115 115),Z1224,Z1224⟩,⟨Z2241,Z6739,Z2241,Z2241⟩,⟨Z3594,Z7533,Z3594,Z3594⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5204 u26 26),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u1 Z1666 1),(R (R (R Z5855 u60 60) u114 114) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6852,Z2507,Z2507⟩,⟨Z3827,Z7731,Z3827,Z3827⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5365 u26 26) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z6160,Z1885,Z1885⟩,⟨(R u63 Z2833 63),Z6975,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4246 u60 60)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4694 u115 115),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1108,(R Z5599 u32 32),Z1108,Z1108⟩,⟨(R Z2082 u100 100),Z6596,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7266,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5110 u20 20) u115 115),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1280 121),Z5771,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6759,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3677,Z7601,Z3677,Z3677⟩⟩,⟨⟨(R Z650 u109 109),(R Z5243 u32 32),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u36 Z1723 36),Z5930,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2623,Z6869,Z2623,Z2623⟩,⟨Z3875,Z7787,Z3875,Z3875⟩⟩,⟨⟨Z892,(R Z5383 u26 26),Z892,Z892⟩,⟨Z1925,Z6240,Z1925,Z1925⟩,⟨(R (R Z2899 u54 54) u64 64),Z7044,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4520,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1002,(R (R (R Z5406 u26 26) u60 60) u114 114),Z1002,Z1002⟩,⟨Z1973,Z6380,Z1973,Z1973⟩,⟨(R u57 Z2947 57),Z7156,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z293,(R Z4942 u26 26),Z293,Z293⟩,⟨(R u7 Z1148 7),(R (R Z5628 u32 32) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2175,Z6672,Z2175,Z2175⟩,⟨Z3390,Z7314,Z3390,Z3390⟩⟩,⟨⟨Z472,(R (R Z5149 u20 20) u109 109),Z472,Z472⟩,⟨(R Z1471 u61 61),(R Z5807 u115 115),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 Z2404 63),Z6809,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3756,Z7628,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5298 u114 114) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6024,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6892,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4126 u20 20) u26 26),Z7825,(R (R Z4126 u20 20) u26 26),(R (R Z4126 u20 20) u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4590 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R (R Z5519 u32 32) u60 60),Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z6448,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z7210,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5048 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5714,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2217,Z6720,Z2217,Z2217⟩,⟨Z3519,Z7492,Z3519,Z3519⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z5184 u20 20) u115 115),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1581,(R (R Z5835 u60 60) u109 109),Z1581,Z1581⟩,⟨(R (R Z2476 u16 16) u46 46),Z6827,(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,⟨Z3789,Z7674,Z3789,Z3789⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5341 u26 26) u32 32),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u36 Z1833 36),Z6100,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2771,Z6919,Z2771,Z2771⟩,Z4197⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4650 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,Z5568,Z1077,Z1077⟩,⟨(R u36 Z2047 36),Z6512,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7240,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5078 u20 20) u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1229,(R Z5750 u60 60),Z1229,Z1229⟩,⟨(R u12 Z2246 12),Z6743,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3641,Z7552,Z3641,Z3641⟩⟩,⟨⟨Z609,Z5226,Z609,Z609⟩,⟨(R u65 Z1689 65),(R Z5863 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z6856,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3831,Z7772,Z3831,Z3831⟩⟩,⟨⟨(R u65 Z840 65),(R Z5369 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1895,Z6184,Z1895,Z1895⟩,⟨Z2854,Z6983,Z2854,Z2854⟩,(R Z4274 u26 26)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4722 u60 60),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1118,(R Z5605 u32 32),Z1118,Z1118⟩,⟨(R u57 Z2095 57),Z6612,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,Z7270,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5117 u20 20) u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1339 u94 94),(R Z5776 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2308,Z6763,Z2308,Z2308⟩,⟨Z3708,Z7605,Z3708,Z3708⟩⟩,⟨⟨Z658,(R Z5266 u60 60),Z658,Z658⟩,⟨Z1737,Z5956,Z1737,Z1737⟩,⟨(R Z2635 u59 59),Z6873,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3879,Z7793,Z3879,Z3879⟩⟩,⟨⟨Z907,(R Z5387 u26 26),Z907,Z907⟩,⟨(R (R Z1945 u46 46) u54 54),Z6252,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2905,Z7048,Z2905,Z2905⟩,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4540,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,(R Z5412 u26 26),Z1009,Z1009⟩,⟨Z1977,Z6404,Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z7167,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z297,(R (R Z4946 u26 26) u114 114),Z297,Z297⟩,⟨(R u71 Z1163 71),(R (R Z5640 u32 32) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2185,Z6688,Z2185,Z2185⟩,⟨Z3446,Z7330,Z3446,Z3446⟩⟩,⟨⟨Z484,(R (R Z5160 u20 20) u115 115),Z484,Z484⟩,⟨Z1487,(R Z5814 u60 60),Z1487,Z1487⟩,⟨(R u63 Z2417 63),Z6813,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3761,Z7639,Z3761,Z3761⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5303 u115 115),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u36 Z1821 36),Z6036,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2746,Z6896,Z2746,Z2746⟩,⟨(R Z4146 u20 20),Z7834,(R Z4146 u20 20),(R Z4146 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4598 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,Z5538,Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z6464,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7219,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5059 u20 20),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1212,(R Z5728 u109 109),Z1212,Z1212⟩,⟨Z2224,Z6725,Z2224,Z2224⟩,⟨Z3534,Z7506,Z3534,Z3534⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5195 u26 26) u32 32),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5841 u60 60) u114 114),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2485,Z6833,Z2485,Z2485⟩,⟨Z3806,Z7697,Z3806,Z3806⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5345 u26 26) u32 32),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u36 Z1837 36),Z6124,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u126 Z2812 126),Z6950,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4212⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4666 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5575 u60 60) u114 114),Z1082,Z1082⟩,⟨Z2059,Z6528,Z2059,Z2059⟩,⟨(R u126 Z3198 126),Z7257,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5082 u20 20) u26 26) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1233,Z5757,Z1233,Z1233⟩,⟨(R u36 Z2253 36),Z6748,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3651,Z7572,Z3651,Z3651⟩⟩,⟨⟨Z621,Z5231,Z621,Z621⟩,⟨(R u65 Z1698 65),Z5874,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6860,Z2576,Z2576⟩,⟨Z3839,Z7777,Z3839,Z3839⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5374 u26 26) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z6204,Z1903,Z1903⟩,⟨(R Z2874 u115 115),Z7001,(R Z2874 u115 115),(R Z2874 u115 115)⟩,(R (R Z4308 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4907 u20 20),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5611 u32 32) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),Z6624,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3335,Z7276,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5122 u20 20) u32 32) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R (R Z5781 u60 60) u115 115),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6772,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3716,Z7609,Z3716,Z3716⟩⟩,⟨⟨(R u80 Z679 80),Z5274,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1760 u100 100),Z5976,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u36 Z2669 36),Z6877,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3883,Z7800,Z3883,Z3883⟩⟩,⟨⟨(R Z915 u114 114),(R (R (R Z5392 u26 26) u109 109) u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1952,Z6270,Z1952,Z1952⟩,⟨Z2914,Z7101,Z2914,Z2914⟩,(R Z4434 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4450 u32 32) u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u115 115),(R (R Z5398 u26 26) u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1961,Z6288,Z1961,Z1961⟩,⟨(R Z2925 u128 128),Z7145,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z247,(R Z4924 u32 32),Z247,Z247⟩,⟨(R u7 Z1135 7),(R (R Z5617 u32 32) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2160,Z6644,Z2160,Z2160⟩,⟨Z3376,Z7283,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z427 65),(R Z5139 u20 20),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5791 u109 109) u115 115),Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z6794,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3733,Z7618,Z3733,Z3733⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5286 u109 109) u114 114),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u36 Z1768 36),Z6000,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6883,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,⟨Z4068,Z7810,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4562,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1020 u92 92),(R Z5512 u32 32),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1990 7),Z6426,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7180,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4966 u32 32),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5647 u32 32),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,Z6708,Z2198,Z2198⟩,⟨Z3496,Z7367,Z3496,Z3496⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5169 u20 20) u109 109),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1499,(R (R Z5824 u109 109) u114 114),Z1499,Z1499⟩,⟨(R Z2449 u109 109),Z6818,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3778,Z7658,Z3778,Z3778⟩⟩,⟨⟨(R u71 Z746 71),(R Z5330 u26 26),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1826 36),Z6060,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2757,Z6901,Z2757,Z2757⟩,⟨(R (R Z4170 u20 20) u115 115),Z7847,(R (R Z4170 u20 20) u115 115),(R (R Z4170 u20 20) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4614 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,(R Z5549 u60 60),Z1067,Z1067⟩,⟨Z2024,Z6480,Z2024,Z2024⟩,⟨(R (R (R Z3069 u91 91) u115 115) u127 127),Z7225,(R (R (R Z3069 u91 91) u115 115) u127 127),(R (R (R Z3069 u91 91) u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5065 u20 20) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1221,(R Z5739 u114 114),Z1221,Z1221⟩,⟨Z2238,Z6735,Z2238,Z2238⟩,⟨Z3589,Z7518,Z3589,Z3589⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5201 u26 26),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5850 u60 60),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u80 Z2495 80),Z6849,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3824,Z7708,Z3824,Z3824⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z5350 u26 26) u32 32) u60 60),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨Z2826,Z6965,Z2826,Z2826⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4686 u60 60) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R Z5582 u60 60),Z1103,Z1103⟩,⟨(R Z2078 u100 100),Z6584,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7263,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5102 u20 20) u32 32),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1270 121),(R (R Z5766 u60 60) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2271,Z6756,Z2271,Z2271⟩,⟨Z3670,Z7597,Z3670,Z3670⟩⟩,⟨⟨Z646,(R Z5240 u32 32),Z646,Z646⟩,⟨Z1706,Z5910,Z1706,Z1706⟩,⟨(R Z2586 u54 54),Z6865,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3868,Z7783,Z3868,Z3868⟩⟩,⟨⟨Z864,(R Z5379 u26 26),Z864,Z864⟩,⟨(R Z1922 u109 109),Z6220,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2884,Z7026,Z2884,Z2884⟩,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4462 u32 32) u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z997,(R (R (R Z5403 u26 26) u114 114) u115 115),Z997,Z997⟩,⟨Z1969,Z6360,Z1969,Z1969⟩,⟨(R Z2930 u128 128),Z7150,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z270,(R Z4938 u26 26),Z270,Z270⟩,⟨(R u7 Z1143 7),(R (R Z5623 u32 32) u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,Z6660,Z2166,Z2166⟩,⟨Z3385,Z7288,Z3385,Z3385⟩⟩,⟨⟨Z440,(R Z5144 u20 20),Z440,Z440⟩,⟨Z1464,(R Z5800 u60 60),Z1464,Z1464⟩,⟨(R Z2396 u109 109),Z6800,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3739,Z7624,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z716 7),(R Z5292 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1813 u100 100),Z6012,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2719,Z6888,Z2719,Z2719⟩,⟨Z4108,Z7822,Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4578,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z5516 u32 32) u115 115),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z6436,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),Z7185,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5010 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R Z5711 u114 114),Z1182,Z1182⟩,⟨(R Z2212 u59 59),Z6717,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3505,Z7384,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5176 u20 20) u60 60),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1553,(R (R (R Z5830 u60 60) u109 109) u115 115),Z1553,Z1553⟩,⟨(R (R Z2453 u109 109) u127 127),Z6823,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3784,Z7665,Z3784,Z3784⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5335 u26 26) u115 115),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u36 Z1830 36),Z6084,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2767,Z6911,Z2767,Z2767⟩,(R Z4180 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4633 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,(R Z5562 u109 109),Z1074,Z1074⟩,⟨(R u36 Z2041 36),Z6500,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z3121 u92 92),Z7232,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5071 u20 20) u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1225,(R Z5744 u115 115),Z1225,Z1225⟩,⟨Z2242,Z6740,Z2242,Z2242⟩,⟨Z3596,Z7535,Z3596,Z3596⟩⟩,⟨⟨Z599,(R (R Z5206 u26 26) u60 60),Z599,Z599⟩,⟨(R u1 Z1672 1),(R Z5857 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6853,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3828,Z7769,Z3828,Z3828⟩⟩,⟨⟨(R u1 Z823 1),(R Z5366 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,Z6168,Z1888,Z1888⟩,⟨(R u63 Z2836 63),Z6976,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4702 u60 60) u115 115),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1109,(R (R Z5600 u32 32) u109 109),Z1109,Z1109⟩,⟨Z2083,Z6600,Z2083,Z2083⟩,⟨Z3318,Z7267,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5111 u20 20),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1322,(R Z5772 u60 60),Z1322,Z1322⟩,⟨(R (R Z2292 u76 76) u100 100),Z6760,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3689,Z7602,Z3689,Z3689⟩⟩,⟨⟨(R Z651 u109 109),(R Z5244 u32 32),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u36 Z1724 36),Z5934,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2629,Z6870,Z2629,Z2629⟩,⟨Z3876,Z7789,Z3876,Z3876⟩⟩,⟨⟨Z895,(R (R Z5384 u26 26) u114 114),Z895,Z895⟩,⟨Z1928,Z6244,Z1928,Z1928⟩,⟨(R (R Z2900 u54 54) u64 64),Z7045,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4404 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4524 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,(R (R Z5408 u26 26) u115 115),Z1003,Z1003⟩,⟨Z1974,Z6384,Z1974,Z1974⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7158,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z294,(R Z4943 u26 26),Z294,Z294⟩,⟨(R u7 Z1149 7),(R (R Z5629 u32 32) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z6676,Z2177,Z2177⟩,⟨Z3415,Z7320,Z3415,Z3415⟩⟩,⟨⟨Z473,(R Z5150 u20 20),Z473,Z473⟩,⟨(R Z1472 u61 61),(R (R Z5809 u60 60) u115 115),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2407 63),Z6810,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3758,Z7630,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z723 7),(R Z5299 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u115 115),Z6028,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6893,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4136 u20 20),Z7827,(R Z4136 u20 20),(R Z4136 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4592 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R Z5534 u109 109),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z6452,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2964 121),Z7212,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z320 71),Z5051,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u20 20),(R Z5715 u60 60),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2220,Z6722,Z2220,Z2220⟩,⟨Z3521,Z7495,Z3521,Z3521⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R (R Z5185 u20 20) u60 60) u115 115),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1582,(R (R Z5838 u114 114) u115 115),Z1582,Z1582⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6828,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3801,Z7675,Z3801,Z3801⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5342 u26 26) u32 32),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u36 Z1834 36),Z6104,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u126 Z2800 126),Z6920,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4654 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1078,Z5569,Z1078,Z1078⟩,⟨(R u36 Z2048 36),Z6516,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u62 Z3190 62),Z7241,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5079 u20 20) u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1230,(R Z5753 u109 109),Z1230,Z1230⟩,⟨(R u36 Z2247 36),Z6744,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3644,Z7554,Z3644,Z3644⟩⟩,⟨⟨Z615,(R Z5227 u109 109),Z615,Z615⟩,⟨(R u65 Z1692 65),(R (R Z5864 u60 60) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z6857,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3833,Z7774,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z843 65),(R Z5370 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,Z6188,Z1897,Z1897⟩,⟨Z2855,Z6986,Z2855,Z2855⟩,(R Z4278 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4724 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R (R Z5606 u32 32) u60 60),Z1121,Z1121⟩,⟨(R u121 Z2112 121),Z6614,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3322,Z7273,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5118 u20 20) u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5777 u60 60) u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2310,Z6766,Z2310,Z2310⟩,⟨Z3710,Z7606,Z3710,Z3710⟩⟩,⟨⟨Z660,Z5268,Z660,Z660⟩,⟨Z1743,Z5960,Z1743,Z1743⟩,⟨(R Z2637 u59 59),Z6874,(R Z2637 u59 59),(R Z2637 u59 59)⟩,⟨Z3880,Z7796,Z3880,Z3880⟩⟩,⟨⟨(R Z912 u114 114),(R (R Z5388 u26 26) u60 60),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6260,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2908,Z7049,Z2908,Z2908⟩,(R Z4416 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4546 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1012,(R (R Z5413 u26 26) u60 60),Z1012,Z1012⟩,⟨(R u7 Z1981 7),Z6408,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z7169,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z298,(R (R Z4947 u26 26) u115 115),Z298,Z298⟩,⟨(R u71 Z1165 71),(R (R (R Z5641 u32 32) u60 60) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2186,Z6692,Z2186,Z2186⟩,⟨Z3449,Z7334,Z3449,Z3449⟩⟩,⟨⟨Z485,(R (R Z5163 u20 20) u60 60),Z485,Z485⟩,⟨(R Z1495 u94 94),(R (R Z5818 u109 109) u115 115),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2423,Z6814,Z2423,Z2423⟩,⟨Z3762,Z7641,Z3762,Z3762⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5304 u115 115),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u36 Z1822 36),Z6040,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2748,Z6897,Z2748,Z2748⟩,⟨(R Z4150 u20 20),Z7836,(R Z4150 u20 20),(R Z4150 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4602 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1053,(R Z5540 u60 60),Z1053,Z1053⟩,⟨(R u71 Z2019 71),Z6468,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7220,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5060 u20 20) u32 32),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1213,(R (R Z5730 u60 60) u109 109),Z1213,Z1213⟩,⟨Z2232,Z6726,Z2232,Z2232⟩,⟨Z3545,Z7508,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z550 12),(R Z5197 u26 26),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1603 u127 127),(R Z5843 u115 115),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u80 Z2487 80),Z6834,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3808,Z7699,Z3808,Z3808⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R Z5346 u26 26) u32 32) u114 114),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u36 Z1838 36),Z6128,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u126 Z2813 126),Z6953,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4216⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4668 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1087,(R Z5577 u115 115),Z1087,Z1087⟩,⟨Z2064,Z6532,Z2064,Z2064⟩,⟨(R u126 Z3204 126),Z7258,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5083 u20 20) u26 26) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1234,Z5758,Z1234,Z1234⟩,⟨(R u12 Z2255 12),Z6751,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3653,Z7573,Z3653,Z3653⟩⟩,⟨⟨Z623,(R Z5233 u60 60),Z623,Z623⟩,⟨(R u65 Z1700 65),Z5878,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u54 54),Z6861,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3840,Z7778,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z851 65),(R Z5375 u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1909,Z6208,Z1909,Z1909⟩,⟨(R Z2875 u127 127),Z7003,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4370 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4908 u20 20) u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5612 u32 32) u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2131 u109 109),Z6628,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3341,Z7277,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5123 u20 20) u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5783,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6773,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3718,Z7612,Z3718,Z3718⟩⟩,⟨⟨(R u80 Z680 80),(R Z5275 u60 60),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5980,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u36 Z2672 36),Z6878,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3884,Z7801,Z3884,Z3884⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z5393 u26 26) u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1953,Z6272,Z1953,Z1953⟩,⟨Z2916,Z7112,Z2916,Z2916⟩,(R Z4436 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4453 u32 32),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z967 u91 91) u115 115),(R Z5399 u26 26),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1962,Z6292,Z1962,Z1962⟩,⟨(R Z2926 u128 128),Z7146,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z267,(R Z4929 u109 109),Z267,Z267⟩,⟨(R u7 Z1137 7),(R (R Z5619 u32 32) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2161 u46 46),Z6648,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3378,Z7284,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5140 u20 20) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1453,(R (R Z5794 u60 60) u109 109),Z1453,Z1453⟩,⟨(R u126 Z2391 126),Z6795,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3735,Z7619,Z3735,Z3735⟩⟩,⟨⟨Z696,(R (R Z5287 u109 109) u115 115),Z696,Z696⟩,⟨(R u36 Z1773 36),Z6004,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z6884,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,⟨Z4084,Z7813,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1021 u92 92),(R (R Z5513 u32 32) u109 109),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1992 7),Z6428,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7181,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4975,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R (R Z5648 u32 32) u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,Z6712,Z2200,Z2200⟩,⟨Z3498,Z7371,Z3498,Z3498⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5170 u20 20) u60 60) u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u62 Z1509 62),(R (R (R Z5826 u60 60) u109 109) u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6820,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3780,Z7659,Z3780,Z3780⟩⟩,⟨⟨(R u71 Z748 71),(R Z5331 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1827 36),Z6068,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2758,Z6908,Z2758,Z2758⟩,⟨(R (R Z4172 u20 20) u115 115),Z7849,(R (R Z4172 u20 20) u115 115),(R (R Z4172 u20 20) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4624 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,(R Z5551 u109 109),Z1070,Z1070⟩,⟨Z2030,Z6484,Z2030,Z2030⟩,⟨Z3105,Z7226,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z330 71),(R Z5066 u20 20),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R Z5740 u114 114),Z1222,Z1222⟩,⟨Z2239,Z6736,Z2239,Z2239⟩,⟨Z3591,Z7520,Z3591,Z3591⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5202 u26 26) u114 114),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1659,(R (R Z5853 u114 114) u115 115),Z1659,Z1659⟩,⟨(R u80 Z2498 80),Z6850,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3825,Z7718,Z3825,Z3825⟩⟩,⟨⟨Z811,(R Z5363 u26 26),Z811,Z811⟩,⟨Z1876,Z6148,Z1876,Z1876⟩,⟨(R u63 Z2827 63),Z6966,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4236 u115 115)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z4688 u60 60) u114 114),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1105,(R Z5584 u60 60),Z1105,Z1105⟩,⟨(R Z2079 u100 100),Z6588,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7264,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5104 u20 20),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R Z5768 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2274,Z6757,Z2274,Z2274⟩,⟨Z3672,Z7598,Z3672,Z3672⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5241 u32 32) u114 114),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1712,Z5918,Z1712,Z1712⟩,⟨Z2619,Z6866,Z2619,Z2619⟩,⟨Z3873,Z7784,Z3873,Z3873⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5380 u26 26) u60 60),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1923 u109 109),Z6224,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2885,Z7030,Z2885,Z2885⟩,(R Z4390 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4514,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R (R Z5404 u26 26) u114 114),Z999,Z999⟩,⟨Z1971,Z6368,Z1971,Z1971⟩,⟨(R u57 Z2945 57),Z7153,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,(R (R Z4939 u26 26) u32 32),Z288,Z288⟩,⟨(R u7 Z1145 7),(R (R (R Z5626 u32 32) u109 109) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2167,Z6664,Z2167,Z2167⟩,⟨Z3386,Z7289,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z453 12),(R Z5145 u20 20),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1469 u61 61),(R Z5803 u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2401,Z6801,Z2401,Z2401⟩,⟨Z3752,Z7625,Z3752,Z3752⟩⟩,⟨⟨(R u7 Z719 7),Z5294,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6016,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2735,Z6889,Z2735,Z2735⟩,⟨(R Z4114 u60 60),Z7823,(R Z4114 u60 60),(R Z4114 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4582 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1034,(R Z5517 u32 32),Z1034,Z1034⟩,⟨(R u7 Z1997 7),Z6440,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7202,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5043 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1198,(R Z5712 u115 115),Z1198,Z1198⟩,⟨(R Z2213 u59 59),Z6718,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3506,Z7385,Z3506,Z3506⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R (R (R Z5181 u20 20) u60 60) u114 114),(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5832 u109 109),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2454,Z6824,Z2454,Z2454⟩,⟨Z3786,Z7667,Z3786,Z3786⟩⟩,⟨⟨(R u80 Z788 80),(R Z5336 u26 26),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u36 Z1831 36),Z6088,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2769,Z6912,Z2769,Z2769⟩,(R (R Z4182 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4636 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,(R Z5563 u109 109),Z1075,Z1075⟩,⟨(R u36 Z2042 36),Z6504,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7233,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z334,(R (R (R Z5075 u20 20) u26 26) u32 32),Z334,Z334⟩,⟨Z1226,(R (R Z5745 u60 60) u115 115),Z1226,Z1226⟩,⟨Z2243,Z6741,Z2243,Z2243⟩,⟨Z3613,Z7538,Z3613,Z3613⟩⟩,⟨⟨Z602,(R Z5222 u32 32),Z602,Z602⟩,⟨(R u1 Z1677 1),(R (R Z5858 u60 60) u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2512 57),Z6854,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3829,Z7770,Z3829,Z3829⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5367 u26 26) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1893,Z6172,Z1893,Z1893⟩,⟨(R u63 Z2839 63),Z6978,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4260 u26 26)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4704 u60 60) u115 115),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1114,(R (R Z5602 u32 32) u114 114),Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z6604,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,Z7268,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z370 71),(R Z5112 u20 20),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5774 u114 114) u115 115),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6761,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3696,Z7603,Z3696,Z3696⟩⟩,⟨⟨Z652,(R Z5262 u114 114),Z652,Z652⟩,⟨(R u36 Z1726 36),Z5942,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2632,Z6871,Z2632,Z2632⟩,⟨Z3877,Z7790,Z3877,Z3877⟩⟩,⟨⟨Z901,(R (R Z5385 u26 26) u115 115),Z901,Z901⟩,⟨Z1931,Z6245,Z1931,Z1931⟩,⟨(R (R Z2902 u54 54) u64 64),Z7046,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4528,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,(R (R Z5409 u26 26) u115 115),Z1006,Z1006⟩,⟨Z1975,Z6392,Z1975,Z1975⟩,⟨(R u121 Z2949 121),Z7159,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z295,(R (R Z4944 u26 26) u109 109),Z295,Z295⟩,⟨(R u71 Z1158 71),(R (R (R Z5630 u32 32) u60 60) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,Z6680,Z2180,Z2180⟩,⟨Z3441,Z7326,Z3441,Z3441⟩⟩,⟨⟨Z476,(R (R Z5151 u20 20) u114 114),Z476,Z476⟩,⟨Z1484,Z5811,Z1484,Z1484⟩,⟨(R u63 Z2411 63),Z6811,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3759,Z7634,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z725 7),(R Z5300 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1819 36),Z6030,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6894,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4138 u20 20) u32 32),Z7828,(R (R Z4138 u20 20) u32 32),(R (R Z4138 u20 20) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4594,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1047,(R Z5536 u114 114),Z1047,Z1047⟩,⟨(R u71 Z2013 71),Z6457,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2965,Z7215,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z321 71),(R Z5052 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5717 u109 109),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2222,Z6723,Z2222,Z2222⟩,⟨Z3522,Z7496,Z3522,Z3522⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z5187 u20 20),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R Z1600 u91 91),(R Z5839 u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6831,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3803,Z7676,Z3803,Z3803⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5343 u26 26) u32 32),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1835 36),Z6108,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u126 Z2806 126),Z6923,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4201 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4660,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5572 u114 114) u115 115),Z1079,Z1079⟩,⟨Z2054,Z6520,Z2054,Z2054⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7242,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5080 u20 20) u26 26) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1231,Z5754,Z1231,Z1231⟩,⟨(R u12 Z2249 12),Z6745,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3645,Z7565,Z3645,Z3645⟩⟩,⟨⟨Z618,(R Z5229 u114 114),Z618,Z618⟩,⟨(R u65 Z1694 65),(R (R Z5866 u60 60) u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6858,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3835,Z7775,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5371 u26 26) u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,Z6192,Z1898,Z1898⟩,⟨(R (R Z2872 u115 115) u127 127),Z6988,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩,(R Z4280 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4904 u20 20),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5608 u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),Z6616,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z7274,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5119 u20 20) u32 32) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 (R u27 Z1342 27) 28),(R Z5779 u115 115),(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨Z2313,Z6770,Z2313,Z2313⟩,⟨Z3712,Z7607,Z3712,Z3712⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5270,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1756,Z5964,Z1756,Z1756⟩,⟨Z2666,Z6875,Z2666,Z2666⟩,⟨Z3881,Z7798,Z3881,Z3881⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z5390 u26 26) u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6264,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2910,Z7062,Z2910,Z2910⟩,(R Z4426 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4548 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1015,(R (R Z5415 u26 26) u60 60),Z1015,Z1015⟩,⟨(R u7 Z1984 7),Z6416,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z7172,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4948 u26 26),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R (R Z5643 u32 32) u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,Z6696,Z2187,Z2187⟩,⟨Z3454,Z7337,Z3454,Z3454⟩⟩,⟨⟨Z486,(R (R (R Z5166 u20 20) u109 109) u114 114),Z486,Z486⟩,⟨(R Z1496 u94 94),(R Z5819 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2432,Z6815,Z2432,Z2432⟩,⟨Z3763,Z7652,Z3763,Z3763⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5305 u60 60) u115 115),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u36 Z1823 36),Z6048,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2749,Z6898,Z2749,Z2749⟩,⟨(R Z4154 u20 20),Z7841,(R Z4154 u20 20),(R Z4154 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4603 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1054,Z5544,Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z6470,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7221,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5062 u20 20),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1217,(R Z5732 u114 114),Z1217,Z1217⟩,⟨Z2233,Z6727,Z2233,Z2233⟩,⟨Z3546,Z7510,Z3546,Z3546⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5198 u26 26),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5844 u115 115),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u80 Z2489 80),Z6835,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3820,Z7701,Z3820,Z3820⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z5347 u26 26) u32 32) u115 115),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u36 Z1839 36),Z6136,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u126 Z2818 126),Z6955,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4220⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4674 u114 114) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5578 u115 115),Z1088,Z1088⟩,⟨Z2070,Z6572,Z2070,Z2070⟩,⟨(R u126 Z3207 126),Z7259,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5084 u20 20) u26 26),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1235,(R Z5759 u60 60),Z1235,Z1235⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6752,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3658,Z7576,Z3658,Z3658⟩⟩,⟨⟨Z625,(R Z5236 u32 32),Z625,Z625⟩,⟨(R u65 Z1701 65),Z5890,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2582 u54 54),Z6862,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3854,Z7780,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5376 u26 26) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u109 109),Z6212,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2876 u115 115) u127 127),Z7008,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩,(R Z4372 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4910 u20 20),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5613 u32 32),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,Z6632,Z2136,Z2136⟩,⟨Z3372,Z7278,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5124 u20 20) u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5784 u60 60),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6774,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3719,Z7613,Z3719,Z3719⟩⟩,⟨⟨Z683,Z5278,Z683,Z683⟩,⟨(R (R Z1762 u100 100) u114 114),Z5984,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u36 Z2678 36),Z6879,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3885,Z7806,Z3885,Z3885⟩⟩,⟨⟨Z917,(R (R Z5394 u26 26) u109 109),Z917,Z917⟩,⟨Z1954,Z6276,Z1954,Z1954⟩,⟨Z2917,Z7122,Z2917,Z2917⟩,(R (R Z4440 u32 32) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4454 u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z968 u91 91) u115 115),(R Z5400 u26 26),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1963,Z6352,Z1963,Z1963⟩,⟨(R Z2928 u128 128),Z7147,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z268,(R Z4932 u115 115),Z268,Z268⟩,⟨(R u7 Z1139 7),(R Z5621 u32 32),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2162 u46 46),Z6652,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3382,Z7285,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z430 65),(R Z5141 u20 20),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1455,(R Z5797 u115 115),Z1455,Z1455⟩,⟨(R u126 Z2393 126),Z6798,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3737,Z7621,Z3737,Z3737⟩⟩,⟨⟨(R Z703 u94 94),(R Z5288 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1791,Z6006,Z1791,Z1791⟩,⟨(R (R Z2717 u100 100) u115 115),Z6885,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z4088,Z7816,Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4566 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1022 u92 92),(R Z5514 u32 32),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1993 7),Z6429,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),Z7183,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4980 u32 32),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1175 71),(R (R Z5650 u32 32) u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z6713,Z2207,Z2207⟩,⟨Z3500,Z7377,Z3500,Z3500⟩⟩,⟨⟨Z491,(R Z5174 u20 20),Z491,Z491⟩,⟨(R u62 Z1510 62),(R (R Z5828 u109 109) u115 115),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6821,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3782,Z7661,Z3782,Z3782⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5332 u26 26) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1828 36),Z6076,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2761,Z6909,Z2761,Z2761⟩,(R Z4174 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4630 u109 109) u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,(R (R Z5560 u109 109) u114 114),Z1072,Z1072⟩,⟨(R u36 Z2031 36),Z6488,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7229,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5068 u20 20) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1223,(R (R Z5741 u60 60) u114 114),Z1223,Z1223⟩,⟨Z2240,Z6737,Z2240,Z2240⟩,⟨Z3593,Z7531,Z3593,Z3593⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R (R Z5203 u26 26) u115 115),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u1 Z1663 1),(R (R Z5854 u114 114) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u128 128),Z6851,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3826,Z7723,Z3826,Z3826⟩⟩,⟨⟨(R u1 Z814 1),(R Z5364 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z6152,Z1879,Z1879⟩,⟨(R u63 Z2830 63),Z6973,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4240⟩⟩,⟨⟨⟨Z179,(R Z4693 u115 115),Z179,Z179⟩,⟨Z1106,(R Z5598 u32 32),Z1106,Z1106⟩,⟨(R Z2081 u100 100),Z6592,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7265,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5108 u20 20),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),Z5770,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,Z6758,Z2280,Z2280⟩,⟨Z3675,Z7599,Z3675,Z3675⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5242 u32 32) u115 115),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1720,Z5926,Z1720,Z1720⟩,⟨Z2620,Z6867,Z2620,Z2620⟩,⟨Z3874,Z7785,Z3874,Z3874⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5382 u26 26) u109 109),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1924,Z6232,Z1924,Z1924⟩,⟨Z2888,Z7037,Z2888,Z2888⟩,(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4516,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,(R (R Z5405 u26 26) u114 114),Z1000,Z1000⟩,⟨Z1972,Z6376,Z1972,Z1972⟩,⟨(R u57 Z2946 57),Z7154,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,(R Z4941 u26 26),Z289,Z289⟩,⟨(R u7 Z1146 7),(R (R (R Z5627 u32 32) u109 109) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2173,Z6668,Z2173,Z2173⟩,⟨Z3388,Z7292,Z3388,Z3388⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z5146 u20 20) u60 60),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R Z1470 u61 61),(R (R Z5805 u60 60) u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2402,Z6806,Z2402,Z2402⟩,⟨Z3754,Z7627,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z720 7),Z5295,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6020,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2738,Z6890,Z2738,Z2738⟩,⟨(R Z4116 u60 60),Z7824,(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4584 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R Z5518 u32 32),Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z6444,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7206,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5047 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5713,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2214 u59 59),Z6719,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3517,Z7386,Z3517,Z3517⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5183 u20 20) u115 115),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u63 Z1569 63),(R (R Z5833 u60 60) u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6825,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3787,Z7673,Z3787,Z3787⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5338 u26 26) u60 60),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u36 Z1832 36),Z6092,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2770,Z6913,Z2770,Z2770⟩,(R (R Z4184 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4644 u60 60) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5566 u114 114),Z1076,Z1076⟩,⟨Z2044,Z6508,Z2044,Z2044⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7235,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5077 u20 20) u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1228,(R Z5748 u60 60),Z1228,Z1228⟩,⟨(R u36 Z2244 36),Z6742,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3620,Z7541,Z3620,Z3620⟩⟩,⟨⟨Z606,Z5224,Z606,Z606⟩,⟨(R u1 Z1678 1),(R (R Z5860 u60 60) u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),Z6855,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3830,Z7771,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5368 u26 26) u115 115),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1894,Z6180,Z1894,Z1894⟩,⟨Z2848,Z6980,Z2848,Z2848⟩,(R (R Z4262 u26 26) u32 32)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4716 u60 60),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1115,(R Z5604 u32 32),Z1115,Z1115⟩,⟨(R u57 Z2089 57),Z6608,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,Z7269,Z3320,Z3320⟩⟩,⟨⟨Z387,(R (R Z5116 u20 20) u32 32),Z387,Z387⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5775 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6762,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3707,Z7604,Z3707,Z3707⟩⟩,⟨⟨Z657,Z5264,Z657,Z657⟩,⟨Z1729,Z5950,Z1729,Z1729⟩,⟨(R Z2634 u59 59),Z6872,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3878,Z7792,Z3878,Z3878⟩⟩,⟨⟨Z904,(R Z5386 u26 26),Z904,Z904⟩,⟨Z1937,Z6248,Z1937,Z1937⟩,⟨(R (R Z2904 u54 54) u64 64),Z7047,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4530 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,(R (R (R Z5410 u26 26) u60 60) u115 115),Z1008,Z1008⟩,⟨Z1976,Z6400,Z1976,Z1976⟩,⟨(R u121 Z2950 121),Z7165,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z296,(R Z4945 u26 26),Z296,Z296⟩,⟨(R u71 Z1161 71),(R (R Z5639 u32 32) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2183,Z6684,Z2183,Z2183⟩,⟨Z3443,Z7329,Z3443,Z3443⟩⟩,⟨⟨Z483,(R (R Z5155 u20 20) u60 60),Z483,Z483⟩,⟨Z1485,(R Z5812 u60 60),Z1485,Z1485⟩,⟨(R u63 Z2413 63),Z6812,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3760,Z7637,Z3760,Z3760⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5301 u60 60) u114 114),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u36 Z1820 36),Z6032,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6895,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4140 u20 20) u32 32),Z7830,(R (R Z4140 u20 20) u32 32),(R (R Z4140 u20 20) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R Z5537 u115 115),Z1049,Z1049⟩,⟨(R u71 Z2016 71),Z6460,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7218,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5057 u20 20) u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1209,(R Z5723 u60 60),Z1209,Z1209⟩,⟨Z2223,Z6724,Z2223,Z2223⟩,⟨Z3524,Z7503,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5190 u20 20) u60 60),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5840 u114 114),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6832,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3805,Z7686,Z3805,Z3805⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5344 u26 26) u32 32) u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1836 36),Z6120,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2807 126),Z6926,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4202 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4662,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1081,(R Z5574 u114 114),Z1081,Z1081⟩,⟨Z2058,Z6524,Z2058,Z2058⟩,⟨(R u126 Z3197 126),Z7244,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5081 u20 20) u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1232,(R Z5756 u115 115),Z1232,Z1232⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6746,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3649,Z7569,Z3649,Z3649⟩⟩,⟨⟨Z620,(R Z5230 u115 115),Z620,Z620⟩,⟨(R u65 Z1695 65),(R Z5869 u60 60),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2563,Z6859,Z2563,Z2563⟩,⟨Z3837,Z7776,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z847 65),(R Z5373 u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,Z6200,Z1900,Z1900⟩,⟨(R (R Z2873 u115 115) u127 127),Z6990,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩,(R (R Z4306 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4905 u20 20) u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z5609 u32 32) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),Z6620,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3331,Z7275,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5120 u20 20) u32 32),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5780 u115 115),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6771,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3713,Z7608,Z3713,Z3713⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z5271 u114 114),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5968,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2667,Z6876,Z2667,Z2667⟩,⟨Z3882,Z7799,Z3882,Z3882⟩⟩,⟨⟨(R Z914 u114 114),(R (R (R Z5391 u26 26) u109 109) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1951,Z6268,Z1951,Z1951⟩,⟨Z2911,Z7089,Z2911,Z2911⟩,(R Z4430 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4556,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1017 u92 92),(R Z5510 u32 32),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1986 7),Z6420,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),Z7176,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4949 u26 26),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R Z5644 u32 32) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2188,Z6700,Z2188,Z2188⟩,⟨Z3488,Z7347,Z3488,Z3488⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5167 u20 20) u109 109) u115 115),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1497 u94 94),(R (R Z5821 u60 60) u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2434,Z6816,Z2434,Z2434⟩,⟨Z3775,Z7654,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z742 71),Z5307,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1824 36),Z6052,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2751,Z6899,Z2751,Z2751⟩,⟨(R Z4162 u20 20),Z7844,(R Z4162 u20 20),(R Z4162 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4608,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1056,(R Z5545 u114 114),Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z6472,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7223,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5063 u20 20),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1219,(R Z5736 u60 60),Z1219,Z1219⟩,⟨Z2236,Z6731,Z2236,Z2236⟩,⟨Z3550,Z7513,Z3550,Z3550⟩⟩,⟨⟨(R u12 Z555 12),(R Z5199 u26 26),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5847,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2491,Z6838,Z2491,Z2491⟩,⟨Z3821,Z7706,Z3821,Z3821⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z5348 u26 26) u32 32),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u36 Z1842 36),Z6138,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2821 u114 114),Z6957,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4678 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1093,(R (R Z5579 u60 60) u115 115),Z1093,Z1093⟩,⟨Z2072,Z6576,Z2072,Z2072⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7261,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5085 u20 20) u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5761 u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6753,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3663,Z7582,Z3663,Z3663⟩⟩,⟨⟨Z626,(R Z5237 u32 32),Z626,Z626⟩,⟨(R u65 Z1703 65),Z5898,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2583 u54 54),Z6863,(R Z2583 u54 54),(R Z2583 u54 54)⟩,⟨Z3861,Z7781,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5377 u26 26) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1920,Z6213,Z1920,Z1920⟩,⟨(R (R Z2877 u115 115) u127 127),Z7011,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,Z4380⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4917 u20 20),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5614 u32 32),Z1129,Z1129⟩,⟨(R Z2157 u46 46),Z6636,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3373,Z7279,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5125 u20 20) u32 32) u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1352 27),(R Z5786 u60 60),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u126 Z2386 126),Z6775,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3721,Z7614,Z3721,Z3721⟩⟩,⟨⟨(R u80 Z689 80),Z5281,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5988,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2710,Z6880,Z2710,Z2710⟩,⟨Z4056,Z7808,Z4056,Z4056⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5395 u26 26) u60 60) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,Z6280,Z1957,Z1957⟩,⟨Z2920,Z7137,Z2920,Z2920⟩,(R Z4442 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36569 ok36569)
