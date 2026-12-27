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
private def s26337 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1053958870097805396) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 9150639005135377612858) (lf 1384489) (lf 1384489)) (node (lf 113813212455107) (lf 1130534363252768862) (lf 113813212455107) (lf 113813212455107)) (lf 131407344681134)) (node (node (lf 42334217805837) (lf 8855392004271011168284) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 1053958868151599188) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 7674728322658879438870) (lf 123709085556881) (lf 123709085556881)) (lf 137455329968348)) (node (node (lf 14161207443) (lf 810742497637990444) (lf 14161207443) (lf 14161207443)) (node (lf 12819161239) (lf 1130488177992351752) (lf 12819161239) (lf 12819161239)) (lf 6510288981) (lf 3293511)) (node (node (lf 6375858207) (lf 864790090541957172) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 1130507971080994852) (lf 5033746499) (lf 5033746499)) (lf 15772442787) (lf 3441023))) (node (node (node (lf 1597579) (lf 123154631262304) (lf 1597579) (lf 1597579)) (node (lf 97318121824393) (lf 105559827890240) (lf 97318121824393) (lf 97318121824393)) (node (lf 1495239061920055308) (lf 8191029983444245594120) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 811091)) (node (node (lf 253963) (lf 1080949679992913948) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 1053959967663226966) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 8191291225207982391364) (lf 14430134419) (lf 14430134419)) (lf 3482023)) (node (node (lf 954862087049461892) (lf 864785693300752428) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 991297) (lf 1130488178260787212) (lf 991297) (lf 991297)) (lf 136354006221012) (lf 3391835)) (node (node (lf 15101075601) (lf 8855392017465150701620) (lf 15101075601) (lf 15101075601)) (node (lf 6778626117) (lf 1130534359494672422) (lf 6778626117) (lf 6778626117)) (lf 843817) (lf 92368305684520))) (node (node (node (lf 13221568645) (lf 6862963500321660567580) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 9150639008433912496192) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 6051198665889813790732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1859763)) (node (node (lf 1695903) (lf 8264952085320225423400) (lf 1695903) (lf 1695903)) (node (lf 132504104607917) (lf 136347495743578) (lf 132504104607917) (lf 132504104607917)) (lf 9003002018649834291348) (lf 3277083)) (node (node (lf 729097) (lf 963864885103083564) (lf 729097) (lf 729097)) (node (lf 1126004372998013082) (lf 1130500273425743892) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1826911) (lf 3342697)) (node (node (lf 15235063971) (lf 9150593965840568942644) (lf 15235063971) (lf 15235063971)) (node (lf 117661100425350) (lf 1130522265537675312) (lf 117661100425350) (lf 117661100425350)) (lf 1630363545428901930) (lf 94567328940076))) (node (node (node (lf 2751602697) (lf 9150395794262824747036) (lf 2751602697) (lf 2751602697)) (node (lf 11068316684945203691532) (lf 1117004865827815500) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13893198023) (lf 7969732107153134878732) (lf 13893198023) (lf 13893198023)) (lf 16712130775)) (node (node (lf 14026940553) (lf 8634085125178692206632) (lf 14026940553) (lf 14026940553)) (node (lf 1466531) (lf 1117024657037197412) (lf 1466531) (lf 1466531)) (lf 8191327264458147414166) (lf 3522861)) (node (node (lf 15944730714125) (lf 1116987273641754668) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405487) (lf 1130534358420930582) (lf 106115691405487) (lf 106115691405487)) (lf 1843297) (lf 3473779)) (node (node (lf 95119098552453) (lf 954865382429720634) (lf 95119098552453) (lf 95119098552453)) (node (lf 729157) (lf 1130514570432561222) (lf 729157) (lf 729157)) (lf 1080994218401956012) (lf 1053944576446644282)))) (node (node (node (node (lf 548899) (lf 1053959969609433174) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 8633995066380284166208) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 7674476113383164837896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856716849)) (node (node (lf 95118293082253) (lf 85768618590236) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 8855491114249139077204) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 8191291199919214952470) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7449862207)) (node (node (lf 5704491029) (lf 7084387488397454164012) (lf 5704491029) (lf 5704491029)) (node (lf 135252682358934) (lf 1130500272620437512) (lf 135252682358934) (lf 135252682358934)) (lf 729173) (lf 3457357)) (node (node (lf 1826975) (lf 8633941016587685855284) (lf 1826975) (lf 1826975)) (node (lf 13624713411) (lf 1130517866685792292) (lf 13624713411) (lf 13624713411)) (lf 13134604253569890156580) (lf 954848891969896476))) (node (node (node (lf 7158066364012550996100) (lf 1080987065200279648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96768366002312) (lf 1116998268757950528) (lf 96768366002312) (lf 96768366002312)) (node (lf 130305886871749) (lf 7674728314962298044424) (lf 130305886871749) (lf 130305886871749)) (lf 2023669)) (node (node (lf 1187979) (lf 9150666010240467468316) (lf 1187979) (lf 1187979)) (node (lf 62126769446929) (lf 8855491115348650704982) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544308436063486623764) (lf 8191327255104513048646) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3293453)) (node (node (lf 10256777031044682629126) (lf 918828888829296684) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638710399003) (lf 1130500272888872972) (lf 34638710399003) (lf 34638710399003)) (lf 52232909840411) (lf 3211615)) (node (node (lf 1008911880251736208) (lf 8855401024664405458996) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 117111747289283) (lf 1130512369530224682) (lf 117111747289283) (lf 117111747289283)) (lf 8120999977) (lf 1053934678895296519))) (node (node (node (lf 11074183301) (lf 8633850931400998748188) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1008918473160212556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 7010429357724455305228) (lf 6376005711) (lf 6376005711)) (lf 991349)) (node (node (lf 1140957193) (lf 8633913988392851816488) (lf 1140957193) (lf 1140957193)) (node (lf 132503030800529) (lf 123152148234336) (lf 132503030800529) (lf 132503030800529)) (lf 103367511432038939215151174) (lf 3162407)) (node (node (lf 50031738740763) (lf 94564711612460) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 1130517865612050452) (lf 4094124077) (lf 4094124077)) (lf 6510338079) (lf 3457387)) (node (node (lf 12013887651) (lf 1116991671688265780) (lf 12013887651) (lf 12013887651)) (node (lf 5973270597) (lf 1130512370872401982) (lf 5973270597) (lf 5973270597)) (lf 131407411765419) (lf 864790093561856052))) (node (node (node (lf 756683911430455428) (lf 837755298638151708) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 95119232770189) (lf 963886875201421396) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 7231862348601457147924) (lf 16040714439) (lf 16040714439)) (lf 991321)) (node (node (lf 1204243) (lf 1080956277062664232) (lf 1204243) (lf 1204243)) (node (lf 4094074931) (lf 9150666053121420951658) (lf 4094074931) (lf 4094074931)) (lf 9076798001593970114710) (lf 3277107)) (node (node (lf 10537361557) (lf 8855491092258906521644) (lf 10537361557) (lf 10537361557)) (node (lf 12819325103) (lf 1130500273828397082) (lf 12819325103) (lf 12819325103)) (lf 193520556769360) (lf 3187075)) (node (node (lf 810742502202319010) (lf 102261427224634) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5973352457) (lf 1130534361642156102) (lf 5973352457) (lf 5973352457)) (lf 7584211047) (lf 1116994971229945914)))) (node (node (node (node (lf 1204357) (lf 9328951386) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 8634031095177303195712) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 7674512142180183867400) (lf 1679437) (lf 1679437)) (lf 132507124990160)) (node (node (lf 6346382602072256233604) (lf 1008892085149630492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 117654590013526) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 7674728330355460833316) (lf 1728595) (lf 1728595)) (lf 210014103650366)) (node (node (lf 117110136283283) (lf 837764095536480300) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362510377) (lf 1130514566271811592) (lf 4362510377) (lf 4362510377)) (lf 8120967257) (lf 3375445)) (node (node (lf 14966579351) (lf 918833286875807796) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 1130500274633703462) (lf 14161600707) (lf 14161600707)) (lf 61029808136231) (lf 774711497837576199))) (node (node (node (lf 2483101701) (lf 128652189450340) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 9150593972437638709312) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323589) (lf 7969885227341442498568) (lf 130306155323589) (lf 130306155323589)) (lf 2056439)) (node (node (lf 1695889) (lf 774711500924616744) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491159056) (lf 1053965465221333082) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307530389) (lf 8781650096957661364312) (lf 119311307530389) (lf 119311307530389)) (lf 3260687)) (node (node (lf 1543675913) (lf 954857685714108460) (lf 1543675913) (lf 1543675913)) (node (lf 32439015923739) (lf 1130517865075179532) (lf 32439015923739) (lf 32439015923739)) (lf 1558297154224209946) (lf 3490145)) (node (node (lf 2617548835) (lf 98962892341300) (lf 2617548835) (lf 2617548835)) (node (lf 112163408068740) (lf 1130525563669954602) (lf 112163408068740) (lf 112163408068740)) (lf 925737) (lf 1080956278606266408))) (node (node (node (lf 188423) (lf 7527082315773431414812) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 1117004865827717196) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 7674512144379207122956) (lf 7449731147) (lf 7449731147)) (lf 2040053)) (node (node (lf 5435957257) (lf 864783494143279144) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 1117015860944093280) (lf 3959857203) (lf 3959857203)) (lf 119311441649815) (lf 3326247)) (node (node (lf 85232590957989897410068490) (lf 1116987273641672748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575901) (lf 1130494776001740822) (lf 4362575901) (lf 4362575901)) (lf 105784551419033653416149022) (lf 3244399)) (node (node (lf 55528894308389) (lf 8855491096656953032756) (lf 55528894308389) (lf 55528894308389)) (node (lf 663623) (lf 1130525565012131902) (lf 663623) (lf 663623)) (lf 9224435015574619766954) (lf 1008905281637974068))) (node (node (node (lf 221195) (lf 8265006121918684200988) (lf 221195) (lf 221195)) (node (lf 1062946280693907620) (lf 9150548947436481200212) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223437) (lf 8781505944386189901844) (lf 6510223437) (lf 6510223437)) (lf 2056427)) (node (node (lf 3422773267) (lf 1116985074618515496) (lf 3422773267) (lf 3422773267)) (node (lf 3557072917) (lf 138000521404464) (lf 3557072917) (lf 3557072917)) (lf 66526426882133) (lf 3178809)) (node (node (lf 14832345229) (lf 7822257255745224917044) (lf 14832345229) (lf 14832345229)) (node (lf 4362592317) (lf 1130514567479771162) (lf 4362592317) (lf 4362592317)) (lf 123709890961617) (lf 3416479)) (node (node (lf 810742502202318980) (lf 9150593969139103825978) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 50032947060803) (lf 1130534361910591562) (lf 50032947060803) (lf 50032947060803)) (lf 7449960495) (lf 1116998269764829248)))) (node (node (node (node (lf 1335431) (lf 131950724382810) (lf 1335431) (lf 1335431)) (node (lf 401449) (lf 963875880085143616) (lf 401449) (lf 401449)) (node (lf 44535388872717) (lf 7231799291609604079624) (lf 44535388872717) (lf 44535388872717)) (lf 132506990543024)) (node (node (lf 7527046286980775231620) (lf 1053928081826021404) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 1008923970986836054) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 7674737355146901635140) (lf 14430150867) (lf 14430150867)) (lf 3252619)) (node (node (lf 117110136283269) (lf 7822284272944942678060) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120606761) (lf 1130534357481406472) (lf 8120606761) (lf 8120606761)) (lf 136904298930391) (lf 3490133)) (node (node (lf 15101075615) (lf 8265096207105371308084) (lf 15101075615) (lf 15101075615)) (node (lf 8338874188302428700867) (lf 1130514568285077542) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8121098343) (lf 810740301231980584))) (node (node (node (lf 2483200005) (lf 136348502524006) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 1053947873035337792) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8117504253868195217548) (lf 8191291192222633558024) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056419)) (node (node (lf 1302663) (lf 8633850937998068514856) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 131948912345178) (lf 132504104607919) (lf 132504104607919)) (lf 121510330671253) (lf 3211543)) (node (node (lf 5972877321) (lf 9150539918246993887276) (lf 5972877321) (lf 5972877321)) (node (lf 11584825526706189451290) (lf 1130488178797658132) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15101304989) (lf 3424613)) (node (node (lf 6644129827) (lf 1008905279289163828) (lf 6644129827) (lf 6644129827)) (node (lf 6912925767) (lf 1130511270421233712) (lf 6912925767) (lf 6912925767)) (lf 61030076604459) (lf 94564040146951))) (node (node (node (lf 1237127) (lf 810733701544968220) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 9150593979034708475980) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 7231799293808627335180) (lf 14027448523) (lf 14027448523)) (lf 991351)) (node (node (lf 11879456909) (lf 92365822574632) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 128649974825060) (lf 12550840499) (lf 12550840499)) (lf 122609976533143) (lf 3309867)) (node (node (lf 711654513434574986) (lf 9150593961442522431532) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1564735) (lf 1130512368188047382) (lf 1564735) (lf 1564735)) (lf 123160269340830) (lf 3482023)) (node (node (lf 95119098552483) (lf 864793389076840506) (lf 95119098552483) (lf 95119098552483)) (node (lf 581641) (lf 1130517868833275972) (lf 581641) (lf 581641)) (lf 15906726061) (lf 1116991672695062580))) (node (node (node (lf 1269899) (lf 954848888949997596) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 1117009263874228308) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 7674737328758622568468) (lf 123709085573325) (lf 123709085573325)) (lf 2056429)) (node (node (lf 12013707411) (lf 6862999537914772619308) (lf 12013707411) (lf 12013707411)) (node (lf 134152566751396) (lf 138004682154094) (lf 134152566751396) (lf 134152566751396)) (lf 6510288983) (lf 3350935)) (node (node (lf 4228112411) (lf 8633913994989921583156) (lf 4228112411) (lf 4228112411)) (node (lf 12953575601) (lf 1130534358689366042) (lf 12953575601) (lf 12953575601)) (lf 6913040483) (lf 3539325)) (node (node (lf 10847144907794593103878) (lf 1053944574500454458) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 1103503968992739416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131957436268750) (lf 1117004866834595916))))) (node (node (node (node (node (lf 286727) (lf 1080980468130512980) (lf 286727) (lf 286727)) (node (lf 2751782949) (lf 9150666026733141884986) (lf 2751782949) (lf 2751782949)) (node (lf 129206375243971) (lf 5460866824533992112136) (lf 129206375243971) (lf 129206375243971)) (lf 1974385)) (node (node (lf 80999653353768227677749252) (lf 9150539909450900865052) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 1080980466318475348) (lf 3154468903) (lf 3154468903)) (node (lf 132505178579089) (lf 7969885235038023893014) (lf 132505178579089) (lf 132505178579089)) (lf 7986864223)) (node (node (lf 7748434236364146507923) (lf 810742497772208172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454247) (lf 1130493675550572552) (lf 16577454247) (lf 16577454247)) (lf 66526963769429) (lf 3195211)) (node (node (lf 1302683) (lf 8265006135112823734324) (lf 1302683) (lf 1302683)) (node (lf 5570650179) (lf 1130511269615927332) (lf 5570650179) (lf 5570650179)) (lf 128658095751330) (lf 3473791))) (node (node (node (lf 1335443) (lf 123154362843232) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 105559962107968) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082885) (lf 6494001586253917896712) (lf 114912724082885) (lf 114912724082885)) (lf 811059)) (node (node (lf 253959) (lf 1116978477548748828) (lf 253959) (lf 253959)) (node (lf 1450033) (lf 1080981565830103126) (lf 1450033) (lf 1450033)) (node (lf 963886882651390098) (lf 8781587035567761784900) (lf 963886882651390098) (lf 963886882651390098)) (lf 3383707)) (node (node (lf 7822230220957683957892) (lf 8633941012189639344172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 991273) (lf 1130493675819008012) (lf 991273) (lf 991273)) (lf 136354476007638) (lf 3440987)) (node (node (lf 105563720745104) (lf 9150539922645040398388) (lf 105563720745104) (lf 105563720745104)) (node (lf 6778691653) (lf 1130500274902138922) (lf 6778691653) (lf 6778691653)) (lf 8121098341) (lf 92368037265448))) (node (node (node (lf 10000375941) (lf 7084324429206577840156) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649251) (lf 9150666030031676768320) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 6124985642184786214924) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 1695919) (lf 810740298748952616) (lf 1695919) (lf 1695919)) (node (lf 132503030833297) (lf 1080992560946430042) (lf 132503030833297) (lf 132503030833297)) (lf 1761367) (lf 3326235)) (node (node (lf 1269787) (lf 8634040091381441675308) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 1130507970007253012) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 53332690034775) (lf 3359083)) (node (node (lf 11476983971) (lf 98962892423220) (lf 11476983971) (lf 11476983971)) (node (lf 117661570228358) (lf 1130525564072607792) (lf 117661570228358) (lf 117661570228358)) (lf 1630361895557480490) (lf 94567328956460))) (node (node (node (lf 335881) (lf 7084387479601361141788) (lf 335881) (lf 335881)) (node (lf 11068316686594672459788) (lf 9150639015030982262860) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966972619) (lf 8191327223218675843084) (lf 14966972619) (lf 14966972619)) (lf 2040055)) (node (node (lf 1450129) (lf 9150593959243499175976) (lf 1450129) (lf 1450129)) (node (lf 1466515) (lf 1080992560946430054) (lf 1466515) (lf 1466515)) (lf 9076798002144061571222) (lf 3178801)) (node (node (lf 33537051025429) (lf 1053936877919060012) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115691405471) (lf 1130493676758532122) (lf 106115691405471) (lf 106115691405471)) (lf 1585320401457315920) (lf 3506547)) (node (node (lf 99517145063557) (lf 8634031091878768312378) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973254153) (lf 1130517868967493702) (lf 5973254153) (lf 5973254153)) (lf 1957999) (lf 1053944574500093963)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117010364392734806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 9150503900445091135552) (lf 3288670247) (lf 3288670247)) (node (lf 1053955576194228362) (lf 5534689829625983565832) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1657386792661942320)) (node (node (lf 112711552868493) (lf 1053928081825939484) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 9150639019429028773972) (lf 7449468967) (lf 7449468967)) (node (lf 1080978823360118928) (lf 8191327228716233981974) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 210014640652382)) (node (node (lf 5704687637) (lf 7822257251347178405932) (lf 5704687637) (lf 5704687637)) (node (lf 135251876954262) (lf 1130507969201946632) (lf 135251876954262) (lf 135251876954262)) (lf 8120901717) (lf 3490125)) (node (node (lf 10671579287) (lf 9150449850652492824628) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1130525563267301412) (lf 14161584323) (lf 14161584323)) (lf 7449927751) (lf 85771235917852))) (node (node (node (lf 1089541) (lf 1117015861950873696) (lf 1089541) (lf 1089541)) (node (lf 96768365985928) (lf 1008911876358930496) (lf 96768365985928) (lf 96768365985928)) (node (lf 112713566560397) (lf 7969876220142187741192) (lf 112713566560397) (lf 112713566560397)) (lf 2056437)) (node (node (lf 1187975) (lf 6862963506918730334248) (lf 1187975) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 9150639020528540401750) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308434414017740820) (lf 8781650087062056714310) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162383)) (node (node (lf 14429642899) (lf 8633995055385167888428) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487963) (lf 1130507969470382092) (lf 33539064487963) (lf 33539064487963)) (lf 50033349713947) (lf 3318163)) (node (node (lf 123158188507280) (lf 9150548929844295155764) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111747289221) (lf 1130514568553513002) (lf 117111747289221) (lf 117111747289221)) (lf 827433) (lf 1053934680841994280))) (node (node (node (lf 13221666949) (lf 9150359765465805717532) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695816810634) (lf 112156897656908) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 7231790286609372577804) (lf 7449747535) (lf 7449747535)) (lf 958565)) (node (node (lf 3288473613) (lf 8855274917277769089064) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607889) (lf 1053965465221365856) (lf 132504104607889) (lf 132504104607889)) (lf 119311441748119) (lf 3211559)) (node (node (lf 85231410240267290920763402) (lf 94564845830188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124061) (lf 1130534358286712852) (lf 4094124061) (lf 4094124061)) (lf 6376087639) (lf 3506539)) (node (node (lf 15235113123) (lf 1053941275965571124) (lf 15235113123) (lf 15235113123)) (node (lf 581701) (lf 1130514569895690302) (lf 581701) (lf 581701)) (lf 9224444023324234498250) (lf 864790093830291508))) (node (node (node (lf 92368171745412) (lf 8264979100320919928860) (lf 92368171745412) (lf 92368171745412)) (node (lf 97318390243469) (lf 963886875335639124) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 7305649324896429572116) (lf 16040845519) (lf 16040845519)) (lf 16712122612)) (node (node (lf 1812111379) (lf 1116985074618499112) (lf 1812111379) (lf 1812111379)) (node (lf 3557187605) (lf 137998105485324) (lf 3557187605) (lf 3557187605)) (lf 1777753) (lf 3375413)) (node (node (lf 10537361549) (lf 9150638997438796218412) (lf 10537361549) (lf 10537361549)) (node (lf 12819325087) (lf 1130507970409906202) (lf 12819325087) (lf 12819325087)) (lf 123710025179345) (lf 3219847)) (node (node (lf 774711505958748292) (lf 1053944574500356154) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 663561) (lf 1130517869235929162) (lf 663561) (lf 663561)) (lf 7584211023) (lf 1116994971498381370)))) (node (node (node (node (lf 1335429) (lf 9328967770) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 8855392024062220468288) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 7969660047360073564168) (lf 44535388921925) (lf 44535388921925)) (lf 132507124990128)) (node (node (lf 7526974222789667537028) (lf 8634085118581622439964) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 1053959967663145046) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 7969903257133114802212) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 99516339626117) (lf 8633913990591875072044) (lf 99516339626117) (lf 99516339626117)) (node (lf 532533) (lf 1130517864806744072) (lf 532533) (lf 532533)) (lf 991321) (lf 3391829)) (node (node (lf 14966841503) (lf 8633995059783214399540) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 1130507971215212582) (lf 15235342531) (lf 15235342531)) (lf 7584145509) (lf 774711497837576203))) (node (node (node (lf 4630585349) (lf 131950724382820) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861283) (lf 105559962189888) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724033677) (lf 8191246156226359771144) (lf 114912724033677) (lf 114912724033677)) (lf 2023651)) (node (node (lf 1302667) (lf 8264916056523206393896) (lf 1302667) (lf 1302667)) (node (lf 97318524526761) (lf 1117015860944044122) (lf 97318524526761) (lf 97318524526761)) (lf 117112149942421) (lf 3293455)) (node (node (lf 188437) (lf 954857685848326188) (lf 188437) (lf 188437)) (node (lf 11584834534455804051498) (lf 1130525561656688652) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1558295504352788506) (lf 3514795)) (node (node (lf 2885984291) (lf 1053941275965472820) (lf 2885984291) (lf 2885984291)) (node (lf 116561454579844) (lf 1130534359763107882) (lf 116561454579844) (lf 116561454579844)) (lf 991273) (lf 1080956278874701864))) (node (node (node (lf 319495) (lf 7822230220953321111580) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 1008918473428697164) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 7969660049559096819724) (lf 6375989319) (lf 6375989319)) (lf 2007253)) (node (node (lf 5436219409) (lf 8633941009990616088616) (lf 5436219409) (lf 5436219409)) (node (lf 3959840803) (lf 8855491120846208843872) (lf 3959840803) (lf 3959840803)) (lf 135804250415255) (lf 3162411)) (node (node (lf 102815008792731) (lf 1008900881242652716) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074925) (lf 1130496975025029142) (lf 4094074925) (lf 4094074925)) (lf 123710025162959) (lf 3285391)) (node (node (lf 55528894341157) (lf 9150639001836842729524) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399625) (lf 1130534361105285182) (lf 5436399625) (lf 5436399625)) (lf 9224444022773874507946) (lf 98965375451188))) (node (node (node (lf 352267) (lf 8633941003393546321948) (lf 352267) (lf 352267)) (node (lf 1062946280693907596) (lf 116555078385748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7583965261) (lf 7305793440084505690132) (lf 7583965261) (lf 7583965261)) (lf 2056379)) (node (node (lf 5570256915) (lf 8855491090059883266088) (lf 5570256915) (lf 5570256915)) (node (lf 33538661720085) (lf 138001460928574) (lf 33538661720085) (lf 33538661720085)) (lf 5973401685) (lf 3359035)) (node (node (lf 990878240020267148) (lf 837768492777685044) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592305) (lf 1130517866014703642) (lf 4362592305) (lf 4362592305)) (lf 15101305041) (lf 3441021)) (node (node (lf 10846892702916925472774) (lf 1053944574500438074) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 58829979623499) (lf 1130522267685158992) (lf 58829979623499) (lf 58829979623499)) (lf 110620845065368920025317422) (lf 1116998270033264704)))) (node (node (node (node (lf 1597575) (lf 136348502523994) (lf 1597575) (lf 1597575)) (node (lf 335881) (lf 8634040102376557953088) (lf 335881) (lf 335881)) (node (lf 1495239061920104516) (lf 7305586267904576503816) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 974947)) (node (node (lf 139275) (lf 1080949679992897564) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 8634085150467459645526) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 7969885260326791331908) (lf 14295916739) (lf 14295916739)) (lf 3260675)) (node (node (lf 810733704834072708) (lf 864785692495446060) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 991285) (lf 1103463281961631756) (lf 991285) (lf 991285)) (lf 136904298930389) (lf 3359063)) (node (node (lf 12953297041) (lf 954862083760619572) (lf 12953297041) (lf 12953297041)) (node (lf 1613893) (lf 1130517866820010022) (lf 1613893) (lf 1613893)) (lf 925799) (lf 954855489039663144))) (node (node (node (lf 9463472261) (lf 136348770959462) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 1080969471202213952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 8191327221019652587528) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056403)) (node (node (lf 1433735) (lf 8855211866882985787432) (lf 1433735) (lf 1433735)) (node (lf 106114751766697) (lf 136347495727194) (lf 106114751766697) (lf 106114751766697)) (lf 9003002018649834406084) (lf 3227927)) (node (node (lf 729111) (lf 963864884297777196) (lf 729111) (lf 729111)) (node (lf 105015911211163) (lf 1130493676355878932) (lf 105015911211163) (lf 105015911211163)) (lf 14832804045) (lf 3457381)) (node (node (lf 11208532131) (lf 1008905279423381556) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1130512369932877872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 58830516477995) (lf 94567060422700))) (node (node (node (lf 1368199) (lf 810733701679185948) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 112157031956556) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 7453160222693544607756) (lf 14027448519) (lf 14027448519)) (lf 974951)) (node (node (lf 14026940557) (lf 1053934678895706152) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 131948912361572) (lf 12148170915) (lf 12148170915)) (lf 135804653068439) (lf 3375405)) (node (node (lf 837756402579759242) (lf 94564845912108) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4362592315) (lf 1130514567211335702) (lf 4362592315) (lf 4362592315)) (lf 123160269275294) (lf 3359091)) (node (node (lf 99517145063587) (lf 8633941019886220738618) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973352517) (lf 1130522266879852612) (lf 5973352517) (lf 5973352517)) (lf 16175177933) (lf 102263910252602))) (node (node (node (lf 1400971) (lf 8265096193911231774748) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 1008922871475208276) (lf 3288719403) (lf 3288719403)) (node (lf 132505178595533) (lf 8191327227616722354196) (lf 132505178595533) (lf 132505178595533)) (lf 2056413)) (node (node (lf 14161191059) (lf 7084360466799689891884) (lf 14161191059) (lf 14161191059)) (node (lf 134152566751380) (lf 1130480481410842632) (lf 134152566751380) (lf 134152566751380)) (lf 8120901719) (lf 3522881)) (node (node (lf 6375596059) (lf 8855274923874838855732) (lf 6375596059) (lf 6375596059)) (node (lf 12953567408) (lf 1130494776941264932) (lf 12953567408) (lf 12953567408)) (lf 7181475939) (lf 3359103)) (node (node (lf 11342766243) (lf 1080966172667330618) (lf 11342766243) (lf 11342766243)) (node (lf 99740291179273090748661770) (lf 1130525566756962392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131957436268718) (lf 116557561413716))))) (node (node (node (node (node (lf 286739) (lf 117656804606038) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 918839883140268096) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509461699) (lf 7231754255613330292744) (lf 129206509461699) (lf 129206509461699)) (lf 7584211025)) (node (node (lf 81000833945388945089052676) (lf 9150548916650155622428) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 1117009263874310228) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353681) (lf 8191246163922941165590) (lf 132506252353681) (lf 132506252353681)) (lf 7986864191)) (node (node (lf 1220629) (lf 8633886968994110799916) (lf 1220629) (lf 1220629)) (node (lf 104465551376534) (lf 1130494775062216712) (lf 104465551376534) (lf 104465551376534)) (lf 6510288981) (lf 3293515)) (node (node (lf 1302679) (lf 864790091213045812) (lf 1302679) (lf 1302679)) (node (lf 6644392003) (lf 1130512369127571492) (lf 6644392003) (lf 6644392003)) (lf 6778806341) (lf 3506559))) (node (node (node (lf 1597587) (lf 1053965467167572064) (lf 1597587) (lf 1597587)) (node (lf 792726454291169416) (lf 1053947873035239488) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 121510062301387) (lf 7305793433487435923464) (lf 121510062301387) (lf 121510062301387)) (lf 679987)) (node (node (lf 385055) (lf 8855491083462813499420) (lf 385055) (lf 385055)) (node (lf 62126769446957) (lf 1117010363385938006) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 8191327254005001420868) (lf 46734814781461) (lf 46734814781461)) (lf 3178765)) (node (node (lf 954862087519248516) (lf 9150449846254446313516) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1405189058732654632) (lf 1130494775330652172) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 136354476007636) (lf 3473755)) (node (node (lf 123155906789520) (lf 963869283015376948) (lf 123155906789520) (lf 123155906789520)) (node (lf 55531042086981) (lf 1130507971483648042) (lf 55531042086981) (lf 55531042086981)) (lf 925797) (lf 92365822165003))) (node (node (node (lf 11074117765) (lf 774704904525938716) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 9150539935839179931724) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 6272559594774731063308) (lf 5436465227) (lf 5436465227)) (lf 9224480056518695862450)) (node (node (lf 7600842271574581133446) (lf 8633886966795087544360) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751733905) (lf 1117021358502264922) (lf 106114751733905) (lf 106114751733905)) (lf 48934106488855) (lf 3522845)) (node (node (lf 50029725442067) (lf 8855401020266358947884) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362575931) (lf 1130512368053829652) (lf 4362575931) (lf 4362575931)) (lf 6510338139) (lf 3391851)) (node (node (lf 12013854883) (lf 1053941275965554740) (lf 12013854883) (lf 12013854883)) (node (lf 963883583311200390) (lf 1130534360165761072) (lf 963883583311200390) (lf 963883583311200390)) (lf 131407411962059) (lf 1053936880133685292))) (node (node (node (lf 756683911430455428) (lf 7822257242551085383708) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318390292645) (lf 9150666036628746534988) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 7674521155976508391444) (lf 16040714443) (lf 16040714443)) (lf 2023639)) (node (node (lf 1712273) (lf 92365822656552) (lf 1712273) (lf 1712273)) (node (lf 12550824099) (lf 1117021358502264934) (lf 12550824099) (lf 12550824099)) (lf 9076770979996205891734) (lf 3211569)) (node (node (lf 33537051025421) (lf 1080958476085936172) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575599) (lf 1130494776270176282) (lf 12953575599) (lf 12953575599)) (lf 193520556818520) (lf 3252619)) (node (node (lf 99517413499013) (lf 9150539925943575281722) (lf 99517413499013) (lf 99517413499013)) (node (lf 565257) (lf 1130522267014070342) (lf 565257) (lf 565257)) (lf 62129856929895) (lf 1053944576715079738)))) (node (node (node (node (lf 1106053) (lf 1117010364661170262) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 7896161332227578953792) (lf 2751782921) (lf 2751782921)) (node (lf 1053954476615417994) (lf 7231790284410349322248) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 132507191877809)) (node (node (lf 95118293049477) (lf 1080949679992815644) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 9150666041026793046100) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670224) (lf 7969732114849716273178) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 210014640652350)) (node (node (lf 46732801187861) (lf 7896044227642150830124) (lf 46732801187861) (lf 46732801187861)) (node (lf 135252682260630) (lf 1130511267736879112) (lf 135252682260630) (lf 135252682260630)) (lf 8120967257) (lf 3178833)) (node (node (lf 12819095707) (lf 8265060178308352278580) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1130534359360454692) (lf 15235326147) (lf 15235326147)) (lf 7449927719) (lf 85771235934236))) (node (node (node (lf 872488965) (lf 1117015862219309152) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1008911876493148224) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 8191237149027105013768) (lf 121509793849485) (lf 121509793849485)) (lf 2007251)) (node (node (lf 1302673) (lf 7084324435803647606824) (lf 1302673) (lf 1302673)) (node (lf 91882494582086001678942224) (lf 9150666042126304673878) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308436063486509076) (lf 8191327260602071187536) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3211535)) (node (node (lf 14429708439) (lf 9150503889449974857772) (lf 14429708439) (lf 14429708439)) (node (lf 33539064422427) (lf 1130512367516958732) (lf 33539064422427) (lf 33539064422427)) (lf 1558297154224275530) (lf 3375457)) (node (node (lf 123158188490896) (lf 1008905279020679220) (lf 123158188490896) (lf 123158188490896)) (node (lf 116561924366530) (lf 1130517867088445482) (lf 116561924366530) (lf 116561924366530)) (lf 991345) (lf 1053934678895296523))) (node (node (node (lf 13221798021) (lf 6862999529118679597084) (lf 13221798021) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 112157031874636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 7305577262904345001996) (lf 5302214727) (lf 5302214727)) (lf 958549)) (node (node (lf 5435957261) (lf 864783493472190504) (lf 5435957261) (lf 5435957261)) (node (lf 8855301943827497320592) (lf 1080987063388242016) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 122610110881991) (lf 3227943)) (node (node (lf 85232590831888008332066826) (lf 1053936877918961708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362575925) (lf 1130488178931875862) (lf 4362575925) (lf 4362575925)) (lf 6376087631) (lf 3539307)) (node (node (lf 1351717) (lf 1080962874132447284) (lf 1351717) (lf 1351717)) (node (lf 4765294601) (lf 1130517868430622782) (lf 4765294601) (lf 4765294601)) (lf 9224444023324234498218) (lf 954862086109429812))) (node (node (node (lf 92368641532038) (lf 837755299309240348) (lf 92368641532038) (lf 92368641532038)) (node (lf 130303739076749) (lf 8634040113371674230868) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 8781388850795878055956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905708437720)) (node (node (lf 3422724115) (lf 1053934678895804456) (lf 3422724115) (lf 3422724115)) (node (lf 4094074917) (lf 137999045009434) (lf 4094074917) (lf 4094074917)) (lf 53332287348821) (lf 3424565)) (node (node (lf 10537312397) (lf 9150666019036560490540) (lf 10537312397) (lf 10537312397)) (node (lf 864796144299262110) (lf 1130511268944838682) (lf 864796144299262110) (lf 864796144299262110)) (lf 15101321433) (lf 3375485)) (node (node (lf 810740302977712260) (lf 1080966172667232314) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 729097) (lf 1130522267282505802) (lf 729097) (lf 729097)) (lf 7449960551) (lf 105562445217856)))) (node (node (node (node (lf 1597573) (lf 128649974726663) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 9150539929242110165056) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921869) (lf 8191020976244990836744) (lf 44535388921869) (lf 44535388921869)) (lf 1085498367919390896)) (node (node (lf 7527046280383705464964) (lf 8855446047466539712540) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 1080981565830021206) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 7969930278730879074340) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 117108525670533) (lf 9150422824656682041388) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120705077) (lf 1130522262853320712) (lf 8120705077) (lf 8120705077)) (lf 123709622509781) (lf 3424597)) (node (node (lf 12953313437) (lf 9150503893848021368884) (lf 12953313437) (lf 12953313437)) (node (lf 14161633475) (lf 1130511269750145062) (lf 14161633475) (lf 14161633475)) (lf 8121016421) (lf 774711504212951080))) (node (node (node (lf 1409392645) (lf 136348770959460) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 1053947873035321408) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 7674755336560062316552) (lf 130305886822541) (lf 130305886822541)) (lf 2023635)) (node (node (lf 1433739) (lf 774711501595705384) (lf 1433739) (lf 1433739)) (node (lf 132503030849709) (lf 6845923418) (lf 132503030849709) (lf 132503030849709)) (lf 121510599237781) (lf 3326223)) (node (node (lf 5972877333) (lf 8634031084182186917932) (lf 5972877333) (lf 5972877333)) (node (lf 11584834534455804051482) (lf 1130534357749841932) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15101305045) (lf 3375461)) (node (node (lf 2886000675) (lf 1080962874132348980) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366468) (lf 1130507971886301232) (lf 116561924366468) (lf 116561924366468)) (lf 13282196226605658701864) (lf 1116985075625295912))) (node (node (node (lf 581639) (lf 810733700873879580) (lf 581639) (lf 581639)) (node (lf 33538393350187) (lf 1008918473562914892) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449731143) (lf 8191020978444014092300) (lf 7449731143) (lf 7449731143)) (lf 2007221)) (node (node (lf 9731940489) (lf 9150449844055423057960) (lf 9731940489) (lf 9731940489)) (node (lf 11289668610479358230546) (lf 9150639026026098540640) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 122609976631495) (lf 3195179)) (node (node (lf 102814874558611) (lf 1008900881376870444) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074909) (lf 1130500273559961622) (lf 4094074909) (lf 4094074909)) (lf 123710025162911) (lf 3309935)) (node (node (lf 55528894275589) (lf 9150666023434607001652) (lf 55528894275589) (lf 55528894275589)) (node (lf 729159) (lf 1130512371275055172) (lf 729159) (lf 729159)) (lf 16175177963) (lf 1053941277911760948))) (node (node (node (lf 614411) (lf 8855301932278463594524) (lf 614411) (lf 614411)) (node (lf 1062944631225090188) (lf 1053958868151517268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7584096337) (lf 7674728321559367811092) (lf 7584096337) (lf 7584096337)) (lf 958525)) (node (node (lf 10134659219) (lf 9150638995239772962856) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 138001997799494) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6510288983) (lf 3506491)) (node (node (lf 1302559) (lf 8264979113515059462196) (lf 1302559) (lf 1302559)) (node (lf 4362575921) (lf 1130522264061280282) (lf 4362575921) (lf 4362575921)) (lf 15101272273) (lf 3473789)) (node (node (lf 88859811084653856798556166) (lf 1080966172667314234) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 1130525566220091472) (lf 58829979639883) (lf 58829979639883)) (lf 132507192090831) (lf 112159514902604)))) (node (node (node (node (lf 1204363) (lf 136348770959450) (lf 1204363) (lf 1204363)) (node (lf 97318121824421) (lf 9150548936441364922432) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495239061920104460) (lf 7674521149379438624776) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 974931)) (node (node (lf 253969) (lf 1116978477548732444) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 9150593984532266614870) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 8191246189211708604484) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 954848892909928580) (lf 8265006130714777223212) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532521) (lf 1130484879725854732) (lf 532521) (lf 532521)) (lf 123159866687700) (lf 3490135)) (node (node (lf 15100780689) (lf 954862083894837300) (lf 15100780689) (lf 15100780689)) (node (lf 55531042021443) (lf 1130522264866586662) (lf 55531042021443) (lf 55531042021443)) (lf 991335) (lf 92368037167144))) (node (node (node (lf 10000343173) (lf 1117024658043895920) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 1116998268758048832) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132620) (lf 5534689831825006821388) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056371)) (node (node (lf 1695879) (lf 9150359772062875484200) (lf 1695879) (lf 1695879)) (node (lf 132503030833321) (lf 128649974825050) (lf 132503030833321) (lf 132503030833321)) (lf 9003002018649834406036) (lf 3293463)) (node (node (lf 172041) (lf 8265105209906579554348) (lf 172041) (lf 172041)) (node (lf 1126004372998078634) (lf 1130494775867523092) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 14832803997) (lf 3506533)) (node (node (lf 11476967587) (lf 8634085131775761973300) (lf 11476967587) (lf 11476967587)) (node (lf 963883583311200390) (lf 1130514568956166192) (lf 963883583311200390) (lf 963883583311200390)) (lf 1630363545429098570) (lf 94564040146955))) (node (node (node (lf 1630343) (lf 8633886960198017777692) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 1053954470105088076) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966989007) (lf 7674521151578461880332) (lf 14966989007) (lf 14966989007)) (lf 974935)) (node (node (lf 1187977) (lf 1080956277062582312) (lf 1187977) (lf 1187977)) (node (lf 12148170899) (lf 136347495743588) (lf 12148170899) (lf 12148170899)) (lf 135804116066455) (lf 3391789)) (node (node (lf 837756402512576650) (lf 1053936877919043628) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341791) (lf 1130517865746268182) (lf 4228341791) (lf 4228341791)) (lf 1008928926440472734) (lf 3391859)) (node (node (lf 99517413499043) (lf 9150449853951027707962) (lf 99517413499043) (lf 99517413499043)) (node (lf 663621) (lf 1130525565414785092) (lf 663621) (lf 663621)) (lf 16175177901) (lf 102263910334522))) (node (node (node (lf 1663115) (lf 954848889621086236) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 8634085149367948017748) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353743) (lf 7969732112650693017622) (lf 132506252353743) (lf 132506252353743)) (lf 2007277)) (node (node (lf 10403111059) (lf 810742496966901804) (lf 10403111059) (lf 10403111059)) (node (lf 1098977826827436180) (lf 1130484879457419272) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 729175) (lf 3547567)) (node (node (lf 4228112407) (lf 9150422829054728552500) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1130496975964553252) (lf 1597507) (lf 1597507)) (lf 7181492323) (lf 3383707)) (node (node (lf 11745435815) (lf 1116994970223165498) (lf 11745435815) (lf 11745435815)) (node (lf 99740291233317385855918090) (lf 1130534362850115672) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1080995317913600174) (lf 1008922874092453972))))) (node (node (node (node (node (lf 548883) (lf 117654589980683) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 8265060184905422045248) (lf 3288670247) (lf 3288670247)) (node (lf 927853687049044106) (lf 7453115184498247565320) (lf 927853687049044106) (lf 927853687049044106)) (lf 7584210993)) (node (node (lf 81000834017446539126980612) (lf 1008892084881145884) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1117009263874326612) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670284) (lf 7674755344256643710998) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 7986733119)) (node (node (lf 3557007381) (lf 9150395803058917769260) (lf 3557007381) (lf 3557007381)) (node (lf 135252682358950) (lf 1130496974085505032) (lf 135252682358950) (lf 135252682358950)) (lf 8120901717) (lf 3342667)) (node (node (lf 1564831) (lf 864790091347263540) (lf 1564831) (lf 1564831)) (node (lf 13356277955) (lf 1130514568150859812) (lf 13356277955) (lf 13356277955)) (lf 6778560549) (lf 810733703893778460))) (node (node (node (lf 1597603) (lf 1053965467436007520) (lf 1597603) (lf 1597603)) (node (lf 96768366002340) (lf 1080969471202115648) (lf 96768366002340) (lf 96768366002340)) (node (lf 114912724082829) (lf 7453367386077380771848) (lf 114912724082829) (lf 114912724082829)) (lf 13651122103079349665842)) (node (node (lf 81605370723245044590002182) (lf 9150638988642703196188) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 1117010363385954390) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486623812) (lf 7969930297422576746566) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3195149)) (node (node (lf 1237015) (lf 918828888023990316) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1130496974353940492) (lf 1531963) (lf 1531963)) (lf 52232909905995) (lf 3490139)) (node (node (lf 123158188507292) (lf 8634040095779488186420) (lf 123158188507292) (lf 123158188507292)) (node (lf 55531042021381) (lf 1130511270018580522) (lf 55531042021381) (lf 55531042021381)) (lf 991333) (lf 92368305700904))) (node (node (node (lf 13221601413) (lf 774704904660156444) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695816810658) (lf 9150548943038434689100) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5436465223) (lf 6493920523659648335884) (lf 5436465223) (lf 5436465223)) (lf 2007157)) (node (node (lf 1187857) (lf 837761896513224744) (lf 1187857) (lf 1187857)) (node (lf 132504104607913) (lf 1117024657037197402) (lf 132504104607913) (lf 132504104607913)) (lf 52232641372183) (lf 3178789)) (node (node (lf 50031738724379) (lf 9150548925446248644652) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124085) (lf 1130514567077117972) (lf 4094124085) (lf 4094124085)) (lf 6510338135) (lf 3441003)) (node (node (lf 15235080355) (lf 1080962874132430900) (lf 15235080355) (lf 15235080355)) (node (lf 5436399685) (lf 1130511271360757822) (lf 5436399685) (lf 5436399685)) (lf 131407411962027) (lf 1080958477897957420))) (node (node (node (lf 79174032212100) (lf 7896044218846057807900) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292621) (lf 8265105231896812109908) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 7969669061156398088212) (lf 14966972615) (lf 14966972615)) (lf 2039929)) (node (node (lf 14027202705) (lf 1053934678895788072) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 1117024657037197414) (lf 1482805) (lf 1482805)) (lf 9076798002144061472918) (lf 3309873)) (node (node (lf 1279055281468424212) (lf 1116987273641771052) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12953575583) (lf 1130496975293464602) (lf 12953575583) (lf 12953575583)) (lf 193520556818512) (lf 3449251)) (node (node (lf 6641602578041397330052) (lf 9150548933142830039098) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 729169) (lf 1130525565549002822) (lf 729169) (lf 729169)) (lf 7584211051) (lf 1080966174479351866)))) (node (node (node (node (lf 1138821) (lf 123154631229530) (lf 1138821) (lf 1138821)) (node (lf 335911) (lf 954868680830386240) (lf 335911) (lf 335911)) (node (lf 1053955576127045770) (lf 7305577260705321746440) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 132507057660081)) (node (node (lf 112711552966797) (lf 1116978477548650524) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 117654455795798) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898653840) (lf 7305793448880598712356) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 210014640521278)) (node (node (lf 99516339626131) (lf 837764094731173932) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989973884518550) (lf 1130512367248523272) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 794713) (lf 3342673)) (node (node (lf 12819095703) (lf 918833286741590068) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1130496976098770982) (lf 13624729795) (lf 13624729795)) (lf 6912794663) (lf 1080949681804935196))) (node (node (node (lf 1409359877) (lf 9328967780) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 8634085138372831739968) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 7674737322161552801800) (lf 121510062301381) (lf 121510062301381)) (lf 2007219)) (node (node (lf 1433745) (lf 7895981175048344272936) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 123152013983834) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530437) (lf 8781650092559614853200) (lf 119311307530437) (lf 119311307530437)) (lf 3244303)) (node (node (lf 963857191810515078) (lf 7896161321232462676012) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576050203) (lf 1130514566540247052) (lf 34638576050203) (lf 34638576050203)) (lf 1558297154224275482) (lf 3408225)) (node (node (lf 1335331) (lf 98962758123572) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 1130522265135022122) (lf 954875284410613892) (lf 954875284410613892)) (lf 8121098281) (lf 1053934681110429736))) (node (node (node (lf 73735) (lf 7084360458003596869660) (lf 73735) (lf 73735)) (node (lf 8633913991695749628042) (lf 1053954470105006156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 7453151215494289850380) (lf 6375989323) (lf 6375989323)) (lf 958517)) (node (node (lf 3288473609) (lf 8265006128515753967656) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 1117015860944076896) (lf 1466419) (lf 1466419)) (lf 122610110881943) (lf 3309863)) (node (node (lf 85232590957989897477251082) (lf 1080958476085837868) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362575917) (lf 1130493676490096662) (lf 4362575917) (lf 4362575917)) (lf 6376087583) (lf 3162479)) (node (node (lf 55528894275619) (lf 1116991671688282164) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973352519) (lf 1130522266477199422) (lf 5973352519) (lf 5973352519)) (lf 9224444023324234301610) (lf 963869285364187188))) (node (node (node (lf 106507) (lf 8633913981795782049820) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 8855401042256591503444) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 8781442893991406600212) (lf 1712209) (lf 1712209)) (lf 16712106200)) (node (node (lf 1812127763) (lf 1080956277062680616) (lf 1812127763) (lf 1812127763)) (node (lf 4094074901) (lf 137999716098084) (lf 4094074901) (lf 4094074901)) (lf 5973401685) (lf 3522869)) (node (node (lf 14832345237) (lf 7084387492795500675124) (lf 14832345237) (lf 14832345237)) (node (lf 1581121) (lf 1130512368456482842) (lf 1581121) (lf 1581121)) (lf 15101321425) (lf 3391869)) (node (node (lf 810742502000967812) (lf 1116994970223067194) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663051) (lf 1130525565817438282) (lf 1663051) (lf 1663051)) (lf 7449960527) (lf 105562176798784)))) (node (node (node (node (lf 1204359) (lf 128652189450330) (lf 1204359) (lf 1204359)) (node (lf 3288670217) (lf 963875879414054976) (lf 3288670217) (lf 3288670217)) (node (lf 42336231399437) (lf 8781316786604770230280) (lf 42336231399437) (lf 42336231399437)) (lf 132507124760752)) (node (node (lf 7527046286980976582794) (lf 9150593952646429409308) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 1117010363385856086) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 8191327243009885143088) (lf 6107619411) (lf 6107619411)) (lf 3219847)) (node (node (lf 117110136348821) (lf 7527136367765052981292) (lf 117110136348821) (lf 117110136348821)) (node (lf 434217) (lf 1130525561388253192) (lf 434217) (lf 434217)) (lf 136903762043093) (lf 3473749)) (node (node (lf 15100797085) (lf 954862083089530932) (lf 15100797085) (lf 15100797085)) (node (lf 15235375299) (lf 1130512369261789222) (lf 15235375299) (lf 15235375299)) (lf 843877) (lf 810740300963545128))) (node (node (node (lf 2483134469) (lf 128649974824967) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1116998268758032448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 7969930263337716285448) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023603)) (node (node (lf 1695883) (lf 774711501729923112) (lf 1695883) (lf 1695883)) (node (lf 106114751783081) (lf 128649974808666) (lf 106114751783081) (lf 106114751783081)) (lf 119311307415701) (lf 3162391)) (node (node (lf 188425) (lf 8855392013067104190508) (lf 188425) (lf 188425)) (node (lf 11584834534455803985946) (lf 1130485979774369812) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 15101305037) (lf 3391845)) (node (node (lf 3422904355) (lf 1116991671688183860) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 1103489672657010736) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 864785690750451719))) (node (node (node (lf 1122439) (lf 8264952078723155656732) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 8634085144969901506636) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 8781316788803793485836) (lf 7449862223) (lf 7449862223)) (lf 2023543)) (node (node (lf 1187981) (lf 8634031081983163662376) (lf 1187981) (lf 1187981)) (node (lf 1482931) (lf 9150666047623862812768) (lf 1482931) (lf 1482931)) (lf 118211661586583) (lf 3244331)) (node (node (lf 6862900449933387776138) (lf 8634085127377715462188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094009373) (lf 1130507970141470742) (lf 4094009373) (lf 4094009373)) (lf 123160269340878) (lf 3457393)) (node (node (lf 88253503491431971867082756) (lf 7822284280641524072506) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973270537) (lf 1130514570298343492) (lf 5973270537) (lf 5973270537)) (lf 15906726093) (lf 1080962875944468532))) (node (node (node (lf 1155211) (lf 9150449837458353291292) (lf 1155211) (lf 1155211)) (node (lf 1062946280693858444) (lf 1080980466318393428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461298487312) (lf 8191237155624174780436) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 25502318652)) (node (node (lf 10403094675) (lf 9150666016837537234984) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 138003608412254) (lf 99517816152213) (lf 99517816152213)) (lf 66526963769431) (lf 3522875)) (node (node (lf 2080595991) (lf 837768493448773684) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047702576) (lf 1130525562596212762) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1013431976714764496) (lf 3506557)) (node (node (lf 10847144907794660253702) (lf 1116994970223149114) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 58829979607107) (lf 1130534362313244752) (lf 58829979607107) (lf 58829979607107)) (lf 132507192090799) (lf 1008918476045942860)))) (node (node (node (node (lf 1335435) (lf 123154362826848) (lf 1335435) (lf 1335435)) (node (lf 92919941079177) (lf 1008911876090445888) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495237412451287052) (lf 7969669054559328321544) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 974899)) (node (node (lf 385041) (lf 1053928081826037788) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 117654590095446) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 7969930296323065118788) (lf 14430134467) (lf 14430134467)) (lf 3416479)) (node (node (lf 954862087519248530) (lf 864785693166534700) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120705065) (lf 1130485979237498892) (lf 8120705065) (lf 8120705065)) (lf 1117015867454570708) (lf 3359067)) (node (node (lf 15101075613) (lf 8634031088580233429044) (lf 15101075613) (lf 15101075613)) (node (lf 5704884293) (lf 1130525563401519142) (lf 5704884293) (lf 5704884293)) (lf 8121016361) (lf 92368037249064))) (node (node (node (lf 11074084997) (lf 6346436651858344083484) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 8855491103254022799424) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854107422429315212) (lf 5682263784414951669772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1859795)) (node (node (lf 1433759) (lf 810740297943646248) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 131948912361562) (lf 106114751766673) (lf 106114751766673)) (lf 9003002017000365523092) (lf 3195163)) (node (node (lf 729109) (lf 963864884968865836) (lf 729109) (lf 729109)) (node (lf 1126004372998078618) (lf 1130496974890811412) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 14832738461) (lf 3539301)) (node (node (lf 12013838499) (lf 8855446060660679245876) (lf 12013838499) (lf 12013838499)) (node (lf 113263053914246) (lf 1130517867491098672) (lf 113263053914246) (lf 113263053914246)) (lf 1630363545429098538) (lf 94567328858156))) (node (node (node (lf 139273) (lf 8855247889082935050268) (lf 139273) (lf 139273)) (node (lf 11068316686594672508964) (lf 1117004865827799116) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16040730831) (lf 7305604284502109274124) (lf 16040730831) (lf 16040730831)) (lf 7986798679)) (node (node (lf 11879456905) (lf 1116985074618417192) (lf 11879456905) (lf 11879456905)) (node (lf 1532083) (lf 1117021358502264932) (lf 1532083) (lf 1532083)) (lf 9076798002144061571270) (lf 3457325)) (node (node (lf 1286173) (lf 1080958476085919788) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 1130525562327777302) (lf 12953575611) (lf 12953575611)) (lf 122609909481630) (lf 3424627)) (node (node (lf 99517413531813) (lf 954865382295502906) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436383241) (lf 1130534361507938372) (lf 5436383241) (lf 5436383241)) (lf 15906480301) (lf 1053944574500093959))) (node (node (node (lf 1155085) (lf 8634031075386093895708) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 9150593983432754987092) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353741) (lf 7453367393773962166294) (lf 132506252353741) (lf 132506252353741)) (lf 1941725)) (node (node (lf 12013723795) (lf 8264952087519248678956) (lf 12013723795) (lf 12013723795)) (node (lf 134152566636692) (lf 1130485978969063432) (lf 134152566636692) (lf 134152566636692)) (lf 8120901719) (lf 3227975)) (node (node (lf 6375596055) (lf 7527136372163099492404) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1130500274499485732) (lf 5033730115) (lf 5033730115)) (lf 15772442819) (lf 3408255)) (node (node (lf 783718705347707014) (lf 8855491099955487916090) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 99740291233317385788735498) (lf 1103512765488545886) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131957436039342) (lf 116557561495636))))))
set_option maxRecDepth 524288 in
private def p26337 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c35280ef00e601440e7802b001606cc5c68049008a087c5a58b35163203240b08082864b014409484c30276356c2ab41cf86de014435b86b90d261a5c378869515f207bc192893d171a073c0054af98c7a341410f8137163124f60f7832503aa2e32456cb790ce619c41fb838112262fa40a384671092066c0624325864a165448142a98ce601e40ae80f702662d2a01ccb6100a2061c05086730c7a18ac2a582a90a522de403c815d115a004401180e901ee2ecc5a5812905f61adc0f78693171a1b1c0d982f10072075a35ec0510ce60db413c829d02522e8435e81b5121b07cc351c69d0d9d0aa62a2854b0a82061c45a8af90ce619c431d863117e201f468388ad09d22ecc49e890d128615ec2de87430d461db41548b7902b60574012840f0186067c1b642a9865a19da0f8c6710c7618c445882a903e2064c0c68c0116f2152c29488af17e2341c27441f1855219cc31e863103e234ee1b6829d061523e66a483f50d2216f441fc77f0e8b1dc43a241f1907e19c445c867311561e544568bb3046207c241fc7950ce622ac458883f02b634ea154c795031e22cc1548b78917b1b3c053869d0d6522ce3398d528553063c3ca88ad17660c041548ba0915b19cc33887938532092a154c8b10ce622ac0a3883f0f221e4c3ca8671117202840da823103e61b3434c86af03e222b41b680c305262f1445e8c011a92151429480a711662fc415480d3081622ec23f8bf6917b18c4315855b0ada19b419088bc83e31e443c988b101420dbc1bc819f178a22cc6a6854517ee028e6688c00814319cc05180a502ea02845bc817716c207c46ac8d5706da1b8c18083790d262e845e286c903e6357c6aa81af17661e5468641f181422de40bb8b6100b222d410081f106022e84101820d171a2c640248d4083e3080431e862b11f20bec0f4c1e9002607c247cc6730c7a18ac5c682fd03a223f40a488f8814305d4050809d0ce601e40ad815d02d2057c0b5801101fa2d2c59a8b61006a020c35386970dca355c100813100d62c626abc175014a02743398d5906da0dbc1bc82ab178935563398175040235641b6836f014a028404e867105561b8c37286930d2e1b243538d57016e092c6aa8bb3180211742318bf717e2357c5d0830116c205dc5bc815b02d205ac5a58b35082a00d40434d5f814a028c6aec1b503e5355e0ba8d5716f205dc0bd8b611802157c66884cf09b22fdc5fe83cf17d1355e0ba80791aae35542ad8c009ab305d405280a30142027433980b501860a7414982991aaa2e845e28bb3180206d42af855b03e61b2436586930d2e1b8c36a82ab046a35645bc815d01fa03dc5b08b4b026a356e2b68bfc9ab318c4315817702922d84267866d064225426abc673033e056a6aac67302fe05ec5b08b791aa703f40ae4d518556353e05386e30ed21aaa6a6c67101a60aac37186930d56029c22284471a8d352e02180909a9319c4229844f1a8f2fa46838bf080d7015c0354d45896e04823abc05b053a06ec0ff46a18d421d5a6a1cd3f16f1350606e80649a7f19cc69ec07902b934ee0a38b789263119c2bb48b5926222d44b0493f8c7a18c41854931926224fc600856d0c6218ac336493f929218c4315854b127e34d628c866c926325244a98545126230024afc6730ce20a8430080c106d922d64ad859f0b3222d44af8d351a7319e43388365058e184c30c81c788be18020e2c1c5038e191269bc6530d0134d6190891e82cf051c0b34d338cb21a3a694c6551a5134c63518d2f8eda19da696c76f0ac534ae32f83b9099134a616b82fa9a4b15943b7c72f0d3f1a7c3b7867692630d642a089310d461dec347865b12b524c64a985410e5a15944a98d250a0224c2692c5570cca34944a94d27838200a2692c65309d6143433689609a471c4c3b8872e9a4312542544d1f8ca219b23afc75f0c4d1c563b387149a3b117468dc0e50189346639387330de9345e3888d158efa1c7a38dc77d0e35344e339833f06820b9412446ed8ece1bb2165c2cb05720312688c023004a160a687c1cb05360922686c2990489123e14b8248890f121c058848e9a17004401283ae837f06fc0de83429a130cfc1a1807b037a0a6412444d589b213540814d0780fa11841c7840e9a0b195417c4d039a0630dc1e88c309a070f9c1ea8c2e9a030ab467fc6c90ed21b8a1a1c673068533f605880c1034933ee02e83be99f30b6417c4cf7816e02f40144cf58cee1ce43b38772838306fc0e0864499e7017423083bc99e3118c2074cef81ba06140d14ced8a6e10f2675c6330c7e138a674c44508ed159e2a2856699cf03740c281a499cb0374671c05700cd33866688cd699bf03d408e41ad8a6e11020d3c1ad015a069a66ec5df0d0119be328866e99b711742464cd980ae037c1118068859b038c16644e7852a17fa270c4e70c6a13822b9c5730d01335e5888529162d333603e83891999156622d805d070e0efa2abc5590182155a66ac45b0919334e02b80e100d133460c4856f08ba156a667c05701c2019a666c42308b2101a665c45b0779332629f8680998f0fcc2968cc58cee1c7c661c77d0ed933060e182448e6f1dc439b4cbf84be19dc36f87590ee932f631d862d0bbe32ee29b868099730fcc2994cb78efa1dea49bca13069e24da65ac49b093a00a2659c2a504bd) (q (ReplayFast.packedGroup 6 0x34fc15481690022008c0af819b05f601940f38d53019600dc10a8d7581060aac6b9c6a70ed61b926b8c3011ae22d526a6c2a902d235326b8c133026e2d045848d6f807a01aa021c187008535b63388a3f0bda28ea45ac1bb0e9f016c0ff46bb80b601a2081c6bb0eca1aba021c29d01ae010c0dd804500ee22d402d802b0ce60db4062836f06022be408182510e9e08040ff4d6b80a2110c338863b0c622c3c58386e708b211746708b1109d22c5c2dc84c715251b9e140863916261a760538609055f1acc157869d0dcd35a61008b69042e01a45804d67842e2c026abc21715fd1d3e22186790ce619c46ab809d014a357c6b082ab0dc61a4c3a78d6519a2119c23186151ace05dc5ae8b5b0c1216e44ff81491585359e5b98b7116de18242dc858b0be535966b28b7702fe2d326b2c17702f62d7a6abcd5716aa359410f8d629acb016c0348d63826e2c226abc8e7088606ec02d8003019e355c583821f03fd355e06986711aae341c22d846717d618e45b98bf50b72087c29488da9aaf033c33c8d57043e2c0458786390c26116467086070b162afa6abc0cf00b619c40348b010c7211646708b110b72236a001c2810ce20aac6a886e30006014402a869316a62d643698d07046e16e45ad48e780e201cc5b3463981a6033c58941038376011431e862b1a960bec0f74043853a01dc45a805b005619e4339863d0c5609c4473818706da0dbc18082f901ae031457c8b031a96010c6ab8d6305e218f431d810316822cdc59c828102ee18e26b1c671120a17b4481463980e2110c0288d5101a6033c09980770c7618e457e8b490076116422d809519ee10cc1cc4d6196d205dc5aa4d5f96ce05dc5a940438cf209c46a58d5b0086355a6adcb551a9b04cc5a04d4b80ee05b46a5404380ee094c5a98d4d0122010c6a14d578cf209c403b8b4f1aae02440b68d529ab31c0c1fd4d578086354e0998b3a9607354c01d8b029aab08445b448e78026354c47346c18ea61b026a9c20100b6035c0328b03842a2dfc10b8b02842b084410a8b0891cf07ec0098679053a01dc45a827100b600ac31e862b06020be448788e7118e2d4c06b80911a9b05b46a1c133167d2e0e0c380c491cf243c013801300ee19e433888ed118a17a4479861501b6025423d843300d20efc5c181d311cd2e0e5c18b03079a2e12463c673045e17b4463490f8ce222e42f688b6916b19cc3388d42805719e43398671005622d403b890f03260a7435e82711a87070c1274193921e2e345d08203121e2e345d081b100a600ac12886790ce6064c04e80a502ea1af45e2827105320db469ac36f1219064e0c986bd1789064e4878b8d174206c445a8077005619e43398671054609c414c824f0026008c0508b7900e2064c67880d3019e2fdc6678b18857f137c09741938ce60a6433888b500ee093c00c82bf088635240628193180133c613e8053127b1ae4053490f830e22d4015826b178a243c58c804f04d22ecc13d82bf04a219cc678836d053a2e841048d5d0d921a4c49e4cf1916a2be45bc802b04d62f144878b19019e013c1348bb304f601cc03b82bf04a20dbc1b28231042e24f4062869308861b246a88d5d02ee2e841808b6095f305ac154493d842e033c37182ab06de068c0b6813d1695243e45a804500ae0afc033490d855633fc0f948f980ae019245ac02b0d7a22b633c86730ce209cc13b807b05321efa15fc02b0cf219cc33880a9015a02bc1b682bf01ae09cc13b87bf837a093a015c039176600ac35e8bc504ae2cd406b803917661af45e2802b04ae2cd403b8253171a0114118809102da2d2c022813d00ce2c623ddc6711a0e10ac2138be917be0f1c5fb4793814e1afc378c76b0d591af60c3867305260de41b646b9921a1aca192c03b00d10aa6339807902b508c631e863100b2016c18540a1831a34fa015c0a10056080411881e9171a08441bc8bc4846300ac100863d0c560be417d804903d606ec5d08207041a2c6466c8bc48143061c339836d00560a741498ba1040e2f12015c0a100722ecc03986730ce218c4315802b0f72253448782330462061c192836d123602bc061829d05262e845e281f30d9a1a6435782a9127606ac1908d3512a10aa63dd87b90986157c6008d490552029a192c6b900720c945d946b996c20d941b78039176619cc015890f0ce2253411887bb0f7e1ee405080730c7618c41bc8bc51a9a2fdc66880e51802031422d8be909d2131c49d402b807200ac5d940398ce619c403d8792805700e4015832586de0c045d08053036a0a0c0f986c90d261b8c1bc8bc50556031c02c8bc50553032c0678b351632091e01d806683e3109c20540398056061c05088b50ce619c41ac836d060202d4061827905260a645d088b3178a2ecc02981b503e62de403986cb0d9a1a5c34c86d50d5e08dc2bd80391802352429480a717e2034c065840b17ee109c59a40399742014c47c80a719a2034c5fb402b830e02843398b6100723004015836d01860a642af8bb309861af407480ef1a8500ae01c8c0116c20144050836f005609e41498299178a2ecc0398d4d039f33445fb402b807230045b0818703e2028445a86730ce218f4318830b00b607ec1238bb305522de4077832500560df40e78bf10d6f01f467841cf8ce20fdc3e288ac80571ae434b86950d6e) (ReplayFast.packedGroup 6 0x10c0018201005619e44a086150d3a095c5968b21166218241e988a11ae22bea34ec67112c6179c34e494180e622e40c78043050218ec318862b19a2355412b894b102635fc33684df12ce25042a584fb17f535560398b2516422ccc6aa803690270a043398671129624444b185e70da5085600088b9031e010c01580030502080410a8d43171e2d9c5d48b0708aa033c1e983d7079a2eb45d78ba7199a2eac0728cd11afe357c5d88529102535fe0c7857506ca06aa6bec6ab0ed21a926a1c6730ce201ec14c824b1a8622b210ac0590ce619c410a807b0532092c12788ad002635ee06a8066842b063c021802b000619e45b3821501c235c43038613114135e603b803b012135de33986710bce27e2450c673157e27ec0a388a09ae301640338d6b8cf600ec01e8172842b00ac5d48455031e010c4738001117201640018281040219e43398615175a034c3048abf13f61b4c1e380af042a2e9a4b2c5e712c907c622c81f09ad3114422a8be09ac71a640a48d4c9abf063c0218b6711ce0164062845d1aaf07dc5d88d558d9a05ec6a9c6991a9b1abc0534d4380ee19cc3388299049609a41124ccf8eca1bfa369c18f008619cc1b6836f05621b8c34986ab0d92029c0fb86d2963f19cc3388ae313f608bc15648b980a601545cb46d382922d9204dc1af049d00de0da81f48007000401580370006031c45c8059048e2e440c78d4d174606d40218b69018e026c03b828b04022c240688bbf19a208945e180450da61a5c3658b1e8da701dc3e286d50e061b4c0f88bbd0b7214a411b83fd04a22d3e208809483e301dc33881f091732d546b180370006031c02b8246916708bc4fd4003806e01dc01587c500022e4414580530402000c0ba818d16d201c45a74003806e01dc0008b910056350c6a68ba31aa602ec06180031172333a001c1b50f8a0a2c02982010ce2010c5b4800303ea16445dd8d0711662ef405385b90d5a1a5c38186e5178614a41ff837d077d000e0218b690f8a0a2c02986cd0d321abc053817b178633440018bbe9aa700045c8802b006e35345d181b500ee350c3e2828b00a6080433986710c7a18c411880d7061607cc06280430d9a2da434c86af014e05ec5e1846708c62eec5de85910b7227e40a48abc9a9b01dc33986710532092c134824f0026006406b80670449350e339867100e201cc5b48ba31a7e0a64669c023049d333e3e2828b00a608045a7c0a70d5e1a643668b1f80a619cc33881f31aba06bc5d18299049d22e657c8d609167010c5b4817b17861b9626c855e842b01040334037800200ac0c38037177e2e444568039174606d4145820100a607cc36686990d5e1b2c34b87030c7a18c410a86e506151f16338845108aa1f0e5de8d0717751b960218b6900b222b401c8ba3165201bc66880e51786115c05380c916121b4c3728365018a003c66746e5808619ec67788cb02e51b4e22b845908b62ef45dd86a78b720e0429483fe842b24fc0218b6902f633445e14037972222b401c8ba3036a0a2c100805303e61b3434c86af165201bc066844b014e05d449f804316d205ec01b8bc2808701e4459403780a601bc225828b0d9a1a6435780cd014e05d436586970e06000c2318467177a2eec2dc841507020fea001c55b0abe15b426c8bc1079e2eea000c02b0ce60a7402188ad006e22e4001817506da0c040008b551a9a3582000c36f02ea027414380730402016c10a82570f860aac37186e50d261a5c36986a70f8a33440728d65018a0aa40b4845902be020c0008035046e16e45a347c58cf21854303869d8ce225942f68968842b05d410a8b1e800700ac45c80370402010c4568039053a016c339818706da0dbc1808b4f00062c7c34e82531646087c09b8afa8d3b2c7c028828700e619c431d86310f861a745988cd101ca2ccc062845908b62cbc59684e90b72131c4a1400386de095c00184430896115c3e180c501ca06842ad8bf48f8719c43e285ed0f852d3e5aa81371612356c465c03d19c9000e03982570196000a45dcd0717cd22e601b8043115a00e40158ba3164e22e4065806f04020a74339818711760db41b7830116a6000c09b825b160e087c5be48b9808622b401c817506022d4c6af82a902d2350a01bc043115a00e402d803706022d4c09b8b0701ba22e245dc44b08ae2eb46688bb0917304cc032803d167d1e565b78d0716e100de6b8802b008622b401c829d00b619e43398671030e0db41808037163e1e541298b231172185459886090dce2bec10b88f3045e232a373c0dd0dcd22e609b8afb007e334a3cac05106de0a1c03982150d3a2cc407282190ce21e5445c80c50b721164597469d81a6112c34e42af855e029a10ac17716420aa40b48133163900de1b7828700e6016c33c867104ae032c01b8b3b0f2a22e445882150bce153c45d8b5f1a3a185259dc05b1aae084406e8b4f0dcf00fc03442158ce222e43c885ef1aa100de065825706de0a1c039805b00a200dc0a18177042a085c1088b3b01ca0374373844b16252cee12b836f00e619c459d80c5001e01f43e285b900ca2c4259dc17700a2110c0998b3b1ad6116c3734b3b80ca00f401f8b3a806f032c02d8037042a085c6aa8b0116c6037401f8d68842b0dbc33c86710f2a22e42f385ef1176000c30a8d1d1ac900de1b7863d0c56))) (q (q (ReplayFast.packedGroup 6 0xa84661836c9157035c6a542119a621bca028cce100a200ac108890e8a9f2d9c2dc8b7084230a8c028800119c20842028cce100a2153c108c2070422085c5bd8b0500d700fc035479199ae2c022a7c0391a8618c431e82a10ce60144185804311ce33c41b6836f19c219c445588b10f221804221846508be11ac1578d5101a62fd45f5852916e50abe0a4854f16ed01461508d4319c208c401c86310ce218ec18085fb0c0207fc301844308d2117c2358023037613a405088e71aca014445888af116e152c1dc8be680a319cc18082a306da0dbc59d8b0300a208445be8b23171209ec06682ae9aaf25442a589469aab19e43388cd108d618642fe4d43854219c406086009a7319c43004d0188be0312678c27b04fa2e3a673c3d3175933861518003054219c44af8cc39a7217ea45cc0f701411bc605386f10da90a9e45c82a7164d2fee3388bab1a0e2ea25a7c05305021a6258fc07b053219cc338824f035e33c2042c67108161a74208802d01092b8e0da859103f125060298d5d03ee16445d449118eca1b3245cc25b04ae2df2094c67108a211545cc8d07172d040e02880a7020604a2459c5e70561211e3be86f2906f03942ba81aa8d3b19c403e8d0708162cb42138be28aa319c451c85e91ad90a9e1298b228007000c000893e800700043398671054e000a033cb990b222f82001c0670002000c34e8551173120566b980868e53353c1564551800200ac3388d070aa11a6605386978d5e0afe34c86cd1ab9091e3388b6516e216446838b6e8007063c0218067000200ac001858d16c9000e0158247031e019c00180010d3a010c47385b9057e2e7c11985518b162e5a15fc45100b20a0433d86790ce218ec315817b0a5217a45618615156e15445cb845b0ab20f0c5ca84d107460afa2a8c671102a0e041dc83ff0e061a5c3568729014e154406380cf0ac22c146b88ce68eb7189c33b8cc30eb5204e3b9868e8ef7192469987738cee330c3bd475197c608cc5fa46d38daa1a5c3658d5c8d3b019c2c6802a8d2708dc36a86970d9607ca31cc7730ced0afe25d8a74848f063c02188e700ce00ac0018281040200043388b8f16ce014c2c88ba91a0e08cc1238bab176211440bd8529014e1ab435786970d321c0c36681f30ce216445d48d071756114400485ed07fd0856022809080cf063c021802b00060a0410080010ce2019c6838233042a0afc5c78bb116ce2eac22b8075048e014c0c782331aad17ae2f580a6848f016406380cf01962c1c1238b268bd71abc34c86cd03ed0afe3398671054f01ec14c824b1a8622b402c803b1af508560c780670466010c0158003050208040008215054e16e42f58b65057e2e7a2f5c07300a606d401b82370d9615263b586d4857f00ac00082010006019c15385b90ce214a455e42a780e6063c11986711a0e010c02c8b7117322fbc0bd81b508ae33c406380cf01962c441238b2e842b01cc11986711a0e010c140820104a2094c12b82150c06182415282a7057e2dc45cc8bef02f6014c01b845711790afe100867108a216e42f5854900a60afc40a4549840211442dc85eb00e619c46aa80770a921a64366803717362d945bd80db08b614a4022848d0c7228922a4c0770ce21abc053817b0a92153c5b18b731562289402280db0c73067c04845eb80e62ccc5c58b9f17ea01dc022805301b6025401b841108661b2c5ee869706fe356210ac23300860a04100821508a216e42f987510d321b342f58b9f00a600da2f5c2010ce220dc55e8037057f14a45b2421584ae094c1288073046619c4683804305022cbc5b88b99170e2fbc0298037008a115c0bd86cb0d9a1a5c34c86bf0d5e1d4405385f301a608bc10a8bea8467119c372421580ee19c4683804316e2036c22d80910dca057c5f7817b029603ac6a58b4680cf063c021802b0006000433c821500ce08cc2f58613057d17ae129825100e622e414082010ce218246bb82a7045e2af431c85eb01b607c434980a70292153c6688b768d2701dc03988b90d5a1abc34b86990e061b3401b8b9717322dec1c083fb008a2d3a31cc07311722e6c5f18b73006e11546b186cc857f19cc33888b315c508ce033821500e6000445c818f008600ac0018281040219e41198b65036a00dc36486cb0d261a5c37186d5046e16e45b881f10c2a2dcc0698609163d08ce33c82150466019c0398001117200ac001828104020afc30a88130d3a18e43048b9b036a00dc36586970daa179c11b463980ee063c02182810ce619c44508ae3157e27ec0448d71011e17bc31c840b01861b4a34ec0730ce62fac6b48b9901a618240da8cf1157e05244fd42bf842a019c03980011172063c021802b00060a0410080db03e21a744098b99036a00dc36586970daa08dc2f388a11ae20afa409c6710b72181c571469d8cf2184a15fcb99162200dc0678d008467019c10a80730002063c0218003040200ac33c86730ce2252c48889630d3a08cc2dc85ef0c2a036c0f88b9916e205240a38cf1108e033c6b88ce080cf063c001802b00ce204c225845708aa2f8c6688be680cf010c02c863b0c62031c06980cf01962cc457d8cd11ae2019c67380110aea0afa409c8ad042a01cc00088b9031e010c0158003050208043398941015e02c41b688130342095c2ad8d54928322b410a8001031e) (ReplayFast.packedGroup 6 0x18346734d63879a2f7a6afc1b9036e1d6a6adc9130c1a060c6acc0631a97153c5bc4d49965e2cd42948d438b720ffa69dc68917e134863448bb08f570a143d54cf1879a2e9a670c7a908aa114c0c48c0099af06240c38bd096ff0d5c3ad43f7850a0cbc003800902a20fdc11d4b438d122f0a59ccd0717dd2cde2638102960b35a45f4844d17e12c0e5e8819116ad2bfe0f88bca95fb1efc13f8ba49403239c5b381b507091e56338844f08a61e524edc9db05160a345c949db97420a245e94913830a24fa45dc8bb17dd23862078be707120f345ee48d78712234e1e68b6c918b1a245d248bd974e0f345fd48b987a62f22196c32d06620e0e3418382916316e44f54385917a07d21c1c383070a1d6a3f1c5b917491d763b8875d0c4d1f7e5d982d317191efe142827b17691ebe06080bf0ce211443008c008f5b16e45f747ab851a2eca3d4c0c1017e34e23b6c4571a911c86338867316fe2e8c03d87be8de70a5430046d98db22de2169c1bd05a51b661978bb284cf01dc338867304ce092a354c2950c2119b65d1832f1769183603d806885a719c4339807b04ca09320adc4970a8614ba06fc073046901a6338867305a50196032806916d2359c0ad8b3900ca08046b7406982b62ce403282010c1a015c01e80df00d11836580806380c60192135c6d90e561aa210ac07701b209ac10a454d8d7a2da2169c1c3052e093a0f3c107021621fa0adc10502b6019418b8065040219c43ea813d16020374036415b8c5618f417d41358c1a17f2050c1870d7a18ac31e88b901422be417d8023002222b40f340d58efe026e3b8872080cb026c093863d0c620c2433980d50306019404d81270c7a18c469d406580ca035604d867101aa1eac09b81330de50196169809b0ce2035446d87ab0f5e19cc0c1815d02b6004407b819f0336238403285450a9a159409c813515f915362a2872f0e621dc439987210f0a14bc30e868e85a7026c093863d0c620d64184409b8ce2035446d87ab0c5618f4318866d118a0bec17c804905a6026c19b8309030a03d46a0812f160205045ba84cf16ee1514470819f0a2a337a04dc2d30ce2035433688c50c7a18ac17d82f90092041433988c911b61eb43d587a90f5e1af40c386d3117203d46a08b69025e2c041b283010282033c5b28b7504fa026c26786cf16ee0abc395854d0e3f1acc05342d38ce2035433688c50c7a18ac17d81050ce62324469835b0e261af40c386d306da22e418080af04f20a645b48b6503462d9c169816d04ae2c82389cb6b00862d5a336c6710ce603543d7866d169a060c0ae801101ee2cdc09e8ce515fd19b6173867101aa236c315863100860c4c18d876d11a623d4388866d0efa1c4c38f88d70216125459c852f01ea047c2a2819f11c11db6327867101aa236c3158631063623d433684eb0e26235c0858d208e2719c406a88db0a36145c470855719e11bce59c8b01007a3502369cb4d11722cda12dc7710e25035612d833701a91a4e30489fe8aa319c4339891306b6248a169c05316ce239c0da869281ab096c06a8b6916d618ac318867106f619ac1b98a351ab228e2159c63d0c620c1a04dc0530ce219cc6ae81f301362d9a12dc0d504b633845b440d581aa1af4169833716d60d6c19b86d305760acc15e86710bf615445bc46d3866e2dac169867106b6248c163896912c6164c4ae42d38ce219cc48982bd05760acc4ed86f30ce619c44ff836d018217f401585e913f10356338867301aa0b4c500890f0da606341b682c713fe27e42fd88b08da72804128803905a619cc33880d50fc61f7c5b3876d16ca0a0c0da86d304751db6315863d0ce219cc10e8b6305f21db44bc4a0185a6035419b867104a219cc3f286f313b60adc1258b670c7a18c46a18cd68de718ac31e86310ce219cc183821d05f219ac4bc831514010b4e16983370de51db60e989f28de7035416986710ce62dac5b4837b06e6276a169c2510072096c5b38b6904a6095c5b18b21008a0b4a12dc043117222bc6ad40d584b62c0c06a42d391562ce409e8ce51601035606a86f30efa1db41a482d28e0b19742a3868e85a72bb433b425b84b62dac169825b16d6010c5ab80f702662d0a219cbcb08a22f4a169c1831a7d096e58283590c7a18c412d80430611096e12886710ce62d9c12d807b035e093206ac34901aa0d64582833905a60cdc12dc2510ce219cc5b3807b049a092c0098027037a070c05780c304f20a3c14d840f16c62d945b48b7916e2096c02981f300ea114459086cf012a1cac20886b30e0a0fec1bf8b6d08662dcc069835d014d2c161ac8b0506b6335c31586310ce2352c1bd8a35147219ac6acc5951481352e31e86311a8708741834cd78c5618f4318867116c6096459082f90cd6335c4e28d31939616544e94cd784a20bc44558b38960b0d6419bc043044718f4318830881ab0d2419b8b0519ae2c0c580803b1642096412b8b6304462da201dc03b01aa338a678c54516ed335e1288b6b1616335c59580d502d635e266bc25904ae2e041118bb4960b19cc5828b6b00f2010c5ab8cc383062cee0ae80f702622d0a021c18b00852c16339890f16062c140c3836c960b0de41288b6904ae2c84455813d16712c0e0c688b9008622bc35e8d5a921f0a841498002916317a401548af831a19c433982a30006)) (q (ReplayFast.packedGroup 6 0x1164207801b1a352f5e4a08b9717ae2eea5e3c5590eda01c40bd817508562504143804f014e1abc3b286cd0ce2163c68381270d322f1c69dc6711a0e0f4c5e9c6bd17912f1e5978be28d3301f43388698965f0a1c0278ae3173510ae2ac858f02ea05ec038832f0d1210aa45ec4591afd22861c480d9088110ae21580c901a20cc2215cba1036a0a143388d0700fa1db402780a70d5a1dac36a82350d722f143dd825707122cd4215840c8d7319c46838be900fa049c1e98bf70d3311640738d8b081d05d62ac869902ea18343d48ba482eb1a642c7807d0ce222f40ba80c30532103c6b88ce088ef0f345e34175917a156434c89410b1e05d423b89db05020a2c35e8b9088ef19c403e8673049e009c2068411081e116412582511a0e1db40bd8071009e19e405386ab0ed21a9438687af0d72099c04786150a8a2cbc4508477173616445f14b2f8ce2179c2f48d77028e227a4a0c02b17a522f6338858f1a0e15643b6817b00e2013c5d98b8f051622f40ba8d53128122f62c7807d0ce2030c207838911792506366828b041a250234cc69901862cba678c0cf01a2335e59481f1177d2cbe2ac86710b1e341c03e840f0712238634487bb9ac62fa234cc58f02ea1a643068cd71ace3334678417580fa049c3388673018e033c06480d102ea093c00c80c508b22efc1338b308d3315641ac89db0b1e1db40bd8071009e029c35587690d4a1a2434c47af805a021a35ccb3107a62cb234cc07d00e219c43398bb30496093c1288027037a10345c684110f7600c40438b348b1f14a42ac876d02f601c45f8858f0d722eac3d78bcb053a0a4c34c8d8c8f5f14a42ac8d3a8d73163c2ac852911c11a660678d7a8b1f15642948bf10b1e2eac143876d02f601c40278699014e033c5de86bd0f5d1a662ac852917e2163c5d582870d5e1d943668d3b17961a643d48b988b1f15642948bf10eda05ec0388b2f0b1e1ae2597c0cf01922ef41338b2e9b1b2e645de8bd784122d3a470cbf105321ebe3448bca8f531af400046b9809e19c4339807b00d2093c5cc8019004e06bc0de828b170e08141c283bf00cd1a66027820d1ab9163e05b85590a522fc43b6817b00e2013c338867300d2093c5cc81af037a0a2c5c380a7040a1ae22acc6710f5e156403e8d0708ca23822acc7af00e2013c5f7869917ae09e414a829f05420a6c5e18b9f17a22ec406781b5041205e42c78be70ab21ea22c7c44d0b1e0e125ebcd890d331ebc5f78071009e2fd4068844517ae09e414a829f05420a6c5e18b9f17a22ec410481790d312f5e5eb8d3899ff08241588cff1ab92f5e3d78bf508d20f4c5f347af8f5e363406180b50a5219c45eb8d070816108c1ec83e517a9365602784531aa63652594c0cf01922ca26cac04f0d9a0f345ca8bb9036a08240fa48bd8a5222f25ebc3d917c215641f28bd684ab09543ad4d918ce217e23d7cd8d053e0a5413c80c3016a14a40bd80710ce21ebc6ca8d07081e0e246c883d31b330f7c5ea4d919b222f8a6cbc209070936560278beb177a2e6406884491b2706d449ec20912791ebe6c6829b017614a43d74d7f8ce235fa6c8c3cd17b136366c48d8c9aff01f4207801b1afd35e6338867300f6093c00c8d789aff19c403e8d7f081535e633c86710ce601ec125824f018a06f46bc4d8d8ce236346c7c4650c01363633886010a522fac23483d317c11ebe3d78bfa9b17006c0624d8988be34e26c3c6bd1785361622f8d838ce2360615086009aff120c0624d7b8d7a2ef26bcc0db04ed357e339807b0ce20a6c127802708ca103a3d7c529024e19ec33c86710f5e01f4232840b081e0e2422080d707a6031414d8bac9ab7117c57fc67112270a6c30047af87a62faa093c05f024d1ea61f28bdc870730042638b6086632cd40f88bf684472f445e68b2b0a522bfa0bacbb1164e2eb429481f11755049e0c180c1017e19c4093817516de341c69c8d5a82eb049c0c189130c1a239c0ba80c1017e013c3d48185030e06246b687af014e1ab43b586bf0daa1c0c69c8331029a35e411143318ce235fc6838d5f1af635cc077815106960cbc1988af317a22f2c1c18d429af72d846bd8bd29aff2d645d48bc91af703bc19781509af305340a780ef065e2d5a6b9cb5716b60fdc6a147ad8d121eb26afcd2117491ad635a80a68f53049c0c189130c1a239c0ba80c1017e013c3388185030e06246708d6d19ae1ebc19780a70d5a1dac35f86d50f5235cc6838d791af6357c077814a9abf2bdc3448bee95ef0cbc2dc85290a5608e411d8af70d0a0d5c6af4d7b96be14a45ad4d79980214a46a34d7397d21a245f34b398c1a34e459c4d6d9ada0a141438d3917a535b63068ba51a721eaa59ccbfb08a22eca353c7ab0d4d1ebe06080bf0ce234e43b68be70f5e2ce26a3c6711a8d33863388bc917a2341c2948bca99af2fec2948bb0824f049c6b64b038bda27a2111c0ef16a5049e09382230f520edc489860d0c6219c431d81870312335c5d28bd31ae62d5c27484c7179616e42948a928d4f2e941438bd2824f088c67087a90306244c30688e702ea013c093818f16062e945e98287014e1ab43b587031ae61a9c5e54d73844603040598671081e35c61e68389178d088e1ac8185044534866908bb29adb1ea40c180c1016619c46ad88d7081d35a6208840a9acf) (ReplayFast.packedGroup 6 0x157c5f482af099a04e45fe4685806e049c11c855b0ac2157c26181cf050a01c40bc804f014e1ab43b586d50d561da4386832f0a8219c447081b504760fcc04f82af0bf2180c6748cd105cf1d445ae42af97d208cc5b0409f82f201c404f423988ce11ac5f441b987ae0f4c5f6856b17d50266197828502f201c433886730a560fdc2dc83fb04761f9411c8411000a06cc0dc81b704a21a140a5815f06ae02043ad8aeb15de011404c42ad88ba11ac5fb41cf82f200dc03886710ce6073c1f7807d1a0e118c205840f0822009c1c482af03ae01a46af824f049a0a3c12882e71a8e2e5c5dd8bd508960824019869d102a0ab2173c6711a0e11543dd42af824e118c2af84c300fa19c4207838906fa009c6838359009e19cc0eb80691abe093c4ed828f014e1abc3b286ff0f760abc1738b96855f013c5e383ba83af118c1f782af17f5073e01b81cf03ae112c228822399a22faa0ebc037024e075c3068223175208cc2338b530abe133409c8bae8447183411182af824e156c1eb83d3055d088e22e8ce683af073c1468179006e1ebc11181d7006e05e403886c711c3049c5cb823308ce2d442af84cd02722e72363c28d009e029c1ac81270c7a18c4173842b84660c3a198cbc102722d52173c07b0d5e1d9436686ab0ed21b8c146804f0ce219cc5dd820908560ab614682ad0c1207de6688be283af0a340388179009e029c35787650d9a0edc0eb8b9900ce2ef410481f683af01c402780a7024e0e041988b9103ae030c2ad83d707a6084e5ce856b1735075e03d86ad0ed61a5435587690d8e01c402786710ce6092c12782510026008c0d781bd16f600c4109800b03ae03ac17383d7079a2cf45ce8d4517290cc61c0807b009e029c35787650dfe049c33886730b220f4c1dd84c30abe030c22e824f177e06bc6cb422380f601c402780a7006e049c3388673051e0b4c133824b049e094400c81af044623241988be09193119c3efc0e301890cc6356876b0d2a1aac3b486a500e2013c5c28b2d00620cc2111c071009e029c356876b0d2a1aac3b486a50fbe00c43f08b99164a0e0411147e1809e164410283848fbf1ab43b586950d561da43528071009e2e1c5918381005a088e11180828f5f0a340388179009e029c35787650dfe049c5d58b8f0f5e2ea411984670fbe2d4a3d7c127009e0e042c883bb07a6130c5d6845d0abd073e01b82ab17e21ebc22281ce8f5f2ecc03d806906b2276c0bc8071024e1ebc5f4823308ce2d843efc55f01de130c08147af824e0f5c1e98bfd17ee1ea622e856b0ab51b5e35787650d9a2ecc03d806917420d644ed804f0fbe08140d881f2855719c423582ab07e30a7c30042ab824e11ac2af82ab0ab20fc436b8233099a2bfc379cbaf02722d4a36bc58f17c22ea42228d5b17c5163e22684471756356c5f5455984fe0a245c843f1824e11ac33883f10ab2244c5d4455988d6157c261817900e208cc57f809f16a50fc6093846b0ab619c41eb83d30c020a6c157cbad0ad62eba155c46b02eb19c4379409f81de040a01bc175006e01863388d0717ce0f341e98bdd199a2fd201bc55902ea300403881270ce219cc5f782ab018e033c06480d117862ccc5fa86bd00ee2f441338bb10b720cbc3f080370522031422d8be70b1627e201bc0cf1786032459982671762027c6008b9f036a08ec36b87650d9a163404f804f00c200da133c28f04cd0aae2ac817518022fbc22883f117a20aac5d885b9055e1ea45cf42af8ab205d460082ab176201c40a186710ce61af45e1800304122d3c15788c88557049c02786710ce601ec034829900722e7c127836d04a20a2c0d781bd06de2e2c10281f30d921da437182ab1b0d0fc62ac817518021144038804f02f20a3405386ad0ed61afc36a83f10c1a2ec42dc832f15ee08ec002814a87e315640ba8c0108a201c40bc804f051a029c356876b0daa2e7c1f88bb10b720cbc0da823a87e305d45cf8559180211440388179009e0a3405383f1178608242c786030c122fd43d780af0186122c2088451014e1ab43b587030bce17a41fd800907091ebe5e1820900f6049c02786710ce6093c6bc81af08b60e142c88be68b1f01ec14680a70d5e1d9436686710ce61ca4215c251049a06bc0f943f180f61ab43b586950d561da4352817500e2013c3388673051e099c125824f166609440d7802d06631ebc04183f10447051400541758ab2163c0ba842b0662238406480d10f52088a470c1750ab2163c215833112820a1c03e876d02f601c40278671014e1aac3b486a5165e00045da8ce107a62f3447082228d73095c35c4b2f8ab205d42c7842b0662049c14886991a7611de35e8bcc866305ec0388477052233c423b8291066111de597847706631a243b68285009e029c35587690d4a19c46838be9178a0f4c03e867106622fdc470c25708b21ae66b487ae88ef1a2435c442b8b1e156421588e108ee033c06480d104460a4c66b44778ab2163c0ba842b11c2250403e86710186103c1c482791a0e1db40bd807108ee0a4c5eb8d95178f16441e68b9488ef11dc67048e180fa19c4061840f0712341c4704b2f8192034434483308857163c2158b2f019e032406882230d7a335a597c1750ab210ac4a082870ce2163c683807d0eda05ec0388127009e029c35787650d9a2f1c5eb83d3165e)))) (q (q (ReplayFast.packedGroup 6 0x8d2372c6e516ad2bce23780370cf2186423783d315de3644038804f0ce219cc05b80c308d611a44fc8b9717920a2410480a70d5e1d9436685fb0c061ca4128824b1aba2ea2577c0370cf219c45dd84690c3217e245cc60911712afe5da8b43178923ce5e585b9158523762f389ec918b2f0c2638b54917319c456185ed157d22c6304821711b90abe5da86891789073e4ed81cf0325051606180b70ce219cc127824b035e094448640378066049c33888f300b61834148803708860abc4588b391a721db445c894108a2051407380c50bde205a45cc76d0066049c3398213065e20543ed88c891630abc2218291076e113422981450d3204d4582414597ea2fac0a2855a855f110c223844b088a1b1c6a340378d7a0f6401b88f30522183402d8033024e0fc469c88b1055e22e446248b1979a250407386991162031245cc673117123164628bb287e30fc45758aef15e61a241094af3979a116c5e44aef95d62fdc22d8be895d7117c2348be291730cbc3ed8689018a039c5fb417588d6117c5fa4037824e00dc0ba817902ee1af44fc8b570abe136445c41758d7a00dc479829100b600cc093867107a605d436382af12822f445e48d07119222c63f18bca855f0a44306805b0066049c33886730426157c2ad82af028a1bcc19789eb0fb616e44648be08de72ea426c84cd0de5084e338867317ce2ec46008d07065e22c45f7417580e2013c01b88f305220f4c6b680a70d5a1dac381860d006619c4339817515d62bcc5d289411792341c1098bca82eb00dc0ba4061806601c46008bb100c20cb45f74aeb806e23cc148860d00b600cc0a181270ce6038c06287db0d121b6201bc6bd006d27ee234813716b10cb61c08d42806f0f4c01b817913f2119c5e4403787a623cc30689fb0d4e00cc038804f0ce219cc05386ad0ed61c0c01b8af3174a2f244a08d0708ce2f2c5e882138b72084c19689ea806f23cc30689fb0d4e01c402780a707a600cc3388673006e1a24575832f160627aa575cbb108ce2ea24fdc8f30c1a00cc038804f0ce219cc235846508d227e41e98bc915ea2ea45f38be1065e0a144f580a70b761a1c356876b0d7e1b540a78151000a03cc0788b7f046927e60bc817b17a123ce35e82b291db0a0c6ae47e38ce201ec3f18816826b19c414a8134902b110c093855b160a2f8c666856b17aa0f8c5f2447781ce11da386cbf50d122fda36bc1b513d6053c0a882350b761a1c07980f116fd11de03d828f0189112603e840a85cf19c4224844511750b0e16180c48427350c1fc8ba5082a099c59540378d5a1dac36a86bf02f201c46a386d707ee00da0a4cb9f0d122e8201bc6ad0ed61c0c35f8179088602c405b803300e2351c36b83f9065e10442098415029e2f7c59a815f008e024a019c0370066052406780d106fa1af404c41498ce21c340a488ed04260a743008000829320540a480370a8211dc10988ed19a201c4093867117362efc5f182e70412341c0bb8beb08a22d3c58f8bac88ef1c3401984771281205638688150d8e23b4000821291db1af41094815829200dc0938033102a250410986bd00061ebc119893e8f5f11bc33c86150ce22e5c5dd82090c121eba40ac70d08ef360c109c149006e049c386855f00662f2411984cd16ae04e45e74149806e1c34019821307a60524363800106f905261e982130e1a00cc01b8071009e11dc4a084550372073c37f87650d5e029c0a48cd10cf22e6c30a85910d2911de1e98037024e1c342ad80330ce20f5c6c08bcd0ad62f3a1beccd11799084e019803707a6334423b41b9824e156c109837d070206e43f2c6710f7701f4207421388aa049c2af84c30ab6013c1dd83d70b22084a3a8c6030bd21a52386c033006e19e4338845d08ce11ac4a0870d17920fc43a88bbb0c2a00040018609172e08243d7c8ef0bda23ca3a8c033006e119c5e9870d806600dc235894108ba19e433883d3179a1c345df86150002000c5cd8591041223b42f388ee8e1b00cc01b845d07a611da34ac6731aee27ea0e7c28105162e42019c037024e00cc06380cf0192034404c81cf00ee0f641f8822319a20d642a0863d0c621a163a8830e87e311742338be28447016c14880c4839f3344598409999a22efa019c0990066073a0fbc67108960fc46a341cf80fa19c401b8463081e0e246838bd507be07da019c033006e0264223808580fa19c4231840f0712049c111855a806700dc093809908c6156c03e8671081e0e2420584111a0e073c142817900e2013c05386ab0ed21a943428bd500660214470814517760f7c34e8257010d051603e8671081e0e2400d840b0cf20a4434c80c501b206b2042c09900fa19c401b8463081e0e2468381270ab60df42af84c3039e0a140388179009e029c35587690d0a2f5401986ad0ed61a5435281b5013e002c5ac8145099e02141f48be48d0b0f4c111c3d7079a2f6c2b58bd8813300dc09380990886157c111868517c208cc266870d16b51a1601b80990446111409384430abe150409381f7099a3344173813917e5088e2268447044502660e7828502f200dc0388127009e029c356876b0d7e1b5438183d90d0a02645f0823308ce2d6c2af84cd0e1b04e45f6468587b2073c1428037024e08e42af84c3055e1b1c342809f17c208cc5ad46c78ce20fc2157c1270472) (q (ReplayFast.packedGroup 6 0x18c433886c7010a2f8c6838beb089e1a12042c005013e11342298beb010a2fd2003c005000e1db407880a308aa11446688671117503c6002876d013e19c45fb8bf508aa114440a8d0717d503ae3e28bc4800f00140038ba501d62fec1f7844f05562ec2075c4530b1e075c5d8400788862bfa002c037006603c400280070056000c10b80698ce2236c2f688d880c3013c1048144800f0014078809f0ce20a84003827b00c2071c0388b9b06021b1c5ae8aeb02ea03bc0bb8b3680c303c4003827b024e001433982a106da0dbc04f8071009e19c41048d5d0d9e1b2439587690d661b8c05382b102f6180c0ba85fc800f03c404f800505423624093867306da0dbc0278671175a01ec0348039049e2e6c12881af041209f4486400581e2027c01b803300e2049c027867101e60acc3068afd014e1ab43b586bf0daa1c0c0e781f700c200145e689411792341c5e587e30b72350c1fe8007001210440a6823702be094412b8b2b01b6025a002c3f115fa03cc03886710ce60cbc4f587db02a2053c12a800501d603bc0af823504a2095c129869d037235cc34485b9042608cc5f0406183ee073c04f80f300e2013c07880370566183457e80a70d5a1dac38186ab0ed21a94019867100c22f344a0832d179601f40f884590d722caa030c1f7039e027c0798071009e03c401b82b30c1a2bf405386af0eca1bfc356876b0e061b5435f8033024e19c4339832f13d61f6c0a8814f000e0014075815f046a094412b825304aa0a340dc86890bda01841dd84c30abd06e65a58b35171a01240dc428d8ce600cc19787db00e202c422e845900c235243448091169601245c642558ce619c44f586790c2a23745fb41f7839e027c0798071009e03c401b82b30c1a2bf405386ab0ed21b8c0198bb3174a2bf4338837b06e6085c4598a24839f027c0798071009e03c401b82b30c1a2bf405386ad0ed61b5435f8671053e073c0fb81c7179907de14f809f006601c43388673065e1f6c0a8814f000a03ac0af823504a2095c12981c716922cc45c486c7009202c404841cf853e183433881c7175906e606d80908327093412887288293013c6c940f382f20df44fc40f1813e00dc01981270ce22efc0798149178a00040018b9103262eec078845b03722e8c2dc820d11b506e614c8d78832700045c88003178a19e433886730b222af44f488d9040a064c11685b9045e2ef44a581f104e5064e5d182990e410526079809f006e36145df40f3813e00dc5df80f302922eec22d8bb506622f120a4c037176a05e4038804f01e62f1414680a70d5e1d9437f86ad0ed61c0c04f8bbf024e052430682af07ae01843d48bc082932f145df8abf08ba06e2079c037013e2efc22f86c7013e00dc5df845f176a05e4578803300e2013c33886730ab22e4405386ad0ed61afc36a80f3177603c457f8255174619b436b8bc281e700dc5da8179013e2efc01980711ab619b40a8814f07ae0f3407480eb02be2f045dc8b41009612dc08e409f824e18f4318809f0886111c225844505ce351c0fb8d830856111c22284430ce22f8403e840f07123662078c6710f85027e2378037006619e40788615013e00040c9800311620f4c01b80f1013e00040c980030f5e073c23786790c2a01c40a18127009e2e4407980a702f635841198bc281e7013c33886730d5a1abc3b587650e061b340798ba300f60a641278721035e08140f940f38ce2341c5de803300e216e41fe84731585027e23780370cf203c430a83d30066049c33980f30292027c30686d9077a182434489ed04260cbc379855e877b03c404f860d0d4e01c4027803307a611bc01b86790c2a03cc36c8179014e1ab43b587030daa1afc0a1867307ed027e0a480f308de00dc33c80f10c2a0f4c01981270d2e027c0bc81770dca27e204fc0f101e611bc01b86790c2a00cc04f88b91281027e07889db00e2013c05386ab0ed21b8c079846f006e19e430a83d3006619cc04f86090d1227b41ad82b1041223845cf409f81e2276c01983d308de00dc33c861501e61a5c02e814907d20f7c5fe8bdf070e0ef426184d1013e2d820a4c0f308de00dc33c80f10c2a0f4c01981490c1a1a9c36c817907f11b66338894117922e943048d0711e50fe6038804f014e1ab43b587030daa1afc306846f006e19e4078861507a600cc0a186730db2119c1fc46d98ce62fa45d48609065e27b20a4c0f308de00dc33c80f10c2a0f4c019869708ce27e4338803307a603c423780370cf2185407986971a0e276c06180b700e2013c339814912822e4c5e5860904122b0c39485b904a2092c5d2414980660f4c078846f006e19e430a869708ce030c05b86710ce61b6412781af029201c4027893c8db301c402780a70d5a1dac38186d50d7e11bc01b867901e218541e98033028619cc1fcc2130d120fde6a38bb30db20fdc4f6847307f11a5e45c8be881e700dc07883d3176a2eec5e280f306632d0c12ac1270abe1364266833081e700dc2338b4281e30f4c07880f30d8e0c044fd40f3806e03cc6c18071009e11ac2348b9717ce082413e817b163e029c34b8ba881e72eec2348d8281e30f4c2378037006601c402786710ce62bbc579860d0d8e2bf4235846508d227e457a8be117ce2f245d480a7065e1ab44f5876b0b761a1c35f86d502a2001407980f104aa) (ReplayFast.packedGroup 6 0x2740528007024e19c433982a108ca0db42fe836f0c060212021c0a300d200c404e80a5000e0014093804f0ce219cc5b28b690412010c03d80390532093c128836d035e34d2021c005006202740528007024e19c4339803316ce0a841b6836f010a180c04385fc8063001c021809f006201a402fc05f0001027e00380eb0d7a0512018c0a3008601a43388d07000e00140278b6516de2da4104827d006200ac00184550b2228043d28b1e8087010c09b80070602001409e86d2808718f4318809f008603ae0678007000a153204fc63d0c62027c075804380860c2a075c007000a2d9413e854c813f027c051c043127d027e034800516d22dc45b2809f089e11145bb8cd116e5027e104800516e201d4003804f014e2c7c35782bf16cd01a635e8007800a001c094406788d61b1a02fc4650d8d001e33880071a0e01f400281270ce6028c00380310ce201f4093867300be0574012840f07a61164231870c80bf001402f88d70fc9017e002845901e100c63388d07000a049c23287e5004a0e2469f8b6d079a2dba003c09f000e1834019867300f2049c0ae80f7008601a404f80070c1a00cc3398079024e057407b8043000a018c306805e800f027c4ed803100ce001c021863d0c620c3a003c005024e2de40198b6916e22dbc5b2807508a203ac0be800704662d32075c209019e01ec0028063009e19c433980a70d5e1d9436685eb03e617940d7819280cf027c033860d026a00ca02fc0eb00be16e40a640eb82ea2d82064cbbd174616e45e24067876e027c018800513b604e40218067000e03ac0e340678062027c4ed81390ce601e4093815d01ee008c3188043076e18ec0a4814f013e276c018813900f2010c339812702ba03dc098809f0062276c09c804300ce19cc03c812702ba03a40a283b7160a032408140678c7618c41db84e900ea2fc45ad8bef00ce131c40340c98412013c06485910bd5040e5de8b55118a01d408141498ce219cc061818082730edc58280050cf22de45b88b650b2204e40038cd10c2a0d7434a41398b2201d40028b690412033c02785ea81d70f4c0dc409f81d61b1c075812700620f6409c8079008619cc0ae801701ee00941df809e82731564002812716e22dbc5b281490abe13642668b4d02722dd20a4c00515fe2d9c03a8b69019e001c5bb87950291071e00281270c6218ec003814f8abe07dc2ad4145824e2be4594413196a204c459e40f187a62dca075c1270ce602dc23480eb0086057407b80f1013d03ce3df8afd174503c633980b7024e03ac0ae80f70086117c1e980f116b903ae002808788be11a45b983d316dd00c600281270ce600c45b5871300f22cea018c0eb024e19ec33c867100620514306829101e6021c019846f00fa102c20788a1044505160188005024e19c43398145029e01f4683840f16de00940ae414f828a03ac0188127038e03cc14781358ce601e4093815d01ee010c0a780690ce601e4093815d01ee010c00280630b7204d20a7c67300f2049c0ae80f70086053a0e3c005024e2dbc5bc803300ba01ec14788c9038d05160188005024e19c40e78031024e05142af84c30ab60edc07589db0c6218ec0eb804303ef15b427241d7876e2c14002804f16f22d945b880330b220e0416983bb16c61c040d882050e561b3c0fa4145806200140938671028a073e03e840f004a0e2469f88d2828b03ac1db89db006200140318127160a073c079828f1a4201cc3d680c98ce601e4093815d01d2010c002800716c20e0c08180c90289073e0028b79038f1a245bb40f38ce603ca019c0051ab100c60188033018603ac3068337010f0014031812716e62de434c854e8067001401881b9018602dc07581270ce219cc01981c70086057401180f7049e021c683869917c5071e5b9845b16dd06e606180b7000a018c09386710ce61174156846316e62fac0ae85b90046093c5d6403381d600c4061812700661a643864033800a001c07589db018602dc09386710ce600cc021815d004603dc0c0c24f010d00ce22180c3016e001403186710ce62de45b28b710a9e01d41698267049e2d8c59081af01921f82018c0eb000a0f4c0198007030218343d583370061060600283d30066001c07589db030100ce06180bd016e001403181270472232423180330b722f820c0c0c3016e049c33886730062010c0ae802301ee093c0438d07013f027c5ac4087800a018c09a814f0b7201a2018c0d10886030c05b800500c6013c338867316de2de4683854f16e20b4c133824b00ea2d8c5908251014e00c420a8d7d010d05d62dc8b52829f2d840a6c131169501a60348b5a828b2be459a413580be2d4a094c71316d619cc03c8cc281e701e40ae80170fbd03ae33882950c02001423480b7006e049c33980eb07a62dcc021815d16ba03dc078c131169103ae00281270ce6028e5b7804302ba2d6407b809f82622d12034c131168d017e0988b3e806f117c09a4033800a049c338867316de2ea4669815c800f05f40c08b5f00862dda002c05f006600dc0028007013e00ac000800301d604a41048068813f001c00284431b0502160278cfe800f001401986710ce6001c042876d01e2027c19789eb0bde028a04fc005010a1db404f8671086625045e88d0708aa2052042c08505660a7c6c44085800a110c04f81270c7a))) (q (q (ReplayFast.packedGroup 6 0x6740cb80c48aa3045c109454f9a5e0b4442383388a9b090409a453385821852295c2d10671149e08b8148898f0aec1bd44c18af6170a25fc4950a6512f622487bb071206b225dc1891a3912b60f481eb05b6053204ec581013912ae29d8d36872314f4340428587260e44322408580e60a1419780848953116c67d44a788d233ea247c2d71a0905c60b8868088a3175c0bf44358c1e1a02219c53b0d0110ae1b6840f85be0d0a206c3630189102e2fa80c4813f063c02c809e86670e2c1d9421184220cca1fbc46b07ed1026233803c880f0b4419943ff89b200f21fec45b09110fee0e081ea87f3194434043f7854217fa135c10f03b600a2041c26b01050bfe17f8254849b0afc12643f58bb209ca1f8c0e503490e2e1c6838b0c8909b6022826d086a02521e2c26d0d010f0e16a856287830394244403f807e338a186c12f0cca0c1a182c3050c6e0c32037c06f1ae90e160298384877f014c2f5405580aa2b8a1dec6731a1100ce02e80328777192c2c4414b80e2052a0f9c05303e505460388150810701bc041407580ea0fea1dbc055077507d602981f4870701d41fe42f58c9e0bd21bec64d09590d7632684aa86831934254423b80e608ea19fc07507fd0cf632684a6866f0d3c65943318ece1d7a196c7670e710c963b886dc85ff1bf437d42fd8dfa1bda17dc6fd0ddd0be637e86e085cf1bf436242d58e661cc2169c7330e4d0afe399871c85671ccc38c42af8e661c2a156c7590e910aae3ac870885531d6439d42a78efa1d0a146c6f90e8109ee37c870e84cf1cac3aa42498ea6092212ac7790ced094e3bb8676849f1dd433b424d8ec6189a125c7610c4d092637482d480171a6c005424780a623b2122c07b1a1d08e603d848e846f01ec686423580ba332a119c0e119a9088e03e8406812b01dc04a42138caa0bf2102c07d081107fe03e840c83f319c42e641f180f6093a0ebc07b0489073e03d8248838f01ec12541b980f633020d7c07b0499064e339833e8303194c25e417f8ce21742036c05700d9024e03b8092812301dc048409780ee025a097c059025d05f632984c082eb194c25d415d8ca612fa0acc6710b9d055e33885d2829f19c42e5414d8caa0bea0a4c65505fd0516328866a827319cc1a041358ce60cf2098c07902b104a603c8156824f01741e0410380ba0f0a01bc3ef006d03ce32a8cf881e30e3c679404180823392000c001162d03ae0008b1481cf000458940c980022c42053c001161902960008b088147000458340a180022bea04fc2a11a0102762bf802881331d6436f4069807e3392032c017004a0efa030c1890ada069201ec05d078900de35e800480571be43834005866e0012003c03f19b10016000862b0c7a18c433c867305661834002806515da2dac5b88b0116ce001c2dd829f00562da401b821f1aaa19ac1bd8b6304e20be45bb837304a6019c47d86870a4e242416883470eb500de000803d160100ae00282b30c1a001c0348b6f006e0f445b9400585661834000862b0c7a18c433c800516162f2c5d2802b176a018410f866b06f62e0413882f904a6019c2948bd1014625042dc809c80cf23f44a883151235018600282b300560004585803d80b618f4318837b00cd00ae00080a716150016159860d0c5618f43188679000a00f419780610056087c335837b04e20be4050809f19a2186405180990c5618c4335867306e6277418d896e813319c433980c9178a026430289fe81470a7c6aa40a18ce62ef40518b86813f18f431582f9065e028404f86731716028e1b98253121102865e1809f8a52028a030c2b300b618f4318802b00c2019e1848cef1ad63502030c00506f500ae01e832f000a0acc30680010ce62c24015837b00c20dcc4ec40618002019c3c8402b80022c245888679163200ac668861500c100f6159860d000a03cc0bc88e7000219e45838ba3175600f4100821f06f609c41b9803b164e0a9c065855112361edc1fa8d50807b0014159860d06f60004583863d0c6200f46b58cef061100f6000860d160e037435d40058566028401e80a7065e000433c86710ce62c4458c802b0b7233443088004807b038c159860d00b600045838221064a0acc3068b2700022c1c5d5867b0c5618f433c80a516fa0be404f803d1ad6010459f8ba7087e0584178841710a1028615980a1014f0884148805b013e004c0ff40a58442016c37340a38ce627644f7831512e502860348001161e00dc1e88b12813f088407186ba813b25043068ba5176a000458586790ce2087c3098b8104e2181c1298968810f06ec0f540858de208ea034c4690d8d018e295875a80c300043388673160e2c4c19785b90d2500ae000802a80bf014c0fc40438d62029a019c0e708b60312018c497198d00ae3448b16800f352c03240058ea227fa000c0070d7a0004002805f000d00060038005024e1834015806915f222b40008051115e02841534001800a001c0348001024e00ac03c829d00b60aa4339836d03360314235830100622d540bf8bc28057001c00283010c1a00c46b2806700650016051804300fa01a4018809d014a001c00281270ce219cc5b28b6900562d9c14c836d049e0dbc0138061081d00ae034800516d22d9410486710086341c5b783ef000e018c042802b0006091c46388b7115a07c407840858062) (ReplayFast.packedGroup 6 0xc5450d49f98bce271a4f6c2ad13d31e0c346497192e228422a7c64f0a9e278a4bdc5e90d9d1ab646b824f0d5a2b32438c97b06aa0d3443849db95aa0c54517497b92f62b3c4ecc315145525ee32788d690d70d1c1aa886a92eb13ac68f4971862a2a2a49fc34706aa21ba19cc85f069625ea17ec255049e0bf41568338927b15ec2e18747121b0cb447dc3a30d9923ce1a688d691db0d541a6887291cf26141a8885891c3192c46b48dd90ba0d444c4429785820dea0e1c1c3052e07c246cc5a51151215e4ba89b910ae23644de4865868e0d5443248539336214c4b8899f11b3192c2bd834b0c55235e2bd862a91a70c544534623862a28d219cc5c30c4615ec19c8976919325dc1a5885889db140c27689aa918f0d441a2884c8f5325e41a5885c8ecb21841a5897c8b1316242e9426b8ce61d92065c1e304d502160bc808480df032c03742b181a60ac20b3c34b02cd1d0e1ec87a888630f6421846bd8bce1af20a8c17b02a10a1e329874281c70a4c0714055850e01523c8c53f0f211dce0c2812e8a2f145c3b942458b8e09120dcc297037122de2ee85d50bb6231c05888b6918f17542ed8448918b073c011813091770e240ae48b98afa170a45bc095002a07fa459c57d0c5522c616f83068dfb042c37e48af804600440f646c78d8e07e2450c643061507ce16c8192836306c410181f2902b0e94366480f86aa0d5c48348078a6a06023f2c13f181516b633281268b3716942cd85ad15b91eae68183d90f551f8e54383a514c1154e2ac8553025d08e60e182388fc30a241df406d81ba01b22fdc5d70afe100c0a745f98bf2030c2fd47df808e02423edcc13026e319a3e6c4f309f21f1627f8a7e83eb16440fa47c38a7605723dfc49506791dbe3b785688f6f15c434047b387ca0fac64c47af8a7a183a3d6c5250a4614ec24c815c8f530f443d4477d87aa0f84612443187ca0fb464d4385836a0e12064c0bd015610c43be848a806f00dc0644417986a105c60447ab87d60fb465347a9879630a23d3c63f0c6613923d2c65519911e5629d860e8f23177c04784408efb006c00685db07610006000805d00b2015c00b800d0eee1df409087870f1204f43c883c70266306a3c8c05900ae04cc60c478980ba1e241e983df18e51e2602e8057181e0f1c606477d8cde000405e80b90a2e15743be805900ae0f4c1e38c21185a04cc25b8c148f0f006c00683b28efb017402c8057186604dc64247778cc6197a3b9c66100ba016424c84e4898b017402c8057187630842628c32800319bc00080bd0172156a000c77700ae000432880bd01561dcc24484330ef302f4055848d0bb612223b9c05900ae1dca3bbc51d0eeb19840a24773991204dc61c43c38d1e0f0c3c247718cc605123b6c00d0032177c0f7465f80b6016416b830a849b197c1268d2a8ed707c416f81928ed306c40fac28b03e91d9e67b8cfa8ecb0244664809482a314a40a8476381ae05ac0484761893e0e5c322475f8caa3372102c4650b8a0e5c1024759849e0ab42de4755855a1c923a9c12f061d1d463a88107021621f23a8c8590212266a3a6c74d0f0e042c3c4474d8212041c3e647498ce61a023a1c4990e83199432246c5830e1b1235ec5450d7a188430e85bd107e1a2a35ec5450d7a1ce2252c621094a0eea39dc66509bd1ce62a2852c8e67177c04782728e6301dc03d82bb04df077c137472b8e5631742098c588e57105420b8c808e53193c692472788e20e7c65047218d361c0238ec5190d311c0e29b87028e3332dc34647138a7e10f2387c17f02ae17542ff470d8bc61a32381c5db0e051bee03b807b05821bea385c10502e51c2629a85150c1d1c1e38387a10b2a1e9a383c59f0b5220ba381c07d00ee11fc21e47018a0a1bfe24a83408dfb124c27983408df7177413946f9855a16fa37bc7730d191b561a486d48de7093c350860a8de316a42d187b28ddf12542a28cc68dd3123421e46e78a8a14ba372c7fb0a06203a371c4950dc3172c31c46df8d360cf236ec21d010d1b6614881bb043a1d3a36bc5ed0d3e1dfc36746d5845e08420e4c1c903961912369c64503960d0a367c65b0d19038e0718b82885314dc214868084cb11a408141bd851e09940de81d68d9b15ec1dd46c98d8a031403c834281ab035429746c782ae175c111417781ca035c628414b80920482077c17701de052a362c07b053203120d9c04d0051037e0d9825901bd182604582728563182415844cd899a119c081438f88c20e3a35fc5bf06b208b409a46bd85a61e1439282ad0bce16f430dc61b0d151aee1af82df02691ae624984ed06811ace29a8680825314d40ba412581ee04a208fc1250022047a358c0f702611abe04d872f0ac91ab615685d28d571754340438f871e33ea353c64d0d4b1a6c1be43b5839a34121d6c3ad002a0ed234ec74d05f20cda34dc2b304a51a663308d1e8d2f15142b2469585b20d0a161c08f05851a4e16c814c8d0b178c34545c19a5e0a9c2e046778cca13a2336c665061119ae16386128c57093c313c2ad0b85183e24c81808c1b0a9c36d46078caa1a022f7c241068517ae27585768ba7179c2e045d18a8a14c22e7c4950b9b1c8c2e5c71506810b9e17382548b77077c247458f822a05722c4c2a71a5d1606281833d07360b0e220846f0ad10ad615a82c28ab3)) (q (ReplayFast.packedGroup 6 0x140c581839b01361cbc16142fd811e14fc03e82c10a662bac2118483081a054c062424b811e14fc1f784650bfa0fe4579821187462bf2045cd07045a0fbc045821105fa092c4328355068e21a4194857b10d90ca624a834706aa170c3a3874b05a614b4581854b10d6219c65e8b0509d61cea125c589067214ac17e8675110e08b41f78853119212542bd85c30e960ab416984bf0a9e2134194832b0496179c35e86591282215c3b286878a6e0fe22a7c3ef0a5608b417e88c90af6170c3a582d3097e1d1c38a849502c6153a2c4c52b118e0bf4443822d07de214c464857b0b861d2c16984bf0d0e051c2c4884e8d0f25bc2c4cb030a6611fc42b452b92e60d2c42a42fd927e1ea2108c08b045a0fbc17e888d042214ac32788d70b122a0c44d888f13e914ae327822d07de235c2c48ab88423022c17e822d07de2244295887f092a21bc168864f113208446978d150a5a1a1c3ad8579113d14ae11683ef0a55146628c86618cc2137a295c52b0c9e278c34d89f28a9f0e8c1ae452b828e14ac37a82d3097e153a448c08b05fa08b44f5888b14ea043455b82d10c9e18e469786ed108e0bd420381d106b20d6c46d84c71449223e0a384bf1a3214aa446c8870c26184414784591109222618d8ac4910f119414d888485fb022c11683ef10a619346978d15110e235c17e8977135e051c42c488792f226cc42e8147097d22160f880270f75220624a850316062c14391487b962a215243ac3151449217e31f863309bd202632d85ed11722024156835913d1202624a857d0cb622e43a3874b06620b4c1678b25097d1b1631283408c8f039424642e9892a1d1c3a5871505a62cb2045cb13011608f468383ef10f20ba22e7c355069a21da179c86106a2262a174c22d05d214dc11f823d0ce632f434086470c5e18a42e786c510120bcc55183551106168c43e42f38c52191c179885f0b12141c4448495165e174a42fc355021a217c2e5c62b0b9618e2179c6290c8e2afc1aa888f113a12542e985e70e8e2ffc38a854b110a137c275834105e624f2404c22d101221d45518355110121d6116887b10ea226c446857b0b861d2c16984bf02860d7c3b5487b86aa043446b885f157212541a08717055a22e456d487988ca17f242fc4eb09e2137c500480991520d5455f46c58d8a0c6c54546c5997a217c43c8b31197a14dc1aa810d1656125431c8d2f0e2a34541a084bf09d613c40a1857709be20240c9848108f21b1243ccac5114e12541aa810d0c7234bc38a8d15068214b4275854b09be2aaa42fcac3114a2ba424a885f06821c4468a84bf02860c540c9835f147d217e27584f109be2aa22e7c2e911a627e42e786ad9342268c2d1899a8b9f32f435685cf10c2168c42c45cf997a173c42f85d30bce19643a582ad05a61e0c25f8b270d19217e2d189ae8b9f26dc24a85d30e8e1d2c38a82d3097e14b40b1854b0682173c4d546ad936a217c4e384950af6170c3a3874b0e2a0b4c25f852d02c6152c1a089a90b9f13ac26f42e990f6193c4df88790c9e173c3568355112e224444a88870ba619642bd84950e8e0ba419845cf8b9e2a2456986bd11112cbe3a38b058e2a0bbc1a048898b462222569c6bd111d2a263278355021a2afc31586390a06172e31085ca8b9f173c582889a8b9f193c1aa810d157e235c28185cf157126fe4df8a891516168c54049bf937e2b5456585a315a526fe4df8b2f114e2cc62d18898965f193c1aa810d13a2140c3718b2b8b462ada4e8cb17158926fe56188a515d2173658184950a06173243dc8d310f627444dc89c10b4626fa4e8c9d11656168c35e89ae965b12fc0b1834096571af44db49d1936a271c313c6271605234e4e989c50b46274243ac64f113623cc43a487391a621ca594c7610f752c9e1ac8b258286064a591c5010b9f173c581469b8746043424a869b06b91a662758698962f33145814b13962603040588b1696430b3c0c94b0b8a962c2a58fc65b0bd21a2a43dc99713421af44cc487995460d5443c887a960b193c2bd88d70b860d543a58b0511192c66275866e962f19cc32886810a6e069258ac351130128e651f85e914712c4e3dd8b11872e0e54586c2df16192c3e1a68aa2961b194433986630c892c2e1dc8caa914b22940868a8885e7193c3a882f311ad2c260a2866f0cc2147243cc8790d7a220257fc6510ce6198416f876081172bfc0454b07862223aa582c2d31607125439c4b018942191257fc46508f6184257dc49515f612fa57ec9b3137a274c24a85030e722bee68b833c95f303d41854aef894204ac33b4aed862a2b12134c04d0765022e576808b047e08f43dd801b00fa038c3b5408b9226022c1348af3034d022e3dd8aed003609dc045842d0ce61a043628aee91eb0c4418a88f495db1eec0128aec95ef0c545084af59422235c50748c1863e2302579c47f09792bc623785668c4f15ec3138724922708f403e82c115d61eec00d802507122bb4578840d084a244c30a440d8ce61a04220862f090610340c94af185822bac339807d011610b4062868106c62bbe317819295db060c0984aeb88f62b8e232861486ef0a642ac42ff869a0bfc1bb49ff93fe2a12566c35b13ed27e646b89f90b81084643782d104212afe46b858915c12a8e46b85891505280646b8589154527fe18a8a0e93f7) (ReplayFast.packedGroup 6 0x1d2c17482d309d6059443dc53711911a6e34d834290cb1d6c39ec143059e0d0a2f8c15f0be21cf40c6886510cf0d5c48048658be21cf4330c64d07de198239ec15f089207fc06180c108b211942c78027004a14cc0e7813106f204e22f8c5a70be1059647e8b0311fd058e0b1822d05c9058e0af84c111c21d2c43d835105a612fc4bf816302ca0e9462546618c7234bc38a8d1502be26bc24a8b03137214dc23f857709d61d441a045f182be239c1f7841d8c9a34bc153888713850a8e04c82ab055a098c20e85bd054611bc2f18616883708b4260427186aa09c217dc355021a226c33041d5821a0bec36640df90ce1cf2041c3a50c9a1d6412788d70be20aa41558815083e106c0ea80df019a020a157c2df0d760d7c3318239060d09761d287470e960cb4157881504ba107a428c64d0bb6219442848a58c9a270c452885891db0d3c44f48e38a8e1a2a46ec1d30c191dbe237876e91b70d7c46ac2c706f51aa6354861890b7221c42d46df8c9a1b7a37ec64d0dfa094a306c57b0d9a0e6c22086110c3201fc2f182a30b7a183413148d38ee22b7a362c6c505e91bf615986fc919f0e8c1be85010c2211fc4ac45eb88fe17aa442c885118d232623f8576918f17b44e748bb847222c2138c08104e122be23785e30c2122a618a86bb142122961ab8890913f0e9432682530c72235c157832d083e096440a42718c9a0e9413846618c9a24ac4ae896b074a094c159837d06ba13ac24884930cc2250a44dc10d06aa1934495895d074a094c159837d06ba13ac27884910e76250a44cc88712cd22565308891849e0ab4443488f89e2140c54c488d8cd20d02444c3151239221e2be85ed0b791c36386861090cb0d5c43248858ca21d2243fc32d1029103e46b840e90df0b7c1af81928e7f24141ab873e90db116442b473f8c9a24144e28993074a0204138c253055e107a0e8c1cd03a209c415e88d485f71cf439f82fb056621a643482f490d70c6446748698c4a0d72433c2b306f921964c7899110ab17b43ac46bd872e160a352c971133d163e22c8ae2885b0d641bd440f938a22cc4e142b591c20ad41d2840f021a21ca207c64f0d490ad65318315141109ce24986e0837f151c69241a98622238a0c6c08b035210b41398275057a22bc15a82e5018206343dd81bf0d790b96098840e856b04d409c82e50b1e07b20d4c08b084601f40d4847f0e9221543178135056a215e232861090ab0b7c429c36b026906a604581a9068618bc3a441a981160f140d4484f8a8a204a1e2c673058209c41398aeb085a0f143dd862f004a18261a18135031a04c215ac2b50c120a8430a47598af61d62304c2b50c1203122d9c5b30b3a23923d4cac515d22aac3d48ae4909b19742a58812904b01f4014811b1175206e47a8a40901323b446e41a9830606a409880b1004a1eea3eac547151d163e0088015026203043dd423f8a760eac2c7414b8c92192c4e4408b811614fc047823f0faa202469e81730296048413b8013051e07c2404c023004a07c4400c0c30f751f5605f80c111091f464e88ad48f5317a4585476b862a0c6446647658672260a37ac315067228ba35ec01503d908fe0458329047d14ae260832b862a288211fc32b063608fa195c32b047e193c339853f045a0fbc29586bd161e0fe450a46bd8ce614fc1f783f9033e2a3453c86bd14fd174e3278abb11e628a2295c32b045a19cc29f83f907de1bd429585c30af6174c57046f58ce614fc1fc8abb0bfb1694563432b847e0c6c19544238036108a195c23f0ce614fc19585fd07f22a2a2fec6730a7e17f41fc86ad862629022fec4950ce614fc1f783f9033e17f233ac49f00510cae29f83f915890bc61be833d05e21292194c08b047e08f4116832906560c6c17e853f0ce60fe432783ef0cea2a144798a148ceb193c33983ef0a562024260853f07f22b722c0c4950b010cae11e832b045a0c6c33a42fd86560b0417e8aeb00361eea33ac53f0ce60fe432783ef1576206c46b82fd069a28a2194c08b047a0cac29f867307f208fc11683ef065219d4545880105fa1ab41a68a108d5b193c18a8af48ceb0cac047853f07de125433a8af308fe10043c88577073613ac19e83b30e22012c68a81730d37050c25f46758a7e19cc1fc808f07de189c19c882505fa276a313c4950a7e19cc1fc83ef0bfb2b542c0c5450e72026c39785050ac90ca629f867307f2222411fc673045a0fbc11f83290b0217f4313852b0d59189e2e1857b0ba6271a2fec9af136e168c4da45818a7e0fe2295c495011e14fc1f787470e961c5416984bf028605cc082835d07361e4422c852a865319cc29f83ef07f2274c161824b833e0ca211fc23f047a19cc29f822d07de0fe4125832b0b02266c4cb89a30af6170c3a582ad05a61e0c31385fd1331189e2a285d11a66050c1ac876a8b0316042fec47f0c21160629f867307f2023c1f785810b120ce43e882fd0642260a2c4c9c90c4e27022c0c53f0ce60fe42a7c9af136e16544d8432b8ce614fc03e84650f76006c1c487910906031434081530c5e061c0c9424b8ce627143ea899f04960caa295c7bb02e6009400a8120884702f43dd42c393660b0c4cf440d8642261219cc4950a7e2c0c391809b0e2a1cbc2c0432b8ce614fc1fc89d305fa0ca619089888587274c29f89bd15fa))))) (q (q (q (ReplayFast.packedGroup 6 0x22c0b0854f08fe215c211807d0f7612f400a80d704d61d8c048862f06860ddc0c94269871209a2045c1610a9e11fc045818d0f22023c1c4826904e9019e1f782fd0c9a019c207852d14620c44568452d8c9a2c0c2a282d30f0a0ce451e834d04a5103e51483111581019e1f782fd0c9a019c4448353049e0ab44438315145905962be84950c9a026c3a2875d097e059445c4311869a2242033c64d063e019c1a9824f062a0ab418842fd8c9a109c2078b030a8a0bf416989cf09831e1419c440f930623fc20789ba884f260447e89b1081f0d3c44843398bda196c34543198bda0e7c2388ca28623221c51142cf892a1b7a0b0c09307de05841678339084e103c188852d0e4a0ab418c84c0862319344a883530621103e4b08353081d109e1f785a7084d153e4368448884f1934213831f12a60d4c6978d150a5b12fc215c14310dd109e326894906a634bc153841d910e2ad219cc3ef067226dc18c8588867317342d3865907de21644d789b91606151419c82d3084e1e1434286108653243431c42cf82c219341f782cf065210742158925146213b61a98b168857169c215431f8c9a0c7a215c64d063e28aa20ec4950c9a0d3418a840f0af61d644708d2f045a345429684bf0d062192194c3291452169c510432987de0d343268315081e0c463ac85ed15810b3e2a782cf1316260c17ecb030a8a140c35742cf8c9a0b3c48389c1069e2c5a167c4950c9a19640ea89b911fe15ec1a7862b1a5e1d6c1168d15059e1a6a174c353113d09c61a7825283ab1934581854505a61e140ea8252847b10ac689416182c20b042c781a908910746399823d05f906a60c6808b0e650586049816103a209c4174889714620ca439982bd03510ba61f7818d0116023c3998275057a0734174831116062434391431194520c4446f427184e206340458733057a0c5443542b586b20b3c09a427187de0634045808f0e660ce415e876a83a3094419383ef08921164232827103a228c4567837114b10746128864d056a107458187230e4a0b4c19682ad04a613041a6822d1416074440a441d94a20dc451442b58c9a28dc55d8a5f069a1bba138c251064e09c420e849513b20c5415a8a06883b292450f8aaf06e30d3404142718c9a09c418fc881162d09c619583150b52185c15e88cc82c30fbc0b08271136e16044e0427187de0634045808f0e660af4138833911821d92138c981063e22fa0b0cd0707de11240ff845908ca0e5413889c9132a26dc4e0849502c213ac39d84ec84e309c44dc898d135a125415ac50b02c109c628182b5083a0dc424a8b030a8a0584169827112fd0dc62d48370883b19346978d150b522c0c1b8c617057a22fa15ac985135e1074581854505a609c63c281d586e234ca0b0c3a5067a1c5c15482ab055a205420f84c1039a01fc1168274812705840498271055e0ad41aa810d02be0fbc0ea81630b9b11240ff80c3004e17060e786ba83ab19340ea87d1086b193421a81d30c721bb438a82f50c4a22320eac1d515bd0ad60af864d07de26cc482873f06ae058c69789bd1a2a2c0a138c15f012620240b08673056a09c443687bb004e009400a81ef024621b43dd83890cce043468383ef0a56234c2e085cb8c9a074c31c8c6b18d21bb438a82f50c4a0f241a045c1821a253459189568a5721b4343844884e3043432683ef0a5625ac56f8ac504e2125431c89d114c61c5456a83410a6e17aa295c5a70c4510d64a685cd12ad0d8e1d18868856b057c404864d07de26cc4e2873f1a5e345458189bd0d0e34c20b0c15f031a07fc224845908ca14cc0498809072e0e541f78161056a163c15e8b0d10350ad61f7809302be0634224845908ca14cc404816103fe009406082e5045a199c311850b0569075655b85cd1595058632689b31326271424a83a50c7234bc12787151a2a0aac1ae84bf02c2107a0b2c22d0e79024e049815f02ca06341b181d482c701f429b81630e92030c0608aeb0c5e0de468988c502690d8e1aa864d07de0b2c2f185c1063308b435d42cb884619cc03e86110c26109422c82b9059610d43dd83630c5e009c0e7813483ab0c640af8165031a024c1aa810d0c9a19cc1f781d50a6e11fc2bb84eb0d0e14ac3ac86390bc60cb438a88dd119d14ae32686e3157507561aa810d0c9a0fbc29587590bda07541f789551646252a295c64d07de34bc1538887156a2c8c564440f8c9a2b3c58b8aba83ab074c1d181d48633024c1f783190bc611943dd802506aa057c326840f0b810c66049816502be0fbc308845908fe1eec0128319081f08b416f8608863319341aa8d2f054e199c086815f10e217342954165889207fc0618027004a05940e780c102be0b920b2c1ff004a112423284590182024c1aa810d02be19341f7853305ca08b447081650b1e0af418c8aff1166172c2778a9e86332384174cb07146d05961f7835502be112422c84650a6607fc01280c105ca08b4470858f057a0c6418a88d082c71eec00a8af303420242049c15f07de0ba4049818d02c6103c1ab8165110e240a207c64d07de1d642f18611084a22120b1c09302be063443386610127057c22481ff0182009400a8131024621bc0af8449016207fc00a809307120094060864d07de058c47381ff004a112406083ef05ca08b420742e98b4e17c20b2c35711fa) (q (ReplayFast.packedGroup 6 0xfbc689835902c609741b0441d86aa10361a9884a84bb193c34f824f112a092c3bf82ad11320974451854506710f5645d8134878b189439c4371869a0d4c492436184222b020b1cabb159e058c56e432b8a96151454e418d856a07fc013844908ca1164061818d06550cc62a2877a86570c6c196859506550cb618d840c86570c844c3431f847204d2188c34303260a640e742fd8a6a067c41242fb86aa0d4c422423d82ba05a434085dd039e08f2175c62502c10ba6172822d0c5504e61ac813883a303040e842cb8c42331a15ac067055f194c2ed853b0e910a8e1f383e107aa3262135c63902c31bb419682f502c20eea12ec355049e15ec04081d30545092e4488ad083cf006c00a882483a302c40d14161873604140ae409395ee267a033c1e70bb60cc4033809303ce176c4cf864f14ea0fbc0e8893506a6092c0b08a7d04a60b4c21585d08497019c04986a483a3019c0498a8b00ce024c4cf81e703a22bda0f3c067012607fc1cb839503ce024c033824b133e07fc01384490186073c454424b80ce024c0ff8397072a11242328459133e17742998a11062a079e5868a8a8127079c04985db066108462f68887107e1b3a0f3c09303532c440ff4093812606a42ed81e708ca1eec0128601017e0d8414d8135027218bc18c813083cf176c16581d18bb6074448983c483a30b042ed81d08353024c22481ff018611642328027031b048c2e041638a8a022a091c5dd0a65024e033809302460c6c50a41238246019c049834d02c6193c1f7875902cb17b45434163862a024a091c06713fe024e033899b00ce268c2ca899c8117221c41f8338810712542498a9680cf341c04585dd0bb607fc0138025002a0e541c481ef00ce020c28c8121012605940b183a30246074c4a689430216152c63b4163956e29745508ad9073e058a0b2c9b3138a272c4d383a302c7152c1dc8c9c8247042c63440938116019c04985db03fe0054012844908b21194683867f0aee13ac2ee80c3004e073c0f78389018222dc03e83ef024609ac1a9812105ca05cc0a181a90c9a094c69782d3054e12fc20e412387de341c045867f0bba22dc2ed84490186030422c81ff004a0e2400a802703de019c23280930aee13ac0e7807d024609ac0d44123929205944ad40938bb611240ff85dd0186009c0e783ef0bb61774049818d033e2144452889f04ba0d5c42d40838116176c22484590cfe019c2ee81ff004e00540f78389004a22dc68383ef0106058c0ea82110246079c12583530b95092e17d8848842315dc27581d50c9a057c108812102e6050c57d84bf074a0b4c495835304a5075618d8ade82c7274c39f824a8107020c045867f0bba22dc2ed8067089211642bb84eb018607fc01381cf002a07bc1c480250182341c1f781630d7606a619382e502be04840b9814303520d4c08585ca835319340d484bf15f60b4c1d28253069a245a0d4c1d5124d058e041808b0cfe177445b85db00ce112422c80c303fe009c0e78015004a1194060864d00fa0fbc0b1835304a60b4c0d4826b833e04c468983790c2d06a6172812102e6050c25f832b1575058e18d896081070fbc04585dd0bb611240ff80c3004e073c35d809280cf022c2ee85db089207fc013801503de0e2422c8d0707de019c21a808302c60e940d4859712c506a60e98c8f07a232420b1c64d1256295c2768a4e8107193455b895d09da2b2a033c08b0bb607fc224846500ce17740618027039e0e24012845901820fbc0b181a9055e0c9c172815f04d6059415a82e901060d3449042b582ca193415a84ed14a909ae326831103ab0ba41b8891a835309ac17e849502ca256c5648353073e140436f41638126058c30b82c7035205942d588c28353165c4d8418d91fa059448140938c9a109c0b289871206270c476899080cf022c2ed85dd07de019c175809303aa109456a4093938a2bf41d2899280cf022c2ee85db089207fc01380c3039e1aec033408b811606a4339852a8117022c0d4865101260fbc0c6831f0632153a18fc64d1126222c42e84ed1091063604581a90ca2341c3a4818d089207fc05884590b1e00541c482bd11f20c7c29683a30ac6152c2a28aff1535158e6508c9d07a630b2296cacb14ba15143934435938a165c4e5431f956e165c55e41a98126022c0d4831f13a6229c0cf86ac863f0c6c125c24b10b908464d98ac51116067c43a41a9811606a41f782eb04220c7c0ea8ad4863f0c7c212c5a715950c7e32c8b030a8a140c169809b0f0a1cbc34588af0ac5084610889c485d719344a689b3156e2b14558835303a61964281843504a6093c15982a905d60bc425285850eb50b0e1d186de83ab193418f896b06a627420d4c08b03aa06a416082c283ab112422c84650a660752161c3ef0116024c21282c3011e14b437a862683ab0fbc0ea852d13b607543268b0305a60c7c129834d148114b65768a2483ab26cc4c489d303aa26f2212c87310b9103e1d286de86ef14041d1833c8117022c198c6730a9e0cc421283f8866318443548d8e863319cc66442b5924e24a40b2c4950c9a15f42f6865b110e05943a3877f06620ad4346418d8a7e0632188ca05149a0d3442a42fd955e0c6455a426b9496294c52d85450cb605943bf833882c726e44c789af1386151423885ed195d05860cf81628117) (ReplayFast.packedGroup 6 0x26c29e87710dd2192c03186bb10de08e40a182cb0c6a15140ad823d05a60e5429781d306a61884312826a847b1e14129835312d60ce44b3415b8a8a274c4d589cf083e056a031c52d013614f43b886e90c96018c1b886391a5e34542a2861d045a08f40a183950a5e074c248862105d508f6325869f0efe064c1ac884d0d1e251c30f823c80c7192c4e98907131626ac2bd84c104e20b4c031452d8a5a092c2968771158a2a5c2bd85470d7608b456085ed0e2e0ce2296c7710dd2058e0b189b6861f04bc50e83c506b20c3a28cca1d069e251a281ca29069e2542215c1db03c600a2194c66504b90be61ac825c81370b7c3b8809b150a19344b08acf05f228dc55d87210856272217cca850c9a2b7c4b0834f0d3e34bc3bf82a705d22b7204dc77105f2256404d89c103a60d4c56a83290da50be636982f90a060b7c3b8896b12a221bc0a1852d0e4a0b4c156878505d2259a281c2f90da6026c3b8864b0a06274c562842b86a634bc68a842b0a59140e3b8857b0c1621bc0a186bb045a26dc2968725055a231c2df42f98da6026c3b8864b0a06241c17c89508a070b7c3b8864b0da6026c26086390e2a140c4e985811589140e32587710da6026c2608d2f054e1a7c3bf82e90a3229843b886d3013613043258d2f049e0aa468a8503028614b435089b68a071dc404d85028a33192c09c862703a626da281c57b0c96130469782a7068608b42df869f0efe064c1ac82e90a7e2b042a288130c3e08f446344c186e2161204dc2d90caa1b4c3b8809b15aa03cc0e683bd0286169456b86e314b214643048814863f176c220409b8e42026a06fc3a501be205204dc6d305b211243b884c112d614144a885450cc21594496872f0a7e096c04d831e89831dc432584c11482140c56244c185b21dc432584c1069e09c434f8d2f05a61dfc15382e90b962b02260c771145215142e6814307461302369c64b0ee229fc49c87050e4e268c1a9886f0da6092c53847278e0a1c8616c83250d760d7c11c825d0cca109a38bc83f0b7d1c163b8870514fd1c2e18989a28e0b24e450a834f0c9629e42a285d28df30d3c34142f986e20be2373c1d307460eea1bec3a50c4e1b9c1be460d886e0fbc30646278c96189a369c1430da629e2371c5db063113062608a288ac734bc153856315911a860e988fa8c170d4c30542558c9609543ac460b83a60ca63258328878b197424b854b01aa1a3a192c0230789098e2bd877f0f061cdc19287450d421b3413185bd0dc6182a37ac6630a3a347a031c49700c61ce2379c53f02611bbe16c86e98b9a05a40a6461b8c3616fa031cd2f1a2a1a7c3bf865d0e0a056c031835902862c82373c105039a084a30ec545026a0d0c1ac81431026187429746618a0a106a281c5450a05174e2878d248b97172c296431f8a5a050c18f81050e010be6085872084ab0fbc152834f0c96095417c826300fe0cdc12782a90d9a16e41cd86610ba51b8e03f839b07de1982369ccc502b508f60e9823c85cb1514172431f863e02fc0c38d128d7f27b4357c57b0b7d1aa6097830a8d4b0d341a9891e8d3717b44b246878ce61b4c188468587461efa341c3a3059d198623784388a9f093c2bd86f889831414260854e8c4f21fc31c441b87e60e943df8afb0e2e050c156841b0685188e1c583b0897f0e9425f44a38ce60c441a180230945182668a87348be30a1401e44a3804e128c0e445eb818212222e9c2a5069e1bca281c34f0a0a349224fc49f0c8907ce2a2849505b2140c2c487230f0214b4699814306b207ca2c4c7150b11172e0a185ca8ba30d3c69245898b120d022e6c2d90b970ef407945c38a96170668a852e8b1304140a644c18e461c543df441f85a6130212cc259083d16161a7898a8b03042c38045638dae17b42be86be8a9f1254297451994b214645598cb915a914ce0b980d7012914b624a86e68a570dc44c5834f120d137e68384de8a332acc24a8a7e89db01dc03e80a9016e1ba225fc4930dbd10d621a85010a221f345384435897e141c21a44bf8f8a299a224c079003e0c4221ac4ef1539109e437835f02a6109609783048847015c02d8228883b0b641fcc11702990f56482834f131104e61f98138835702a405981aa878b0554188439592a2056c4a3436180f201dc0b9431f82e6035c0d5430f863e0c3a17ecd2f1a2a32e2174c57d0bda1afc36742e58a8e285a165c35f11610ad6234803c827334bc68a824f055a15142e887390286188430e85c3102608b409c425d85be0f52125c35f0d76199445d423d8c9e18e412786ed01320bd4130807f0e1506a616f866307a906361c481fe82c30d341a989228263176c1fc408b86760c1a033c06701160abc0d441238a8a1f52045c0670ca619cc03e8423011614d4157844903fe030c0608027004a00541ca838905fa08f4412408b831a0fbc09189b71382151404589ce8247019c09881610245058e1898a2882c31774329853d0e91048e15a844908ca116409881230c9e07fc01280c1031a0fbc172822d0b9e23842e98a5f159e0ba42a282ca82630ad40c68067026207fc1ca83890a7a057422480c300fa0fbc0b1825d06b20d840b083530422259a0b0c57b0c9e18e41278d2f04960ab468a83c51132074c0b0425d82d2344a098c2b5031a10740ff80250892030409880c300fa))) (q (q (ReplayFast.packedGroup 6 0x259c0e989ce84c32b141758aaa84bb192c0e9894705d6254211fc5a513a904e6224800b00c6146c28a81d50ca614e433986810bc204e41b58369047e0d0c12c809b02d205741d484290bf2049c2b6846d0ab109662d2883c847f0da411f835900c6146c329822d04720cec1de819d0d0e0b346718657044a096440d89d284b31afc2f385ed15cd04e633980630a72002c32986810bc2018c00585150a3618d412c815306d212bc1ac8539106e15b40b584391a0e21e43d480630016146c257853908720fbc09c4259864a018c1a18239032e1aa212ac0630a720c44009853284970e1c093422788fa121436441f3845200fc11341d5883a002a0d4c59715cd056e1878a28827308442d28ae68017169c00540d588563412033c3210b46284a005c2df00c6002c06a80670272056c4b58ac5092a067c0f9415b82720354005806700c6067c0ad841b125a1be4505415b8c96140c4a88a510c72189c38a81d306fa26da09cc00b01aa019c0318939148a2a2c0cf8a7907e615ec3258a15069e0e84127862b05520aac12c86cc81ab002c033815b011603544b58a410df22b1206ac08b01aa176c33987a5027214ac341413992a226dc0e983a30d9a1cd465b82a705d22b0206ac08b01aa04c62d2896c81ab03541a786830bf903562d28a428117285433985a5151a176c3d2870a80cf1c74031400b80161dc40ad8067011604e432580d5083607cc4b540d5925a291c0d48a0a8117140c0ea40678c9629c449c8a15069e0bac53c400b80c6002c0cf806680ff170469740678c96019c4b58aab14820d3c1758ac480cf018c339808b0bb61e9403386730bb61e94295847f00fe04e429c8131135629c44a381d301a904c6295807f0c960baa03fc07f0a06254454b89b70cba05ac0e9819306860d6411682610db632dc38640d58bb6192c36f824f07360aa4306408b8c96018c29c80d5036e04e40458a4312da06a4556408b8bce04c432e808a8263251c50e8519026106de03185391452140c4a88a97158e0a9432e85e7036e26dc0e982630d1a0d6409a822d0d3a1aba0dbca970cba25442818a29064a018c29c81b706b209260c9813502a608e421241b78bce0a9434683b504c504c612a85870dbd0356031853914e224e450a8a8d0cba0d3c53c854b06e207340e98d051345019e2ed847f19da019c23184bc8017056c00580d50c9619cc0318539026209240db8657049616944b4424b892a092c1d18143059e0cf40c9834f0e220d6451c8718836f192c12484950ca2128c0a1824b036e250a125c49507460b3c19e834f0e22170c50d4249942224d40d48a6c836f152c12540d58ce6018c29c8131001603542d281450cae06dc4a2869b011506de1d182cf069e165c51d41a9869e0baa06ac67300c614e4098864b0b4a24dc1758a6e8117152c06a868b02861dfc045834281ab19742a5849701aa1a2a005c00b02b7067c03140ed8162157a005c67300c614e4098832704ba06a41ac82ad00162a4c4a6849302b5002e325857b055e1ee43de893b129e179c32e84930d1a1dfc12d87450d3e1d7419e83410d5e0d341d3839d01da06dc124800a855f0d3c2d28a9509260b0a156c5a5144d097603185390ce604c453b859314e5092e29787230e2a1a120f9ca8b1482298c1a7840e83ab2a5c25f8a5082b70e8c1a786de8273125424b8a708137120423c80c480c70b7c09c806301362b2c4a98771159e19240ea815b0a7a13ac08b860f09fe2a620eac13900c6026c3b88acf0a0e29ea09cc2df00c6026c56589530ee22b3c324813902b726e41a9856282730fe416f806301361dc456781391532056c4dc8315049628aa0adc063013629ec55784950ee22b3c4a986490b1218e41a78721145504e6031809b155e1dc456789530c92152c169834f06a628ac39089b88137018c04d8139138a1dc40ea4139883a1dc4031809b15be2a0409c8665156e07cc4e2831504ba0d7c51a41398ee2018c04d8adf150219244ae8aa10a8e0b7c55b81f30272271204dc2df01360d7c19482fd013504e61a982d281370b7c04d806302721444157831b130904e61fc815b0136018c09c8665055a1434157c649062a24044d785450ba10ab6324891f130a28841a986590a8a0be4409415b81361924031815b055e0ab427b89a482b70fe404d806302b6192409c82ad055f1a9418a8a1914420b941694139864204e2156c649120226144d285470ba1056e44784f714d104e650781f31441026e16f80630ee225840ad89c906a6193c04d8abb0a8a04e434f824f1a5e297c3bf82ad1a2a0abc30e8ae1045a179c30d415b85b2056a031c2df00c5107e163842c85970c843e4426b8b7a1d5429840638ee2018c13582cb06362b52175c54b05a50b2e16582ea85fb1aec11c8325084d0bae20f824b00c61dc4175841f15662a7424b826b12b20d4c325886f02860bf452c82af15a2164c56b441f859609ac0318771062628c21cac325026a064c11c81530ea50dc62f382a504c61a2a169c49704a621341698359164a14ba175c09b05970c6c135c5a704d509c61d4815c84d7018c3b8815b138108f602683b1004e07aa0adc3f90135022e11687450d5d018e2d380630496026c03184990a5a194c3b886e90c961994343815b06e2094c169861d0472022a0adc545120e13042e940638a5a) (ReplayFast.packedGroup 6 0xde4260cce3007112fe05980a9003a003c0b781a50a6a047225ec2a70df61cc425e87a10b5e20ca25ec6f1054d128e2ef8cc8854f1dc425140a5814a08bc15386da8947128c41a442181021082258c3d90f6512be3db8618895331042c38c4a8947165c41d407b816e02d403e807b0e1d01e603d80790d29127e12086ba8923220c085886087e72a342c98a86856318a4316805900ba1392069c0d3056109ae1f9826a8723194c1c8418f8ca60c1c185818f04c20a1c09740a586920292107c20f0051120638485350a2a11e6025817488db1c04691856688c714f40ae4449954e13cc543443b88b6040a21cc0e50aed06460c8855e886710cc21c843b11d21664472443b8b2a168c47744398b3e16a42d78ada886710cc47585a511ed10ce2d885ab15c110b632986b2885300841d844278022109a158c2811a9e0ac2213c0250761014607e805083d307a4043842585ae01240a6441f809a07ba20dc1171a510f0e2b286590e5a32dc34585e30cb20b1c30b846f083e0f0a08ac1cd091d00c608a8030881f163c2fa814e880f17d40fc41d58d6e137a0e5c64b0a9d071e0e381d70396053a070c0e10ad60752200c05b00ae003400c82c703de08921fcc5db08650fbe1f783f90002148a1fcc3ef00020fe41f780bd017215741da8059098a13e409b8c8a87f31f3c18d880a85970c6c165433585a20d1c19a43ef876a151c2a2880487ab199432f43bd80b60164320863306150ed63b8882b103e165441143a78bba0b0430942f38b9e0bca158c2810561052e327814a873b03d43b9439b887619fc21c43958c961a7a1bec04b1a1604721b8c1df1a090da60728d00867b0d2c34f433b83be03ca19bc07700fa10fa161c431058630aa195cce30455096609584e505c2138a107c20f04b10ca61178406864b19043198308855b19641564315830634f20cbc32b032e2aca187c0ab017a122212fc665093d086636a8aaa842317dc10c8614814b08bc12f40a187e6084201cc0a50072028212bc21b0c2d0866147829503f1062e05685ea8147086c10c4051831604ba01cc03900a2095c051430d8fb604f40998c1e85ff156c39d42fd8186075a17cc15d05d7190c0a642e986160c1c0c7812e81db02b407642e5853a1d3a170c46719f50b4e16b8740859b0c3418242c3879630c2157c4a9094e185a10cc6190432184a153c2a70b7d09ee50a835b13c9098618581010c89097605780ad06d909663328b0084ab05fc2fb81d68493043c014424385b60b74014420f85c2083a045c05b0176022a113c4d30996191210dc0af01621802033c51300cd086622f8488841f0b8c01441d588ba12220dbc6010c2d065e2a38a9680cf14242878a7e80c7018c03341618cca1284171864482b7125c2a58d2a82a71a443678ac10a8a2b4207cc08f0e2503be39d86650c860c1a066c21b0432083c611409981f203ec3224085836a0212049c35b12f5022e02c80b906da0c12033c1611429018e28580ee8017018c0cf800b09d6018c29c82df08920c9403385db08fe1b8c2bb8629032e056c0b58343062208e412180190aa60c2a033c00b0a26002c275808b00ce024c33784fd1555022e00585130115024e32982df04b2018a045c06300ce194c16f82590199019e00580930cca019c04589350a1613ac68f896a8117002c289800b09d6019c04986650116347c574408b8016024c33280670dde054c04582df0c960a940db89d303a6093c04c8337045a04d41ac82fe836f25d4005408b89d6347c52040678016022c28580668117024c005808b0d3204c2045c08b00161bbc2bd80930cca192c4ba852b049e0aa42d286e713a9022e00580930cca13ac68f808a8127002c16f864b0dde06dc0a981d504c2024c27889fb04b906de0058669019b075437782df0a5603340db41d59632002a04dc509013504e609c8cec82db2a342798aac82c313cc50e415b887a04e625e84010d6d045628384fb125d03be27d8a0c819b192c17585a51559026e27e8a70806324e427989468017018c0cf85a705be002c329806301361b8c09c85390ce600c43848499022a05d433286228063002c329806301361b8c192813903aa192c0cb812f02c214ac13080310492033440382550286056a066c063032e180c2b0815f064e05b40b483bd03260c446468c6118fa0da400c802701de089c0ff86c3192a324c13d80cd082a33a212ec9b305d6269a04dc00b0ca6018c16f809b04b31c2424c866502d21a1a04dc09b00161784329867300c6067629c868082fb1ab44e9409b80c614e4005816105be0c942248139033a065c097825d100e05f431a849b07560e5412c8ce306d2026c09387aa84bb018c0cb819d05be112408a816903260c441a183690032009c11c809b0616338c2d687aa82c304e4337415382c20f5209cc1d50016194c32580630a2a146c29581390dc60b7c12e82610062092432582df04aa09840a98143064a018c29c815b02ba0e6c67a86cc82b70b7c31a831302b509760ea800b027205a412e42ad8cba196c5534031935626dc2a589ab136e00c44ca425d89620b7c22480630ca61b8c28d852b0a2a192c0c9831106861a1c1ac836b06d20064013822d0cae16b4113826103fe15b42ac846d0bc61afa124c52b04b904e616f80630272002c28a8325049104e616f813884c7)) (q (ReplayFast.packedGroup 6 0x1e0038c510022010a003c0850012311422180b1000e31240d98c4301fa30fc019801d08b6027c22e8c4d18ae31542c8817b00e502160038c490466034462880411806033c6238379106e11dc62940758416311c10682031805002607e8c3f001205ec62a846708ba13dc6264009802200242308459189a3144021c0b10109002607e8c3f00e200cc22181b31886014c02186c10d6a00ac00480b101d200440118c4f00ea07c4193815118aa119c22e8c4d18a202161e983c680eb313c62b844300e200cc02986b500561c7c13385b700be14a462a846708ba31346288591070217cc239807480bf110c0128011067e0e0c1bf84110762312a004c44301d2008c234846b08ca313462a8c4f0a5205441c080e2800f06cc621805301fa30fc03880ff006603a4011835902f2001c02f80c70d820214221846908d6119435a8c4d18aa313c015852902a20e041978009067d0216012800704f2017c07e8c3f0366310c07f8101003a005c11980c5040a18040298233163a2c6c2db827d0c8a171c042427d89b6157a13cc00700be03f461f8071006605e40d98c4300a6009407f8101003a005c11980c5040a1ad401580c70d820d640748023163a2c6c62a8279189e14a40a8832f188a09f42e385b70c8a0cfc1c08c4d09ba0ad213ccc3f0f76014c2db85c9010b02146224205963a2c6c1028c5508a6113c6268c4f04430ad425483c2840b08cc58e8b1b036231342238c51040a113462742058bfe120c24282050c8a136c2ae41b189b20ad2063c00700be03f461f81790366310c02980710066009402180c718aa06c42238445189a313c26c80f08363001c07e8c3f02f201c401981b31886014c02f8043003a005c119844304f1031e22984a71899017e00b801d0466031c06880c508be3142003c017003a08cc62b8007018e034411080c4801316dc13e8c44800f315c07e8c3f02f206cc621805300e200cc141871f1a9a1a8c66780070986137c6268591076e002402f4007899606cc621805301fa30fc038803302f20a0c38f86a3004a102462685910fc206c4105820d1882311c0038c02850703fc07e802508ae112c22a8c5518a2313426a823484fb064c0f841b38366313427b8301189206cc626827d18ae005c00e823306d109f600b801d04660f44110827982ee0312110cc5108ba132a0d9c301189204ac01282b5007a315c23384ca81c70cfc19382828067038c13c80230e9e00cc623827f036500ce1198221180600cc1f58c5083673124180828c81c7310c1448c4904fa311c00e81b3002e038a0d9cc430516315c2348c4d002e13dc1458c570466117c0d944a988ca17143dd44778082050460140d181a20e120e4c1c903e108ce020823287b3033c1c2c041180508ce1198c02851b30f4020847684670614274406d91f2300a019c16704f200cc626806180820f6460140418082312c27d806100820a34119806c851b312c22d84cc846708cc0c2816701ba015c0fe80c480c330f411984f900c23122119c233070a31346728015094d08ce0208c4b04660f84629423398ae08cc6258c430b1a01b410080dd00d23104254876907960f743688c4d18a20a3422d85750b6a122433387ac8467312c301860518a20f846298575046613ea030c0610276314a27cc4f9070a313227dc3cb189913e602b80dd030e059c14e80c508b6314402083dd189513361ee8c5080c3018423bc1371805018606e806119c6315400a8689094e315a1e3cce318050a0e2db81f0836709f41418c4708ee3112070c38b036501860208c4b0ada13346268b1d01ba018407083c718a103860708cdb0de61eb227bc4e318a10e16020838489c7138c1e98c02870b0f2c625407380e60e12274c1371879138e1e380411895080e00382031881137e26c84cb8d1231520fbc1f709d113162628c2b07a6327a262c3c7079a30da260cd051a5212fe024811c897b12f418d8313141512f64bf83211329054e3bf868d0cb2054a236cacd146d0f0e26e864486c304b433284e286631f8c56e432b87120eca173c3dd194d0a9e08b853d06c107be24984f10681059e0f78167054e0b9c18d82a685cf1f5c2d187d283df059c15382e70662003c00f81670df607bc15387070152003c195433182ce0a9c16383310b520c6c3e9433186361e62173c32106361f2a0b3c167054e0b9c2d387ec85cf0c84153416785ae123c00f84bd001e07ac0e68d29020a0a9c05980a902ce069408b84bf05ce17542ed83c308da0cc437287fb102e037c3fa446d8ffa209c3fb850b01bd0cc619882a68787204441083318a2215141e142e7891e12f4173837b06b234a405980a902ce069408b810500f20a9c265865908da0cc42d18605102220843ff868d0a2212542c4878086631f9c40c882906920cc2236c2a709be168c40c882908da200a25fcd29091e12f425f865500fa1314260860689bf2044410846d0ffd1306054807d00ee003c2608004898b1a04003803682cf34a425f84bd091e041403c84c502ce0b9e059801d001e0de436e82cc82cf067c153864906f60d640b385d509be0b9c3e08831105e0d5c36b42e78b4e0a9a0b3c2a70c92132c17385a310221f740b3878a85cf1f9c40c878f02cf0d24173816689bf0a9c3c685950f15132e15387c70b461f02262c0a900fa01dc0078607000a) (ReplayFast.packedGroup 6 0xec43b6868083db34a41b04085867e006429a808b019a005c00684230f6a067c08d848f0f4616640f687b080330cfc066805b00ae0844042832d093234a41b08225046202e4055801b001a00640d28463083e07c41d8436186361e5a196c21100b2015c291804e810b084419f83b50462016402b808508ea11c441e82550ff10846066805b00ae0d843da8225039a0414108852306590846045805b00b20c141af87e906b208441ea85410fb206443758cb70d1e196c41c4361867e033402d805706c20c6c114879686c302e4055811703490cfe1b0808b002e003419f819f02390da62a0821086c30d8402c80570a4a013a1b0c05d00ae0d843c3807086c3022c0cf83610e9a1e1c197436180ba01640a686430c6e07dc290433f80ba015c3c3852500e10cbe02e80570f1231e463a83cd18210336045805b00b2015c182837901990c360cf808a85d7045c2a88643030107b6118800d003207b418c81ea80ff0d2c03f42cb8bb6181a0f6c00d003207b2058c11708c5023e04780b08423017402d8059040a19da05dc11705d6118a045c30d059602ec11880b90156016c02c8205077a084404586930a42045c0d142738c9a09ca186c2cb01760c34118805b00b208141de821106420cb602e805900ae202c41c84fd077230c409b8c82859702ec19682cb0fb10cb6189830c864f146c28b83ee817702ec05c805b00b20c1410283bd161a0db218cc5dd0c0d0c363f7859d0fe2198c0a287f085f70bec480835710b10bd617a85a10b562b7217ac8eb0b2e23c2065c025002e34a4065848e85cf169450142e387960b9a169cca907a232b210fc21f00d507be54c81ef14f50a86059807906d90a7e33284e50f4e18ec321820e84bf192c3268a84841f097c107413d8e5604f462d8419190d06260c48576853727040c889f08533121430a429584820fd2149c1df029107860f08cea852304c44b0428f887a1f7c21b400f801e10a2146c55506c10a0e190828283c30b843d341d983b20784014428b893204a2144c439034504262488109020e268a141c31312f909f618989c084f32b5c2828a8c84ef11fc30c4275864228ca138c32d04cf28dc18989c8839318dc317863d0c860722130c4970a96132212ac65307f1010e0728042848f1974471423b8baa103a07fc53701fd08d629d8270807322b401c423389321202110c2e304c1085e2ea825484231954169420d8baa084204dc5130135082e2d385b28413176c57542078092349a102c635114101c603884c507ae0f3c1e48c2880e301c410283e307b630ba102cc9907d23092038c0711935080e2ee839083630e9c0d880d283eb1934370407f828e01fa0f8c5df0721071604f83b08087117c021407180e2329a0dac439091615da0d9c1b315ce17b457441b38bce17a457241b188be23540728042835f14ec0ba41a98aea0f020c8c2d1068e0bd2015c30906160a74015417f8a3619ba0bdc5d7063105e623583f701b636020bbc4f50a8634b20a8c15110860d144204151869e0d24431414198521054613413d8e5631fa009c0130046047204bc0d7012d04ee023833282671164111410181f619d207ec59b01fa169c2ce8ada81fb166c07e8ae081ff18a43188cdc81fb166c0d440f9804e075c0d7829b0bf50046011801103d503a62ec824104e9038e2ed8cba81b719c435540d38bba0b0430c40d18bee102a067c3ab0f85031e212848e8163177c13b40a585ae123c694837b060e012436e409f804a005408d4085810a319409e8c1c810b04cc09b8c1080eb18d4321830880e702fc3a74071898a0f7c618406d8ce6243c1b6406583ca0464109406181b6024202fc5df01f101563208633060d014e2f2857d0149013e186813b02821f92021c2a1170501062fc85ff08ca05fa003c28d00c231340208c03000e08cc09784d107da314a019c48b00123372015c1c50e9d002624585370919001e1c284e9006603a40128b1d163603f407f8101187e01c400380430012315c14a82a105360a7c6238c49188a310c1ec832f00a600ac62681b118aa08846278151089e1e4a015c0070012315c14a8c47053e310c103829b188a091c003800918ae0a7c621805301fa30fc1508c490536311419781b5052a311c1ec8043018601c401980250d9624442a48d4d047611342db802a8013013c36580070012311c1488c43051e311402f80551899013e07e8c3f000e0024623829318920a3c622832f0522310c0da80c3006600942a4823b0b6e16e401540098012017c626400981fa30fc003800918860a74624804300e20104601804f08aa085c1b980d30d1231446688c548013001c057801100120804104806c80130f640048c5508ae010c07e8c3f00e200cc02f8c4d0b220efa02fc00701860192004c02500be112c22a8c510012313202fc05307b2010c00380fd187e01c401980250e3e1a8c02f8c49008603f461f8071000e030c01283ff189a16443f0405f81860a6462281b503ea0ffc6264043800e030c07e8c3f004a05ec62a804118060ffc62683d718a6133c0c8400989b208d2003c007001201946264009803a005c119800700120312015c7bb189d00262718176800f06cc62180750366310c0428009188a110c02980fd187e01c40198007189a119c230846918aa313c62b817b0a5216e435a802b00bd)))) (q (q (q (ReplayFast.packedGroup 6 0x29e00a82b10a6a0be401d88ab05b614d40f980f107361784053860685b715d4158c48f002a0b6c3b8852304ee03ac12a82eb03c6076c46a8cfd030e0f040d280a903e20ac41c387aa8563005416d87710a4609dc075825519fa0f0415842b58a460ad216dc0fd05b619ba17ac04d096e12b201dc01505ea00ec0bf820a861b12dc69442f5802a00ec175c2b505b71dc429142b58cde082a09ec63702790a7625c83a909da083a13bc51304ed07ae29d843e8317026c161415984ca055a020c04103f100f601e84e7008215fc67b403d83f2056403e805a802b0054247402f993e0fac615401580d20bac017801511aa0b1c114829d007a185c13287aa807b061c07281a508fa027400e81c2802b0c3c175818b056a19fc10382db03d6005401e87aa856b062c18782eb005e184410382db03d6005415a87aa83170bac337809b005e062c2ed83ad05e9062e175866f013603ac32a8607061a15cc0c5842f01360bd2187c043005d00f601e893119f90c362b983f085eb10ec161404980920fea175c7710a4103fe0128015023902be05780bf034900be01780fc80d7232c0a4403f850a33dc2f8402f807e01ac33781450c6e34140a680491612047401281270aea03fc1d781f2805b00bc01680068563040c038403f8dea068433781450c6e34140a681e3007e047401283b30543049c2ba81f2853f00e41bd404b809601340a4429389fa251a146c4fd10190a2e01f8ce302320522067c4b70752033a13bc50f09fa2a72035cd6f00d6052207ac48f05ae0d9c07a4275845e24e2137cd05029a012466f426999fa191a07fc1450c6e03fc10341d183a21eea09cc47f027221ea130c34310a61ac2067c0cf029905860b0811c84bf19540ce40cf8c86033a105c20b05e9096e32e8260803719c400d42598a7a0baa11ac64904bd07be24d823483870b5c260415d82ba112201dc29302320cec15d803b038607ba112c1170f5d07260e489190692275a0e4c34f068a242a01dc37103be089401d8ce304de02bc0e4425788be1eaa0f7c1df03de09ba032c65500ca188a05ac0b5054108ae1538215075202ea067c2db041e033c05e41af8c86127424d8058808b01140d742158422078c0ed8018842334140a481130179006605e80190299081e682814d002212fa0f9c4b10e8630941ee8c2e83e302f4107814c837f0d5c0df41ef807608aa04cc099023907a624c8515051906be048821504ad034e33282588087059c1d380d300860a5a0bcc48308f602720b0cd110131057628584ff14d50176339805c82a30b5c2608d1102c100362ce85a7001a09d2091c323040d03460a8826906960d5c4844085804e00540f5400d842200341af829e80a30144182400d8422059c09182b106b20d941b3820b058e03440cf81d90342025c04e847d04ee186430b867f0bc605e423284690aee13ac0ae80c71a52041404281110a2a12dc3b98ce50b4e16740068a5a810b0b5c32484c115de19640d7868d0efe1e0412d808513be0cf443e40858dfe021454741af8cb21654346877f0f02096c0f489e1035e24ca0f4c6ff010a2a420aec3590c920a2c32c86f682470844333816702ba178c158835906ca082c16381f11a52041402186190baa180410d846908d633f408b81e90cb210d42d3868d0efe1e1412d82d503de048c2b241e98cce14940f9830109c10576108866705620d941b3820b0cd60b1c2ed861701ca07a40f88d291196069408b815d075a149416141f18b4e16740f842b184220a7e1bd82c70415071e0e3815883d3059c22d80e50139039e16b848f03d20c1a053c0e707ba029a07ac1e901e90a2e2d382fa84ef19f430c40f586160b5c09780f50299083e08c820e827710dc09d843c84d30d440a842498cfe15c43084243803234a2110c233044108c623c818084430ec4145407f892e152c03f42118cce03f2107c1110051081e19088d083e30c6c4e141ed84420ba2047c0b9091d017e23f808f00be09a43c840f781ee04720ecc5db04ed06c628a828a835f0d241ca4173845e1afa0aec19f00cd050629b875e827b12d40a6413783a60642006c13d026e003420b84130832301a090c31502e50006000829e8203000410740e18002081a06ac00103b1010e000804281a300040d840cd80020402064c00101a1031600080e0817b000412140b9800210aa055c0010975027600080c480530004014408b800232d2042c49309e2162202ec65501c5016e000809c80b3000406a4057875206ba00cc0010226092200bc0f5025d00360a08c048003006433787770cc60c9c000830d0019000600c877700020da41f7400d80321e1c68f800d002e04843a68057065d013e0cf852280330064045805b00b20de418240198032022c027805d033e0214292405d8032013c02bc0b9015615d40d2404f80ba033402783610f69013e027805d0032022c11880bd0156067c1f7848d061e0ac42518400809f017402c8057002e003408d804e810b08c43bc84ab061d0176211801908de033411887b500ba0ed43bc830f0a1a12ac3cd879d092a15a4397825b06ee1e7a02ec0cd00321ed432a823100ba015c2b985750192144c161401b8bae14dc3034019819a016c02b833f0032021400d82290f69006e02b85350ca6016c02c81ed1a52089400d820502b9006e118801b001a) (ReplayFast.packedGroup 6 0x2b469e40a786920d3c4ee40a5922a0d14492409982ca2a2a049ca8b04ea2792045c24f0d4e1b7c15484a4803303e400c40858afe00ba041c351109501c615182e3193e0f4464d406b80d601c4542407d93ee2b8451b809315b901de2cb86cd15c901c61cf83a314bd01ae1d083a3148901a64f38219128d01961ab834f10ed013e31f807b0115012600081a680430b6405e80f90041010667d84a7071e030c0e340398ce212aa019c64b109d00be2ea8217029d00ae04181f48043190400c80bc803f075c020401b80f6040200cc40308a10056543850515a1003e1d28a8c800300540004009850a1392000c001033e003c000841b00121dc400c4009800234a4004801b021e003c332841b05ae031c32a83330056007c01080a9016e0514292816f0ece0b2c2448070803705bc18c4009801e1994000841b05ae031c32a80390666002405480b700661dc400d4009818e0b5c00786650002106c32a8039066600bc0044039801e000420d82d7018e195401587710cca0ccc05480b7091a0084292804e8057031c16b800f0cca000420d8655066634a424780390092021c31f830b044e135c337802a8073031c16b800f0cca000420d865506660854017c2850ee200ae292803c803314940254009842207740f280188003003c000871d001216ec017400980560004007871d001203f2017c043086500ae000800f005600bc32a80e30cca0b5c01b81c304de009425082af03ed00de28a81b107160882017c00f00021c7407e402b801e199416b800106f200ac05281b102820192015c66505ae123c13786d9061500060008631028a000400780fd00120b0414b88ad01ae0d9c0d240098c7a0534455829f001200ac1b382b90c7a34140a688ab0cf618c433c86710c7602140538037117a07fc0ea82f5088100ae31880e6801318f40a68d0503be22ac163803911a9000600787750002010c247800103ba00bc2ef85bb001e199416b80c71a521954034833300120334137802a801301dc00484ec80d3123c00085bb03ba00bc2ef800f0cca0b5c6948655093214ec088829d066e09a40354001801e199416b80c71a52123c017865500d201f416382550a4a337c199800100420abc01e407d801e00bc32a809902a2003c33282d70caa031c199848f03b634a42eb8681115600240578100801301f405480b700120e6a057c57f0c7e016c29280d28133123c0ed800f05ae031c694802f0a760a1c08880af0d7a160c1d48269013102be2eb84ed00b5029e16b8206813310dc1cd85df115501ae0e08049018a191407085df072e10da017c771001e199416b80c71a52123c32a802f050a01ac1708525013209bc675406b85ae199432a8285093204440e08766805f00bc2438d29007f07cc01f87aa805f003c3ba800f005e0b1c160848f1a5201a616b82070cca195424c8048805f19540578cfd078201a42928d29096a00ba034c37b030e06940548cfd001e19542478d29018e0b5c332800119be04ac1808499031e03841c982fe8003199418581bb00020a14157404f99f601c2025c22500ce03aa00dc04b0a4a006a026c45d0915012e24c80b0807f12dc1be401b80360fb41f083e7185100f616184310ef900ee2ea8618805f036c0db401580d201aa007c015001e01a40a440159196003e0078015005e00f415380cf017500be007819f001e005428e853d022e02ec293841d029a109c31e8607033609b409040158cde005407e401b805e0f741f28c36802b006c00780150076029c01e40158036003c00a8d1f0c6218dc379814d022e0eb200ac01b001e00fc025811704b200540c0404b8036026c1d680eb059500fe00d800f0a7a14fc1d6401b8036003c05d803d833e147201dc04f001d006e021848f003610ec01d82c704ca185a01dc085024d006e007866f0176062a00ac63b0936013412a83b0801f005400780dd0515003e00a803b0ce200fc00785d504aa0b1c2168cfd07821862007c48f025200fc01d801503b600f40078d290036175c14e403d807e005409481db027200f4114804b007607c401286710caa0b5c0f680c48273012c03e838903e100f601f82b7043a076c094804b00760054694813d022212dc12581bd007a175c007805b02ae095c2ff4129891e00fc01d8671002a19540f18129045234a416b8139022201f40d74139845208140108077015202dc093813902b10816694811105ae19c432a81af835e016c32281ed86060dea094c03f03b6078c01d8015058a04a403e80f103e210142018159891607ca094c03f043a076c0f1803b002a34a409e81bd073a0b5c18582050c6601ec094839903e104f6437835f00a104e62eb81ea825303c40ac410381e2099408182fd02ad00fe01f8015007619c42ea842d0caa036c15a8145027a19ba07ac4070445029e0a2866f0c6e12dc0a6403f8ee210ca01dc48f014e0054158803b0caa34a406382d7115600fc25984b701ea08f41d888d5058e0e3401c8645060608a207ac5db027100fe158803b1a52005408882d7018e195414681290cde18d431d863f014a07b407a81bb007e06ba146c0a705620a3416385750c2e09940f9428d856200ec04282a0814f0054053830d0cde03f2053c0150562029c09486351a3e18fc31d853505f20bdc08881190caa07b40dd808b007f00fc16185130519)) (q (ReplayFast.packedGroup 6 0x27c069811a80070aec001400f83420322005c025004600bc0fc8133041a075a004c1cb151500163b88655001219cc03c82d90b76123c0ed81e3000a040400580cb00b61bba005c009091e076c16c8d290b7600dc05e40058012001432a800b0dc6002c002800900ba0122005c0091a5204142dd8005001a000432a800f083605ec0058a3712c22a94542834f09e609ca007c009091e076c69485bb05b202f4004800d0b76123c0f181cd1a520b640028001007208d4032810501ee0d0c1168291007e32fc0538062801300140008655001e14fc00e801905ae34a424786650226076c07e85db004206ac12180cd0a4a006c0258101050a035c004885f08f604b42ad4021800a176c24782d70002097c23f804d0c22257c1834019803a0014007800d000216ec694848f020a044c0878235039a076c00c8029006210d4052802b004100c62ed8d29021e123c16b825f009a18c41744029836600a45218a0312da2b8457482ad06b605ca014c08f036600a401880330b262b94156835b0d7d00ce01480310522164c1178ae4805327dc56e896115be0a94029401d800a08ac007c0fd0066003c01b848f05ae05340f18665000a176c000865502c209bc00e866d12be00a2007c03301fa00042dd800d000a00dc6948105091e078c0228435001d01162ed8537016d003e06882350c721c54007802101520d6c0fa82730c4a01a201bc0fd000a000432a867101c6069a019c0fd008e34a40198167091e046401b821d03fa076c33280050bb60b5c2dd8655008a015c10780cf02f211ec03081eb025a18043b080030cd900de24781db0cca00142ed82d70b76000432a83070616097405a812d0122011402b80cf00da11ec05881ea806734a408c8111000a011c33280fd000216ec06882d7001a195401b870310761fac3f98835103a20b432d835b0065011e24781e3009e16ec07e80050a76176c000804908fe031c0238440809f16ec00282d7000234a4088811900f600640138058809b08740ec403193fa27dc2c98a02801f27944f386b913e100163b88005001e03cc0f181db05b20dc403c82150ce6195401881010afe1bba018c00f05b20dc400286ef000a003c20e80f3001a0b641b88693020a073433980010062175412f851f086a155c0cb806b075a3292018c235015a0134018816d02ba0d3c1528cbf045a0d0c09a859302860d6455d83c51549013601f834f052100fe0158a87150a164c546400f8ee2003a00dc21f01b2338a007c00f0b76001424781cd08360034000801a804309ec04a401b80d60294027400f800a000432a86710042003c16b8d29091e044c08781db003606ac02d4021800a00340008021001e16ec694848f020a044c08781db00f6016c10a803f0ee202140528235086a147c078869f0aae065c015877f19522a1c53f8a710b16091a01fc3ad090e14740818070801f0084002800d0002195429c80db0b7634a42478105039a1dc4052800e80430014293811701760a9c29e81df029a109c0104005800200fc002871d034d001600282d9007e03cc0ed83710d2602f40f180790caa19cc00d805b025615fc0f88261048a02bc2bf81e101fa092406d403f8ee2001407982d906e21a4c08281cd001a0004026803f000214d40d3404d846a01ac032809b01860384542403f8caa001416c80f303b60dc434980bd007b036c07e401d85ae09bc1854005800a1dd401e4005801a0014035801d000216ec08a8076803b00146948105007a00042dd80d1002600fc24781e30172047410e801c807f00340008115001d00de02d804c800b00dc01e800105ae195400281a6806f00f4332800105ae19543388037034d00f63b88001001a00f424785bb039a0344027803f0742165c530407781a2013e01f864b00ed00fe23680a0801f08d434f877f00fa03841988593001d00f63b88d29091e00fc2dd80fd0baa01042dd81db075a0b5c07f826f0a42013c10f803c809f175418583050c6608dc07a802e807f19c4000803f0baa0312026c671031e19140fd804e807f34a408c8001022201ec02d85bb0ce20b5c0068655091e076c081804f0c8a198c01f81970aae121c291827705a500fe08c80010a6a00fc026400f801e2992070c253049e0acc15483bb0c4215e41ae8a86807f15d4672803e81bb165c568407799ea01da056ca43011f28dc2c98a3c809b023c076804d0159023e0da80c10511011669481110a76106c04783a9063e011424740d984ba0c1a06bc761027502de06380b701070b2404140c78122036404140058cca06c40f4818d006e01b4002401980f60062028c051032502e60f181db0ce20b5c00086550cca006c18583070afe04ac05a80b8818b10b40d3401d9a52195416b8671003615fc2ea801d018a12bc05740b3819207e2014c21d0c25006602d8019005101ee05980b500f604bc19240c581f6034a01cc5d70071028656f8a5f15ba028455d408384360a6202bc49900ae083c3ca406580ca020c49240bd862202f4358408380ca020a061c08b059e2aea05ec0bf039e214a054c877124a28c40df8a1c814f0a940b6404781520a3c06b8cec804300840238120814b029c05240b788fe06b4195828e80830e3c0208027010902c62698b28815b06240d140a98712074204aca8b03921b5c543402185ba04840108533012a) (ReplayFast.packedGroup 5 0x26006804b0006008400488d50016008a013c0050ee2165c4e740238ee2236c2cb89fc80170d6416888db0ee2002c0c886eb108e0cd40cf8005002a051c0118950801700643b880050015007e3b881d3008d00562cb88a28017192c0e98263128e355c4a885790526125c12640098042012c00188db058e066400483650342014a004c8db0baa0104163819903420324029861503fa11fc2ba856f060a0154077800b025d000e025800d0006007c00a877111b6010c00280370132024c00440259346279409b893880431dc407e401f8006012c006801f002a1dc416385d50a4a00840cd819511aa03241b2861502f202741fe80ab10be08ea010c0430ee20014084877100ce236c16380050c9618e437680210ede00ea00ac0030ee20034002864b04a60b5400a802514f229fc09f8696804b042c11f401580061dc4006800507e6005411f864b0c721bb412982b30056161c362401584f2164c00a401f8006012c00680250aae1bd421a851f032e2fe40af867106de08040ca819b004e0b1c46d85d501b623540648171192e05bc1b28cb118c60a0400f8053006a094403740278dea10d40cb864b004d009637a851f086a001408f81090aae007e0cb8c7a80071dc4025800d003e000c35d88db045a06cc0e5859715c9000e00f804b001a03f400185db058e23541b2836702f2186200ec09f03dd000e0018025093223541638005007219fc00e8cfd1b0206a430b4039858e028c335400391aa0d6416380390406000c2f1805680730d64002864b04a634bc02b82d5108e037402385e300462bc430b401f8072007a013c69f1a4a1dfc56b8b1f15a100864e0895903a60a6a00fc03d0096014400f818310dd007e1b388d506ce131c06080bf0bfe0d9c002801f0cfe061403a8305064a07ec0dc86c70042055a00fc5ff038e088c013857f003d014601e80510095015e325869f02a5014e2ea809d0192163c0e3405181fa0b1c2ea81a501ca186201ec6530a7a00f200cc0050031003e2eb82c708fe003c30a4019833e0062027c5a50b2e28ec18989cc80971dc400680050b2e012a026c28313b9012e51e8313139d012613e8a30808f165c4b3404586aa236201fc03f120e0d244be403f86a60d1c48a40378b2e192c5688263074614040454033874600ba018ca3d069a273a017ca15069a268a015c64b049e18e41548715005e164c015402f93aa0bc4546402b950e0bc44e740298bb605e404e8209051d0096325859715a22b045308aa708e205da011c9ef136e0ca4562400f8332003a010c02503cd00760c08231038a05d200dc2df06be1aec11c805080331c2411984990a2a))) (q (q (ReplayFast.packedGroup 4 0x1ca2008c3171391000e00187710415002616b80111a5200240ee848e80230b5c00b80130426004400ec2e90eae22d418480bf025d005e16b848f1a52044c087808705d1004e009800980120b9457c82e880130c241838073002d000e0b38005001a000c004877100460bcc295801f0bba0af40268673003a05f4012819d085a017c019802f097a0eb45db83751316142417682ef01bd0096006800500060024011877105e614ac00f804d003a05f416f82bd009200c4012857b0bda0ce43bf87450d5e08b41a18733028612f41358162804b15140b1401d85be0af42ee82950a9a17bc120808906d6007405940238ee2001446d8043007d007e1a28347131500260028009009d00762bf815500b6035404680e8802b203c0cf840d10c10026002800d0ee208fc0018009002a1dc40068347003a0d7c173401d86aa0bbc1a382ed0ee20aec128836f0402003417382df10de060c0d985f9008a05540b4816b059a31bc6388c6d000e09fc10f806f005a305a00ac0050ee2003411f877100060d1c004849f001a0b9a004c0030ee20014006823f001a0d4c09840038096000c0cf800d0012009c3b881070029002e29a802908fe0a3c00e88008013012c0108043001a009c010800d0096192c129863905661bb400480050ee2236c012801f06c5) (ReplayFast.packedGroup 3 0x2a14249810d09de0d04388871b02b62aea003c0170ee2000c5528add0772236c4fb8013033e22744b089c90332041c005809714be0204003809f024a049c62f81471575002e1638199033e003c2ed80830015005e0098003002e067c17d40178026005c001801b134a266c0cf84fd0ea209ca00dc003002e1dc455286fd1509005e009800302fe00540a5896115c22a9427e824f04a60aac15f819f113a005c52f847308420f2c12d8aba802f006c0bf814b002d006e29a86530e92175c00d4017800605fc44e8aa513ee01fc55d4011802223aa009c00d0ee2000c5678771000627243b8800312c22aec1a9850f0a8a)) (q (ReplayFast.packedGroup 2 0xc004800b824623ac18e8a3680130b5c0028663001234a4088801d091d000600080078ee2000c13880210086003400380030ee20042003c003000e1dc413340078006004c003871d1392052c00a819f0e3a000c44e8019150a043412982b30a121bfc55d40078ee2000c009819f113a2a944e48add000e) (ReplayFast.packedGroup 0 0x2ce00040048665000e00140018145001500260038001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26337 : (runProg 6 (evenMask 217) (s26337,get4 s26337 0) p26337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h80 h91 h94 h100 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26337 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z970,Z5582,Z970,Z970⟩,⟨Z1898,Z6708,Z1898,Z1898⟩,(R (R Z2877 u115 115) u127 127)⟩,⟨⟨Z267,Z5018,Z267,Z267⟩,⟨(R u7 Z1139 7),(R Z5775 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,Z7267,Z2071,Z2071⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z5202 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1384 91),Z5968,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u36 Z2253 36),Z3649⟩,⟨⟨(R u7 Z725 7),(R Z5344 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z6368,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2551 121),Z3883⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4652 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1002,(R (R Z5626 u109 109) u114 114),Z1002,Z1002⟩,⟨(R (R Z1950 u46 46) u54 54),Z6761,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z308 7),(R Z5048 u115 115),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R Z5803 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z7809,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3335⟩,⟨⟨(R Z490 u76 76),(R Z5242 u115 115),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z6040,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,(R (R Z2292 u76 76) u100 100),Z3735⟩,⟨⟨(R u80 Z804 80),Z5379,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1724 36),Z6448,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u52 (R u36 Z2676 36) 52),(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4923,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1058,Z5648,Z1058,Z1058⟩,⟨Z1976,Z6887,Z1976,Z1976⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z331 71),Z5081,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1223,(R (R Z5830 u109 109) u115 115),Z1223,Z1223⟩,Z2188,Z3446⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5280 u115 115),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R Z1497 u94 94),Z6128,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2401,Z3800⟩,⟨⟨(R u65 Z847 65),Z5401,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6520,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,(R (R Z2743 u54 54) u61 61),(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4950,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1101 u54 54),(R Z5745 u115 115),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2016 71),Z6955,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z367 71),Z5174,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5860 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2237,Z3534⟩,⟨⟨Z657,(R Z5301 u114 114),Z657,Z657⟩,⟨Z1581,Z6232,Z1581,Z1581⟩,Z2454,Z3839⟩,⟨⟨Z902,(R Z5546 u115 115),Z902,Z902⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6632,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R Z2821 u114 114),Z4406⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4606,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,Z5604,Z976,Z976⟩,⟨Z1920,Z6726,Z1920,Z1920⟩,Z2888⟩,⟨⟨Z287,(R (R Z5030 u109 109) u114 114),Z287,Z287⟩,⟨(R u7 Z1146 7),Z5783,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2078 u100 100),Z7284,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u12 Z453 12),Z5222,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R u91 Z1390 91) u92 92),Z5988,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,(R u36 (R u12 Z2257 12) 36),Z3675⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5348,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1692 65),Z6384,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2585 u54 54),Z4082⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4664,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5630 u109 109),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1956,Z6858,Z1956,Z1956⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z318 71),Z5054,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1202,Z5811,Z1202,Z1202⟩,⟨(R Z2159 u46 46),Z7827,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3378⟩,⟨⟨(R Z519 u27 27),(R Z5263 u115 115),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1450,Z6060,Z1450,Z1450⟩,Z2310,Z3752⟩,⟨⟨(R u80 Z808 80),Z5387,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1743,Z6468,Z1743,Z1743⟩,(R u52 Z2681 52),Z4173⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4933,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,(R Z5725 u109 109),Z1072,Z1072⟩,⟨(R u7 Z1986 7),Z6892,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z335 7),Z5111,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1227,(R (R Z5838 u114 114) u115 115),Z1227,Z1227⟩,Z2210,Z3498⟩,⟨⟨Z615,(R (R Z5286 u109 109) u114 114),Z615,Z615⟩,⟨(R u62 Z1509 62),Z6152,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u63 Z2411 63),Z3806⟩,⟨⟨(R u65 Z854 65),(R Z5406 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1820 36),Z6576,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2761,Z4262⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4971 u109 109),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1108,(R Z5755 u114 114),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z7087,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨Z387,(R Z5180 u114 114),Z387,Z387⟩,⟨(R u28 Z1289 28),Z5869,(R u28 Z1289 28),(R u28 Z1289 28)⟩,Z2241,Z3559⟩,⟨⟨(R u80 Z679 80),Z5307,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u91 Z1590 91),Z6252,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3866⟩,⟨⟨(R Z912 u114 114),(R (R Z5561 u109 109) u115 115),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1836 36),Z6652,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u63 Z2830 63),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4628 u109 109) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z981 28),Z5613,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1924,Z6743,Z1924,Z1924⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨Z294,(R Z5036 u114 114),Z294,Z294⟩,⟨(R u71 Z1161 71),(R (R Z5791 u109 109) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z7541,Z2083,Z2083⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z476,(R Z5230 u115 115),Z476,Z476⟩,⟨(R u28 Z1405 28),Z6008,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R u12 Z2261 12),Z3707⟩,⟨⟨(R u71 Z749 71),(R Z5368 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z6408,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2632,Z4121⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4680 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,Z5636,Z1038,Z1038⟩,⟨Z1962,Z6865,Z1962,Z1962⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z322 71),(R Z5065 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1207,(R Z5819 u109 109),Z1207,Z1207⟩,⟨Z2166,Z7850,Z2166,Z2166⟩,Z3386⟩,⟨⟨(R u12 Z548 12),(R Z5271 u114 114),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1464,Z6084,Z1464,Z1464⟩,(R (R Z2319 u46 46) u61 61),Z3762⟩,⟨⟨(R u1 Z814 1),(R (R Z5392 u109 109) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6484,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u52 (R u36 Z2685 36) 52),Z4178⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4941,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5730 u109 109),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6896,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z341 7),(R Z5121 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R Z5845 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2224,Z3506⟩,⟨⟨Z625,(R Z5290 u109 109),Z625,Z625⟩,⟨(R u62 Z1516 62),Z6184,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2423,Z3821⟩,⟨⟨Z879,Z5412,Z879,Z879⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6592,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,Z2770,Z4286⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4984,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),Z5759,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2041 36),Z7144,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u1 Z404 1),(R Z5185 u115 115),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1302 28),Z5910,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2245,Z3581⟩,⟨⟨(R u80 Z693 80),Z5330,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u28 Z1607 28),Z6272,(R u28 Z1607 28),(R u28 Z1607 28)⟩,Z2491,Z3875⟩,⟨⟨(R Z916 u114 114),Z5570,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1876,Z6672,Z1876,Z1876⟩,(R u63 Z2840 63),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4640 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 (R u28 Z988 28) 52),(R Z5619 u114 114),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1937,Z6756,Z1937,Z1937⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨Z298,(R Z5043 u114 114),Z298,Z298⟩,⟨(R u71 Z1169 71),(R Z5796 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),Z7798,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3322⟩,⟨⟨Z486,Z5237,Z486,Z486⟩,⟨(R u28 Z1409 28),Z6028,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2274,Z3713⟩,⟨⟨(R u80 Z794 80),Z5375,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1706,Z6428,Z1706,Z1706⟩,(R u52 Z2671 52),Z4128⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4702 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1047,(R Z5643 u115 115),Z1047,Z1047⟩,⟨Z1972,Z6875,Z1972,Z1972⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z327 71),Z5069,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,(R (R Z5825 u109 109) u114 114),Z1217,Z1217⟩,Z2180,Z3424⟩,⟨⟨(R u12 Z555 12),Z5275,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1472 u61 61),Z6108,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u126 Z2390 126),Z3778⟩,⟨⟨(R u1 Z830 1),(R Z5397 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1773 36),Z6504,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2735,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4946 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,Z5736,Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z6909,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z363 71),(R (R Z5167 u109 109) u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),(R (R Z5853 u114 114) u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2233,Z3524⟩,⟨⟨(R Z647 u109 109),Z5296,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1553,Z6208,Z1553,Z1553⟩,(R (R Z2450 u109 109) u127 127),Z3830⟩,⟨⟨Z891,(R Z5513 u109 109),Z891,Z891⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6612,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R u126 Z2807 126),Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5013 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z5766 u109 109),Z1129,Z1129⟩,⟨Z2058,Z7153,Z2058,Z2058⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z421 65),Z5194,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5950,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u12 Z2249 12),Z3613⟩,⟨⟨(R u7 Z719 7),Z5336,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1640 80),Z6292,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u57 Z2509 57),Z3879⟩,⟨⟨(R Z943 u27 27),(R Z5577 u115 115),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1893,Z6690,Z1893,Z1893⟩,(R (R Z2872 u115 115) u127 127),Z4546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4580,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u28 Z972 28),Z5584,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1903,Z6713,Z1903,Z1903⟩,Z2878⟩,⟨⟨Z268,Z5019,Z268,Z268⟩,⟨(R u7 Z1141 7),(R Z5776 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2072,Z7274,Z2072,Z2072⟩,(R u63 Z3228 63)⟩,⟨⟨Z436,(R Z5203 u115 115),Z436,Z436⟩,⟨(R u91 Z1385 91),Z5976,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2254,Z3663⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5345,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1677 1),Z6372,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R Z2556 u114 114) u115 115),Z3884⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4654 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,(R (R Z5627 u109 109) u115 115),Z1008,Z1008⟩,⟨Z1951,Z6807,Z1951,Z1951⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z311 7),(R Z5049 u115 115),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1182,(R Z5804 u114 114),Z1182,Z1182⟩,⟨(R Z2131 u109 109),Z7811,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3341⟩,⟨⟨Z491,Z5243,Z491,Z491⟩,⟨(R u28 (R u12 Z1414 12) 28),Z6048,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,(R (R Z2293 u76 76) u100 100),Z3737⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z5380,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u36 Z1726 36),Z6452,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u52 Z2677 52),(R Z4170 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4924,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1060,Z5650,Z1060,Z1060⟩,⟨Z1977,Z6888,Z1977,Z1977⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z332 71),(R Z5083 u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1224,(R Z5832 u109 109),Z1224,Z1224⟩,Z2189,Z3449⟩,⟨⟨Z599,Z5281,Z599,Z599⟩,⟨(R Z1498 u94 94),Z6136,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2402,Z3801⟩,⟨⟨(R u65 Z849 65),(R (R Z5403 u114 114) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6524,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,(R (R Z2744 u54 54) u61 61),(R Z4236 u115 115)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4966,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R Z1102 u54 54),Z5748,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2018 71),Z7031,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5176,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5863 u115 115),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2238,Z3545⟩,⟨⟨Z658,(R Z5303 u115 115),Z658,Z658⟩,⟨Z1582,Z6240,Z1582,Z1582⟩,(R (R Z2475 u46 46) u64 64),Z3840⟩,⟨⟨Z904,Z5547,Z904,Z904⟩,⟨(R u36 Z1833 36),Z6636,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2825,Z4407⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 Z977 52),Z5606,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z1921 u109 109),Z6731,(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z289,(R Z5032 u109 109),Z289,Z289⟩,⟨(R u7 Z1148 7),Z5784,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u100 100),Z7287,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u12 Z456 12),Z5225,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R u91 Z1391 91) u92 92),Z5996,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,(R u12 Z2258 12),Z3677⟩,⟨⟨(R u71 Z742 71),Z5350,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z6392,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 Z2619 52),(R Z4100 u114 114)⟩⟩,⟨⟨⟨Z35,Z4666,Z35,Z35⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5632 u114 114),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1957,Z6859,Z1957,Z1957⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z319 71),Z5059,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1203,Z5812,Z1203,Z1203⟩,⟨(R Z2161 u46 46),Z7831,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3382⟩,⟨⟨(R u91 Z535 91),Z5264,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1453,Z6068,Z1453,Z1453⟩,Z2313,Z3756⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z5388,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1756,Z6472,Z1756,Z1756⟩,(R u52 (R u36 Z2682 36) 52),Z4174⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4935,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1073,(R (R Z5726 u109 109) u114 114),Z1073,Z1073⟩,⟨(R u7 Z1987 7),Z6893,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z337 7),Z5112,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1228,(R Z5839 u114 114),Z1228,Z1228⟩,Z2219,Z3500⟩,⟨⟨Z620,(R (R Z5287 u109 109) u115 115),Z620,Z620⟩,⟨(R u62 Z1510 62),Z6168,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u63 Z2413 63),Z3808⟩,⟨⟨(R u65 Z856 65),(R Z5408 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6580,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,Z2766,Z4264⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4972,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1114,(R Z5756 u115 115),Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z7088,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z5181 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1291 28),Z5878,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2242,Z3563⟩,⟨⟨(R u80 Z680 80),Z5308,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u91 Z1591 91),Z6260,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2485,Z3868⟩,⟨⟨(R Z913 u114 114),(R Z5562 u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6656,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u63 Z2833 63),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4632 u109 109) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,Z5614,Z982,Z982⟩,⟨Z1925,Z6744,Z1925,Z1925⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z295,Z5038,Z295,Z295⟩,⟨(R u71 Z1163 71),(R Z5792 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z7553,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318⟩,⟨⟨Z483,Z5231,Z483,Z483⟩,⟨(R u28 (R u12 Z1406 12) 28),Z6012,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,(R u36 (R u12 Z2262 12) 36),Z3708⟩,⟨⟨(R u71 Z751 71),Z5369,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z6416,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 Z2667 52),Z4123⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4684 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R (R Z5638 u114 114) u115 115),Z1041,Z1041⟩,⟨Z1963,Z6866,Z1963,Z1963⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z324 71),Z5066,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1209,(R Z5821 u109 109),Z1209,Z1209⟩,Z2171,Z3388⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5272 u115 115),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R Z1469 u61 61),Z6092,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R Z2320 u46 46) u61 61),Z3763⟩,⟨⟨(R u1 Z817 1),(R Z5393 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6492,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u52 (R u36 Z2686 36) 52),Z4180⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4942,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5732 u114 114),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z6897,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z344 7),Z5123,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1253 57),Z5847,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2225,Z3517⟩,⟨⟨Z628,(R Z5292 u114 114),Z628,Z628⟩,⟨(R u62 Z1518 62),Z6188,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2432,Z3823⟩,⟨⟨Z882,Z5413,Z882,Z882⟩,⟨(R u36 Z1825 36),Z6600,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2771,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4987,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5763 u109 109) u115 115),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2042 36),Z7145,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u1 Z405 1),Z5187,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1305,Z5918,Z1305,Z1305⟩,(R u12 Z2246 12),Z3589⟩,⟨⟨(R Z703 u94 94),(R Z5332 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1611 28),Z6276,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u80 Z2495 80),Z3876⟩,⟨⟨(R Z938 u27 27),(R Z5573 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1879,Z6676,Z1879,Z1879⟩,Z2848,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4642 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 (R u28 Z990 28) 52),Z5621,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6757,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z302 7),(R Z5044 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),Z5798,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z7799,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3323⟩,⟨⟨(R Z487 u76 76),(R Z5239 u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z6030,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,Z2280,Z3716⟩,⟨⟨(R u80 Z798 80),(R Z5376 u114 114),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1712,Z6432,Z1712,Z1712⟩,(R u52 (R u36 Z2672 36) 52),Z4150⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4704 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,(R Z5644 u115 115),Z1049,Z1049⟩,⟨Z1973,Z6878,Z1973,Z1973⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z328 71),Z5070,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1219,(R (R Z5826 u109 109) u114 114),Z1219,Z1219⟩,Z2183,Z3425⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5277 u109 109),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1487,Z6116,Z1487,Z1487⟩,(R u126 Z2391 126),Z3780⟩,⟨⟨(R u65 Z840 65),(R Z5398 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z6508,Z1791,Z1791⟩,Z2738,(R Z4222 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4947 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R (R Z5738 u114 114) u115 115),Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z6911,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z364 71),(R Z5168 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),(R (R Z5854 u114 114) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2234,Z3527⟩,⟨⟨(R Z649 u109 109),(R (R Z5298 u114 114) u115 115),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u63 Z1557 63),Z6212,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R Z2451 u109 109) u127 127),Z3833⟩,⟨⟨Z892,Z5517,Z892,Z892⟩,⟨(R u36 Z1829 36),Z6616,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u126 Z2812 126),(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5014,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5768 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2059,Z7167,Z2059,Z2059⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z422 65),Z5195,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5956,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u36 Z2250 36),Z3619⟩,⟨⟨(R u7 Z720 7),Z5337,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6352,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u57 Z2512 57),Z3880⟩,⟨⟨(R u91 Z945 91),(R Z5578 u115 115),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1894,Z6692,Z1894,Z1894⟩,(R (R Z2873 u115 115) u127 127),(R Z4560 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4590 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R Z5600 u109 109),Z973,Z973⟩,⟨Z1909,Z6723,Z1909,Z1909⟩,(R u52 Z2884 52)⟩,⟨⟨Z269,Z5027,Z269,Z269⟩,⟨(R u7 Z1143 7),(R Z5777 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2076,Z7275,Z2076,Z2076⟩,(R u63 Z3229 63)⟩,⟨⟨Z440,Z5204,Z440,Z440⟩,⟨(R (R u91 Z1388 91) u92 92),Z5980,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,(R u12 Z2255 12),Z3668⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5346 u114 114),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1678 1),Z6376,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u52 Z2563 52),Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4658,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1017 u92 92),(R Z5628 u109 109),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1952,Z6856,Z1952,Z1952⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z314 7),Z5051,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1197,(R Z5805 u114 114),Z1197,Z1197⟩,⟨Z2145,Z7812,Z2145,Z2145⟩,Z3372⟩,⟨⟨(R Z492 u76 76),Z5245,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R Z1416 u27 27) 28),Z6052,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,(R (R Z2294 u76 76) u100 100),Z3738⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5384 u114 114),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1729,Z6460,Z1729,Z1729⟩,(R u52 (R u36 Z2678 36) 52),(R Z4171 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4931 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,Z5715,Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z6889,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u71 Z333 71),Z5084,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1225,(R Z5833 u109 109),Z1225,Z1225⟩,Z2198,Z3458⟩,⟨⟨Z606,Z5282,Z606,Z606⟩,⟨(R u62 Z1504 62),Z6144,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u63 Z2404 63),Z3803⟩,⟨⟨(R u65 Z851 65),(R Z5404 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u115 115),Z6532,(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z2757,Z4240⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4969,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1103,Z5750,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z7048,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5178 u114 114) u115 115),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1279 121),(R Z5864 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2239,Z3546⟩,⟨⟨Z660,(R Z5304 u115 115),Z660,Z660⟩,⟨(R u91 Z1584 91),Z6244,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3854⟩,⟨⟨Z907,Z5549,Z907,Z907⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6640,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,Z2826,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z978 28),Z5608,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1922 u109 109),Z6740,(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z2914⟩,⟨⟨Z290,(R Z5033 u109 109),Z290,Z290⟩,⟨(R u7 Z1149 7),Z5786,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u100 100),Z7316,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z459,Z5226,Z459,Z459⟩,⟨(R (R u91 Z1392 91) u92 92),Z6000,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,(R u36 Z2259 36),Z3689⟩,⟨⟨(R u71 Z745 71),Z5366,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z6400,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 Z2620 52),(R Z4104 u115 115)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z5633 u115 115),Z1023,Z1023⟩,⟨Z1959,Z6860,Z1959,Z1959⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z320 71),Z5060,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1205,Z5814,Z1205,Z1205⟩,⟨(R Z2162 u46 46),Z7843,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3384⟩,⟨⟨(R u91 Z538 91),Z5266,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1455,Z6076,Z1455,Z1455⟩,(R (R Z2316 u46 46) u61 61),Z3758⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5390 u109 109),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6476,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u52 (R u36 Z2683 36) 52),Z4175⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4938,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1074,(R (R Z5727 u109 109) u115 115),Z1074,Z1074⟩,⟨(R u7 Z1990 7),Z6894,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z338 7),(R Z5119 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1232,(R Z5840 u114 114),Z1232,Z1232⟩,Z2220,Z3501⟩,⟨⟨Z621,(R Z5288 u109 109),Z621,Z621⟩,⟨(R u62 Z1513 62),Z6172,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u63 Z2415 63),Z3809⟩,⟨⟨Z864,(R Z5409 u115 115),Z864,Z864⟩,⟨(R u36 Z1822 36),Z6584,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2767,Z4274⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4973 u114 114),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1121,Z5757,Z1121,Z1121⟩,⟨Z2024,Z7094,Z2024,Z2024⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u1 Z395 1),(R Z5183 u115 115),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u28 Z1299 28),Z5890,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2243,Z3566⟩,⟨⟨(R u80 Z689 80),Z5310,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1603 u127 127),Z6264,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u80 Z2487 80),Z3873⟩,⟨⟨(R Z914 u114 114),(R Z5563 u109 109),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6660,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u63 Z2836 63),(R Z4448 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4633 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z984 28),Z5615,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1928,Z6745,Z1928,Z1928⟩,(R Z2928 u128 128)⟩,⟨⟨Z296,Z5039,Z296,Z296⟩,⟨(R u71 Z1165 71),(R Z5793 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z7557,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨Z484,Z5233,Z484,Z484⟩,⟨(R u28 Z1407 28),Z6016,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2269,Z3710⟩,⟨⟨(R u80 Z787 80),Z5371,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1703 65),Z6420,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 Z2668 52),Z4124⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4688 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R Z5639 u114 114),Z1044,Z1044⟩,⟨Z1969,Z6869,Z1969,Z1969⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z325 71),(R Z5067 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1212,(R (R (R Z5823 u109 109) u114 114) u115 115),Z1212,Z1212⟩,Z2175,Z3390⟩,⟨⟨(R u12 Z550 12),Z5273,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1470 u61 61),Z6100,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u126 Z2386 126),Z3775⟩,⟨⟨(R u1 Z823 1),(R Z5394 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6500,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u52 Z2688 52),Z4182⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4944 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1078,(R Z5733 u115 115),Z1078,Z1078⟩,⟨(R u7 Z1996 7),Z6898,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z361 71),Z5125,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1256 u27 27),Z5848,(R Z1256 u27 27),(R Z1256 u27 27)⟩,Z2226,Z3519⟩,⟨⟨Z631,(R Z5293 u115 115),Z631,Z631⟩,⟨(R u62 Z1519 62),Z6192,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2434,Z3824⟩,⟨⟨Z884,Z5415,Z884,Z884⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6604,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R u126 Z2800 126),Z4298⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4988,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5764 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2047 36),Z7147,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u62 Z3190 62)⟩,⟨⟨(R u65 Z415 65),Z5188,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1313,Z5926,Z1313,Z1313⟩,(R u36 Z2247 36),Z3595⟩,⟨⟨Z705,Z5333,Z705,Z705⟩,⟨(R u28 Z1617 28),Z6280,(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R u80 Z2498 80),Z3877⟩,⟨⟨Z940,(R Z5574 u114 114),Z940,Z940⟩,⟨Z1885,Z6680,Z1885,Z1885⟩,Z2854,(R Z4524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4644 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z997,Z5623,Z997,Z997⟩,⟨(R (R Z1948 u46 46) u54 54),Z6759,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z304 7),(R Z5045 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5800,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z7800,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨(R Z488 u76 76),Z5240,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z6032,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,(R (R Z2290 u76 76) u100 100),Z3722⟩,⟨⟨(R u80 Z799 80),(R Z5377 u115 115),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1720,Z6436,Z1720,Z1720⟩,(R u52 (R u36 Z2674 36) 52),(R Z4158 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1051,(R Z5645 u115 115),Z1051,Z1051⟩,⟨Z1974,Z6884,Z1974,Z1974⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z329 71),Z5071,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1221,(R (R Z5828 u109 109) u115 115),Z1221,Z1221⟩,Z2185,Z3428⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5278,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R Z1495 u94 94),Z6120,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u126 Z2393 126),Z3782⟩,⟨⟨(R u65 Z843 65),Z5399,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u100 100),Z6512,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2740 u54 54) u61 61),(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4948,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1093,(R Z5739 u114 114),Z1093,Z1093⟩,⟨(R u71 Z2012 71),Z6912,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5169 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1271 121),(R (R Z5855 u114 114) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2235,Z3528⟩,⟨⟨(R Z651 u109 109),(R Z5299 u114 114),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u63 Z1569 63),Z6216,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R Z2452 u127 127),Z3835⟩,⟨⟨Z895,Z5519,Z895,Z895⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6620,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R u126 Z2813 126),(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5015 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5770,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2064,Z7211,Z2064,Z2064⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z424 65),(R Z5200 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1339 u94 94),Z5960,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u36 (R u12 Z2251 12) 36),Z3620⟩,⟨⟨(R u7 Z722 7),Z5338,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z6356,Z1659,Z1659⟩,(R u57 Z2518 57),Z3881⟩,⟨⟨(R u91 Z948 91),(R Z5579 u115 115),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1895,Z6700,Z1895,Z1895⟩,(R Z2875 u127 127),Z4564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4603 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z975 28),Z5601,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1919 u109 109),Z6725,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u52 Z2885 52)⟩,⟨⟨Z270,(R Z5029 u109 109),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5781 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2077 u100 100),Z7278,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u63 Z3230 63)⟩,⟨⟨(R u12 Z452 12),Z5206,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R u91 Z1389 91) u92 92),Z5984,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,(R u36 Z2256 36),Z3670⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5347 u115 115),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1689 65),Z6380,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 Z2576 52),Z4058⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4660,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5629 u109 109),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1954,Z6857,Z1954,Z1954⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z317 7),Z5052,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1198,(R Z5809 u115 115),Z1198,Z1198⟩,⟨(R Z2157 u46 46),Z7823,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3373⟩,⟨⟨Z493,(R Z5260 u109 109),Z493,Z493⟩,⟨Z1447,Z6056,Z1447,Z1447⟩,Z2306,Z3739⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5386,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1732,Z6464,Z1732,Z1732⟩,(R u52 (R u36 Z2680 36) 52),(R Z4172 u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4932 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1071,Z5723,Z1071,Z1071⟩,⟨(R u7 Z1984 7),Z6890,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2965⟩,⟨⟨Z334,(R Z5110 u115 115),Z334,Z334⟩,⟨Z1226,(R Z5835 u109 109),Z1226,Z1226⟩,Z2207,Z3488⟩,⟨⟨Z609,Z5283,Z609,Z609⟩,⟨(R u62 Z1507 62),Z6148,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u63 Z2407 63),Z3805⟩,⟨⟨(R u65 Z853 65),(R Z5405 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1819 36),Z6572,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2758,Z4244⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4970,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1105,Z5754,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z7049,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3071⟩,⟨⟨(R u71 Z370 71),(R Z5179 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,(R Z5866 u115 115),Z1288,Z1288⟩,Z2240,Z3550⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z5305 u115 115),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u91 Z1585 91),Z6248,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3861⟩,⟨⟨Z911,Z5557,Z911,Z911⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6644,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R u63 Z2827 63),Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4624 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z5611 u114 114),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R Z1923 u109 109),Z6741,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z2920⟩,⟨⟨Z293,(R Z5034 u109 109),Z293,Z293⟩,⟨(R u71 Z1158 71),(R (R Z5790 u109 109) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u100 100),Z7539,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z472,(R Z5227 u109 109),Z472,Z472⟩,⟨(R u91 Z1393 91),Z6004,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u36 (R u12 Z2260 12) 36),Z3696⟩,⟨⟨(R u71 Z748 71),(R Z5367 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z6404,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 Z2623 52),Z4112⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4676 u114 114) u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,Z5634,Z1032,Z1032⟩,⟨Z1961,Z6864,Z1961,Z1961⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z321 71),Z5064,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1206,(R (R Z5817 u109 109) u114 114),Z1206,Z1206⟩,⟨Z2164,Z7847,Z2164,Z2164⟩,Z3385⟩,⟨⟨(R Z541 u76 76),Z5268,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1461,Z6080,Z1461,Z1461⟩,(R (R Z2318 u46 46) u61 61),Z3759⟩,⟨⟨Z811,(R (R Z5391 u109 109) u114 114),Z811,Z811⟩,⟨(R Z1760 u100 100),Z6480,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u52 Z2684 52),Z4176⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4939,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,(R Z5728 u109 109),Z1075,Z1075⟩,⟨(R u7 Z1992 7),Z6895,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z340 7),Z5120,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z5841 u114 114),Z1235,Z1235⟩,Z2222,Z3505⟩,⟨⟨Z623,(R Z5289 u109 109),Z623,Z623⟩,⟨(R u62 Z1515 62),Z6180,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u63 Z2417 63),Z3818⟩,⟨⟨Z873,(R Z5410 u115 115),Z873,Z873⟩,⟨(R u36 Z1823 36),Z6588,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2769,Z4278⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4975,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),Z5758,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z7127,Z2030,Z2030⟩,(R (R (R Z3123 u92 92) u116 116) u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z5184 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1300 28),Z5898,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u36 Z2244 36),Z3570⟩,⟨⟨(R u80 Z691 80),Z5327,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1606,Z6268,Z1606,Z1606⟩,(R u80 Z2489 80),Z3874⟩,⟨⟨(R Z915 u114 114),(R Z5564 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1871,Z6664,Z1871,Z1871⟩,(R u63 Z2839 63),(R Z4450 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4636 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z987 28),(R Z5617 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1931,Z6747,Z1931,Z1931⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z297,Z5040,Z297,Z297⟩,⟨(R u71 Z1167 71),(R Z5794 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z7727,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3320⟩,⟨⟨Z485,Z5236,Z485,Z485⟩,⟨(R u28 (R u12 Z1408 12) 28),Z6020,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,Z2271,Z3712⟩,⟨⟨(R u80 Z788 80),(R Z5374 u109 109),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1704 65),Z6424,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 (R u36 Z2669 36) 52),Z4126⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4693 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5641 u114 114),Z1046,Z1046⟩,⟨Z1971,Z6874,Z1971,Z1971⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z326 71),(R Z5068 u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1213,(R (R Z5824 u109 109) u114 114),Z1213,Z1213⟩,Z2177,Z3422⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5274,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R Z1471 u61 61),Z6104,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u126 Z2388 126),Z3776⟩,⟨⟨(R u1 Z828 1),(R Z5395 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,Z6502,Z1765,Z1765⟩,Z2719,Z4201⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4945,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z5734,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6900,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5153,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5850,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2230,Z3521⟩,⟨⟨Z646,Z5294,Z646,Z646⟩,⟨(R u62 Z1520 62),Z6200,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2448 u109 109) u127 127),Z3829⟩,⟨⟨Z885,Z5511,Z885,Z885⟩,⟨(R u36 Z1827 36),Z6608,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u126 Z2806 126),Z4304⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4989,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5765 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2054,Z7149,Z2054,Z2054⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z418 65),Z5190,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5942,Z1322,Z1322⟩,Z2248,Z3596⟩,⟨⟨(R u7 Z716 7),(R Z5334 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6284,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R Z2501 u128 128),Z3878⟩,⟨⟨(R Z942 u27 27),(R Z5575 u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1888,Z6688,Z1888,Z1888⟩,Z2855,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4650 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R Z5625 u109 109),Z999,Z999⟩,⟨(R (R Z1949 u46 46) u54 54),Z6760,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z305 7),(R Z5047 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R (R Z5802 u114 114) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z7808,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3331⟩,⟨⟨(R Z489 u76 76),(R Z5241 u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1412 28),Z6036,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R Z2291 u76 76),Z3733⟩,⟨⟨(R u80 Z800 80),Z5378,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1723 36),Z6440,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u52 Z2675 52),(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4904,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,Z5647,Z1054,Z1054⟩,⟨Z1975,Z6885,Z1975,Z1975⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z330 71),(R Z5080 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R (R Z5829 u109 109) u115 115),Z1222,Z1222⟩,Z2187,Z3443⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5279 u114 114),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R Z1496 u94 94),Z6124,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u126 Z2394 126),Z3783⟩,⟨⟨(R u65 Z845 65),Z5400,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6516,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R (R Z2741 u54 54) u61 61),(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4949,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R Z1098 u54 54),(R Z5741 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2013 71),Z6925,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z366 71),(R Z5170 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5858 u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2236,Z3531⟩,⟨⟨Z652,(R Z5300 u114 114),Z652,Z652⟩,⟨(R u91 Z1580 91),Z6224,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2453 u109 109) u127 127),Z3837⟩,⟨⟨Z901,(R Z5545 u114 114),Z901,Z901⟩,⟨(R u36 Z1831 36),Z6628,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u126 Z2818 126),Z4405⟩⟩,⟨⟨⟨Z247,Z5017,Z247,Z247⟩,⟨(R u7 Z1137 7),Z5772,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2070,Z7266,Z2070,Z2070⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z427 65),Z5201,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5964,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u12 Z2252 12),Z3645⟩,⟨⟨(R u7 Z723 7),Z5341,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z6360,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2550 121),Z3882⟩,⟨⟨(R Z966 u115 115),Z5581,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1897,Z6706,Z1897,Z1897⟩,(R (R Z2876 u115 115) u127 127),(R Z4568 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26337 ok26337)
