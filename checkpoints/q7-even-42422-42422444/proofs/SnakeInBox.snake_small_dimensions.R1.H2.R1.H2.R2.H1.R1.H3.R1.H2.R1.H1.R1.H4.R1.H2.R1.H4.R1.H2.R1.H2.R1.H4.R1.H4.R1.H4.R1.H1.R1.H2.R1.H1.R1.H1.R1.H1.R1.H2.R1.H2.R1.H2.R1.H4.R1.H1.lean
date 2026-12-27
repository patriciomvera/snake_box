import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s41516 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 8191237162221244547104) (lf 57349)) (node (lf 89464347790445215167578120) (lf 9150593959243499175976) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 58829979623499) (lf 9150593972437638709312) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726061) (lf 1130525565012131902) (lf 15906726061) (lf 15906726061))) (node (node (lf 94568470126724) (lf 1053954470104891403) (lf 8781650096957661364312) (lf 94568470126724)) (node (lf 4228243499) (lf 8634040091381441675308) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 8855491115348650704982) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 6051252706886319079432) (lf 2040053) (lf 2040053))) (node (node (lf 2214764553) (lf 7527109337371195686940) (lf 2214764553) (lf 2214764553)) (node (lf 8120623145) (lf 8265105214304626065460) (lf 8120623145) (lf 8120623145)) (node (lf 6510288981) (lf 1130493675819008012) (lf 6510288981) (lf 6510288981)) (node (lf 3277079) (lf 5682263784414951669772) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 7896017203845363302440) (lf 1335331) (lf 1335331)) (node (lf 106115624206496) (lf 8634085132875273601078) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778806339) (lf 1130517866014703642) (lf 6778806339) (lf 6778806339)) (node (lf 3391821) (lf 7674755343157132083220) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597603) (lf 918820090991050759) (lf 7231979452087373643814) (lf 1597603)) (node (lf 58827026571307) (lf 8633886968994110799916) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388872717) (lf 8855401037858544992332) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 999910175803162698) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 6641584557038233780252) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 9150638997438796218412) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308436063486509076) (lf 8855491120846208843872) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2039929) (lf 8560027915313891016712) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 9150449837458353291292) (lf 12550643867) (lf 12550643867)) (node (lf 34638576115755) (lf 1116991671688265780) (lf 34638576115755) (lf 34638576115755)) (node (lf 136354476007638) (lf 1130534357749841932) (lf 136354476007638) (lf 136354476007638)) (node (lf 3211559) (lf 7453160222693544607756) (lf 3211559) (lf 3211559))) (node (node (lf 55528357437477) (lf 8855256902879259574312) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161600707) (lf 8855301948771138011194) (lf 14161600707) (lf 14161600707)) (node (lf 16577847529) (lf 1130525562998865952) (lf 16577847529) (lf 16577847529)) (node (lf 3440987) (lf 8560009908611962896406) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 1008900880973791243) (lf 7969930285327948841008) (lf 11074117765)) (node (lf 26941055131685) (lf 7896044227642150830124) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 8265105231896812109908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 6493884492663606050824) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3557007381) (lf 7527046286976412385308) (lf 3557007381) (lf 3557007381)) (node (lf 33538661834789) (lf 7896044232040197341236) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232641372183) (lf 138003608412254) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 7305703361494888349704) (lf 2007261) (lf 2007261))) (node (node (lf 86322065875085) (lf 85768618590236) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124061) (lf 864791190053584950) (lf 4094124061) (lf 4094124061)) (node (lf 1008927826794610844) (lf 1103503964429336596) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178801) (lf 5903633724897170210836) (lf 3178801) (lf 3178801))) (node (node (lf 810740302977712260) (lf 8633941009990616088616) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 116561924366468) (lf 8855491099955487916090) (lf 116561924366468) (lf 116561924366468)) (node (lf 1908841) (lf 1130507971215212582) (lf 1908841) (lf 1908841)) (node (lf 3539301) (lf 7969849206241004863510) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11275411588) (lf 1053941275965161483) (lf 8560181070686570725444) (lf 11275411588)) (node (lf 95119232770189) (lf 7822338316140471222316) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965263) (lf 1117009263874310228) (lf 7583965263) (lf 7583965263)) (node (lf 2023669) (lf 8559955857719852957704) (lf 2023669) (lf 2023669))) (node (node (lf 954862087519248516) (lf 8264952078723155656732) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638307680279) (lf 7822338320538517733428) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076770979996205891734) (lf 1130511267736879112) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 8191246156226359771144) (lf 3293443) (lf 3293443))) (node (node (lf 1564823) (lf 6862963506918730334248) (lf 1564823) (lf 1564823)) (node (lf 12953575611) (lf 954863183272247350) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457315872) (lf 1130514567211335702) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309887) (lf 8781370836397368541204) (lf 3309887) (lf 3309887))) (node (node (lf 22542605918217) (lf 8855392010868080934952) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973352517) (lf 8855392024062220468288) (lf 5973352517) (lf 5973352517)) (node (lf 1925227) (lf 1130531061228175402) (lf 1925227) (lf 1925227)) (node (lf 3539313) (lf 8191075029336124031002) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 548871) (lf 3539325) (lf 8560226086891635212320) (lf 548871)) (node (lf 97318121824393) (lf 8855491090059883266088) (lf 97318121824393) (lf 97318121824393)) (node (lf 99740291179273090748661770) (lf 8855491103254022799424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080994218401956012) (lf 1130514570298343492) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 918828892453707908) (lf 117654455762955) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449600047) (lf 94564711612460) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1053965465221333082) (lf 14295916739) (lf 14295916739)) (node (lf 991351) (lf 7231844327605877866504) (lf 991351) (lf 991351))) (node (node (lf 270345) (lf 837755299309240348) (lf 270345) (lf 270345)) (node (lf 8120705077) (lf 9150548929844295155764) (lf 8120705077) (lf 8120705077)) (node (lf 8120967257) (lf 1103486371706159116) (lf 8120967257) (lf 8120967257)) (node (lf 3293467) (lf 6272559594774731063308) (lf 3293467) (lf 3293467))) (node (node (lf 3422904355) (lf 8633886966795087544360) (lf 3422904355) (lf 3422904355)) (node (lf 12953452704) (lf 1080963973644058678) (lf 12953452704) (lf 12953452704)) (node (lf 1859747) (lf 1130493677161185312) (lf 1859747) (lf 1859747)) (node (lf 3178833) (lf 8560289130689348747284) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 774711497837576199) (lf 8781505954281794551846) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 7084369473998944649260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920055308) (lf 1053954470105006156) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129454063665) (lf 1130522267685158992) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 7527028272577902870556) (lf 1204243) (lf 1204243)) (node (lf 131954281685164) (lf 7527091336166825705524) (lf 131954281685164) (lf 131954281685164)) (node (lf 117112149942421) (lf 1117021358502264932) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521933528) (lf 7305658325498614562824) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 18143888236565) (lf 8855355975473992138780) (lf 18143888236565) (lf 18143888236565)) (node (lf 11584834534455804051498) (lf 7084387493895012302902) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 50033349713947) (lf 1130491477332590612) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424553) (lf 7305604284502109274124) (lf 3424553) (lf 3424553))) (node (node (lf 55528357404677) (lf 7896044225443127574568) (lf 55528357404677) (lf 55528357404677)) (node (lf 8338874188302428700867) (lf 9150503897146556252218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15637995687) (lf 1130496975964553252) (lf 15637995687) (lf 15637995687)) (node (lf 3318163) (lf 8560027923010472411158) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 1116987273641295883) (lf 7674728344649111994430) (lf 13221798021)) (node (lf 24741897609229) (lf 8633913990591875072044) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 9150548947436481200212) (lf 5436465227) (lf 5436465227)) (node (lf 1085498367919390896) (lf 7674476113383164837896) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 99516339626131) (lf 8264916049926136627228) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538661720085) (lf 8633913994989921583156) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 1103463281693196296) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986864191) (lf 7305766411889671651336) (lf 7986864191) (lf 7986864191))) (node (node (lf 121506572181645) (lf 1008892085149630492) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 8855301946572114755638) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1130534358286712852) (lf 6510338135) (lf 6510338135)) (node (lf 3309875) (lf 7969669061156398088212) (lf 3309875) (lf 3309875))) (node (node (lf 88858040197222780681601030) (lf 7896125290236420390952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430036163) (lf 7896125303430559924288) (lf 14430036163) (lf 14430036163)) (node (lf 8121032805) (lf 1130517866820010022) (lf 8121032805) (lf 8121032805)) (node (lf 3457387) (lf 7453367393773962166294) (lf 3457387) (lf 3457387)))) (node (node (node (lf 106507) (lf 1116992771199516679) (lf 8191327254005001420868) (lf 106507)) (node (lf 130304007577741) (lf 918828888695078956) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 1008923970718351446) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056439) (lf 6124994647185017716744) (lf 2056439) (lf 2056439))) (node (node (lf 10256777044238822162438) (lf 9150395794262824747036) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135252682399910) (lf 918833286741590068) (lf 135252682399910) (lf 135252682399910)) (node (lf 53332287348821) (lf 1130517864806744072) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 7969903241739952013320) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 7895981175048344272936) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 963870381855916086) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 1130525562327777302) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522881) (lf 7231862348601457147924) (lf 3522881) (lf 3522881))) (node (node (lf 57727649128487) (lf 963862685945610280) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973254153) (lf 963875880085143616) (lf 5973254153) (lf 5973254153)) (node (lf 1630363545429098570) (lf 1130514568956166192) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506547) (lf 8560027928508030550048) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548883) (lf 3441023) (lf 7231916400593078714404) (lf 548883)) (node (lf 128104984289445) (lf 6862999537914772619308) (lf 128104984289445) (lf 128104984289445)) (node (lf 13691871426) (lf 8265096220299510841420) (lf 13691871426) (lf 13691871426)) (node (lf 62129856929839) (lf 1130534361507938372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647215) (lf 123152013983755) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 1008900881242652716) (lf 62126769446957) (lf 62126769446957)) (node (lf 963886882651390098) (lf 131948912345178) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 974903) (lf 8191075019440519381000) (lf 974903) (lf 974903))) (node (node (lf 32437539397651) (lf 7527136358968959959068) (lf 32437539397651) (lf 32437539397651)) (node (lf 532521) (lf 1080962874132348980) (lf 532521) (lf 532521)) (node (lf 123709622509781) (lf 1130512367516958732) (lf 123709622509781) (lf 123709622509781)) (node (lf 3440925) (lf 7305577262904345001996) (lf 3440925) (lf 3440925))) (node (node (lf 15235063971) (lf 7084369471799921393704) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 9150666024534118629430) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 1130507970812559392) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 6272613643467817746454) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483200005) (lf 810742494416699399) (lf 7969885243834116915238) (lf 2483200005)) (node (lf 129205167038635) (lf 819749696221659180) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793849541) (lf 8634085144969901506636) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657386792259289136) (lf 1103503968992739416) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 3422773267) (lf 756690506016423964) (lf 3422773267) (lf 3422773267)) (node (lf 3959857203) (lf 8264961099116549947444) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 137998105485324) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905574121688) (lf 8781397851398063046664) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 33537051025429) (lf 954848889621086236) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911211163) (lf 837769592289312822) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 1130500273425743892) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 8191075021639542636556) (lf 3244331) (lf 3244331))) (node (node (lf 99517413499043) (lf 8855274917277769089064) (lf 99517413499043) (lf 99517413499043)) (node (lf 6778691653) (lf 1008908577555562554) (lf 6778691653) (lf 6778691653)) (node (lf 16040648871) (lf 1130512369127571492) (lf 16040648871) (lf 16040648871)) (node (lf 3473761) (lf 7969741119849947774998) (lf 3473761) (lf 3473761)))) (node (node (node (lf 581639) (lf 864790088797028363) (lf 7969903271426765963326) (lf 581639)) (node (lf 11068316686594672508964) (lf 7822284272944942678060) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5302214727) (lf 1080980466318393428) (lf 5302214727) (lf 5302214727)) (node (lf 958547) (lf 5903624711100845686792) (lf 958547) (lf 958547))) (node (node (lf 117108525670533) (lf 9150359765465805717532) (lf 117108525670533) (lf 117108525670533)) (node (lf 134152566636692) (lf 7822284277342989189172) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804250415303) (lf 1130488177992351752) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640652350) (lf 7453367386077380771848) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 990879889489035404) (lf 1053928081826021404) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564735) (lf 918834385582129206) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1130493676490096662) (lf 15101321431) (lf 15101321431)) (node (lf 3473717) (lf 6493974571253223391252) (lf 3473717) (lf 3473717))) (node (node (lf 10846928735012479320070) (lf 8633995053186144632872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047012421) (lf 8633995066380284166208) (lf 7047012421) (lf 7047012421)) (node (lf 66528037642281) (lf 1130534359494672422) (lf 66528037642281) (lf 66528037642281)) (node (lf 3285391) (lf 7969885235038023893014) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155085) (lf 1053944574500093959) (lf 8560226107782356140102) (lf 1155085)) (node (lf 1062946280693907596) (lf 954857685043019820) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353741) (lf 1117010363385856086) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056403) (lf 7231799291609604079624) (lf 2056403) (lf 2056403))) (node (node (lf 2214780949) (lf 7822239228152575868956) (lf 2214780949) (lf 2214780949)) (node (lf 4362526773) (lf 7896161325630509187124) (lf 4362526773) (lf 4362526773)) (node (lf 6510288983) (lf 1130531058946473992) (lf 6510288983) (lf 6510288983)) (node (lf 3293453) (lf 8560226073697495678984) (lf 3293453) (lf 3293453))) (node (node (lf 6509830161) (lf 8633850937998068514856) (lf 6509830161) (lf 6509830161)) (node (lf 4362592305) (lf 8855401025763917086774) (lf 4362592305) (lf 4362592305)) (node (lf 123709890896033) (lf 1130493676758532122) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293511) (lf 7453250299084138692628) (lf 3293511) (lf 3293511))) (node (node (lf 3288670245) (lf 1008898681950912552) (lf 3288670245) (lf 3288670245)) (node (lf 7047094281) (lf 1008911876090445888) (lf 7047094281) (lf 7047094281)) (node (lf 131407546245291) (lf 1130531061630828592) (lf 131407546245291) (lf 131407546245291)) (node (lf 3424633) (lf 7231979448788838760480) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 774704900767711239) (lf 8560262117887677497380) (lf 1335429)) (node (lf 1044931881915957412) (lf 7896017206044386557996) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1679437) (lf 963882476483821644) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 1130531063107223622) (lf 7449960495) (lf 7449960495))) (node (node (lf 3288473613) (lf 136347495727115) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 1053936877919043628) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308436063486623812) (lf 1117024657037197402) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130743) (lf 6493992579054663139336) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404368996933625331722) (lf 8265006121918684200988) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1531963) (lf 8855446060660679245876) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570708) (lf 1103503963892465676) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211553) (lf 8191020978444014092300) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 819747497198403624) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 864793389076840506) (lf 13624713411) (lf 13624713411)) (node (lf 13134604255219358924836) (lf 1103496268653133856) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3424599) (lf 7305631311597431685142) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 864785690750451723) (lf 7969849217236121141290) (lf 10000343173)) (node (lf 128655344107691) (lf 8855256905078282829868) (lf 128655344107691) (lf 128655344107691)) (node (lf 114912724033677) (lf 8855491109851092566092) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074417) (lf 1130534363923857512) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161207443) (lf 6641602571436743295004) (lf 14161207443) (lf 14161207443)) (node (lf 92484965266054652776169490) (lf 9150404814656219037748) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9003002017000365523092) (lf 137999716098084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25502318652) (lf 7674611221371986198536) (lf 25502318652) (lf 25502318652))) (node (node (lf 10478020865789331144716) (lf 963856088204754972) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 137451504222362) (lf 9150422830154240180278) (lf 137451504222362) (lf 137451504222362)) (node (lf 15101304989) (lf 1130511268542185492) (lf 15101304989) (lf 15101304989)) (node (lf 3440941) (lf 7453340366678639755276) (lf 3440941) (lf 3440941))) (node (node (lf 99517413499013) (lf 7896071247040891846696) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561924366530) (lf 8634085135074296856634) (lf 116561924366530) (lf 116561924366530)) (node (lf 1071984269831225510) (lf 1130531060825522212) (lf 1071984269831225510) (lf 1071984269831225510)) (node (lf 3391845) (lf 7674638250666331865110) (lf 3391845) (lf 3391845)))) (node (node (node (lf 139273) (lf 1008905279020367883) (lf 8560262132181328658494) (lf 139273)) (node (lf 11068316686594672459788) (lf 864785693166534700) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7449731143) (lf 8855446078252865290324) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 7453151213295266594824) (lf 811091) (lf 811091))) (node (node (lf 954848892909928580) (lf 7527082315773431414812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228309031) (lf 864790091213045812) (lf 4228309031) (lf 4228309031)) (node (lf 122609976533143) (lf 1130494775062216712) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 8560172030501967134728) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 9150638988642703196188) (lf 1826977) (lf 1826977)) (node (lf 4228341815) (lf 8855355989767643299894) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 1130500273559961622) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 7674566191972782178324) (lf 3522875) (lf 3522875))) (node (node (lf 100066833784994) (lf 954855486019764264) (lf 100066833784994) (lf 100066833784994)) (node (lf 5436399625) (lf 954868680159297600) (lf 5436399625) (lf 5436399625)) (node (lf 16175145129) (lf 1130512369530224682) (lf 16175145129) (lf 16175145129)) (node (lf 3441009) (lf 8560226081394077073430) (lf 3441009) (lf 3441009)))) (node (node (node (lf 81000834017446539126980612) (lf 1053947873035026439) (lf 8191327260602071187536) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 8855392013067104190508) (lf 3288719399) (lf 3288719399)) (node (lf 131956429430988) (lf 9150593984532266614870) (lf 131956429430988) (lf 131956429430988)) (node (lf 991349) (lf 7969669054559328321544) (lf 991349) (lf 991349))) (node (node (lf 270359) (lf 8633895967397272535068) (lf 270359) (lf 270359)) (node (lf 4362526761) (lf 8634031088580233429044) (lf 4362526761) (lf 4362526761)) (node (lf 729175) (lf 1130485979237498892) (lf 729175) (lf 729175)) (node (lf 3260687) (lf 8781623031379431981064) (lf 3260687) (lf 3260687))) (node (node (lf 15100813469) (lf 6862999535715749363752) (lf 15100813469) (lf 15100813469)) (node (lf 4362575905) (lf 1053942375477100598) (lf 4362575905) (lf 4362575905)) (node (lf 1013431976714698912) (lf 1130507970409906202) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490121) (lf 7674728321559367811092) (lf 3490121) (lf 3490121))) (node (node (lf 3288670217) (lf 1116985074618417192) (lf 3288670217) (lf 3288670217)) (node (lf 12101532535098593296392) (lf 1116998268757950528) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 9224435015574619766954) (lf 1130514569895690302) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3187075) (lf 7305793446681575456800) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 8560172043696106668064) (lf 155653)) (node (lf 97318121824421) (lf 1053934678895788072) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829979639883) (lf 1053947873035321408) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177933) (lf 1130531062570352702) (lf 16175177933) (lf 16175177933))) (node (node (lf 112160656171140) (lf 1080976068271767563) (lf 8781695132953935151192) (lf 112160656171140)) (node (lf 7449468971) (lf 8855401020266358947884) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 9150639020528540401750) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 6125039683181291503624) (lf 2007253) (lf 2007253))) (node (node (lf 270357) (lf 7822257242551085383708) (lf 270357) (lf 270357)) (node (lf 991287) (lf 963869283015376948) (lf 991287) (lf 991287)) (node (lf 8120901717) (lf 1130494775330652172) (lf 8120901717) (lf 8120901717)) (node (lf 3293463) (lf 5903624713299868942348) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 810740297943646248) (lf 2617548835) (lf 2617548835)) (node (lf 12953567408) (lf 8855446061760190873654) (lf 12953567408) (lf 12953567408)) (node (lf 6778806307) (lf 1130525562596212762) (lf 6778806307) (lf 6778806307)) (node (lf 3440973) (lf 8560199058696801173524) (lf 3440973) (lf 3440973)))) (node (node (node (lf 106663500726404) (lf 918820090991050763) (lf 7453340380972290916390) (lf 106663500726404)) (node (lf 58827831877675) (lf 8855247897879028072492) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104516) (lf 9150548943038434689100) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856913489) (lf 1130525565817438282) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288604689) (lf 6715371533333206204444) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607913) (lf 9150666019036560490540) (lf 132504104607913) (lf 132504104607913)) (node (lf 121510599237843) (lf 9150639026026098540640) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121032793) (lf 6272640657369000624136) (lf 8121032793) (lf 8121032793))) (node (node (lf 102814874558611) (lf 8265060165114212745244) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576115739) (lf 8855491096656953032756) (lf 34638576115739) (lf 34638576115739)) (node (lf 136354476007636) (lf 1130485979774369812) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227943) (lf 7674521151578461880332) (lf 3227943) (lf 3227943))) (node (node (lf 55528894308389) (lf 9150404808059149271080) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235342531) (lf 9150449853951027707962) (lf 15235342531) (lf 15235342531)) (node (lf 16040927431) (lf 1130531060557086752) (lf 16040927431) (lf 16040927431)) (node (lf 3473755) (lf 8781370837496880168982) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 94564711235595) (lf 8560262124484747264048) (lf 13221601413)) (node (lf 33538393350187) (lf 837764094731173932) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854109071898132620) (lf 963886875201421396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789224625) (lf 7231754255613330292744) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5704491029) (lf 7822194192156302082076) (lf 5704491029) (lf 5704491029)) (node (lf 4094074917) (lf 837768492777685044) (lf 4094074917) (lf 4094074917)) (node (lf 103367511432038939215151174) (lf 1103458883646619656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941725) (lf 7674638242969750470664) (lf 1941725) (lf 1941725))) (node (node (lf 121506572230805) (lf 1053928081825939484) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362575925) (lf 8265006136212335362102) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1130525562193559572) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 6493929535256949604372) (lf 3211569) (lf 3211569))) (node (node (lf 810742502000967812) (lf 8855301938875533361192) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 9150639005135377612858) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1130511269750145062) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359083) (lf 8191210135125922136086) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11275411588) (lf 1080962874132037643) (lf 7969930296323065118788) (lf 11275411588)) (node (lf 130303739125925) (lf 7896125292435443646508) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192783) (lf 8855491114249139077204) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056437) (lf 8781316786604770230280) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 810733701544968220) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 7896125296833490157620) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 1130512367248523272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 8560181037701221892104) (lf 3318163) (lf 3318163))) (node (node (lf 1826967) (lf 7084324435803647606824) (lf 1826967) (lf 1826967)) (node (lf 12953575607) (lf 8634031089679745056822) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457250336) (lf 1103496267982045206) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3350935) (lf 6125057704176870785044) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241189) (lf 9150539916047970631720) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047094341) (lf 9150539929242110165056) (lf 7047094341) (lf 7047094341)) (node (lf 61030076801099) (lf 1130534359763107882) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359091) (lf 8560009910810986151962) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 8560262115688654241824) (lf 155659)) (node (lf 128104984289447) (lf 9150638995239772962856) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291233317385855918090) (lf 9150639008433912496192) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 1130517868833275972) (lf 1957999) (lf 1957999))) (node (node (lf 139271) (lf 128649974726663) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 1053936877918961708) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1080987063388209242) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7305631303900850290696) (lf 8121147479) (lf 8121147479))) (node (node (lf 729121) (lf 8633913981795782049820) (lf 729121) (lf 729121)) (node (lf 434217) (lf 1008905279020679220) (lf 434217) (lf 434217)) (node (lf 794713) (lf 1130507969470382092) (lf 794713) (lf 794713)) (node (lf 3326235) (lf 6493920523659648335884) (lf 3326235) (lf 3326235))) (node (node (lf 6644129827) (lf 8855247895680004816936) (lf 6644129827) (lf 6644129827)) (node (lf 1597507) (lf 1116992771199893558) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 1130494776672829472) (lf 15772442819) (lf 15772442819)) (node (lf 3375445) (lf 8781650059574266019860) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 774711497837576203) (lf 7305793449980110340134) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 7527091331768779194412) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082885) (lf 1080976068271882316) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662138960) (lf 1130525566220091472) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1543675923) (lf 7822176177757792567324) (lf 1543675923) (lf 1543675923)) (node (lf 131954281685160) (lf 7822239241346715402292) (lf 131954281685160) (lf 131954281685160)) (node (lf 121510599237829) (lf 1117024657037197412) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708437736) (lf 7453232278088559411208) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 18143888236557) (lf 9150503880653881835548) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584834534455804051482) (lf 7527109351664846848054) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1558297154224275530) (lf 1103472078591655956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522857) (lf 7453178237092054122508) (lf 3522857) (lf 3522857))) (node (node (lf 88255274378863047984037892) (lf 837761895707918376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 954865382295502906) (lf 1613893) (lf 1613893)) (node (lf 16040878279) (lf 1130500274499485732) (lf 16040878279) (lf 16040878279)) (node (lf 3375457) (lf 6272640665065582018582) (lf 3375457) (lf 3375457)))) (node (node (node (lf 73735) (lf 837768490630152199) (lf 7969876249829001691198) (lf 73735)) (node (lf 33538393350181) (lf 8855274919476792344620) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465223) (lf 1008922871206723668) (lf 5436465223) (lf 5436465223)) (node (lf 1085498367650955440) (lf 8559919828922833928200) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117108525670547) (lf 774704904525938716) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025196665124454420) (lf 8855274923874838855732) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 1130484879457419272) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986733119) (lf 7674701293364533772296) (lf 7986733119) (lf 7986733119))) (node (node (lf 990879889489084564) (lf 8634085118581622439964) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094074909) (lf 9150449851752004452406) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 1130488178931875862) (lf 6510338127) (lf 6510338127)) (node (lf 3375413) (lf 8559964871516177481748) (lf 3375413) (lf 3375413))) (node (node (lf 10846892702916925472774) (lf 918826689000734760) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14362927298) (lf 918839883140268096) (lf 14362927298) (lf 14362927298)) (node (lf 66527500738601) (lf 1103503965637296166) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506539) (lf 7674728322658879438870) (lf 3506539) (lf 3506539)))) (node (node (node (lf 221195) (lf 1116992771199516683) (lf 8560262135479863541828) (lf 221195)) (node (lf 130303739076749) (lf 8633995055385167888428) (lf 130303739076749) (lf 130303739076749)) (node (lf 7584096337) (lf 117654455795798) (lf 7584096337) (lf 7584096337)) (node (lf 2023651) (lf 6272568599774962565128) (lf 2023651) (lf 2023651))) (node (node (lf 118209782145171) (lf 6863008536317934354460) (lf 118209782145171) (lf 118209782145171)) (node (lf 135252682399894) (lf 8633995059783214399540) (lf 135252682399894) (lf 135252682399894)) (node (lf 5973401685) (lf 1130522262853320712) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 8560199052099731406856) (lf 3383707) (lf 3383707))) (node (node (lf 4362346525) (lf 774711500924616744) (lf 4362346525) (lf 4362346525)) (node (lf 4362592317) (lf 8265105215404137693238) (lf 4362592317) (lf 4362592317)) (node (lf 123710025179297) (lf 1130531059885998102) (lf 123710025179297) (lf 123710025179297)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567))) (node (node (lf 2751782921) (lf 8634040089182418419752) (lf 2751782921) (lf 2751782921)) (node (lf 7046995977) (lf 8634040102376557953088) (lf 7046995977) (lf 7046995977)) (node (lf 1630363545429098538) (lf 1130517867491098672) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3252619) (lf 7453250305681208459296) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 3473791) (lf 8560172045895129923620) (lf 548899)) (node (lf 128104447385737) (lf 7084360466799689891884) (lf 128104447385737) (lf 128104447385737)) (node (lf 15705145547) (lf 954875277900152908) (lf 15705145547) (lf 15705145547)) (node (lf 7584211023) (lf 1130514570432561222) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593105863934033926) (lf 1053965465221333003) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 62126769446953) (lf 8634085127377715462188) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 136347495727194) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 8560009900915381501960) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029725442067) (lf 7822284264148849655836) (lf 50029725442067) (lf 50029725442067)) (node (lf 8120705065) (lf 1116991671688183860) (lf 8120705065) (lf 8120705065)) (node (lf 136903762043093) (lf 1130514566540247052) (lf 136903762043093) (lf 136903762043093)) (node (lf 3490077) (lf 7453151215494289850380) (lf 3490077) (lf 3490077))) (node (node (lf 11476983971) (lf 7527091329569755938856) (lf 11476983971) (lf 11476983971)) (node (lf 5570650179) (lf 7527136375461634375738) (lf 5570650179) (lf 5570650179)) (node (lf 13134604255219359170628) (lf 1130511269347491872) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3490133) (lf 6493974572352735019030) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 810742494416699403) (lf 8560199068592405823526) (lf 4630683653)) (node (lf 129205167022243) (lf 8264961094718503436332) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793849485) (lf 9150593979034708475980) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192107241) (lf 1130531064717836382) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 8633832917002489233436) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 819754094939258932) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406084) (lf 137998776573974) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056427) (lf 6494019600652427411464) (lf 2056427) (lf 2056427))) (node (node (lf 18143888187405) (lf 8634031075386093895708) (lf 18143888187405) (lf 18143888187405)) (node (lf 137451705688234) (lf 837769592960401462) (lf 137451705688234) (lf 137451705688234)) (node (lf 12765570287405265141786) (lf 1103486372243030036) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 7453223273088327909388) (lf 3309867) (lf 3309867))) (node (node (lf 99517413531813) (lf 9150422822457658785832) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 1053944574500356154) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577519783) (lf 1130514568150859812) (lf 16577519783) (lf 16577519783)) (node (lf 3490145) (lf 8191102048734865047574) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 918833285130780679) (lf 7969930293024530235454) (lf 1122313)) (node (lf 11068262641749675245580) (lf 7896071249239915102252) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 1117009263874228308) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 6124985639985762959368) (lf 974947) (lf 974947))) (node (node (lf 117110136348821) (lf 6715425576528734748700) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566636692) (lf 7896071253637961613364) (lf 134152566636692) (lf 134152566636692)) (node (lf 119311441649815) (lf 1103469878763061256) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640521278) (lf 7674728314962298044424) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1319067) (lf 1080949679992897564) (lf 1319067) (lf 1319067)) (node (lf 35738356244535) (lf 8265060179407863906358) (lf 35738356244535) (lf 35738356244535)) (node (lf 15034212566) (lf 1103473178237517846) (lf 15034212566) (lf 15034212566)) (node (lf 3522869) (lf 7010483405318030360596) (lf 3522869) (lf 3522869))) (node (node (lf 11342766243) (lf 8855355982071061905448) (lf 11342766243) (lf 11342766243)) (node (lf 4765294601) (lf 8855355995265201438784) (lf 4765294601) (lf 4765294601)) (node (lf 7584161833) (lf 1130500274902138922) (lf 7584161833) (lf 7584161833)) (node (lf 3342703) (lf 7674755344256643710998) (lf 3342703) (lf 3342703)))) (node (node (node (lf 42334217805837) (lf 105559156588551) (lf 8191327255104513048646) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 8265096202707324796972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131956429430988) (lf 1008923970986836054) (lf 131956429430988) (lf 131956429430988)) (node (lf 1859795) (lf 7305586267904576503816) (lf 1859795) (lf 1859795))) (node (node (lf 1543675913) (lf 819740900128636956) (lf 1543675913) (lf 1543675913)) (node (lf 3691421737) (lf 954862083089530932) (lf 3691421737) (lf 3691421737)) (node (lf 66526963769431) (lf 1130534357481406472) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 8781587002582412951560) (lf 3162383) (lf 3162383))) (node (node (lf 6510092321) (lf 8855211866882985787432) (lf 6510092321) (lf 6510092321)) (node (lf 4362592289) (lf 9150548930943806783542) (lf 4362592289) (lf 4362592289)) (node (lf 123709622460577) (lf 1130494776270176282) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408201) (lf 7305766418486741418004) (lf 3408201) (lf 3408201))) (node (node (lf 57727649128485) (lf 92365688356904) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047159817) (lf 105559827890240) (lf 7047159817) (lf 7047159817)) (node (lf 130307900137643) (lf 1130534360165761072) (lf 130307900137643) (lf 130307900137643)) (node (lf 3449251) (lf 7674701306558673305632) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 774704900767711243) (lf 7010528451209908797478) (lf 1597573)) (node (lf 1044931881915957384) (lf 810742496966901804) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535388921925) (lf 8265105227498765598796) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143666798638) (lf 1130534361642156102) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5435957261) (lf 1080992560946429963) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491159056) (lf 1080958476085919788) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 12544308436063486623764) (lf 1053965465221365856) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023639) (lf 7231862342004387381256) (lf 2023639) (lf 2023639))) (node (node (lf 10404369013426366930954) (lf 864776897073512476) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 34638710399019) (lf 9150593965840568942644) (lf 34638710399019) (lf 34638710399019)) (node (lf 123159866687700) (lf 1130525561656688652) (lf 123159866687700) (lf 123159866687700)) (node (lf 3277089) (lf 8559955859918876213260) (lf 3277089) (lf 3277089))) (node (node (lf 55528088969251) (lf 8264961092519480180776) (lf 55528088969251) (lf 55528088969251)) (node (lf 14161584323) (lf 8265006138411358617658) (lf 14161584323) (lf 14161584323)) (node (lf 16040927459) (lf 1130517866417356832) (lf 16040927459) (lf 16040927459)) (node (lf 3490135) (lf 7453205264187376533526) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 918828887084204043) (lf 8781541985277836836906) (lf 11074084997)) (node (lf 1053944578930204834) (lf 9150404810258172526636) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306155323533) (lf 9150639015030982262860) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507191877809) (lf 5460866824533992112136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 945840594210685075) (lf 6715389547731715719196) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1482805) (lf 7084387492795500675124) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 138000118751274) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056429) (lf 7969759126551875895304) (lf 2056429) (lf 2056429))) (node (node (lf 10478020867438799912972) (lf 8634040082585348653084) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362575931) (lf 7527136373262611120182) (lf 4362575931) (lf 4362575931)) (node (lf 14832804045) (lf 1130512368053829652) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 8191264172823892541452) (lf 3457325) (lf 3457325))) (node (node (lf 6641602578041397330052) (lf 864783493472190504) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 954875284410613892) (lf 9150593969139103825978) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108013066850189478) (lf 1130534359360454692) (lf 1108013066850189478) (lf 1108013066850189478)) (node (lf 3424613) (lf 8560081966206000955414) (lf 3424613) (lf 3424613)))) (node (node (node (lf 335881) (lf 98962757812231) (lf 8781623061066245931070) (lf 335881)) (node (lf 97318390292645) (lf 8633941012189639344172) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 9150593983432754987092) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7674512142180183867400) (lf 811059) (lf 811059))) (node (node (lf 954862087519248530) (lf 7822230220953321111580) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228309015) (lf 8633941016587685855284) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571270) (lf 1130496974085505032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 8781532959386884407304) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 9150666010240467468316) (lf 1269911) (lf 1269911)) (node (lf 4228341807) (lf 9150503894947532996662) (lf 4228341807) (lf 4228341807)) (node (lf 53332689952801) (lf 1130507970141470742) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309885) (lf 7969714097152671875092) (lf 3309885) (lf 3309885))) (node (node (lf 1384489) (lf 8265096200508301541416) (lf 1384489) (lf 1384489)) (node (lf 7047159879) (lf 8265096213702441074752) (lf 7047159879) (lf 7047159879)) (node (lf 16712016041) (lf 1130514568553513002) (lf 16712016041) (lf 16712016041)) (node (lf 3457393) (lf 8191327228716233981974) (lf 3457393) (lf 3457393)))) (node (node (node (lf 95118293049477) (lf 1053947873035026443) (lf 8560262142076933308496) (lf 95118293049477)) (node (lf 4228259887) (lf 9150539918246993887276) (lf 4228259887) (lf 4228259887)) (node (lf 16107962577) (lf 1053959967663226966) (lf 16107962577) (lf 16107962577)) (node (lf 958565) (lf 8191029983444245594120) (lf 958565) (lf 958565))) (node (node (lf 5972959255) (lf 8855256896282189807644) (lf 5972959255) (lf 5972959255)) (node (lf 532535) (lf 8855392017465150701620) (lf 532535) (lf 532535)) (node (lf 8120901719) (lf 1103466580496564236) (lf 8120901719) (lf 8120901719)) (node (lf 3293455) (lf 8781650052977196253192) (lf 3293455) (lf 3293455))) (node (node (lf 15101075617) (lf 7084360464600666636328) (lf 15101075617) (lf 15101075617)) (node (lf 4362477601) (lf 1080963973643976758) (lf 4362477601) (lf 4362477601)) (node (lf 1013430876934635680) (lf 1130511268944838682) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195211) (lf 7969876226739257507860) (lf 3195211) (lf 3195211))) (node (node (lf 7046832169) (lf 1008898682219397160) (lf 7046832169) (lf 7046832169)) (node (lf 12101532535098593280008) (lf 1008911876358930496) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 9224444022773874507946) (lf 1130517868430622782) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3219847) (lf 7453367399271520305184) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 7674737335355692335136) (lf 286725)) (node (lf 92919941079177) (lf 1080956277062664232) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979607107) (lf 1080969471202197568) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177901) (lf 1130534361105285182) (lf 16175177901) (lf 16175177901))) (node (node (lf 112161729912964) (lf 116554944118795) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228243495) (lf 9150548925446248644652) (lf 4228243495) (lf 4228243495)) (node (lf 6107586579) (lf 9150666042126304673878) (lf 6107586579) (lf 6107586579)) (node (lf 2007221) (lf 6493974564656153624584) (lf 2007221) (lf 2007221))) (node (node (lf 172041) (lf 837755298638151708) (lf 172041) (lf 172041)) (node (lf 4362510377) (lf 8634040095779488186420) (lf 4362510377) (lf 4362510377)) (node (lf 729173) (lf 1130496974353940492) (lf 729173) (lf 729173)) (node (lf 3162395) (lf 6051198665889813790732) (lf 3162395) (lf 3162395))) (node (node (lf 2885984291) (lf 8264952085320225423400) (lf 2885984291) (lf 2885984291)) (node (lf 12953567392) (lf 9150593966940080570422) (lf 12953567392) (lf 12953567392)) (node (lf 1925347) (lf 1130531060154433562) (lf 1925347) (lf 1925347)) (node (lf 3457357) (lf 8191291198819703324692) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1089541) (lf 954848888546885643) (lf 7969849215037097885734) (lf 1089541)) (node (lf 58827831894059) (lf 9150395803058917769260) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104460) (lf 1008918473160212556) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913457) (lf 1130531063375659082) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436088337) (lf 6862945485923151052828) (lf 5436088337) (lf 5436088337)) (node (lf 105564995944616) (lf 6863008549512073887796) (lf 105564995944616) (lf 105564995944616)) (node (lf 119311307530389) (lf 9150666047623862812768) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872496543863466164312) (lf 6494001586253917896712) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102265051635858) (lf 918820092602056732) (lf 102265051635858) (lf 102265051635858)) (node (lf 34638576050203) (lf 9150639001836842729524) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 1130488178797658132) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260711) (lf 8559964867118130970636) (lf 3260711) (lf 3260711))) (node (node (lf 55528088969221) (lf 7084387486198430908456) (lf 55528088969221) (lf 55528088969221)) (node (lf 14161633475) (lf 918836584605384762) (lf 14161633475) (lf 14161633475)) (node (lf 16040927399) (lf 1130534359092019232) (lf 16040927399) (lf 16040927399)) (node (lf 3490139) (lf 7674584207470803320854) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074183301) (lf 1053936877918584843) (lf 8781623053369664536624) (lf 11074183301)) (node (lf 26941055131661) (lf 8264979109117012951084) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 8634040113371674230868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919587536) (lf 7305541231908302716936) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5704687637) (lf 7895981168451274506268) (lf 5704687637) (lf 5704687637)) (node (lf 4094074901) (lf 8264979113515059462196) (lf 4094074901) (lf 4094074901)) (node (lf 103367511432038939215151126) (lf 1130480481410842632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 137455329968348) (lf 7969786148149640167432) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 88521223348365) (lf 1080949679992815644) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575917) (lf 864791190724673590) (lf 4362575917) (lf 4362575917)) (node (lf 53332690034775) (lf 1103509461987557396) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260721) (lf 7010438369321756573716) (lf 3260721) (lf 3260721))) (node (node (lf 810742502202318980) (lf 9150449844055423057960) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5839118407) (lf 9150666026733141884986) (lf 5839118407) (lf 5839118407)) (node (lf 7584161893) (lf 1130512369261789222) (lf 7584161893) (lf 7584161893)) (node (lf 3391851) (lf 8781505945485701529622) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1376393) (lf 1116991671687872523) (lf 8191291225207982391364) (lf 1376393)) (node (lf 97318390243469) (lf 918828888023990316) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 9150639019429028773972) (lf 6510223437) (lf 6510223437)) (node (lf 2007267) (lf 5903633718300100444168) (lf 2007267) (lf 2007267))) (node (node (lf 5838659603) (lf 8633886960198017777692) (lf 5838659603) (lf 5838659603)) (node (lf 105015642742935) (lf 918833286070501428) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 1130514566271811592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3416479) (lf 8781541966586139164680) (lf 3416479) (lf 3416479))) (node (node (lf 1827007) (lf 7527046293573482151976) (lf 1827007) (lf 1827007)) (node (lf 12819325111) (lf 8855392018564662329398) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738332016672) (lf 1130517865746268182) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408193) (lf 6272631656766815633428) (lf 3408193) (lf 3408193))) (node (node (lf 3288670247) (lf 963862685274521640) (lf 3288670247) (lf 3288670247)) (node (lf 5436383241) (lf 963875879414054976) (lf 5436383241) (lf 5436383241)) (node (lf 61030076604459) (lf 1130507971886301232) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391859) (lf 7453250302382673575962) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 6494001601647080685604) (lf 286731)) (node (lf 128104447402121) (lf 9150666016837537234984) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291233317385788735498) (lf 9150666030031676768320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211051) (lf 1103500669115629636) (lf 7584211051) (lf 7584211051))) (node (node (lf 647185) (lf 128649974726667) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 1080958476085837868) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134467) (lf 1117015860944044122) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 7674566185375712411656) (lf 8121147447) (lf 8121147447))) (node (node (lf 729097) (lf 8855274910680699322396) (lf 729097) (lf 729097)) (node (lf 8120606761) (lf 98962758123572) (lf 8120606761) (lf 8120606761)) (node (lf 8120967257) (lf 1103489670241091596) (lf 8120967257) (lf 8120967257)) (node (lf 3375389) (lf 7010429357724455305228) (lf 3375389) (lf 3375389))) (node (node (lf 11208532131) (lf 9150395800859894513704) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 8855491097756464660534) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 1130496975696117792) (lf 15772442787) (lf 15772442787)) (node (lf 3391829) (lf 6272586621870053474326) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 810740295393411083) (lf 7674728331454972461094) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 7822239236948668891180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301387) (lf 1117004865827717196) (lf 121510062301387) (lf 121510062301387)) (node (lf 1657386792662138928) (lf 1130531063778312272) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1812111379) (lf 756690505345335324) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564863656) (lf 7896026217641687826484) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 121510599237781) (lf 9150666053121420951658) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905708437720) (lf 7674593206973476683784) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 33537319477275) (lf 954848888949997596) (lf 33537319477275) (lf 33537319477275)) (node (lf 11584834534455803985946) (lf 7822257256844736544822) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1558297154224275482) (lf 1130493676355878932) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 7674539165976971395084) (lf 3162411) (lf 3162411))) (node (node (lf 95119098552483) (lf 8264979106917989695528) (lf 95119098552483) (lf 95119098552483)) (node (lf 5704884293) (lf 9150539925943575281722) (lf 5704884293) (lf 5704884293)) (node (lf 15235342503) (lf 1130507971080994852) (lf 15235342503) (lf 15235342503)) (node (lf 3408225) (lf 6494001593950499291158) (lf 3408225) (lf 3408225)))) (node (node (node (lf 188423) (lf 837768490630152203) (lf 8560172060188781084734) (lf 188423)) (node (lf 26941055082509) (lf 9150422824656682041388) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 116554944168020) (lf 6376005711) (lf 6376005711)) (node (lf 1085497268139327664) (lf 5534689829625983565832) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 117110136283283) (lf 8633850931400998748188) (lf 117110136283283) (lf 117110136283283)) (node (lf 16376045732) (lf 9150422829054728552500) (lf 16376045732) (lf 16376045732)) (node (lf 122610110881991) (lf 1103464381204840456) (lf 122610110881991) (lf 122610110881991)) (node (lf 7449862207) (lf 7969849198544423469064) (lf 7449862207) (lf 7449862207))) (node (node (lf 990879889489084556) (lf 8855446047466539712540) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094009373) (lf 7822338321638029361206) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 1103469879702585366) (lf 6376087639) (lf 6376087639)) (node (lf 3391797) (lf 8559982885914686996500) (lf 3391797) (lf 3391797))) (node (node (lf 10846928731713944436742) (lf 8265060171711282511912) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5436399685) (lf 8265060184905422045248) (lf 5436399685) (lf 5436399685)) (node (lf 7047258153) (lf 1130525563401519142) (lf 7047258153) (lf 7047258153)) (node (lf 3539307) (lf 8560172038198548529174) (lf 3539307) (lf 3539307)))) (node (node (node (lf 352267) (lf 864793387331960843) (lf 8560289157077627813956) (lf 352267)) (node (lf 792728653582860428) (lf 9150503889449974857772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965201) (lf 1053959967663145046) (lf 7583965201) (lf 7583965201)) (node (lf 2023635) (lf 6493929528659879837704) (lf 2023635) (lf 2023635))) (node (node (lf 14429905047) (lf 7084369465202851627036) (lf 14429905047) (lf 14429905047)) (node (lf 135252212498582) (lf 8855355988668131672116) (lf 135252212498582) (lf 135252212498582)) (node (lf 66526426882133) (lf 1130525561388253192) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 7969930263337716285448) (lf 3178765) (lf 3178765))) (node (node (lf 6509830173) (lf 8264916056523206393896) (lf 6509830173) (lf 6509830173)) (node (lf 35738356260913) (lf 963870382527004726) (lf 35738356260913) (lf 35738356260913)) (node (lf 123709890961617) (lf 1130534358420930582) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211591) (lf 7969732111551181389844) (lf 3211591) (lf 3211591))) (node (node (lf 7046766631) (lf 8855401018067335692328) (lf 7046766631) (lf 7046766631)) (node (lf 7047159889) (lf 8855401031261475225664) (lf 7047159889) (lf 7047159889)) (node (lf 1630363545428901930) (lf 1103500667773452336) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375481) (lf 7674638256163890004000) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 8191264186018032074788) (lf 77978150488493595035746308)) (node (lf 128104984289417) (lf 7527082324569524437036) (lf 128104984289417) (lf 128104984289417)) (node (lf 128656552321218) (lf 8855392030659290234956) (lf 128656552321218) (lf 128656552321218)) (node (lf 7584210991) (lf 1130517868967493702) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957193) (lf 128649974808587) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 8855446056262632734764) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 46734814781461) (lf 1080992560946430042) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040055) (lf 6125057697579801018376) (lf 2040055) (lf 2040055))) (node (node (lf 50031738724379) (lf 7896071240443822080028) (lf 50031738724379) (lf 50031738724379)) (node (lf 991297) (lf 1008905279289163828) (lf 991297) (lf 991297)) (node (lf 136904298930391) (lf 1130517865075179532) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522845) (lf 7674512144379207122956) (lf 3522845) (lf 3522845))) (node (node (lf 15235113123) (lf 7822239234749645635624) (lf 15235113123) (lf 15235113123)) (node (lf 6644392003) (lf 7822284280641524072506) (lf 6644392003) (lf 6644392003)) (node (lf 13134604255219359170596) (lf 1130512368859136032) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3359063) (lf 7010483406417541988374) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 837764092583575559) (lf 7969930279830390702118) (lf 4630814725)) (node (lf 102266125508770) (lf 819749696892747820) (lf 102266125508770) (lf 102266125508770)) (node (lf 121510062301381) (lf 1080976068271964236) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192107185) (lf 1103512765488545886) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403094675) (lf 8855193845887406506012) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 8633895980591412068404) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 137999045009434) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056379) (lf 7231889363602151653384) (lf 2056379) (lf 2056379))) (node (node (lf 10478020867438799962132) (lf 8855392004271011168284) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 137451705688218) (lf 8633913996089433210934) (lf 137451705688218) (lf 137451705688218)) (node (lf 15101305045) (lf 1130507970007253012) (lf 15101305045) (lf 15101305045)) (node (lf 3375405) (lf 7453250294686092181516) (lf 3375405) (lf 3375405))) (node (node (lf 95119098552453) (lf 7527136365566029725736) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289283) (lf 1080966172667232314) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365787955398) (lf 1130517866685792292) (lf 1108016365787955398) (lf 1108016365787955398)) (node (lf 3514795) (lf 8781397859094644441110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73733) (lf 918833285130780683) (lf 8191291221909447508030) (lf 73733)) (node (lf 11068316686594672508940) (lf 864785692495446060) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7449731147) (lf 1008922871475208276) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7010429355525432049672) (lf 974931) (lf 974931))) (node (node (lf 117110136283269) (lf 6862999529118679597084) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 864790090541957172) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1130491476527284232) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014103650366) (lf 7969876220142187741192) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1319063) (lf 1116978477548732444) (lf 1319063) (lf 1319063)) (node (lf 4362592315) (lf 918834386253217846) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 1130494776001740822) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 7231844334202947633172) (lf 3359035) (lf 3359035))) (node (node (lf 12282306727) (lf 9150503887250951602216) (lf 12282306727) (lf 12282306727)) (node (lf 5973352519) (lf 9150503900445091135552) (lf 5973352519) (lf 5973352519)) (node (lf 8121032745) (lf 1130507971483648042) (lf 8121032745) (lf 8121032745)) (node (lf 3375473) (lf 8191264178321450680342) (lf 3375473) (lf 3375473)))) (node (node (node (lf 80999653353768227677749252) (lf 105559156588555) (lf 8560262136579375169606) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 954857685714108460) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15034097868) (lf 8634085150467459645526) (lf 15034097868) (lf 15034097868)) (node (lf 1126035163149254866) (lf 7453160220494521352200) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 188437) (lf 8264961085922410414108) (lf 188437) (lf 188437)) (node (lf 450613) (lf 8265096207105371308084) (lf 450613) (lf 450613)) (node (lf 6510288983) (lf 1103463281961631756) (lf 6510288983) (lf 6510288983)) (node (lf 3211535) (lf 8191327221019652587528) (lf 3211535) (lf 3211535))) (node (node (lf 10625756967207516209168) (lf 9150359772062875484200) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35738356162593) (lf 1008906378532306998) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764496) (lf 1130496975293464602) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424585) (lf 8560145015501272629268) (lf 3424585) (lf 3424585))) (node (node (lf 2751766537) (lf 1053934678895706152) (lf 2751766537) (lf 2751766537)) (node (lf 12101532535098593296452) (lf 1053947873035239488) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 9224444023324234498250) (lf 1130511271360757822) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3473785) (lf 7969849211738563002400) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335443) (lf 810733698323546119) (lf 8560054953404329705510) (lf 1335443)) (node (lf 1044931881915941000) (lf 8264952087519248678956) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535388921869) (lf 963882477154910284) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194347) (lf 1130517869235929162) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214731785) (lf 1117021358502264843) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766697) (lf 1116987273641754668) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974708232082422267924) (lf 1080987063388242016) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023607) (lf 7305649318299359805448) (lf 2023607) (lf 2023607))) (node (node (lf 10404369013426299748362) (lf 8633941003393546321948) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 34638710399003) (lf 1053941275965554740) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570708) (lf 1103509461450686476) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195173) (lf 8781316788803793485836) (lf 3195173) (lf 3195173))) (node (node (lf 55528357404707) (lf 819747497869492264) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235326147) (lf 864793389747929146) (lf 15235326147) (lf 15235326147)) (node (lf 15638225095) (lf 1103500666699710496) (lf 15638225095) (lf 15638225095)) (node (lf 3359067) (lf 7969714098252183502870) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 954857684640038923) (lf 7969849220534656024624) (lf 13221568645)) (node (lf 128655344099490) (lf 7084387488397454164012) (lf 128655344099490) (lf 128655344099490)) (node (lf 8707854109071898132676) (lf 9150666036628746534988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057856721) (lf 6051162634893771505672) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 6862963500321660567580) (lf 1220629) (lf 1220629)) (node (lf 4094074931) (lf 7527109350565335220276) (lf 4094074931) (lf 4094074931)) (node (lf 1761367) (lf 138000521404464) (lf 1761367) (lf 1761367)) (node (lf 2056413) (lf 8560054936911655288840) (lf 2056413) (lf 2056413))) (node (node (lf 88521223397525) (lf 9150548916650155622428) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094124085) (lf 7822284278442500816950) (lf 4094124085) (lf 4094124085)) (node (lf 14832803997) (lf 1130517865612050452) (lf 14832803997) (lf 14832803997)) (node (lf 3506477) (lf 8781559983183671934988) (lf 3506477) (lf 3506477))) (node (node (lf 810742502202319010) (lf 8265006128515753967656) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 112163408068740) (lf 1053944574500438074) (lf 112163408068740) (lf 112163408068740)) (node (lf 1108016365787725990) (lf 1130496976098770982) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3457381) (lf 7231979443291280621590) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11275411588) (lf 98962757812235) (lf 7674737355146901635140) (lf 11275411588)) (node (lf 97318390292621) (lf 8855301941074556616748) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 1053958868151599188) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7969660047360073564168) (lf 679987) (lf 679987))) (node (node (lf 954862087049461892) (lf 7896017197248293535772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691307031) (lf 8855301945472603127860) (lf 3691307031) (lf 3691307031)) (node (lf 8191327264458147414166) (lf 1130500272620437512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227907) (lf 7674737322161552801800) (lf 3227907) (lf 3227907))) (node (node (lf 1564827) (lf 6641602578033813061672) (lf 1564827) (lf 1564827)) (node (lf 11732417495893935570990) (lf 954863182601158710) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332287299617) (lf 1130511268676403222) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 8191075026037589147668) (lf 3244351) (lf 3244351))) (node (node (lf 26940786663461) (lf 954855486690852904) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973270537) (lf 954868680830386240) (lf 5973270537) (lf 5973270537)) (node (lf 136905372803241) (lf 1130517867088445482) (lf 136905372803241) (lf 136905372803241)) (node (lf 3482023) (lf 8560262110191096102934) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112710479093893) (lf 1080969471201902599) (lf 8781623070961850581072) (lf 112710479093893)) (node (lf 7449485359) (lf 963864884297777196) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1080981565830103126) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 8559964864919107715080) (lf 958549) (lf 958549))) (node (node (lf 188425) (lf 9150404801462079504412) (lf 188425) (lf 188425)) (node (lf 8120705079) (lf 9150539922645040398388) (lf 8120705079) (lf 8120705079)) (node (lf 6510288981) (lf 1130488178260787212) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 8781695088973470040072) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454621) (lf 7527082322370501181480) (lf 123708011454621) (lf 123708011454621)) (node (lf 11806208975238779502624) (lf 1116992771199811638) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1859683) (lf 1130512368456482842) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 8191237155624174780436) (lf 3342667) (lf 3342667))) (node (node (lf 57727649128457) (lf 8634085125178692206632) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 8634085138372831739968) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 1103500668712976446) (lf 16175177963) (lf 16175177963)) (node (lf 3375485) (lf 7674728328156437577760) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286727) (lf 3506557) (lf 8560181050895361425440) (lf 286727)) (node (lf 128104447402149) (lf 1116985074618499112) (lf 128104447402149) (lf 128104447402149)) (node (lf 99739700883462732043010058) (lf 1116998268758032448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 1130512371275055172) (lf 15906480301) (lf 15906480301))) (node (node (lf 112161730035853) (lf 1053958868151468043) (lf 112161730035853) (lf 112161730035853)) (node (lf 7449468967) (lf 1008900880974168108) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 123152013983834) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 7010483398720960593928) (lf 2023543) (lf 2023543))) (node (node (lf 729109) (lf 8264979100320919928860) (lf 729109) (lf 729109)) (node (lf 532533) (lf 8855401024664405458996) (lf 532533) (lf 532533)) (node (lf 8120901717) (lf 1130500272888872972) (lf 8120901717) (lf 8120901717)) (node (lf 3195163) (lf 6124985642184786214924) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 810740298614734888) (lf 2886000675) (lf 2886000675)) (node (lf 106115624206496) (lf 1053942375477182518) (lf 106115624206496) (lf 106115624206496)) (node (lf 1859779) (lf 1130534358689366042) (lf 1859779) (lf 1859779)) (node (lf 3490125) (lf 8560262109091584475156) (lf 3490125) (lf 3490125)))) (node (node (node (lf 872488965) (lf 1053928081825431563) (lf 8191210143922015158310) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 6863008545114027376684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 112156897656908) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856716849) (lf 1130534361910591562) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 7084306414808068325404) (lf 5436219409) (lf 5436219409)) (node (lf 131953275011240) (lf 7084369478396991160372) (lf 131953275011240) (lf 131953275011240)) (node (lf 121510330785941) (lf 1080992560946430052) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775456473) (lf 7231871349203642138632) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1286173) (lf 8633995046589074866204) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 9150666023434607001652) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 1103469879568367636) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 7231817308207136849932) (lf 3309863) (lf 3309863))) (node (node (lf 55528894341157) (lf 7822257249148155150376) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 8633995063081749282874) (lf 15235375299) (lf 15235375299)) (node (lf 16577798343) (lf 1130494776941264932) (lf 16577798343) (lf 16577798343)) (node (lf 3539291) (lf 8191093041535610290198) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221666949) (lf 1080958476085461003) (lf 7305793463174249873470) (lf 13221666949)) (node (lf 33538124898341) (lf 837764095402262572) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898083468) (lf 8855401042256591503444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367919587504) (lf 7453115184498247565320) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46732801187861) (lf 774704903854850076) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557072917) (lf 837768493448773684) (lf 3557072917) (lf 3557072917)) (node (lf 122610110882003) (lf 666607519493423112) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986864223) (lf 7231979435594699227144) (lf 7986864223) (lf 7986864223))) (node (node (lf 121506840682645) (lf 1116978477548650524) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575901) (lf 8633941017687197483062) (lf 4362575901) (lf 4362575901)) (node (lf 6510338139) (lf 1103512760522489876) (lf 6510338139) (lf 6510338139)) (node (lf 3309873) (lf 7674521155976508391444) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 7822338313941447966760) (lf 1368103) (lf 1368103)) (node (lf 12027664488512300269574) (lf 7822338327135587500096) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129454227497) (lf 1130514568285077542) (lf 62129454227497) (lf 62129454227497)) (node (lf 3441003) (lf 7305793441184017317910) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11275411588) (lf 864791188308672523) (lf 8560226106682844512324) (lf 11275411588)) (node (lf 130304007577765) (lf 8265060173910305767468) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965261) (lf 9150666041026793046100) (lf 7583965261) (lf 7583965261)) (node (lf 2007251) (lf 6051207670890045292552) (lf 2007251) (lf 2007251))) (node (node (lf 5838921751) (lf 8855247889082935050268) (lf 5838921751) (lf 5838921751)) (node (lf 104465886920854) (lf 8265060178308352278580) (lf 104465886920854) (lf 104465886920854)) (node (lf 1777753) (lf 1103496267042521096) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 7674755336560062316552) (lf 3482023) (lf 3482023))) (node (node (lf 999903581619568790) (lf 7822194198753371848744) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 105565935583414) (lf 9150539923744552026166) (lf 105565935583414) (lf 105565935583414)) (node (lf 1585320401054597152) (lf 1103503964563554326) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473729) (lf 6493992585651732906004) (lf 3473729) (lf 3473729))) (node (node (lf 26940786663433) (lf 8265105207707556298792) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047159877) (lf 8265105220901695832128) (lf 7047159877) (lf 7047159877)) (node (lf 58830516477995) (lf 1130512369932877872) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424627) (lf 6493992592248802672672) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 7453250307880231714852) (lf 286739)) (node (lf 97318121808009) (lf 6715425585324827770924) (lf 97318121808009) (lf 97318121808009)) (node (lf 129206375243971) (lf 954875277229064268) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929871) (lf 1130525565414785092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385035) (lf 136347495645191) (lf 385035) (lf 385035)) (node (lf 62125695672361) (lf 1116987273641672748) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 128649974808666) (lf 14430134419) (lf 14430134419)) (node (lf 974935) (lf 7969714090555602108424) (lf 974935) (lf 974935))) (node (node (lf 1269787) (lf 9150422815860589019164) (lf 1269787) (lf 1269787)) (node (lf 991285) (lf 1053941275965472820) (lf 991285) (lf 991285)) (node (lf 991321) (lf 1130511268005314572) (lf 991321) (lf 991321)) (node (lf 3391773) (lf 7231790286609372577804) (lf 3391773) (lf 3391773))) (node (node (lf 11476967587) (lf 6863008542915004121128) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 9150639002936354357302) (lf 5033730115) (lf 5033730115)) (node (lf 57731139264581) (lf 1130500274231050272) (lf 57731139264581) (lf 57731139264581)) (node (lf 3424597) (lf 6051252714582900473878) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 837761893560287243) (lf 7674737338654227218470) (lf 4630618117)) (node (lf 102815948431523) (lf 7896026213243641315372) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 1008918473428697164) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792661942320) (lf 1130534362313244752) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1812127763) (lf 8264898035527627112476) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 819754094268170292) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 137997837049864) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521933528) (lf 7969741112153366380552) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15944730714125) (lf 8265096193911231774748) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584825526706189451290) (lf 7896044233139708969014) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1558297154224209946) (lf 1130496974890811412) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195179) (lf 7453205258689818394636) (lf 3195179) (lf 3195179))) (node (node (lf 99517145063587) (lf 8633913988392851816488) (lf 99517145063587) (lf 99517145063587)) (node (lf 6778626117) (lf 963872580879171642) (lf 6778626117) (lf 6778626117)) (node (lf 16577847495) (lf 1130511269615927332) (lf 16577847495) (lf 16577847495)) (node (lf 3440993) (lf 7453232285785140805654) (lf 3440993) (lf 3440993)))) (node (node (node (lf 319495) (lf 864790088797028359) (lf 7674737351848366751806) (lf 319495)) (node (lf 33538124849165) (lf 7527136367765052981292) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449747535) (lf 1053958868151517268) (lf 7449747535) (lf 7449747535)) (node (lf 974965) (lf 5682263782215928414216) (lf 974965) (lf 974965))) (node (node (lf 99516339626117) (lf 8855211860285916020764) (lf 99516339626117) (lf 99516339626117)) (node (lf 16376045716) (lf 7527136372163099492404) (lf 16376045716) (lf 16376045716)) (node (lf 135804653084887) (lf 1130485978969063432) (lf 135804653084887) (lf 135804653084887)) (node (lf 210014640652382) (lf 7305793433487435923464) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 990878240020267148) (lf 9150593952646429409308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 95507501207548606221221916) (lf 7896125297933001785398) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6376087631) (lf 1130491477466808342) (lf 6376087631) (lf 6376087631)) (node (lf 3424565) (lf 6051252713483388846100) (lf 3424565) (lf 3424565))) (node (node (lf 10846928735012546469894) (lf 918826689671823400) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 5973270597) (lf 918839883811356736) (lf 5973270597) (lf 5973270597)) (node (lf 8121098345) (lf 1130531060959739942) (lf 8121098345) (lf 8121098345)) (node (lf 3211631) (lf 7674737329858134196246) (lf 3211631) (lf 3211631)))) (node (node (node (lf 614411) (lf 1008908577555300359) (lf 7969930297422576746566) (lf 614411)) (node (lf 1062946280693907620) (lf 7896161321232462676012) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461298487312) (lf 1080981565830021206) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056419) (lf 7010438362724686807048) (lf 2056419) (lf 2056419))) (node (node (lf 117659959222418) (lf 7527091322972686172188) (lf 117659959222418) (lf 117659959222418)) (node (lf 1107989974220062870) (lf 9150503893848021368884) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401685) (lf 1103509461182251016) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 8191291192222633558024) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293661) (lf 774711501595705384) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356260897) (lf 8634040096878999814198) (lf 35738356260897) (lf 35738356260897)) (node (lf 123709890961569) (lf 1130491477735243802) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227975) (lf 8191093040436098662420) (lf 3227975) (lf 3227975))) (node (node (lf 57727112241161) (lf 9150548923247225389096) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973352457) (lf 9150548936441364922432) (lf 5973352457) (lf 5973352457)) (node (lf 1630361895557480490) (lf 1130525564072607792) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408249) (lf 7969786161343779700768) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 8560226089090658467876) (lf 1204357)) (node (lf 792726454291169416) (lf 7822230229749414133804) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15705137346) (lf 9150539935839179931724) (lf 15705137346) (lf 15705137346)) (node (lf 7449960527) (lf 1130525565549002822) (lf 7449960527) (lf 7449960527))) (node (node (lf 2214731789) (lf 131948912345099) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 9150593961442522431532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972254741) (lf 1117021358502264922) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 6272631650169745866760) (lf 16712130775) (lf 16712130775))) (node (node (lf 10404224881745549475850) (lf 864776896402423836) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 991273) (lf 8634085131775761973300) (lf 991273) (lf 991273)) (node (lf 136904298930389) (lf 1103500665357533196) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178785) (lf 7969660049559096819724) (lf 3178785) (lf 3178785))) (node (node (lf 1017906985415508131) (lf 7896026211044618059816) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 13356277955) (lf 7896071256936496496698) (lf 13356277955) (lf 13356277955)) (node (lf 13134604253569890156580) (lf 1130514567882424352) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408215) (lf 7231844335302459260950) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 864785690750451719) (lf 8781695105466144456742) (lf 9463472261)) (node (lf 128654404575394) (lf 8633895976193365557292) (lf 128654404575394) (lf 128654404575394)) (node (lf 130306155323589) (lf 1117004865827799116) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192074449) (lf 1130534363252768862) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161191059) (lf 9150341751067296202780) (lf 14161191059) (lf 14161191059)) (node (lf 3691405331) (lf 8855256909476329340980) (lf 3691405331) (lf 3691405331)) (node (lf 9002984002601856041108) (lf 137999447662624) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958525) (lf 7453250292487068925960) (lf 958525) (lf 958525))) (node (node (lf 10478020867438799962124) (lf 9150539909450900865052) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1126004372998013082) (lf 8855274924974350483510) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305037) (lf 1103489670777962516) (lf 15101305037) (lf 15101305037)) (node (lf 3391789) (lf 7453277316283856453644) (lf 3391789) (lf 3391789))) (node (node (lf 99517145063557) (lf 7822284270745919422504) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 1116994970223067194) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365787955366) (lf 1130525563267301412) (lf 1108016365787955366) (lf 1108016365787955366)) (node (lf 3375461) (lf 8560054944608236683286) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2751537157) (lf 954862082686615559) (lf 8191327250706466537534) (lf 2751537157)) (node (lf 11068316684945203691532) (lf 8265006130714777223212) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6375989319) (lf 8634085149367948017748) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 7305577260705321746440) (lf 974899) (lf 974899))) (node (node (lf 810733704834072708) (lf 7084360458003596869660) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405335) (lf 8265006135112823734324) (lf 3691405335) (lf 3691405335)) (node (lf 118211661586583) (lf 1130493675550572552) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 8191237149027105013768) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 8855491083462813499420) (lf 1564833) (lf 1564833)) (node (lf 4362592311) (lf 8633995060882726027318) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018385) (lf 1130496975025029142) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 7305631310497920057364) (lf 3391803) (lf 3391803))) (node (node (lf 12282290339) (lf 7896161319033439420456) (lf 12282290339) (lf 12282290339)) (node (lf 7047094343) (lf 7896161332227578953792) (lf 7047094343) (lf 7047094343)) (node (lf 16712081641) (lf 1130511270018580522) (lf 16712081641) (lf 16712081641)) (node (lf 3408241) (lf 7969930271034297679894) (lf 3408241) (lf 3408241)))) (node (node (node (lf 81000833945388945089052676) (lf 105559827677195) (lf 8191327257303536304202) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 8634031084182186917932) (lf 3288719403) (lf 3288719403)) (node (lf 16107839692) (lf 8855446079352376918102) (lf 16107839692) (lf 16107839692)) (node (lf 2007157) (lf 7674521149379438624776) (lf 2007157) (lf 2007157))) (node (node (lf 2214780937) (lf 819740900799725596) (lf 2214780937) (lf 2214780937)) (node (lf 8120623157) (lf 954862083760619572) (lf 8120623157) (lf 8120623157)) (node (lf 8120901719) (lf 1130484879725854732) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 8560262102494514708488) (lf 3244303) (lf 3244303))) (node (node (lf 12953329821) (lf 6715425583125804515368) (lf 12953329821) (lf 12953329821)) (node (lf 4362575921) (lf 100062269751350) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976714764448) (lf 1130500273828397082) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457353) (lf 7453367392674450538516) (lf 3457353) (lf 3457353))) (node (node (lf 57727112224777) (lf 1080956277062582312) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535097922191368) (lf 1080969471202115648) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 9224444023324234498218) (lf 1130512370872401982) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3506553) (lf 8191210140623480274976) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597587) (lf 810733698323546123) (lf 7969786164642314584102) (lf 1597587)) (node (lf 1400875) (lf 810742497637990444) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8634040108973627719756) (lf 42336231399437) (lf 42336231399437)) (node (lf 16108085482) (lf 1130522267282505802) (lf 16108085482) (lf 16108085482))) (node (node (lf 3288473609) (lf 6346436651858344083484) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833321) (lf 8855491092258906521644) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308434414017740820) (lf 1117015860944076896) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577650871) (lf 7674584199774221926408) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 8855301932278463594524) (lf 10537361555) (lf 10537361555)) (node (lf 33539064422427) (lf 1080962874132430900) (lf 33539064422427) (lf 33539064422427)) (node (lf 136354006221012) (lf 1103512759985618956) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162407) (lf 7231799293808627335180) (lf 3162407) (lf 3162407))) (node (node (lf 29140078370853) (lf 8633895973994342301736) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624729795) (lf 8633941019886220738618) (lf 13624729795) (lf 13624729795)) (node (lf 15638225063) (lf 1103503965234642976) (lf 15638225063) (lf 15638225063)) (node (lf 3391835) (lf 8191075027137100775446) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 94564040146955) (lf 7305793455477668479024) (lf 10000375941)) (node (lf 1417261) (lf 7822257251347178405932) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 963886874530332756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057856689) (lf 6272523563778688778248) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5704425491) (lf 7084324429206577840156) (lf 5704425491) (lf 5704425491)) (node (lf 3557187605) (lf 7822257255745224917044) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 138001460928574) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007277) (lf 7231916385199915925512) (lf 2007277) (lf 2007277))) (node (node (lf 88521223397517) (lf 1008892084881145884) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094124077) (lf 7896071254737473241142) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 1103500665894404116) (lf 14832738461) (lf 14832738461)) (node (lf 3522861) (lf 5682272796012252938260) (lf 3522861) (lf 3522861))) (node (node (lf 774711505958748292) (lf 864783494143279144) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 116561454579844) (lf 1116994970223149114) (lf 116561454579844) (lf 116561454579844)) (node (lf 1108016365385072806) (lf 1130500274633703462) (lf 1108016365385072806) (lf 1108016365385072806)) (node (lf 3506533) (lf 7453340372176197894166) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122436) (lf 1053941275965161479) (lf 7969885260326791331908) (lf 1122436)) (node (lf 130304007577771) (lf 9150449846254446313516) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223439) (lf 1080980466318475348) (lf 6510223439) (lf 6510223439)) (node (lf 13651122103079349665842) (lf 8191020976244990836744) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7822230220957683957892) (lf 810733700873879580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307680295) (lf 9150449850652492824628) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571222) (lf 1130507969201946632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3252619) (lf 7969885227341442498568) (lf 3252619) (lf 3252619))) (node (node (lf 1826971) (lf 6715389554328785485864) (lf 1826971) (lf 1826971)) (node (lf 106115691405495) (lf 8265096208204882935862) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 1130512368188047382) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277119) (lf 8560009907512451268628) (lf 3277119) (lf 3277119))) (node (node (lf 2751782949) (lf 8634031081983163662376) (lf 2751782949) (lf 2751782949)) (node (lf 7047012361) (lf 8634031095177303195712) (lf 7047012361) (lf 7047012361)) (node (lf 136355549880488) (lf 1130525563669954602) (lf 136355549880488) (lf 136355549880488)) (node (lf 3506545) (lf 8781650060673777647638) (lf 3506545) (lf 3506545)))) (node (node (node (lf 112711552966797) (lf 112156897542155) (lf 8560289168072744091736) (lf 112711552966797)) (node (lf 3154468903) (lf 8265105209906579554348) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1117010363385938006) (lf 5839167571) (lf 5839167571)) (node (lf 958517) (lf 8781325793804024987656) (lf 958517) (lf 958517))) (node (node (lf 729111) (lf 7084387479601361141788) (lf 729111) (lf 729111)) (node (lf 450601) (lf 963869282344288308) (lf 450601) (lf 450601)) (node (lf 66526963769429) (lf 1130491476795719692) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 5534689831825006821388) (lf 3227927) (lf 3227927))) (node (node (lf 123158188531868) (lf 7822230227550390878248) (lf 123158188531868) (lf 123158188531868)) (node (lf 106115691323553) (lf 1008906378800791606) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181475939) (lf 1130514567479771162) (lf 7181475939) (lf 7181475939)) (node (lf 3375437) (lf 8560172037099036901396) (lf 3375437) (lf 3375437))) (node (node (lf 7046766601) (lf 8855446054063609479208) (lf 7046766601) (lf 7046766601)) (node (lf 50033081294923) (lf 8855446067257749012544) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726093) (lf 1130522266477199422) (lf 15906726093) (lf 15906726093)) (node (lf 3391869) (lf 7969876233336327274528) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p41516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53a8d5c45508b2384a8d4c6f70125469e39387a90ee1468e0c0823ca33f061c0e551658d6645928cac6b50cd20bb41c48366a3230e448c5c4c1078d45ee37b86df0e46072a3a3c6b308aa11646f490e71bcd1b6e2f283910a4e1032003d16d2346462c36d8157000d1b5e01c805e800f45dc8b586b507120d9c172816502ba45ec35e814d050601b40ed919f048a02648d3919508b6013400380930de61b5c3a082970c4a0dec8c8820d0e8d001e03682450132001a8d2d0e71c2d468e36d917722d6468a8c5c6db22ee45ac8c591a382ae1ad41c48d8d06ce0b9407c8d56a3171b6c8bb86bd0d6a462c0ab838906ce0b940ae814d233e09148d18d4f1a960dec8d251a79b42360c8c991a5825622fa8d1c0f501f234a40338746a34335f48738d7ea33f33fc07c8cf889c700ec27142998532024a8cec03b00c1466e03a82950dde46663fd8742a317055c8bd40678072019a8bdc6b50712363c1b382e522f51b8e35a86b3166e28e41118b8c8db71b6c8b686b502ca05840ae815707120d9c0ea86e2941303e43a3c0fd19a91b8e3719183231a063402081990ce219a48c5827d0e8e28242e085a909ca06fc11f9195009a46646d08e1708b2465a8ccc45b009a09f48c6919719aa365404f84c122ba27a41bb83d321a9465e051837b22b946566a78d6901460dec22d8006a3270dec6d04a0987121aec359866f0cd2191c2da90e723260dec6c68da31b2e18942f28a08a3271acc4e0860d138546466b580f91b451d1e02080608dff1bfc396c7eb0ded1b8e02081db2316018439681f901f2335214cc6fb05321b8c3a3472d83f2333a003c27d0d660a548ae8741000e013402886d71aae357c39690e70452463e2f28d60a31b01ac0368d74a31305148aa46db82c2055c8c686db03b645bc8c4518d9aa203e46c446db82ae058436d918b9b1e45ee07c8d588db745b48c1918b030a055c0ae816102ca1aec13782410db61ad41c4836705aa45ea36dc6b30116028c05386db1b3645946cb517b850601b4359917b1ade353c6d080af009a116c36d80931b2e1bdc87386df1b2a1bfc26080e8a2f70a0c036917b0e821b5c379872d04520dec41b8617012545ee141917aa317055c0b08d5701f2363236dc28300da1acc22a85e5151608a439786db0dea024c0518d6f0a4e36828c4c1f103ea33726d7cdaf19ae0f4c6d8518786ce46160ab8388a3071ad43598193047946060c2806d087210bc7088e27006a0e3c00a517fa1ba0a528bec20500c145ee1bd8294a2f31fec38351778d761ad4359827122eb09d48b9c18f047945b60ab916ca2e31fec37a516d9b4a05848b6516f806e0182380c7010fa21c928b6c0f91ad945ae35a86b3047145a60528e2ea2cf00dc02f5165885e104a8b1c1d505d9458637187268f8b203c0e2c8010f8906f60de80190389457e0c381c8a2bb0a548adc09322b31d043fc86f2a2af049c094812b1a9234848aac03f0101454e359845708a6454670d90e71c4d453e0c681d8a29b19a433186aa8fb718b4373c6e70fb5452e01e8060a2931a243689099a1321a928a3c01b004206ea8a2c45d087943ee284846b0b9e43ea356c6830a261ab2374c6e90fed450e1818a34a2831a0c3625135854644d289fc16d0ac144f608a8134a2771a2436951398d4a19e437287ee8e9b20043a651378d0a0b3a89ac16907111bae37591338ffa1ae288dc46b0fff44a42af45638d72158c88d87fea2631a6488c512f867644b60b9912b8ac244a63d686e58dca1ffc35c5127a23a1582354c6810d5144960b984f50ac1448634084870a264482891c6910da5448606984b4a23f157c88ec78d223720043d651198d021ab23f3c7e70cbd1c46388878f8fe61e3a3cec79d101a1c3288bc05b09f239e288ac045037d444e34085d70d2a1aaa888c78b221f20343ce510d8f3a20343f646a98bae1aa2885c17d0af5442632f87a10fe61f9a883c78b0f2b20343ca43358d6a0cd23a7c7f30e9d44161a886d4a2071a4c27a910181ce131287fc66f0cca42ca87ec6cf0c56202c40687d4a1f71a9487cc55f21ef1fc43f987aea1eb19f4275847f093143ce00b801f077543c619c90ef831e08da876c53502fe43ae0ab8382a1d30e7c20850e7873e105a872c6850599438e2ce8674a1c3438477683d71dbd438686d8ef107b63b7286fc0d7003a070286ec71f0ff21d0219cc6b50671436e1f683d51dc5436634d83caa1af1f4438050d58cf61664869c6b90f761fcc40150d1832219d2867c6b3082d433629b8442a19719ac33984de88df112423750c98a8e158a863c1592171431605980d8a18714dc22350c18c0e1b12358c6810d6142fe2ef86950d5942f6107806089c7084c03044dd89c619b426e50bb8ae21b1285ccce50a4e33b285bc69b09bd42d61cc842b0821199e3388667216714fc36250b1880214ac857c6b90f3a42b640687fc8be317c411c50ab832608d2854c7ef0f7320043dc50a784a2429635c873b0fba2012851c6710cce4286303909f8a6e1b1284ec66d02b60574175509b880214c284cc7ed212f203440550958ce619b40ec85baa1270d1c1a68a5ca123247c1a288ce8c23122424580228c1f183c3088092a11f0a44318508d8a8a120c295508b89ee14245f3508997de13c4600508785220942352c6790d494216233846b1865) (ReplayFast.packedGroup 6 0x56c6ad51878d661ad437189af230e0d441aa9192a30f461c907815d1add483e07c91870dc6040c084920f02b6486e692806719a1483e0ae8d4aa37b1e6c3da88148f1b20043c65187a30e36428c9c3851381461e6bc815b01f2356a371c6b30d6a1b8c3aa91872326056c9078de51ab601340a98d9102be38048de8dd5047a460c0108dc1082e09e46fc806f08a6465a8dec0a30d6601b413b921b1c0a187c3108297237a115c6e0921f8b6237da90dc45b2435487620b8df8a43709dc0369196a42b1764326521382a60e1a908c23d1ba9483e0ad920f242219a4175520f8cd20bac8ffc3690d661ad48ff920ea4230e0c904c6b30d6a4822906c6b30d6a29241aa8a5aa327461c3aa920d232635ca906c1d51aee35e435986b507060dc4904d1ff173d464e3aa9187038e0e0c3aa8d77230e35e435986b52326461c6bc866905d247fa902c04f0d661ad48af81c9234635d28c3c75502ba461c6bb47558dc61d540ae86e30eaa055c6b7816101f2352a8f8c27f23791d563aa91f11af2481414e91ff0cd2484a902d1f11af21d5433486b306b2484c51b51ff86b21acc1aa8b46a3e3056c902866905d61d5435991ff053e28dc52d835523e2356a8ffc66905d61d5433186b323fe2d1c60483591ab60b746e0820b0d56380c60585c3180547fe3aa83550cd20bac33186b31ab647c48ff82110d56380c5c38b8f0b862e328ffc6b30cc60b341838ab4a3e3198c33486b305ba0bc417e8dc10406082c16692088eab198c33486b30d6a292414e8b9f0eaa47c40ad82eb166a0d5c6ad82dd05e237045648203059947de30f85b6a3e347dc6bc47558d6a0d9c0ae816103aa4832371d1f102ba47c43aa86e323fe058490651ff8cc61acc35a82031ae20b348ff8ac8a41b352c33486b30d6a35cc17682dd166947c63aa86e323e24832907c357166948366bc86b30d6a08fc33191f7173e08e46ba920f241a35c416682491592484467e520f8d6608fc35a8d7923ee08e46ba8669166a483c10182e8a3ef198c33486b30d6a0d5c59a82e90406082c16686ab15920c245e151f18cc619a435986b502b60bac59a9205173e0d5c6ad82f105fa0b745648bc31b820b3410386aa8eab1b8c3aa91f723e147fe0d38bbca3ef056c33486b30d6a0e0c1758b9f166a0d5c6f2837b23fd47c637187550d661ad46bc8d770706464e1b88b9e8ffb1aec23886488eab08fc8b5815d1aea35dc12082451ae233f402086690d6a1d541b391f123ed1d563fe83888dc71b8c0ae87548ffb4624692810500be33423aad1930eaa20343fe833f2429486634785490da5485665a86b88dc71b8c6bc815b242a356a90bcdf908aa381290ac15301f23642904c6ab16491b8e1ac86e306a248228c9c33f23260d44371832f056a4826904823f0d661ad4905c2391ae91b8e1a8920b06b20d54907823f0cd21acc371838324262d1a371c6630cd21acc101821105d21aac6c28b47171e0a8c37185c3170d483e11f86630cd235c41248cfd059a483c909c1d505d1484611f86b3034e0b1c6018d2523120e12907c6b3168e2ad41c282c723123492906c3510706080c16c8d72a4170d641a8920986aa481e0ad86690d660bac5a3920582a60e128c9c33f23260cb28fed1890711464e8c991fd02ba33448b38cfd049209146b8820f1aed480e1208d70a3fb08fc6bc8cdf02b6356c8fe8d0b2362470c09f8d3501e236428fec249048a36b41078de4a327464c6bc91fd23ff054c6c851fd82b6477607b8d5aa3871ad405a81410249464e0ae816102ae352c07b8d6e90570ad41ac832a8dd71bac3aa480b901a202c89d4829a2d60a2c33786690d66461c8c9916d000e09f48fe896b12e220ac41491dd0c1a185c2db85bf12ea439c33c868912de15fc8ff91c302ba48028e1c297013e028c8e152019aea17946bf51ff92d61ad44b086bd0cc619c42718061059a00e401e895d09720cf41588967090242b28fec28b2326001c8c381e503e207e46d3919d19b147ee0f28dc6a32b07946b950b9a17233428c9d187051619a4338816102ca055c1c491950b62169427291fb232647f44b5854d12d147f60fd837b1b4547ee4b18a5514a615348f9c1fb1c65461e14586b5230e47cc8fcc66923ef058417651f587b237728f9c28b230a47c635a81d506cd47be07b8cda9b8b115c2298dc4a3db47b48f78cf7025233f28f7c133025634928f6cd291ade04bc67f51eb814633fa8eccd2d01e23542680d1d91a0234128f4c0f71abd479e3598ddb21ce376236fc0930dee1b7c391919ea3cb1acc20991d10832009c03b51e3830e07428f0c04f039d477e3f58722a3bb1acc337866912e216dc2eb860d12e5476e0ee81e719ad476612682451b51475e3598ce521ce338a6e2cdc721ce371237fc04d01261bfc07451d5901a1d528e9c6690d6619bc87385bea3a31acc87384131a2210bc70a51cf8146027c66a4d01848234028e6c66f0cd216da8adc2f5146d1bbe3fd86ee852f456c14b50ad8cbe1ae485687e2a397471c36951c98cf244ec8e3c6b9215a202a8e2d0970f6d470e8638cd4a383434c2ca480390061ae28dfc041010146f6036804f030e467c11487210ff61cba396c72d0e4546ee0be8388a3730ebc86a51b7825646d6049807723671bcc3fc86eca36300dc04051af80be46b635e80370072)) (q (ReplayFast.packedGroup 6 0x352c0b28d5b03c2354491e8d57064a1bc4035828502b2353c04e804b24c235b433786690d6608b439785bf0ff6439c37a8d6108aa024a930c16301fa355430781e71ab207bc6b5924503c2354491e92611aad49163599244a4c319bc33486b31ada16fc2f290e71ac1183e07e816302ca356c0ac8d4f06e6183a8d1c4490125183e07e81631aaa1bc40b28d5b050a012c30781ca8de31acc35a8181030e08f46ab460f809603f40b181651ab621b46a58d5502b2353c04e91a300d60a1433482ef0d661c9c38f87a90ff21bec3a086f1249e0e1c14d92090c42183c30f8d6c8de3058c07e81591a9e02744368d4b00d635540b28d5b050a012c39387a90df6024c39187eb0e621bc433786690d6649846ab8187064a08b430b8d6d0c3e18e431d85bb1aca439c2248d60a4c321b40b18d4b00d605646a7809d0d661ad411c9247047e009c67c51a380d60a1435986b523461c9c38f87230f521fe43f586fb0e821d74049835d064a355c11e8239004208fc20b82951ac2356422a844924c14a8e39387a90e0603a42a4854d251205ec5ba52a18d66115422c9262a53f08fc11c50dd8d66187c31090dd039d4a76143804b013e45ee8bd8092a53709e4359861f0c42072c86ed0dd05354a6611e8d8ca52f05640b28d908fcb20043f2865ea52b38040ab8da0a5271ad4948c355131d4a3e11f8226a51b190c155528b9b0605646b7526586ae4992944c6b516820d645cc5287864a0d72942c6b30bae187a908c6b30d6a06040c39210a50710e40414027804e04ac03a486d81fa21b2940c28104ee379293fccff238634a293ec45108aa385c2d88e36a4f738dc93cc5e51c4537163598dc4a4ef0a246f1527586ea0a6a934c2db1bf136be02986b31b66439c20b83991b5d462e3598df921ce105c6fb838b2315496e16d8e04a45b03dc6d2486d90da043c8c3815b1aaa460c6ab92531ac217949168d6ca4a71acc87384171abe48be1cc83d31ab948b62d885a51ad60f7c6af51e386d20aaa436c15302be05740ad804b10da48b46a78d5b1ad202741429257245e496c04986f70fd61c8c8d181e11aa248f48f18d56a3471acc35a915f0392468c6ab522f82b605749168d5b050a054c6a7809d10da19a40e382ef00960e1c6ac81e706ea219c692522d82a6014c934922d013a473c6c7522da4d2054c91681e701ee363a916c86d02a6057c0ad804b0d6a494c142922d01ee34a46d091c3016a33fc0928069024e49cc39387a9245d49ce35986b522be07248d18d8ca4d3054c0af926924e303dc6d0526fa346377a936c0f31a5149ae22d9152a4d3494c07b92688e5b1cb40e7526982a61acc3668da50c3e18ec93383f11b35499e6d186391b49499635a83551661498e6cb90e71b2949763668de2a4ab1f443af486da4aa054c0ae815b00961ad46a78d5b013a0a1492e8387249e079c1ba8d2506b221b2692c15b02a6353c0ae8d5b06ea057c6b4925701261bcc3fc874105361884692525d82b6057c6b4925702ba356c14281531a9e0274087918700961acc35a925b01261bcc3fc86ed24ba33e4013922d1a4602d4092812700ee01d420c823f082645ac6b08d57083a1794930cd65244e35b292fc23f054949760ad81531a9e470c0808d22a4b701b40348d5724b3491c67c52578d66114c22b8d6121ce357a92ac15302ba0b8c928525382ba054c928c0f71b21493e6f282e31ab149368ff8b9ea2e3005404991710db11cce37d82270f521cca925c6b30d6a36ac8b98dd2a49349246c3523d831e48f2924c3251bc5490e0359242a48f1acc35a825d0471491631c861ea4870d7408b87610f521c228d9d1b30125490637a8092a47f374c1928de4a47b1acc35a825b047548b6079922ca47719bc33486b323ed48e61928116a46f0c94113523589061514296523380da089a918c6b30d6a0d0c19d8ac8a45f1bec3788093089a114c22b91e51b2d1d5e4008756a45b04046a7522b8cd20ba28c3c05b230d48a613282a4a37f09948df521b81862392903c0c1018a24ca696c169070934960ad86b302be187c168cd690d9a35b2167c2d1059e0d6490342d185a2486c6968d2502b603f46914d2d820a0b46168921b19a2332c0ad80f5199d0b4690d918703b61af433186b30ce2017401d803d05a212e45c38ab516c6068c0628d2ca44b005c01b81510249486e90386b5177202d4092813d23fe48241a883849773461c0ed806500b63342167d20723fe48241a886b30d6a2ecc90d82cf1a9605540b18d830d9a151c6c38bb90d7a1acc9128386a44f18ec30f42cfa4361acc35a920723fe48241a8815b059e242c092815f02a6005c05a8d69070e353c69186cd026635b467c861f05420202167c15b24361acc35a8bb3240e47fc90483510d7a0b3c09e838702be35a436685471ada2ee4912c61f0c7615e2167c6b50d66198c91282cf1591489635986b5166a0bcc8c3521b8d661ad459a82db240d1ba63748792a40f481c3599225230e076c331921b156a0b34167804502ba453c8ca8d731aee07ac85e8cd0a4370c2c8c35207a44a486c9038d78a44b0bfc8c35221901e1e7e400879ea4370c448c3d18724421b8c07e80f52435461e0a991868fe31fcc3f85221a30e1acc35a86e3135e19a4910919306b2267c911c15505d548860ab9186a41f1bec04951939af2) (q (ReplayFast.packedGroup 6 0x24c37c87d10ebe496c1ae41f7809621b40138109000e460c04e837103ed371635986cd00ee05646cb90e7082e36541cc92a880ef1acc03b43958d664a8422d845902b246921c9d0e71c4507de8c1918d252e36446bc8cbf1c0a3754700815503ee356c04980af0dea1fec383877b04521794293840d0726046408e8395068e1b1c19390ac845307dc04986f70fd61dbc8c54029804e460c6ea886d231a012c3598029030a0054114838b0bca48726e1c1631b4f03dc6ab4b9ba356386c2288e268de338040b18d5a8c1f1bcc049429b80a6377c0b191ef1aad079e700816323b907861ba832514790276940827b1ba9025604982970de61fe43a092751baa09046d6402790da012c35e86b30d6a183c378816102aa009c30f8621012a07846b98d8b1b8237346e2806b013a024c37987f90e82079c1c38dbf06ea49d414c81fd047e373c11c86371b7a15e46e483250ab62e6a0f3c1e10d66009c30f92450c76373c1f88dc883c3025435980270de20554307886d00961ad46d381e11b063684035809d03ce370c0f78def06ea4a6c0c08187053507be359861f0cde19a4922863b0b7638ac87384491c45079e0f080270c1e079c0f78def248a38ca6e1c0930dee1fac39186b30d6a45ec8cf926e853708f46ef41e1812a1acc378815510da012c35a81e1053635bc04e8db90dbe08f40108181082e45ec0378d7e8dbf463436f8d749b731acc229845723410a6e0f080950d66009c30f86f102aa012c035829b0e3e36e48bd845308ae498a6dcc09f0142363c31d8d9a8e3f1acc35a8181030e4a6214dc06b03c2369c04a86b3004e187c025866f0cd21ad404e829b0b8216ec1e190e70e3e06040078187047a479c229852701261bd437b87fb0fd61c1c391811d06b2073a38fc62122f6072c22684530e3e38743fc863b0e8249d46f4429b813a01ac0f08da7012a1acc013861f00960a6c0c1917b089a37ac922863b1c590a6e04e806b03c2369c04a86b3004e187c31086f102aa183c0258db91bd6370c049837522b20a6a6f5c6b30d6a114c22b8deb06ea4a6c0c08187047a479a6f5cdf10b46379a0f0cda703ce07840f78dc390da009c94e86f102aa182c359861f1b8637aa94ecd77248a36126f5d2671b1d370e35980270c3e1bc40aa860f1b7237c42d186371bce0f646f54db98d66187c35e866f0cd21ad4922863b0b7636e42bc8e2d21ce48f42ad8e251bc2149c1928bb09b4f025401386f102aa058430780fd0096464c6c892111c0201ac04e81f722f6079c0f78de5248a380a0fbc6b308a6115c6fc90e71bed025635980270c3e1bc40aa81610c1e03f443686bd0d6a07dc142827904fe464c6c88e011baa379411c9245248e18ec14f8e03029a342c2bc8dfb03de02520fbc6b3004e187c378815502c2183c43686bd0d6a35cc6c58dc11b9a0a0413d8dbd1b7e08e49229247247a18ec14f8dcf029a340c6d385791b9207dc04ac12b0ab622ba013c6f102c2009c02bc057050e0a246e040579ba20a1470240278de2055401381091b49009e04a86f102c2183c43686b3004e37347008d8300ae377c1928dc308aa11648d2d1a51c45370e02b8ddf030e21b46c1806b00961acc04986f50ff61cbc11685e500ef388c87384171c2e0e641e98e0e80af21b46c1806b00961acc35a823d004206040c784171b6e388c0f0845522f5009e04a86f102c2009c02b8dc300ee4a9494e81e703c2492a952c1610d9a484294ec45b00964796035917a9b871bc40b0886d0d9a35e202bc02708b621b403680571ae635dc0c381e72539009e22d809510da1acc01391871ae6370c90090e7082e35f46bdc39907a635ea6e1c86d00961acc35a823d248e48f40c08cfd1ae201a40f0917a804f1bc40aa8161004e1b346c8402788b60254025806b0126015c37987f90dda1bc40b086cd00d61acc35a8dd50472491c11f80271a1501de3668dc080af116c04a804b00d6024c37b87eb0e461bd43fd877b0de61fe437686f102aa058435992a521ce104c20b8419254e0e6422e9165255601dc02b8d110256479203bc06b1b86340c015812b00ed015e035804b233e015c1e991b71a1d4aae6ca92a987a6364a953c6f10d66058422d804b00d6024c37a87fb0ef64a9487386cd1bf60f646fb52a580d6116c35986b50d9a32fc6fc85270bca2ecc930c40d063e0c9c92cc6c724c1494e35986b524a6364292bc5e517650256378815502c2183c43686b30d6a027404f8095014235bc6c88da11b4a363c67f8d9b248e45946c692539b2e0c942f2852717651bc630780fd10da012c35986b51a9635546b4806b0de2495c9298d57047a063c6a881e1254a35b4143917b013e025492c8d58a54b03f44368d4b0c1e35a435986b524a6355c11e8021082e35842938d55031e35440f0823924ae1bc4035804b0d7a187c953917b050a09e46ad8d5902ae18ec14f8d4f1aca15e42ad89f0a4a703f43078d6924ae3554378886d1a9601ac02586b304fe494c6b6861f254a072c39387a90df6024c953c09f0142356431d8d64a54b079c0f78d59248a35aa929c0fd1aaa09fc3078d6924ae21b46a5806b1966012c35986b524a6358429385e517661b1c366831f064e356c0ab8d4f013a024c37a87fb0ef61034930c393072a42b2307c0fd02c6355430781e71ab207bc6b5924510da) (ReplayFast.packedGroup 6 0x1af419283d3022e003c0578227047e0f7c1ee83d9015238b47148d651c160a9c0b185d70af22ebc0568d3c975f12bc291407790da009c8c1918d1b8a012c3a38d5d01261bd43fd872f0e0e049c5d7807723da368c19283d3023a003c05682271a7208fc708c0430101368e6c681291a5d01de5d78127005621b40139183231a371402587471aba024c37c87d10ebe1bd43fd872f0e0e07dc6f3832500ee04746d1800f1966089c11f808107b234525d7c027230621b48c687471aba371402580930dea1fec397811503ee1be43e8875f005601dc6d18127175e058c70891a124da353a8d0c12901ee348a708c86d004e460c8c6915301ee33fc6c68e111b11454e6ab8cf91aa238468aa8e0f830a4a3a6d1c12b1b1a36240c28249044d2ebe0fb87471b8a21b40139183231a012c6ae80930df21f443af802b022a01dc093835102ce2ebc094812b1b4635243668d429b47198c0598cb3059a035a6c9c6b30826020c68985271a3532ce023803f07a6343a5d7c02723061d1c1a886b31b4a36346d083d324a6364c14dc399082d01de01391831aba0d441e186bd0cde19a40c6820303b216d416a835d06d20aac2eb82eb02c603b42bc852107ba0f64714402b804e460c3a3829b0e8e00ac8c3886d004e460c8c68dc50096357404986f50ff61cbc1928077044e08fc5d7407780ee1d1c0159187064a21b40139183231a37140258d5d01261be43e8875f078607dc0c08cb307be02a2659d1831aba19bc33481d90b6a0b5432191e306b92ebe03b8747004e0f0c0fb866f0cd20f7c05482a70edf190c2da40a9841604246d140778e8e00ac8c3832510da009c8c1918d1b8a012c6ae80930dea1fec3bd872f0e0e05540ac80a900ee383c6b48e371c460e3c05785e5022e08ac2048127047e106403980871a3502a60ac81550e8e00ac8c3832510da009c8c1918d1b8a012c6ae80930dea1fec38386d901520094023804900860e2c3668e271ada36ec1c880af030a00521c5cd691a86346c057812f022d02a60ac87470056461c192886d004e460c8c68dc50096357404986f50ff61dec397870701520604116927b175e0e4470340a982b21d1c0159187064a0e2c4368027230646346e2804b1aba024c37a87fb0e0e008c054811d1c221d1c0159187064a21b40139183231a37140258d5d01261bd43fd87070716008c0548117024e4a0c3bd872f0ede388c68d839122a50e2e3a3802b230e21b40139183231a37140258d5d01261bd43fd877b0e5e1c1c1e1866f0ce2006c1c583a91bce0c945d7876f196605540ac8d691982388c05785e5022e0474116822b069a14a43649191831606248564cb3864a21b40139183231a012c04986f50ff61cbc38386b30d6a32cc0b18cc11c4646846d04cb3864a21b40139183231a012c04986f50ff61cbc38386b30d6a46446b08d4f196646862f28bb3045a1b24294800f0316062408b812d21594646192886d004e460c8c6804b01261bd43fd877b0e5e1c1c0578117024e4a0c07b8cff1b2e454e2f2822b00e610225d7c325078619a435a86710a86454c0aa84e50d9a35b471384c10a4e2eba8c3c027230621b48c3918ba402361a8a9c35122a6049c941918b0256494c6d2518b9a26348429391598bca10328a9c325023638462938e078d9a389a6f3c02723061d1c14dcde31bce0a6a6f5c323063a42b26e1c0272306370a14dcd8d0d9a0a6a6f3c1591b9f1b346ef4d5d850249da015c02723061acc1fe84130856459420c802b07a6375a015c747005601de1e986cd1c2100ae015815900ed00ae95482811b8a21b40139183231a012c6ae81631b06383c0158d1a9abb0a046e2886d004e460c8c6804b01ee357467c8d4b005700ac8db4dc58e8e116422b876f9c6e05640b18da501ee35b23a3c1f70d66187c31d80270b4a0f7c1ec8e2c852f03f46a741fda52e4a520fbc1f703fa37940ab8161052e363a0fec02703ee07f43a38df30b4a16c46f883df1bcd07f6013918303ee374c140886d1aee0c9465e918d00961acc35a80930dea1fec383872f03fa379c8738de90b6237cc2f28bb3045a08ac3648529001e062c0c48117069a42b2009c281064a0044009811d080a08b20fec1f703fa0f7c6f841fd83ee009c2d28df303fa363c3668def02c60a5e07b8d5883fb05643668dee83ef21b40139183231a012c35d86b303ee187c2d285b10c42193422e8dc504f6373c0aa81591bd6024c37b87eb0ede07f41ef8e331ad646442608e25078e0e2c20b41fd90da009c8c1918d04f6012c04986f50ff61c1c6be8e171bb2357c70c8325015e07f408e82970a4e09148e88e129bd71aec3268deb1c2e38642298e13216a0fac7034deb88ae0f7c7194dcf83ee009c2d285b10212373a6e2c1f7004e16c42d281091b8a373e6d183df1b2937160fb80270b6216940ab8e0307be37da0fbc10910da009c8c1918d0096001c04e81f7252e36446bc8cbf1c0a37547008155072a356c04980af0dea08a43fd85e50a4e1c1c3bd9261023907de0fb80272306001c04e810910da1acc35a8dcf072a37ac6b78d8d070e0c945cf85e51b890e5622a83949bd705640aa8109004e001c8c1809d03ee373c436918d0096024c37c87d10ebe1b349458ddf1ad20c9416d835c9b9f21b40139183231a012c6d2924902aa05646b68e3722a6)))) (q (q (ReplayFast.packedGroup 6 0x1acc35a80ad05a20ffc87382838506485c1928bb30c2e48b21ffce1b1b2a2e6c227812b23a10b460568077004e00a4008816503ce058c04881f710da460c8c6804b0d66024c37a87fb0e0e1cbc3bd83ff05a2439c20580af023a0c94928440b9ab63584009915885a337dc19286f0815b0e4c0084077804e00442d8820a802300a40139183015a00440f3816105a10046056802703ee00a414b809110da460c8c6804b012601dc37a87fb0ef61cbc383918d0d66102c08d811900220a6c1928df71c0a439c8ac8df888171acc093829b07fe1b6c6fb8d9121ce04a40958df91a6a342c2f2803f0816106404146db8d661ad419286f11766439c366927887ff36947029157064a08fc08e800f044d0a6e69e8dd482271bf40494091805207dc43680272306463402586b3012205540ab81590152079c0158297064a024c37a87fb0e0e1cbc056811321ce04440fe829b015e045a14dc29b072b1b34711429b864a17942938529045608b466086c9069a46420fecd690a4e3582088ce370a4e0442089ce1b0d9a385a048c029004e1acc0fe816502c6079c048820b21ce16c414180f702250a0e6b684551ac1082e0b1820a83cf079c14082831bee16c470241e7a30637546ec85b11ab9024604881fd02c60594014886d004e460c8c6804b0d66024c37a87fb0e0e1cbc14d90e70b620e4c0f38117001e02bc116918f1ad9079e0fe839302ca150c19281e71b210e4e01391831b86363214dcd5f1bb237dc0579238812307f40b1829b07260244089c3951b490246013918300521d1c0fb886d231a012c0958091089e11548e886da812304ac0488113022a1acc35a811122ae3484224840307fe08fc1328e2f174e08ac6dd91810e621fac36e4747a3ce11546f1429b83fa058c0b2802723060e4c14d838b9aba0e2a14dc1fd02c60e4c08a8127005207dc43680272306463402586b301261bd43fd87070e5e1dec14d86f121ce1d1c6d292971b2e004c2f2840904561064039823f010e33fa3a3c115024e058c0fb886d004e460c8c68129025603dc6918cf9237e454a378c1271b2a04a40958d3b1a2246fc8aa8e0f1b610a6e0139183053507f60fe86f124e235a2378c1fd0d66149c10590e71b2e1b6e07b8d60841700a41054393804e00a42d8820ba3d236520fec02703ee00a414b9183005621b48c6804b0d66058405483250502024c10586f50ff61c1c39780ad022e003c11681fd1c2e38dc873927883fb00a40fe42978d6608a49358e1724fa0e4a114c6b30c3e16c431d8e17089a3852105c127004e460c014802b02c202a4140832510da463402586b301261bd43fd872f015a082c70b8e371b42439c094812b1c46350c68d85e522aa08fc115420b815207f629386cd02231acc8a840ad805207dc01386b30c3e16942d8863b1c320fc470a40a98d6637dc70090e70a4e37e2015d1e70a4e377a014c0a900561d1c01391830d661ad40fe8111052e2ecc01481651baa381410585e51bf100a60fe81110d661ad414b8bb3045237143a383c303ee21b40139183231a012c337866902ce02b48b680930c1a1b6c5da80290b6a02bc32183d91ac91b660578d56852f0a5c0fec22900561d1c1e18027230619a4359867102d2055c0ac81fd1baa38141058d5b09ca13046fc85e50a4e31b2088c111045200ac6e2874710da009c8c1918d00960a5c36d80930db202b61e186690d6619c42728167015a45b236dc22910da009c8c1918d0dea1fec3838119015e04246a746d982ca0e2e6ea82831c090b468b682830537369c6c6429780560a5c2a1816503ce4a5a14bc229052e03dc11486b31ad2149c6b0922f082d08a60158dc50e8e21b40139183231a012c07181610de23754702828301261bd43fd877b04161b6c6fc420b80561acc20b83d3073237d2088c02b0e8e0f0c43680272306463402586690d6619c408a8111005205a40aa815702b207f46ad84e51baa3814260828318da179411440ad8506355c6ef84c10c3231b2014c02900ef058408482968053049c0158dc50e8e07dc4368027230646340258dd51c0a364414181290256024c69a8d0b0dea46fc8aa87fb1b5a08fc36c872f005100ae6e2874703ee21b40139183231a012c1a88d5d01261bd43fd87070e5e00ac054807702aa056414d820b05a2045c69e800f015a02bc1138d23047e2ebc8c48d51049233e2168c02723060c948fa429ba31a0a6c08e80af05a10a6e92483251b9d082e093886d004e460c8c68dc500961d1c6ae8093015201dc0ac815500561bd43fd872f0e0e07dc08a8d3d04160a6c659838b1a1e08fc6bd4d0f8d7a1aec3598081010e006c0218417087932ce8df838b87161b34690429b80e204bc1c586cd1a91082e013886d230646340fb8dc50e8e35740258093015201dc0aa81591a7a0f4c01586f50ff61cbc1a886bd0d761acc5d7820b1966364c6bd823f22aa343c14d84429af721b40139183231a089c11581851b7617946d7420b804e07dc3a38351230602a403b8155175e00ac35d807104e635ec0bd82a50552082c3224d7b878602a403b815502b20f4c338866909ca00ac1ee83d91c52382c257851a9a7b373c6f14baf8cd2080c175914e81531d1c43686b3230e35ec20b40779bce01dc015886d004e460c8c68dc500961d1c6ae80930dea1fec397870703ee) (q (ReplayFast.packedGroup 6 0x7440ac85b70e4e190c3d48d43241d07be0158111072a389a088c02b00ae1af433786690d661ad408882ef03de0564204923d248e08f40a686fd00d600443598cd9199e33cc66a8cd7198a013c1718455005a04ac04b88f9236e1004479440983de0564334811105de00ac204916716612ec62f2924c966319a417786bd0d661ad40a68b31064a2ec42f291ff070a2e7a5d8c6b51ba236946908d6d05c62e9609588ea96631acc35a8de3197636f46828d571b1a0b8c09588f311d60a0c47c41ef8cd20444177802b03ee0f0c33786b30d6a07bc11e8e190dfb36c42db41ef9a7a0c946b481ee822300ac0fb83c30d661ad40aa81631c3246bc02f8019006e08f435a8d3d064a044437e86cd120a364c6d241118d661ad429381111b42346c2f2812b121507be35986b5166a2cc42f28110805707dc03586690d661b64922861f0056371c712804f050a07bc1778d61015e0b8c5d28325030e1b6c0e88e230e4e1c8c0ac87a90fd6365c384875d022e05ac9434ba58d661ad46ed8bb50472078c150829f2526264236dc2e3015e0a1402786b5064a061c59881d10a9a37cc39341ef9c3a0f8c1f68e091c3e0e5c26983ca80571acc30f92450db21af433486bb0d6a2ec4177802b247a491c11c844305420a7c43681ef02b2053436d8dc305c6353c6b58cf91aa2352409581e306a6229a36dc86d064e045471441ef8a4e491436c806b1b6e2e9468d8dcf03de37347158e3303c60134142809b0db500ae3348bb105de1acc30f86d900d60044658802b02b2059c6b283251c0a355466c8dc91b16013405780370892029404986f50ff61c1c08b81271a1e0a7c0304e0582b20b640c3804f0d661b6435e86bb0d6a0c9c59a8b3103a210f4201872700861ea437d809300be348a6b2c15900d6004466d8ddd1b1a36f46ab80370892029402782e31c0a1b6a0b3c6bd0d761ad4221814d02ce0c941938d4905c637246c591511a05352635a8d4f1aca454467c41679bba36346de8d051aae107409582e311dd00ae3348bb105de1b640fb83c30022059c0158d4910da459c85c4d498d66187c36c81770542343a015c6bd0d762e94221802b064a0b6c193402b9bba36f4682802b083a0b8c5a84bb18d66187c36c86b502aa058c5d8923d248e08e411e829f00320184035801119b233146768ce919aa348c66b804f050a114c20e8e2c9763058c36c815503ee0f0c0358cb124562ec48a98dcd030e35228a9c1550a4e0e144364d49809e058c0aa92450db207bc6d08e2b1a9238ca5d8c6bd0af21ad46ee8d8d0056377c2ad8b7506b22ec28a8c12b083a2402717c6bd0af2004435a90b919da33a466a855b17610c9e35986b5166a2cc42008b2a83ef19a419381f6872b058c1ca43ff864a0ffa204c01119b60c942044e2d805a46da6d8c0191b61369e33786691b4d1b2624190b086470c8c18e86c9215938a635a88eb06aa23b270cc01119e6383e3668cec974b1aec35e84430d6a07f46b28cf9083a2e941ac8b5080f346cc03c4e0b8022337c1e186b30152018401c8037235a47b44a14e0583b601826f9c7a90e0603a26f3c2d91b8535a66e786fd0d9a35a26e7c52703fa0b8c6e64dc591d60d5c47f4dc385b635526d8c21500c1102600886b30d6a3364667840919e536be01b8da780c2368e10a85b685070c8c18e85290d920a0a65cc6cb06360c8465c472d8cd20bbc00886b519b2333c66f90b90e59364e0958d209af7462c5dc4d6985b237426aece071c4535260f680a522f5350e70e80a51b2d34ee6fd80a51b21348e0088cd5014a33a2658ccb1050209fc6e04cb199623752689cdfb1bee0f5c7014d1188a2487a659ccb31ad932fe6f48dd30bca37ca65cc52521590276940809d1ba532ce2f28d5699630a146de4bb59bb648f46d94baf86ea2e625d3d22b070621b693292888e8f0dd4944472d864a0b8c59842978d761acc14b46fd8d661ad470b8ddf1c6e439c19292571c451bc61c89158844b117435e81690ab615e411246dd9b220a046c642258d661ad45d88c89044a0d6c6ea46db8e5a024a36cc6b3244d112e3b6840b8ff61dea204c2e307ff179459a439382b2363a193c66f0cd21acc19340138e0e1cbc3bd8012852f0e4c30f418b86ea2e7a0c4c06b052d004e192828100d614a400985e5081208b41158419001e06140c58189047e1b2408b8127069a01cc8568cb11972010404443938b4a1932193c61f0c7216ea168c2d11c26376422480291c290b461e184510896376c0148e1c853709ec1428dbe852f02bc17186fe8507178c856420b847e08ec0c0917a83ef19bc2df41e7a2da38120f0cd1304e202b612281e0812309044144077847a008420b40298cde19a435991830c3e18dc2dd401180b20042013cddf1a0a377429391651bb50046013886d0d6600a40088d7d21ce16c48c34011805207dc4368027230646340258091002205540ab815903ce0a5c04986f50ff61c1c397877b015a16c403b811905a21b6203bc6b3015a439c14d8077081602bc08e8341064a0c9c65f8e011bf249648ac40779ada01dc70240ad9abe37646fb8077815e0c9408e4011812200a443680272306463402586b30d6a00440b2816303ce01dc056820b21ce0e4c16887070ff61bd4141809285a3046408d80af064a356a056c0770022058c0b280910052) (ReplayFast.packedGroup 6 0x28c0568d7b1b0e1154014820b22b902b60518d7906ea35cc0278bb9015a100c3a3802905aa4372056c06f015a028c02780930de61fe43a083750d661ad493a8299047e482c0f48d85002233445dc86b5044609145d0822719f9073e359861e8053004466881dd03d235c42718d84804f00ac0138df9045a0564014801119be198c3348e010a4e4734174838309c61b5c6d682cd1a6a0b1c55782fb15a900a60ac801119be37946e086b30d6a380419381ef1baa00a411e85a30032063c0e741ef9b82004466f83ff013207ba1ffc18703ca114c13c804f23c90c9e0f28e0104f2013c0358dfb106a1bdc3f5872302aa356c16e921103910a0e01e805e845b009c01582831b2201ac6f280a31b82013c13c92170022337c8e684e3045a36b40c1917a850737946c88dc106f6079490880a3009e4a6a116c01119be076c0ee8061007636b2056c6b30c42187a013c0ad02b2009a0c4c355064d044635986b5064a2ec2013c0271aba0624013802b0cd208b45da81111b9a3304174837105b20a0a0f1c0111c1d06260158382815b009c015829b00d619a435986b5070e02b46e38de91c4e365c02783750146381c711816305de358490482e316520c9430b860d1bb64a7c14c40ad80560e1c01386690d661ad40f1816305de062411c823d031609840568d8b196e363c6d28d4f05c60dc414140ad847e19a4177886d053601ac05683750146482420183ff0e5a355402685288e5b482402785298c1a0a621ffcdd11b76013c0ee915c850721b429486b5050648220c4c66905de0e1c14d86b30d6a1b7c0c48d8b1b1a36946a782e307fd0626436852900d61ad41ba80a32412100c659804d01261be43e8875f0e5a17942f18cbb1b7a0b8c0c48b290d1e37aa396cdd11bc60b8c94346df8d661ad465f923f2499078e01581e317691b6e35986b517322e7c29383238bca38da0f0c1e1006e1cca141c5e306462ca20f1c02b004e078c8b38e18845b044471b41e3870e1af40a681e3022236820f1c6b30d6a0dd40f181111982346c0fbc12b122e23fc141891c83c738dc69085270256245a0c5c6bb0d661ad48ba823882cf004435986b519e6336c66a85e5064a062a013c02b0d66009c35a823d031e059c0c08019053619a40aa82ef015a017c0ac81550022336485c8ced23b6333c0279265039602bc17192a282cf00ac35980270d6a08f40c781810032187c056816719fe073e10c806082cf004466c8cd5239e476c0278375253502b600c801100be3372013c02b0cd2009c6e38ddb015a05540ac82ef1ac21b6c71140ad9bb6061c0278de900223394359861f070e365c1ba80a303c24a6c11381e91c49009e359861f005619a4013815502b20bbc056816722ce1cb20b3c15902aa0a6c0088cdb1ba636f46ef8d57044e013c29380af05c6378493292a303d2073a056c02b03ee078c67c40278d66187c0158669070e009c0b182ef015a059c192916700221ad466c8cdd19aa333c1ba82e31651089e01b8cfe82cf058c359861f0536359431b86de815b00ac1c386690d66187c013816305de21b414d806b0d7a1aec35a8271029a059c31b86df064a2cdc1138d8b015a340a113c04f030e089c8cf81d103d20b8c6b54227830e013c39387230f521fac37d8731045a089c201824523d6024a59bc66905de1ad46df8d8f249e2e9468346df8536374c6de8d8d1aae3784027837501460b8c0f490dc88131aec138801119b6102466e402780560e1c35d8b37175e00dc67f864d004e1b7a67fc5d900c1290e1b88b28906b029c22680928e67004402f8ce483c3376c6f486bb0d6a07820f1c32500560a6c03586bb0d661ad413881e3048a026452188351492149c2018dcd0126061c3994cf982b22ed2204c0110d6a33540568cc4804f013c0158387053601ac35986b5175e009c1928bb5174e149c6d0837501462e7c20180930df21f443af8408976b04446f7402780e211740138ba6975f1af435d86b504e205345d78325176a33e42938da1015a346a67cc6b51732290c1ba824519fd2ed635a8d8f1a0e37bc095852712092ebe6e98d051b1a377c09583750a4e245a59bc0110d6a336c66e8cd521720c945d746fd86022e8a36fc1111b99102616c928683ef04446ef41e39a3604462938ba68057004435986b5005635e466881111af608f400c805e822335cc142804f1afe01bc14586b30d6a1b6494e8d810892044491e9247047a35c467e818103c607da088cd7f0db23604224828b253a35cc0088cd10222026c8b38cfc82230a1402780a983da1b7a015c0110cde19a435986b50056337c08880a9081237520fbc09b22f502a6015811103ce37046fc801119be07dc1e1866f0cd2179437e82ef1ab602a40ac92971b5e1af43598d0b029a04ac598c2dd11f123ce6fd8df90d7a1aec3598d0b0886053420e812b124d02a66ad86b301520b745bc46fd8022337c337866902aa058c6d18e0a822300ac0088cdf0d661ad430f8111047208f414f839580320182088ccb10056491470186d91bf637046fc801119be04440f7d1671a1504462249211009e01ac04d81ed22f5015e8a58df48057004433786690d661ad40158057022233946e381ef05de358417183951bb6102637e823c872b371c0278e2700d619bc33486b30d6a0c940c38b350d9a185c3068e23166e))) (q (ReplayFast.packedGroup 6 0x198c1668325012a00ac35a8db702230dc41208a3c812b37bc015c5270055023602b83250026001401391830cd21ad404a815505d6023436f81e90222078c6b041e98d6a35b41b882db1651023633486b505d621b42d2815903fa02346f481e3a4d2290a046c6b50a4e02346f791f3131d0256009838280c3015c1928013000a004435a8cdd070601841b88b9880c300448634057804e460c009809d231a004435d8cdb1ba6376c02b81db040a0e0c137837122ce34146808099241a295441b840322b9015e01380050cd2015c008918300c2336a009c027000a004c04a81e18412019204ac01119e605640f14013804e00140098028811b0b6c0fe4013841219a400980578032488c0ec402b8d6a2e645db8309158500a62d8801119c61b6467485a50055004e1048060800b009c8c1918d00221aec35980050026337c6fc8de51baa00a40f385e500ae018401c803b006e46b41378d0123da233202bc1e7230637546f2801119be1aec359820d040a191c7018dad04de18941208a9e805337946c880a30022337c8c1809d0d6616c46888df700a20a5c30f86210c6e380c1e88df5007a01840ed82050129004e0028387004e460c008801319ca07846cb4013804e00141c380130052023402b4167831a06fa02bc387230602748c686bb1ba6378c6c6845501460dd402b803700c2076c10682050c8e3784312887d0129015e6c68cbb0d7a1acc35a814d03ee3412014c027000a0e1c0099183013a463435985b10052187c310863700ae0236192808d00bd047605180971a0d023635e86bb0d661ad401c8037235a00f48f68445120a242c200890080af374c6c682d11bb23784051805101261bcc3fc874124ea076c0f9919d1b5100a60138005052d004e8c180110d661ad466d8cdd19aa1024192816706ea16c45cf8b99052e187c67184010c6e2e4c678843907a23382002c027002219bc3348029000a004c66f8209011a004c6fc80272306375400281e70bca004466f82091b2245bc4794013800a00a401380110cde19a40098ce504120234014801303de00446728027000a389c8c18ddb0716463435d811d1c3a350c322844f0126015c0f441ef809a058c6b041e984121bd437c87fb0fa21cbc3af923703de497a02bd1831bb6004467281851b6600ec67f4013800a00a40139183231a19bc3348057041207a41058013011b08943b7811c80270c94046918307161acc35a811d0c42089c2f28bb300261fec3e7861a844f45a46d2420b8412460c6c6809722de34120f4c02723064634014800500ae08240f482250416190c08e42258d7a1aec030801b006e00f41e584450aa211d2105c66f0cd216d20f4c02723064634014800500ae0e2c35d81e9064a0474322820b0b521acc35a8b9b0126014443885e51c35082e19282090dea1be43fd87d10e5e1d7c0f782a5047e08ac91b818519fe00ec2f28dba83df08241b4928705aa33fc00c81d883d3460c35d8ddd03d2376408e85a90c8907a61049183079a089a08ec209070a0aaa02bd1830716004435986b519e6336c22a85e5064a2ecc43880130ff61bd43b687cf0126348c0b18ccf00ae338c08e80112306336c19285e50b5233c40f481d5070a04420f4c6b50d662f044d785c71779015e22a839100ae0476310861a80af1ad4359887100220f1c25f847b0ad233aa002c0270d661b642d8861f0c72344c01386b30c3e18e42d886d9000a387470983d71c49001601386b30052187c31c85b10db2182c8c1918d00ae08241c282a5041608a4002811d0532366a08ec6d9041245bc1124005864a0a0411f81ef01261bd43fd87070e5e08ac91b800f000a061408e840100f208b40f482999b2a0f5c933422d9b6a099468a42298b62013402881631abd07a6192828103de18840f480930de61bd43fc87fb0f121c1c397822b246e003c08e8117080205bc237420ba306082c6ee4227a296375a112c0a5012e34520f7c451089238520f4c2810412024c37c87d10ebe4a1c16a80ad872a076202bc01119d2338c015c3d719e100a60139183231a0044359802919be37e46ea8d911c02082422985270056079c1c585e51116382c6fb86f10ef61fec37a8093012e45bc685402b9c02114c0088cdf041236448c186d90b6237ec69d8df7044a01441c880930dea1fec3bd84070836015a014c027230600a47118ddb064a381c0088ce50412388c6cb86bd0d6a1b642bc8e1d0ab6017401c8037235a47b44834029804e460c0148385005636846ef832506e61b6a015d25d064a1b3436d83731b4900a60139183231a198c33486b50db200a42d8802b015a07a41048385054a0aac11f86390d56089c0f780a51b1a36841928527176e2e6418989aa844f1ad46cd8e2b1bba149c1928373173107be04986f50ff61cbc38381ef1c660f5c70b41ef8a4e07bc105cdd907ae37820f7c325246e003c08e41e985021b746ef8ddd0a4e0892056c451045100ae35e85790d6a01446ec8e171c2a3654192855b10dd00a60088cdb064a38ba013c02902b200a40138d7f00de00ac6c18d771ae635e43348671015a0e0c1748ba706e20b642a68547167e2d0c2b9815509bd02b66c18d791ae6013c14d8d771b0220d437b87eb0e4635cc6bc919505b24812014c0271ae6013c6bf806f005635e414d8d770d661ad41c38d6f06ea) (q (ReplayFast.packedGroup 6 0x1bc35986b5012a0d9c0b08165002648f4923916b015a08fc15080190c3e369c0088027199d004e00286b5012a05841b3866f0cd21acc009802900562de4016809d000a05843598b7922de00b60088ccf05ba3362015c013177200140b0816506a207f429380f9252900a60098bb9000a1ad404a816506ce055c35e86b3029a00a402b802b0222250a015c00502ca05841a886b303fa149c6e680f1166100a600890b90051004e0028157012a1ad40b0801306ce19bc33486b3013a00140ab8161002645bc0028161005605940ab828b005a35cc6b78d831aea35ec67e827f1b724a7404b80a8805b00140ab80950d6a058400983670cde19a4359802d013b0a8c10a91f6805b025435e800502ae053404e86b502c2004c1b386b3005a17948b6861f054204444828223118d044603391ec805b00b46c640f1a52a04ac68d40ab8a9229f204ec00502ca05841a886bd0d7610040fe8527252a37340c48d1b05ba1b64095844311dd004e0088ccf19b20b740094095a3f20012049c7630ef9015e1518215247500b66de8d05025622b40f681df1bc2138c6d44029802233545dc86bd0d660534662812b1285009e0088cd119aa42e466b8cc5015e00b4095809700ea046437687f90e09004e0088cd919b609fc2f2801319e5001600886690d761ad4002810f02b6009c1c182eb059e00a46728df91bd2358493483711652024c8c18ddb0446015c138826f006e45f2049c0050052024c0a98d96812700a40138de923f6371c1c18669000a056c1758d6124d237e41b886b51652219c026827b10da043c16780a30126376c8b5823f232e153c0af8e228127457c111917e805300140a9802880af1ad4514803186aa289a014c06f000a043c334815b05d60b3c01383830052024c0ed8031232636446f2804d00ae37048c18205013a37546d685e50482079c688919680af0dec0879193009a01bc16786b505ba09e45a08b290806465c11f822322d63752018c09303b60014013802900de043c334815b05d60b3c1c186bb10da100c20080312306081404e826f00ae02540558d891b1a0dc416d8241145102ae026809d021e19a40ad82eb059e0e0c08e91c30155025635a8d8f1ba60b6c04a40ab809a0b6c078405780de056c6a78d5903d20dd40f04031800a043c334815b05d60b3c013838310da100c04981db005201bc35986b50056379c14d8057006206640af80ab0222062c0f1917301e1078e07a8d2881e31ad4051837522ba2ca411180f11a5d062e00286bd0d76470c1418444822321b435a8cbd1b1e492c6f783730bce1494594831b06421b2c85640ab82b6353c6ac80a31a49024e00280270052044400240298cd2056c17583830022337c66e8ccf03c60dc416d80291322460c0f28cd880630e1c0ad802b0cd20bbc03781db021e1b8c14d886d0806101420081e90316363c6c58d8905c61c7c93987270f521bec3708093013249fc055803083170a6c0ad802b023a470c0f7411d823a062c0f983751a0245720f9cd071b56374c124802d00f107be0f780a306ea457411f916b01e247641208d2e83df03c469841e982b6353c6ac8d5101460dd48ae823f048245ac6ab41e380de076c08786e302b600443348cdf19ba333c0a9827b009a0e1c8e78cd500520dd48b59183047e0bbc8ae84030e8d07868c186b300a221e46af85b1196500a60ad801119ba333c66a8375005203c466540298022336c66e8caf0d761ad48e18cc504e209149068a5502be28f42f38cb919d9009e002810f004e07843aa820900510786013800502b6043c33482eb059e07641ca8029804e460c0088ce519b600a42f28cf283130c8c6ef403180620052013c00502a6009a0c3c01f002e0efa056c6b30d6a08f2013c00502b600ac087866905de0b3c00880272326337c6fc8dc1015a076c10a82dd030e45ac14f923a830f01bc6e08cb11baa457c2f2872703ce1ea436c86fb1bf634ec8d140ad8022044466f405780ae21b2013c005004e02b402f411180ba02b601c86bd0d6a489204ac3731652088c51440578802015c16d81891675023601d90bc80af35546a7837305b22cea015c04d009e3552013c15b002233646728ccf050a0b8c0098cf302be383a009c06f009e004435986b50db233a4691844901261bdc3f5872303a206040c3823d19b5001600886630cd21aec35a8027230600145dc8cb51af235fc6688d751af6179c2d88d7d08a2004c6bb802b00ae083410281590d560e0c6b8826f059a360c1b8824100c2284c3658525147a0ac419e90ac80af35dc6bc8669070605541b88d4b05d60b6c0ec8991031a07c46b8402b9aee16c46be80511af2460c6ba8281002233448c68d6f01460dd401581db040a480c8ae402b9af235bc6bb8375070e0044668919d1aee460c6ba86bb1ae209bc120896303e616946c24013800a009c8c18d7b0b6235f436c85a51b020f5c6c24005804e460c00886630cd21aec002801319be37e46ea802b1bca015c10682050d560e0c6d6826f059a0904030852702b23802030ca1b151e0c2452a40578026009c002866902aa0bac00880ad19bd00ae00881e119bd004e0028169004e460c33186690d76004c02b8325011a018410682050d560e0c13782cd012a00ac1c986630cd21aac35a837117460c3c55d40958d6a37a40888db28057) (ReplayFast.packedGroup 6 0x35b62e491389ad7151c29646e98dd2126a6b4c6f9102135962408d6190de200a6afccbd0931271e4ee83af138d1d7e111875e9abb065433a4d5b8cea065419c4d59a11a13cc2a284518f3e1eb42b0444b88a20e441e3844b0819115622a8391078d355e14291a89aab35542ab855d20013556834855b1ffd354612e80849a9f096c0c782349a97007c68d861101b1202e40587ec9a930ec486a47bd8a72144424387bc9a8715fc2cb4d3d80921d8a69dc41d08363c3a69ac62d1a631b9c3fa4d2fa44214b2696c3210bfe1042694c04501b9045e05781169a4b17fc1c94d239cfe179473a4d218092008a68dc58704ef1a7433a405784ee0a5402b92329a2b17ac689c351043e0a6a688c6a9102a1e8c2fa860d0bd2343e32986ce9a170e140a386c48c2f0d7c14d454f8a9e185c3674d078a7e01fc0a845d19a0e17444c685c7164117462e885c3130d341e593898b0b962c7a682d0970d9d340e23590fc9a030d44696479b99d613a42a48cf906a21e343cd4cfd85b63ec267cc47f09d2126a675c47f19d533ce23f84e90a92449c24d4cf189d2152490c8ced8ac21aac40a4ceb89d2486424d878f102133a62e586a499cb14d436240e18a6a0c9206dc0e1002e036a671c60d0da133861a892188dc31b843d64cdf8bea290a66ec5fd0d89336e192866d223133662c98cd78de21f1a66ac67d19a332f425043c1833243921dcc3b900360f02667c291199711ac662c5c51983114c3738630997f1f3436586fa997b197c2374cbb8d2e446265cc5e7084932de2a38560996b1a245cd4cb38f1a1ee42c98659093114ce2a6853299631e3424c480580d201b44024caf8d661b125e0c60b0d9d2ef637687ac8bdb44cc25d85ec976f1a7c2724bb58d3e0baa5d9c2a30c8d0c9e24383269763429412b4baf88a62e9e2fa85ee974b121c1c54ba189761cd25cdc5c90d492cde34286c49663139c2ba4a438c1a17b24c7c17d070924161a8833491e71eb42af488b8a8e14ba43ec7bb10f31204438c7a110df1e3c24d486d85460e22433c6af096520de0d990e4906b05cc2b3480d8756164a404c4bb2265201e27f849b093202f41d58151088e05a422e8566900b0a4412a4139818e04e2400c6cb04ad1fee27d86a48ff30a841c447f3a3aa1c323f5c23107251fa6118829a8fcf01bc03487ce8fc701bc03687c28fbb034c16947d38fe21f1a3e8c29d07051f3e23484248f9305bc09b479b8f5a34b42b040278f36009c16e90228f8715fc2f747bd81a60e2a3ddc4810a611ed620984170732430a3d9c585063500ae907802b06b91ea629c81508f4b00dc041479b804e3efa3ccc60708891da63b482a68e7f44dc0de458d808e1cfa054c58d015116ae2d585af0ce91e4e29d91408f1314f4362478787460e8433a47858a6e10f23c0c48706491df63d0852a896312c4362477b8bfe0cda3bcc01700b91dde31c82a68eeb1904362476f8a761b123b6d0e501c11dae30f8585066d1da630186c48ec71cb41df4761802e017a3afc6eb06511d761cb83ca8eb70ac419447598c7a1b123aac4cd07950eee1cb83ba8ea700841de4749a1a206fa3a3c6810d891d0606481af00451cfe25783be8e7718041374737a1a6165a399c01d226e070a398c397077d1cbe30082708e5b0e741cd867484d709ac362472b8d56157a394c5fb08dd1c9e034919a80f301a403c4723809e45ea38fc27b24e91c762e090e08e3714f48764715808a437a389d08b21111c3e00890b88e0f0fbc86d45978cf6165a08bc06b022d072602781c8823301ac08c407580d201d21e3c051078d046e035811a839b013c0e641d1809e07420e5c04f039503a602680e8880f01bc20342cb8cfe0b2a24ec67d0939128633e84a0893f19f424f449b8cfa126a206c06f0819126633e84988e0b424c84846fb868a421a2ccc67b0b31164e33d85928b2b19ec2ca46f98fe61f9a37bc7f30f311bd63f987748de71fcc39446f18fe61eea376c8010f011b8e40087368dc32004387460f8ff2183a36fc76b0ed11b763b587588db71dac3a946cb8ed61cfa35cc76b0e551abe3b587148d571ed43d946a98f6a1e92331c7b50f35197e3da87928bf71ed43c345f98f6a1de22fbc7b50e2517d63ee87c88bcf1f743c245298fba1dda25fc7dd0f79100e4068402897720343e144b98ec61f4a1a7c7a9069d0ae63d482b8896f1f4438d44b58ff61c72259c8090d7111be40386b888a7201435c44098fd2197a201c7e30cbd0d3e3ad834e85731d2415c40158dc200521ffc53d22410e5634b86ac87271acc2fb438b8d0612d219bc6b30bf10cce34184ba864f1a0c25b43258d0612ca191c68309710c8635985fa86371acc2fa42d38d0a0b4a168c6810d550b3e34086ae859b1ad419b429b8d6a0cca009c3fd00250a6600891d685031a54354422d873e0f2a115c01119e508a60088cec844f00446754225802233a2105c01119c907f60088ce283ef004467041f3802233720f7c01119b507a60088cd883cf004466b41e3802233520f0c011199d062e0088cca83130044662411d80223342088c01119bd03c60088cf0815b004465740a98b16008a04ec5ff0d8902563ee873a80530b640144057a3321cba016c03b00bd00ae3d4876080530a14027928722be1c8c3f5875c804f0b6416d8fae802700140ae800502ae))))) (q (q (q (ReplayFast.packedGroup 6 0x20ec3e688490e7a2216273806f00d2119c1d684250f061e3c71248259122210a39ec7cd0d8601ac037806900da221c300883d110a0d240d382570e7a17dc2fd842508ba15e40b4817d026e2092424c4e710761f3403780690a2e14448c788890c02171423383af084a1e0c3f886f10b26166432981a70d4a2122444c06f00d2226444484670b9e1a2c21291810d49463e187889ca3031fc43c148918c022252420c7cd00de01a403688930c02210444888818692207e0d38257103e1cf241dc8811075220e297887491031f3403780690f9617ec43fc4670849218e0be8dda8f9b1f3433f887f0c0e180c2ff8843112e22541a48809107701bc0368a428f9b01a40368863230220ec30185ff1136211c3f181a7069220043e6483ba30201a40368883107617f40d383491102095c5d087e2a30318143038882a2ff03146be486390c645fc30085ff107545fe43185c50cfe4604303917f108946360b4828b0711336e3618cdaa30319fc440917f8fc615fc3e385f50de2114c5d8c2c30b29218e33f806900da069c1a48bb084a7094c8c0886322fe20cc8c788550bfe2174430867b0b8a1f8c2bf87c7097646328c7d17f10664604431825310ba0ebc037806908ce10943c186f10bf619ec2e28599049611ba8bfc06f00d21804303917ea31b1bc42ca824b2265460603780692301094e037806904a6218c8c0c5fd0c0645fe430885510ba21963f187cb103f17ec1d7842684a7094c4309181103e094c43081c510b31f5c306862c903f207c42e425390ba094c40fc5c10b86369443242538bfe215442e83af0c0220cc034806d22fe09541a6881f068a21442ff885510ba094c361806f084e1e0c2fd87f10de21f7c2c986310ca6117423488590e7205f4432857b09ce1a928bfc5ff10aa217436587e122fe21942e184670c6145fe12987398bb63692129c82d04a6218430085ff22fe20cc42e88550e7206842e386f1075e1662129d1810f9a1b2c129518b8b820b42129d1810f8e1bc441682531066181c42e88550afe171c8c3c3af0b25094e416806900da094a8c0c7e310b945fe034806d0c0220cc129c85d0342094a8bec01d002e0702696cd2d072545ee101914e8393060c0ef81c8a2eb011406f51738766350a8b4c34b069a28928afc535071545660838e4c8d9315343644faf87b2408a38ece750e391c1e73a8ef10e0e3bda73acfaf1ce9455e0638ceaa2a7174c2e78a06a2a316648a0cdb90c5944a60c182850391449e46088cb0766230a890ca91076629ca883c18f037d43b604d844f00f1438633a872d21bf162401150998d12426436750dd89fe44e2203c38f0836101a86dc193046d431e2ff858b081e0c6a85ec23104dd42e672e80fd1e91424e27784f5212313ec62d508b855e42b2844c53f02a1421e29d83229ddf0f3477750698902126281dc7ad0acd1c8e0c18722a04f44a42b3456d8ada1b12811d02307ca0fac8385023a0ba0fc4830427f850e09fc81d50018a7a2e927ffc5230a4214ec24383229f8f3a2474683cd1d153f161e68e769ca30f5c7284fc39a6218aa7dfc3db07ce3b3a7dacfb520be0fcc8304fb587d20fac83a4fb187a60f7c1ee906a9f5f0f741ec83df20f53d0677183cf1db13c8e30286c48e4707743914091812207ba78fc013041539fe773841f1c9139d673a83ef07e241d273ad06f07e641c2728c3d11da519ae339866b09c116f634290b28b7316f433585b89c6f14ec5d24e338d121b3a717c60700fe111a716c1a70b3138ae88e84a09c530f647e34e278d2e0b42712c0c50941388e23f84989c3f0d441774e1d81fe399270dc0f91c99386673280f51ca11c06084810501fa3d02074c1d10e0203a2682cd050f55385e369872b1029385634c82d09c27096c1524e0fa20e1262705ce7701f23a32704cdd511e5381e23f8e07220e440a703c0c519f1381610a80648e4709e43914e03866a08f20e5c183050e072a700c0af01d137ee246861b874e19d225cc4b90c3537e61888307131937de34290c09be70c545a44def82f2376a6f5c4530bea17a26f4c3fd0bd1379e6f380c1018a24c26f3c8e301862bda6f2c6b50d89378e2438de18d3e19d26efc3b11bbb15fc2c94ddb8a7215e26ecc3af0b92164a688c5471a22196432a85e90f8a1b3a688c5471a2237026ebc6890d49375627e85c51ba70ec465944958cb212542cb4dd1869a371a6e7c6c31b9b05340a5803f010937262c984230bf61efa6e3c07308a6179c2144dc38d3e136a66cc60d0afe33642f44dc18a8e14aa6dfc109021a159a6dec60700fe09c26ddc34503420a3412c4db98de21f626dbcfc505b23ed26dac0c31af936ce33e82b51b630d643af4daf834216626d6c0bd093536ae2eb82d09b53119c3154da79b4e3c8c20d8f1e9b4f107420f8fca9b4b1a541684da39f860b748134da181ce3e7c0848e7a9b3711a43ff4cbd997a36026cbc6952231365628a8cba9b270ecc2c94d918cbe12626c7c65f081136363ca91029b1714fc2214d898c161b42323c61d0c8d361e05e814e9b0b14d42888ba49b0715fc2ca4d818a0235fe240849a9afb11fc277849a9af71a4c07384ef01861314883849a9af3150c296459b8b3619d26bbc4530dce18aa3edc7db08a535d62fa85ea9ae720242f54d71a38e1b423afc33f0ebd35be22986e70c5d) (q (ReplayFast.packedGroup 6 0x2e9e5d387a2a33f087c32685790d8a19dc340866109ca146467f88491082238458b8ad7233e2c528f7c2a123de47ca8fbc6c1085a47d6324864d0b4219d28f9c361066947be1989212a3db0c14501483f95b620fc59247d395ae14043e9519ba33631828f5c60d0b8642628d6c895235a17b28f4c3b121e9479e32f87f71bad47961e585bea3c7139c88c4903927631d427e8902a3bb2c8c58e86e50b863cca8edc60d2291476633f8f390612475e44a8809195547462e18ffca39f22544048c5ea39b22544048c7ca36f248417b88eca3370c245ee4877861221da8abd19b22ae46dc48d91c385fa23da8dbc0c719d60c245f4515792aa455c63f51b385fa23e28d7c8e7068e2b728d6c60d163d351e90c8b049a8342945ef4d339a8234cc3668d46a35719e433e8afc99bf22542298cdf193946668cc91a586960d0c48c51a38612327a8d0cca306122ff28cfc57f068e2eba8ccd1992337327c1848bfaa33319fc44a4907867a0d2c483519785ee2dfa8cac94b193631d406383b109d63dea8c0c4e7059d44f60b79026a17b0c2463050a58612319279acb1d1e6a1724592500f867a0d2c4854ffd8dca3fae3f78dd69fcb239c1a08aca9f6b22544ee830d18c1335e66b85949f6315fc2f787c71f5f1bc47b8c3b11a853d6e490830d114d3cf637088829e770d0c44a4f39912a20246024f3786960d0c48e4f3591ca2b6c58e816f0762400a799c7ef0d493cbe4218abb0682235a795cf2b06960d0c4894f2b91b60d1c5684ccb98ba332c6314eb795ee2be4728c67b112938be1a588949bf317146ef4de388d618c26cfc8e5068e2b6a6ccc0c71af61c442504d7b82de04d26b1c46b19811b8606386e09aaf301c6aac2f71689349e47482fd11a51f4e56c8adf0b921f4a688c2a107051b860b785670dc204d2673c0c702de349a65cc0c702de3d441b88f529207031c0b78f5a91370bdc5b14897867a0d2c48148419082155c2ae8d9e912b15fc5d74885867a0d2c1a188fe91070c244aa48818612256243fcc0b10ef0bdc5a348658612300a424cd631b3203dc67348259486239a24bc4e7104a155c2ae8d55092e3d72412c82520ca15647fe4847958e0d04471484589fe13a45844843868e0cec46a48419b3a156c718483f8626262241ecadf0fa6172c4bd483b964a26241808ab490732b241a088e49013202452147d395be2b6c56c8dd70afe1f4c2f74825892e3e142ac8f588e8306dc3a0473381661cca393c0990e4d013e0278d56903f11747d74805868244f2400c60121791f361ef8e508f4f3ec47da477f8c1a344239ec3151bf11ca63418de28e3f11fc6bd4533890614ca224c0a30e3d101e22484068be314fc717425386ae448a09fc6b5024a007c09bc6b3082e0574002406d80920ef201bc0370bfa04dc44b82530f9a01a4037806d0c02220442340898082070a01bc13704a61ca401b806900de1cf43e64037806e20ec044806f00d23cec034806f0c0a01b479a8253027e43bc799413f80d201bc0358f2b027e3cf40ae86cd1e7104fe302806b00d201bc795806d1e6a18d42f8833102a620e201bc253026e1e9c394877f0f9a1064042803f006e021c035806f00da20f47f28eb71ee204fc0808fea8f4f094c09b87cd08321e9c40080848f4f1dfc394c7cd00de01a4036872906921e9a400c01b0829022609b82530f9a01bc034806d100a022439487a7903e2252044c253026e201433f806900da20ec41f8089033212cc40087a6811301b4037900f00d23cd433f87cd104a10644218089007e2102421c06f00da01ac7f280691e6a0504420c2c71ee120fe129867f026e2014412883b107e01a4037806b02be3caa41cc06f00d23ce479b8f2f070e0dd48cb8838907f1f3441ec419010a006411b483b84a61f3420c8412904b181444b88090fc520161a487290f4f1f3403780690efe2194421477f8f9a01bc03486050e7b219444b472991361814422413784a601ac037883b0e7a150c4028729026e21da212c4690abd04de41d87cd0d8601ac03780690f461e9c2f386af0fce1094420845d110a15ec0b4817d230204dc41347298e7a094c39486010a8601ac0378349104a20fc3bf48259076209430087cd00de01a42138849076620f2394c2530cfe1ca412987cd00d201bc43f484980de01a43e6842508ba20ec3f388410d86212443dc1590af5201641d8cb90a8619fc035806f100a1804899910f10ef14bc446480590ee20ec65c85430cfe01ac037887b100a44cc41fd10f0a5e20fa43dc83b197219fc8524877907632e42a1806b00de21ec30088770e6a443c4414cb98686466c300887a8e7b094c39e8cb890ef01a40368839111221da442c83b0f9a2124442888699731f3433f806f00d24654300919b08a6466465c519b86860d2441c519988ce1f328cac83b232a21043e6867f0d8601ac0378069111a21ec1a1845308de179c35484250f76117444388490ae9465641d87cd0fce1dfc2f3910f233218048ca51998cfe21ec1a18452a32f069c43b473d84a620ec39e884110761f343f385e70efe443c035806f232a1804445888ca32b465c1a49194a32f01ac037888b107d465633f8452a32719fc19e8452a3230a2c1c3518f853a0e1a8c0c34b0692209c300881a8e7b094c361873d113305ec2bb4891869222260d382568e7b) (ReplayFast.packedGroup 6 0x370427f910d1bad1c76011848f891e19d2383c71d0e0d1c4e24087130f7520fe1808ab0907b2c3c58b8b25090213fc41dcdc10e27444424c470d81660bb2360c48f01d62eda2b2c3b119661fba0b7d1ef043e0ff42b2816f04ba0a7c424870d0d8210b441d87130cfe32c41b2883f107a210241fccb910fd1c4e20b801f0036037c1cc821f07fa3834389483d868622541788305133920ee20b83a5074e1f4e35a887c8e1b105c1cc83a704ba212414f801f0036037c1d291ef0d6a439c10f83fd088e1d1c3ba86430cee198402e833506ca055c0b0870d0fa6355c1a188951bce34dc66483eb1a891f4e4818d408e1b3adc3e991fb107505be2b291ef107e0984424817f04c2212420b801b045e070435a870d003e037c1cc91ef043e0ff46938447110619fc4408d57068622548d183fd043e19fc1a18895082e007c00d80df107a24c4626816f0a8e3cc47f0812f1eb920f61fe821f0cfe0d0c44a841707320e9435a90e7107a0d441b281611b3219843ac8d59238625526acc16f018e3d7c7ab83d11ea9355e10f8cb106ca355c8db4881a3ee468419a8365110233fe1788b62910322040b780c706123d742a38c969107105c42486b5045e006c38691ef19fe220a693c42d242933fe1fe821f23de46ac20b8849003e006c06f8cff2356105c1cc83a7074a1ad4873821f07fa32c41b2816123f6349c33a4cb1845e380a441caf9161e239456d8b17163a2c94240816f09fe485422e85670f5a0ec4658483f8aca38341fe90e723de105c1d283a70732007c00d80df0aca1ad4117870d04ea10bc2198e31043e0cd41b28161092e19fc41f8841068622548d188832179210633f8841055e2d1471788ec907f21fc8d090a51bfa46cc4ac4497843e46ac24b8cff107e19d48d58d279ab2349a79ad10d1b81356610f869b1ab1125e57c8b0f11ca367c56d8b17092e151c0b7912a908319fc8cc8f351e56210279ac67f1aae245c490891b09021a242bf91091b81355e33f834b112a355a67fcad511ae2b6456b8cff0a8e225409681311eb938c62bc8e0d82ae0cd2441c8831bfb031c0b78f571eaa0f347ac4d9989ca455a65cc3050612282a41fc21f23f520f665c88828e2746ac41f8eb70e2620f444a8b210626261a41ec34711d20c4c450471395b22b5c24b883c8e1b1d1c67384330dc3070413a4565882e0e641d383a523de1ad4873821f07fa08fc087833102b6054c2b2825d04b60a7c4248d9d1bda00d421686430c761dd403cc6610b6900d633f821f0832111c360867500f200d47958fb4806b01e4343867f003e006c06f821f0dc20d0c44a803513f60c3464f4035868600d43868882806b125c1a185c10c7200d44a089550f76443435246e1a332125c3898f5a80f3007c00d80df00f2350204dc30917bd01e679b8dfd00f2220438691a080f33cdc31c8881234200d6063849702de1b846cc8f031eae3d747b08f531e9e026c01a805108ae0a2403c4dfd923a2ff46018bf51382151c06381a31edd1c3624b80c702de36646bd8f4f1ebe16443864ded803e006c06f8399074e0e9487383fd1bda10b4321920315f23cd458b4deda356111c36086750d0e37f467f920111be236c47088e911c637b44504dfd95f22c3c58b8989163a2c946f6c7bb092e44346744d9d882e0e9c1d2868110fb1a5433a484197be22545ee47c98afe17bc3e386f11bbd15960a9815b0662043c8f7822f0d6a08fc3e4803384ea21042b2867f1092105c00d8399074e0e9410f83fd0382339c0198343112a47d422e90bd10fa321c64f89490f7612042818d17818e21c243ec34309fa3cf2019cce703b619fc4248417003e006c06f8399074e0e94873821f07fa47d421680330cc21d648cc887d17ba3cac44a487d89fa1c4c48b89211236151c2e483b120d91c4e33f834b018e225443e8bf2806719d427285190e26367468b8e0d1a7e37f46f68033026609ec3934ce78bba1d1c216864c8acb210408791ef0d6a212420b801f0036037c1cc83a7074a0ff48fa845d085a1d1c8fb8ce7189e24cc62b8c6502de151c44585090aca443c3d54ce7a3ee468479b84fd0dc22202481d1f70cea139428c8903232a13a46738e310a8e250a8fbc91d17fa300c5ef8bf5018e3df62a383b11ef92106424841702a6056c198810f07320e9c1d291ef0d6a439c10f83fd108247dc2168747240746ac67f91fb0cea1d6490088df11c223a447185470b9241b41d888daa4030d1c6ac88950d3e2c3458a8ab30a8e05bc1ab8ff6a3f746ac33084e50a32356447088e311b613f41d88e0c9ab30d1c44a8b0d162a2c846ac8b02a3ef1ad48fac4470d8247d26acc16f1ab13ade7958eb699ff47e456848419092105c1cc83a7074a0ff457c8b0f11ca2b6c58b87bb0f3e1eb4420484988e21ed2420c16f23ee111c22e90c88f93105c00f815302b6006c06f8399074a47bc35a90e707fa10bc219919f0af221043e4413982720d2c1a19199122e246c3ced1f3111504e633f8895109204e462a89310f3a313209cc70d0272220a386c70d221e1eec1848c9290932fec48d8bdd24022fca420c579043e193436286810cc233fc27288490a3221048cc47c9803647ea3cec7c90f3a222a900c88b23ff1e7409c51fb8c9a1b14340866119fe139442485191082465462b51f995aa2b643dd91f38afe))) (q (ReplayFast.packedGroup 6 0x3f861838c069f6b05b448d4f378ac243dc3524d9f9e6e367a7d8c54918d53e1600d84168f8f1f1c3788ddc9efb19e433d8b209edf11ac2b34131826201da7b0c79f11e53d767ad8ca29eb3006c0e04f55862a2c926aac3091aa93cee3e1830917e53ce6087814c9d6f0bd45be4e35853a09d2701c3071815378e246802299bf128424c82c7092904c649f81309993043c3dd4cb189761f52631c69106ae1b425d8cad105fa2aaa2a7c54f15ad256e5908f591635255e557894583aa16e249fc07f0a7e0484706814c927b007c00d80dc92770c5456c4807890214fc43f87a10f3e1e3c3d6880692670c5456d483d876220f2498c5370e8d20e68078838826304c403b492d8d2e136a481c2f716f1220e32f87be91032bcc4818af890df120427f887f1efa1e8242bc5cf0d4920760ad82ea8fa72c5c2a390fa8cef12043e387cb0f1e1aa47b0454f85fa2ac20b7c2fd156d04c63e9816f21ce0ff430f8130857b153c33b867f103a378c33f885710120d0c48b82bd1235215e33f834b06123ce240ec67f23ae0d2c1a189208cef46ac75b91ad148618342fa81c510261f5c33b86890da20d4440e834706da238c412c5c30c59207679e91f88cef23a41a38ade8a9f153c79d834b23b1153e8d58f548263087c43c8537045e1ad485186c50cee198433281310a9e207441291cf069624dc4988a430afe170c3e386f117612096330867710ae2094404850318c612047c28a42904b0d2c0638825175e21bc40148578cc219dc8eb834b128e25542408a430c1a1f1c71a878f0a9a24f426d84e7093633247d8481d843e207442b91cf069624d242bc21f10ae3cec4a989450d1215fc24085ef0f8e1f2c37c86a9055e1eec47d810f06be380a42bc34b018e22544128c910902126c32f87f71bae17042da482589ce13b426d91cc903b256c1a591d68a9f153c1878c648a9f428c2a7881d104a25442e188570acb15946eb485789ce13b426d893a904b428c29b834b018e2094240880322661e3c887849b0f76139c0878e0d0aed20967ae84e709da136c636481d992e2564240834b018e200c899878f221e126c29584e70a9a136c641454f992a255c65684810a9e126c3c5910f0f76043c18482f7066a30241af8b8c8a9f139c27684db190104c643c90a3047e22048d6813115e6236c42b8afb15fa2bdc1a38a430c1a1a242bf85c30f8e17d40e286f110261f5c2ca854f0da218ac441862c8263428c11f892d0262237c40e88e911c620942bf85c30c1a1a243e385f5038a1bc440987d70b2a153c368862b0c5a0dac441c0a703e209ec8ae4131a14604c44418a430c1a1a243e585f50d52204c3dd8f4f0da1220e5868f6f09ce13b426d8afe82632c4c2408a430f8e1f2c3c786a90f7614ac098854d0936220c584492d9622239c58f84810afe17bc3e387cb0f1e1aa43dd852b0262153424d8b071107139c26d4881964a2c745918b0f11ca2be434485c3090222048ee86a50fde1e343cf8f609103139c27684db160921e6658867f110624b433f887919be0d2c4a78949129a24fc15eca430d1215fc24087c7057a1be243cc879110224cc27f877f18c53e163e38f7d8f1e0b1424d4c639ede2502499c77f128d220633f834b018e475c5d7880309fe21be32c886e90f321e4440895290f319fc1a580c723ae225427f88791921220e33f888318c6315c6328c4f126631741a585c322663ff488784e709e6370462282f708fa370c5b148838cfe220c6518c9b129632842e1834b1eaf141c7fe48839eae3df44a18959110625427bec67f0696031c7ad84ff1aca3d768e88c8e9eb7349c64b4f57992a255c656887190fe120427f887099633d5c6588f5b162a2c6c58c85071edd3d6e7ad8f5d09fe3dbc3bf8b0c9edf15fc2e185ef0f8e1fc46eb4f618f7604c424d4f5d8efe2c4a7adcb11163e3d668f9887e9eaf2c9458e8b23161e2c5c57c88838d1213fc2e188829e7719fc4a98f3b123d3d568d78895163d3d3e1a88f3d821e0cd279ac86702751b8615586e09e6313f443cc87910fd378e79591ce9aaf11ac8134d4989ce32ea693d0af10fd345e3eb862a999711ac31547c98d6a1a043628537043e0ff466587c91b4932c6579890395f61dfc57a47c98b82240c33f892d0cfe1f2466f834b19611f2633f8d170efe20241a587c91281345e4408c9112a621fc24084fd1a2d24b68e7834b125a24ba440c67f0afe22542f7834b0f9622044a249038b82240c58a87c915e9240e4818d270efe1f245864d278f922c7a665cda507fa1ad434086c50a6e10cc6f184310b82176c6658c9b129627f40d1834b1aad332e665819922fa45d469392071e9e352479e8c4e9a933cd41a58d48999709d41458ccb01b6349c79a834b1e61332e33f89330696332a7a7cc8f1e7b11ac2a38f849e6b250c4a8854708d60ec48324f318cfe358a717c4e72261378e58e8b1716462be458784811b821e843d186f10dce36942e08de3051609d40cc8dfd876216626f1c5c11bc536662ed8cb89ab31a542da4d579936352462b4d27994e318c64a89571ef91f4e20b83a7074a1f4a4abc957018e318a3e9c6810fa5332633f8de70592225265cc2d10d621a5c28d4cb18f922522496c92d0efe24d25dbc5470a9230fa481caf30efe2bea441c6a509023cd2440c6a910ff12046e048418902) (q (ReplayFast.packedGroup 6 0x3ff401a85c10b960bf4305895713052cc61a2846e84bb19f443f85470d52205412e846e90df2fe418289f890cb21bc693425d86d644ea06fd1dd04ba037c093867d07fa2194063834b1662483c20986771e6234740d3880322661d3c88782cb055e2e0443f8b789a3b0ff468e4f319936323c1fe8f30966321941a580c7024e0ff4598867708252cc633e8b311eba347e33e9201034e200c3a786f10f1e0b2c32d865d1fd61652598d19919512196093867d07fa2c3c5108d1f069a19dc8998b17221e21fa0e1c4710825037e093825d1b3e477435a91f510ca105c010801f0036070c06f841707321a8406390e707fa24c459891b30cfa069c4018f6b1ed21d3c3c782cb0cba0f3c24d51b3818e34765458f3115252cc65988c02926324c42094b31a3da46ca432c0c70cfa0ff44328aa11952325c68e848110063d6c61d878f1946126c29b8b3090cb125c4325201951621c454951f5824e367c33e83fd161e2c7468f9133221e21fc58b8931092e2c928eec0330825466664788711935339e1518ce69f0b01cc09d425d882600cc216825c90930d8414d47c9821e0b32216c41706c2008411b829a84bb09742098033085a0d2c063867d0d6a0ff43e4853708e215d42738931109200d4401860b0de21e3c90691f4909319f46b28c928f930d2c063867d07fa3e1401a88030c161bc43c7884921ce47d420b83a70f913e1633e90e707fa343420b83a7100644cc3c784bb0f92182c2f486592342126a7abca8f10fe2a5a686c67d193e349c6494849834e0ec468645ed834e01da12ec42d06960ff48e688490c160d2c33e8d5504ba17b2424c42d0696104c8e683fd1eae11c46aa884904bb087c12e4f57869619142e08f3b8cfa3d5a424c67d069644cc25d86a1018e049c8cc88711e7519de20b801b01022122216d0e70d6a0ff48ee8413006648742bf921f1f0a45a421686772401487e33e83fd100600d4378860b1c6219142168de50cc219942da51dda43a0ec42e48503127d19de1a68a1b0f9619dc35484e7243e14dc8ee4cc999920ce290ec413006648741a68a1ea43b104c33e83fd2439487e50d887f1439487640191330f1e443c0938b0d090221fc58a853708e215d42738de70935485e17e8a50a427130478c5211843e1f0a68ec34b1a3934360638d0d1a8533ee67d87bea41f185c1af8699239d48360d38ba0a417142462a520986be481e1518382a40b05cc81352038d3a0bb2900c5e90c16175c3224d5f8cfa357a8bfc67d22fe11ba8ffc351239547ee30b835f239d2e862bf8d430b2a0eac2e084470c8a1934038860b051617a45d08258a3f32a848f98970a3db32a48f991eca2ff197c8bf4649854619228fbc4710af147d61d88ddf0942170427e864508e22a5a598c471166147ce34c9194892f19f42818496a3bb11c42ba51d986a20a6a8ebc4710c89474634e8daaa39f436c17451cd8cfa200c37891c38b92377a68ec0731a3946de1788b56a3670bc45c351af88ba182c32251ad941e0bf450951a38de2462c2ca51a189ce0a028cfc3b30cfa11bc40188950bf61bc4213824922e5347633e83b31a39186e1d2861aa32b1774168517da31601da8bac4ed09fe31ca7f5c6a309353e163a391689e5b1704794cd890c893c9e1a68347142538c62e08dde9c470d0c1a48a509bdb139c3584deb8de245ca6e1c35f0669367634e82e89b33069c8b94d1f94420d3468f4d41896601cc357813a9a3f19f45108b1d15d60ecc0398d1d88de17ec2134d0d8f7e1f0436d865f1a1a0b2a68cc2f11709343632e849e9a13164c8548dd699f7197c2504cc38a92472249fccb31fd522766a08af891270bc45ad488d959e0bf455448878a46370a43cc2f711dd209e368835107051f262eb8d588dc311fc6b0452f8766388a24bc5c91ff910ce35a8d1a88631524895442b85e22df215ec2cd0d52043c297429f82a6055c166425d86ca0a6a019c033026104e62a391ca82630ce40ae829a80ef15fc8e040358afe37aa019c077127e01dc098821f07fa1ad401985370e8e00d421784710c3e097415e813884bb1ad4034909f06c2346468486cd1a3d04e60358069111a218441388871b3e47fc3dd4035806a00cc29b8e30806b00cc29b81530af100ce35a813100d601a401a842d085e00cc67d86c4806700d4216825d082e054c00d842f085a10ac35a813100d247bc019829f0eea190c02e8d0d1a3a0fac6614035806a439c098813900d601a421984311e523cb41e68f26827300d43e490e70d6a04c40358069043e0ff43a38417003e006c1d283a70732037c19a815702c20d9424b813910ee227201ac7c9045e3e1401a887904ba10cc6cc86e090f3439c10f83fd10f10976873821f07fa37943408878806b00d400f8416806b097421987c902a63e14198822f0d6a04c4035823f0046056c019825b053e36741d383a5086210cc873821f07fa00d46f6403382b60cc411786b5026201ac11f803284bb3e143e4815321ce1ad4098806b00d2087c1fe8747082e0e941cc815b088e09748cf8139112622344138887113a031c43847c987fa087c8f790e70f9221e28abcbc312b2045464b51118d2a16fa886c69b0b7d4426308832507160e640658022a1ef31bc5bd85491b4142f62a6852aa14b1a3c2a691caa147176c167506582da409a807c3031719) (ReplayFast.packedGroup 6 0x425c14d83512479492e24385130649492668c82f706122d0a923c3cb0b7549160b2833494870d4491642cda266443c22985f50a8e222c6e0810f0cb219542f791cb043e0b32299ca43247a087c1a887c90a6542f624190bca47f183434786d08a670d5c5ba853316d548f630685e90ca61b428e7c35f0c2e1a7c8e751818b8246026f6c5db05a1361e2e08dec8e9f19fc40184530e9e0254165825700e2361a91dc5db0d6148e62e082cea46f241490c52338a12173c7fe483b890220ea917c5490abd48b634c8f6aa4571ad487051fb8d3a47ea7f3c29102d63f9a913c549227d48961af8384a4470bd45bc521f8f421bdc881492d890e24b290ec6f70f4148362e785c9194d48060878dc2a3eb09f48ae51ef860628da8f6c3430692296a670d09719c1477617a8b80a39b180c3a351b3869223328d7c6051bc90cc619882e8a3370d2452b4fb18a8e3ec28ccc1a7034625b2496c5131259465e1838bf8a1ff14f46f250f98e9e196e32d82ca9fd70d244684faf96fa0d5c5fc4f6ba39e0a6a7b4c54704a53d761a1834914bd3d6e34e85890ce9346668c8c009eaf15342a38c78885710ac5fc40338066104a793c69b0a4124ee187893a913b19cc336889c9ca319e45868a1f15b22c5455985470d120d141ab91ca9c0728741a28ad69b2308dc19c4d1f86960d244654cff88ca157a673c5c90a12165466fd0a90d4933260d3896a9783197404d489d83ae16fa166c351059900ce01988878d06180c29d8de490930fb41f383db20b9026e3a786f10596026c2cb467785ea2d6a2c7c3ab1a8510b634d867483870c0c553409b875602f419140799e9e44ea019c4130c0601e40e18af90d6a026c019842d241e339c5b182f313bd10b65ef8417074a0e9c216409b80f2070c209860315f219fc62783fd18ca026c53b83490b1e19dc62b846f0d52222c0878dc31135163e03c81c31139026e03c81c318ca01e40e18af90b1e026a216c42d19fd070e88981c2885b1a0435a86990ce9070e0e1858f0859201e11b88488b1f47bc09842bd900e3ff20e1c079057a070c1878be28387163c44381c3057a0d0c66484130a6e180c33f807907fa114c5e084bf241a29ea664c3090579221e03c82bd07fa163c2bf888717b22f8c5ed854719be182c6644d0da1f2375a66fc5e90f8a38ca664c07921ce0bdc1868b3d136e17644a248878cfe439c1fe83430612314c62d854708de44cc3549097211a37041298c4908fa221c5b3458f80f2466c15e452b89e6163a15ec2bd0386104c30185370af22f0429542bd80f22bd4579854715fa1a2456891ab07fa2bdc2098bc1142e0d148e5889508de0d4410f82bc978318140194943876224c66ef88c79b221efa43fc47f18e121960d381a312c5210679388b9068a235a41ec34306960d2445f458f8a8a42343d086f70df20b5e16b84c480f301e43018412857f0c3c65440dfa15a0abc5a9407980f20afc35a893080f301e415f868101be0ff48ee858f0d8e104a2c7c67d1296250c4728cc911990afe06f8079057e070c2c78b2512b2218c701458f83860c3c472886312650afe03c91dd07fa0afc2c7883d10ca328a41ec83d19363cc4549483d8d1221fc2a384ff10821aa43cf85c1102a1eb436791af0abd163e41e8b1c857f19f45458b0f191e325c6448349034e1a2427f8d1f08de114c463865f097e0afc66f84950b1e42b24a3c3b11abd231e5458b0f192e32241a4868921b9219633e886515420d247ad47bb8766357a03cd11300f11b1e35a90b28cef070c431867680f3477403c84130a6e11c42bc852b882e1ed400d8179010110be18a8ad4880711bc856865f057e126a12ec4811abd01e606f867d21ce0ff48ee825d085e231c5e0857f00f212044a3887f0a561eec7ab810f0692370c01a9133170a1b1c1578402928f15fc3d186a90bea11bc3e18349043e185c51d82af0d22102203cc67d151e251c1a481a7233e00d403b8c2d0c16170487f853f00f237925e0ca9d06923432463c67d07fa1a245e0857f118e12044ab84131eba0d242f680351ca242b42e085cb0c16087c1578bb30c2e266a7aec8c90a7e379433091fb05ee28ca463c413118e3cc61a48496918f231c29f8de50cc247ec6cec2f71461349e1d98cb2978319f45e0886515220d24899910f0f76043c6e1919697830bdc1868b7713e621c61af866783aa3672217c3fd085e2c4c58d895b10fe151c10f86a90c2e205455c91d9224510be87383fd082610bc8e6887112ae238450e86670a7e379433085c9100e139c27684db1601255e43f85470f461aa42fa88150f86344c89d48719616286c27f85c9100f15fc6eb87ef0f7207142ca82470f8510be34483fd11c62c3458a887f0a8e210440386a90b8210bc40a8bc10c8921be7d788028bdb0d242f6425da3ba19f487383fd04ba21bc4ab887114be3004664c3491a4d21c6664886510e2295a432c67d10c9332633e886517f5255e33e8343061234346648e5090df21bc52a8bf917e621c61a491cc90df439c1fe83430cfa0c245478d0d034e00d403b886f0c16170417885b903aa2df212ec95704ba2b7c56b887f0a8e13fc438879f0f5a3476081856084bb19f412e8a2516360d14693425d8cfa097458a8a1d0afe0d145d78cc9a266087c8878cc892af19f45868b0b16262b5450d84ff068a)))) (q (q (ReplayFast.packedGroup 6 0xa441be8d1307821bea857d0af24694e1e347869116d94e1633d90d2a70718349c040ab8a8e02aa936c68f0d222ab23a7c1a70e9d49362a3924c895314fc35a91cd09521a0434a8d5a99b70c1c93644a98a7e49bc6c88021003a124425284a91b22008429f847b082e336c21e53818afe17aa9bfc343069229629bec1a704ae4df46c14d5b8d6a356c6c850d3a1a637729bec6cb0f814dee285855ea6f30ec4834520588d648129bbcdb90c614dd61d8825ca6e7173499c4e0988d638229b8c3b11baa016c235932ea6df117421f536d87624b629b5c46b0b8a375468b53698762171424089309aeb114c2bf8d74a6cf19fc52a85ed17e5487e90f8bd8a6cb140496c5261a4c236429b1c545246a487690e84c4a6c32fcc1a28a88a6bf12042969301a6021e829aecb0f15d64b6c57c4e2b8cfe13f49ae846525b638aa9aec2f516a94d6e57b8ae925b62c3292fc67b26b22982715d25f1c554d661a481a726af468c401424f876213f433d8a1b15ca11942af87ad0f721bb43729173049e10a296cd2d9256d4d5693c92d115d54d4e1d78d43034e29525decbbd084544b6273912ca6a31a0471183490a7a293c36284650802142c304925314a64d3e2898280a68b11fc4985315a68a4c5495e8a4f09fa4d361d8834904b94d2e1838ae8a6932f3c95e8c02a68f0c1c5874deb9bd6200a4a3c501128d4d1656d8501076247b412e532f8ee60fea2cbc465075e4cbc4dd850b0b2e016c2e693438f7e17e41fd4835a60e0ecc6ee87bf0d5613f42328834a6830d14968533d83424c8a99dc5cd12cd484699e92bd26751c4e20083b320d21c4c3c8810f0bea484419c533ba6760ec42e6825d136a0d144b2533f97ba0c444ee533da67a4af499d533d89024ce299dcbcf0622273a99cc4fd128531461d98c50a66f0c1c57f533597ba2b44528867b0bd94cce58e927926630ecc12e528f86864a3a90fcb3d17ae120c90f532f94aa06844dd53278d6a364419c801d264d4cb659d8bc9243f151490f9234a653443c3db531f890219f435a80bd0192126c98f810f26514cae35a80c902864ca66c88339264f00842488d5ca64b19ec03b5323876641a4990c8830b314c7e3c5865f221e48d45e48b3114c54c7605e84e709353f565588b0101ce15347ea531b88ce108a98cc14b029a4c5e01f80dca62b4af45675313981211a45e847678dce1d9a8a2c3ab22894c460a09136a61f0c4c4c9530d86062d9205cc0b901dd4c2e3ef855ea6130c445ef4d319a6218c2974c65f25d135be14883451add4c1e4e5831117954c16148828f137527de4fb831117ed4c0e3c692fea6031e3c97fd2df1b014bf61888bc6a5f7123433a52f99e9e35aa97bc547090213fc97a87a1102201e46b552f58f1e4ba2979c67d059a0974978c3fd075610f2977c10f25cd4bb6344834522564bae1b991caa5d34b7c24d488195c22bcc57c840111011f6e14887daa5cf43c487252e5a21e14b2971cbe5068a29f2970c65f09424b7e05e9136883310644798af908024a6c23288810ca2468495f52dd8cfa4b42479c4fd11e538ae53883ad08ca0314715855ea5b70eb4232911f89fa447c83452d98f421e3c83452d796a20bcc4e547df8d561f7a96aca3105e625aa021c043029d4b4e5b18c450906151488152d188ca4812967c3ad1abd3da66278bdf1ed22d8a953c1571b9d498600c801d254d109e124842696bf2d7c930848116e94b36148828f13794b2e0c685ba9a2b1f5c3ea81c5212e1b3c36a86531a294b261a28adea58f183434886ce971b0bdc5c652c5817a052a87ac3ad21e905be0b78adca587495c947529b95c2285c94d8ad0a58303146c052bba26a2c42479c481075a119495d906908021e3494e88f2a57f151c7b0cf611b814af6240840109fa4aee1d684650932108c2f38790a573319493b8c16a56f120429652b598664a94646909b19454ace240909aa56319546af4d6b890235aa957cf5d15be0d1451252ad89fa2e12955c2f7133542de0aa90b6a55314245ed52a781ba49ba952cc8d0902316a951d2a3163613f457e52a38a12140c57a50938a062d7a848d21922462dca628c47f1abd311e6289235188d13ae27584fd0a1a424c62444eba122140c2755091a1223102275c4eb18f14a8623d8446a53f04846e1529d8a8e2c3a94dc34524ed4a6658984f315fd4a5e91a85451ec14a561818aaea5032c1455a92812527120c881528f942a0d14567528b94320d14569528986062ac2943c68d0d162ab2941cab905f62b7a940cb0f0a8a2c1293fc61f0b6949f60699136a4f715242a38afea4f328841a28adaa4e32bb45888b2324e249de20082cca4eb25ec1a2895ca4e7143427d8b00a4e3288c1a28adca4df0cd482ac15702953fde2e78b228abb048c6c84559951e48d454245578aae41542ae8ff68aaf15642ab8ff28ab73fd4829855b20ad49b617a830b132149ae346868b167d49961839264a4d3039c933c4011fa9499618782f51695498e235908e8a6344cc88792350a622f242008beaa3370d0c8cd526196ea2d4c899910f2135497e1a487fea4bb0bd45c2525b8c1a38ca92cc3490a161ffa92bc4010efd494e2a28f61211948162859204a4a3108c5de855ea49f19541a885eb0a5a1f2610f87c8a49b15245f2523d85e22dd2404c4011012114c899821f0bea) (q (ReplayFast.packedGroup 6 0x3382682c54705360ce41a8810f239619542964ce18a8e0d1437287ad05222bac234855f1b0e3302667c5c10d61307e92783432585290e60f8b5714864862662c493044221cc33d8cc514362a2c1a18cce998b19ec148834519c230a42348cc499c319ec1a28ccf8dca1f5c3068cca90e7338466785470c4219ec4398adb26264962670cbf515aa17149b34a7d8a7a492a43ac4f10abd21ce92783492585088633d849304421f841ff91ff0a8e4e2c9b793af14d611a41d981730a0221cc86447e1892621d42a38a7d19c229ac54084690fc24e52670c5470c1a1dfc2008a6302e613d43478d0494fb4bbc9af487594fa0d1499b86e509661d943659240844308841ff88752745333e527925714b521d62a38621274e4ebc5e893130766447a439d11d20d112a628087128443493411084a90c422fac98988730fc313d42af810f0f56338419a44a98efe10045e492ef10e50886926867b14aa4e3411091c689271ad429f91cd0952124c3f08c0519222a6c2a3834510ea0c1c58f487587fe317c0b9867d27551f863f084930a7e12a443a8ccf240a2c72667c53f09261f842548875199e287c902c67f26fe4812667d3a10c1a151c34b83452146333c2898d152472498a667c30715ed21d634b868118062fcc56c860d26fe428c9158bdc8fc3124c29f84a907fe333c43a87e10a8e4eca851c5470cfa1b943e4880f1a1d1f8653a8c5d052205cc30687e108d618ba43aca89189a0d140b9867d10e9333e5f98bdd0a8e1404235855f26061eb236fc1732771124e29f86b5239a12a436f8ccf21464ed42a3867b276e124c51181730a020d0c8954493892619ec59886a924c14ee6285912aa76f1a5c35a853f239a1a049db922b890e144c9258ba50196034491553b7860e2bea9dac67b15ba302452e8349034e114c40184bf0f1e350c1d5924b25822f82851c53f0d6a473425486df199e151c1ff90a314ba4ecc53c53ab8a0244aa851c6b50a7e473425483ff0dbe333c2a3867b0d2e4eac59886a921464eb69778d6aa1470d140b983112256278427390a2a7571ad429f91cd09520ffc36f8ccf0a8e2f8428083b125de4b62667cbf713ee0c1c58849f78d2e1a0435a89f721ca44dc3a087871bf61234396858707511b7e33d93ab276a333c36f8a2123da481236fd3af0dbd493e33d86e52266203c88784bb249d333e66793aaa68f02f46c0524f8a8e15fc30686d5249e1b3a36fd3b527561b7c1838a1a8dbf4eac9da84a9275a4d1c1a2867b0dbe114a9d6d3470d2e14fc9db851324960eac16785c1275a498a9dbc30715e54ed69d5853f09520ffc8ff854727164dbc9d9c1730a0215843d693b18f1a1e7c6c08d6b274b02f4087926ea6df4e9453b51ffa71629c49b78a8a8fc30d143eb91ff0fc14eae9d58a5514b64ebe2a393a4a7574eac33d853f09524ebc2a393b127662b6c1a48cbd818a32f29d9c53f09524eac9d7854726de4ec23e4c5470dca44cc407910f09761b546b585eb06a21f22930cd6b021e49829d8c53f274a2b6c5ef8349034e492c1d585c521a94ebe5fa860d275e4dac5ec53afa4960eac2e28ccb275b36e46ee53ab89520ffc9d18547274e4ea62808e0899af15fc31682430496335c9c053a797be4e963068d151997171466553a397ea2f649b7c60d26d51bee1fe8291068a19ec25986cb04b201c437d8453097e350c2f283ab26de35ba667c67b068a333a9cfc6970d02121c6ad539782e61eb47b7538b8cf60d1437284b30eca1b2c9c548758dca12cc3b286cb27111b7e25f8df8895312a408786b50a7e473443a8fb10dbe30146488c7d0d1e48d4354881504a61b4c5218b888dbf21d4254810f1f624e7c36f939726be193c328852d0d52205412986cf0da6183440bc351245a2e1a36fcfb11512323c635834502e6183434786cf101e205c37186df27124e861838b0ca73f3ec45f4887317e54e762e29150a20b4e746368b690c1a4414916539d8d1e486436783510c1a48b45bc539b80e20eac1fe936ea7330d248574c6f8b8a17b243ac4a9021e1ad429f91cd10ea02ac637939715062a3491a817309ea11429cbc0ab14fa4e5454081730c1a4e5c40a86ab08d643229cbc2530daa290c51753958d1e48d4354881504a6486436783510c1a48b451b4a7d815629f4545817309ea1a3c3068d059a0a1582637c0ab14a629744398a5490eb19ec254810f0d6a14fc8e68c6f10e94e4e670922ca3ff1b8c36f938898df0d143729133101e443c9af938f04a631bc91a852d16e219548ff922c98df31bc9c8c17309ea44aa9c7c5470a9231ba9afc3452266443c372880f0eca114c04a924104a64cdc91a852d0caa472c36783510c1a48b45b75337868a1b943b28453012a05cc895938909ea4cda920c34502e64e24183927a90eb1ad429f91cd2482493433d88750dca44cc407910f271a21cc2968beb0caa4d7a9c6cbe517ea1a3c9afc60d0d9d21d635a853f239a49049268349044221d4439928aa48349345f68bf7090648d43d086a90dee2054881921914862d2243ad24d044221cc9af913701a62f5a439c68f090648d43d086a90dee205490c86cf06a21834231d22d22062d1a110d24d10e62f945fa88750d1e13d42bf860d0d9e203c40a87b9038a1aac9c085e90ac2157c123822102e2118c6a192410816101a9c5c1732713) (ReplayFast.packedGroup 6 0x56c0cc80bd0286034c09e8de5070a0e241a8828b011a10641d3860910da18fc168868708c61b4c40787b9092645cc5ae82ff13b1124e60c879b181d118e2a48b6905fe27921d3c6b5239a0e9c87b441998da1e6c62743a78afe183420c86d51a2a203c31787b9038a11741d344198c1a4dac5db43a79a8617a41d583fd087d0dbe9c087c50da90886249822106de10641d384630a62151c9a58597163a2a6433f86e522661eb43eb880f221e094c5c38d05043e194465391f31406067c14690a68ca311a42af8d87211d165e92b92770cfa19fc57b934f163d158e68785ea8a6310641d3846307fe14c4968867d0ca2317420081731b821e7c23287ad219114c6609850b0a8e05cc33e912a88c7309c2318b0d0cfe4b42231c3ff25ba31321d3cc03179e2fcc93b867f074d10669bf9361074e0d1450f8a6915320ffc95e8a74874f2b641ff934917b90dbe24982210aa60dbc20c8463074e3ec429885630cfe2c7420092571c4200cc58f45638dca49dc4078c7b04a6205c90c4531983a2ba4347867f23960d441ab922d16a90e9e249822106de154c20c84631f6214c42b1867d074e49f462e43a78d021ad42008e21082a0e941d3887c8ac7124c110836f0aa610642318fb1168e14c660e817309ea44ac33e927d1825118e6358fb10d1e118c586867f23960d441ab922d16ed118e0b984f5225619f493e8c4c8833300c5e78bf308023ec493b84131c410dbe110937f06de2b641a28a1e86df08849b086b709260dbc20c834514d22f9454c441998062fa45e7840109ea1194929436f8442124c3f08c03179e495c5f9422189261a8433d82210ac6165c1b7846308321b94229880f097e151c129853124ee251c9aa89eb146e47e41d781a30b9a16624f5c5470d2e4b6c4f5853d0a26492c16783ab0b8238b24f5cf6923e60ebc4ef85cd1c59251e33d830724e114c633d9133221e12cc365853118722bac53591b723e634144e8821f148514c62988307142914c633d85470d2e295429885ed0b8244b416745318cf64a6c240894688334a3c1a1841888c7124c11085630b2e0dbc33d854708c61b943d6853108ca4dea298cbd114aa4c545e34463892608842b1859706de19ec35a846323da4c549a8446388c61066938934f0831118e5278349159d0dbe33d84630a62151c1b792770dca12cc899880f0d96443c1298a61160a2dbc6408d0523e6087c4f58a811487069c5214a618cf6272a1b7c547068649e4945927108024234354879f050220543d684e724320dbc2b04a43851a094241ac1a7106914c6231867b251e1b94407854704a6272c5a78a630d3219ec94786e5101e094c5218531231617b24e5d133221e1b9440792191e9e48d2298d11324e1118e2a3853108c6294c52e8a5b080242343cf82810f5a139c67f44638a8e19ec4e592770dca2fac3cb880f090648641a8846293970d2493c928b0afe100484687a30d5217d440a85ef1a264862298c5470cf6293c5e48acf0d1e120c1a491cb1e9e14c22cbc563044219ec24985971396298450d834325a1298624982210ac6165c53089ca94ab1a5c33d853d0a26492c16783ab14a9298633d9340939730a45328ae5185619ec2f682f10b9a2d448f989ca8b2f19ec2cb4a558b82434a41ac3af1a85165e56a8bcb17ea29541a48453097e4d4a2b1c2210926158c2cb883507fe151c53085470cf605cc9688345167e4b6c53b4b3f8a8e10042548a790502139c23283af177a1582530c67b02e6142c8958561068a1eb4530878d26f12726200919e906b19ec41a854702e62d1c1a28be51502120c59f84f5220615844e48a3697cb05cc2a3840117ca094c6108a8323a228ba610c4f508a242325f2c80f102a1e7c355908d0ac246845414b4782e6151c372912b101e139c27a825324ee44c45b748358a8e05cc41a8a6309062cfc27a91030ac228ac4e4d3930f5520d60b9834506221b94895880f09ea094c61089c923e62d3a2cbc56305f6158c1108597192a2de418891f313e9165e249867b0442165c34b8b470ac64d0441a49f7897e0f048b948358b2e124c110856307fe27dc34b8a3114e247cc16885c110692f4e05e819905a52d1e6159195260d165e2b182210cf62d1c5e98bd916d2165c5184bd386ae1a4412991cb102a4b8c3559124968f15249c7831113ca47cc17d8b688b2f0d149c845638442124c2b1859707fe151c5a38bd125b62f7a5a3c547168e10042548be10502139c23283af24a12d1e34b8bd3178e14048ca92108b2f158c11085470b2e30245f5868f090613d459f9103098a2d1c071869923e60bb48728b41a26e01140b34b3f8d1e151c3cb86630f3e205491a8f4f0da5165e2b184930a8e08842bf8597080212a45a08b3f17b30d949164b3f967e120c27a84651ec12d062a382d50d222d0429e80d324de043c44587a30d5217d440a85ef1a261b4a5a0c681243e043c34a93268b2f1a045e48bd309ea165c59d869923e644dc4da80d3263e4bf22cbcbc90906151c16a9103265a198c0878815246d158e249822117962fdc5fa857f0b2e2d042b183ff17b20ecc5f28c1f8782350a5f2c501076621ce97087be8ac749342b14597a3e6165a2b1cbe509ea49f45ec847f0766383c88142218cf6124c1108873198a151c60f8ce114d6288423491ed02e6158a670c67b060e))) (q (ReplayFast.packedGroup 6 0x8840cd8947002a1ad452a8453097e0adc92792771c4e170486983b1069d118e372880f120a448a1a7cafb0ca22b8215bc69715e638c4168419b802a088490786b503361b541a7867f08c6323c15b8c7a88c71ad4110920f002a066c36a834f0cfe4e1c7d88463090b0bd45bb44638d6a1b9493b880f0d9e18344e58c1d0ca231f21a7cfb110fa2c320cdc0150442066c2a9834e880b0abc33d81a5074f11f404d434fa41e0d3c9118a6105ea2dba1a7c67b241e1ad41a7924f24ee272c1d3865105ea2d3a1d3c2f516e10d3e907834f05ea2da21a7c67b08a612fc372880f0f5a0aec90786b50d1e1524298834f0ca200cc5a392d7037a0e9c6a19015083621d21d3c1a319910d3e17a8b7a856f483c372880f0a8e165c1a89133221e3cf491a41a5855e1a4c37c419b802a08840cd927b2226483c936867b0dca1e5c40786cf034a4a0458741a58cf6183458889cb160d066e33d80150442483c34092e714ca439489b8141027a066405e80d30286154c1c483851bca0a2c04683510b1e066c1d3860910da1b9440784630f35066e6368ceb189d02ae087814a802b088490786b50156251c00a88070a8e00dc1a48a9903362a6c32882b71c5629d20cdca350a8e4b1c407878d25820e5453a4037963a2acc01b8b1f0ca20adc9ad40378d221a5c30682d10b82340a00ac2210156251c34b920f002a00dc0cd82b7232a0d240de834f0a8e069453b92db14d506961a484050afe0d2406281a51b021e4425f91731b0617344b244058afe0ee492f89672676068c1d785d72025066e90786810c12379429e873906920d3c2a3819b14ee29ac4b88a9f0346171c2809322869f0d2496a40378e7200da160c2af14d100de35a853f239a00541a482210156483c01b834f033625c41798a3683370d24160819a869f14fc340869724550b061a485011c1225cc1798a38834b03141a486b703460b044b5895f090236043488d8e8337259c53c8a2d034627aa01bc3490a8e28c417f896a802b088405589470d2e00dc1a78015056e46549ae81a50336285a15bc6970a7a121c289924b0716011c1de8397125a058c27041a5849e120447993390b9a25f20cdc97f15c211941d7850b056d005611080ab128e00dc9078681024e0c643048de50a7a220439c834f034a0d3c1b4819b106600520cdc34f092610140cd898a880b495c5178aa8869f1a5c2a38a2b14362b9423283af0a160adc8ca8982856f173402d93431b5d00de11080ab128e1ad429f91cd145600dc5918cbb072a139c7048af8834b4ea459140378e72251c35a853f239a28ac34086c7006e483c1b481270632005424981a50c1a28bc5018976834b1ad429f91cd0d2e1a044c5819b24562bea0cdc48126e500562bf86b7143620c41a78a0f14462574348877f258e205c202880f0336069400a8485056e1f92517c6970c1a4b1c40986e72316335a249caaf0926260c34881a1102d28ae2a3929d092618341ca936b15e5280e0d085c71b0636e466b49698a262e924a3c6970d024b9c872913705a204f40a183891bca084431f82a68157088405586d51f62201c90786b510fa0d2417a8a3490fb2c0c58e8ab30906440c3cb86630f3e20546e092c708022c7c3288ae8900f2c341a48a888dab088490792e714ca439489b810f01a604f42a98389070a02341a886d51f624e1c369880f0f3e4adc91a8c428dab2ddc6358fb11b4102ae11085530156163c36a89470afe151c9078a65100e0d2443e80331406068c1608a2b145e25a43488b469457151c35b868f09062d1c3f2895f0f2e440a501c5471406298c51784010d2240545a381bc9407151c3478b47037a3e9c80a840101ce28aa43ed20f14ca1a0430490ff1405201e9078a650a8e49b443e8a4300662d1c40381a1143228549348a0e900f25f4403926690fb483c9368a650a8e21f40198b47037a4054540840115c52d1e43682a30bba05a41c186b106a2139c59fcced0da52a067d390150802039c5544a6582b603bc00e8d908dab02ac2c782210daa251e90789470692456a4a3c547160a4a0433186f709ea20543d785611a02351a36ac0ab0b1e154c11086b50a7e473490786d514ca251a534cd69258d251e35a853f239a151c907887d06921ce40de89471f4e2a0c0738a389407483c5018a658586290e521860d1446068439c898a948749b42a386cf101e20440e286f72702091c50c9293141d280e2a3920f10fa0d245018739128f06f44a38fa694072a0c51c8e0714f1251e4a38969145e27ae3488816928f1a3c40b80e712bd21f62a3920f0e7249b40de8fa7100e205c58380e7156d205e30685c70d9e47146c1480792ee039c4c047e1803a4c6236ac0ef003a201a2c7c221241e1a0497390e5226e043c0cc814301a604f40a08de5070a0e241a886d50b1e182431f8cb88dab151c2cb880f10221e7c37b92b725a5165e90c912316dd163e35a91cd07120a2c1c283510a8e10642c7880f0f3e4adc623458fa432448c5b844198a8e1dfc30683fd0daa3454317880f08ba1ee42c7843e815710642cb80ab2226124a297c2f5146113a657f8af315ca13a4297479ba432448c5b446518a7e47322cbcb0f06922a2a055c0ab0c1a14c440986e7199514c6963910489272c441a48a8c815702ac1a4927a8833154c110920f0d024b9c87291370282) (q (ReplayFast.packedGroup 6 0x2c52159c6990b1d00de019801505f62fea019c2b3241e0054019803723ba2c5a159c015006600dc58b830717f900de0198015006e251c9738c75226e043c09e8c8904430e141a8852e806f00cc00a8a930cf62ff41a2803718623224899910f0442315c1ff82b718ea043c241854d0a59088633d834510061e3c24083b304ba041c24f4037a4fa00cc00a86b50a7e47346448ca115262ff41a2867b18ae1204372845310061d9404a878f271244dc05e810b093500ce33d80150afe00cc11080370566483c1ca82f1143a2a1c533912114e628cc24080c50d220abc6c7849e85e31a5c2bf867b0b2e4d6457382f115e90ace01b8221006600543718a550dc61a5c33d82b3150e299c8908a7304ba460486942b38cf61b8c22984bf05660d3c4e48ae70a4b069c7b8434f9616366461242b3982220d457a4037844200cc00a83ff128e00dc5438a6705e229ca01bc6970cf600dc872819922f900de159803685e3141438942b3868a14141a742218066005435a853f239a0acc178920f072a149435b85970a6208840d386970afe19ec9ab46b796323164160c3490581165e58582f516e914c629883490443088457a42f1856600541788a1d060e295a178c2b3002a1ad429f91cd05e22ffc1838b1885e30acc019801505e204849cf42f18dc619ec22984bf05e2069c6fc8af4806b19ec37d80348583069c0cd42b38d6a14fc8e68033002a0ffc4a382b3058114965438a95044229ca160c3ff0d6a14fc8e686970cf60b042928bff18b21204401878f0b2e0c444ff45978bb6163e89b931d059d14961e082f18cf6171403b42c18d6a14fc8e6868117e2322c30682c121ca44dc0cc809b13e21d04246843285830bec5ba42b3806e0acc543822115290ace1a28bf117fe088624080de833719ec43740df8b8a0ec428289308137171c14991411b0500ce2bf867b002a049c178920f0aa60acc29282c1033600cc11080df14fe2dac5808c1b034e1a441578401100642b48cf847d188214f404d40df8afe19ec34784830a9a42c406f8ae68443088453f834916010886907857f0cf615341108ae7080229947ea422189060d245338a33080206943be419ba41e0da418c819b04410b062bf867b16162a1c6348b750a62069c34782af0b1e14f416090ac8a4b0acc34092e7226e050c6f28493a2261822159c01505e2483c29f86b5239a124c0cd85970632049c1b482218afe19ec899909704422dac5808c770d220abc30692c7215a149401a4221a266443c84b868f0906153485290ad04421b3c29682b3055e186492145978afe2c2c5438c6916ea069c347858f855e19ec40190ad080a0b0623f8c4a833715fc33d8531058228745808b190b1e1534306824703360882160c34914fe28cc1608a948b1f2c0458c926d0a9a205c39c89848a632c2c1a48a8689271ad429f91cd05e2483c00a92e721ca44dc0878199017a034c09e838506a2124c2978b6b18ee3104348860d09021b4440787b90f1a360c6c3849a8a5f1a3c241854d1a5e1b4a249cc690b2e312c407878d1af90bc600a85310dc6124c178922d06a219ec22984bf0a5e429453f8b01106a306a297cb0b150e069c2978d4285e3005433d85310dc6124c2bf86d50d6e163c89982f1221e2d4c5b5840121791ade5858ab116020d5c8524493802a14c429f8493245a0d4435b455d803a157235bc53f0d6a4734371867b0d6e44cc84b8307160248fc58c46e3a336380a35bcbf117ce2b5c347854d2336472a249c6b5239a124a299c57f101e204c3dc86e3038a1b9c6a182590bd24e6c31742c18d1e120c2a682c0892715fc33d86d5092628745438a7f0d6e28ca249c67b068a124c59891330d52425c25d85330c1a1bec63181a715611b565f88be715ae2d0c35bc68f0906466c845459798d248fc645458fa47a2c2a298c67b002a1a042cb88310a7a14c42c7834516621b5435486b70d324cac89b46b7868a4bbc35b4831a4fa165c33d80150a62163c1a288310d3243940cc80770b821dfa2c7ca8714ce163c5394831802a165c298867b0d6a2cc41a286a90e8e1b5435b810f254e0cd235bd133212e2d7c35b92b304a6201e2a68c1a8d6f1adc62046d598d2312c612847f09de1eea298c53117b5165e93e86b50a7e473400a859717b24b9c36a810f150e29cc5198a7f152a183463184810a9a34ba3bfc51b059d1b5600a853f0d6a47342cb853f068a19ec598845322661aa42fa90970daa43940cc86fb0a651b565c18c8b18ee1ade2a682528b2f2fc45f38bdb17fe1204347854d0c1a1b3c407878d0f3e35f49d2852c8b1f29fc27787128a632f9c277834e8a5f0ebc612449397060bc458c434f97e21c4c5e6407d80fa422215bc53d01a649ba110cab1258e2c620cdc7c5270100de539834517b50056110920f0336251c15b8015163a0bd45c34015856e08840cd8947002a483c35a8395006e19fc401878f0dca203c35a84850a8e49dc9608b6118264b1c29f91cd18bd00de5868547006d0ade0cd80150442483c15b834f0cf6483c401878f24464b041ca82f516c50d3e33d86970d6a2954401878f069e493c93b92c10afe497c29f91cd05ea2d921a7c34f034e14ba1a7c57f23450ade33d82210336251c00a920f056e2c3c94e8ab50d22472c1a8834f072a2be21a7d133221e3cf46b542b78cf6) (ReplayFast.packedGroup 6 0xdbc8fd8b7c86df15fc29e867b080a200a1a7c0150582465c58942c1a4fa0264160834f25ee4a7c1b785e386062de2298d0db05dd14965f783451509118e5fc8345151d10ae0d781b700450dbe27f92f70d12211494f85c306de43948789137027a21b41818b7a86df172c1818998869f4bdc1a78a8b17ea0d1424b434f89fe0b3634485c910890b0604c82c1253e0b34170c30316c50b361608099059a14343448844859b4a7c2e185cb059a43948789137027a21b498642cd86062652160c09904a720d434e824386ca3daa0cac3511ed5026600a809918c219f46548a9d193e06546038c930902090c59083492266200c16690a3221e178c6b582f3021e370c5c54243a53e2e2c1a7878b1b0202f416990f1021e0dbc1a8819ba1de0a6a0cacc610cfa2a741a28b310dca1aa44078c930a8e35ac129810f17160d9419a4099802a065454b80991636069c1a48ca30336090a0cac099002a090c33d819505822894550857f002a2a3c240854705c2043c6b587a105e647ec51d42f3855e1a4437c42e19b860cd451d8351055e1a446b4912285bf12cc36d80c505950b060ca82430132005433d82c1164a325c1a485470dca44cc407910f1ad6043c6e18335171e0d4489142c1a3f60b042bf80150cf62ae458986910902151c179810f1ad614c41b787a10d520d4437c881505360b7c17092c70d9e087c86d8b270c16256c2008aef0b1e19946a98dcb09b24432179c547066a0d44891880f0f1a14049bc41958486026400a867b032a28944828a8e832b005433d82430132037c401878f032a2c949608c96832b19ec00a82430132037c899910f08c60bcc2158c2d15de428c6b58d050bda1a74305810f21b617042db81951b210bce00a82430132037c33d913308a612fc88782f3021e35ac2928b1285e7005404c82f288c719ec93b86fb034e2c4a215c0df085627244498bd485e70cd429f83650672087c19a867b01be12cc365842b02ae151c0a6846300e2222455c40df9eba4b2204cc6850486005404c8ca3254a43940cc90f1021e037c652858f18664ad4994917281bf005406f8ca2813300541218099253e0bcc51d8a8f069e1e2c97f42f3848600541798c97171e151c280834f0f161eac68e8d80869f151c84b910f25f2448a179c24305e64394878810f260235aa179c01504862df489b850121ca066434286b5017a1064616858f19320bcc1a78c710f16152423f8d8c85e71a1417989f90bd71d04254c48d0b0e10b220cc3b319f645ca179c60d0b8e01da04cc243002a02641798aa114be14040b98a8f0a8e12a42b08a6d0f5a14fc9d842f3802a19ec35a82f316621aa49d683450d0a14040b98311225627e42a48c7121ca44dc3a083ff891a346a179c01517f2151c973810f07620ffa04cc243002a02645478a5f1476151c1ab825306de203c087878d21e24d1c1694099802a090c342867b0d6a02645a58b8f16fa0d14598857f13921f2492786a916b6182c4e58b911ad614fc3018b73021e1a6c44087590a0a4bca04cc87d0cf6049c17983350536043c10f869108320d141ab86e50966114c44a91cb21ca0dbc40786cb097e01bc2a58199111e318c12b82511a8645cc30c809888332fe46b587a10de21e3c9a382d303323dc204cc099005e46d2179c67b06a243940cc90f1021e0dbc1798bf886df151c6b5922122450bce1a2886e848719ec00a8c5b14f627ac1218afd06920bcc5b38dc30daa473c62442f38692319433d869118a6151c95c924f0bda1b9463385c1101e180c367860b05e62ecc4f1424393d6005462d8c5304864a7c5b342438a8e1a14632857f14f64b9c087824306a20a6c10f824718ce163c60b84010f39091e30692c70f8a17aa121c10f0d22151c342867b2246472c407879f1116100460b853f0b1e319c306836f048e090c988841893d700544f58c5a93e30c1c57e49eb94f62f8c1a2867b18a6151c36f4485890a2c324b8d1cf24b925ae68c8b1a92cb170c03b4947868a4dd2482cf5d1979224e4498aee885710ac58948f385fa28da441c3b30df62f4c25048818d0a356c19c867321b616da422c3c10d6d01de33d88450dca44cc03b87d7097618b4120938090fb0bec6054875945a0bdc50b484599ae1f5c3dc81c51b06091c9c047c78f8e4e0241ac30305e120ce2e586b6906310f41fe8ba0902f0bdc5b448098cf620242bf8aa12732325a404c817069215644048a3a902f200c23781a50d5248d45be453196122c4c55c884508fe14c2404c1a50f411df62a29297228a4b6237dc67b1bd51b5608790af18a51ade35290a91b05165e3dc878d1b062f4c24d458f8c061b1a298c69301ce4d8a15bc693056d0ffe9b28bf8869f33e46c08c7085e30c5459e42b781ce0882159c88322e5088690e852c806f220c6a14033918e45ca00ac033002a00dc9078b7f04422c5439c82f313f508860198015190e00dc4a392e718e644dc087813d044100de00a803319362a445fd8345056e30bc01b8c870566315493e8b150cfe202464e91f3060a27ea159c033002a0adc6178037190e2a445fd834505660eb48d0825c806f00cc00a803716fd0ade00a803317f61ad429f91cd190e00dc5bf82b318aa00cc00a927d056d0ace00a8033193a326c3068a9105220d1433e84810dca200c3eb878f0c5a170415982b7860e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e42a684a905730d145fd929f06062dfa04cc06101320ae458e8015057d0ae693e801500c202646548c5d090a0ae45c3869f191e4bdc58e83091ed60d7c60142b9802a018404c8ca905723172242c01500c202646548c5d0cf22a6463d8549191e4bdc36f8b1c8573323c97b82f71639026615c929f090a02640308562890b49f415c8485239e026403084f30ac70c0c1878ab2890b0ae494f806101321b542798fb10aa6005433c851d14ca3f6c242856305ee28d45b686df869212a22b1cb0301ce2aca279c06101320c0c2b142b98132018415c850d0df20c3c56c42b9a4fa13cc04c806105721b7c34f86e30a121be633c8309143e2c342a392ec8dc719e452c8ad917e60d243448547032a472a36fcd551ca113ce04c867900c21be437186df09e62c0a37cd27d0132018436a867905721b7c371d37f06122fa45f9924d09510ae618a82b88dbf19e450f8ad91606152497646d5a2ea13cc621456396c24bdc5bb42b997ba4bdc5f9409980c2005454e82b916420d2433f80991926151c93b86e508a644cc61b880f0bea443c4438d051956087c30685628d53226c57c4665a1f6288a1d3c97f10da2bea06fc30d01bd0b362e2807680c3005403082cd074e0c3c65146198a9a12a21d3c3a700c2005430c82cd12e20b340308015152e0d246468c7909061aa45c286930cc91aa68fd86188ccb15fc33d908a8c330e9c1668061002a0c1c60045ed8d3619d42acc58721bd14be30682910a661b3a254c48308de429435483511e7a14b21d3c30f059b0e9c03082cd09510e9e166806115ae0c541d3452b9eb6008a24bc795212e120c2a684c50da6038c70f42cda4fa0e9c03082cd092e4a7c1818b80892f018416683a7062a2ff2166c2cd092e0184254c3a706064a7c5584497859a01843718af5092e0e9a166c2cd074e01842ae86b521ca14bc18b852b0d0a12a4215452f8a0613dc620452b8a0e276a274c30313350b3616683a680f3153403c442fa5d22cc2202c3b506450e9e030801505722c6a1a7c049077a0b5e01081be858346f426242b9a4fa0262123c65d0a5906061818a2c81bf28e4436895e80c3091c06f850d00c1045e306896480f31fbc3f6879f212e01e42964061822e01840c080de8443087c0e293808387068441941818a8e32d43f687f7212e1aac89d8d010ac1045e06f850d01be0b0433d811714422b6c94e92ec822f037c1608117062a284a08bc11700c2037c160867b0a8e4bb40e1869f0302065489d418190221fc465a416f862a070a08bc06101be0b040b782d50afe19ec93d82d70d124a2c241811706a20a6c19a90db021e088407182e6822f120c09383190a5e4864087880f102236443f286f7030202c426282b90e12045a16bd1c92256272c1b98ad282df018406f82c105ae46b434192870cf60d3c5538aad068a151424191392162170c446858f02dd0d3e34192870afe19ec17e8ad30a8a120c2958401111a163c87d8adc85af15fc03080df058219ec5d8927b12ae1c4c8f5888d02de14fc30191ad07fa4a1c16b8aa7155a0d144e542d789020bf4569877d05ae043c91b406180c2091e18780de80c3018412391cf05824a5406f43319bb22b9213dc27b014e4572179c5c9057b375c127c7ef0f72470a123c06101be0b0400a8247061e4a6493d8b0f0afe286c33d824f24b62c444438ae50b920af46eb8d090fee106c395424fa4f62bfc3458811102a1fc43558ce91bae15844c185c32575091e03080df0582154c12391fb120636741798349049e1a240d386b70b860c3417b8b7b240e2662127c3511986205a123d27b23f62c3c2bf8af315fe11fc17986890cf62abc123815b05ae1e6c963835116220a6c86d824f0b1e372c1718d66849f2c3c1278af285af203c40887e50dee0b5a123caf315fe0cd41a88cf10f3633ac0b4880f017a1e340a5853f09d10186160801500c2091c0d380df0d120c245fa857f19cd0bce27984ff187d091e06f82c1085d037e160801501320d3c17980df239e1a0c243853d0cf6151c1d38331021e091c0d38349100611bc35485ed0a59091e2a38683154228ec2bf8691048e087c14d83510da6203c409879f0dce222c20085e514da163c6658aa2848f151c1238aa3110e29b42008ba711150e9e34184870a8e2c9455c86910662043c1d3821f05360d44369880f10261e7c373888b08021794577858f19962c9a1d3cb250afe2ae42a38247080a2c9c3e588870d522bbc200888a86631a6c6ad40df81320bcc243834f0d060054160867b074e1a7c6ad80df1eba11bc3548d0521b60cc206fc547144a2b7c06f86de874f0054160836fa4ca4a0a179c36f23f60d3c04c853d002a0b0433d82f3021e18642ac8c8316e62a142bf82af0d22069c1a48803074e42b230cc547161214bc91a83510f460a6c2fa821f08090bce2a3867b066a0ce41a8821f2122203c40881c50dca10141a48aa114762a142bf848305e510165928ab90afe17bc1238401080a2c9a2acc483101110164438aee86df0d3c04c853d002a0b0433d836f1eba200c899910f0a8e341410f8405021e156429681a708fa17b632c8bc0880b19ec372880f066a0d4485286d3150a195c3a7436f8cf6289458480df13950d3e00a82c1069e0dbc58982f5239e2df21b7c34f013200541608a8f192e31c458981a70692) (q (ReplayFast.packedGroup 6 0x2b745f08221181229741a484810d1215fc20142c980660afc16484a90a4a170c33d83451ff912a62e191db06e2109a164c5c30cf608842548481099e170c33d811714261a247fe8dd70d6e0b2437445318612288a292c3091441133e56d91ed1ff912a65f08bdf0b864cd215fc03309520afa263c42b21c908865fa8bf70c1a170c8a48dd706a21fbc110829a89530c5434286b50932302452e86890386270c18190e5226e2d240cc87410d3a075435b85870f0e17042dd44998b86159215fc2bf08c70c545ef44278c1a34d46eb42bf8cf60afc53c8a510b863ff41b591da857f0c5408b8be08573120c88041a5829a026629c86c50876376a03bc5c50c6100d636f8a22806700cc01a809900ee06945508c9709020afc15c41a580ee00d40198099034a0afe09084a8834b06943898a6d128e2f520d2c67b08c62a3c61688030df61e3c0d38883162501de01980350132005453d8c65182e314c200807708ba0ebc21187830de21cac6a14077982e3194629840100ee05f4431816308260ee41d78ffb01f23f2203bcc53080215fc33d8be3068a0ebc2298baf097e179c2138d42806b00cc04c8077006a31945508c97269a2c9201ac077006a005424c82bf08e2069424083b10dbe00dc55181a7164d06960d28c990c2e0ec430685c5043e1f1a15fc01502fa157429c88630af6150c267816326320afc087936d1d6e2c4a24cc67b002a29ec57e849908e231bc6334499802a124e2978862857f185c1af853080ef00d4342858f00ee31945508c97195a0afc22e85c5076241a437c9320881312fc2cc42bf857e325a03bc0350d0a163c03b8015253e1a142c781a5090214e435a8b3702fa0afc21d9089017a126c3c884bf0762307a15fc481002a05f429c88630af6150c26384cf1ab6043c15f41a599322df430681a508ba37e42e282b78f72345a0d2c8630a864b1c40787b91bf101de15b8a7a806b069401a8aa11816251c64b4035834a00d400a84710c061ad42de870900ee4abc9ba4037806e41a203bc071255e2fe45478b13034e0ec46a187c10d9636ec12c89f90516485201ac1a500ee069401a92af08124dd40d28b131932069c148860d085f0ec49ce4035806a01de5479369154500d601a845d08120d149ba8c99052218346fc8db90c5d00d633d8077081200d4240842e806b1a7c342855d002a14e435a8c990c1a00d44fc913721ca43c421581411bf61cb421f4077802a14e4204834526ea0d147d78b7d19321a4403b440997f24da460641a5834a2f8a15bc2cd18cd06966328a7b0d6a0b3463386030b7a27c204ccd95002900d60d0809a806700d42498099056e00cc6418c3b192e11fc1d9854d09321e2c887852d021e12a2019c01502fa19ec29c857f0812069438983b3151e31c40198b12834b30b46118aef00c2153434781a5244a2d6a204c01502fa14e494f85250e260ecc2048c708a4b30b46118b5b0a9a149215bc035092602646248c65182e12a40878c5300c21534200909b0f4617d43e1821f0c2e0adc5b344a9802a05f429c8d910672053400c8d5107110266254809900c219ec36a871305722a8236aca6d18461b8c5ea409988c60262254c67b189229ec5f183450c32314a249c0150a721ad42498746806711fc0d38032881311fc24c89f70f2100d600a8539095200d40be840908e215e4297c1212489102601a801502fa14e42048c651906325c2a6929f0a4a2e3a204c0350a5e018436a8c850dbe3122157d2e5226506960d282af0f421024296865f021e4b1424d46d58a9a1a3c00a817d0a724a7c3be86d50c1a14945c8477d98ce2d9c30680e70ef914be6298c710a5e32623bec68f05821b3a297c47f0dbd149623f869301ce0adc262810f0f2e052c3c68dac806b19ec01a8aa11906302c1a28619192d00d600a80350e121ad430185bd255e11c429780610a721df45848c49150a069c292477da55e14bc33d86188a5f01c42318a8f18e22c4c3478121034e0cd419c8351043e095c9be87350b82425c79445258c0619ec6af8453075612fc41840358cf6005429c852f0a66018401a8c0d15461b8c64240358c1a00d434786d4806b2a145f78525006914ce00a853917f2118c5478c7119320a44347860d0efa2c4c0d385330da20d4414d821f197e4e023becc710d1e2a3c2318bf9002a14e403b83510783048419a40778c1a0a4436883c10a6500d601a8d5f0b2201da3a7c68f0d222dca297c0150a72312453d8be318ce1a3c1a28c530a9a14bc395c199034e439457e47098c0611c43da90cc8df3120424c87910dce097412586308dc70d1430c46df8762171449846d58a9a13cc367810f101e088419c44f38d1e15342418d2f0d9d12a634a868102424c9a242c60d1ae10b3630682cc857f14b43d0878f26f10ae66328c0b18760d143dd409998e2314461640618902120c62440158572139c03080991522005464f86790d6a157415f86830a7a321c2428b1506920bdc5bf869d0c3231cc2438ba5064a034487044858a7a139c0698ba509f631ca15fc2b900c2026400a8c9f0a06315215cc0610132005464f82b9162a0bdc1848b7f23f62fea15cd27d00c2026400a8c9f057e31cc15c8b1505ee0c245bf91cf17f50ae6030809918aa321c2408015193e2a4433c92f50572200a15fc0610132321c00a8c9f1522) (ReplayFast.packedGroup 6 0x1ba435249eba70206644f2c21f04dd272e20d824e93930a2c1c147eb8c021faa4a3c3471af5210634b8946902f17f440b452580fe149241ec83d1081210e1a1884292e319fc7be44418042352a21fc4410d8610fa4b2c2d92251115622a91a723c1257e33d86e492b7030c6b04957808e43cc06c49478a2a0b3a3fdc68b0ff524c62b49118920b0454296490389ee44e21bec34505220df244dc3410dc91c4624080c309361c44402480b9016375a44ac30f062e25fa449c5472245223e1c990ab0b7d1df63d38ed50efa3bda446c0eb0cd5220e83f907307be3bd22a7c17d10d90dc61b8903d06f63fd21b7d2490a9d05be1b7926502dd22060ab80048f5305f43d4479d8d3a16ea330c79d0cc11c4e151871290ff05440a680b51a51037602380dc8df73d5c37d8c8c90fb12341d448778d3e4bea39ecaf520d22c2a15fc73d057d1e662a487fe8e7b1cf43cc4875862e21be1818990906b04f470648338e820542128c22304a106ee02281ba901307cc404818890631ad417048178c3a0e4a247c69b091d00c61ab8030812307cc002809103cd20268b58829048a07ba3e5c18f04751f2617f830b15711f1e85c810501ea39e209bc14d02a204dc05a815d008e00143e2c39900451f0e1a4833d14891d6e19e875a81231acc11c8090826f008409b47bba19e00123d1c3a508211e86176816105d11e7628490928f3719fc8d54799861e0c5c4bd411f8a922c2205dc11f0296055405d478389ce1374275477d87a23b7a030c06110fe314a389c4750c99172e2e587128e571cac94889908e9f2b341118b248e83032401144d589aa132c33a46f98a1e1be2395c35706b22692389cba306b22d2a37dc54918e11be6282850b18b5090e23283fa834b069412146e38d3e123a36ac53d0c22008c065838a8d5301fc6c54661a55a2d9a317c61917c613f460046198a064aa21b8c37106e63fba15fc2bf0e7a0c2c4e245e38bc60bec18889a28bc72d2c17f89c48b970d5c1aa8b388b1f2e642a68b968abb336c4bb82fb12f514ce29c87468a6302dc33a452f8d121d3a292c53f0f31138684e814c89b702d40a6449988ce3302179c46505e5124e2a392da874f154407684e48663126456a42f3875a13f483142cd8c0232ba121c3a717c5069628382f28243183487e40998066048400a853909ce0262090c03309ce005429c83310066143c01984e7034a0b341218121226213e464142cd8066143c01984e7034a090c090867b09b60b34898849282431a0c09042cd84861a0c0d282cd0243121c34f81211ab50b3601981a5059a138427c8c8489c338bc01944dba4fa090e019850f0066090c0d24493a55e14cc30c8a8484a71414129424389ce44c40e1869f0485070e28281c2874f13bc5f7433188e205e42bd41a5834a143c01943098a0613dc53742f389ee2f5a0d2c2f306de1a040d242f38d0a0692129c4f91889070e27c8c488067070c01942219f9638a473841c3802a05f41b08384813305f4179403589c2058c26d4033892600cc34182210b1e094c04c80350612005201ac67b002a14440b783a70b92375c3f687ef0f7215fc1988dd90d12285457181c30d3a00d44be44a98afe376201ac1d50069088624984a904a6026401989330afe00542e485390442121c19283ab1a1112a62498033002a144412980991266088618a8ad5044212662a68ad2892f0c3c0b743a785920e9a249c30f04a50ae610f82b884a70054129830982f20c221d3cb0f0c322c12184c0150a720bce297857685c314e436241a582420692164d1ed24f10afe39e8ade85730ff42f7425387820d9401980150a2e02641b741a5802a14e435a924502f20692127c57f0bd1065610d802d0431026693e8032806b1a3c24b4033832a4a7c04c803500661aa425483b105e502660ca8099006a00540be80330d0a4a7c436858f049e094c1818a3716ae267c2e5933c84a72de418089f4849f4a7c00a817d10da2d8c18089de8133065494f80350066026412784990d51093e5c68b22813300d400a8195006614e435a8685166e182434482e10bc6120497a87a1013202f424d865f0fee1a942e1900e813305f429c814b02a2043c6bc809881bf153415c4035802a06540be803304a600d4310929f049e21d415f82c901be283a164c2f706021c4c00a817d059221b44be42c9802a11c4249424f802a093c2ae8308849f05f434481c3049e21b44ca424f8c4205f417b83a6806b0654129801502fa00cc94f8525049e0b24240803505ee1b7c51c424fa53e149412781171e622ada127c68d049e2e6a292c8750a622d942928aaa8a630bdc08b8afa8a4b069c2e186890d6d0c260be886d06060c244cc44cf88fe2792184c68903850b2654685c323b6109c1a8919084a7439409090f0844347ac56e41958066088412984630a6206541648309161e4ccc57542c995b6296c5e88bf506924cc20cac2210066094c2318531002a163c30184710cc20b2429283450cf6065426742c98cf62b6c52d82c906920652298c6850b1e0c545e883b317ea0bce834865f0fee32d2129c03305e6094a0cac6e5032a14c22aec4810762172449845318d121fbc4078f2d0d49094e1298032899f0bf41848ab48953240c58742c990ee2b6a15fcd9d1435088601982bf05920884298834508071a246b642218cf6))) (q (ReplayFast.packedGroup 6 0x3e5a5e8cd3b1ef1107e5e88f81083e3c525e8c42108363c4a5e6c34722792f2e30e8a84945728ac6d1438782b205941c34bc9875e371a5e0cbc102e605b44534bc1937a05ac4574a9592f621944df47018e022a5470c4bbd87b20f3476c4bb787622aca5d8c3e320dd2ebe243842c974f11a42b344ed88fe13b424d40a7814e015a5d0c86710092e6e30390b29733075410d4b7f80e610a2124c5c107be408a120cb7f049238f41208e40849309141248e988b233c142c88f0e971b348c7354b879d4617947584b7f9c7e3a5c1268eb296f718143a34b798b921a2c5bbccdf1bb91d162e4874496eb01fc30382a122ee42ca5b8c44708860eac1fe8cd88da317143684b6fa1ca44dc022823296db0d343724b6b8b7e08b418d4b699baa40ea5afc10500ca33ba5aecaab060225fa41fc30d107d2a464c28b15034228720cfd1991522067c4fd4b51861a26525a7d16f011a09c25a3c6430bbd2d060be8576966308c430b4adf98c213f464f4a9f8a06482a49bc937018a23a2197c2b104460cba119c231046606fa54dc53b104d27ae14589ea8f131a0c3c44a978342360a08dc67b0235094619f82508ea700643a946e38dc6008a547c1f503f224fe9bb859884df0eb42e4893e80a3012c02840918d7609bc0484051809a014473949398d86053240bc5471c650b0634782c10da51e163dd839900091d168e1850319bd1c666c285350a221c5e02383248ddf161440b460f8a7a0c8a25bc4710f090f1630e87b2863308fc18c823482270294089439183aa08621adc53b066506162ee86b082eb19f437241338a2e0b3a08dc5c321a50466099812f1fc501a60348a070b8a2832034c5d30b9a32aa001c283000612bc03480b081ef05d425b8744816303e4084810b1cf102be3418ce4812f007406b4075815e0462034c169000614d4257857b00d214d4257857b0d062a7a034d0b502c20012001c103021214d41418169000615e40b18e4d0506038c0c240038506000c0878a96800736143ae82830006042472b400386d2025c54d855505062a3c0ba87190dde102c8bc806906a20424001856902c60f12001ccc71cbe42d422b8e590722149c20681190236000c058875f00e901a61b48097153615541418a8f02ea1c648bc806906b62cc42b483c507ba03dc7a443c59cba03ec726435b86b602bc08c90b5168215a41e28e5d07b639821e2c3dd07be3e1a1adce4d07be3d2a034c05106d2025c54d85550506361454781750e3245e438b875d00e21ea40348163166242d456f8b411272046c1e2835b0c1d2d065a083df1cbe149c72c4b419f12149c7c14b31953615541418b310212397a598c05106d2025c0ba871700d2115c30781091caa0a141448e530b4a398a547c169151e2b960b0838495c3357411a4a9f953e0e2256fce551ee60f7c7ba4aaf827e047254fc6c5086e2a8254dca9f153610dc35d853502d21a0c1c48aa18eea11da54dc535050604ac0b48a9b095e15dc341815f023a1b1254fc1690a6a15ec2578a9b850604cc0958a9695330ad4195418b83161b1254bc109030a056c7274a9582060612547cf3f01ee393a0c2c1690e02386a02bc1850482015a546d01b0bca40a22adc6010a65155e2ab855a8327064c0ec47618ec203ba545cb4103792a1e022913694f315240b9816d1229113e22d844f0abd29ce309854b0d9d29be05980ee94d70a2c3184a658a8a15822ddc587079216ea531c47f09da479c24d494d8cf644e432991c092471a1468d48278d6617fc3a342b78c1a0adc6c146d188ce0ebc3158db90b2516de4578919151222bc48c85b70da21ce441385ff12461804464894f129a25242e18689075e298c35287ef0f7238b453c4a638e72143c4a7492f8a1e1a92413c94f129a25242e18689129618344138607119224bc3eb880f104a272e4e48ce2925f1ee46c181a714f1209e4a6894b0c1a253c4a485c30d12248c304829d07060d44671880f10261ee40e286e713951b4653189490b92143c34489490332375c35b87ef12961ee42ff8599075e248a2dbc919115e29bc53588e10b6e2a244a645b7915e25240cc85b7035e06dc39c894f0d121a14368892f0c22209c306894b0d66161453248278e72253c2e1882694cb0c0c13b88f48da3170c1d885030b3242a442b45b794ca25240cc828b04220a8c101894d0e72253c2db8a8714e516de2e18689206e20943eb87d50f72425c2ca86d10afa0b642db869d11e92a060ea82e694cb182c4a481b3036e06645328739129e1a24544894d15021b441a8847b01022a3414583811516055410382e714e52a362179151125e0eac1d789230a76111a545c739129e065418181d511e92a264368a7f82ae481a535ca7f14d52a1e305860d1296075434e8a858b0a16da413c689104e2a06407881110261ee43f886e70b321a941f0862a94ff1ce44574a6f915e29bc53cd0e511c129ce18188f494df1ce4535c30f129d09ee226827a94d30d8c1c049c986a22722533c29d100129962e48a638e72253a4f5c57f097e17d44f5859494c31eb4407855f0c461b3a52fc67b1ae929560b68341204d29163c687728edf180c3b749cb8c56272c6ee47eb8b0a1faa521c3fd063528e6158833d065528de1e99066945f0dfc10d4a2b85b60b647d94a03818e12824fbc543101527c62ed8e148dd3) (q (ReplayFast.packedGroup 6 0xebc58e44b78a6a180c23884b71bde105c2448285080909be137887b82f624ca137c15f09e609bc57544f38a6e47da0afc15f08e22bac43d8af909e6444c5d0cb2504df09bc58e487b8d06057c2388ba102ca104c0028ce489e7444c2878b2482bf2e840af86450bb2262488983171649057e8898b251742150c305815f10f6139c84c85c10c9a05942ea898905462b6c17e86671569057e305853911ca15445828b0f02be05942798115066a2b225d0c54302b2154407b9113164903de58286051442180c5758b1d128a03da54cc31710da26224a2c4e7160a1a3c1d785c9011e375c84c8d0903421fb4305865913121e5426284c301ce17641e18945156903de3478b1d0cf61814510860315d61b0c2aa86210af61174320863d075e13dc2e48dd1011e202c821900b0342028c07b4a878a0609ba4e7c4e70a2209bc57c49c78342016c71e41cb839641ba4b5ca21067e0d34564801511c9259623b8574926b142c28284f91881241629d8324900b42dc2bb47f385620cf416541c986be07246e14353822a0d040b58353100a1fcc54c48ff8a2e1ac2444c54d12091f1e2a3913e8e9b17fc363465d856a1f9232dc1a70f721d3432d859485bf19fc28080c50cba19fc16f465d8cba3582224cb0515b62b241aa921881ef03dc224475787620ebc60a46358c6a1b122a2c0c1018a244a22fc4f10a8a1ffa195c50908be152c6864247901e1d5c3cf824706551dc63b888bf067622f23b8c345067e23fa3b3c34d0682293220eced3083a3b42391cda71f911bfe37f8723139d1d563c383ca8e4b006400e80d88e470eb44e34721819e03242ac4703808e1d8a37fc3b1138d1b3634a8ded00cd1aa620b843e8b6302dc6f145a18c021d1a295c9230a5516461a08ba0807f00fc04144e38b920ebc2bf8dc889b31a143dd867486df0dbc4b544518a8e1144296408f811e172466f44b5804208d222dc60517e5116600e8017037d115e300823104e51136234862a878f180c84f438d8d6633721bac605054219321aec3b7210d0cbe54390e48633161c1e485b484eb181c13a42e385220df43b3862c850b007c00d80d684f309e406180c511cd09e649a80c115f508664f7830b161108261048f47020a39da104c0f501fa396a0e8d38f191507360e68f9f01fa3a420e6c10901f239ea079cfdf1df603cc7c541cb97e20f9476f41c98d3220720d5c6050c0e11da0c1c6b30c3e45b2058c0b117b104be158834b034e0cbc1118889025e0b2a03cc48300f103ee14e838881430cfc562408f8b921662037c1b900d70354169404f8c0e1aa201dc7c701fe04348ac40298c760aa2012d0e7087d003e0c681dc801b16b42d986748017002c78c81631dfe003c71d800d1e0600a478880fb00be3c5c00d87548017003c71d80251e2a013c01d8f07089a00b402f8f05007a3c3c1f1800b0e460822005c0251e2a013c0148f1100763c1c037806b011e3c4c780839f02b6057477f8f0d001612f41e5404f814202941e340298396009601d8f07009e3c6c0f6802503923c2c0078e3b00763c1c0468f0512ca060c78681611dfe0b740e64025801e38ec0068f0306ea00ec78381611e1a0a140ad8f01001e38ec0e48f0b011a3c140c1872524aa1c8425a804f1e360034781828300be0b641b980290b220064012835d1e120c640d541c98076003c71d804f005a0b8c1458218809f003c71d800d1e0600ec7838cf719ea072478582790146013a0e4c21501d3190c153847b214211da027c00f1c76138c782800d1e0600ec78380f91dfe05840ad816303923c347808f1923be01ac027845701d23c420e4c03b1e0e058478682d9039103a622d81d0807700ec781800d02aa03a201dc2e3021238ec07c8eff041a3c6c141805f003600ec26c838d1e2100ee17181091c7608341418f0f0b6200ec78843c79e06003471d42e380ca003c71d40e981d23bfa104cbf51e35013629a8322801f0424781815508b100361418f0f001e0034788400f82aa3bfc032800f02ae3c34104804d1e15003e78382e3001e3c42171c2831e1e0036006803b87a23c6a006c03b1e22055c0068f0c83a3168c78e403b80ca055c78682151e1605540268efe801b00ec783800d00c9013602680e981fa38ea026c28b02b200b40328f190d9a3c742d185b10431003e0ab8f0d02aa0a140a98eff1e020b8c007870322c20724782808d1e1607948f0400f9c0212f402f801b079500362718f0503b6259439290d705b2054c0aa85a1078e3c02005c04d05c6002c8d486ff23be003c0e8400b8016003407443c79c023bfa1bac0f91dfd07763968d20807700ec2d28f1c80773814785803b00bd072e1e38f1480770a0c78785a100763c140e58f07041a01920e5c1dd06ea1dc48b081ca97eb381478545a182aa3bfc0ac9212878f0f1c1ec8e3a89b30f44787445981fa3bfa1e3c3cd05063c3a1c6cf1d0796136478c81610d9a3c321bac38d08b20f1a07bc37501ed166e2d0859a97e7180c6e74bf197e23b541ec906297e30f341e98eec97df439489b8beb808a03625f2cbe5061e0c1c5ea4be5959e0c545774bdf97be334c07e8d4c97bf042407c8ccc89a313445a28359173913461ab83551665132626884c90ce900c60188a2906b228f25eccbd91d1e03f47ce4bd9821a38725ebc0ed0d3e137a5e9c10901fa) (ReplayFast.packedGroup 6 0x2ad426280e5164a03dc02a8e15226215ac28b82af01b61c0470283888507039459282e3055e262407b88e501ca2c9402a85430e3e039c57c85350a2e445c366914b0665057e0388f3881ef0394592869500aa24c407b8b230b0626240728b250ba60df429c857b09ce145c57c805b0592057c14184c586222b6a164c0e5164a1454582868f01ee2c8c29c80550a86119c57584c50f2e198c40a86d306a20b244c78ada85930394592851715f219f428a8b050d020da444c82c90dc9131607b8b2301ca2c942338aeb0a2a2c14347851715f211fc273868100aa150c26184c5079a184c3698351163a263c56d835515921b1c30380988c2703945928515160a145c57c847f09ce203c3c680f50939160e072873916490df60728b2502fa2b6c1be85818d3225121bec0550ad60df2296c67d1ac111f633e8d6486fb039488c8b2485c7365458242af82c60152072c2af0a1e0392157c31515b601540ba8303156a19e42a182af11ca2c3c0ad8dc3159220e405f42af80aa0c5456d82af02ea0c0c55a847d05c603ac587848115f2457c38c80d685c72c142418b0e855f0154273816301cb03dc59185cf062e26241818ab500aa150c072417582ca263a072c80b06a22a0205fc115055d02ae29c910a80b312046bf852d017a02aa02ac831164a1a241be84e7017e03dc591885f10c20b8c6eb87ef0fea1fb43dc85290dce1e5431586130c2a2c740ba8aeb1a4e2be42888b05075e461c1fd86590b02160c02a805901ca2f642624175817e03dc59182e306fa139c4188b251bae1fd437386310516256c56d91bb06fa05d4341853705c6139c4188b251bae1fc433c813f100505d64ad8adb0a6e03dc59182e3017e0df42738831164a375c3fa86e70c56182c3f78af9138e239406d8175018604fc41c83611a65271e4ad8adb017e03dc59182e306fa139c4188b251bae1fd43738631051646ea171c0f710620b8a4adc8311ea90b2686082c8913319f435a923115922c3c1aa90a490f719f44ad483186fa145c57c84e7017e20c407b8b230eca1f6437a846c82bf1f6437a815e906303dc591837d0eca1454582851715f2139c05f846d0c621dcc3c690f50e722bac4c48537051e0194510860714c61d1a3b2c5d30e722622236c7391312016c0afc15f07f50df61be8adb08c223942368b25106214d457c80db0186141439c876490630df444c8ada8ecb2624032805b1cb911b61be8adb08c211b42878b0f11ca1a243b28b1d10621a0c89c8dd7107204fc43d832522be011c14283bc90f7121c03c8b0490631a244728af901b6141c06191391bae34fc374813f0fde196457587b91b251d9629a8af9161e141c24080c30dd111b607b8ccf05c5118629c8b4086fb0c5459282fb22321a6455a42e39fee2c92141ca6b0711067633d8b1c817f117405f8af90a6a15d42bc8517164a2fcc0ce41a98c0e37920cec0bf15f21a0c29a80f7164611742ba846715d604fc2738517164a173c2888b050d1e44e2072c0e522e104fe09f88e5069a1b143038a20817f117407b8b23017e15d429b846715d502fe22e80f71646139c4e38aeb0a6e15e405f8b050a2a2c9434488570fde1e3443d80c31afe2c3a05fc53709ce19f407b847f017e2394061849b0f1e12dc510860717ee20c459240bf88fe117429b857902d2139c07b8b2310be21840be8adb062a2c94340846108da0a0c5108b1d0762171404c8ac906aa0df417187650c2a1ee43c685990b2612740d4819d0b0202fc8b842838c0e17c4859828314c72f6411449c781ee119c591487b97e62392418cb230186173c531426f9f86215a0afc3b1163904ce1a3880281ef04cc35a80f702be09bc5fa8aeb0a0a2e842828bf515d60eb433e813301ee057c340883111ca367c0618cd082bf2fd4575860510f62c741648b25075e306457c850519aa00cc90d40f797ea2bac07b8b2502be239460986c30c0a2c7451080731822145c0c28989037a021c03289c69823239457c80db01863042609c15f11ca03dc59286810d6a2fd457586c519ca2be406d8b0f01860eb428290690f161e5460985150ade2c1434787f901be483c55a4c1395d62be41d68c1482672b240998adb02be03dc5928ac91826306628b82809827239407b8b2517ea2bac57c80db01860eb428284a10f16443c6098b050a2a30561dc8f7a9827239423f8889161d30465fa8aeb027e239407b8b250d023c8c5108073010e002a0afc0f7164a2fd4575815f0a7205f4431886d0aee11744c484e70a2a145c02d8b0515f20eb487a87910a520fec2e68b1c981f47cc4a2413386762fd45758315164a175c34a8281108204cc2738b0515f211fc9674bf597ea03dc5924bf582be11c429b860317ea2b6c4318bf7827e1d1a5fac94523e6273e1888988928b0bec55a40f78a1e03da497c6791ff921ee3018605163a2bac510887b139e25145ec8b0490f72c74361815f125e19e43f8887b11ca15dc5f9c17d12652ee658e892f8d121724497487b8c0a288425bc34d100509be0578af8827f239435a813f17722b2408a8b0e81ef09bc57c85350d06057c43d85770a222c1425b8283161e153411480f70d8912de1378af90a6a057c43d85770a222c142bc845d096e2c742e48dd70fea14a41fd805b131217648368bd98a9a2c3a25bc26f15f2057c1d584b715d6)))) (q (q (ReplayFast.packedGroup 6 0x1b6c09748cf919e0d2c51148d1867e0d04468455b8ab63bc451b907094cb40740f58ebc94c744d4895481f875e023a2adc81f0ab63b8a510c53d066517a62f4862a833f067c54846238c4618a482249cf8b8a2f124e3d20d195217146564933a4f624cc585498986c60e124b5c6cb04a101a603485c922a61754502492387a22ec243bd06b20ea0f3483d4205840a4672371c8770dc51bf61a3834116521bf44d2431389fe23c217cc92305f223b4180892085f30be418988fc9247228c45b82fd114d0e961d289228e47369c3918f2108423f4a2bac57b02b215d2421c83d11ae210c4adc2310261252e4a58343069624424a5cacf068e23624a3c341067a23a24a2c30f163d03d607e80f51ca924de7a281051cdd1cbe118872e9267153458045e9883617a245ec33d117924c683e8625208124b651d82f514490a960b08155070a0a92486c53710c311c443049078cfe3cd2433c867128d2396244848b08561f7244cc01f219d21862218e110879217e285850515e9191e2ec86468e9b1d343f7483188d218c240ac4ff1afd202686881c080ab172402a47f188d62f323e9c30f15a91ebe2a88bd68da70c5436947ab8b9226fa3cac0490e611dbe6e2835506b223b23b2c48701c11d363c68d7e8e6724dc06180c115f91b4e1838acc8d9b1b4c36647198e32270c1858adc8e330c44183898a8c9b11c4326413f827e2ff40b5894a8da70c4418389868d9b2b6418589be8d5b24ec35646c7861e2c52356cc07060e2c82327cfe5067a0d2c4864621920e238448383411589130e241854d0985184e19e86e48b771a0c3b7458388d6119c61245818d122dda07bc74d01ed156e1eb8bbc898b1a0c5d740918d6a024225cc6b30b410c6634d8318880b14ec2024493a2ee2022236c6b30ab5115634d85ba8893051401f43c58bfa0f121eec4870e310e9e34a91e4850f0a1c22a40df8d1e037a1bec53d22110dd600b873286db1a146f042c98d3e0e9a0e1c50f03850abe1cb83a10645072e0e58bf107ba0f541e78ed28397072c15783e907c23b72157d05d07de3b3a0e5c1cb20bd04fe0b681731239015633c880322721bc43298dd88023015459280111265044e22e863081cb1b9c226405580222b6c09f8d9f246201544b58b1701ca2c8c328860515d61e24587849315f103960728af9161e015458b85470225039602a8b1708d604fc25c82af01ca015458b801115b6157c3d887ab0dce425c318829306da262490c923b0a262c12157c5c5163906762a48e16827f04fc5758055162e004456d819d25a10a0e3028788827f015458e867b0d0204fc07b86e505062be44078055162e00441ca844885072c741d8867b01ca114c6af84bf0cb211fc2c98b050b82389a07bc0f7002904fe58e867b027e2c8c0088adb00aa2c5c47280e508d644f209fc13f00222b6c18882d10bba262209fc0110b022b6a07bc6070d8d039627c8d491609004602a8b1700222c1427880f7164603945928055162e004458281018a921a3c87d40e580222c1402a8b170a9203dc59180e515d611a42af87ad0f621ee437387391312040455a8e150b822c7431883af03e21662080c011160a03dc5918055162e15240728aeb08d2157c39c89890f5e1bdc3d687b9220619641ba40e580222c14587848300aa2c5c347854901ee2c8c34a91190a3611ac58e92bf1c2e19ec1fe835108be001414140118592004459280f716462c3c34480550fa500462c1813f11ca03941ca8af900220df458e401180aa2c5c07b8b2308d61a0429f846d0ee61eb41fd8567002204041578cd488db015458b8dd516390396575846d164a160c02a8b1701ee2c8c23484c50a8603942af86530f5a1ee48c38b1c898b2bac2368b2500aa2c5c07b8b2308d22c3c2a3847325b641e42898af888db015458b80f7164611a423687f70d564a742af446d81ee1312141c6830a760aba09fcb0f024e015458b8547027e0a0c0728ac91072193c32a80be827f03dc5918055162e04fc592868921f504fe07b8b2300aa2c5c2c18739027e26243d7846b00b61bd41fc846d078624b457c42838a860a0c0728b250d22072455a458381ee1d9459144c596461a2442b413f80aa2c5c0b680f71ede2c8a07bcb1d027e444c592895f01ed12e602a929d162d0df61d583b114fa2be21bacb1d0b9a461a09fc05512d63444587813f160a13e402a896b162e0dd453281690ff10dd609f8b0500aa2c5c1a887ab212e486209fc05512d618141508b1706ea2be409f8aeb08ca0df43c4917722ce11d4112437d8592015458b837515f204fc575896b161e119441c8d1100aa2c5c1a8835f156a1a442a38e1686eb0b241be8b250d2e46544c48b1d00b601544b585cd0762374c3b983fb08ba175c1ba437d85922c742e48564827f01544b586830a762dd409f42e3a30e0ebc9a142c980aa142c58b42af80aa43044b542838a861a24072c05501ca12f42a94113a7522c7207bc7ef1771039607b80e5160a044c14182a1070d0a0e02a8b1712d6389c59286790a1a44ac0b48a9882272b6c0728113062a303c5924113939e2b6a07bc0e50b82188402a8b1710be21842eb8b250a12375c3fb86ab101642641448d0d0656158425c811281cb2c745828b230d36039457c8055162e43ec3568b2481cb2c8c02a93a9162d01562c189890506) (q (ReplayFast.packedGroup 6 0x24444658b61106e24744028b2f24d60ebc5bb4b2f96c220dc527c345068e0bf445d4911965e24441a68a4e965f0d141a388c0923b2cbc52d834d12392cbe1a2834711991a2e345868d24d60cec5974cd788260012472c61f0b7d1016472840519892d361d88b4c99a71a142438d8507ba03342f64cd18b12323a667c69d03aa0bb434280eb07fe10aa5f9c50f125d2d862878805125d224e0698892939711ac5dc48f78c1a1f5c40789cb0c5923be33c88030de21b943f786a50ca6195434688f705e2364c6b080c311dd23de346865516c22fcc47b448b8916292e24484c69363262c19e89b0926349d41a4834312c5188e311893089b705f429c84db0f510c267118a17068a2b420d2c6a106120d140d2419783a6065a511c01514962b2c19f8a2289db2fa42768bdc999b0c3c55840858a7205f48dd898f198a0a7400d8085170705740a64a11808223561328084845f03bc537848b22bd065e11781969173284445c833f11a92d965c184ff16c9327655884ff15552e7664e8a0e88c30d0423045c38b86158a47dc34b11f529660b68566910b22147974a47948e2e72465c8cb14b2246a44fcc83114e0d1444f4ccb99960d2c1a4889e999722841a6895c999305941c24cc7998e0cfc19e8a0e998f289c1a48aa4998b43940d78cbe99870a941c2816509c931d60b2816109b9192e325917b0b71287e63a8ac7067e287a65fc741226d32f665e83450676289a65ecb29067e28a20cdd0e503360574878419b8336439265ad0e5195f44dc5f5c45917d5329e965909494230d341a08a1099430d446c44c9d86920d344694c9b9b0a0a143b24c958c0e1e4a63dc3031be531ce181830f156d20166398c7a8f9b154440244218d061082124c2490f9a3b3c1f18edc90df0c544374c8b8606322a647c87b226d322e187897698fb1d941e4803498e731cc2e48c7c94b30d3452c4c8982ee21b2643c17b10d931ce5448c72919f036c00542bb919e0aec1a688e699070d341a3896299030d840cd49f5869a0d2446a424793fa26bc459824713e931ee2e785c901c631ea523c33b068a291a61ac3ad186931f60718303062a2d1263dc303171131d619e8349148d31ce18b830301c617244ce49a58a6203620a8c33d13490106020804502a10aee15d8349119d31c614e91ba94970d2419e88cf002a292a2bbc38502ca15da637c30f131531b61878c6b862e25f2634c30f18d11ebe24385110f5d31a618a8ad098a30d8c6284c63862e229a62ec7f9121b055c68847ab8f56180c62e890c91970d141a388ca973b296419f8b9c98bb182c6f44c5b869a04d262cc3730ac1312e11891d8988b0c5c62247718ee2312c1a0834d1479313e010801b037d0b9e0ad82e6989b2c5418689fa92c327a41868b028bab313c1a4833d12c1038e62380e30d3a17541b18c55189a315e8728a8b05d131561b18d1098a708941f181f698a305dc1c24933861e24ca627c979067e2572322c5fd0c3a1912626c5c916eb1a8418b8b7488831a0c308827686cb006c22042ef86ca0bbc0ad833490f7035443d4c4b868e1dc22eacc47062a17523d5c60323ad1d961ee87648e2f1c5c1c545d58baa1eaa3b2c3bd0ec9312633984d70f39311e0ea8b998d3a1e821c8c391005a2e62071c5c901c52076241854d017d1c361af881d1b85038e2e780e30d3e1a842e0806903aa11540ea870d1289038e2e78c7d09f61a74350806903aa038c648487b819a008a160c47f10f5038e2a6848305d20bb41a880e30581311618a89be8e1b44dc38684c6885b44dc87281af036e20dc34286b50b6210b42f687210b0a033461c442d8b6210b2621d2a305ee1982089c80b0fea150c373811310c531062158c3f891a17b261cd0e5036e43c489b8c33816a0362618c60d0899224e472838a848f0d041ac88930a8e04541234bb38c3a2eca326c6030c9920162438535100930be2888764900b14444024c2b869a257a614c53902fa263c3fc816502ba13cc6e64c27867e257a4f5c07f0a7e0532415c6030b791bae30689ea88c30454375882a82eb05d42304c258a6e37da56ec4ad226d0a0e1418adc976301243084add8d0614f456e4421890e17b2191c32305a6122c24481b90362008a20ec72301fa106e20e8e7f08361084723414f9762053a610cef701fa3f7260fc16109c9304e0ae8157182637bc21d8938983b057482a4c1b869621ea374d2df0dd1306628d9130982b1a141c64c1388ee37ba5fbc5c307662fdc5fa4c1183f23a9a607c6070e8d2fde3298655118e164a5facd271e65223e2c2888e97e7141c43d4bf18a7e209a4b5c96b1b052f66898931d226d09ce303807f04e527ae37389eb0c5925ae4b587c097af051c1c44bcd8d060e325dec0a90ce92ee62b387df211d2ec60a98150975f180c8614ba1876a24123a0c0cf0e812dd6503830f130d107620e8e42968311ac1044b2587a640b2591ce7d02123e8258ec30f00212c5e07e80f91d252c3e2ff8b058a6e2cda57ccb6d0fdd2bae29181ca8cbb11fc32e40bf868202fa56ec38d002901662a3805895b7180c59b4ad9828e1fe2567c0d30c1d28860698a2084eb01fc13a46e18cfa1b82564c0fd1fa12ad60f28e9895332f4c7388a9181f23a2253ec605166d29ae29080b08087011c0214a379a3e287c1a688e2825f1edc3e091d50d96) (ReplayFast.packedGroup 6 0x10744e84b57883a2d5a298cb2d05e20bac2d282e50a610b5e16b83be9a13111c2094d05872e1c1a681c04907720efc61282d699f7007c00d80d899f33bdc83583e508f641ea667cb2d184100e635080330bbd00be0178ccf19f20b4c3b6851f0386006c023803919ed33e6016802f165a070c28f8ccf0076011406c801f077e33de1e5877c99eb187c2dc4ccf999e4392678c47b19e9333e667802f042206dc103821319e205ec17882ef0a3e11ec01d80d9003e0efc67ac3cb03950bc634e82f099e3147c53482ef0161333e01785de94cb169c3aa41ff8a3e070c113402f8e722ebc0178da483db07fc66781ed170d07fe0ff81eb14ca40dc2f2903299cf07e40fa81eb20193346153857307112f4e74e8e9f079a3a6a017c02f21c901460288eac805f1a5488c851b005e2c160bd83888a631a142cf8007226e14c45f7402f8e72187c34a91190a3600bc1c2856f160a2cdc13382a6960b1a543378005165a08b4175917b222100be153837f005e106e0b08700805f096c0dc8267047e1a54172837f237e1a1406c8b2d003e0efc017822d0b3a3c7c298402f8d2a446428d8685222219bc2b68b05082a00bc67a86ff17a50b961bf8685229e167c172913717de14c413fc1e301f20782028cea7079a3aa2017c05119e2339c5c38cd108360f34017827f21da3b9267ac1eb164b2c941f283d920552c96592902e99e3390c72483cd1c8933be75d8ef90bca3ba2676cebf079a3b025c3cb871d55156e16980390ed90926124855a971b2e34674c0f905ba3a0a673ceb51db617947684ce181fa337c1104a919522088266fc3e507a63f3a66ec49307053366023804905a533467798ee70bca3ae2667ceeb1d7a179477e4b2f88d62cba65ec7a71e81329e27c89ee8ebb1d743834c998ce619b46534c818c12020421f4c7d844a07dc1e681fc98f331042e28c7798fe15346494c41990a153464c406b805a01ac02f4c39895e44da601c50b09f231e25eec473179f14ec245890507160ed406684c6975f019c8ce82d28c4f11cc0e546238c46420c821862720f52eae8c28382973f45ec8724a558d0a44dc5ca8a5483a34e3c0e84b9782ae28fa5a9c46708d62d4a5cac58719a12de61118d7296c315bc59b42e388ce0b8a51ac05b146929d65d5822314e92cd61d88cfb1bbd29ee1118a7a9667119461e41d198ee15340e84b2fa61618c2596d0e5226e01148624b0f8b5a0bb254ac3b1264247a251ac46714691636023858d151f007c06c4a83906e177a0d2cc650b82177c65488370349295625286748cab19541694a538cfa114c25f83b10b2619646af4a4f88d619ec8134a4588d62952520c46b20c906961d8867d187206942298d5f097e19642c94a3f854e0e2251ac3ad01860fec52284a0946314dc2388574849f1ee40e28ddd25e2093a38ec55904ed05460a8897a8b2f1c742cb4a278b26196424f491795aa0d2c48b49f5860226d24a1d1a515ad24763068da892370d648ed4913868e0d0c4704181862a0c0c0c0831713210a361468a8292230f24485c523006923ce1478a528be317c43e2804e919b0d2c0d188a68487016c121486590ca2a540d08a12919728b46bf8a3084f7183421391db24b609ec31548c5861e284a422c69b090e144463e4273875609ca38ec347068a22ea05dc0bb01dd048e091816b1f6a2fea141c6b50505130e34784c28cb70d2432d42bd85420af2374c33f13e91a363598b0e8d1711c45d741378d7a04da32ec6b50e3914ae342852a89ef07fc54744058cf248ca15ec21115150ae627b8b7884e709cc15c8524830300cc24b4123923605cc4a440338a1e311c091883700662d84402840503020af41818a35067e2cca0c0c181067e0c0c5964405a3de0cfc1818b34806749f4019408581a610140424655808e1db2177ca6f226d00ce01982ef09db1a740ea82f186c60ba2177cb61106e048c17741a5834a0d3419f890a85df0bbc1a6833f09d90bbe1818a27068222ea0d2ca4906822332091c033106e320487240338a1e00ca04cc0d3200100ce091883716c220140198015013249f40d24033906e00cc5b0877105de1972091c50f106e00cc5b0880502461dc404c87bd034b06948728199148e360c35b87bf0caa4ba20d2c1a514a20cfc5ca41a5868a0cec51f4123906e00cc34286b505de069487281b721e2048c62042ef8d6a333c87241a596c220dc48e80330d6a334c40290e50332232c35b86550d1a250c178403396c2201441b80330ee2026462382ef24fa069232eca4f0606165e476834d145113b618188ea85df291c34586a50fde32f43b886b70afe06643ee84ed0b2e0cfc5ca82ef172d165e33c921714a6197451e44ed8ee21a2c35b81990fba1a943f78cbd068a0cec90b8a4105df11fc2cb40998132296c19f8b9e81330d1419d8a488067143c5b082ef106e2014019884509da0264462926b17ba2fa423f86e8918b0d148a14845a4fa13b641b8b61100a247446582ef149e49ac422403396c20bbc41b8805165e231401988f3122249ac35287ef0f1a1e7c5e78bdd09da02f416990f1021e4acc9b04911906e2d841778b2f118a0d14019914291e7300c5b0834511e523165b082ef100a24744658911118a49ac5fa8a51069a244a462c345068e2314893934511850bbe34e81d505dd2cbe93e883716c2))) (q (ReplayFast.packedGroup 6 0xbc25786b30d0a18040d88ce500d228ac4038473077a3bdc1cb8e74831b11040c6463399a20922220c32f00061acc01781b10b0a1102001c00321c90b6e31985be804f10fc0798709004e0b7416d4709887e2a42258cca912b22f0c58b8c9685e32e3407e81091f363e442f28fa281c331040e6406d8b8a31dc0e6400380da000c64380e0822b03f4079c72312562ea45368c2d044604547c640e181e6000c03680e100920d3c040870881c3000c03680f3005e44dc06a82f10d0a2d640708b048443088466f84b081c3313c3458415229e14d478f80af0c6a18fc4724083883a30ea001c0f3005e01b40708049187214d43ae81af179e323c041860907322cdc0c480050006124c1bf81e28ebb30e429a8685069e42fc47f806901e22cdc21b875c85e313b4079818d95160bc2070c02f00da03cc56e80e109160384244866d0ce6446429a8671166e06345ab914f248d2d5e2ef8bcf0c110636070866d226e03543d0818d0c212b760178add00da14d489b80d517d62f740798b57043633d41168c811e3e2cda5abc20316092b765f5802f17ba01b429a91370a2e03cc5ac8adc83db07b417f8b5695bb01a40788b370c122b7421f4beb805e2fac5ee806d0a2e15cc2b4838901e60a9c1778033034a31e40e64beb97ba00bc036913701e62d645f58535049208b421f8609166e314c0784beb81e601b42b98389054e080c1784bdd805e01b428b85df04222c125acd1bf23f901b603690e4959310744c94a91883a2d6a482cfc7152203e4258cfc51ce501b62588a89096200bc4828521100e089c2dd80f3069e01b44828521100e03cc253cc4f19ed01b6258802f120a148440382270b7603cc627806d120a03cc01784b10a42201c11385bb08ea44dc06a81bf17561a1431f8b37094e271e86885a70395241688984b1805e2d645f581af17ba12c44828d05191d24160178b591b2e201c5f58bdd096206bc10382f1191e0e5c1cc848b05de076c11386850b36094c2a98287850e2b2407e8fd6896300bc0798b591b2e201c5f58bdd096206bc1138685138e086c2458b95191e2414653c00d0751271e53281ca896306bc1138d970d0a080c108823705e20bbc5e78c210c1244dc25889c70d0a33d411689d119de0fac53f4beb96b2365c40380f317d601246cb80690bbe059c17882ef18412fae5ac80f3005e44dc06a81bf004233c25acc0f30a421ce45ac8b97972e0e0a5acc0f30a421ce4153473f895e1cfa079c0f321c92c5e33d846095bb08b41244a8d8a1e329a541c521229a148456e874681e700bc079822d151a31740dc81b1191e007c1cc861101c2145c41b8a8300d203c4295914f19e92a36079802f0362323c1cc8bab054246fc5464905920a104a546d13704ce2e5411688370d0a187c5468473162e42fc2da85b90d3a45ea58bc3fd0a4212b43a3829903ee0f341124a8d8a764a82515c3b510f503ce5d5802f106e1a14150826701e6369403480f119ca28ac89b82670d0a12c2515cda50a4201a467c88078a1e300a2c1c53b088903ce150802f106e177c34a9119187246fc01782a104ce20dc2ef86952232145c23d843f0362154c54681d905de3c7c3a3861f095a2c5c1bf841d0412160c0798a2b16ae18345ac458383a2160c2358806962f0bbc3804a8d8d2a446489b82f1094a167c2d483a910f500be872802d005d1db633683a8805f2fac544802e850f3b7c73c8ef91dea3ba426082dd050d00be01790e48cab180471a402f97d606dc01783bf003e036489b402f8eda2fac0db87390a3e00bc2c28655165a1acc34281cb151a086c2d989a500752a362c286b30d0a169c58b476d995e00ba32acbeb005e2a3432a82d30eda006c1e582a30e72147c0e58caf88f61a3423b4a8d995e2fac10881b705462cb4546817b0a3e11ec38383cb003e036401d4a8d951a32be39c8bea987b0ee43e2877a95930f645644beb975e2faa179d085187a319c1798ca497d7439489b8caf199e43ac1508bea995f333c3fc8cae999f4394667802f226e011406c80b504660ce25aaced71dde3b825a6cb4d16a9333e6878da50386147c0348cce872702a41c94d0f9a1e43ac0178d4f0bbe1a54596911906fe146c353856f05d612e48bd87770b0a444411683209a1f177c34290bf165a00bc51f86a70d661a140dc8585134a1c0267ec6d705a52a3628f890c94ff41ac83183f11da9243659680b0808f011c1df402f951a00bc53f890d19692c966d2851e921b2a34486802e96470ee40e54b17934a44da546c02f10da1fe465a49d1845a0f2c2d78f1f0f0d23962dc81bf00420f2a3cac0450e91091e123899e85b72a3416d8db70bca3eaa2adc55b03ca07ac762455b9d5e07e480f45318a620b7416c8fc08a6333f481242539d5e40c41ec9034805f00bc016855a807331941d68c3a805f00bc01c82530a62147c47241a5962e2c8a01cc02f04a614c401c81a480a32c9402845318e7200bc12985310f2a1ac4472c9c7199d1e562ef8d970a63439465a851f1b4a06e428f86a70a62453c4e883bf0f2a0e7447249d1a26e146c68785730ade147c01786a70a62453c0dc8b2d0d0a036400f861f074e105c3378c2504d62742687c51f0d4e14c48a781b9165a0e248df82670e02147c596802f0a36036400f86850c3e0e9c20b866f184a15b44e8cb5705fe) (q (ReplayFast.packedGroup 6 0x2ac00186850d3611ec2a090e5237e011465a81b1094e1d8c01245838bbe16ea2a0c0030d360bbc34290e50e0608442dd41ed854207b2272d1bf08f610fa26ec00305de44dc87280450e4a1372258c4b1171d137634d85b112150fce34289a5165a2c3a110ca2f05d102ae05590e504422eac001839509ba099c1f944dd80060e5465a4221a1ca02ac001869704420b421f9c5410e8d0f6e1dc824881570fcc17780ab226e000c34290e5008a06bc2d885230df20f6c20f43f385de02ac178c5230df2160a177d137019a035421080028157444c0018bab05460a8405590e5226e32d434f8685090e1e52152c69b0ab216fa055cbab015611d42a08b37077218fc2dd40ab815644da0f6c2a51986056427240ab97560a8c15082a5173e000c24384750d0a035406681ed070a056405582f1095a2cdc31f82ee85e3121c26f90e5189e4362055c4dd07e612b4055824883db2eac15182a1054a2e7c0018475010e1a141bf83610cda0f1411c80b107e612b459b86350c7e07b456482f1048d19b620990e9071a12b463a46338d66439c35e86690ce215a48b284e502b605322e7c06901e1026604c86f9044d14ae29585bb8a4608222d0c5390eea1544431457b954215ea2c1c5df083d14ae2438ace83fb07f463e81f707a22d1c0784035a1ce00d21f9c4af12ad0fb62ce84c887cf1a6c06c85b1134a02cc2ce84e487b71a6c871803487771c1c1dd820987b608241f983e707da3b4a276c77d0f4e3efc65e44d992aa324c5df871118c100be26c802f07a60f9482744d9a0923b1c1ec904680d701ac73e44a78d6616141f744418a0a278a20fc473077208221f7c48f187e008a1f4c3e507b240fa1f1c41f17a23dda1edc20907b60fa41f08ef087b73b641f7906687170e2c232846b13a50e2e4ff846713990bbe34d84550ab21362055c5df08420e3466b40418a1e142c500403b805a33f2001c003007600b416940038076000c067805e8077000c020803b015649f428d90e5131e46ec1778265054e084416886690a660c8e0b28c1285df000c01d82ef24fa146c29f898f02fa2e0a177c00305de0c8c8dd853902fa0b4c50887a88647000c06782ef131e46ec29c817d21ca23545c142ef800600ec129d27d0a3502ae01d80030a4205f429c898f0a3e034c0ae814a8077365c001803b24fa05d4403822704a601241df801f073614ac05542879dee04246108155201502ae129803b000649f40ba880705de01241df839701560104610855311060f6c2e781d084a700ec66c80030fba02ac0e1822704a60efc1cb8707086e16f2129c03b0006021604283b90ea6034c3ee8bb1071502ae02085df000600ec0ba8807015613b41778cd9179e1cc4662839b0732439410381db044e1a142cd8553216610dc14382528157000c01d8041010a177c44983b88077000c0ba80031442070c01d8209008211ea01dc003015601042ef84ed05de11ec0e5822d087e00ec0a280b08157000c020832308ee02aa191c0031442070c0208473041201042ef822121c9082653f820907c60f9477b42099dda0fac83d4041808208248898c390a3d08260208003041244643348651226e034c1dc42098082000c191844101a61f74104838a888301040e183b9044e2b6a191c0410006021629e853f0771010622084a70082444c001851f01a60abc1e54041894e110488980030a3e148404280d30fba183c0be83230cda19c4339848900822cdc0b382db248d129e87280030b061ac493e81c318ba322425345838b061104001927d02ea24d411390e514fa176462783ca8b071104001927d02ea24d4113868509171d640e54441800614f429c851b000614e429f86c308821c4c2208c5d21ca000c29e8539126a129a220c003088221b40a39136888344dc87280030a7a1af434280c9019e051c1c487f90c86313c0df8491138d08263388489009216ec1de418d8c3a223a035cfd907ca3f32017cec9079a3b2a001c02f00d600bc00186b3031a08242fe85bb054602bc23a92148413082487243db98f2220c1ed810d01fe39ca1a7cc21021a03fc73e4209831a06bc104834f005e323c1cb83b508ee44dc2578706841343940c6834f0412086c0d78003005e122c6478583045a11022c1c5850d661a146534209831a06bc1a78003005e08241168c8f0883103c23b82488413063410191bf035e0824001802f0882122c647858b075211dc2c186c3064a14840bd8cc90af1160e34289d10f6511062ff8582869f43940c6822184222eaa104c739031b43940c6802f000644dc06a8209220e1bba104c685071a0a8438d87f8831b000c0178209031a110411080490e7e0d3c0348459189e441c34685ff01520cdc1e58807216a1682220c02f0412063411080490006110489b45a19cea3bda110cc390d610636104802f031a0bbc001822100d216846278723079614d464c863306491c8e6278521100e3bdc1e587a68b431acc342860119ca2a0c4038c2084430824001802f11fe1ac454d8473226e12b425c8c4f07960922104c18d00061acc01782090bbe365c11084ab0b4108262ef818d0412000c110d14f0b0a313c1d38a3f02ae1ddc1c14209805e063417780030d661a143008ce50bbe2a6c3a385850d2a365c8a784ad16d6168c23985530442014467082dd16aa07445a982088883) (ReplayFast.packedGroup 6 0x32345c28c0106a6253a295d13721ca06dc04090e5035e06dc64784c9000605fc34286d7031214ac29085318d2a4652295c01f187d06261b38111155e078c0c4812b0edd149e5d48b5b185a0d4c5ea44dd8eb21dd410e44c985ae066c01d90e5035e323c2649137036e000c1b3817f0162007c34280ef08f645542728c3e89931324265c6951e4d13268728003035e06dc30882d70302000c1b38685172a19d408887390b95124e20983a889171ce4291441d883a042407c8e6e883b3e5407e8e8685df146c291869723290b5e87281b705de06bc342841d24760bbc00190e5035e06dc596817f05ae00ec535442d8bba32e220ec4a70a35105e33d91c086e314c41b88b45011e2d2a1edc4750c950bc6359879285df43940d781b7191e184417780030076007c077858b0d6605fc34286750d2a29aa177d0e5035e06dc16b42db82b6058419a42d78d0a129a15ec41d175224ac60b8711185903ce079841d01ce308a110c40f0ef506fe30889a48323162c1904147894e187c18c402598be35fc6484013954632b45e28b911b66319a001c03b0026009400180ab86c6263a001c003004a1a7c009927d065e44dc8728147013232ec70a8191042202ac15082bd0c860b5c17684d318f902ae01290e50006004c93e81470132385489b8191065e084435e81bf036209940558833026f055c3dd40ab879202ac09b8399110106fe3598c4f02ce105c78f419199ba05141c44147802644dc177814715b229f20a3c2ef004a44dc001869f065e43943428147197646540b3879509960bb20a3c02500061a7c177832f0d0a44dc87281470322059c3ca8c4905d9064601280030d3e08820a3c003004a1a7c1778013226e0cbc8728685028e06fc0b3879503220bb426b82db113a2cdc31c8bd6828f004c012927d0a460cbc001869f0d0a1d8c1779137198a21b43c3814709150bbe012800300261a1417783ff070d0bbe012832f00061a7c009927d0d0a1d8c89b80c921ca0bbc3ca81670ce60bb426a84d72262148c12884ec804b004c001802502fa05d48dd82f121ca15448bd88630c663c7a178c013000600944c791bb0d0a0b842d08322804b000c0098025226e034c04c8e2721ca0bc441b8387229e19bc1e4928522190bc60018013004a44dc06980992226000c0098025226e034c04c8e2721ca05dc1c48211147d02662918098804b004c01282f102ee1fe2178c01300060bc40128387091a0f240bb8697070a0ca60b28c1e85e30bc41944387a1ca06c465f42f1804a20dc009868517360bc43ee82670f110dfe34d8910865b44dc00a81471829094634282510bbd00960128329802605dc1c440258026000c872802506520a8c89b80cf05ae0cb471386850a5611d429f8774865b439419482a3189e004c89b87410322009406782d700061a14321863f1a160dfc0b080b10d0a132408a4329a1ca00948bd801300061a1489b80c9019e0bbc0df82d708f606441948cbb1c4e13243bb82a48653177c29542ef802644dc06780c900060b963428251987e3312019cc3518bd009693e8013800600946ca8033002620dc1f381fd82f61fe2009c0130066439489b8025000636542c18b5919ba124c1f340138066439400180251b2a004c0d98c5d07cd004e012803321ca44dc5ac8cdd0006004c3e680330d66439c8729137008a000c0128d9504a20e1c16b81fc84a31acc873866f0cd20f9c108927e839b1444617872d0ec900ce012817b13120094582802502f600ca08acce1120900ce01982a1004a0a8c0018115196900ce0128b05000600946ca90e5006606cc03485df03723094342826719ca073423b83db0776134c0d241cd966e1a1485d856f077500ce0128b05006600940f6837f0835045628885350aed00ce01980250006334c65a4033a1ca011401282e506fe13740198a8f077d00ce001842d004a000c87282e506fe137402280d9016a007c5968351042206bc8df917b051606646ca86851a9e045429b868d0d5215dc2b4861f0b7213242be803305de12c40d2857b0b5a073412882230e6a475425d8329065a17bc15a852716f904566ca868508ee08241ed84cd21d215e4361876b094e00cc384808301e6045416e8b868b5b2a742e28aa28af7273c5df44dd80061a142888bcf0a2214d42bd42e5804a07b60bd8384804b000c012866921ca07b426e839505a22cb45da82ed040e1694172800689bb07b401284dd18aa160e1c383630cd2315a26ec02509ba0f9a272c6bd0d761acc00287851a1113760f68025226e4394022883701023374249c66f0d66080c78f821121ce1e721c3d13721ca01140d980810546124c90341ed804a44dc872804500062eac8bd8f1f03da0e5444c80d883db00948728bab237e000c1c38a890cd21acc338801321ce07b466e4387804a43941c381b307cf177c2e74387804a44dc87286690d6619c40018b59002600d48738523095e02ae23d8c7c80270014105849322f6004a012c0252226000c012869705a20e54055868509ba44dc87287030e4a06e41f784a707ce161c20b84e5070d137639c82a7172d088643685d903aa0882177c8d10ece243a012cbab004a0a8c15082ef1969009689b800309ba009417790e5008a1cc423d85830a831a142a08045035e0fbc2ce85ad0435150610e85a9042d009689b84dd05de))))) (q (q (q (ReplayFast.packedGroup 6 0x8411d800303020d9c93e842d0b96043418c84eb0a32412c0179038810b20dc04240f38bb2004a017c3b1005d021600d801f004217f411a8392805f319453d8bac802705ac0178319010a009c00190c703020d9c39c85cb01e60bbc1cb852524fa13ac28c8013021a171482c40f38b72439489b82031806148405e80d3207a416c82c8625006100be0428027000605ac863818106ce176c2e5802f05de0e5c1e4852524fa13ac28c84b5021a03cc82583b118c900be001802702d6021486381810bb6172c1b38685005e49f41cc839b000a16f45cd8437096a004c0ac84eb0a3203cc829846b194505662ed837e805f49f42ed801b003e11ec0ac802f041a0a92042c08507460e5c013927d05de05ac0018367079211cc0c881810e7213ac28c82bc85af3b1c07e8fbc857b172c1799052832300840c842078b0e1db42da4085810a05ac013927d0b0e0c8415e4085804e05ac2ed858705ae0ee404282070fb9064618d81910c0208d2042c01b003e0b5c152852101090c862ed8d5885af49f416b82bd857a16d216bc47324fa0af42df820d15d50af634d90e50a320b5a0b5c027057a0bbc0b58cc5072e49f4192800303020d9c1e487390b9605620b5c027198a009c15e82ef24fa05ac1e28531000606042e58367079205620b5c7390642009c93e801b0a4600ec0b543218b460af2177c39f19890af60018367004e0af4177800510560c82086cbbf17162a740868c6086a7114c66a8d5f097e1252192c525198a08862c584b504410c8601382bd0a7e1a1404e861e85df0af401382ef0642194433491948643009c00182bd198a103c0c0927d0b960bbc30183670a461be46ff85bc85df009c662840f0c3d06160c2913701a60bba15ec2bd004e0c8493e8cb88643176c15e42d788e602140b142bd804e0af419082d724fa0ee401d84ec85af49f431b82d68643009c15e927d08e60b5e01d8b22857b009c66280030036007c1b382bd000a148c2108520857b009c662839924fa0b5c28d82bc85af1a140138cc50d360b5a0b1c1cb0426058a16bc61b0d66104a15ec4750076072a120ca9f15bd00a62dc8029043505ae23b83ba82c705ac424816320ce0f54830423982d61984317884902c61e0c1ab8165209905ae0b58876841318740cd416b9246418c1eb905e82c70f841e7907082b3146427585530df6415a092c12502b2318201cd04b207200e40928a7502b30eb41d88c36824b0ebc1d88c16821b36cc65440ff9fe6042476540d986ea03ba036c16d02d63002018cc67194a33ac642402780761ce4013913705b643940db803100da036405a83350153055c058406d804e20dc0b186850a6a01b487281b7035e1844018913710f62e840b18477010714d42ba4031804e44dc87281b7035e20dc342803101b2147c05a84a721e100c601381630a6a20dc342803100db0e340cd403180da055c018406d804e0cd40a98031804e058c16d9137095e14d441b8031022a1a1423b809d033500c689b90e5035e21ec41b86b500061a143c385b30b4e0aa410d4027906e44dc0138cfb00da011c91d8003004e33ec036836702c61a1401880830ae205540ac87bb0d8a02a40e183cb09da18f423b809d0302172c07f40a98d0a02a2079d0512072179482d40a9a196123c2634031804e01b410481cb010605542ec8030810701b4013890c8063000c1b3918909ca1a14154859d0b4e00c40db89a480db20dc89b873902c601b401391890ade15cc00183670d0a020c04e81810b96163421f90e7005d020e0b1806d004e1a142b78573000646240aa816909ce0ee4041838d0302104c15e40838772000c28f8367231213943b884e70552020c2a0802e80db01b489b409d8d660272036c739004e1634001802706ce02a4596806d02c614dc34286b30bfe15b48aa84468153009c59684e700061dc41b3841d010713442e585c911dd009e41b802680db06040364027a26e009c0b1853500060d9c34280cd01aa292c1928083077a0e64054800502aa0564079810d0e8e0614304410d83020d9c2e580e181c203fe7e080fd1d9903ce1c6896481c303fc0868e6e8153058c01380a9045e02c2054c7cd02c5020e1da84c6804f44dc0b185170a22139c29a800306ce033406a84a5095e29bc013857302a6462405481810472172c0c0802f045a1c2421f80f3010502a6342918900060d9c2728a6f0ee202a41c682a9006210ac33a8687031200bc2688d6d0b9500c61b3821d042e42ac2d4802f00623384120402782c6145c2888535004e000c342838d03020d9c537806d8b961072013c1630a2229bc25784a5019a145c001877121ca06640d7842b05ae08ec013856903020d9c25880e100da107499284d0804f000c0c08a6f06ce1a1408a839f074600140928675096216bc0069155004d0b5e06690e50856000c0b185170a2229bc25784a501aa02f427386850d6602a433a8687031204541d4845d081e1dc41b3841d0ede00c4268867b1ada2f2429341898d6619d41cf85af001a29941908d4f0435058e41b8163031200ec001817f12190626245816385ae066c89b915501aa0334264852b000605fc0b186d703120d4c0d7842b0c222e8423a43538dae1a1426e853b08e9058e06680bd000614ac16b818102fe058c01d80b082c70d9c0bf80ef02c60e542e585571776) (q (ReplayFast.packedGroup 6 0x13b679d8894842f0a743e8835f09da075410b44ed853a1e9402f865504da006411e44cfa4120e82178c5111935046e001811b05e2170c63944cb8576299c327411b823612c600184a482370c3c08d84b1108a003417884ed097a1f4420783510022132c8ed44c994320d3446e411b801a158c18782f1096213b400684c9081e004408d83ab185e4a1c267913889930034264892e89db003463944b18962137614e84dc8963003434484b5096113a621f884689bb46143e844cf82360eac61784cb86060c3c27d8aac899319e4181810b061e041c4698a0f1a822aa2263c92f097b0c0c1878b9c896b0c0c1878507155512c62b1892f066a0c0c1878bf515510bc662e8805057a0bc425244959bae12543f744a5862e322a178c00d0ac6143c0068dd70fde1ee424a86830a6a0e34178892e892b0f8449740a18f8602820cbc589032d123e25e852e891712245d0431b8696241a160c4ef05810676347819c85e70bcc2db42f1863612a417840e58fde1fd4072847991b2226c55e444b86960cf4452443f86960cf4484440f8d06103a216c6830a7a0b32215c7b9084712a4008441f8c1a17a2121c3ad048510464a4895318622542207c6b30c0233921fac801158d0fa62848cff08ca0ebc25485470a92108c22583f487c3374c19a43db930e0d244b743d59b524c6c1e7c60b14850f1633c86e50fde4ac435243bda4e60c340db43bb82f629a20a7c53d01a2053a1ccc0151446109c344801106920e621d4c17d0a7237321d1c3170ba90e8645c86e9069622f21cfc17714d10e7628388948737004419e89ae873329dc5498a49067a4372050c0a11439095e5a88aaa84ab095412b439788ce10a21c9ca1b069a237a1bfc8db11362afa1bac34b067a23aa1b8c34b069222ea1abc83f255626121aac507066b0cd41a5834911850cd650b834d11b50bbe17788d8865b1a2447b43258a120bcc464834911c10bce1a682f2863700441a5831a86431424585431ba3660042179c34b14390bc6177887911b10bbe1a6834b14290b9e8348a0313050b962819068857b000c109425583e209520c6c5fd03190aa627a922685371acc5de41dd81921a140d8874103ba0e942924287801a1a143a44253801a32d2128c5e304770c5443a4239801a2dba11bcbd5181610045fc420f841e0c5c4ce420f8602083a109c317001a21ba107c3031339083624084ce841343940d88c8e840f0c5c27441b78a1a13ec4f340ed81da480a0d9c0d5084106be2e28a52801b311c006416382c624841a08ba28337145c898419187d233b20c4c50b148906160ae8157029900e61dc84730df2148c01c416b8cf61cda0b1c3470676243a0acc411066d02ce01185b10166137a0a3c50f01c624ba0a1c2e7066904360e1851f050d03de10281a481eb05945da40f38bfe0bc2023cc0b12b2011c4338ca280db01b449040d9846e04c2054c3450fb502162578030808f302c1a3895880730bcc0929062806700cc72a81091ea500ce08281031d0d00c667d8046805f139c3c08806804f03842b9841c8027004c1ac83571725004e5958355167500363428027001a14e4009838d005e46bc0cd402f804e00343428013006200bc1e38669232a44dc069851f146100be87281b3001a009c00980310a721a141c687cb00060d9c0c087390b9649f401740318006009c00685390d0a004c1c681811b2a172c1b380310c060f1c23880050222459c3da4031800600346ca90e5004e14e43428013071a06042e587bd036e0d9c1dc8125226e03246fa82e4805f0ee428f81c3007100a607a8936802700a48728027226e49f439c801314de147c1e0802d015100a60138cc500061ce401380290302172c8728837226e034c00980d906ce147c36b80e08053161c00990e50d0a00a41d0803b031100a689b86d70b0e00bc013913701a6032487281b7035e20dc0018031005242ac61e84ec8053086c0148d4f187a058a018c027226e034c39c80130a3d00be013800d002620dc87280d904261ce489b80d30a3e05e40584013804e1a1400986b521ca17ac89b4013804e1a1487281af036e004c0a38cc48027009c89b80c921ca06dc0d7800d1b2a000c10983670d0a129c12881810b960442006c027002643946628837002a162c01790c7001a17f418d839f0bb20f6a006c0f3004e004c93e80f7247613ac0428837002a331401790c7226e02f4001800d06a20aa423c862318f600c2006c0f3004e004c93e80f7247613ac0018085106e0054662802f218e439489b82db03321ad434283350536050c09e86c50be604341d0800d0f0e11cc20f8687041e0dc43118757006504361dc820681ef03cc129802681e70214017802706323312042c013004e20dc00a8cc50b1643940db81af24fa1ad43428085002643941098027106e0054662802f218e162c0db81af24fa1ad434283ef14ca0ee42398aea805f009c0098cc5106e00542c590e5036e06bc93e86b50d0a00bc042d23b07de146a017c013004e20dc342800324fa331416d8523005e082435a80f7077211cc11c83a10b5500be013801324fa148c16d883721ca33143428213005e0cb4058402f8d6a168c2cd80f70736189a009c027198a20dc0018027002606140b580f3010a06042e58367005e0e5c1ce801f063216e42da90e50996081407780e0805f) (ReplayFast.packedGroup 6 0x15c04785091999023e2878003094a0da404782f702520044053827b18e5029e48d80a6811f000c02bc08f00ae14ec341823b0352131a094c08f01e6015e02b84b0822f22b41a089aa80af015c00684b480af045c0068dd70fde1fdc3c6879f0d560ae4189818105ee004402b891b02510c4e6eb87ef001a24bc62e83e08573375c3fa8117001a023c13d84950c0e31cc3758b1c84f7023c29b8dd70fde003430184710c92182c1278b1c84af1a846214117822e003415c84b5092908ee344823b2271045e00684dd096a375c3f783a112bd029e6eb87f50dce1fbc0e286890d6e183421393830c5607c4053408b84ae0bdc5ae4057801a00440ed83690d12375c35b87ef0fea1fb40e286e7212e1f8c1898117084e4e0c13d808b00ad0c4e00680110d121d1457d4181801a06045b28c9d06e2107c1a5831311e90dc63448371084628b486e8a3283030034344808f0cf6375c21491390fea181c0c086eb00220d2c47c442b9bae1fb484b868919c627242134429801a1a246eb91390fde0dc44698b6d141d107e04786070d1219ec497845316ca1bac20f44238d12045c20fcb8121ba2d8a1e7c67b034e429a1bac83d0c161faa172cb0b05ca2bd217ec46b14b10be66e98af285e7205c1e78dc085730d843f4423b86ea0bca0c0c8fb156d04a64738b1115f62c6427f88151ad604a465b408f811e00340c0800305f906062e486a1011e003402a81990476060417c91b90572256c37e42fd883e0bf44fa441fa61e2cea172c3b105c90ae635082f90b2e0c04641423b8006023a11cc7b911ed073611c8130825f04bc6c1408f861e023c072c3031551023e344805503320ebc287808e80ab4394072893b01ca01540e690e512950736872805504760d0c1a381cd057223720e6c0e500aa08ec1a183471086367c0e684a912261efc23285090d560de42b3423b81ca015411d84010573039402a8885107a0ebc15c895b1b3d1006569834b122908ee0728055107a22140e6894312b6367c23284e30802245a0e6c0e500aa08ec442869f0d6a2a1c795868303990156872805488230c5418b89b4878b0ec41e2405581ca1a8402a8be488071d346eb43f5861e2b5a02ac50f00a90ece18a8c62866b0ecc24f42778b0a09da11dc0e5066a08ea1cbc07311210cd607286a1064300340b7411b8bfa191a072c0e5023643945ba411b81ca0c84872811b062e25f41a588a882370c5c08d42bd91b60d0455f411b872e0af407190e50642039408d833519960fd41a5844b058622d44ad8469056e22ca1fad0e519960cd4450898b068225e430b895b043e00449c18cb118610e5e15e90e5064231741d0838f9b86054c9124335930a0d2c457432595ce0c344e6432181ca046c15e90e50642038c284892e86430c5c1878984857b039415e84a485e72a941a088d285770c3c94440e58576038c072800d0ac50aee072800d17e60bcc15d8ae906962492179c11b001a0394284894906962c5215dc0e5001a2fcc51b829d047e076c08d83691bae1fd43f686e7212e0aec179885d163e238c42d827b06820fd400842f3887e0d2c4ad8410857703940068bf318ba28da072c0e50d460c3c19082bb01ca1434006811b15ce2c64179862112b600442bf860d0da10bce0068ae70cf211bc37285fb0fae0bcc48e80710caa0042190c30f0576046c072800d064a1434006811b0cf211bc2fd81db06d22b9c2db8a1d163201cc179cae7075e0e5a177c10b020e04ea15dcc5d01ca003408d8325061e003408d82ef05762b9a177c0e502361a240068679240e0d4409c83208577003433c8453097e0dfc21140e5900a100c0ed811b06d2375c3fa87ed0dce425c072833d06960d242db82f305760bbc49488231042240413d895b124d0aee6eb87f70d561fb484b87f50dce1a2400681db0576206440d88c114e62e9c418844d02e247d2179c40301ca0d2c19e82f31202482443c42f38236076c1b4840301ca0d2c2db82ef9bae1fdc35587f50a521fbc37687b907d103966eb87ed212e1fd437387ef080600340ed83690cf2107c07282ef10a621545768479047e09ec4ad801081cb107c6eb87f70d561fb484b87f50dce1fbc3768689080600340ed811b06d219e4179823f053a10ac2f083351002195431080e500e22e9c212883108d229cc30a87cf0852028c2a38295071e1034205874285e7375c3fb86ab0fea14a43f786ed0f7200340ed83e905e5107e62e8403001a133c25e437f8bfa0dfa1c9c1a712990dfe2ec8bb2866b003426542178cf21a943f7837f1a4e11e208dc30f0236439410b84ed07262dd407184c90d120c5c2958335131625f46eb840f0fde1fd400881c50dce15fc20f8b768993439410b8b7509da0bc419a4393861e2dd4071833505e219e418b852b12ba228457c8dd6866b225418b850713162fdc4be42178236085c18783350236038c8728503074213243fd80790725140e08d90e501c60cd433c846f125e17dc27d810b020e2b8c46e8f8514310cd608d80e321ca0bc419a8a37061e3cec57b4335a1ca0bc4276850305760cd41aa8bf70a31140e0a3811a89db046c0fe80e321ca140c5ba84ed0d0614d40a383a10a630e348fd452b862e13ec4c045278f722032276c68909da225228cc30f05dd140e08d81fd01c643942678bf289db13b41aa8bf518d9))) (q (ReplayFast.packedGroup 6 0xecc18a80a50fde375c18b850d1379029633d831716da258a03cc03f001a038c93e9137017a0c5430c8dd70fde1e3418b89b71afe26ea01fc02f0d420afc052803f00f202d4634883d01c6029a05ac69f07ba361406b80eb22c500fe01f8c690a0e00fc01780e3021900fe28780a500f21a2461783ab1b0a032c1ee84870d061a7c0178315118a038c14d803e80f30c54287802f118a038c350815915a61fec3f78c27016a01e43e940a78a0e0f12052c0a70a120c543e9802f118a029c07182d5014905661a48392814b1a246eb892f0a8e1fdc19f83492132202c6868f370d562144427844f05120294015414f8f72196c71680bd07563ffc71b410d925e1594184408f9ba6294201fc6a50fde1ee45bb8e2d002100be047802f21ca06c40cc9137008a1a1401f80e3007603c408686e30afa165425f87f50a1e375a086c6a10219023e01790e5036244dc0228685007e038c0668611007603c438e408d8d6609da017c0b7005e02ac046808f112a02dc62e82bb01c6053c58e85070855053e04680b7011e036c01f802f01c62cc40a78537059a2d7c6a2414f912a141c0db408f807e02dc62e808d057600bc071840f163a023c30380550332360c3dc832c811f1a0c672806501e1023605b829d055500be05b80e304e20a74017808d0c0e0a52046c0b704e20a74017839d011a317415d828b01c60a546eb853f00fe1fd4373863102ee11740478446805f02dc138829d011a14f462e82bb0516038c350842d163a15fc3068427104a00bc29387d6811b02dc138829d029e02341ce889501c615920a7c60704ce0152046c683007e02dc62e8271053a0aec34e80e30d1208b4243808d00aa14ec03280f11eb6053c58e842b0dd6183427388130d9e38dc24587170a8602ca0a7c5850e510236243868305161a7407180090e2a023412d815901e2139c7ad842703822c741ae814e845b00fc05b8c5d04e20a7415d828b0d3a038c1de8dd7084e1fd458e86e70b0a209430587b3045a16d2155c03f072109c605b81ff86c60e0a0acc683174a0c9c24386bd009220220a7c58502b104b61d889e0816f1a84057cc47057d01ee03d814e807f0bcc001803e810714e48dd898f02fa09945c1403f825a0bcc01f82c521ca06c434281b9094e44dc3d78083019232fc39083c9015e11c42f840af8772104c43e40838b622cb490185a9059100fe17986a10d0a04b41628605007600fc93e81ff05c100fe17986a121ca44dc01f851f03860ae201fc2f30d3a0b1409686050d1243940d88199226e1a146238535191e02bc1c691af0f4208f42d2803f076a1ff4132868a807f1814208881f09ce020c01f864304e1001e34e868517de2cb405b920305d616942cf86750556001a10bc6b30c020e943d941b78d120c3c10b412d85e6000c0db869f05e643940d88199226e01143508685188e038c344812d094e1be4291803b05f20ae411381dd08210be635b8bf508c504b68728199008a1a14071927d019a0ecc253803b036605fc55781e3027e04b499241b785e6000c3508c4705e606dc28e84eb21ca066489b86890d3a0ae401d822703ba207c20842f7819217c20dbc2f321ca44dc0d88c8f24fa1a1462386a1036e0d94290803b044d06de18b81b685e70b1462386a118aa0afa172c93310150b1662386a10bbd0a561ce8dd70fde1e343dc88950d122fd414a9139058631aa15dc31718dd0ae6342869d165a2fbc90180b70b3e08141138674852b225419290dd0b2a196424d82c518d509ee3d1833684af03ac90140f581d603d4360423b9b7e0fea110c059042721c411e41d3853a0e7a0d4c38102aa2a020c0c3630fa104a66e98f2a82274c9400840e58a6a2f3205ac6d31575029e18a83f4811f01fc29f8d07014e0532044c1d30111022e001801d8b92007202cc07f0bfe38d429f817710fd007602b801d00b246ec14e84a480b3022c02b801d094a05dc29f807f029a05748c7401d80ae0074252808f237605d42a7828b09ce31cc18780e508ce0162047c01d0117143c15d8dd70fde1fd43fb87b90dda14a4355830f07d2039203ec80321f2105a00ec057003a3224252401d803a03cc6398b1d0a1e10aa00ec057003a05f44c7817506a2139c03e89f709e501f602b801d02ea139c8dd828b131e0d4463981131bad01666988dd6803b015c0bb805700fa17fc00e83ab0a7e095c0518dd70fde1ee42c986590afa16643f690970f3e1e3402b808b058e016439e8c2705e632cc538408b8f3e1e3402b80b5093a01646138a1680fb00741d58b1d04ae160200ec057003a21b4051808a803b015c0518057025214fc12b8c7303020e0400e807d0296043c639828b04421a242ff86a50fde1fd4373863108ba0c3c047401d85161a242ff80570a7e095c35287f50dce2094318860b08ba111c98b801d0b0a08d4692418180ae04a429f83510302088412b91490c1616146964181846a05743f0412980ae0054094886d011504a602b825707120a2c1cc892e81170d5c045868921ba17541808cc6816b1e3417b865b1195029e05a80dc80b32b1455f80591585028e1b083c0811f1e7c3c680570a7e0efc172843d07fa222c17c400980423d62000c425174e20c43f38c31089a151c051827d052a45743a180010012102c393840d0f9d015e2e480570426125c02bc0030606) (q (ReplayFast.packedGroup 6 0x5444bd898108d60dac0ce415186860b0c4dc805508d62704625819c814b11bc89981a30d56425c4bd80a513010286623867b072a05444bd898112f20cec050415183460d0c0a841a388de1aac18389b908d648ba03dc699188e385489885c109ce1c3403d81a3038a07d61858b18838b068c6238e150b8244c42738699072a1c3403d867b06162c1c1798c510c9d068e6238e150b8244c42738699072a1c3403d82bb03460714310853d09720c2c58080110d1e08e46c141c5a64a43541858011075e0b520d1c3950cf606640d181f103ea2c0434783010c4214f425c80110afe23dc17187b9038a2b9c1398ddc86030e54580868f0dca330447b846700220b5654d8ae685771a641ca870d188e38542e0913109ce01ec15d830b0d02015400886b30b0a12e425186748577068c0f8927b165d01ee1ca867b00f627fc4f689b105e501ee15d807b130a26b419e932521aa27f41d78a9b139901ee1ca867b00f626044bc805505e60d041cd88a10a7a12e203dc67b00f6180416a8055073501ee2a982b3067a112c4d4878900f61524031822885e7152434784311a02472a15dc3950cf60aec4c289e7135a1a3c8c986130bce1b9c47b89fd0c022a6c2c289cd075e0f5215dc39505750b562358d57231a330215dc2b3058626044bc898308d6067418e9296856719ec527816907120a2c6b1420197b62a545f341cd93b6279c4ff85c51529071e1d889b6833f439489b80cf02ce1e82047d1d10566067c0ff8c47039a0aec04783110d32295c5ff8bdb259a171c02d8505076216643df87c10bf21ae41fb82010786071c217860b0b7e16143068bfc811f0c440478be10b9a142c1d888730b31023e34c85c70a1611ac02d808f051e18c43eb87d90faa1ee437986f5212e165410083f90afa194c0e383c305d232842df408f94a2023c1d8932e857707340cf81ff188e0b544ff89db12da26f42e2850505750b56116867b0a160b544b9812d13c20d141a942d58a1605cc2e2846b177211ac5b4896685770d14529422d936e270c1d88dd50b8a07463b987ad0459073662381ff033e0acc0e8927d0d3207341888a5717fe246496685c500b619ec15d84b6839b311c0e8831124fa1a6433d850b00b6073416a8705123e05b4218839517d90b562e6846b051e18c43ec82bb8de608040e387a0839b19ec52e88bf00aa062452d81cd1479074693e8bc1113e05fc156867b05aa07444ff88af12da17141488fe7233a3a1466083e521a9074693e8395113e142c5e0895f0f5a0aec2b0846b03a10b565e089bd1386142c6ab42b38d3236ac15942c786220c2c50942b3988e07fc0cf82c705660c4416a42b3858a24c417982b305f30c1c42f42b38cf60c1c159897e85e725ec16f89b6858f07fc0cf8395058e0c441638c4705ab06f438c82ad0616016c509828f00ca3a62163cc47058a24c42858c470e320b14163895f272d0b1e33d89b908d6117c4dd42c5858a0c441858ad6858b261418389bc857b0c4418588d68577159c53c855e833f47440cc81ff21ca311c432819f0e320c1c0b9831112ba171428589ca82bf057c3f942b387620d4a157c2af1d0203f47c742ab95ca1c020ffd11303fd0a5614a82aa855f03e40848e668557339c55a8e94852b07c40ef81f51d4907fe0ff8c47054d0a2614282ae84ef171459a40558b8a015212cd16901560d7c4c78feb11d1057e3a8874b012a475412c815f147109c614e83ba84cf0ec42504195854607542ec819484b7186c20a40d18206409a021c53d01a2010c30740b5801a02d211dc5530df641fa116c50508d608ea101c4f1223507061598334836f122c36a83b701a20cca097c1a7025d056633d90d510060b1c378878f144d050e233893e821b225c15e4107928e2b341a5890e80970ec402540ab8156289419f8acc81570d2419e8a4c814f11ac2af87df0c5502962a48c5924310286347854925d610c204fc67b19aa0b1c1a9404b8b8a11ac6ea936b09fa1dcc3d687d7089e0fec2b386310096027c1bc91f480ab11ac15b4047a10a2ccc652403fa2ae011a017c28b12d500ae01f8003014200bc02a802b007e139c0ba83550cf60c3c08581070a0e285c46d8af308de16442fb8abf2402316a050c02b007e00bc07180a101560c5c05340a1807e00bc07180a5007e02ac01540558056028402a87af061e14aa02ac02b007e02842738175005e19ec05a8055061e042c08384fb11ba2bfc2c88ac0814300ac01f802f01c60c5c05080ab014d0286015803f005e038c0558055074224ba02ac5350d060d7c8fd8143070602741018054805700fc001850f014200bc07183170056029e665892e814b24bc43883a08143143c01f802f01c600ac94f83a3125d00ae01f802f01c600ac3448dd70fee1aac1878a1d143632dc2a3816910da1992015c03f10e20c3c0718dd70fee1aac3f690970fde00fc1b4802f05aa24bc61380a11586212c4268817196e113c2a3817110160a24015407d834e01e633d807c807f00bc071803f001a029418a8317113e01e479d89b680f300bc01f800d014a0c5c44f831500f21a1407180a70d3e121c1ee8d85185e03341d5829b270a2702053c02f062a00fc0068317014a227c34480e3120626e2052c03f001a038c93e9137017a0c5418b89b71376141c2014079807e003401780e300f2) (ReplayFast.packedGroup 6 0x2a3480c40a18096311c0158975034e06f403d804b188e01a42ef8041203101ee623804b057e00ac08b80f70b8e01ec09f8afd0bbe0ec402d8c5101b61ccc7bf914b1cc101ee08b802b009603dc2e38c47057e01ec27385350a22177c09f8b0900b6028420780110d1e15fc30688f705c61ee45778d830c0e325412781f11c721b646f840a18b8e06f40508a24827f0c2c08bc4e7188e012c015898d022e278c0628069076227e46bf825d02671e441618408825326cc1a8815e822f012c623802b141a263415f807b0cf61a0c29a851100d2177c4f78117071e0b344d98a0b0d1e0ac42bf88f70fca120c4fc4117988e012c15f802b037a26344ba81a7021a096408b410d82fa01940868fe8822f26344ba88b7018201f2086c1091d4101ee025807b0a45029e0d3834905bd01ee2738c47009600ac034852100f6029407b808d809600ac18584870d062c4c2a380a70c1a023400840f786162c9a052c30b163502860d080651d4101ee0258c4700d2139c15f802b131a2834500807b013727e4235867b0a8e029c3ff860d067a282c59889b280f72834500846b131a14842ef8069037a25d40d3901708e601940a78ea10f5a36fa027d1bb1c0a18fc0f386c480971a6416885d70d32012c16885c12232145c2738c47009e028403d9137017a019c09690e508da06643d085a5013604fc133409b80064c242bf810d0c1a1b4404d822b184a2f1a03dc04b009e1a6488c851709ce3654623807b014a1c640e48c5101ee09e424d878b221e0c2c5888b071596222447340a58096365402780a100f603dc34c911905a2170428b84e7014a045c23686df0616004208bc0f7057a294c60d8347080204a444283310dbe1a3c40786cf06ea367a052c04b1b2a013c03d80f718a2029207bc48108fe0c2c57f40a581421a6416885c12232139c52981c90d32446427386df107212e42b7898880f7012c34c91190a2e365433d807b0392314408b40a18d3244646238517014a1a6416885c12232145c2738d95188e04cc62882c701ee068403d8481152a0ec405088c71c5901ee185807a8267311c0de86992232145c06d8133058e1c6415682bd03420a3c7b38145018601ea0a2c3050a8904ce34c911905a2170428b84e71b2a07241d0867b14a6045e08b830b15e5045e18588db157e2074578404f80961a6488c82d1188e170428b8d95009e000c08b913721ca0664096846d028a04cc4f04145841a2f6409fc791097e37f2099cc47136e277c6c193250f720ddc42c412d8d3244640018517000e0b4208bc6992232145c052c19f1969013e02586992232145c2738c47027e02942368c510e3203dc02784810dbe004418389c0814b012c34c911905a2311c2e0851709ce365433d8117014a013c1d882e70f221e3c25f81330b3225ec4dc88cd22fd045e025869905a2170488c851709ce365462381c90cf604b433d8a530896045c4c088a1103a25e209fc69905a2170488c851709ce311c09f8c51009e24c4529413f988e1a6416885c12232145c2738ccb027e294c027413f8d32446416885c10a2e139c6ca81c9199619ec529812d93b222ac4eb881d134d03de07b830b06222b5207bc9bb060e260a052c2bd11420c1c453404f809e25fa047cceb06e633ca037c46b0a9206744e48b2e80ab43940bf8b2d01ee0bb2025d1d10d02012c04790e5036206e409f84a7226e01bc00180a500aa1a64168812d017a311c2e090bf09ce0c4459a8bfc827f0154052804b21ca000c0cc806f0d32146c16785c106220802096c31117b501568e8808f009601bc0528c190d320b4434090e5036206e42539137188e000c0cc80bd0b8242fc2738055025a2cd41888c08825b17049b8405580aa04361888be080ab015498440a5988e023c037804b014a43940d881b9033244dc05e868113b60ec428284a10f2212fc6a189fd094e146c14081cc814b4744047804b188e01bc001822d014a1a64168913721ca06e40d885b10076001c390836d02e6078c23d814502ae1392052c03b21ca44dc34c86810a36142c167822705720774381838708e61e1c0e5404f860e26da025c6991b5601bc047823f188e013c162871900961734052830b10bd0296185937100f70c44568404b8e320b1411682f9060e012c4bf404f80de023c6238e152262170427381c900f6013c0fa830b15ea0ec46e9805b0ee606bc1fd862108ba119c573860717e201fc29f8b710021013e6238e150b8244c427381c900f60c2c0e4913109ce38542e080a515f60ec402d8a530c9e374c3b983fb04861174576804f07fa20ec58840a59c2a170489884e7056607249b88c510219027e1d88dd50ee613dc1fd407b80f626144ed89ad018a0ec419e8cd480f708fc03d897f1316012e416804b035d01ee03d89e1025a26c404f407b847e0acc19e89a7105e012a037c07b24fa000c0bf808f00761a04037820909121a6489b80cd053643940cc802106ca10cc55781e3047a0b441ca813f03de17042a99325063e08a41bc858e80f7474403d40a186222b4a03dc69923c6023c03d8c47058a1c6405083950b9a311c38c82c5014a0544185831115a611ac3478549033a04841a887e900210546188830b08d62b4c55d819d063a4a5c56a40a5988e1c64162867b06160c44569846b0f31028634c91e3188e02841ca867b014a)))) (q (q (ReplayFast.packedGroup 6 0xf9c0b1804f013615fc06b80a501ee0ebc0fb40f7875605aa06bc3b508e21a2c91482970ff902660178c47013232d206ac1c10149018e03188b6813300bc623913721ca2e6406a8166812b1a7401f802f0d0a311c35985850cea025487291370a72067c0ee860104f609840bc84e0812b00bc34e86b30b0a1e840eb86850cea0cbc0df9136811f0c445f1406d869e2d840d2406393de0b044f1403f805e025487281b1037244dc04785b1007e02340258685188e00ac031806d0b82026406487410bda10cc18c84550d7a081406b81fb03e6099431d818509c9035e33d8a01138a278c4fc89b30a02151c897409980c6012c017808f012a43940dc81b1226e2cb467d8099176902ce07c8e6c81331a7c0b28523016501b6031802f011e00fc04a860521ca06e434281b1094e44dc2d8804b188e01b406487410bda10cc11e8b4f013101b6031802f011e025487281b90d0a06c425391370d3e0664025808d188e00ac5968cfb01ae026c99281630d6a19741f985230cd5018e017808f012a43940dc913700960234623802b24fa03340bf806303c62f04188806c81af03b49928a0a811f012c015802f012a44dc87281b101ae14745cc820509d6311c04680bd011e154c37d805b1de9035e93e80d681db27141a388b6814b0c445ea408f940227144f1808f13dd00fe017804b188e029401f90e5226e01140758685226e032487280450d3e0e1c246829b03620ffc21986bb047a2d3c1f340eb82ce03b2072cc0d0622283201fc04b188e01a401f40cd819a06ca052c04b188e01a405240d7a1ca2e64102868510f6154c37d822906c90296046802f0096311c015803f24fa439489b851d09d602f405280d7070e1a745cc82050aa61bec11d82290b4a07741d28217210241dc30682370622282a06bc69d033d00fe34e802f012a44dc046804b0d0a311c0158b99007e1ad41b28209000e015201fd0e5040a1a7489b8685007e03c41b2820900a900fe0b190e50362066489b80bd0cf6001c2d2887b042e4c9401f40a5981a3294633808f1909026e1888c0a812b025434e8c470f42059c0229137005d0256872802e811b000c017404f8cf622dc4d9809b13dd010610f860d14bd00be0258c470056013c4c685cd011a311c02582bf008207f4046802b0096311c027898d057e010433d8a2504b2068401780950c2e0d7c10f83830516429a04ac02b0096311c4c68a25034206f415f8acd012a00443a7896b051607948dd80db0e663d948558f62812b012c0158afd188e263434e818d078614141d8805b1ba61dcc1fb402f8056012c623804f131a28940d0808d00820afc06b8acd012a0294017801081af14d43418530814b012c015804f11d2023429a8a25188e0afc12c898d00820254008874f0afe2a5c3db87c109761b2c2f7825507fa01cc577860310c1025604685350d060e34020408d8056012c623804f131a17340258c47057e010462a804b009e00ac58d8c47057e023457e850114a602ac6e19225021e2c4c0b4848108a10236015804b188e013c4c68a2503420104341808d0a7a0a0c055838d02250236623804b057e0e3c015804b11d245a4623898d144a0684089804b005623a48b48683188e2c6c359895f0f5a0aa410c869d0dde121c570404f8082311c02582bf00560294027830b18ba09644ba81a701ca278c06280d701ca278c0628c5d12ea069c0de85c101b634ac04691fb141602544d9408d98ba17042fe808d1bca48942b88644811b170404640e598ba170407291fb141626cc628809592ea088c2bf81a7116e03043f98751012a17d41cb87ab13a9039629a86830b8217f46f2808d8d3a1bbc8558bca809f02940208c4700960afc0fe80a500820c2c027402f805e46ea027c02b188e012c15f81bd009e023206bd1bb0a7205f44c7828b244a04a2046c9e3018a25d412c807c809f012c623802b12ea069c3418535011a22dc027810c811b25d407291fb011902960208c4700960afc01580a518ba0c2c5008975014e278a052cc4700960afc020802b18ba0c2c3418a0112ea029445b853d05060e344d98a0b017f088c15883490cf61d7c4e483ce814b069c33d80c102da0d24259831b0db601cc3f989d5110e26ca046ca0b025e26ca03dc34900f90106623804b057e00ac03d80410ba202340ba80a515fa036c39985df0a0a3e1a052c07b188e012c15f808d02ea00ac0208b270ba2029420780110c1a1a7405f87d711ee18b4347828b04320e0c1788183192902fe474867b0e1a226c56640a5811a010403d802b00962c9c623898d144a0afc12c85d1051e14d433d8cc108ba15d2046c02b009601045938c47131a1744052808d15fa14049b8408d8056012c0208c47131a02942e8807b011a07c40fc85df0a1640648ce8ef68143151c05f408d8056012c0208c47131a029459385d10a16023408f8b2e80830c2c03d8c4700960afc015867b014201040ba88b70696035c4f183b100d2056206bc17501ae3614178806707ce325206bc8b713de0e3c4d9809b903a27e2020c04b188e0afc05080690096311c0158a01141a010404d40a18096311c015807b057e06f44ba81a7069202844f180c505be28040ba80db08823db2050cc470056012c03d82bf014205d407b8d8507ba018c06b80690bbe03ac1a740f792ea06f403481a70bbe) (q (ReplayFast.packedGroup 6 0x1a41dc849280d3003417b928d1b79018e34e802b000200340188037001e01840cf853921ca1a14299826b00c60c8c175406382b6055449c400f80020184872913717320814064869d001a067c93e802b006200dc34289350a360b3c11385a9001e077428d862680c300ac000800d006200dc34e805100c204b4003877e80c300045cc81d70056003401880370d0a21ec0cd8365024605fc01d81e280b343940004051a26e000201bcc45140e0c446034031800600060188001005600dc6ca8058806f0004015803700b1013e8c187a0806f1a740188001223200ac0cd805109ce01b40e48c510132379c27486e08063000401586cd18a2000401586cd00c63174000802b0d9a00ac0008037009e0e3c015806100d20904015803109d224bc6498bbf12aa318424080a080c300ac1c784e92262379c04c84e708fa2c3418589f2809f013c000802b072a01665ba808c809f0004015804f189a026c0808960809f013c0158c7f0056327c2a4895516420d2c6558971040501464f4830b1605013e000802b0d9a00040158e152262139c1c784e9006e1704027830b163e01bc5814001800247cc031802b18ba1ab2023c08f196d0006031800100a231c40238d95015d014602380011b2a02bc02880e300560292028c0470002018c05a8d95053a0e0c1af81070f3600ac04a8b208003018401580e3128a1a2405b802b0d42016403186ad01c6076c11f8b310d42014404186890d5a0da42878857018e0cac3f787f50fee049c37686e70d560002063c4e908090166015868901c6016405bcb1d0c1a1a84028850f08d609ba02cc06300561a8435680b701e6016205bc02b0d420144344850f08d643ec42b85470fee1aac2b3816d1281018603089f1015d023e88e8d7e80c300ac03087391956327c61b846900c6074c4b88b2112aa0d2c23786ab02da432464940618056018c39c8971193e2c840308c61053a023c13a819905be0cf44388bbe811f00ac64f806115be31846558607053a25541a5808f1952306c16f860d0cb206644f28d72811f00ac64f895502da2b7c59884d880c300ac14e806112aa09d46de81ad01e6084a030c50b19560d2c5204047808e47cc01586ad008e317403140478056011c4f886ac808f011c138806280a32c541878c9e808f018c01589f1100e1ab414e805103520d4402380e305c9011e64f8c7f008e0672028c02b13e2018c356829d0a42014429f8dbd04ea063c0db822080a3023c015805100c2048c27a802b00c21a3c0288549167e0d4433340a58a1e21c4274892e811f0604031c063005624ec0318c51005628dc0a34063811e018c01580a51b2a0232052c08f00da00ac04680630056385489881c90336444c2e084e7143e02946288099016e0c2c58f8ae9146a238a052cc5100c614dc015819b0d02379c06d80a50d7605ec3b48388814b14dc34080a4816f27a416088b0814b01940c5409993ba0c2c57b408f8056023c4f880a51641023e0158063011e3654590897104b2314404acd950056255405a8c61018e11bc32f85051afe324a047c19500c6023c39c8258811f00ac04787391641023e015808f0e7231fc8bf8c60811f018c015819b04b225c454e8cab18fe13e4229846f0bce198c6288955011e30dc2338b7f012a0f442618c92812b126414583ba811f02540cd8971011d025629a86831bca17fc8fd408f8056066c4aa8c7f177e2074649408d812a281a031c08d0132018a046c063011e018c05b808d00c61424067408381062ba2067c02b01c6375c3fb86ab10da0c3c0b48cb71619026e502830d163d0236031808d00562512031c0630056327c0158063012a018c0158b2100c600ac503809b00c602960158fe08137018c046802b153a324c65583490a16151c33f8a62811b026c04681db011d026e031802b193e02342e98063005611ac4b88b21153a0a3c1a48cc0812b0c2c590408d811a025404cc02b0d8d025604680630056327a047c02b16e90236015808d011e038c28483db125d023e04680630056281a046c08d016e0234031802b255e11ac4b88c07153a0a446b78cc10c1618342e0869d03aa2a14654408d80c625c40158871143e11ac202846f0d56142c2af85471925020e1878c3680db00ac3664063805607fc4f886cc80c32c0c1838be880a32c541838bfa809f261c50289e90cfe11ac22f89f2807f00fc028404b8cfe261a01fc1df03d62f4a01bcb15061627ea018c67d0cfe2bda017c7c5088500ae01f802f188e00dc0158031070e12341e482c8806344dc06780eb21c900ae01b803f005e012c623802b013244dc87287af165a480c5da82050062013c1f381f702ca055c2798124809f43940dc913717de1a741f980f4806f1a7401f802f0096311c0158095009e49f48729137019e067c0cc81b1017a2e64102806100c600dc04d806d05ee077423883e680db0354047403793de282c4f189f909de0ec401b406381064392027c0950d3a00fc017804b188e00ac046809917324394102804f165a0bac031809b00da07840ab8a0880db00ac025808f005e1a74596913721ca06e40cc8b99040a02f43428c47134a167c03680a503861062036c685078e181c07285c700d9018e0768062809f00bc04c90e50372066489b8b99040a075c046804b0056025401f8685188e082430883650866) (ReplayFast.packedGroup 6 0xc444ca40159b4a000401080150116020c00b40158042000c0008b8b0cf6002c0188ab900362e4401e801500a200b451d40518b0a1acc33d8001009a0d2405386e509662d9c3d686db00a2040c08582cb00f6195c53084c50a922dca016c02100020a741c08351005a0d8459c402d867a184c25987ad0db61b74028875b0206087c3f981990e75005602b8001171e18342bf867b002a00b202bc03101f6008201ec00117162ae433d8169007a2ce430987ad00a300042858cb716f900f6010817702d200045c5801b17222ae4018867b00420294060834b08a612cc2fa86af026a04ec0878071005a0a743978b8f2706087c19c402d8002029455c80c1125a171403d401b80022ae40188b8b0cf600840058c5d06fe24b45c78349014e12cc5b386af10da02fc0b48b39110e0a0c03180c10149005e000808b0ac5002e0058841002e015c047800100d6459c36b805f1b0a006c01e873300ba00b429b8069088a433c0428d3707620142034c6bb0d7e0212016c00b1082005c02b802100621b5c6c2805d0a0a023c8b380690e66017c01e802d014a000404083ad00e634e469b8f7b125a03ec32a857307c61a6c12d406b8016210400b8057004200c40478087011201aa043c00b1082005c02b8021010e00c2044c17b01f5021e05488410002022417a8b91010e2e2a044c0a910822c8459380878b8a05ec1c281610349021629b8001013a0f1c282808505ea00445938277164102165c78b9104ee2e2a035c001125a0294043808100e601aa040c0010cee2bba035c7cd00d31ccc4674031800212943e48001094a01a200bc00b1082000c010400b8136000c02b808f1b4a026c05682f505fe2c244c680e70016289407d87d1053a31740aa8b27002e103c27c83510d262c9c0088ce310221bdc05a401795fa1ccc06d84ef1e863d247a586290ae63d1a005c0ad00ae369417a8b09011e02940058afd0e3e2c242a68b12801708fc05680571b4a0bd458480e705fe263404780a5016e2c8400b864d164e00c4005823f000217140618fbb013209147db80f321dd00c68d8821b0112087200bc08f0136369405682f500ae2c2427c8b2101ce0bfc4c6800105462c9c0429155236202040188017076e03bc2e2806a810b369405682f500ae026c17f898d05462c9c5908b0901ce00040058085045e17147ee40859b4a02b417a805701360bfc4c682a3164e2c8458480e7011e029400085c5018602147a5810302f63e82042c08f010a1b5c03585730349030e0ad815514de04647a6812b1ebd002e05680571b4a0bd458480e700021714792876114de392c082800a816f369402b80ad05ea023c0528aef00e62c844b8834d161230ac23787970bee0bbc05ac0df162502b602b808f1b4a029404d80011572030418589a3015a2e2c0008ab9069619fc5b9848f015e24b405a8b910546046c3268b5b171e2dcc3648b7c816b0d2c2e2807c815f0d2c33f80010fa231742078351172212145c740ad8002015c6d28ab9011e02941a58b7322fe2d9a054c2a30c99015e0548303061e023c0008057156502a6001809a814b029417a830305fe23a400688b6814b000447e830f062e234c00688a28143030c0608aaa811f028404780208143263c050816510c50286050898f02fa30a451f815d13d611da050c98f02fa14e46388161183a05940ae8863029a0ea436b843b04fe2f7c362409b9b4a0082028cb8b05ea2c82010c02100a1023e16886b111fe023a04ccfa9049a3eea041c00d0105025e7098130812b365c030409188b61d1a047c6950d36147a046c69106b204e2041c001041d017657e800105ea2d9a010c00d00c1007e00c8096803b2e4400e8b888013006c01086b50d66017404181d9003e001478f8367047a000c0048090803f19bc33486b30036007c01083fd21ce1f1414c81f718fa0f4407886370b7d020e01081d9003601740e7808323a63c7a041c01b00ba07a40e7822b0d661ad401081f303ca474c002820b06ce08f400181ef012217948a3823f23e101b6000836680d3268c17a898c80c723f451d8f8516b50186000825080b31de40774055a04207ac7634051800205ba011c02307a20fac745404f8642178a00acb8f1476005459c833f16f101360d381a1157200344d1403786ce0012018cd85087201341ad80b90ae61c02015c00124b9001e00388f317d9009600681930261008e7fc83df1d11003e0e389be800f0a4c14640018002008c872800f0d3e44dc022800d0056017401880371b2a47441ca82d1000e00940d883870792013c23d82f6809f0ee42398c7c804b003c34f8023005600040068031006e44642738395267e47448729137008a017405680bd0d6a291c0b382ad08de0ba429681f30cbe120441493050049008e00780010d0a0ffc34f800d005600c401b8d9523a2016402880cd008a01840d8838700460fbc1f98257111a167c273804f062201542e98c0480c300ac000800d0062003c02880cd267e19f402c8045006e474434f868508b20ab414381670ab2480c26a8c4909ae170415280670c160184282855a80c326fc4b780a91409003e000800f23a200c4006802b006d013e4df89fb11622774502867d0fe1003e0008061226e2e64872869d001a067c0d88045070e1c8493e802b006200dc0078e1508da16a40318671009e))) (q (ReplayFast.packedGroup 6 0x2cba015c01f002e0074045800505ea0c0c00c8697072a0b444bf85c10056261a010c00505ea0c0c00c9113003e001417a8987003e001417a88a1002e022c05a87b10dce11ac021807705162eaa00ec00505ea0c0c8898018802f001417a83030032007c0428d95002e26046cb84e7003a1e5c06f8982803b001417a801f002e0c0c00c8987010a365c28b897f09ce36544c0803d0b821ee43c68d271bbe36d44be801117e2228200bc03d000a0bd418185db003100160028017004200746cb84e7002a170400f80010062266c889808b133a00ac4ca839500de265a018c0050bb60052015cdd50762074200ec005002a176c00f8005002e000400a8d970a2e00740628d950cfe17044cb8d7d133a1e3c54a82c31005008600a85db011d00762ed8994800b005c18780150b82000401080570bb22e2c00e8005005600fc0ba80a5018200c405b806b02d219fc03c846f033217dc09d80710caa09b40208b8e8057001400b830f0002015c00a8b8b0042176400e886b10d2170400f802b0a1611ac02980a5006e0d24161833d00e60adc59c80b7171e026440080890462161430081b500fe0cdc1be8038806f0c1c33f90270ffe35dc66081710206152c13e807b22b9001600b830f0002015c00a8b8b0042176400e867f0b82139c01b804d005614842358053014a0014039834901a201f2029c67f0165013600b8057061e00dc29a8511007e01340528053018200c2029c0570002008429780ae806300540008b8b0b8200c403c404d804200540008c71237605f40288031042a0844157403f80ae00841a4834b00e631c4052403789ce0c3c0008015171617045b383b11c4a04cc5298b8a802f007c00089770e72005c00c401f83b601940ed8043003e05dc02183850836015c3408043003e0e241c2816104fe028c01b804300ae0e2417f80150d0209fc074403780b60e14000816104fe0bfc1858d971c1600dc04285150a2e136c49e83cb01ba045201bc46b08ca2adc3288aa8803f010c00f82ab003e0bfc00a830b00ae365c000805b006e234c2e084e70a2a145c2b58155155a2aac0508db500be1e442948bb707ed00de17f801500ae05542eb830b010a0bfc000847b16822ada00fc2ff002a015c6cb8001003e036c25784ad00ea0e5428b8037037607640418295007e190c23d40438002013201bc0db095a015c28b82850002007c0ec81370e2a2dec60784730a26020c2578067007e015c06d8513095a145c04184af00ce00040aa8285181e2dec2398053008600da03ac513000229bc0338517095a12bc889847b01060452021c09b0d02055c3dd80830d8a010c153863f0c820922021c6810d8a12e41508c0f04be06ac30f808b07160a7c779860d048d00de5d5809a806b1ad401b4005872a008405c853d000a05dc0a540058172121c021800501961082002c3950172121c01a8511095e008401a86690d661b5c03a8329000a104c0bb89ea80eb07dc08e86b3024e0f0c26984cd21ce0a640f0870f0a4a01d423a870b044a024c20340358cd21acc01a800502c2059426f40b9872a02e409e806b004102de05b8020817302e405d815d070502ee29e8969016d02e629e8969004102de14e805680e7005c03940b58a160bf2059c34b20c9028605088f1018a234a041c2890795012e33d804a80d301a40418016800f001c14780e7145102b604580ab85fe0c445a440a9815207940f58e6c815339a40fc8fac814f0794608402d9b2e155401680a7015202ac08480fd1fda05547dc40ab9b2a15cc0008109020a03f47a88a6f1f2502a60538d95001a3b0c74c85731d0a000422c80ef0165029e6ca800d0322168c05480a71d3102a61f290110b460034053c5a90b3a313c1d340a382920504362826908b628fa040c5c5075e050a034c00100d1008e0118080813b00044d0800305f6270a04dc0010ab901a63508068813306b40cb404f8002013a047c00119b5014e0298ce0811b03f4674408b8116270c17d808c8117022c046c0011341022e17a800313150226397821108ad021e25583b8810b021c58d873900020212043c6a1162a0004045836e810b261417f8ab0805700ac00c404d99b6157402682ff154d0206803900307a63a4a039c001125901ae07d8056806300c451d406981160082031c6a100ad005e35080170041017e72f84c11c99017635a8b36809b0c442ae4031809a2e2a00cc021003200c202bc0210063000c0184019801a2c84006805d0032017c0528b13001a2c6c0008057125a19ec5b687ad0a161f1a02fc0a30041017600c802106c207b200cc001001a2ae402b8acd01560d6433d869100d200040068ab9159a006433d8021131e02942308b1280330174359800d00ae02ac56680010cf62ae42c2806b0c1605840ab80630bfe34945898235011a118400c8b1b014a017c5ef82e080c7059400680011572015c4968acd0156018c59383590cf61a44010808108ee119c1d78dd1014a218c034406b801a2b340008057157202ac34883590cf635c2034cb1b02722c4a031c02106fe0176000800d15722b3415a8057125a19ec6d8801080af1374010405194de02e405d403d802a002c6d282f506060bfc58d800d140100b6006801500160bec17f8003137900560058001002a00b46d28b84805b00041878207001a2ac200dc001167a) (q (ReplayFast.packedGroup 5 0x1ac447f80350e4a30cc19c82630466036200ac017222611ca008c03b00020b6c0078009004a00bc0d2801115320f441f58ea91ce60b7400a4011802e4394008869724fa1ad401c401180760b6c93e8009005e2c94058400f802e002471380170d2a1ad401b40098006010400b913721ca1ad4353804d05b600ec0178a99000600340008007001e2644872803b005e004408480f906f60dcc73680090839003e00b86b521ca44dc353804d000e000c00682db00760bec0178a990022007428b800e803b001c08480030002009401d808d05b643940068bc124fa001c0018001001a399473482d91cde0024736837b001d004600b86a7000e43940cc8001004a1ad400e8e65011a00fc1e68e8b0062004201fc0170b82000400685d7133a00fc1d882b7075e26544cf80f3132500761e980fd003a3e62026c4af007100f635a8007007a0004395811080970e5400b40498086401480483df1d19010e02183d907ae3a4a021ce8b07e2401a020c00d012900260068008807f003404e403d8d6a01b200bc069002e0012017c1531c1900661dc8049030e14dc303802e80230064008401d8032007201cc0191a7900de00c8754806b00642b6403180321e1a016c01921a100ae003899b05f626f2010c0070e55007e00280030002003400389bb05f6266200cc6850009004e17d8005001a001c4db401187da0f2a003c2ff000d002604b8366800f00140ed8057000600440ed800921ca001c68185170129001e0098007226e000416d80030022076c18880950a2e006c00f88350031007e8729137008a000416d80031866383400ccb4507622a62009c1db00c9001e00180010022076c00c85170036007c0048007002630941dc802100b63a6c0ef8ea68027007c00382950006076c88982ac800f004400f81db0032145c00180091a06004c0cc8d9503b60004889800708b203ba004c1db00020022009c0030002006488980ab0332007c0ed80110a2e006c1b38d03184a008402a80a709a202040094021875a2d32003c003000202ac6ca81db055a00b40548293000d007e0ed8001229e4392004c0350012433a00cc00303b60252008c0110032007c0ed8001222602b200cc1db0616018c00c401f8022076c03081db000200840028311168a19ec00f801b00562ca40c4927d11d900ae34a86b514aa0252010c00106222d0a00fc46b0ba613f404f401d87da299200bc003009d00460018005800a0bd418180190e72005c2aa800505ea0c0c00c801f0002365c2738021003a022c235802b0a36260429e80e70d26014402589870b8a15240908011104e12e44be847312ba06f46cd8fa50496) (ReplayFast.packedGroup 4 0x14000800300120d9c008804b000e003c005800d002600ac2808015178205fc01d8e87020a006a00ac00d0016000c01580110096004c280800906ce003c00a803b007a006405e8017083a05a400dc047003d005e00b800702b6055400d86510122021c37f8ec702123fc200dc007011611ec23580fe803300ec001800906ce003c01981550051005600b8cbb0021004e009801a8023006400e800f001a29bc00a8010803b00345d7800f0016000c0708029083a05fc069851a8033000c00c400b801e000c000800b003300241b3400b8002002a00ac01d00b20554019400ba26e005c00590e5036236540068a6f0082145c01d803d083a009c61284490032001c00a400b802e43946ca800d08b203bc005801da33a00a2005d0e5001a44540058040802b1bfc16b400b802e00346ca90e5007600f400b800d0a2e1164627800b0d4e1244016401194de0b4a007c0090006000400680208013003489b8067005e003c00b80150022002435a801d11fe3094129401d8022001c001800d1781003e00a800f0012008c0248437086a017200ac015003a0044003800f0012000c00682db007605fc5e081a500863a341ef9004803b00240054015802e004400486b5001a439489b8045002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41516 : (runProg 6 (evenMask 217) (s41516,get4 s41516 0) p41516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h89 h94 h100 h109 h114 h115 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41516 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,Z7465,(R u1 Z3 1)⟩,⟨Z993,Z5176,Z993,Z993⟩,⟨Z1879,Z5636,Z1879,Z1879⟩,⟨(R u126 Z2807 126),Z6592,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4539,Z7850,(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1143 7),Z5281,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5811,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6779,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4968,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u28 Z1403 28),Z5383,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u12 Z2255 12),Z6048,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3427,Z6885,Z3427,Z3427⟩⟩,⟨⟨Z811,Z5079,Z811,Z811⟩,⟨(R (R Z1653 u92 92) u94 94),Z5490,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u57 Z2515 57),Z6276,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3672,Z7158,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4077,Z7597,(R u65 Z33 65)⟩,⟨Z1027,Z5204,Z1027,Z1027⟩,⟨Z1937,Z5722,Z1937,Z1937⟩,⟨Z2878,Z6661,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z341 7),Z4905,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,Z5308,Z1223,Z1223⟩,⟨(R Z2162 u46 46),Z5847,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3071,Z6804,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z628 79),Z4989,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1458,(R Z5406 u114 114),Z1458,Z1458⟩,⟨(R (R Z2293 u76 76) u100 100),Z6100,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3500,Z6911,Z3500,Z3500⟩⟩,⟨⟨Z877,Z5099,Z877,Z877⟩,⟨(R u65 Z1700 65),Z5518,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u115 Z2644 115),Z6340,(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3737,Z7200,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4227,Z7723,(R u65 Z67 65)⟩,⟨Z1077,Z5226,Z1077,Z1077⟩,⟨Z1973,Z5754,Z1973,Z1973⟩,⟨Z2920,Z6720,Z2920,Z2920⟩⟩,⟨⟨(R u12 Z452 12),Z4926,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1293,Z5331,Z1293,Z1293⟩,⟨Z2207,Z5942,Z2207,Z2207⟩,⟨(R u126 Z3205 126),Z6832,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z683,(R (R Z5030 u109 109) u114 114),Z683,Z683⟩,⟨(R u62 Z1510 62),(R Z5435 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2396 u109 109),Z6158,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3545,Z7038,Z3545,Z3545⟩⟩,⟨⟨(R Z914 u114 114),Z5123,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5581,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2666,Z6416,Z2666,Z2666⟩,⟨Z3783,Z7261,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4299,Z7801,(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1108,Z5258,Z1108,Z1108⟩,⟨(R u36 Z2036 36),(R Z5777 u114 114),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2949 121),Z6746,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4945,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1353,Z5363,Z1353,Z1353⟩,⟨Z2239,Z6000,Z2239,Z2239⟩,⟨Z3325,Z6866,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5059,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u79 Z1582 79),(R Z5467 u114 114),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6212,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3611,Z7081,Z3611,Z3611⟩⟩,⟨⟨Z973,Z5154,Z973,Z973⟩,⟨(R u36 Z1829 36),Z5614,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2719,Z6488,Z2719,Z2719⟩,⟨Z3832,Z7304,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,Z7481,(R u1 Z11 1)⟩,⟨Z1002,Z5187,Z1002,Z1002⟩,⟨Z1894,Z5647,Z1894,Z1894⟩,⟨(R Z2821 u114 114),Z6608,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4599 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1149 7),(R (R Z5286 u109 109) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z5819 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6785,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4973 u114 114),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1407 28),Z5388,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u36 Z2259 36),Z6066,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3447,Z6889,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z828 1),Z5084,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5496 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6296,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3689,Z7170,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4121,Z7604,(R u1 Z38 1)⟩,⟨Z1046,Z5209,Z1046,Z1046⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5728 u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2897,Z6676,Z2897,Z2897⟩⟩,⟨⟨Z387,Z4910,Z387,Z387⟩,⟨(R (R Z1232 u72 72) u87 87),Z5316,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2171,(R Z5858 u114 114),Z2171,Z2171⟩,⟨(R Z3118 u128 128),Z6811,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z653,Z5009,Z653,Z653⟩,⟨(R Z1469 u61 61),Z5418,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2313,Z6112,Z2313,Z2313⟩,⟨Z3510,Z6925,Z3510,Z3510⟩⟩,⟨⟨Z883,Z5106,Z883,Z883⟩,⟨Z1706,Z5540,Z1706,Z1706⟩,⟨(R u115 Z2649 115),Z6356,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3756,Z7213,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4247,Z7771,(R u65 Z71 65)⟩,⟨Z1082,Z5231,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z5759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2928 u128 128),Z6726,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z472,Z4930,Z472,Z472⟩,⟨Z1305,Z5336,Z1305,Z1305⟩,⟨Z2217,Z5958,Z2217,Z2217⟩,⟨(R u63 Z3229 63),Z6849,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z696,(R Z5036 u114 114),Z696,Z696⟩,⟨(R u62 Z1518 62),Z5440,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2407 63),Z6168,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3560,Z7049,Z3560,Z3560⟩⟩,⟨⟨Z938,Z5139,Z938,Z938⟩,⟨(R u115 Z1805 115),Z5599,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u36 Z2680 36),Z6432,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3806,Z7266,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4361,Z7812,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R Z5262 u114 114),Z1118,Z1118⟩,⟨Z2044,(R Z5789 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2954 121),Z6751,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z519 u15 15),Z4950,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z5367 u114 114),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2243,Z6012,Z2243,Z2243⟩,⟨Z3337,Z6870,Z3337,Z3337⟩⟩,⟨⟨Z758,Z5064,Z758,Z758⟩,⟨Z1606,(R Z5473 u109 109),Z1606,Z1606⟩,⟨Z2485,Z6224,Z2485,Z2485⟩,⟨Z3619,Z7087,Z3619,Z3619⟩⟩,⟨⟨Z977,(R Z5159 u114 114),Z977,Z977⟩,⟨(R u36 Z1833 36),(R Z5619 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6512,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3840,Z7409,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,Z7514,(R u1 Z16 1)⟩,⟨Z1009,Z5194,Z1009,Z1009⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z5710,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨Z2829,Z6628,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z316 7),(R Z4651 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1197,(R Z5292 u114 114),Z1197,Z1197⟩,⟨(R Z2131 u109 109),(R (R Z5825 u109 109) u114 114),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6790,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z605,Z4980,Z605,Z605⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5394 u109 109),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2269,Z6076,Z2269,Z2269⟩,⟨Z3454,Z6894,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z847 65),Z5089,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z5506,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z6316,Z2576,Z2576⟩,⟨Z3712,Z7190,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4189,Z7614,(R u1 Z43 1)⟩,⟨Z1058,(R Z5214 u109 109),Z1058,Z1058⟩,⟨Z1955,Z5734,Z1955,Z1955⟩,⟨(R (R Z2904 u54 54) u64 64),Z6690,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4915 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1242 57),Z5320,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,Z5878,Z2180,Z2180⟩,⟨(R (R Z3123 u92 92) u128 128),Z6817,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z658,(R Z5015 u114 114),Z658,Z658⟩,⟨Z1487,(R Z5423 u109 109),Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),Z6128,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,Z6943,Z3521,Z3521⟩⟩,⟨⟨Z895,Z5112,Z895,Z895⟩,⟨(R u36 Z1726 36),(R Z5559 u109 109),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u115 Z2658 115),Z6376,(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3761,Z7223,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4263,Z7783,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u54 54),Z5237,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1990 7),(R Z5765 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2936 57),Z6733,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z484,Z4935,Z484,Z484⟩,⟨(R (R Z1339 u89 89) u94 94),Z5342,(R (R Z1339 u89 89) u94 94),(R (R Z1339 u89 89) u94 94)⟩,⟨Z2223,Z5968,Z2223,Z2223⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6857,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),(R Z5043 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1553,(R Z5456 u109 109),Z1553,Z1553⟩,⟨(R u79 Z2434 79),Z6180,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3568,Z7071,Z3568,Z3568⟩⟩,⟨⟨(R Z943 u51 51),Z5144,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u36 Z1821 36),Z5604,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2684,Z6448,Z2684,Z2684⟩,⟨Z3823,Z7274,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z247,Z4405,Z7825,Z247⟩,⟨(R Z1126 u94 94),(R Z5269 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2070,(R Z5794 u109 109),Z2070,Z2070⟩,⟨(R u121 Z2959 121),Z6756,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4956,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u28 Z1395 28),Z5373,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 Z2247 36),Z6024,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3378,Z6876,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z776 12),Z5069,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u28 Z1611 28),Z5478,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2495,Z6240,Z2495,Z2495⟩,⟨Z3649,Z7112,Z3649,Z3649⟩⟩,⟨⟨(R u28 Z981 28),(R Z5165 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1837 36),(R Z5625 u109 109),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2749,Z6528,Z2749,Z2749⟩,⟨Z3860,Z7453,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4053,Z7562,(R u65 Z22 65)⟩,⟨(R Z1018 u92 92),Z5199,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1924,(R Z5717 u109 109),Z1924,Z1924⟩,⟨(R u63 Z2840 63),Z6648,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4687 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1206,(R Z5299 u114 114),Z1206,Z1206⟩,⟨(R Z2157 u46 46),(R Z5835 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3048 121),Z6795,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4984,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1447,Z5400,Z1447,Z1447⟩,⟨(R Z2289 u100 100),Z6090,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3470,Z6898,Z3470,Z3470⟩⟩,⟨⟨Z864,(R Z5094 u109 109),Z864,Z864⟩,⟨(R u65 Z1692 65),(R Z5513 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u54 54),Z6330,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3719,Z7195,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4203,Z7656,(R u65 Z63 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5219,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1963,Z5747,Z1963,Z1963⟩,⟨Z2911,Z6712,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z428 65),Z4921,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1256,Z5325,Z1256,Z1256⟩,⟨Z2187,Z5898,Z2187,Z2187⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6824,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),(R Z5021 u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5429,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R u126 Z2390 126),Z6140,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3530,Z7003,Z3530,Z3530⟩⟩,⟨⟨Z907,Z5118,Z907,Z907⟩,⟨(R (R Z1759 u100 100) u114 114),Z5568,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u115 Z2662 115),Z6396,(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3776,Z7243,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4287,Z7792,(R u36 (R u12 Z159 12) 36)⟩,⟨(R Z1102 u54 54),(R Z5241 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1996 7),Z5771,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6742,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4941,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1346 28),(R Z5346 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2233,Z5980,Z2233,Z2233⟩,⟨Z3319,Z6861,Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5052,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u63 Z1566 63),Z5461,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2461,Z6192,Z2461,Z2461⟩,⟨Z3596,Z7077,Z3596,Z3596⟩⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z5149 u109 109),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u36 Z1825 36),(R Z5609 u109 109),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u115 Z2699 115),Z6468,(R u115 Z2699 115),(R u115 Z2699 115)⟩,⟨Z3828,Z7285,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z270,Z4453,Z7843,Z270⟩,⟨(R u7 Z1135 7),Z5274,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5800,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6760,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4962,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 Z1399 28),Z5378,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6036,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3386,Z6880,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z788 79),Z5074,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u28 Z1618 28),(R Z5484 u109 109),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R Z2504 u128 128),Z6260,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3658,Z7147,Z3658,Z3658⟩⟩,⟨⟨(R u28 Z987 28),(R Z5170 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1843 36),(R Z5630 u109 109),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2770,Z6580,Z2770,Z2770⟩,⟨Z3866,Z7461,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,Z7466,(R u1 Z5 1)⟩,⟨Z997,(R Z5179 u114 114),Z997,Z997⟩,⟨Z1885,(R Z5639 u114 114),Z1885,Z1885⟩,⟨(R u126 Z2812 126),Z6596,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4543,Z7851,(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1145 7),Z5282,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z5812,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6780,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4969,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5384 u114 114),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u36 Z2256 36),Z6052,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3428,Z6886,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R Z5080 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5491,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2516 57),Z6284,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3674,Z7161,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4079,Z7599,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1032,Z5205,Z1032,Z1032⟩,⟨(R (R Z1945 u46 46) u54 54),Z5723,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2884,Z6664,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z342 7),Z4906,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1226,Z5310,Z1226,Z1226⟩,⟨Z2163,Z5848,Z2163,Z2163⟩,⟨(R u28 Z3091 28),Z6806,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z631,Z5005,Z631,Z631⟩,⟨Z1459,Z5412,Z1459,Z1459⟩,⟨(R (R Z2294 u76 76) u100 100),Z6104,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3501,Z6912,Z3501,Z3501⟩⟩,⟨⟨Z879,Z5100,Z879,Z879⟩,⟨(R u65 Z1701 65),Z5519,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u115 Z2645 115),Z6344,(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3738,Z7201,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4231 u114 114),Z7728,(R u65 Z68 65)⟩,⟨Z1078,(R Z5227 u109 109),Z1078,Z1078⟩,⟨Z1974,(R Z5755 u114 114),Z1974,Z1974⟩,⟨Z2923,Z6723,Z2923,Z2923⟩⟩,⟨⟨(R u12 Z453 12),Z4927,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u28 Z1299 28),(R Z5332 u109 109),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2210,Z5954,Z2210,Z2210⟩,⟨(R u126 Z3207 126),Z6834,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z685,(R Z5032 u109 109),Z685,Z685⟩,⟨(R u62 Z1513 62),Z5436,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2401,Z6160,Z2401,Z2401⟩,⟨Z3546,Z7042,Z3546,Z3546⟩⟩,⟨⟨(R Z915 u114 114),Z5124,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1765,Z5582,Z1765,Z1765⟩,⟨Z2677,Z6420,Z2677,Z2677⟩,⟨Z3801,Z7262,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z4303,Z7808,(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨Z1109,Z5259,Z1109,Z1109⟩,⟨Z2038,Z5783,Z2038,Z2038⟩,⟨(R u121 Z2950 121),Z6747,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z493,(R Z4946 u114 114),Z493,Z493⟩,⟨Z1358,Z5364,Z1358,Z1358⟩,⟨Z2240,Z6004,Z2240,Z2240⟩,⟨Z3326,Z6867,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5060,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u79 Z1585 79),Z5469,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6214,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3613,Z7082,Z3613,Z3613⟩⟩,⟨⟨Z974,Z5155,Z974,Z974⟩,⟨(R u36 Z1830 36),Z5615,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2731,Z6492,Z2731,Z2731⟩,⟨Z3833,Z7305,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,Z7484,(R u1 Z12 1)⟩,⟨Z1003,Z5188,Z1003,Z1003⟩,⟨Z1895,Z5648,Z1895,Z1895⟩,⟨Z2825,Z6612,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z303 7),(R Z4633 u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1182,(R Z5288 u109 109),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z5820 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z6786,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4975,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5390 u109 109),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6068,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3449,Z6890,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z830 1),Z5085,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1659,(R Z5497 u114 114),Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z6300,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3707,Z7171,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4123,Z7605,(R u1 Z39 1)⟩,⟨Z1047,Z5211,Z1047,Z1047⟩,⟨Z1951,(R Z5729 u109 109),Z1951,Z1951⟩,⟨(R (R Z2899 u54 54) u64 64),Z6680,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4911,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1233 u72 72) u87 87),Z5317,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2173,(R Z5860 u114 114),Z2173,Z2173⟩,⟨(R (R Z3119 u92 92) u128 128),Z6812,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z654,Z5010,Z654,Z654⟩,⟨(R Z1470 u61 61),Z5420,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6114,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3515,Z6926,Z3515,Z3515⟩⟩,⟨⟨Z887,(R Z5107 u109 109),Z887,Z887⟩,⟨Z1712,(R Z5545 u114 114),Z1712,Z1712⟩,⟨(R u115 Z2651 115),Z6360,(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3758,Z7215,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4257,Z7772,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1087,Z5232,Z1087,Z1087⟩,⟨(R u7 Z1984 7),(R Z5761 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2929 u128 128),Z6729,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z473,(R Z4931 u114 114),Z473,Z473⟩,⟨Z1313,Z5337,Z1313,Z1313⟩,⟨Z2219,Z5960,Z2219,Z2219⟩,⟨(R u63 Z3230 63),Z6851,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z701 u94 94),Z5038,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 Z1519 62),Z5441,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2409 63),Z6172,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3563,Z7051,Z3563,Z3563⟩⟩,⟨⟨(R Z940 u51 51),(R Z5140 u109 109),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5600 u109 109),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2681,Z6438,Z2681,Z2681⟩,⟨Z3808,Z7267,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4363,Z7813,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,Z5264,Z1121,Z1121⟩,⟨(R u36 Z2047 36),(R (R Z5790 u109 109) u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2955 121),Z6752,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z535,Z4952,Z535,Z535⟩,⟨(R (R Z1390 u89 89) u92 92),Z5369,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u36 Z2244 36),Z6016,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3341,Z6872,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z770 12),(R Z5065 u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u28 Z1607 28),Z5474,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2487,Z6228,Z2487,Z2487⟩,⟨Z3620,Z7088,Z3620,Z3620⟩⟩,⟨⟨(R u28 Z978 28),Z5161,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1834 36),Z5621,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6516,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3854,Z7428,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,Z7544,(R u1 Z17 1)⟩,⟨Z1012,Z5195,Z1012,Z1012⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R Z5711 u114 114),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R u63 Z2833 63),Z6632,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4659,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1200,Z5294,Z1200,Z1200⟩,⟨Z2136,(R (R Z5826 u109 109) u114 114),Z2136,Z2136⟩,⟨(R u57 Z3034 57),Z6791,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z606,Z4981,Z606,Z606⟩,⟨(R u28 Z1412 28),(R Z5395 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2271,Z6080,Z2271,Z2271⟩,⟨Z3456,Z6895,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z849 65),Z5091,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1677 1),Z5510,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2581 u54 54),Z6320,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3713,Z7191,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4191,Z7621,(R u1 Z44 1)⟩,⟨Z1067,Z5215,Z1067,Z1067⟩,⟨Z1959,Z5736,Z1959,Z1959⟩,⟨Z2905,Z6704,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z415 65),Z4917,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R Z5321 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2183,Z5886,Z2183,Z2183⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6818,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z663,Z5017,Z663,Z663⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z5425 u114 114),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R Z2321 u61 61),Z6134,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,Z6953,Z3524,Z3524⟩⟩,⟨⟨Z901,Z5113,Z901,Z901⟩,⟨Z1729,(R Z5562 u109 109),Z1729,Z1729⟩,⟨(R u115 Z2659 115),Z6380,(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3762,Z7224,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,Z4269,Z7787,Z141⟩,⟨(R Z1099 u54 54),Z5238,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1992 7),(R Z5766 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6735,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z485,Z4937,Z485,Z485⟩,⟨(R (R Z1340 u92 92) u94 94),Z5343,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2224,Z5970,Z2224,Z2224⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6858,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5044 u114 114),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1554,Z5457,Z1554,Z1554⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6182,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3570,Z7073,Z3570,Z3570⟩⟩,⟨⟨(R u115 Z947 115),Z5145,(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u36 Z1822 36),Z5605,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2685 36),Z6452,(R u36 Z2685 36),(R u36 Z2685 36)⟩,⟨Z3825,Z7278,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z267,(R Z4437 u109 109),Z7827,Z267⟩,⟨(R Z1127 u94 94),Z5270,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5796 u114 114),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2961 121),Z6757,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4958 u109 109),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u28 Z1396 28),(R Z5374 u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2248,Z6028,Z2248,Z2248⟩,⟨Z3382,Z6877,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z777 12),Z5070,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u28 Z1612 28),Z5479,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2498,Z6244,Z2498,Z2498⟩,⟨Z3653,Z7138,Z3653,Z3653⟩⟩,⟨⟨Z983,(R (R Z5166 u109 109) u114 114),Z983,Z983⟩,⟨(R u36 Z1838 36),(R (R Z5626 u109 109) u114 114),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2755,Z6532,Z2755,Z2755⟩,⟨Z3861,Z7456,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,Z7569,(R u65 Z23 65)⟩,⟨(R Z1021 u92 92),(R Z5200 u109 109),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1925,Z5718,Z1925,Z1925⟩,⟨(R Z2848 u51 51),Z6652,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u7 Z338 7),Z4711,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1207,(R Z5300 u114 114),Z1207,Z1207⟩,⟨(R Z2159 u46 46),(R Z5839 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u115 Z3058 115) 121),Z6798,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨(R Z623 u15 15),(R Z4985 u114 114),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1449,Z5401,Z1449,Z1449⟩,⟨(R (R Z2290 u76 76) u100 100),Z6092,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3472,Z6899,Z3472,Z3472⟩⟩,⟨⟨Z868,Z5095,Z868,Z868⟩,⟨(R u65 Z1694 65),Z5514,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u115 Z2640 115),Z6332,(R u115 Z2640 115),(R u115 Z2640 115)⟩,⟨Z3722,Z7196,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4211,Z7672,(R u65 Z64 65)⟩,⟨(R Z1074 u69 69),Z5220,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1966,Z5748,Z1966,Z1966⟩,⟨Z2914,Z6713,Z2914,Z2914⟩⟩,⟨⟨(R Z436 u89 89),Z4922,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1288,Z5327,Z1288,Z1288⟩,⟨Z2188,Z5906,Z2188,Z2188⟩,⟨(R u126 Z3197 126),Z6825,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z678 u46 46),Z5025,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1504 62),Z5432,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2391 126),Z6144,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3531,Z7024,Z3531,Z3531⟩⟩,⟨⟨Z911,(R Z5119 u109 109),Z911,Z911⟩,⟨(R Z1760 u100 100),Z5570,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u115 Z2663 115),Z6400,(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3778,Z7246,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z4289 u114 114),Z7793,(R u36 (R u12 Z161 12) 36)⟩,⟨Z1103,Z5243,Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z5772,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6743,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4942,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1347 28),Z5348,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2236,Z5984,Z2236,Z2236⟩,⟨Z3320,Z6862,Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5054,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u63 Z1568 63),Z5462,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2463,Z6200,Z2463,Z2463⟩,⟨Z3603,Z7078,Z3603,Z3603⟩⟩,⟨⟨Z970,Z5150,Z970,Z970⟩,⟨(R u36 Z1826 36),Z5610,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u115 Z2701 115),Z6472,(R u115 Z2701 115),(R u115 Z2701 115)⟩,⟨Z3829,Z7287,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z290,Z4455,Z7844,Z290⟩,⟨(R u7 Z1137 7),Z5275,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5803 u114 114),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6761,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z553 12),Z4963,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5379,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u12 Z2252 12),Z6038,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3388,Z6882,Z3388,Z3388⟩⟩,⟨⟨(R u79 Z794 79),Z5075,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u28 Z1623 28),(R Z5485 u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2506 u128 128),Z6264,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3663,Z7148,Z3663,Z3663⟩⟩,⟨⟨(R u28 Z988 28),(R Z5172 u114 114),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1844 36),(R Z5632 u114 114),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2771,Z6584,Z2771,Z2771⟩,⟨Z3868,Z7462,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,Z7469,(R u1 Z6 1)⟩,⟨Z999,(R Z5180 u114 114),Z999,Z999⟩,⟨Z1888,(R Z5640 u114 114),Z1888,Z1888⟩,⟨(R u126 Z2813 126),Z6600,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4567 u114 114),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1146 7),Z5283,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2102 57),Z5814,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6782,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z4971 u109 109),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1405 28),Z5386,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6056,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3441,Z6887,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z817 1),Z5081,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5492,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6288,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3675,Z7164,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z35,Z4083,Z7601,Z35⟩,⟨Z1038,Z5206,Z1038,Z1038⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5725 u109 109),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2885,Z6668,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z343 7),Z4907,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1229 u72 72) u87 87),Z5313,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2166,Z5850,Z2166,Z2166⟩,⟨(R Z3092 u64 64),Z6807,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5006 u114 114),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1461,Z5413,Z1461,Z1461⟩,⟨Z2306,Z6108,Z2306,Z2306⟩,⟨Z3503,Z6915,Z3503,Z3503⟩⟩,⟨⟨Z880,Z5102,Z880,Z880⟩,⟨(R u65 Z1703 65),(R Z5534 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u115 Z2646 115),Z6348,(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3739,Z7210,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4239,Z7729,(R u65 Z69 65)⟩,⟨Z1079,Z5228,Z1079,Z1079⟩,⟨Z1975,Z5757,Z1975,Z1975⟩,⟨(R Z2925 u128 128),Z6724,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u12 Z456 12),Z4928,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u28 Z1300 28),Z5333,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2212,Z5956,Z2212,Z2212⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6835,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z689,(R Z5033 u109 109),Z689,Z689⟩,⟨(R u62 Z1515 62),(R Z5437 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2402,Z6162,Z2402,Z2402⟩,⟨Z3548,Z7044,Z3548,Z3548⟩⟩,⟨⟨(R Z916 u114 114),Z5125,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1770 36),Z5584,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2678 36),Z6424,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3803,Z7264,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),Z4307,Z7809,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1114,(R Z5260 u109 109),Z1114,Z1114⟩,⟨(R u36 Z2041 36),Z5784,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2951 121),Z6749,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z497 12),Z4948,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1384,(R Z5365 u109 109),Z1384,Z1384⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨Z3331,Z6868,Z3331,Z3331⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5062,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u79 Z1591 79),Z5470,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2479 u64 64),Z6216,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3615,Z7083,Z3615,Z3615⟩⟩,⟨⟨(R u28 Z975 28),(R Z5157 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1831 36),(R Z5617 u109 109),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2735,Z6500,Z2735,Z2735⟩,⟨Z3835,Z7337,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,Z7490,(R u1 Z13 1)⟩,⟨Z1006,Z5190,Z1006,Z1006⟩,⟨Z1897,Z5650,Z1897,Z1897⟩,⟨(R u63 Z2827 63),Z6614,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4635 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,(R Z5289 u109 109),Z1193,Z1193⟩,⟨(R u121 Z2123 121),(R Z5821 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),Z6788,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4976,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1409 28),(R (R Z5391 u109 109) u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u12 Z2261 12),Z6070,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3451,Z6892,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z840 65),Z5086,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5503,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z6304,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3708,Z7176,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4127,Z7607,(R u1 Z41 1)⟩,⟨Z1049,Z5212,Z1049,Z1049⟩,⟨Z1952,(R Z5730 u109 109),Z1952,Z1952⟩,⟨(R (R Z2900 u54 54) u64 64),Z6684,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4913 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1234 u72 72),Z5318,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2175,Z5869,Z2175,Z2175⟩,⟨(R (R Z3120 u92 92) u128 128),Z6813,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z655,(R Z5013 u109 109),Z655,Z655⟩,⟨(R Z1471 u61 61),Z5421,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6116,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,Z6927,Z3517,Z3517⟩⟩,⟨⟨Z891,Z5108,Z891,Z891⟩,⟨(R u36 Z1723 36),Z5549,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u115 Z2655 115),Z6368,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3759,Z7216,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4259,Z7774,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z5233,Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R (R Z5762 u109 109) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2930 u128 128),Z6731,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z476,Z4933,Z476,Z476⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5338,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2220,Z5962,Z2220,Z2220⟩,⟨(R u63 Z3231 63),Z6852,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z702 u94 94),Z5039,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1520 62),Z5454,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2413 63),Z6174,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3564,Z7066,Z3564,Z3564⟩⟩,⟨⟨(R Z941 u51 51),Z5141,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u36 Z1819 36),Z5601,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2682 36),Z6440,(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z3809,Z7270,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4371,Z7815,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),Z5266,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2049 36),(R Z5792 u109 109),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2956 121),Z6753,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4953,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1391 u89 89) u92 92),Z5370,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2245,Z6020,Z2245,Z2245⟩,⟨Z3372,Z6874,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z771 12),Z5066,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1608,(R Z5475 u114 114),Z1608,Z1608⟩,⟨Z2491,Z6232,Z2491,Z2491⟩,⟨Z3644,Z7091,Z3644,Z3644⟩⟩,⟨⟨(R u28 Z979 28),Z5162,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1835 36),Z5622,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6518,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3858,Z7439,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,Z7554,(R u1 Z18 1)⟩,⟨Z1015,Z5197,Z1015,Z1015⟩,⟨(R (R Z1922 u69 69) u109 109),Z5714,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u63 Z2834 63),Z6636,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4679 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1203,Z5295,Z1203,Z1203⟩,⟨Z2145,(R Z5832 u109 109),Z2145,Z2145⟩,⟨(R u121 (R u115 Z3046 115) 121),Z6793,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨Z609,Z4982,Z609,Z609⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5397 u114 114),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2274,Z6084,Z2274,Z2274⟩,⟨Z3458,Z6896,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z856 65),Z5092,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1678 1),Z5511,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2582 u54 54),Z6324,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3716,Z7193,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4197,Z7623,(R u1 Z45 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5216 u114 114),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1961,(R Z5740 u114 114),Z1961,Z1961⟩,⟨Z2908,Z6706,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),Z4918,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5323,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,Z5890,Z2185,Z2185⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6821,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z675 u46 46),Z5018,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5427,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u126 Z2386 126),Z6136,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3527,Z6976,Z3527,Z3527⟩⟩,⟨⟨Z902,Z5116,Z902,Z902⟩,⟨Z1743,(R Z5563 u109 109),Z1743,Z1743⟩,⟨(R u115 Z2660 115),Z6384,(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3763,Z7226,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4271,Z7788,(R u36 (R u12 Z156 12) 36)⟩,⟨(R Z1100 u54 54),(R Z5239 u109 109),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1993 7),(R Z5768 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z6739,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z486,Z4938,Z486,Z486⟩,⟨Z1341,(R Z5344 u109 109),Z1341,Z1341⟩,⟨Z2225,Z5972,Z2225,Z2225⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6859,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5045 u114 114),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u63 Z1557 63),(R Z5458 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2454,Z6184,Z2454,Z2454⟩,⟨Z3589,Z7074,Z3589,Z3589⟩⟩,⟨⟨(R u115 Z952 115),Z5146,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u36 Z1823 36),Z5606,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2686 36),Z6460,(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z3826,Z7280,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z268,(R Z4439 u109 109),Z7828,Z268⟩,⟨(R Z1128 u94 94),(R Z5271 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5798,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u121 (R Z2964 u89 89) 121),Z6758,(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4959,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5375,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u12 Z2249 12),Z6030,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3384,Z6878,Z3384,Z3384⟩⟩,⟨⟨(R Z782 u15 15),Z5071,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1614,(R Z5481 u109 109),Z1614,Z1614⟩,⟨(R Z2501 u128 128),Z6248,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3654,Z7143,Z3654,Z3654⟩⟩,⟨⟨(R u28 Z984 28),(R Z5168 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1839 36),(R Z5628 u109 109),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2766,Z6572,Z2766,Z2766⟩,⟨Z3862,Z7457,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,Z7576,(R u65 Z31 65)⟩,⟨(R Z1022 u92 92),Z5201,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1928,(R Z5719 u114 114),Z1928,Z1928⟩,⟨(R u115 Z2852 115),Z6656,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R u7 Z339 7),Z4715,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1219,(R Z5301 u114 114),Z1219,Z1219⟩,⟨Z2160,(R Z5840 u114 114),Z2160,Z2160⟩,⟨(R u121 (R u115 Z3059 115) 121),Z6799,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R Z625 u15 15),Z4987,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1450,(R Z5404 u114 114),Z1450,Z1450⟩,⟨(R Z2291 u76 76),Z6094,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3489,Z6900,Z3489,Z3489⟩⟩,⟨⟨Z871,(R Z5096 u114 114),Z871,Z871⟩,⟨(R u65 Z1695 65),(R Z5515 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u115 Z2642 115),Z6334,(R u115 Z2642 115),(R u115 Z2642 115)⟩,⟨Z3733,Z7198,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4215,Z7701,(R u65 Z65 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5222,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1971,Z5750,Z1971,Z1971⟩,⟨Z2916,Z6717,Z2916,Z2916⟩⟩,⟨⟨Z440,Z4923,Z440,Z440⟩,⟨(R u28 Z1289 28),Z5329,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2189,Z5910,Z2189,Z2189⟩,⟨(R u126 Z3198 126),Z6827,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z679,Z5027,Z679,Z679⟩,⟨(R u62 Z1507 62),Z5433,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2393 126),Z6152,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3533,Z7026,Z3533,Z3533⟩⟩,⟨⟨(R Z912 u114 114),Z5120,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5573 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u115 Z2664 115),Z6404,(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3780,Z7257,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R Z4291 u114 114),Z7798,(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨Z1105,Z5244,Z1105,Z1105⟩,⟨Z2030,(R Z5775 u114 114),Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z6744,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4943,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1349 28),Z5349,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2237,Z5988,Z2237,Z2237⟩,⟨Z3321,Z6864,Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5057,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1574 u15 15),(R Z5465 u109 109),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2472,Z6204,Z2472,Z2472⟩,⟨Z3609,Z7079,Z3609,Z3609⟩⟩,⟨⟨Z971,(R Z5151 u114 114),Z971,Z971⟩,⟨(R u36 Z1827 36),(R Z5611 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2710,Z6476,Z2710,Z2710⟩,⟨Z3830,Z7288,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z291,Z4457,Z7845,Z291⟩,⟨(R u7 Z1139 7),(R Z5277 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5804 u114 114),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6762,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4964,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 Z1401 28),Z5380,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u36 Z2253 36),Z6040,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3390,Z6883,Z3390,Z3390⟩⟩,⟨⟨Z800,Z5077,Z800,Z800⟩,⟨(R Z1630 u64 64),(R Z5486 u109 109),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2507,Z6268,Z2507,Z2507⟩,⟨Z3670,Z7149,Z3670,Z3670⟩⟩,⟨⟨Z989,Z5174,Z989,Z989⟩,⟨Z1871,Z5634,Z1871,Z1871⟩,⟨(R u126 Z2800 126),Z6586,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3873,Z7463,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3878,Z7472,(R u1 Z10 1)⟩,⟨Z1000,(R Z5181 u114 114),Z1000,Z1000⟩,⟨Z1893,(R Z5641 u114 114),Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z6604,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4575,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1148 7),(R Z5285 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),(R (R Z5817 u109 109) u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z6784,Z3018,Z3018⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4972,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5387,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u12 Z2258 12),Z6060,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3443,Z6888,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),(R Z5082 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5495 u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6292,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3677,Z7168,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4107,Z7602,(R u1 Z36 1)⟩,⟨Z1044,Z5208,Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5726 u109 109) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2888,Z6672,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z344 7),Z4908,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1231 u72 72) u87 87),Z5314,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2169,(R Z5857 u114 114),Z2169,Z2169⟩,⟨Z3105,Z6810,Z3105,Z3105⟩⟩,⟨⟨Z652,Z5008,Z652,Z652⟩,⟨Z1464,Z5415,Z1464,Z1464⟩,⟨Z2310,Z6110,Z2310,Z2310⟩,⟨Z3505,Z6924,Z3505,Z3505⟩⟩,⟨⟨Z882,Z5105,Z882,Z882⟩,⟨(R u65 Z1704 65),Z5538,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u115 Z2647 115),Z6352,(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3741,Z7212,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4243,Z7769,(R u65 Z70 65)⟩,⟨Z1081,(R Z5229 u114 114),Z1081,Z1081⟩,⟨Z1976,Z5758,Z1976,Z1976⟩,⟨(R Z2926 u128 128),Z6725,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z459,(R Z4929 u109 109),Z459,Z459⟩,⟨(R u28 Z1302 28),(R Z5334 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2216,Z5957,Z2216,Z2216⟩,⟨(R u63 Z3228 63),Z6848,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z691,(R Z5034 u109 109),Z691,Z691⟩,⟨(R u62 Z1516 62),Z5439,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2404 63),Z6166,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3550,Z7048,Z3550,Z3550⟩⟩,⟨⟨Z917,Z5138,Z917,Z917⟩,⟨(R Z1791 u51 51),Z5598,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2679,Z6428,Z2679,Z2679⟩,⟨Z3805,Z7265,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z4319,Z7810,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1115,Z5261,Z1115,Z1115⟩,⟨(R u36 Z2042 36),Z5786,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2952 121),Z6750,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z503 12),Z4949,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5366,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2242,Z6010,Z2242,Z2242⟩,⟨Z3335,Z6869,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z754 79),Z5063,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5471,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6222,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3617,Z7084,Z3617,Z3617⟩⟩,⟨⟨Z976,Z5158,Z976,Z976⟩,⟨(R u36 Z1832 36),Z5618,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2738,Z6508,Z2738,Z2738⟩,⟨Z3837,Z7400,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,Z7506,(R u1 Z15 1)⟩,⟨Z1008,Z5193,Z1008,Z1008⟩,⟨Z1903,(R Z5709 u109 109),Z1903,Z1903⟩,⟨Z2828,Z6620,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z309 7),(R Z4641 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1195,(R Z5290 u109 109),Z1195,Z1195⟩,⟨(R u121 Z2125 121),(R (R Z5824 u109 109) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6789,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z599,Z4977,Z599,Z599⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5393 u109 109),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z6072,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨Z3452,Z6893,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z843 65),Z5088,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z5504,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2563,Z6308,Z2563,Z2563⟩,⟨Z3710,Z7188,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4135,Z7613,(R u1 Z42 1)⟩,⟨Z1054,Z5213,Z1054,Z1054⟩,⟨Z1954,(R Z5732 u114 114),Z1954,Z1954⟩,⟨(R (R Z2902 u54 54) u64 64),Z6688,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4914,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5319 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,Z5874,Z2177,Z2177⟩,⟨(R Z3121 u92 92),Z6814,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z657,Z5014,Z657,Z657⟩,⟨(R Z1472 u61 61),Z5422,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6124,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3519,Z6940,Z3519,Z3519⟩⟩,⟨⟨Z892,Z5111,Z892,Z892⟩,⟨(R u36 Z1724 36),(R Z5551 u109 109),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u115 Z2656 115),Z6372,(R u115 Z2656 115),(R u115 Z2656 115)⟩,⟨Z3760,Z7221,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4261,Z7777,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1093,Z5236,Z1093,Z1093⟩,⟨(R u7 Z1987 7),(R Z5764 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2933 57),Z6732,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z483,Z4934,Z483,Z483⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5341,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2221,Z5964,Z2221,Z2221⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6856,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z5040,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1521,Z5455,Z1521,Z1521⟩,⟨(R u63 Z2415 63),Z6176,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3566,Z7068,Z3566,Z3566⟩⟩,⟨⟨(R Z942 u51 51),(R Z5142 u114 114),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u36 Z1820 36),(R Z5602 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2683 36),Z6444,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3820,Z7273,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4393,Z7823,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),Z5268,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2054,(R Z5793 u109 109),Z2054,Z2054⟩,⟨(R u121 Z2958 121),Z6755,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4955,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1393 u89 89),Z5371,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u12 Z2246 12),Z6022,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3373,Z6875,Z3373,Z3373⟩⟩,⟨⟨Z774,(R Z5067 u114 114),Z774,Z774⟩,⟨Z1609,Z5477,Z1609,Z1609⟩,⟨Z2493,Z6236,Z2493,Z2493⟩,⟨Z3645,Z7092,Z3645,Z3645⟩⟩,⟨⟨Z980,Z5163,Z980,Z980⟩,⟨(R u36 Z1836 36),Z5623,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6524,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3859,Z7440,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,Z7559,(R u65 Z21 65)⟩,⟨(R Z1017 u92 92),Z5198,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z5715,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R u63 Z2839 63),Z6644,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4683 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,Z5296,Z1205,Z1205⟩,⟨Z2151,(R Z5833 u109 109),Z2151,Z2151⟩,⟨(R u121 Z3047 121),Z6794,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4983 u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5399,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2280,Z6086,Z2280,Z2280⟩,⟨Z3469,Z6897,Z3469,Z3469⟩⟩,⟨⟨(R Z859 u89 89),Z5093,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u65 Z1689 65),Z5512,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2585 u54 54),Z6328,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3718,Z7194,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4201,Z7632,(R u65 Z62 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5218,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1962,(R Z5741 u114 114),Z1962,Z1962⟩,⟨Z2910,Z6708,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z422 65),Z4919,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1251 57),Z5324,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2186,Z5894,Z2186,Z2186⟩,⟨(R u62 Z3190 62),Z6823,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z676 u46 46),Z5019,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1497 u94 94),Z5428,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2388 126),Z6138,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3528,Z6986,Z3528,Z3528⟩⟩,⟨⟨Z904,Z5117,Z904,Z904⟩,⟨Z1756,(R Z5564 u109 109),Z1756,Z1756⟩,⟨(R u115 Z2661 115),Z6392,(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3775,Z7236,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4273,Z7791,(R u36 Z157 36)⟩,⟨(R Z1101 u54 54),Z5240,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1995 7),Z5770,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z6741,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4939,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1344 28),Z5345,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2230,Z5976,Z2230,Z2230⟩,⟨Z3318,Z6860,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5051,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u63 Z1560 63),Z5460,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2459,Z6188,Z2459,Z2459⟩,⟨Z3591,Z7075,Z3591,Z3591⟩⟩,⟨⟨(R u115 Z958 115),Z5148,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u36 Z1824 36),Z5608,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u115 Z2697 115),Z6464,(R u115 Z2697 115),(R u115 Z2697 115)⟩,⟨Z3827,Z7283,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z269,(R Z4447 u114 114),Z7837,Z269⟩,⟨(R u7 Z1132 7),Z5273,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5799,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2965,Z6759,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z551 12),(R Z4960 u114 114),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u28 Z1398 28),(R Z5376 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u36 Z2250 36),Z6032,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3385,Z6879,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z787 79),Z5073,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u28 Z1617 28),(R (R Z5482 u109 109) u114 114),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R Z2503 u128 128),Z6252,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3656,Z7146,Z3656,Z3656⟩⟩,⟨⟨Z986,(R Z5169 u109 109),Z986,Z986⟩,⟨(R u36 Z1842 36),(R Z5629 u109 109),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2767,Z6576,Z2767,Z2767⟩,⟨Z3863,Z7458,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4059,Z7584,(R u65 Z32 65)⟩,⟨Z1023,(R Z5202 u114 114),Z1023,Z1023⟩,⟨Z1931,Z5721,Z1931,Z1931⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6660,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4904,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1221,Z5307,Z1221,Z1221⟩,⟨(R Z2161 u46 46),(R Z5841 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3060 121),Z6801,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u79 Z626 79),Z4988,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1455,(R Z5405 u114 114),Z1455,Z1455⟩,⟨(R (R Z2292 u76 76) u100 100),Z6098,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3498,Z6909,Z3498,Z3498⟩⟩,⟨⟨Z875,Z5098,Z875,Z875⟩,⟨(R u65 Z1698 65),Z5517,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u115 Z2643 115),Z6338,(R u115 Z2643 115),(R u115 Z2643 115)⟩,⟨Z3735,Z7199,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4223 u109 109),Z7705,(R u65 Z66 65)⟩,⟨Z1076,Z5225,Z1076,Z1076⟩,⟨Z1972,(R Z5753 u109 109),Z1972,Z1972⟩,⟨Z2917,Z6719,Z2917,Z2917⟩⟩,⟨⟨(R u12 Z444 12),Z4924,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u28 Z1291 28),Z5330,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2198,Z5918,Z2198,Z2198⟩,⟨(R u126 Z3204 126),Z6831,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z680,(R Z5029 u109 109),Z680,Z680⟩,⟨(R u62 Z1509 62),Z5434,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2394 126),Z6154,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3534,Z7037,Z3534,Z3534⟩⟩,⟨⟨(R Z913 u114 114),(R Z5121 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5575 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u115 Z2665 115),Z6408,(R u115 Z2665 115),(R u115 Z2665 115)⟩,⟨Z3782,Z7259,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z4297,Z7799,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1106,Z5245,Z1106,Z1106⟩,⟨(R u36 Z2035 36),(R Z5776 u114 114),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6745,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z491,(R Z4944 u109 109),Z491,Z491⟩,⟨Z1352,Z5350,Z1352,Z1352⟩,⟨Z2238,Z5996,Z2238,Z2238⟩,⟨Z3322,Z6865,Z3322,Z3322⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5058,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1580,Z5466,Z1580,Z1580⟩,⟨(R (R Z2475 u46 46) u64 64),Z6208,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3610,Z7080,Z3610,Z3610⟩⟩,⟨⟨(R u28 Z972 28),Z5153,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1828 36),Z5613,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6484,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3831,Z7291,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z293,(R Z4531 u114 114),Z7849,Z293⟩,⟨(R u7 Z1141 7),Z5278,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z5805 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6763,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4966,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5382 u109 109),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2254,Z6044,Z2254,Z2254⟩,⟨Z3425,Z6884,Z3425,Z3425⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5078,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1640,(R Z5488 u114 114),Z1640,Z1640⟩,⟨(R u57 Z2512 57),Z6272,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3671,Z7150,Z3671,Z3671⟩⟩,⟨⟨(R u28 Z990 28),Z5175,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1873,Z5635,Z1873,Z1873⟩,⟨(R u126 Z2806 126),Z6588,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3874,Z7464,Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41516 ok41516)
