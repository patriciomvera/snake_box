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
private def s27289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896017203845363302440) (lf 57349) (lf 57349)) (node (lf 33538393350181) (lf 8855491097756464660534) (lf 33538393350181) (lf 33538393350181)) (node (lf 120960776315076) (lf 7010483400919983849484) (lf 120960776315076) (lf 120960776315076)) (lf 3359035)) (node (node (lf 3288473613) (lf 1080956277062664232) (lf 3288473613) (lf 3288473613)) (node (lf 4228309015) (lf 1053954470105006156) (lf 4228309015) (lf 4228309015)) (node (lf 6510338139) (lf 7453223278585886048278) (lf 6510338139) (lf 6510338139)) (lf 3441009)) (node (node (lf 10478020865789331144716) (lf 1080958476085837868) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738356162593) (lf 6051162634893771505672) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545429098538) (lf 7231916400593078714404) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116992771199516683)) (node (node (lf 774711505958748292) (lf 98962758123572) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128656552321218) (lf 6494019600652427411464) (lf 128656552321218) (lf 128656552321218)) (node (lf 13872496543863466164312) (lf 7969930296323065118788) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 819740900799725596))) (node (node (node (lf 2483101701) (lf 8855256902879259574312) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 9150593969139103825978) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 999917878962077846) (lf 8560081960708442816524) (lf 999917878962077846) (lf 999917878962077846)) (lf 3424585)) (node (node (lf 5704491029) (lf 6863008545114027376684) (lf 5704491029) (lf 5704491029)) (node (lf 4362510377) (lf 1053958868151517268) (lf 4362510377) (lf 4362510377)) (node (lf 123710025179345) (lf 7969849206241004863510) (lf 123710025179345) (lf 123710025179345)) (lf 3187075)) (node (node (lf 1826977) (lf 7896026217641687826484) (lf 1826977) (lf 1826977)) (node (lf 111063963566275) (lf 8559955857719852957704) (lf 111063963566275) (lf 111063963566275)) (node (lf 15906480301) (lf 7231979452087373643814) (lf 15906480301) (lf 15906480301)) (lf 128649974808587)) (node (node (lf 22542605918217) (lf 7822257256844736544822) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 8781505937789120135176) (lf 112713566560397) (lf 112713566560397)) (lf 3195139) (lf 864776896402423836))) (node (node (node (lf 319495) (lf 8633941009990616088616) (lf 319495) (lf 319495)) (node (lf 62126769446957) (lf 8634031095177303195712) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901717) (lf 6051252713483388846100) (lf 8120901717) (lf 8120901717)) (lf 3408215)) (node (node (lf 5838659603) (lf 8633913990591875072044) (lf 5838659603) (lf 5838659603)) (node (lf 1414163272302936090) (lf 1080981565830021206) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 13134604255219359170596) (lf 8560009910810986151962) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 774704900767711243)) (node (node (lf 15101075617) (lf 9150422829054728552500) (lf 15101075617) (lf 15101075617)) (node (lf 14362927298) (lf 6051225685288554807304) (lf 14362927298) (lf 14362927298)) (node (lf 132507192107185) (lf 8781695105466144456742) (lf 132507192107185) (lf 132507192107185)) (lf 8855193845887406506012)) (node (node (lf 128104984289447) (lf 7896125297933001785398) (lf 128104984289447) (lf 128104984289447)) (node (lf 6375989319) (lf 8191291192222633558024) (lf 6375989319) (lf 6375989319)) (lf 3227927) (lf 9150548916650155622428))) (node (node (node (lf 42334217805837) (lf 8855392010868080934952) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482899) (lf 1080969471202197568) (lf 1482899) (lf 1482899)) (node (lf 52232909905995) (lf 8560262109091584475156) (lf 52232909905995) (lf 52232909905995)) (lf 3375461)) (node (node (lf 270345) (lf 8633995055385167888428) (lf 270345) (lf 270345)) (node (lf 95507501207548606221221916) (lf 1117024657037197402) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8121032805) (lf 8560262115688654241824) (lf 8121032805) (lf 8121032805)) (lf 1053936877918584843)) (node (node (lf 55528357437477) (lf 8855355988668131672116) (lf 55528357437477) (lf 55528357437477)) (node (lf 7046995977) (lf 7453223270889304653832) (lf 7046995977) (lf 7046995977)) (node (lf 974931) (lf 7674728344649111994430) (lf 974931) (lf 974931)) (lf 7084360458003596869660)) (node (node (lf 90068884478223274941366282) (lf 963870382527004726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16107962577) (lf 7231790286609372577804) (lf 16107962577) (lf 16107962577)) (lf 3195179) (lf 6715389554328785485864)))) (node (node (node (node (lf 286731) (lf 8633886966795087544360) (lf 286731) (lf 286731)) (node (lf 11068262641749675245580) (lf 7822284280641524072506) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 990910679573102740) (lf 7010501415318493364236) (lf 990910679573102740) (lf 990910679573102740)) (lf 3309885)) (node (node (lf 3288604689) (lf 6715425585324827770924) (lf 3288604689) (lf 3288604689)) (node (lf 12819292327) (lf 9150593979034708475980) (lf 12819292327) (lf 12819292327)) (node (lf 15101321431) (lf 8781388851895389683734) (lf 15101321431) (lf 15101321431)) (lf 3539313)) (node (node (lf 86322065875085) (lf 8855446056262632734764) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 7010393326728413020168) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407546245291) (lf 7969849213937586257956) (lf 131407546245291) (lf 131407546245291)) (lf 1053947873035026443)) (node (node (lf 1368103) (lf 1008905279289163828) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 7969759126551875895304) (lf 1679437) (lf 1679437)) (node (lf 16712007896) (lf 8560262135479863541828) (lf 16712007896) (lf 16712007896)) (lf 7084387479601361141788))) (node (node (node (lf 9463472261) (lf 7822257249148155150376) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 9150666026733141884986) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973401685) (lf 8191327223218675843084) (lf 5973401685) (lf 5973401685)) (lf 3342667)) (node (node (lf 117110136283283) (lf 7896026213243641315372) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120606761) (lf 8634085149367948017748) (lf 8120606761) (lf 8120606761)) (node (lf 123709890896033) (lf 7453367393773962166294) (lf 123709890896033) (lf 123709890896033)) (lf 3416479)) (node (node (lf 1564823) (lf 8633895980591412068404) (lf 1564823) (lf 1564823)) (node (lf 6778691653) (lf 6272568599774962565128) (lf 6778691653) (lf 6778691653)) (node (lf 7584211023) (lf 8781505954281794551846) (lf 7584211023) (lf 7584211023)) (lf 1117021358502264843)) (node (node (lf 7046766631) (lf 837769592960401462) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 7969876220142187741192) (lf 130306155323533) (lf 130306155323533)) (lf 3416479) (lf 8855301932278463594524))) (node (node (node (lf 139273) (lf 7896125290236420390952) (lf 139273) (lf 139273)) (node (lf 106114751766697) (lf 8265105220901695832128) (lf 106114751766697) (lf 106114751766697)) (node (lf 794713) (lf 7231844334202947633172) (lf 794713) (lf 794713)) (lf 3391835)) (node (node (lf 14429905047) (lf 7822284272944942678060) (lf 14429905047) (lf 14429905047)) (node (lf 12550758555) (lf 1053959967663226966) (lf 12550758555) (lf 12550758555)) (node (lf 16040927399) (lf 7453250305681208459296) (lf 16040927399) (lf 16040927399)) (lf 954848888546885643)) (node (node (lf 2885984291) (lf 864790090541957172) (lf 2885984291) (lf 2885984291)) (node (lf 4765294601) (lf 7010483398720960593928) (lf 4765294601) (lf 4765294601)) (node (lf 132507057856721) (lf 7969849217236121141290) (lf 132507057856721) (lf 132507057856721)) (lf 6862963500321660567580)) (node (node (lf 128104447385737) (lf 8633995060882726027318) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223439) (lf 8560262102494514708488) (lf 6510223439) (lf 6510223439)) (lf 3326235) (lf 1080949679992815644))) (node (node (node (lf 95118293049477) (lf 963862685945610280) (lf 95118293049477) (lf 95118293049477)) (node (lf 1532067) (lf 9150666030031676768320) (lf 1532067) (lf 1532067)) (node (lf 1558297154224275482) (lf 6272613643467817746454) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506533)) (node (node (lf 50031738724379) (lf 8265096202707324796972) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592311) (lf 8855491120846208843872) (lf 4362592311) (lf 4362592311)) (node (lf 66528037642281) (lf 7010510435711887654948) (lf 66528037642281) (lf 66528037642281)) (lf 837768490630152203)) (node (node (lf 55528357404677) (lf 8265096207105371308084) (lf 55528357404677) (lf 55528357404677)) (node (lf 7047159817) (lf 8781388844198808289288) (lf 7047159817) (lf 7047159817)) (node (lf 958565) (lf 8191246185913173721150) (lf 958565) (lf 958565)) (lf 810733700873879580)) (node (node (lf 129205167022243) (lf 1008906378532306998) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107586579) (lf 7969660049559096819724) (lf 6107586579) (lf 6107586579)) (lf 3506477) (lf 7822194198753371848744)))) (node (node (node (node (lf 1335429) (lf 7084369471799921393704) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 8855301948771138011194) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151126) (lf 8560027917512914272268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3350935)) (node (node (lf 10134659219) (lf 7822230229749414133804) (lf 10134659219) (lf 10134659219)) (node (lf 450613) (lf 9150666036628746534988) (lf 450613) (lf 450613)) (node (lf 53332690018337) (lf 7969741119849947774998) (lf 53332690018337) (lf 53332690018337)) (lf 3506547)) (node (node (lf 720662262378037388) (lf 1116987273641754668) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624206496) (lf 8559919828922833928200) (lf 106115624206496) (lf 106115624206496)) (node (lf 130857723322538) (lf 8560172045895129923620) (lf 130857723322538) (lf 130857723322538)) (lf 1053954470104891403)) (node (node (lf 10846928735012546469894) (lf 1053941275965554740) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 44535388872717) (lf 7674638242969750470664) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941725) (lf 8560262136579375169606) (lf 1941725) (lf 1941725)) (lf 8264979100320919928860))) (node (node (node (lf 10000375941) (lf 8855274917277769089064) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 918839883811356736) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769431) (lf 7305586274501646270484) (lf 66526963769431) (lf 66526963769431)) (lf 3457357)) (node (node (lf 117110136283269) (lf 8633895976193365557292) (lf 117110136283269) (lf 117110136283269)) (node (lf 991297) (lf 1080980466318475348) (lf 991297) (lf 991297)) (node (lf 1013431976714698912) (lf 7674755344256643710998) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3539325)) (node (node (lf 4362346525) (lf 7527109350565335220276) (lf 4362346525) (lf 4362346525)) (node (lf 116561924366530) (lf 7305586267904576503816) (lf 116561924366530) (lf 116561924366530)) (node (lf 16108085482) (lf 8191237165519779430438) (lf 16108085482) (lf 16108085482)) (lf 6862945485923151052828)) (node (node (lf 7046766629) (lf 7822284278442500816950) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 7674737322161552801800) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3178765) (lf 8855355975473992138780))) (node (node (node (lf 11275411588) (lf 8633995053186144632872) (lf 11275411588) (lf 11275411588)) (node (lf 105564995944616) (lf 9150548936441364922432) (lf 105564995944616) (lf 105564995944616)) (node (lf 136903762043093) (lf 8191075026037589147668) (lf 136903762043093) (lf 136903762043093)) (lf 3539291)) (node (node (lf 270359) (lf 8633941012189639344172) (lf 270359) (lf 270359)) (node (lf 4094124077) (lf 123152013983834) (lf 4094124077) (lf 4094124077)) (node (lf 15973810342) (lf 7969849211738563002400) (lf 15973810342) (lf 15973810342)) (lf 810742494416699399)) (node (node (lf 1351843) (lf 8855301945472603127860) (lf 1351843) (lf 1351843)) (node (lf 7047159879) (lf 7969714090555602108424) (lf 7047159879) (lf 7047159879)) (node (lf 1085498367919587536) (lf 7969930282029413957674) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 774704903854850076)) (node (node (lf 8560081976655523119240) (lf 954863182601158710) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7583965261) (lf 5534689831825006821388) (lf 7583965261) (lf 7583965261)) (lf 3522845) (lf 8855446047466539712540))) (node (node (node (lf 94568470126724) (lf 92365688356904) (lf 94568470126724) (lf 94568470126724)) (node (lf 4094074917) (lf 8855392030659290234956) (lf 4094074917) (lf 4094074917)) (node (lf 15101305037) (lf 7453205264187376533526) (lf 15101305037) (lf 15101305037)) (lf 3441003)) (node (node (lf 1286173) (lf 9150539918246993887276) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 1117021358502264932) (lf 12953575611) (lf 12953575611)) (node (lf 16175145129) (lf 8560036937906308562980) (lf 16175145129) (lf 16175145129)) (lf 1008905279020367883)) (node (node (lf 99517145063587) (lf 9150539922645040398388) (lf 99517145063587) (lf 99517145063587)) (node (lf 12101532535098593280008) (lf 7231871349203642138632) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 8121147479) (lf 8191291221909447508030) (lf 8121147479) (lf 8121147479)) (lf 8855247889082935050268)) (node (node (lf 1053944578930204834) (lf 1116992771199811638) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12544308436063486623764) (lf 7231799293808627335180) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3260721) (lf 8633850937998068514856)))) (node (node (node (node (lf 1597603) (lf 819747497198403624) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 954865382295502906) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 8560054939110678544396) (lf 122609976533143) (lf 122609976533143)) (lf 3547567)) (node (node (lf 1269907) (lf 810742497637990444) (lf 1269907) (lf 1269907)) (node (lf 8120705079) (lf 8855401042256591503444) (lf 8120705079) (lf 8120705079)) (node (lf 1585320401457315872) (lf 7674638250666331865110) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424633)) (node (node (lf 990879889489035404) (lf 6863008549512073887796) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033746499) (lf 7010429355525432049672) (lf 5033746499) (lf 5033746499)) (node (lf 15906726093) (lf 7010528451209908797478) (lf 15906726093) (lf 15906726093)) (lf 117654455762955)) (node (node (lf 100066833784994) (lf 9150639001836842729524) (lf 100066833784994) (lf 100066833784994)) (node (lf 1495239061920055308) (lf 7305766411889671651336) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 210014640652382) (lf 8781623070961850581072) (lf 210014640652382) (lf 210014640652382)) (lf 9150422815860589019164))) (node (node (node (lf 13221666949) (lf 7896071247040891846696) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 7896161332227578953792) (lf 7449600047) (lf 7449600047)) (node (lf 8120901719) (lf 7010456383720266088468) (lf 8120901719) (lf 8120901719)) (lf 3424597)) (node (node (lf 954862087049461892) (lf 7822257251347178405932) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638710399003) (lf 9150666041026793046100) (lf 34638710399003) (lf 34638710399003)) (node (lf 6778806339) (lf 8781650060673777647638) (lf 6778806339) (lf 6778806339)) (lf 3441023)) (node (node (lf 6510092321) (lf 8264979113515059462196) (lf 6510092321) (lf 6510092321)) (node (lf 116561924366468) (lf 8191029983444245594120) (lf 116561924366468) (lf 116561924366468)) (node (lf 1657386792662138928) (lf 8191291208715307974694) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 756690505345335324)) (node (node (lf 97318121824421) (lf 8633941017687197483062) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465227) (lf 7674755336560062316552) (lf 5436465227) (lf 5436465227)) (lf 3211535) (lf 954848889621086236))) (node (node (node (lf 221195) (lf 954855486019764264) (lf 221195) (lf 221195)) (node (lf 1080969475564863656) (lf 1116998268757950528) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123159866687700) (lf 7453250299084138692628) (lf 123159866687700) (lf 123159866687700)) (lf 3440993)) (node (node (lf 2214764553) (lf 7896125292435443646508) (lf 2214764553) (lf 2214764553)) (node (lf 4362575901) (lf 131948912345178) (lf 4362575901) (lf 4362575901)) (node (lf 1908841) (lf 8191237162221244547104) (lf 1908841) (lf 1908841)) (lf 954857684640038923)) (node (node (lf 1351717) (lf 918833286070501428) (lf 1351717) (lf 1351717)) (node (lf 7047094341) (lf 6272631650169745866760) (lf 7047094341) (lf 7047094341)) (node (lf 1085497268139327664) (lf 7674737344151785357360) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 8855211860285916020764)) (node (node (lf 1400875) (lf 8855392018564662329398) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 6124985642184786214924) (lf 132506252353741) (lf 132506252353741)) (lf 3211559) (lf 1116978477548732444))) (node (node (node (lf 918828892453707908) (lf 1008898682219397160) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148056213) (lf 963882477154910284) (lf 12148056213) (lf 12148056213)) (node (lf 14832738461) (lf 8781370837496880168982) (lf 14832738461) (lf 14832738461)) (lf 3285391)) (node (node (lf 33537051025429) (lf 9150548925446248644652) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581121) (lf 5460866824533992112136) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 7674611236765148987428) (lf 1925227) (lf 1925227)) (lf 1053941275965161483)) (node (node (lf 99517145063557) (lf 8634040095779488186420) (lf 99517145063557) (lf 99517145063557)) (node (lf 99739700883462732043010058) (lf 7969741112153366380552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986667575) (lf 8781623061066245931070) (lf 7986667575) (lf 7986667575)) (lf 7527091322972686172188)) (node (node (lf 33538393350187) (lf 9150593966940080570422) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510599237829) (lf 7010456379322219577356) (lf 121510599237829) (lf 121510599237829)) (lf 3473717) (lf 6862999535715749363752))))) (node (node (node (node (node (lf 548869) (lf 810740297943646248) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 9150639002936354357302) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960776315028) (lf 7231844329804901122060) (lf 120960776315028) (lf 120960776315028)) (lf 3391803)) (node (node (lf 5435957261) (lf 1116985074618499112) (lf 5435957261) (lf 5435957261)) (node (lf 3691307031) (lf 1080976068271882316) (lf 3691307031) (lf 3691307031)) (node (lf 6510338135) (lf 7674584207470803320854) (lf 6510338135) (lf 6510338135)) (lf 3457393)) (node (node (lf 10478020867438799912972) (lf 1116987273641672748) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362575905) (lf 6124949611188743929864) (lf 4362575905) (lf 4362575905)) (node (lf 1630363545428901930) (lf 7674638258362913259556) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 105559156588551)) (node (node (lf 810740302977712260) (lf 1053941275965472820) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15705145547) (lf 7231889363602151653384) (lf 15705145547) (lf 15705145547)) (node (lf 16712007896) (lf 8191291225207982391364) (lf 16712007896) (lf 16712007896)) (lf 8633895967397272535068))) (node (node (node (lf 2483134469) (lf 9150404808059149271080) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907620) (lf 1080966172667314234) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122060220711062) (lf 7453340366678639755276) (lf 122060220711062) (lf 122060220711062)) (lf 3457353)) (node (node (lf 5704687637) (lf 7084369473998944649260) (lf 5704687637) (lf 5704687637)) (node (lf 532533) (lf 1080980466318393428) (lf 532533) (lf 532533)) (node (lf 123710025179297) (lf 8191210135125922136086) (lf 123710025179297) (lf 123710025179297)) (lf 3219847)) (node (node (lf 1269911) (lf 819754094268170292) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 5903633718300100444168) (lf 1613893) (lf 1613893)) (node (lf 1080994218401956012) (lf 7453340380972290916390) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 131948912345099)) (node (node (lf 3288670247) (lf 7896044233139708969014) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849485) (lf 7305793433487435923464) (lf 121509793849485) (lf 121509793849485)) (lf 3252619) (lf 8265006121918684200988))) (node (node (node (lf 581639) (lf 8855301938875533361192) (lf 581639) (lf 581639)) (node (lf 62126769446953) (lf 8855392024062220468288) (lf 62126769446953) (lf 62126769446953)) (node (lf 729173) (lf 6125039689778361270292) (lf 729173) (lf 729173)) (lf 3424599)) (node (node (lf 5838921751) (lf 8855274919476792344620) (lf 5838921751) (lf 5838921751)) (node (lf 12819325099) (lf 1117010363385856086) (lf 12819325099) (lf 12819325099)) (node (lf 13134604253569890156580) (lf 7453250302382673575962) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 810733698323546123)) (node (node (lf 123708011454621) (lf 7527136372163099492404) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436399685) (lf 6051252706886319079432) (lf 5436399685) (lf 5436399685)) (node (lf 132507192074449) (lf 7010555475006696325162) (lf 132507192074449) (lf 132507192074449)) (lf 9150341751067296202780)) (node (node (lf 128104447402121) (lf 918834385582129206) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449731143) (lf 8560226073697495678984) (lf 7449731143) (lf 7449731143)) (lf 3277079) (lf 1008892084881145884))) (node (node (node (lf 80999653353768227677749252) (lf 9150539916047970631720) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1532087) (lf 1116998268758032448) (lf 1532087) (lf 1532087)) (node (lf 52232909840411) (lf 8781650059574266019860) (lf 52232909840411) (lf 52232909840411)) (lf 3391845)) (node (node (lf 729121) (lf 9150503889449974857772) (lf 729121) (lf 729121)) (node (lf 1564735) (lf 1053965465221365856) (lf 1564735) (lf 1564735)) (node (lf 66527500738601) (lf 8781623044573571514400) (lf 66527500738601) (lf 66527500738601)) (lf 1080958476085461003)) (node (node (lf 55528894308389) (lf 9150503893848021368884) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047159889) (lf 7674584199774221926408) (lf 7047159889) (lf 7047159889)) (node (lf 811091) (lf 7969876249829001691198) (lf 811091) (lf 811091)) (lf 7527082315773431414812)) (node (node (lf 102815948431523) (lf 8634040096878999814198) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 7305577262904345001996) (lf 5839167571) (lf 5839167571)) (lf 3375405) (lf 6862963506918730334248)))) (node (node (node (node (lf 286739) (lf 8855247895680004816936) (lf 286739) (lf 286739)) (node (lf 11068316686594672508940) (lf 7896071256936496496698) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1761367) (lf 7453223273088327909388) (lf 1761367) (lf 1761367)) (lf 3244351)) (node (node (lf 5436088337) (lf 6862999537914772619308) (lf 5436088337) (lf 5436088337)) (node (lf 104465886920854) (lf 1080976068271964236) (lf 104465886920854) (lf 104465886920854)) (node (lf 15034212566) (lf 6272640665065582018582) (lf 15034212566) (lf 15034212566)) (lf 3359091)) (node (node (lf 88521223348365) (lf 9150593961442522431532) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624206496) (lf 7231754255613330292744) (lf 106115624206496) (lf 106115624206496)) (node (lf 130307900137643) (lf 7305793448880598712356) (lf 130307900137643) (lf 130307900137643)) (lf 1116998268757737479)) (node (node (lf 88858040197222780681601030) (lf 8634085131775761973300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 8560054936911655288840) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712007896) (lf 8781623064364780814404) (lf 16712007896) (lf 16712007896)) (lf 7527109337371195686940))) (node (node (node (lf 10000343173) (lf 837761895707918376) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 7822338327135587500096) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 5903633724897170210836) (lf 66526426882133) (lf 66526426882133)) (lf 3375437)) (node (node (lf 99516339626117) (lf 819749696221659180) (lf 99516339626117) (lf 99516339626117)) (node (lf 991285) (lf 8855446078252865290324) (lf 991285) (lf 991285)) (node (lf 123709622460577) (lf 7674728322658879438870) (lf 123709622460577) (lf 123709622460577)) (lf 3441021)) (node (node (lf 1826967) (lf 8855256909476329340980) (lf 1826967) (lf 1826967)) (node (lf 55531042086981) (lf 6493929528659879837704) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584210991) (lf 7305793449980110340134) (lf 7584210991) (lf 7584210991)) (lf 6346436651858344083484)) (node (node (lf 3288670245) (lf 8633913996089433210934) (lf 3288670245) (lf 3288670245)) (node (lf 130305886822541) (lf 8191237149027105013768) (lf 130305886822541) (lf 130305886822541)) (lf 3482023) (lf 9150449837458353291292))) (node (node (node (lf 335881) (lf 918826689000734760) (lf 335881) (lf 335881)) (node (lf 132503030833321) (lf 963875880085143616) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967257) (lf 7305631310497920057364) (lf 8120967257) (lf 8120967257)) (lf 3440987)) (node (node (lf 117659959222418) (lf 7896071249239915102252) (lf 117659959222418) (lf 117659959222418)) (node (lf 104466155389082) (lf 1080981565830103126) (lf 104466155389082) (lf 104466155389082)) (node (lf 15637995687) (lf 7674638256163890004000) (lf 15637995687) (lf 15637995687)) (lf 1053928081825431563)) (node (node (lf 2886000675) (lf 8265006135112823734324) (lf 2886000675) (lf 2886000675)) (node (lf 5973352519) (lf 7231844327605877866504) (lf 5973352519) (lf 5973352519)) (node (lf 132507057856689) (lf 7305793452179133595690) (lf 132507057856689) (lf 132507057856689)) (lf 7084324429206577840156)) (node (node (lf 128104984289417) (lf 8855355989767643299894) (lf 128104984289417) (lf 128104984289417)) (node (lf 7583965263) (lf 8781623031379431981064) (lf 7583965263) (lf 7583965263)) (lf 3375389) (lf 1116978477548650524))) (node (node (node (lf 112710479093893) (lf 8855401018067335692328) (lf 112710479093893) (lf 112710479093893)) (node (lf 1532051) (lf 7896161338824648720460) (lf 1532051) (lf 1532051)) (node (lf 1558297154224209946) (lf 6493974572352735019030) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3539301)) (node (node (lf 10404368996933625331722) (lf 954857685714108460) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4228341815) (lf 9150639026026098540640) (lf 4228341815) (lf 4228341815)) (node (lf 7584161833) (lf 7453232293481722200100) (lf 7584161833) (lf 7584161833)) (lf 864790088797028363)) (node (node (lf 88253503491431971867082756) (lf 954862083760619572) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101532535098593296452) (lf 6272640657369000624136) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 958549) (lf 8781541996272953114686) (lf 958549) (lf 958549)) (lf 8264952078723155656732)) (node (node (lf 102266125508770) (lf 100062269751350) (lf 102266125508770) (lf 102266125508770)) (node (lf 46734814781461) (lf 8191020978444014092300) (lf 46734814781461) (lf 46734814781461)) (lf 3522861) (lf 7895981175048344272936)))) (node (node (node (node (lf 1597573) (lf 7527091329569755938856) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 9150449853951027707962) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038389123694614) (lf 7010528436916257636364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3408193)) (node (node (lf 10403094675) (lf 7896017206044386557996) (lf 10403094675) (lf 10403094675)) (node (lf 8120623157) (lf 963886874530332756) (lf 8120623157) (lf 8120623157)) (node (lf 53332689952801) (lf 8191102048734865047574) (lf 53332689952801) (lf 53332689952801)) (lf 3252619)) (node (node (lf 990879889489084564) (lf 8855491092258906521644) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953452704) (lf 5534689829625983565832) (lf 12953452704) (lf 12953452704)) (node (lf 129758144315562) (lf 8191264186018032074788) (lf 129758144315562) (lf 129758144315562)) (lf 1080976068271767563)) (node (node (lf 10846928735012479320070) (lf 1080962874132430900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920104516) (lf 7969786148149640167432) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1933532) (lf 7969930299621600002122) (lf 1933532) (lf 1933532)) (lf 837755299309240348))) (node (node (node (lf 11074117765) (lf 9150422822457658785832) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 8633995066380284166208) (lf 3154468903) (lf 3154468903)) (node (lf 6510288983) (lf 7674521155976508391444) (lf 6510288983) (lf 6510288983)) (lf 3490125)) (node (node (lf 810733704834072708) (lf 8855256905078282829868) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 991273) (lf 1117009263874310228) (lf 991273) (lf 991273)) (node (lf 1013431976446263456) (lf 8191264178321450680342) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359103)) (node (node (lf 6509830173) (lf 7822257255745224917044) (lf 6509830173) (lf 6509830173)) (node (lf 954875284410613892) (lf 7453160220494521352200) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1974385) (lf 7674737338654227218470) (lf 1974385) (lf 1974385)) (lf 7084306414808068325404)) (node (node (lf 3288670217) (lf 7896071254737473241142) (lf 3288670217) (lf 3288670217)) (node (lf 8707854109071898132620) (lf 7969885227341442498568) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3195149) (lf 9150503880653881835548))) (node (node (node (lf 1376393) (lf 8855355982071061905448) (lf 1376393) (lf 1376393)) (node (lf 131953275011240) (lf 105559827890240) (lf 131953275011240) (lf 131953275011240)) (node (lf 136904298930391) (lf 8560009907512451268628) (lf 136904298930391) (lf 136904298930391)) (lf 3318163)) (node (node (lf 5972959255) (lf 8855301941074556616748) (lf 5972959255) (lf 5972959255)) (node (lf 4094124061) (lf 1080987063388209242) (lf 4094124061) (lf 4094124061)) (node (lf 15570878630) (lf 8191210140623480274976) (lf 15570878630) (lf 15570878630)) (lf 810742494416699403)) (node (node (lf 11476983971) (lf 9150449850652492824628) (lf 11476983971) (lf 11476983971)) (node (lf 5973270537) (lf 8191075019440519381000) (lf 5973270537) (lf 5973270537)) (node (lf 1085498367919587504) (lf 7305793455477668479024) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 8264916049926136627228)) (node (node (lf 1044928033423917192) (lf 8265096208204882935862) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192781) (lf 5682263784414951669772) (lf 62128917192781) (lf 62128917192781)) (lf 3277089) (lf 9150593952646429409308))) (node (node (node (lf 112160656171140) (lf 1053934678895706152) (lf 112160656171140) (lf 112160656171140)) (node (lf 4094074901) (lf 9150539935839179931724) (lf 4094074901) (lf 4094074901)) (node (lf 15101304989) (lf 7969714098252183502870) (lf 15101304989) (lf 15101304989)) (lf 3457387)) (node (node (lf 18143888236565) (lf 963864884297777196) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575607) (lf 1117024657037197412) (lf 12953575607) (lf 12953575607)) (node (lf 16712016041) (lf 8781397866791225835556) (lf 16712016041) (lf 16712016041)) (lf 98962757812231)) (node (node (lf 99517413499043) (lf 963869282344288308) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 7305658325498614562824) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 8781587032269226901566) (lf 8121147447) (lf 8121147447)) (lf 9150395794262824747036)) (node (node (lf 128655344099490) (lf 1008906378800791606) (lf 128655344099490) (lf 128655344099490)) (node (lf 102762974708232082422267924) (lf 7453160222693544607756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3375413) (lf 8855211866882985787432)))) (node (node (node (node (lf 106663500726404) (lf 8264961092519480180776) (lf 106663500726404) (lf 106663500726404)) (node (lf 130304007577765) (lf 8634031091878768312378) (lf 130304007577765) (lf 130304007577765)) (node (lf 122060287959238) (lf 7010555458514021908492) (lf 122060287959238) (lf 122060287959238)) (lf 3211591)) (node (node (lf 1220629) (lf 8633886968994110799916) (lf 1220629) (lf 1220629)) (node (lf 450601) (lf 9150548947436481200212) (lf 450601) (lf 450601)) (node (lf 1585320401457250336) (lf 8560081966206000955414) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3449251)) (node (node (lf 1319067) (lf 7084369478396991160372) (lf 1319067) (lf 1319067)) (node (lf 13356277955) (lf 7674512142180183867400) (lf 13356277955) (lf 13356277955)) (node (lf 15906726061) (lf 8560054953404329705510) (lf 15906726061) (lf 15906726061)) (lf 128649974726667)) (node (node (lf 1384489) (lf 9150666023434607001652) (lf 1384489) (lf 1384489)) (node (lf 121510062301387) (lf 7674701293364533772296) (lf 121510062301387) (lf 121510062301387)) (node (lf 210014640652350) (lf 8781650092559614853200) (lf 210014640652350) (lf 210014640652350)) (lf 7527136358968959959068))) (node (node (node (lf 13221798021) (lf 864783493472190504) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 954868680159297600) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 7231817312605183361044) (lf 6510288981) (lf 6510288981)) (lf 3473749)) (node (node (lf 7822230220957683957892) (lf 7896044227642150830124) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 1008923970718351446) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806307) (lf 7010483408616565243930) (lf 6778806307) (lf 6778806307)) (lf 3473791)) (node (node (lf 10625756967207516209168) (lf 837768493448773684) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1630279) (lf 8559964864919107715080) (lf 1630279) (lf 1630279)) (node (lf 1657386792661942320) (lf 8560226090190170095654) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 8264898035527627112476)) (node (node (lf 92919941079177) (lf 8855301946572114755638) (lf 92919941079177) (lf 92919941079177)) (node (lf 6376005711) (lf 7969903241739952013320) (lf 6376005711) (lf 6376005711)) (lf 3244303) (lf 8634031075386093895708))) (node (node (node (lf 352267) (lf 8265096200508301541416) (lf 352267) (lf 352267)) (node (lf 1499317) (lf 1008911876358930496) (lf 1499317) (lf 1499317)) (node (lf 136354006221012) (lf 7969876226739257507860) (lf 136354006221012) (lf 136354006221012)) (lf 3473761)) (node (node (lf 270357) (lf 918828888023990316) (lf 270357) (lf 270357)) (node (lf 4094074925) (lf 136347495727194) (lf 4094074925) (lf 4094074925)) (node (lf 66528037642341) (lf 8560172043696106668064) (lf 66528037642341) (lf 66528037642341)) (lf 94564040146955)) (node (node (lf 55528088969251) (lf 8265060178308352278580) (lf 55528088969251) (lf 55528088969251)) (node (lf 5436383241) (lf 6493992579054663139336) (lf 5436383241) (lf 5436383241)) (node (lf 974965) (lf 8560262124484747264048) (lf 974965) (lf 974965)) (lf 9150359765465805717532)) (node (node (lf 58827026571307) (lf 9150539923744552026166) (lf 58827026571307) (lf 58827026571307)) (node (lf 131956429430988) (lf 6272559594774731063308) (lf 131956429430988) (lf 131956429430988)) (lf 3227943) (lf 8855491083462813499420))) (node (node (node (lf 139271) (lf 8634085125178692206632) (lf 139271) (lf 139271)) (node (lf 12148048020) (lf 9150548943038434689100) (lf 12148048020) (lf 12148048020)) (node (lf 1008927826794610844) (lf 6125057705276382412822) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3342703)) (node (node (lf 18143888187405) (lf 1008900880974168108) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356260913) (lf 5534653800828964536328) (lf 35738356260913) (lf 35738356260913)) (node (lf 61030076801099) (lf 7969759141945038684196) (lf 61030076801099) (lf 61030076801099)) (lf 1080962874132037643)) (node (node (lf 99517413499013) (lf 8855401024664405458996) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385788735498) (lf 8191102041038283653128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2039929) (lf 7674737355146901635140) (lf 2039929) (lf 2039929)) (lf 7822239228152575868956)) (node (node (lf 26941055131661) (lf 1053942375477182518) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237781) (lf 7231817308207136849932) (lf 121510599237781) (lf 121510599237781)) (lf 3522869) (lf 7084360464600666636328))))) (node (node (node (node (node (lf 548871) (lf 8264952085320225423400) (lf 548871) (lf 548871)) (node (lf 33538124849165) (lf 9150666024534118629430) (lf 33538124849165) (lf 33538124849165)) (node (lf 118761551593620) (lf 7305631306099873546252) (lf 118761551593620) (lf 118761551593620)) (lf 3440955)) (node (node (lf 3288473609) (lf 9150638995239772962856) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 1117004865827717196) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338127) (lf 8191093041535610290198) (lf 6510338127) (lf 6510338127)) (lf 3482023)) (node (node (lf 88521223397525) (lf 1008900881242652716) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362477601) (lf 6272523563778688778248) (lf 4362477601) (lf 4362477601)) (node (lf 1630361895557480490) (lf 7969786163542802956324) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 105559156588555)) (node (node (lf 810742502000967812) (lf 1080962874132348980) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128656552321218) (lf 7453250292487068925960) (lf 128656552321218) (lf 128656552321218)) (node (lf 2040040) (lf 8560226106682844512324) (lf 2040040) (lf 2040040)) (lf 8855256896282189807644))) (node (node (node (lf 4630618117) (lf 7084387486198430908456) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 1116994970223149114) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 8191264172823892541452) (lf 1777753) (lf 1777753)) (lf 3490121)) (node (node (lf 46732801187861) (lf 7527091331768779194412) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705077) (lf 1117009263874228308) (lf 8120705077) (lf 8120705077)) (node (lf 123709890961617) (lf 8781505945485701529622) (lf 123709890961617) (lf 123709890961617)) (lf 3375485)) (node (node (lf 1564827) (lf 8264961099116549947444) (lf 1564827) (lf 1564827)) (node (lf 5704884293) (lf 6051207670890045292552) (lf 5704884293) (lf 5704884293)) (node (lf 1957999) (lf 7969849215037097885734) (lf 1957999) (lf 1957999)) (lf 136347495727115)) (node (node (lf 26940786663433) (lf 837769592289312822) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323589) (lf 7453367386077380771848) (lf 130306155323589) (lf 130306155323589)) (lf 3293443) (lf 864776897073512476))) (node (node (node (lf 1122313) (lf 9150449844055423057960) (lf 1122313) (lf 1122313)) (node (lf 91880723694654925561987088) (lf 9150539929242110165056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120901717) (lf 6493974571253223391252) (lf 8120901717) (lf 8120901717)) (lf 3490135)) (node (node (lf 10256777044238822162438) (lf 9150422824656682041388) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819325083) (lf 8855446079352376918102) (lf 12819325083) (lf 12819325083)) (node (lf 13134604255219358924836) (lf 8191327230915257237530) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 918820090991050759)) (node (node (lf 123158188531868) (lf 7822284277342989189172) (lf 123158188531868) (lf 123158188531868)) (node (lf 5973270597) (lf 6125039683181291503624) (lf 5973270597) (lf 5973270597)) (node (lf 132507192074417) (lf 7969786166841337839658) (lf 132507192074417) (lf 132507192074417)) (lf 6641602571436743295004)) (node (node (lf 97318121808009) (lf 8265060179407863906358) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449862223) (lf 8781587002582412951560) (lf 7449862223) (lf 7449862223)) (lf 3293463) (lf 85768618590236))) (node (node (node (lf 81000833945388945089052676) (lf 963862685274521640) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499299) (lf 8855491103254022799424) (lf 1499299) (lf 1499299)) (node (lf 50033349713947) (lf 6272586621870053474326) (lf 50033349713947) (lf 50033349713947)) (lf 3424613)) (node (node (lf 729097) (lf 7896161321232462676012) (lf 729097) (lf 729097)) (node (lf 35738356244535) (lf 1080987063388242016) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047258153) (lf 6272640672762163413028) (lf 7047258153) (lf 7047258153)) (lf 1116987273641295883)) (node (node (lf 55528088969221) (lf 7896161325630509187124) (lf 55528088969221) (lf 55528088969221)) (node (lf 5973352457) (lf 7969732104954111623176) (lf 5973352457) (lf 5973352457)) (node (lf 1666396741098553426) (lf 7674737351848366751806) (lf 1666396741098553426) (lf 1666396741098553426)) (lf 7822230220953321111580)) (node (node (lf 129204227498147) (lf 8855401025763917086774) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 7453151215494289850380) (lf 6107603027) (lf 6107603027)) (lf 3440941) (lf 7084324435803647606824)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150395800859894513704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068316684945203691532) (lf 864793389747929146) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 52232641372183) (lf 7674584201973245181964) (lf 52232641372183) (lf 52232641372183)) (lf 3277119)) (node (node (lf 5436219409) (lf 7084360466799689891884) (lf 5436219409) (lf 5436219409)) (node (lf 4362526773) (lf 1117004865827799116) (lf 4362526773) (lf 4362526773)) (node (lf 1843297) (lf 6494001593950499291158) (lf 1843297) (lf 1843297)) (lf 3391859)) (node (node (lf 121506840682645) (lf 1053936877919043628) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953567408) (lf 7453115184498247565320) (lf 12953567408) (lf 12953567408)) (node (lf 131407411765419) (lf 7674728330355460833316) (lf 131407411765419) (lf 131407411765419)) (lf 1116998268757737483)) (node (node (lf 10846892702916925472774) (lf 8855446060660679245876) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535388921869) (lf 7231916385199915925512) (lf 44535388921869) (lf 44535388921869)) (node (lf 958525) (lf 7969930297422576746566) (lf 958525) (lf 958525)) (lf 7822257242551085383708))) (node (node (node (lf 11074084997) (lf 8264979106917989695528) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 7896125303430559924288) (lf 3288719399) (lf 3288719399)) (node (lf 5973401685) (lf 6493929535256949604372) (lf 5973401685) (lf 5973401685)) (lf 3391821)) (node (node (lf 117108525670533) (lf 8264961094718503436332) (lf 117108525670533) (lf 117108525670533)) (node (lf 532521) (lf 9150593983432754987092) (lf 532521) (lf 532521)) (node (lf 1013431976714764496) (lf 8560172038198548529174) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473789)) (node (node (lf 1827007) (lf 9150404814656219037748) (lf 1827007) (lf 1827007)) (node (lf 117111747289283) (lf 7010438362724686807048) (lf 117111747289283) (lf 117111747289283)) (node (lf 13503521126143666798638) (lf 7674728331454972461094) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 6641584557038233780252)) (node (node (lf 26940786647049) (lf 9150422830154240180278) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132676) (lf 8560172030501967134728) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3514795) (lf 918820092602056732))) (node (node (node (lf 1122436) (lf 8265060171711282511912) (lf 1122436) (lf 1122436)) (node (lf 132504104607917) (lf 8634040102376557953088) (lf 132504104607917) (lf 132504104607917)) (node (lf 991321) (lf 7674566191972782178324) (lf 991321) (lf 991321)) (lf 3473755)) (node (node (lf 1543675913) (lf 864785692495446060) (lf 1543675913) (lf 1543675913)) (node (lf 4362575931) (lf 1117010363385938006) (lf 4362575931) (lf 4362575931)) (node (lf 16040648871) (lf 7231979448788838760480) (lf 16040648871) (lf 16040648871)) (lf 810740295393411083)) (node (node (lf 11208532131) (lf 864790091213045812) (lf 11208532131) (lf 11208532131)) (node (lf 7047094343) (lf 7305631303900850290696) (lf 7047094343) (lf 7047094343)) (node (lf 132507057660081) (lf 7674728333653995716650) (lf 132507057660081) (lf 132507057660081)) (lf 7527046286976412385308)) (node (node (lf 792726454291169416) (lf 9150503894947532996662) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192783) (lf 8781650052977196253192) (lf 62128917192783) (lf 62128917192783)) (lf 3440925) (lf 1008892085149630492))) (node (node (node (lf 112711552835717) (lf 9150548923247225389096) (lf 112711552835717) (lf 112711552835717)) (node (lf 837769598329962642) (lf 8265096220299510841420) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 1558295504352788506) (lf 7010483406417541988374) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359083)) (node (node (lf 12550643867) (lf 8634031084182186917932) (lf 12550643867) (lf 12550643867)) (node (lf 11732417495893935570990) (lf 9150666047623862812768) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 8121032745) (lf 7674593222366639472676) (lf 8121032745) (lf 8121032745)) (lf 918833285130780679)) (node (node (lf 88255274378863047984037892) (lf 8634031088580233429044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532535097922191368) (lf 6494001586253917896712) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 958517) (lf 7969903271426765963326) (lf 958517) (lf 958517)) (lf 810733701544968220)) (node (node (lf 128654404575394) (lf 1053942375477100598) (lf 128654404575394) (lf 128654404575394)) (node (lf 48933972254741) (lf 8559955859918876213260) (lf 48933972254741) (lf 48933972254741)) (lf 3178801) (lf 774711500924616744)))) (node (node (node (node (lf 1335443) (lf 7822239234749645635624) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 8855355991966666555450) (lf 130304007577771) (lf 130304007577771)) (node (lf 122610110881991) (lf 7453250294686092181516) (lf 122610110881991) (lf 122610110881991)) (lf 3473729)) (node (node (lf 1220755) (lf 810742496966901804) (lf 1220755) (lf 1220755)) (node (lf 4362526761) (lf 8265105231896812109908) (lf 4362526761) (lf 4362526761)) (node (lf 53332287299617) (lf 8781397859094644441110) (lf 53332287299617) (lf 53332287299617)) (lf 3375481)) (node (node (lf 990879889489084556) (lf 9150638997438796218412) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 5682263782215928414216) (lf 4765294659) (lf 4765294659)) (node (lf 130857655943338) (lf 7969930278730879074340) (lf 130857655943338) (lf 130857655943338)) (lf 116554944118795)) (node (node (lf 11342766243) (lf 1116991671688265780) (lf 11342766243) (lf 11342766243)) (node (lf 1495239061920104460) (lf 8560081958509419560968) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7986864223) (lf 8191327260602071187536) (lf 7986864223) (lf 7986864223)) (lf 8633913981795782049820))) (node (node (node (lf 13221601413) (lf 7527136365566029725736) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 8855355995265201438784) (lf 4228243495) (lf 4228243495)) (node (lf 8120901719) (lf 7969669061156398088212) (lf 8120901719) (lf 8120901719)) (lf 3375445)) (node (node (lf 954848892909928580) (lf 9150404810258172526636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11511308769138041061416) (lf 8855491114249139077204) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1013430876934635680) (lf 8560226081394077073430) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3383707)) (node (node (lf 53330676293661) (lf 7896044232040197341236) (lf 53330676293661) (lf 53330676293661)) (node (lf 112163408068740) (lf 7674521149379438624776) (lf 112163408068740) (lf 112163408068740)) (node (lf 62129454063665) (lf 8560199068592405823526) (lf 62129454063665) (lf 62129454063665)) (lf 7527028272577902870556)) (node (node (lf 7046832169) (lf 8265006136212335362102) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 8191246156226359771144) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3260685) (lf 954848888949997596))) (node (node (node (lf 11275411588) (lf 9150503887250951602216) (lf 11275411588) (lf 11275411588)) (node (lf 131954281685164) (lf 1053947873035239488) (lf 131954281685164) (lf 131954281685164)) (node (lf 136904298930389) (lf 6125057704176870785044) (lf 136904298930389) (lf 136904298930389)) (lf 3375457)) (node (node (lf 188425) (lf 9150449846254446313516) (lf 188425) (lf 188425)) (node (lf 4362575925) (lf 1117015860944044122) (lf 4362575925) (lf 4362575925)) (node (lf 130857454583974) (lf 7674728328156437577760) (lf 130857454583974) (lf 130857454583974)) (lf 864785690750451723)) (node (node (lf 1368227) (lf 7822338320538517733428) (lf 1368227) (lf 1368227)) (node (lf 7047012361) (lf 8560009900915381501960) (lf 7047012361) (lf 7047012361)) (node (lf 1085498367919390896) (lf 7674728336952530599984) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 774704904525938716)) (node (node (lf 1044931881915957384) (lf 954863183272247350) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7584096337) (lf 5903624713299868942348) (lf 7584096337) (lf 7584096337)) (lf 3195173) (lf 1053928081826021404))) (node (node (node (lf 112161729912964) (lf 1080956277062582312) (lf 112161729912964) (lf 112161729912964)) (node (lf 3557072917) (lf 963882476483821644) (lf 3557072917) (lf 3557072917)) (node (lf 14832804045) (lf 8191075027137100775446) (lf 14832804045) (lf 14832804045)) (lf 3506539)) (node (node (lf 18143888236557) (lf 8265105209906579554348) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325111) (lf 9150666053121420951658) (lf 12819325111) (lf 12819325111)) (node (lf 136905372803241) (lf 7010528450110397169700) (lf 136905372803241) (lf 136905372803241)) (lf 98962757812235)) (node (node (lf 99517413531813) (lf 8265105214304626065460) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979623499) (lf 7453232278088559411208) (lf 58829979623499) (lf 58829979623499)) (node (lf 974935) (lf 8191327250706466537534) (lf 974935) (lf 974935)) (lf 6863008536317934354460)) (node (node (lf 1417261) (lf 8634085132875273601078) (lf 1417261) (lf 1417261)) (node (lf 12544308434414017740820) (lf 7674521151578461880332) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3391797) (lf 9150359772062875484200)))) (node (node (node (node (lf 1089541) (lf 819747497869492264) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 8855392020763685584954) (lf 130304007577741) (lf 130304007577741)) (node (lf 122060287959190) (lf 7453277316283856453644) (lf 122060287959190) (lf 122060287959190)) (lf 3293511)) (node (node (lf 5704425491) (lf 8855247897879028072492) (lf 5704425491) (lf 5704425491)) (node (lf 8120623145) (lf 1008922871206723668) (lf 8120623145) (lf 8120623145)) (node (lf 1585320401054597152) (lf 7231979443291280621590) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3473785)) (node (node (lf 1319063) (lf 7527091336166825705524) (lf 1319063) (lf 1319063)) (node (lf 13624713411) (lf 7969660047360073564168) (lf 13624713411) (lf 13624713411)) (node (lf 16175177933) (lf 7969786164642314584102) (lf 16175177933) (lf 16175177933)) (lf 123152013983755)) (node (node (lf 26940786663461) (lf 7084387493895012302902) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 7969849198544423469064) (lf 130306155323595) (lf 130306155323595)) (lf 210014640521278) (lf 7822284264148849655836))) (node (node (node (lf 73735) (lf 8265006128515753967656) (lf 73735) (lf 73735)) (node (lf 35737416605737) (lf 8265096213702441074752) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769429) (lf 7305604288900155785236) (lf 66526963769429) (lf 66526963769429)) (lf 3490133)) (node (node (lf 954862087519248516) (lf 8264979109117012951084) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414164371881812010) (lf 117654455795798) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 57731139018789) (lf 7231844337501482516506) (lf 57731139018789) (lf 57731139018789)) (lf 3506559)) (node (node (lf 12953329821) (lf 8633913994989921583156) (lf 12953329821) (lf 12953329821)) (node (lf 12027664488512300269574) (lf 8781325793804024987656) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1657386792259289136) (lf 8781587019075087368230) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 756690506016423964)) (node (node (lf 128104447402149) (lf 9150449851752004452406) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449747535) (lf 8560199052099731406856) (lf 7449747535) (lf 7449747535)) (lf 3293455) (lf 8855392004271011168284))) (node (node (node (lf 614411) (lf 954855486690852904) (lf 614411) (lf 614411)) (node (lf 1532085) (lf 9150593972437638709312) (lf 1532085) (lf 1532085)) (node (lf 136354476007638) (lf 8560172037099036901396) (lf 136354476007638) (lf 136354476007638)) (lf 3490145)) (node (node (lf 172041) (lf 8265060173910305767468) (lf 172041) (lf 172041)) (node (lf 4094074909) (lf 1080992560946430042) (lf 4094074909) (lf 4094074909)) (node (lf 7584161893) (lf 7969930276531855818784) (lf 7584161893) (lf 7584161893)) (lf 1008900880973791243)) (node (node (lf 55528357404707) (lf 918833286741590068) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047159877) (lf 7231862342004387381256) (lf 7047159877) (lf 7047159877)) (node (lf 958547) (lf 8781650074967428808752) (lf 958547) (lf 958547)) (lf 6715425576528734748700)) (node (node (lf 58827831877675) (lf 963870381855916086) (lf 58827831877675) (lf 58827831877675)) (node (lf 15034097868) (lf 6493920523659648335884) (lf 15034097868) (lf 15034097868)) (lf 3260711) (lf 9150638988642703196188))) (node (node (node (lf 385035) (lf 8855446054063609479208) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 1008918473160212556) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 6272631657866327261206) (lf 1826911) (lf 1826911)) (lf 3375473)) (node (node (lf 10478020867438799962132) (lf 94564711612460) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 35738356260897) (lf 5682227753418909384712) (lf 35738356260897) (lf 35738356260897)) (node (lf 61030076604459) (lf 8560054952304818077732) (lf 61030076604459) (lf 61030076604459)) (lf 1116991671687872523)) (node (node (lf 6641602578041397330052) (lf 9150548929844295155764) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 129206375243971) (lf 8560036922513145774088) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147497) (lf 7969885260326791331908) (lf 8121147497) (lf 8121147497)) (lf 819740900128636956)) (node (node (lf 33538124898341) (lf 1080963973644058678) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311307415701) (lf 7305604284502109274124) (lf 119311307415701) (lf 119311307415701)) (lf 3408183) (lf 7527082322370501181480))))) (node (node (node (node (node (lf 155659) (lf 810740298614734888) (lf 155659) (lf 155659)) (node (lf 11068316686594672508964) (lf 7527136375461634375738) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 120960574849172) (lf 7453205258689818394636) (lf 120960574849172) (lf 120960574849172)) (lf 3522875)) (node (node (lf 5435957257) (lf 9150666016837537234984) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503480342) (lf 1008918473428697164) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6376087639) (lf 8560027923010472411158) (lf 6376087639) (lf 6376087639)) (lf 3506545)) (node (node (lf 88521223397517) (lf 8634085127377715462188) (lf 88521223397517) (lf 88521223397517)) (node (lf 11806208975238779502624) (lf 6493884492663606050824) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 131407546245323) (lf 8560081973902582349860) (lf 131407546245323) (lf 131407546245323)) (lf 105559827677195)) (node (node (lf 810742502202318980) (lf 1116991671688183860) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15705137346) (lf 7674611221371986198536) (lf 15705137346) (lf 15705137346)) (node (lf 2040024) (lf 8191327254005001420868) (lf 2040024) (lf 2040024)) (lf 9150404801462079504412))) (node (node (node (lf 4630814725) (lf 7527109343968265453608) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 9150639005135377612858) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348821) (lf 8781559983183671934988) (lf 53332287348821) (lf 53332287348821)) (lf 3195211)) (node (node (lf 117108525670547) (lf 7822239236948668891180) (lf 117108525670547) (lf 117108525670547)) (node (lf 434217) (lf 1008922871475208276) (lf 434217) (lf 434217)) (node (lf 123709890961569) (lf 7305793441184017317910) (lf 123709890961569) (lf 123709890961569)) (lf 3391869)) (node (node (lf 1826971) (lf 819754094939258932) (lf 1826971) (lf 1826971)) (node (lf 6778626117) (lf 6124994647185017716744) (lf 6778626117) (lf 6778626117)) (node (lf 7584211051) (lf 8191210143922015158310) (lf 7584211051) (lf 7584211051)) (lf 1080992560946429963)) (node (node (lf 2751782921) (lf 8264979114614571089974) (lf 2751782921) (lf 2751782921)) (node (lf 114912724033677) (lf 7674728314962298044424) (lf 114912724033677) (lf 114912724033677)) (lf 3318163) (lf 8633941003393546321948))) (node (node (node (lf 73733) (lf 7822338313941447966760) (lf 73733) (lf 73733)) (node (lf 91882494649641645491159056) (lf 963875879414054976) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8120967257) (lf 7010483405318030360596) (lf 8120967257) (lf 8120967257)) (lf 3359067)) (node (node (lf 118209782145171) (lf 7527136367765052981292) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 9150593984532266614870) (lf 105015911211163) (lf 105015911211163)) (node (lf 16040927431) (lf 8560027928508030550048) (lf 16040927431) (lf 16040927431)) (lf 918820090991050763)) (node (node (lf 2617548835) (lf 7896071253637961613364) (lf 2617548835) (lf 2617548835)) (node (lf 7047012421) (lf 6493974564656153624584) (lf 7047012421) (lf 7047012421)) (node (lf 132507191877809) (lf 8560081977201117233194) (lf 132507191877809) (lf 132507191877809)) (lf 6715389547731715719196)) (node (node (lf 128104984289445) (lf 918834386253217846) (lf 128104984289445) (lf 128104984289445)) (node (lf 1712209) (lf 8191327221019652587528) (lf 1712209) (lf 1712209)) (lf 3277083) (lf 1053928081825939484))) (node (node (node (lf 81000834017446539126980612) (lf 8265105207707556298792) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499283) (lf 9150639008433912496192) (lf 1499283) (lf 1499283)) (node (lf 1558297154224275530) (lf 6051252714582900473878) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457381)) (node (node (lf 1269787) (lf 954857685043019820) (lf 1269787) (lf 1269787)) (node (lf 4362592315) (lf 1117015860944076896) (lf 4362592315) (lf 4362592315)) (node (lf 8121098345) (lf 6494001601647080685604) (lf 8121098345) (lf 8121098345)) (lf 837768490630152199)) (node (node (lf 55528894341157) (lf 954862083089530932) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094281) (lf 8560027915313891016712) (lf 7047094281) (lf 7047094281)) (node (lf 991349) (lf 7969885257028256448574) (lf 991349) (lf 991349)) (lf 7896017197248293535772)) (node (node (lf 129205167038635) (lf 9150548930943806783542) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107619411) (lf 7674512144379207122956) (lf 6107619411) (lf 6107619411)) (lf 3457325) (lf 7527046293573482151976)))) (node (node (node (node (lf 1204357) (lf 6863008542915004121128) (lf 1204357) (lf 1204357)) (node (lf 11068316686594672459788) (lf 8633941019886220738618) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 103367511432038939215151174) (lf 7969732107153134878732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309887)) (node (node (lf 1812127763) (lf 7527082324569524437036) (lf 1812127763) (lf 1812127763)) (node (lf 3691421737) (lf 9150639015030982262860) (lf 3691421737) (lf 3691421737)) (node (lf 53332690018385) (lf 7453232285785140805654) (lf 53332690018385) (lf 53332690018385)) (lf 3424627)) (node (node (lf 121506572181645) (lf 1080958476085919788) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953567392) (lf 7674476113383164837896) (lf 12953567392) (lf 12953567392)) (node (lf 130857723322570) (lf 7969876235535350530084) (lf 130857723322570) (lf 130857723322570)) (lf 112156897542155)) (node (node (lf 10846928731713944436742) (lf 9150593965840568942644) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 42336231399437) (lf 7305703361494888349704) (lf 42336231399437) (lf 42336231399437)) (node (lf 25502318652) (lf 8560226107782356140102) (lf 25502318652) (lf 25502318652)) (lf 837755298638151708))) (node (node (node (lf 13221568645) (lf 8633913988392851816488) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 918839883140268096) (lf 4228259887) (lf 4228259887)) (node (lf 6510288983) (lf 7010438369321756573716) (lf 6510288983) (lf 6510288983)) (lf 3440973)) (node (node (lf 117110136348821) (lf 819749696892747820) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705065) (lf 1053958868151599188) (lf 8120705065) (lf 8120705065)) (node (lf 1013431976714764448) (lf 7674737329858134196246) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3506557)) (node (node (lf 1318945) (lf 7084387492795500675124) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 7231799291609604079624) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175194347) (lf 7969876236634862157862) (lf 16175194347) (lf 16175194347)) (lf 6715371533333206204444)) (node (node (lf 2751766537) (lf 7527136373262611120182) (lf 2751766537) (lf 2751766537)) (node (lf 8117504253868195217548) (lf 8781532959386884407304) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3383707) (lf 8633995046589074866204))) (node (node (node (lf 11275411588) (lf 918826689671823400) (lf 11275411588) (lf 11275411588)) (node (lf 132504104607913) (lf 8855401031261475225664) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709622509781) (lf 7969714097152671875092) (lf 123709622509781) (lf 123709622509781)) (lf 3490139)) (node (node (lf 188437) (lf 864785693166534700) (lf 188437) (lf 188437)) (node (lf 4094124085) (lf 9150666042126304673878) (lf 4094124085) (lf 4094124085)) (node (lf 15973810374) (lf 7674701306558673305632) (lf 15973810374) (lf 15973810374)) (lf 837761893560287243)) (node (node (lf 11476967587) (lf 8633941016587685855284) (lf 11476967587) (lf 11476967587)) (node (lf 5436399625) (lf 7674566185375712411656) (lf 5436399625) (lf 5436399625)) (node (lf 132506789224625) (lf 7674737340853250474026) (lf 132506789224625) (lf 132506789224625)) (lf 7822194192156302082076)) (node (node (lf 1044931881915957412) (lf 7896161326730020814902) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6510223437) (lf 8781695088973470040072) (lf 6510223437) (lf 6510223437)) (lf 3490077) (lf 8634085118581622439964))) (node (node (node (lf 112711552966797) (lf 1008898681950912552) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 954875277900152908) (lf 1482805) (lf 1482805)) (node (lf 15101305045) (lf 7231844335302459260950) (lf 15101305045) (lf 15101305045)) (lf 3391851)) (node (node (lf 102265051635858) (lf 8855392013067104190508) (lf 102265051635858) (lf 102265051635858)) (node (lf 106115691405495) (lf 1080992560946430052) (lf 106115691405495) (lf 106115691405495)) (node (lf 16712081641) (lf 7969741127546529169444) (lf 16712081641) (lf 16712081641)) (lf 918833285130780683)) (node (node (lf 95119098552483) (lf 8855392017465150701620) (lf 95119098552483) (lf 95119098552483)) (node (lf 12101532535098593296392) (lf 7010510420318724866056) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 991351) (lf 7969930293024530235454) (lf 991351) (lf 991351)) (lf 8633886960198017777692)) (node (node (lf 128655344107691) (lf 1080963973643976758) (lf 128655344107691) (lf 128655344107691)) (node (lf 12544308436063486623812) (lf 8781316788803793485836) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3211569) (lf 8264916056523206393896)))) (node (node (node (node (lf 1597587) (lf 7896026211044618059816) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 9150503897146556252218) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441649815) (lf 7969759128750899150860) (lf 119311441649815) (lf 119311441649815)) (lf 3522881)) (node (node (lf 1237139) (lf 8264952087519248678956) (lf 1237139) (lf 1237139)) (node (lf 532535) (lf 8634040113371674230868) (lf 532535) (lf 532535)) (node (lf 1585320401457315920) (lf 8560054944608236683286) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408249)) (node (node (lf 990878240020267148) (lf 9150666019036560490540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 5903624711100845686792) (lf 5033730115) (lf 5033730115)) (node (lf 16175177963) (lf 8560262117887677497380) (lf 16175177963) (lf 16175177963)) (lf 1053958868151468043)) (node (node (lf 12282306727) (lf 8855491096656953032756) (lf 12282306727) (lf 12282306727)) (node (lf 1495237412451287052) (lf 7231979435594699227144) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7449862207) (lf 8560262142076933308496) (lf 7449862207) (lf 7449862207)) (lf 8855274910680699322396))) (node (node (node (lf 11074183301) (lf 7822284270745919422504) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 9150503900445091135552) (lf 7449468967) (lf 7449468967)) (node (lf 729175) (lf 8559964871516177481748) (lf 729175) (lf 729175)) (lf 3391829)) (node (node (lf 954862087519248530) (lf 7084387488397454164012) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1531963) (lf 9150639019429028773972) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 8560262110191096102934) (lf 7181475939) (lf 7181475939)) (lf 3408255)) (node (node (lf 6509830161) (lf 837768492777685044) (lf 6509830161) (lf 6509830161)) (node (lf 116561454579844) (lf 7969669054559328321544) (lf 116561454579844) (lf 116561454579844)) (node (lf 1657386792662138960) (lf 7969930279830390702118) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 7822176177757792567324)) (node (node (lf 7046766601) (lf 864791190724673590) (lf 7046766601) (lf 7046766601)) (node (lf 8707854109071898083468) (lf 8560181037701221892104) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3162383) (lf 8265096193911231774748))) (node (node (node (lf 106507) (lf 7896161319033439420456) (lf 106507) (lf 106507)) (node (lf 131954281685160) (lf 1080969471202115648) (lf 131954281685160) (lf 131954281685160)) (node (lf 1117015867454570708) (lf 6272631656766815633428) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3408225)) (node (node (lf 729111) (lf 7822338316140471222316) (lf 729111) (lf 729111)) (node (lf 4362575917) (lf 128649974808666) (lf 4362575917) (lf 4362575917)) (node (lf 15973531814) (lf 7969876233336327274528) (lf 15973531814) (lf 15973531814)) (lf 918828887084204043)) (node (node (lf 1400995) (lf 7896125296833490157620) (lf 1400995) (lf 1400995)) (node (lf 5973352517) (lf 6125057697579801018376) (lf 5973352517) (lf 5973352517)) (node (lf 1085498367650955440) (lf 7969876242132420296752) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 8633850931400998748188)) (node (node (lf 1044931881915941000) (lf 8634031089679745056822) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7583965201) (lf 6051198665889813790732) (lf 7583965201) (lf 7583965201)) (lf 3162407) (lf 1080949679992897564))) (node (node (node (lf 112161730035853) (lf 1116985074618417192) (lf 112161730035853) (lf 112161730035853)) (node (lf 11363716799950764670996) (lf 8265105227498765598796) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14832803997) (lf 8560009908611962896406) (lf 14832803997) (lf 14832803997)) (lf 3539307)) (node (node (lf 15944730714125) (lf 8855401020266358947884) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935583414) (lf 999910175803162698) (lf 105565935583414) (lf 105565935583414)) (node (lf 136355549880488) (lf 7453250307880231714852) (lf 136355549880488) (lf 136355549880488)) (lf 1053941275965161479)) (node (node (lf 95119098552453) (lf 963869283015376948) (lf 95119098552453) (lf 95119098552453)) (node (lf 58829979607107) (lf 7674593206973476683784) (lf 58829979607107) (lf 58829979607107)) (node (lf 974903) (lf 8560262132181328658494) (lf 974903) (lf 974903)) (lf 7084369465202851627036)) (node (node (lf 26941055131685) (lf 8855446061760190873654) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486509076) (lf 8559964867118130970636) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3424565) (lf 6715425583125804515368)))) (node (node (node (node (lf 872488965) (lf 8633895973994342301736) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 9150539925943575281722) (lf 130303739076749) (lf 130303739076749)) (node (lf 118761685827734) (lf 7969786150348663422988) (lf 118761685827734) (lf 118761685827734)) (lf 3408201)) (node (node (lf 3557007381) (lf 9150395803058917769260) (lf 3557007381) (lf 3557007381)) (node (lf 991287) (lf 116554944168020) (lf 991287) (lf 991287)) (node (lf 123710025212065) (lf 7453340372176197894166) (lf 123710025212065) (lf 123710025212065)) (lf 3506553)) (node (node (lf 1564833) (lf 7822239241346715402292) (lf 1564833) (lf 1564833)) (node (lf 13624729795) (lf 8191020976244990836744) (lf 13624729795) (lf 13624729795)) (node (lf 16175177901) (lf 8560081975002093977638) (lf 16175177901) (lf 16175177901)) (lf 1053965465221333003)) (node (node (lf 2751782949) (lf 7527109351664846848054) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 8191210127429340741640) (lf 114912724082829) (lf 114912724082829)) (lf 210014103650366) (lf 7896071240443822080028))) (node (node (node (lf 188423) (lf 864783494143279144) (lf 188423) (lf 188423)) (node (lf 62125695672361) (lf 954868680830386240) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510288981) (lf 8559982885914686996500) (lf 6510288981) (lf 6510288981)) (lf 3359063)) (node (node (lf 1237015) (lf 837764095402262572) (lf 1237015) (lf 1237015)) (node (lf 1414164371881811994) (lf 1053959967663145046) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 13134604255219359170628) (lf 7305631313796454940698) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 774704900767711239)) (node (node (lf 15100813469) (lf 8855274923874838855732) (lf 15100813469) (lf 15100813469)) (node (lf 14430036163) (lf 5903651732698609958920) (lf 14430036163) (lf 14430036163)) (node (lf 132507192107241) (lf 8560262118987189125158) (lf 132507192107241) (lf 132507192107241)) (lf 8633832917002489233436)) (node (node (lf 97318121824393) (lf 7822338321638029361206) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302214727) (lf 7969930263337716285448) (lf 5302214727) (lf 5302214727)) (lf 3326223) (lf 9150539909450900865052))) (node (node (node (lf 1155085) (lf 8634031081983163662376) (lf 1155085) (lf 1155085)) (node (lf 1482915) (lf 1053947873035321408) (lf 1482915) (lf 1482915)) (node (lf 136354476007636) (lf 8191291198819703324692) (lf 136354476007636) (lf 136354476007636)) (lf 3514795)) (node (node (lf 729109) (lf 918828888695078956) (lf 729109) (lf 729109)) (node (lf 4094009373) (lf 1117021358502264922) (lf 4094009373) (lf 4094009373)) (node (lf 62129454227497) (lf 8191327234213792120864) (lf 62129454227497) (lf 62129454227497)) (lf 94564711235595)) (node (node (lf 29140078370853) (lf 8633995059783214399540) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973254153) (lf 7305649318299359805448) (lf 5973254153) (lf 5973254153)) (node (lf 974947) (lf 7305793463174249873470) (lf 974947) (lf 974947)) (lf 6862999529118679597084)) (node (node (lf 90067113590792198824411146) (lf 8265105215404137693238) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16107839692) (lf 7010429357724455305228) (lf 16107839692) (lf 16107839692)) (lf 3309863) (lf 6641602578033813061672))) (node (node (node (lf 9961593105863934033926) (lf 9150593959243499175976) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 4228309031) (lf 112156897656908) (lf 4228309031) (lf 4228309031)) (node (lf 53332690034775) (lf 7010501420816051503126) (lf 53332690034775) (lf 53332690034775)) (lf 3408241)) (node (node (lf 10478020867438799962124) (lf 1053936877918961708) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362592289) (lf 5903588682303826657288) (lf 4362592289) (lf 4362592289)) (node (lf 1630363545429098570) (lf 7010555471708161441828) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1116992771199516679)) (node (node (lf 810742502202319010) (lf 1008905279020679220) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13691871426) (lf 8781397851398063046664) (lf 13691871426) (lf 13691871426)) (node (lf 8121032793) (lf 8560181070686570725444) (lf 8121032793) (lf 8121032793)) (lf 8264961085922410414108)) (node (node (lf 24741897609229) (lf 1116992771199893558) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 7453178237092054122508) (lf 121510330671253) (lf 121510330671253)) (lf 3277113) (lf 7822230227550390878248))))))
set_option maxRecDepth 524288 in
private def p27289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17402b8c9e9d1f017402d8e889d1b02bc13d4e8b8d3219c2691c2490619327e1e98394991f327c64782831a453a2625b85049d0f146c2c9446d87ca11b2742c03500e5176e1c18387063a36fa2dec5bd0bb60bb2741c47302313a060148072993f323c64f4e7f8a420ed273ece6504a539ee0bf825f0301367601c8d9c9cf338a40858031043a01cc7358e669cef11dc2c94e758c96119a739c5190a2539c62a282529cdf15342c94e6d87ba0f7c2a68db89cd711d42c94e698436144a733c0950169399628e85929cc7003c0264e618b5e0af2710c31b0681375e28b85128bff17fc2ee4dcf8a92164a6e6c41506810cce18d83329b97006419a4d9d87fa0cda35ac51b0445185e30b858e8d6319142b246af86360cda1d5c51b0449087e019821f075601d2356c21f0b251aa671985988d47197424b469b8c661a2a031c05700c5019e02b80668b4701042d14691845e3882347c4d91b9d1a1623b8dd68cf700dc6e6467986ca372a261c5690985062e020818a81d70164075433d80860cf20c7c041031d064e0208192831b01040c640c5807e03121bcc05d06f1019602b80648ce70f4c1c942778ada09da1f9c56b07e50fde2b583f687eb15ac1fa43f18ad60fc21bdc05d06f50fbe2b583ee8ccb0b5c6ce44c58ad2131225fc569097d13062b484c08cbf1a6c34746438d36190a310c69b0c4118b634d86648c331aa431646178c32185a303c6190c0d17ee30c85fa8bd718642f545d18c32174232ec65f0cb9193e32f864e8c8b197c322463d8cbe18f2319c65f0c65189632f86248b9f197c2e7466d8d0a19ca318c6850c61188e34286228ccf1a1433345a58d6a1692329c6b50cd91846308867a85c3194c17045ff8cf217fa2e9c6790ba5175635185d48b1f1ac42c7468b8d5e163a304c6ad0b1d159634885648b4b1a2c2b242e18c120b82006c5a50019381623b8e049c570c7c1a04e1d8a32164a2f3c6850bcd1a4e2908222857709fc15d45e19c561782307c02d0099182e29083ac8bb7194c30742bb846a010415d8e1d0bb61a4c3054c8f84fe0a046474e5f890623ca314c6110c51397617388a09cb7005c0078336838b00b40e24e59805e013272bc5771b6511962328db28b630a7450940678b62019a72ac77505d21e22729c4a3083d186e30d86278d46189a728c03300f1393e27d8db28b7f07cc00c838680ff16fc03f45d7806a01c22d1c5a300fd091e2eb82468d1b1aa434685649c9b0b9c40742bb85760bb2710c301048d183633c860c8b43003403f8e210b4116c62d8807e8b7316e403f4e4b87ce11fc23441df80b6077a301c6a90c05078610c81e09c9302843b74e47825e0c3a722c52509ad16b62d6863c9c871adc324c6a90c911a6634d86988b7b16f403f46378d5218da119c4f10ab1052e119814a9c8315d4241859c9c7f38a4189460185d60afa2d7c5af0c011ace35a86b31c25064602081909c7b1a4c2ed45c1807e01fc2e080c49c771ad43004e39852222c26d9c5650b1e36cc3454e379c66167271ac5671c2638ce2c78db30d6538c650886609c3f159470f86609c5b371426046ab8d56163a0f0c03300e1052e02d8041029638b40f085d90d461782350c143062516de1938dc68b6316dc35085b09c5f00a403845bb8b7601fa716c14b0319168e2dd85a30bb606326ddc02b009916ce0168dba809f00b4027406380c609142d98e2b8d4617ba02ac02b00a917062e086930b7538a608586828b8f19e42e34e27823e0c4a712c2231c47054c0f94e218d4616e22e1c5c30cf2177270fc6b50d15177e014804c8b4f169c2ef466f8d6e061e354866e82ff05fc00881869c3b052c0c545ed848a01fc2f686a10b6d1a0e0188070829b05340cc45ab8b561a0a70dc02f009d38662b7859b1b47368c2c04de1888e0f542738de09c2f11442c345ad8b5a1a7a707c24f1c1d3856099849881fb03a407e4e138ade1672708c5810ace16a434b45f58d5217d2707c12f062516be2d786a58d4a163a6fdc3d50d4f382424b449b8b1e126c6fd86a69c1b04e4705c4991c13195c2d4c5a90d4e163a703c151003538162288e009c0715dc2ce4e01815e100a6ffc4971bfb18dc6fdc6a90cad1a3e34785648b9b173431cc69b0c7137e601b81809bef13bc2c24df58c6a191e35a86469be7191c35a86948b0713bc2c14df1828612d26f7c4691bdb1594325869b0d1d37ae31a863f8d6a18fa6f4c2cb04d207b22fbc69b0bed379e2bc84331bcb030c2084de38b3214dc33ec6b30d6a19f26f0c5811bbf125c34c869b0cb137762b5842907c60fba6edc00f002e0cca6ecc14f03d9375e23781451bab047c1864dd3863e0dfa6e8c31f070d373e6e78bbf069a2eca6e7cdcb17860d445d84dcd816600540c145d78bae1a842f64dcb86c60d2c5db4dc98cf2170a6e3c569098a37162c786650d361aaa6e1c47107653706240849a9b7f11c41db4dbd8a42164a0e2c1c5009d36ee0e4804e9b7312a42c94db788f2164a6dac58f0c8e36ce35a86a48a1314240f74db182a607aa6d7c6970cc71aa43314dad840e36ae2c785e70d0a1ab26d4c5211b4f11c42c94da586ea11b26d1c69514231ad435947a98f520b3416c87968f531ea41698a109b43090429e4d9f88fe0f9c2334a49886a111c5244d9d8482081a2c0c5670b012a261e883d51511) (ReplayFast.packedGroup 6 0x15c02d868904160b7c36182d70dd6146437786f50412164402e83970c5e18cc34c862d0d0e12fc29e855f078e0f4c37885e502861bf425a84250b011a2628c86ef0dea17ac3448fc30dfa136c1e8853c9f8708242f2c4f30b09082636682090df2146c28c8fc30da61bd437785e502c2137c3168327098908267e286770bd608227e4c4d90b0908267e286710c5a1b3410486d30a421bd437784b709be3f1e19384be84131b3402b805b04113f1674786f49f87015c02d851b0da6082637a816104113f0677f85109f7f06e40a6418b828e067c0c54eef9dde0b34169879c9f7b0cac7824fbb85ba0b7c44f4fb988de100a7dbc0df16253e361a78d7e8d1f3e2434746799f122f0c33c8bc89f133e347c44fb589d6139c4414fb3828e08d40c54fb1920a0cac4744faf829e06026d1c56f1b4616627d6c43d1c213eae18b838b06f1054e0a981ec9f5314641be850e9f4f11cc5874fa583ce088a7d1cb1d01aa30d27d0c42d08663e7e21c8aac9f3b0b546d94f9b88f204625e0c34317813e661f283ee8b47051c2d14e099c1212727cbc4a50b2535fe6bf835b06c2363a6bfcd7b06ce35fa7cac45f169f11d42034b4d96962d3c1a18b4c9f270d0c59a4d15869a34527c8cf010a6d32fe65f836a86a30d441ae8ba29b2336446be83691afd36461af83611b213e3e1a4835506a636227c6c353069e0d546cb4f8b8baa17ba5dccbb7068a2eb2587c51f0b25168e0ce85a2871f2ee41c78b0e9f133e241b283671b213e266c683691b1d34561a38ba6997f189434f4c05980a06840d68d370a9e3472602ccef1a2a06942a78d0497fb2ff465f80f718092ff607d80f317f92cfe2b78598962f148403783b6962b2bf458b8af901ea2c5257ecafd15fe03dc59f4afd81f603cc57e4f8782ce13127c2cdfd07ed3e0e2ba8e36994f0d3c6534f8181460fda7bfc19d03422e4a591c0d716453df60688b1298572c8c0678b168b87038406e80d5185503160c985c301893dee28e83dc9de73bcc32a46a38b3a1a8c35e4f79966a03445a74f779eaa3ac2776c3e31dda37ac6f34eed81463bb27bac1cb00a5168e11685a29ee7098c0f9418d828e08dc0c64f7188ee10021d0c3a1063a0dfa0aac15503313dbe04780c48c230254008825f016514b6308852c9edb0ab4151880c9ed70ac44dd4f69827e3d727b3c6090cda13fa7b2c66d0c993d8e1b984fe8f733d8c04f80a30f713d8e3b680a112d53d861948f5f896e12fa7aec47309613d6e19384e1097d3bee2408efb0ac615847acc4ff0cde166277dc4811df63d227abc56f0b013d5621d84dd1ea70ca476443eb8ac60fac2614f4b85be3d2a7a8c5911e9f0454089803100e93d3631986689e970184304863107313b7e29384b71dbe13fa7a4c48108cd3d1e07080e509393d16290806f04493d0e316868099d305d41104ca5850233a264acca504fe32527a0c0a11e393cfe2b58f3d85d6398279dc4f103313ce60b084c49a4f026c1f84bf587a214da5f8cd2717ea0e2c5f84d27871a0e3c6554ca399460a0c6934f3787a61a9a79ac0d5174d3b3e7678f209e67114c2c34f31865612fa797c32b1e5b1594795c63d07dd3ca631e85649e4f11e41d94f258136045a67fc46f089e100a080c58f0ba2040260dc1ff03ee306a604cc0903f633fa791c4b709813c8621f8f1f87ca0fc278ec3e3085a0fc278dc579018610b405084111bd60fc278cc6090b5614da78bc66d0a013c5674f85009e1738cc2cd4e6185a23982600c6090b5614ea5fccc0117f132ee2708e1098033c2c62380f718012fe65fc8cba9e27120423445ad8b5a0fc2788c65f0d713c3e1f28f0d9d521aaa61ccecf07dd2fe661c80fb17f13c2e07980f517bd3c2642e8327108d39860ee8e608c37367c218847f077f192432b849886330efc18c833d0c360dea6c3c2350b7533666c3848f092a33626c3cd870926335a68fc211029e07aa5cacf09172a069c68f4f09836a068c0d98b7c8d671acc34a4f0788e6113c7004f05896e130a781c5391e0316ac34e4e439c8611a277fc5150a320dfa77ec03701712cf66e88dd31667146428845e1967a13f459941df845609142f081de9df7193c35e864d0cda149c27f8ef98abe166277bc21d00e93bd623c806f023113a677a84e9101a137c4ca44e989d2136c4034ef59336202c27189929de728442cc4ef187aa378a723c2e31c8d3bbe3c682d9141132461408c909ddb0f8c21383f09dd7126432e86bc9dd318e435c4ee788de164a05ec46f080102de05e800f016d3b96293859a9dc719b475b4ee18a2e164a76fc4bf1dbb18b43384edb8ad63b6676783f6867300e419a43318662004c19c4ed784820f5476ac4dd1da71824768c5ab0a793b3e31e868a9d9b18c41ca4ecb8902126275cc56f1d713b2631b8663097e158c1f74e9b80ae016c74d4ec78a4a1662762c6190cad140e35286530a053b0e12785529d8336ac1064ebf8c123af633685049d77194c2f14eb989c2160275bc5270a053ad631c86049d67050c1874eb18cae125a757c48108d53ab61f28eab8c963aa631c83f09d4f093c1894ea58ba2163a751c323097d3a8605684069d3f194c3524e9d887a0fc41f7809b064604641db812f078e127274dc24104153a662f5820c9d2f141c2c94e95849a0c4a2e5ce3b0b953a4e0f385109d23)) (q (ReplayFast.packedGroup 6 0x296a62cc56d0dc51e4616782dd0f21309e14989f2984b2bac14989f4984710942c44c1d826a382260dc2a51565305616782dd0f29302e2d48c098d2e3d5a603c77105a624fa5ffcedd09812e1e31683291e092e1615488408f4f0b7416a87a6962f1a5c2c046d98db224bc16987608f3b2c5c16e82d50f392c5e3b282d912891c9e4b5896d0ad21b8a391c4dd1ec11c861ea853c8e3b1dbc16c894e8e370f54769471794c61c4614989b68e1f093418647078526275a37dc23500cd1b9616782dd0f191b8e25b8ebe8dc30b3c16e82d50f1104062b582dd014a040236fca6707db0a4c4dc4081884a0204247849519b20fb462840818102360c2488cd48dbb24ec169876c8db710f4213897c8db30b64166875e8daf0abc40446c992a61b2427187fa8dab24f4169876e8d973a7c75b46c992a6253c4a68f57096e3a2c282408187da317c2488c4c80c7020403146c398363022020c0411b0d1a6e1e38f8c81fb0b4c07e46918a363e92344c3551a2919de7c78d908c5f149c77d462b85623db22f4c3e31e35178e0448690858f0ee47d5420988f22c5a07fc2e91c05016e01d833480af353c6a68349170d00a6014851701fe1c8c104867700ae017402d851b0e1e1b8a083c033030900a607f82090bc600a402b805d0bd219da014c0290d8618bc02e8057184a015c02e851f00b6305410481071bb2302a083c05700ba01645ff8107184e04942cb8c22820f147c02c805700ba2ffc02d8c150a821424163811b0da900a610480ff0d12178c3158677071201d4018802900ee016402e805b0d92330c5c28c59020e03646644689841203fc33b83890d12194632880748d1318ac2f1c67700ba015c02d85e305b61a22328c013070918be07f82090cee017402b805b0ca218bc2f186898d121c82317c20901fe19442b6805700b61b0c365869b02b2163c74c862e8d37016c02e8cf700ae30542b686770d360e2436c807900621b5a36cc05d00b601646618057182a042436bc27518b11b2e104856d01fe194434d86c30d96015c02e8059024e2ffa36ac05d00ae308c60e8c0706220c047e186d48d9719dc364c38900ea00440f646c3841219dc1c483828d37147c3918e9f1d1d194616d85e30c5f19dc02e80570c561b0c36f462b8cee017402b851f0bd31b0c39145e38e4e147c37040ff8412016402e86d70bd211f42f1862b01fe1c1a1cac3d3092d03fe36b86770b22016402e80570c9a194431885d11d220e5436e83c70c5e12d409781430e3a03fc365462b8bd2082434d851b08fa016402e82db0d921b6c31546c98dae1b2428d867700ba015c1cb86e506561b6234dc2090ada1a6c104867700ae017437d46e580ba015c33b8395078e1b5c74886dd0b221b94384c1210969178e36b871708fa15b402c805d0bc6146c35286470e0f11ac38d45e38bc61b5c38b847d0ada016402e87071d361a9436dc64708d61b6a383c6d70e2e15b46d545e38dae1c5c23e805900ba1c2428d87070bc6191c388471785aa3f2c28d87088bd308242f48ec08e0f015c02d86d50e261c1a317c6d70cee1b9431787169d8319dc2b6805d00ae3b0428d8fcb0c123f147664fcb85aa0b6c36a4fc587a219da760c6d71d821b7433b856d0b22016402e80570e361c2416a86090d1618c4327839508da0f1c38b86e509593b0636b86771d2218ac31886471f8a146c7604fc58ada1c2416a86089f87059c38345e984121b5c2f486dd0dae19dc74886310c56191c02c805d1d82146c757871a9d833f0c16d8ec09f87016402e8eaf0db53b062b686088e5315b416786088e4b08ec188471f84920c4238ec2dd05b61b2c28d86c08bd308242c885e90e330504257471585b61c4e0b3820c8bd31b5c33b86e50bd218be212805d00ae0f4419283950c5e18e47c046c98e261b7a2f4c6770b22016402e805700b61c5c28d86d90e2a0b6c0b3820d0bd2173c3198395078e12c4097814301fe1b22372c4250dae19dc02e805708aa113c38f87190a3613741e88327072a18bc34c862d097e13142af81670b021b9238cc05d00ae1c9438c83d109ce15c41ca871d0b011c7e15587288e3b1a6431747138a361c8236ec67700ba015c02d871f0a361b7438e870f85b61a260b3820d0d1217a236bc70f0dad1c4623587048e1f19dc02e80570cea18cc37dc3d107291bae0a18f5c8cef19dc2b6870f0a42147428c86df0e461c8416d8e9f0daf017402d8eb68cef015c02d86eb0df61b5c28e85190e4e1b8c747816705b63a6433b46d78df6015c02d87130dae145c0b382db0e22083475d8e8e8df7147c29087128de3028c78e46eb8dd61bc428d85190dad1bc637584dd0ada1bec29086f10dc11bf6097823b06251bee2b687110de33a3c25b86710cda18b4304827109811bae2b6805700b6059c16d8ec08413082437886fb0dd61b4c7e186ef0a321bd437c856909ba3a3c25b86710ca61bf27e1c6eb0da61bc437d82090dea0c9c02e805707a20e54317862d0c6615a426e84c504021a2a375c05d00ae146c29086ea8dfb18b426082010d491bc602e80570de1082602e805704121bec378c5170a3a1bae37c86ef0dea1b0e74786750d1318cc19383968413082437c8fc50d12082437c81870cfe149c29c46898d121bd2104c6f504121a2626c84db0b0a1bf2104c5190dde1bd4193851b0da6) (ReplayFast.packedGroup 6 0x14947f2500382723822800c28108213ffe27f85251ffb13bc2a84c398ad630e2378c56b0de21a2a75dc4b71e0a130419184d9076e15442ac805f0a4a08ec27f8ebb041d3fee48a8fe10fe11bc631e86f09ff3093c2aa4ff79bee27fa7fac3d909613fce1948f6107ee136421d855107b2242a7b3c56b08823d9a7f8c3d909593fbe1ec85509fdb15ac355862d1fd713847b04f4d93ae0a345204397872e3d342614fe9851a27227f3c62d1f9213027f2c23b0aad3f8e21285828dc70cac2b5868b0d561b8c319862d072e07fc7de4fe189ea16127efc16704ed3f7616f82d911193f6e26c8f609fb30b5416d88c89faf18b47de4fd582ce3ef27e8c89b05be3f427e9c58f00c217440814fd18ad6226c4c8895f065601843458633072d0e8e4b883a314893f3e33585fb04ed3f3614689f89f9712fc6d78f569f8b18f41fb4fc39d9230227d5ca37051a27327d2c45f08352e161528b849f1f0a4c3bc4f8d89de133a7b6c3e31e193d9e2708c0a9d17120c7054381863e0e021d1c28d13b5089614689f0804f009c2c983a3044a089c1258e8a99b3054466c4e8b84d23a2c0c14f1b87ce36ca77dcefb0252108a77dc2cb0246108a71ac967128a247c4b4897109020ba471a4ee38236047c1654ea985d23aa276ecded0c353b362408e368d5b0934111822507461ab2760c4b71c593af625b8f669d6f0e6c2c94ead8802100c18e80a700353aae2ba8ea9890e38da750c4f30b113a7e0998e0894cf0a8c53147a782661e9236bc6d714cd1c763d3871c9d3b120c55e4e8b80260e1a6fac475065e3a826f9c5670ad226526dac3d5093933de3248eb099b3004c0c14c5f85622662388c2a50e213146530829913f93136073811498870f8c32f4c4194be0a644fd4c15849208a2574c2a314cd2b961fb83ef04ea0faa013cdb7004d2b764cd8c43131d2ad62bb82e90b35078e0f1894a9553065c26a47d1802e004c05c47c38abe16023ddc2b112991b6e1f284790c36192c32486390cae3a7236ac2b1129d1b2e60a86d4804f009c2df46c98c7a19a2347c9670db625b233cc3e5087a186c3dd864a8c9b139c2c04431931612046f040f987ca19c433a86390c9e03e20f1c2991249009e0f180271ba20dcc218446d89b614e2218c1d91b4e10c2040c0811ead10c6326856d08621b242b6846d15ca0b743e987cd0fa21f0c75b856f096e0f9432f867088db19e434786cb087a18bc23647bb8c7209cc1f8446d88da1f12365c62f0f951a3e2b682dd014a1b2c75f86ab087a158c75446798d1e19e43eb468f8ada0b7405286cb0dc610f43e48ad8886315b43478ab515522adc3dd8aaf05ba136c60584250862106c54b468f8ada1a3c5758ae30f9e2ba426d82dd0dbf1114605468f8dbe2b743e387dd0d1e1f5256ec56d05ba029456e843d1e1e33dc56b4add8f422b7a36fcadd0dbe2bd437dc61b07ca10f4755464d98821bec3268989131e2634222846c8c9b1934621843d08da18bc4c0446d896e136c28286710d323d5a07cc46d01f20fc2621c62f130d19364c289930c9a186a620c9991322265c4c1898b12da1a3e2b7843d09b61a3a60dcea502051f6e21d87c99d5a186a3dbc3d51c111e866da861a8e4f19fc29b471787aa14da37dc9670db725bc31789688d93336416e86c90f6d19e62b684b70dc6141416e86750cf21f220f1c0270bca14c40f18dd10db51b7e3ed80a515691b6e26b826303311b263da862f0f791a3e2c083e50e2d19e6327861b87ca3d2217ac3e51e9210f46f98f5684271a3c33c4135853a249205dcf491bea0fba040c3291d921a5a021c03b066d009e6c881d906e60e2439382130422092c6d587a107363a7c040856d004e0bd409a80430db5009e2b68387002e004c05d831d03c637440ec837303ea3dcc0cc86c9004e04bc74580430c35009e2b686db05aa1b8c60d802718bd1b260f18f73026b1b5c36f4081870e005c00980bb063a37440ec8373010204bc74586c880870b54371828d05422072013c02705421cf2013c0a5026a311c6208c4917aa31446268c4b1886009c04183bb00861bea74fc24b1ba2078c7b9819909de134a3d0c387063a084c73783b68e4f1e843934e8b823a108a3d0c3870026078c0c187a10b251e8e14689d68f430e6c119461b8c361e8a393c2290746164a38bcdf31e911b6e2b687a30db61e7474f46db8ada1b6c3d087ab0f4a0f942b784b71bda3d2236dc56d05ba1b8c38b461b8ada1b6c37182dd0f421eac30d879e8db7294c531861b14951b2662c8ebd0db61b2439346db8ed63a2c4a546c99d7a1b6c3648e8b0ed21dcc30d87668d931b244a64ebd9306262c4cc861b12f11b5e15082a51109020662c86d70e4e020475e86e3132a0abc4034ebd85b21dcc157872c810325344a580810d913a7e52086e3147d3a6e27a85930736156274cc6470ca93a2e16c86e3130226244ca8977026a186a393c79d0e4d36ae1ec85da8c9b12dc75e864c9b230b0c38746d7929e1b5c4cc46178c2e0c1a66accd51565361e1738a249b070ca46ee4d4f8682135a6a6c4250b0d34562938e188d971b8c3658af299ef136c6054cd98dc61b2c5584cd5854a28fa1f6c2a507d93326533828d1405330e720897898b3159c2b5897095cb1b8c3048ee315c91e8e62c82dd05aa1e8a62fc2a515cd316662c8ae7054a))) (q (q (ReplayFast.packedGroup 6 0x2b72247c48f1ae21254669448f8922123c667449399a235bc2498d74a07f09a4135801aa07b0a441538810936715cc2b889b2a06f0a8c81b503b818640e61ba8cb2a06f0aac14889bca06b0f546d05033870e0ed2818c2db0d4d40be14889f8a05b149c59f502b8ada0dd436d862f05b6245a814c2db08921a9a813c3750c5d409623f8cf71b3d400e22490029d8b0e4c7628496a0471584171850108d23e360ec8f8ca043120c523501f88a2100280ecefb05260a944da501b8682134a80cc12d1bd1405e14689d08db71a9432386090cda12047578f4901ce158c2b085051c6e076436d4c2389b2308a792c56d0d5618242fb85e704ee083402f8f24a02b111c2738c0a81770f9405d50138906125a805c4831c293ffe177830e9ffb0a444f64ff78c86192a7f8c4e709c22bba7f6c2310bd93b1e7638a549fbb0a7c4584fcd85aa0b6c4684fa5852227d23abc2db0ead130e16d816709853a762408e9c8fdf059c0b187ee9ecf114420d4a598546296279dc2db0eb53cae16a82db11a93bee7e68a5c9d7f121c2408ac6844b089452c4027804e0e0a3ddc2ab0f753aee16e82db0ea93ade1e784969b2336bc2c04cd582ce1fb23d1c0e70db70b8c1654027804e1ab628e8e6a89871aac07cc5f70c5a09dc07c84c28cf30a444ff4675852227321cdc29f123503e6191809b080d009e1c1851d01f2009c4b686790cea098c1cd89d7051e217a33ac675148119e607c802712da2adc13187068ceb098c3d140279bee19e407c8dd106e60e0c28e80270ada1ab433a86db154a2acc4788aad096e0b6c75f868b03b2193c6cf8efb15351b6e28e86ad01f237441c380191d6e147413186db04c61564127819909a51b6e26c829319a91ab628e8d910d59009e1c1851d0cf203e41b98c5912e225ac0138675112225a422384e10db6302a71ac3e711c933562b689d51b56229a33cc0f90cf233541558a4499ab335471a8ff10cf20b54795838308e214742b680f906e6182401386671d7623c2795c2a50cf138d607c867906e6335425b8e351476291451e84811e7614947954ddf9bbe3d5a79dc4ff0cde2cfa795c0f91ba20a4c15489b1106e13c45544e358ada37441b982d5054a2a94556868b0c9e367c7d28a9a99ab03e466a86799c6a3fc41c1851d08e212c401386789c6b03e44a28383004e224416b82631c69009e28f80269d8f0a344f64ae386521f3e7b087c79e5619a23d0c16702c61f922aacfdd0e8a0b5c3b0450385aa0b7416d874a81f303e428e838285eb133c79d84d681f3155417a80f906e6140c3d08db707051e862b587cf0f8e1dbc3d087568f970ca461c42f59bee0bd233acff10dd619d217ac50305ea0e0c23883d9096219e61c385db002604fc0384043863a010a2b2c3e518710bd607c856b06e6140c17a86791d8e12dc3e583e50aca119c80882db15c63af22b2c4b70c9e1a2c16d8263116a15dc2b247cb92061f2c16d86e31b6e2a12763c91105b6402a33cc56b06e615bc33c84b71ece0f9476383831fda3fce16d8db29fdb36dc3a94fd1852622b27b3c3831fa20b6c7b34fd19b6e1d4276ec2931155309e1958ec88cf33b7433c8263184d3b76149861b84c627aa17ac56b06e60bd44ca8987131e12dc1f2861b0c96098c4968e898aee197a17ac37307060bd47f68e891d8e36dc3b54ec787ca12dc2b7856b1db93a264bf8895087a138436dc4b71eae1a5c3318187098207f474442f58ade0dcc3b689811312186c24082f50db6193c26c839f0d7a3b1c2a84b87970e1aaa74dc63901460fc26d5c2db1b551e8616d87a08cf315ac33c4ae38b2a36ca37dc2d70d1519e633c87a081f3140c07c80f10ad63f4405282dd070619d45718e9b06e61bea571cae315ae0dcc3ed4fd181e215ac1b9898311363f4416f86750d4a262c323861a9fe30f641c14e9b82ce1c4635585f704ed1bee47f87db120d15566d383828a07009c1c1439b849e3a6a080c061020503e607c80f10706009c38886750df60b74052856b0aaa1aac2fb8fdf06e615542b582dd0b521adc35585f7014a402c2c9826307363fdc2bb82771ffa1494281859b03b207fc17181011f1b039c165455585ba02942b5837320263af429282dd0ad6164c1cd85550aa2093c26c8ec102c613bc3fa46fb81e219d416e80a50ad60dcc37d86ab0d4a17dc31c865305263f7c7c6852509fe158c13183f1087a27ca7c6c6df09b23fc237dc2dd014a3d9c37d47118e220e0c01380f91b4e0b74052856b06e6405475e86ab0a4a18b431c8fff1ba23e347f950158ad637441b9900b0d561a9431c86531f1a149427f85631fc60fc2809c8fd0fb62412808c9030c36242a805c56b15ce1e8456d4fff82ce0ca48054dab82ce3b02388c0f905ba3fb413187108dbf15ac36f46fb91fa1bec4824675870e004c0388daa81f30dcc33a8383004e404425b90130b263eec1cd80f91ffd404e2b583730d563af431685251fb63fc675b85508ceb404419484e108823f0a07cc2df112a19d407c864f084a404c2388ff0a0230e0c013901105be2262808c3830ad60dcc8085013912a186c44b50118d561a9431c864701e226041f2861b131211c41ec84ad084a1ee41f8500f85322322806c40d17d5402e0528fcf9f9e3c127e2cfc50cd13aee0b38ebaa013111c553500785de4016127830c9fcb) (ReplayFast.packedGroup 6 0x3c4678890849de711e4779894f14820b6c0b3901f064613746e34ef388f23bcc2dcc451203e16e42014ef389ba42ba76bca550a4e3b5c86c8a3a9daf407c19184dd0e2e366e7a18f5e97ff10fc7bb41f9896e14e40fc820117fe43ba38bc4dd0e2d300629390d88ccb0dcc12082d70ad2163c2f5820f00be199430486671e0a13f419190db18012b062b482d71dad16e605690e6879b04e432b8db483b7199c3914185830a039c23c8e6503b63a741e68a6115b22b2c725864f0d7a03fc13189fc879b076c0c280e71d3a0f346cd8ac10b72156c2ae84690c9e1af407f85990a4e397e13189fa9b370974523c2a313010f3674e8a4b079a294a1dfc3bf04c627721dfc5750b32149c13189ec83b7061407384791cca076c6fa8a47158223dc4808e4b027210cc1df4ac19bea2b046cd81391cbe1af432e83d51b81397e07f82631151366e2ba8e4b0c9e1af407f85990a4e098c4584ac19bea23cc47f8139086615d42938ef30931291e6fa88cb11a60f3446641db8ad2061407384791cca076c16b85a90d4a1adc32385b90e0603fc5238e4b04c62792523cac1027210cc70547038902120c56045b985ae1a9432385a90d6e16e407f87031c9611a42b085990a4e1c1613189e28e070b5c09c8e0b04ba10cc85845b984ba0a8c82541db88f239942dc8d9b0ad2076c2d486a50d6e191c38283cd08d229342b087028e0b291c52a85750e07149c2cc41db88f239942dc8d9b05b6076c12e83cd20ad16e66cd8a4f14ae0f9c725864b0c86379c13189ba879b15d41f38e4b0c96193c32186bd0b32149c163c2631bce26e20edcd9b0e06291c52a87050aea10cc25b85270b321adc35e8663030e197487784ff0932125c0fe81db026e0f3478285b90c4e0b1a4f0c5750aee2782719c52721dd37d62408e5e9abb15d42bb892099a7059c7924185830a098c12e8d5d219d06166698263030a3a8481e418599a60974131847904d2399422c8df5030a0954026903d09e6075a6cdc4812041334e6698d5d85c637a2669c25d0ad211e473290eb091609541f0853121c6334c6cd889c99a7412c16b8d5d1c66334a6aec52704823572871c9511b370f546cd50cfa1c615b48768e9d219d40f6151903ca1df12dc28050cf9f06433a876c2d505b6233a871d0e3129943ae66190491c6537166e28f5ea1d3112424b50e7865a40fa872c3d52005438e14b8926a1c33d0c29e50df8652159286ec4e515c53dde1ea8f76a1770ca47aa804b07aa42ea86dc3c7075d43661ea84dd1eaa1c9a86bc32909ba0f943e74f178c1212dc78b50d58ada23346d58a52a1a7251414b891e9fef3fdc20850d194a60b5c47e50cf94960a5c4f050cd9306257c6ff896c9f0b15b421d90cd079e37fc7c250cd8522271a818c96b12ba37fc4c048d78ad2432c46b4f85a0623e12865c2db02ce43267f386aa840b0ca421d8569112a25641e784970cae198c30c85a91f7a08141cc50c7a09242244af5025864e3c140b388cc9c1b10947064fd99fb20b6c23b88c70b260f3c1ba84490a46409446590bd88a2160a850d0bd214241fc463843b218b0ca416d8564a1870a8c4ae50c1946241fc52f50bf8546260a7ebcfd70d551f2e21f87caa17b253c21f83291f9a159285dc61f06e119a6334862506e142e616b9088a16f058485550b589ca1fa2571c43b15c5405e80b8966a0b326044b9895920b242ce1958f9ea1630a8c4b950af947e251446485691b55416e16a905aa15b15a476050ab86563e64854c6c9098933de2b5832b1f7a19a4333863d0c120fbc1f18cf6996724944ba80c3090e32ca853c3d1072542960898115214700c405c50a1a0fe250a84fca6507a628ca30ac5ab0c2942761578812a137423c24b50999e0214f2600c24105ae300284bc37306460eb284ac2ff1c6d1a3e4aa896712da0dd43474fe38c8e11a267bca4705ae23ca1c4c3891d6225b41ba9063079e1a3c2ae8fe319ed424e2b590889d6310ec7584f8591ce0c941e780a31f0a125a6ffc325079e10ec6ff8f9890cb2774147886493a327441478858a123270c147884aa11f1974343508d91560a3c3f6508b806a045a844c3cf2005421e1928c38a02f405c51d42a185422162842c5270aee1662841c293140137761928ddca103409c82d506392aa22448318944a0fb028c7904eb187ca0c941e7907d1f320dd431b90651d6133de2408cf71e9141fe1f28375087641f619283cf07de0e4c318863aa0f72adc8228a72a0f301d408b4f1387ca3c4a795cf2b12a60b5c44f5077930641242b25075847e3b4a839c43b13f141c6149881aa0df047420e4a3d888e28f2835d06b20db263c21d8970a0d7111c834c44112d13e8622089d29f3f0f8c61c4429885210ec2258fa1153510a67cf844108513e7e7cf8a94885310a4563506787c20eda832c4811305418e16b9044a0c3392c23f8cf6a0bf0a7c491504f92f224a4827905d87ce379a82dc88f05ae250a82cc89505ae252282bc89305ae251a82ac29f1249414e2b9857112413a66496829712a511ae24b8e9908d541462b98e10a09f260c23f8978a09b14c42674d9b8a4e366c825c483090225ca824c89b05ae253a823c961130a265c56e904586ea1b6a821c7fb05ae1f7a820c44b087225d2669ce4112f52b7644e82d712a112562738996892326644c3896306ea)) (q (ReplayFast.packedGroup 6 0x2292382c263077e148c73b88c68c37098c1df84811aba1c1446d8027145a186c0b08893111e40ec444461b8ffa186c81c470584c635741df84810e0a009c516817f1a2623fc1ba8956945b3a9c12784f5025e0c342c582e3084a2806775859c91ff3214689837501862472358c6b11bcd1c5e0a9825d01fe1c5c46fc26311be0b6c71c48df890225e482786450c8610cc35e86590932391c661471782a6097424584791cca098c1df88df08f2399424082630e0a0b6c2f2817f0e2e321447b80c31165231e13188c711bf09c446dc8db0a4e22740b085e51015236e6ae84810b321adc35c81870c8643bc0fe889320ba2222463c48104c61c1416d88c70bca1c5e0bf87171909231e47b88b31dda23ba38bc7170fd622a43e5c5770c9d1c5e2ba864f01861f82382c48104c617946ae817f190a186c327897b018624aa327c52709be16647188f228c371fdc06188008abb005485243bf84d6032a163ce411c06278a0a9c25d058e054c6fb818487130a4445542fd88f23992163c98305b623fa0a9c1530a4e076c35d85ab0e2d076e84283be830b261416d890082a737d416d904a81ff06140a981db05fa0b1c1c4855d0902430c30d89910ada16a407f461ba04e41142b5856d12d642f44c9455d85fa0b1c1c48e050c3642242b5855d155e0dd409c8f490c920f3c32b8dc08c3729bc2248481027215ac705438994fe0e244c0856d21110e267029093153d0b1e52f8a3114a641142b682c685fb43b486882c705ae226446f890d1c0a41fc47542c7929a38148608a3e83b706140a9848b03b60b1c17e825d1d3a0e2430d856d13220dd48138af7004e264a30dc5a9208a03fe35b80ff1cbd0e2653c895d0aea15b471b82e904c6271a17ecabd1d3a15d412e89810ada38dc174861a858f297c5188a5306ea3a74822838315ed076e0a990ed04ba253416b889882a706142bd856903b6097446d8153058e0bf430486670712411432790c70e0a3fec193816309ca1312382c4811bfe1c1423b8451203e162419184d91f0d1c167f0832710be13947c3464f8ad20a8c82343898712257c1318fe887130e24151888e871315a42408a83071236ac26c8e0d0b110e262b4906307ca1f2a17ed05b05aa0bf2163c18503b6097446d81530ad2120416385a90cae0e241e790e8871328cc54190a114550b1e0c281db04ba236c0a98569058e3f348508fd8858f0b1c17ed047217a0e22163c8c705b6250a0a9c569058e28b424082fd208a16a435b80ff0e0a15a435286470b521adc24085750f4616640a9852504c6280427784d085fb120416a904920ae411c1ba8d9f0c9e19242c186bd0cae109472082fd093129360b38a54945b0b1c2b4905b0b521adc24080ff14ca12dc36d846511b215a482d85a90d6e03fc5328a2d148f3f246d544658d4a191c2ba84651c9528b66fb9046858f120451682c71196234c46883751b3e19242c18657084a3ada163c4810ad2291c82285a9149a19041f382c6948f15a416d904920ae12dc1ba857507ce37b46cf4a2d8ad228cc4638a2d128612dc2ba83e71fe5236e12e81db0ad2061452388db1502225416a9088950306140ed825d148e2a0446d4a838ad211dc228901f0b120c8c5604a818ad242e246dca8111b6256454185691b5613947f0884a948f15a45234ac189b2371252ac3271e09291e4a48a2f14aa233416d86090cce409224dc3750dc5076e2b4818504ba076c52384811582308c470889b07a63f3409c849a984715a4151848105ae16a432b824112be0f4c24b8c231da52b6626c858a95833b5c16a90808f47392c3d18e4094cb098c4e44a47830a09740ed856914ca225447f82d5148d29962b4824105ae299454083d31da929962b482d7148f16a433f85270e2d076e53281db090214cc2b48a47129e427c8144a6594aa252426e90d494c311dc80f4a57885e125a523ced705b642020edc8c7204e23420c2c4791cca06140ed8a4714c22b64487848105ae295c151899294af381455881390ad62b02523c25d03b6295c5238a651321291e0ed825d030a295c523889914cb15b487690e4948f11e4523852705ae1bec2dc82a312d5295e52f8a53129a12042b690ed0b521adc8428263136d1bee240856b0b523e3435b8ef883b7097423c8e65030a076c52b84810ad2299437d899712260b6c600c1391b351bee23c8e65030a076c52b825d14ca12042b48c010df6227409c843f05aa382a37dc4b7090215a416b86fb0b521b6c7c6864f0d6e13f478980ff01ce098c669892a9b3711247054c0188f239942dc82a312dd29962b4895114ca234c16d81670c121aac33386391e0a0c8c80f907d14852b0621f8e0a94af295c12e82a31309076e2b48c0104ba2b040ed889b1f9a43920edcac103b6097460081850a4e3b5c86c8d9a9daf15a42d486a50d6e191c329859e9b3711e416a85b911212b065608c008b3f120425b85270b3e408c2cc41db84ba30040ed82a31129076e600825d030a366c85f82d70ad2076c3044d9ba17e11e476b8451203e0c8c2c484d91b3640d276bc2a312cd30062b481851802233446884b71d9e2324792826311453b3e23c85b8980309742b48479030a3b5c7798c01129e0b6c0518ece9803061412e8c011de53e3624085a90d4a1adc32386530b3e3c4c28082e31f193c961f284810aee) (ReplayFast.packedGroup 6 0x9e2b4800d096e009c07f825d04c6385c0ed889711f623747d888e9115a0f9405185771e520fd20edc4b70ad20e2486584b70ad2256c4b4892506560f942bb84431e5903fe013800d08f2399412e82631c2e076c1df8389040a03fc0b384b70ad243221dfc98d15560b1e16d82c6871325fc14889e8840b081416d80ff81fe25a2170c5690cca3af2163c16701f1076e47d890911d203fe1f2802881f315a45c3402989ba0ca422187ce804f12dc2b4800d09160b1c12e80ff0052009c0ed82e111ea25d453b816706ea1aac3718a9508ee03e2170c4b70ad20b820edc1db11ea0b6c4ba41db84c612dc2b4848703b6256c1ba83bf1965076e1f382db11ba22b41ba81851ce900a61318029071103fe25b856912fe23ec55d820502ce15d40ed847701fe36ca163c00d04c611e4732825d00520b1c1c4c4b70ad21a9450882e113be2b142bb8527210a36cc2308ebc85c315d478d42c7896e25fc47d8abb02ce15d40edc5690d5636cc07c80ff87c62a72014c4b70ad208140ed889712ea263416384870a4e07f401480fe83b70b6c47a88ad03b62422163c975131a3574243864f0bca2012102c97f05b623ea0edc57507ce121c7884165890e29da0adc5a50cc23c8a035c06b1f3503fe4929085131900a633790ee801b098c12e815b001a264414889fa801b056c07f825d001a098c70b80290ada1aac31c85a90d6e076c240904520fa2754537908508f23994558402993021204014415b81fe0034131815b02ca15a413186ab0c723ff483e8e170522275a0b2c56915061aac31c81651dae411483e84b711ae11e4732829113b105960b281670711059625b8fe682b715a407f825d001a098c0ad898320ca24a42bb8e3705c6059470b896c82cb1a9432382e11e25056e2b480ff04ba003454186090cce056c76b90450b0a13646e2832912de0bf44aa415b92ce3f6c2c240ff801a098c07f825d02b615b40b28ad7058e2b220b2c263001a03fc12e815b0ada278474e816503b70a444f541658db616a482286b70b32149c27d846514f20bf4565415b9d3a1c144c040ff801a03fc0ad848b04c6059423b81db1ffa081414889e2840b12042b486a50c8e16a435b864107ce392c3d180e703b2334c6f388b083b715a413184b703b63b5c82286db08ca081417e82911381081614889e483b7098c0ed829113b9076e2b486090cce16a435b865704de098c2ba848303b6081417e8027145a42440bf83771e0a344c1c58a5686ef058c66a4205852227ba0b2c1650ad2098c2d486ab0c821adc31c8205058e41f454b42c784c616a435b8481058e0b8c35286471c960b860738de8840b2afc4f68aa10aea120c720842707c640020b2c56904c612dc355816505fa081482286db08ca23640b38fe6840b15a43048667040a23cc5498fd514e908162ba8483145a42444e8832b084e3e7a0b2c5690b521adc35584b704c6059476b86db08ca2a644f283e51cad059625b856904c605942f2886482cb120c0ed8aa302ca27ba0c2c5790cbd05962bc8c4282b7003412e904b1bee098c6ae85690b521a9432086b70c8e16640ad904f1305056e2b484b70a4e26144bd83e708ca3d220a9c0e702250036131815304ba003430d848100520b6c486815b121e0bf40c28f8511d5056e4578481210a1adc31b907d1c2e23aa014c991124e00a44c982fd030a40c2014c5770a4e161426c8ef0801b054c12e8263001a00a40ad81851fc20b6c0bf8205090205944768dff11c1059616d82e1096e0b6c05181651e4218ec3338fbd1e4613943f342e1896e0cc446b87e9216a058c19384ef1a21056e13185230b2611dc2f282db040a12040ad88ed11c21fc4489816309be10fc855420585b64232014c5e508f2399400682db02a6098c0148ecf02b61fc414788b082b70b6c0ad82db087e3ddc3f9828f1165059605182db0b1a058c3f687e107ca3c842bb8f2882b71fa447788a702c61f2a014c2db090222ac14d87ec801b054c12e802906ee00340c28fe1219a05940ad8890830b11dc228901f080600e419a831b1ece04ac20f4165840a0f947588ae309ca1ff20adc7ff12aa0f3c193844905c1003607f815304ba00a413180f1056e148c2c984770d1e17941bb816506ee0be40ad86d30019056e1bb818507d2056c40543e9a04e1aec48e43778902231c44a8959079e0c9c22482e11fc2200a170c4e5009619a479c402981fe054c12e84791cca231c01489970b0e385c2128f7712d905965ff89968053179412e84791cca231c6db802904c60be407882b7001a06140b285270d7622a43fb416588f23994405815b0b7225ba0adc3e521b9003625b858d112a1b441708889113a1f7c2bb862f210a193c1bb86b702b6059400683e90d191aee29390850d7616ac7e481f8830b248c0c288030aee058432748c7890241940c285271c2e43644b348a982c2137c7918f4303f11c5e228840282a7054c12e8e9d0c36098c38282db052222ba382c9771322249c1f38de70c82191432486bd1e9242141ba899305fa257230dc98105b623f20a9c0ff0916054c12e871711be12dc2408263077e186c16d8705004e231c0b188db11521fac2bb8a2c91b712042c6857507ce28b434687e10c82379a463c481118e236445483750aee344c516817e918f12042ba8a2d02fe321468983750186)))) (q (q (q (ReplayFast.packedGroup 6 0x3cac1d1815b21be08920c2c4730b260ea47ae415b9e56254c4cc899b113e261c1f282e081ff0034799815b001a11cc2c9852304c6097413580ff030a050c75390a501ce0b141bb83111cde0fbc37583e508fa11a474d864a830b056c00684730b26148c07f82630b0a13d481e40ff82b6003423985930a46098c12e826b0ad206140a18ea7214a039c162837706220fbc73780ff07ca1bac25b847d1aba37ba0c2c25d02b606144af897912da4124859418582b609741318569096e061415083e51aba0a361948f2c830b056c131825d051a0a820adc00d1e660034135818502b50b1e26e853c81ff25e449480ff1305056e0ad826304ba0b1c1df86791d8d0efe12e83be8cf30f9435843bf92f20f8c35842c79e9a25b20adc00d04d6056c0c2c1430fe60b14187415b85fa098c12e815b030a19e416387230da10b1e2b48a46830b12dc2b483bf058e23cc45586d112020f8c0c2472385aa437a33cc3e506521c1c56e8564877f12dc2b48973130a248c1f185791c3e1c8a0adc2fd04c609740ad4185830a149c35c8ab4851b12dc2b483bf0ad2291c4b28945123e357416b8ea882b7056c4648891051a229a0add01721a60a8c0ad43bf8cf20efc448415b9472290c4d883e709ba056a469c16707112336291859290cb199c26247cf95c227c429387cf078e1c8c26e87278cc61c9a3e7c6eb08fa421435b86630e45009e0138f9885c3149c17046d1919a435c46946b1865241dc7e68c3881ff121c07f43ef87de217c4b6828f13ad0fbe1f7885712ca0a3c4e743ef890e0f9c1f784690c9618b43688f05112205843ff415b8af2056a1f7c3e7090e11a432586d1064e25521bbc6b106ee21cc4f6828f13050dde1bb886512e50dde19483e307de1f3c31d86671e0a0ddc27288028d6327444b342a185422a4c4798a7512e6059c67b42a1896e003423985930a460a841f185750ad223747ce86b091bb15a47978a2e854328ec4b38fe10541236e076901889f73f8c35240ff87c615e406180ff0822039c32081130c6e349a170c2e1187212f427d48d78aea15dc4f345db8a3a0f642ed8dc28fe700340a1847304ba42920adc4b70ad2059c0ad4707865213743e746e38aea121c1f38e430b311b4e2938f0a8da312dc2b4862d030a229c52689be877f229c46483bf11c91ac682c89668cf30f9471a462f88ee100a07ccf651b49003607c800d04c609742bec29f0556249a0fcc05f0231003607c800d04ba265413180f9001a19e207cc00d04ba098c0fc80f9184a262a07cc57d01f207e412e87f28afb0aac07cc00d03f209744c780f908ee235c48540f98c5e15f407c86d10c5e03e40fc82631fa118be2be80f903f20974834457d81f207e4131862f1fa212dc2b4816705b60a4c6d586090d4a1aac4e9857d0cce16942fb83eb1fbd18be07c84b703f2098c12e8569112e24944b4857312fe0f942dc8f2d0c5e0cac17e895a83f31ac415586b103f2098c006829114051ac60fc825d001a266412e86e289231c1c4b642f582ce0b6c7e741f985ea07e4225849103f2098c12e86b10da523666f0889c918f1ffc753896e8d63120482f449183f2098c006903704c609741cd42f5855607e60fc86b101f211dc25b8263001a124445a8903090215dc46388e305ea40aa463c6ad122e149c1ea84dd1bc5124623b88d683f30974006898704c624b444f86b101f211dc25b84810aee07e4248896305eb0dd47ac852505ea100c20384250646231a17ac26304d609a4056801b067e0bd20fcc6ad13363b5c29384dd03f1235e25b84c38ad2130a463c3cf1d8922ce03a81148d6312dc1318569001a22cc45a88f9120615e435848b3801a15a412e8263096e03e44598477098522ce496897d0af2261c358c47f07ce1ac2454c19509a51fce14f826312491fc614f881a8fcf0cb420347cb80760cd43d1c01903011b462b486d08e0b1fa475388ee8df70a7c45345b98a4e16e2371c29f0db7098c49443e982c20fa2369ceb90d2a1a7c508865d1c26391c24c439b85620e6a368c57f1b5508be117808d0bd91b2627086bb9eae1a5c3318fea8ce340dc74c466594b2261a2cfc17102f2006a233c29f13ad109e131842681f3003407c8ae712222acc578856b04ba098c4ca89ff05b615dc56d83e50db6393c37d40f9801a119c485825d131e059c16d8aeb01f21992233c00d0cca15a42338915096e098c45a890307ca3a2432586710d7240442cf8375122e0bf447144678cca0974131856908ce0b6c0b3865f8b1e17ec051827688cf00342b48999125a12dc2bb898707ca120432f864b0ce21ae4233859f06ea266c17e89628d1f14741db4665801a2ab4478866504ba25c434782db156e15a42bb8aa5090241ec76b8dab0b522ae426c86b70a3a1664292828f1d86218a347c26313b519960068665155919be15189708ccb23c452282d70ad22a942408c008c9f0a7c4db462f93ee0a4c4c6461b9df6263a2dcc4db09f5163614f89b889f715a40fc85a90d4a3b0433f86530a7207dc8774465914e0a4c44841f983f219fc33181871e4607f48774427853e076a1f4c4e304090efe2bc8f9c871315a47eb42058b0236bc79140ff8af203fa0edc2b1136103fe0618ff708d1009e3648f04801b009c006826313e609744c485e5051e21e2013c263001a009c12e8fa51315) (ReplayFast.packedGroup 6 0x13ac2728af2827704ec2e985f0966f034407080e3166d304e00a80b2981f04a41874c0182ae07aa5cac593074a2e1e73783de95ef0d3c6184ae3801e2b8a574c0db025e170c7be41df829207dc0ef4ae3802e0cd256ec019002e09b256bc27f18f52b2e68c84fd1a51124e28d8388891f123c2494ac9823a044a561ce6301950ef61e283bd092d2b0628f8222957f14a42428598957b02440654abb847614f255ac33f09a52abe26d85691c22157c7164aab8a4e1c9c79145ff87a20c9c29b8f43097d0ad613f8a3b0bfe0ad2550c44d0b012a765238ee49537136c1948441098a36bc3264a99832e0a2a54bcea7152b047c8024a938e7617943e98a930ed6096c14f877e9527179415587d2845f0eec1174a8385e60c2a523c2e3148d2a0665f858094ff09243484a4d896e199c3368a4d098129e601d88f894ef15a478b4a7582660b4c7044a6f84ba07aa532c6370c3d297e1b9850e94b30b3c15f4a578692361252ac28104fe324a529c47d0d6516b62d68580949b43bc0ac81d90445154e28f824d0aa5291e11d830c9213146c74946798a2e24222aac06f0cf1140e28185548b7f14342df4a3f8ada37ca51ec5691c150ec61088e68875f0ec42c883ae947709fc7d94a398ad60b3476c4a31849605d40eb4a2f8ad216a2516c0a11e1927ee01c8ddb016927b6229858893d712842c349e581d211a24f1c15909890c1e16b8241060d278616985a88b9b0f9405083f10b9a03f2359c6b31ead277e0f9822693bb0aac15987fe93a3120470149c38a2236c426b48a58cee2ea44528bc88ce3050c75341e3a03a078a1cdc671206e0e6a479c1431d051c9647987249383046408a80931df9256601c80b890bf3afc42f8ad48223047c08849559a2e2f240d08d3e8c5725a47cc897e854318ac15048e989061a9a315c62b11d1248e1598913853e2042103c1dd040d2436166888a82fb00dc0be49098a5e1442361c6c31a86304c1018cf49207240c6a28c1f03fe3412481c90303ee080c60b4903981e07ec67d490185d2397247fc481105523f614d82a7125923ee7d180dd019e2cda47cc31d003522f616d82cf117923d616782bc91e7111c7d048ef8ada3162474c2ab05661fea472c48312f923865c88d5506923562452c34717651b4636888a491bf0c6c46b48b19162393440848dd928207744cc48db83d6144a46bc25f04c2006a469c265118d21162268844918f099c00d48b185d20bac41248a594260bac4de485f89062b0a422c44308922ab2232c3cf06e1109e21384648fe711dc00d80a708051c8e83582a50e451f3e0378f268e4b41cc4ed47238e46291421d8a5c8e47110451e42a1854218ac15388448e0b1c1414b82ad10451c164de829b10891b5e50482eb13611b4617482e7135906d65ca81b7036a06a45b646c9a07a1fdc14b87fa8d6315bc46b467988f239fa325c0930229126e1e7849a89c712046ff43a38746252224dc32508763602232c4651489109e22284268923149c6f143ed88860fb2232c42d14a11186220843511c9109e21a8a3888370e742c943ed886e2a6a013c3ed004d0fbe6558ca7165d0fb6006814305e20c3a1f4c41f0256106a013c02704ba0aac131839a877f12dc7ad43a3890e251a1cbc2ab07350b160ec82c4804f0034013813f001a11cc46d84ae871311cc2c9437795d2266207fc0ed01fd0b867e69048854318ac4a94027804e003422a825d05410b161b985048543098c338428f8dae266207fc00d08e6406409f80fe851b12dc27f41f983aa183c0e74027854207e4146800d0286009c1318ea705fa0a3c162829f1162272440f84e3216d0b164f6829d10e50a3e131800d02863a9c4eb829d10bd07e6131828d004e097414781f909210a3e841899682b7121c0ad428d896e00341508143004e15a412e8263051a0bf416282e10ade0a3c1f28f2d06562294149888e85c30bf425b856905c20f941bb82db0ade36ca1bbc3e5096e15a42b783e91e5a0cac1cb42e1a0be0b6c0b382930712270a162c25d028614cc13182e111220aa4382428d801a0a84131825d004e0ddc0a182c507ca12dc2b4856f05190e5e75387fc85c3050c2b783e905c23a9c40a42e18a66050c14988c6858b0b8414982c513090dde232839713b20ddc48f4397852616e44b7437782ce136c17ac56f04090b864f782c589b634540c282e30e490a86013825d04c60a8401386c9084e009a150c2a105320a9449442a187da253a147cedd112908962b78cba83f3136c04041858a4e3c0c7ab415b87ce379207fc1850229009e006825d04c603fc0ad82fd044a050c0fc82a1004e280c1478ea71109009e0a18569096e0b141f28329004e3cb40b3857711690b164f8828f1d4e21da150c56912c626644968987065612dc1f285771e5907e6006814308e623c455b8a7312e2059c25b8aa506ea0c9c17a8397013607e2112c2fd04c609742b48f2b0746089466484b7058a0f941508e5711690b1648188d31509089679582248543059c013832b1f55056e07f800d08e6056c466422592c6266444f849b130d056e131825d02b6089415082c5122a431456f42c5801a0a843e783e506521c1c0138167122d0a864cc899b21ae261a112c56911e22adc4b889db15722a9416d84b71cae149c2b485a91d7a1adc230908482b70034131825d08e6)) (q (ReplayFast.packedGroup 6 0x98406543c189ae134c29284d91b45078e0f1861a8743144c1d082268777145c28d8254836306a40d8439f8362069c0cf8b668117022c2708d9086f300640f543478a3e367a19ec015001e060218ac51b03ce089a176c3d30a6d0b0628e8da68577147c1268558856f0cbc5a74241867e133a11ac521045108b612083070c2a14e20ffc017002602ca0fbc1f70142028c3b841f78f7a027c4b7405980b2308460881f71831071643682a712f906fe0df8c3301ba2cd20dfc0cf01aa2c6a0cec70315a5063e0c78c7501aa2d4a0c7c0e101a22ce2066ccb9179a0334631416d978e2f2c2cb8b9c828f366c1ad8bb28223147c29083de81ef2cdc59140eb85ba059c16081dd0e2603dc13b40d38646278a062c2490625025616889388117138426240878a36079c289407d8a421f3a032c27b012a00c4087807308ea02d202ec8fb01ae03947db40038776020c1c6846301d617242e386290b6a0de4001806480b301646a381ff1a0d016610181fb19f901060928110805f0e7c328402d87be11c41f0401d8a1a07ca004c3090b85001e0038beb02562f440628af900122f540208be301a601345f480131b99001e0628af9003a2f9c043802d17b20eec307804d17ae00bc5f08359000e168c0df4007803a2f9c043804117c600b45ec805d00b201f45f28bd3063e048c0928bd117be001c2058340810f021c04583c28083067400ec02d17b201045f681a9003a08b45ee80c515f200b45ec81c517ae28ec0a38bdf02522f44141818e803b031457c800917aa0cf40168bd902522f7c11a812317a6031457c822d17ba07145eb81470bba18342ec85d500822fb40048bd51cb2013413f82ff057612f4008801d05da2f6c15b816c845b00b40628af90082183c1a3823b039d01060628af900122f540168bd9062a2f74116808900810c560e582858a9e094c0c5c3e11b520f7a020c0c515f216cc5eb800917aa00b45ec80d117a204a4091812b03162f7c5e98beb1c7a016402083c1050a2f8a0c5c02d17b204a45ef827f03150a161e282848327055c0f9402d805a2f54004811d032500b61a380e115f203445e881c317da39640268013005a36ac18a8be2805b0d1c0708af9038639645f084cd005a2f8a1e1cbd500122be21a3c053018a2be20c9c19317a106fe6d98bec832311bc20340c581c22f5408e83c2801339645f080c500122f8a062c11d17a2014c062811f17be06fc0c88bdc818b2f641a380c517c50d1e72c8be100130024016c34717d900260168be3023e00245ef4285898e2fba016c053023e2f7c0e58bdd023a06445e84009805a2f640048052832306440c9c0d515f1064611d81210c1e014c5f5859717de131c26681ce818b047c5ef811d046a046c5e88bd3050a03142e285a703162f5c0e28bdd03460642062cf6f08160134005c013068100262d98bd7033628ec2ee8dc904fe046c08e8daf0c3a2f4a003c03f050a001c2dd85c11c7a002c0c94007800e0024062461d9ede2f4219ec0d117a10c062f2845c805b00b42648bee805b3dd45ee802d0099067619e8be6805b39645f08daf005a2f5c0ce8bd90386014a0cec19d060218742d3818c9b673dd45ee4daf823a2f44090900c867b0cf41a78af89b570d1c5f04419833a07dc0a543c381aa2f4219ec3431cb22f8218acbef068210645f581290b2e2f7a180c31507860cf209dc3010275369672984229b3f14747a84d9b9b362ea41a78d809b370d0c1a48bbe9287250c15582a3146d250e4a182b112c5335628f824b19a9361e6ae82d105ae24ba639cd8714c52d465a889b705d628325a8c2e905ce26a2480c90111460bac45b4b2396462d4406a8c72964703945914d7f819210726aec2d505b60b3c45b4c6f81c203546374cf185b230725bec52f09a106c60d88cf1036e2d5a0d8c1af03622df252aca5519453566090812d062135566aa813902661cca6aac83d02621cea615c7fb0f4220fa574cee91f31170e2e18ae9185535161a783431759350e19489269a7f093c0eb4d2987a61272693c3e501420fc2046c08d03bd185e1668616982f3a9407e4bfd832e0752594c4d906aa35fa583cbfd182d2c165828b29160207dc5834b2983f607fc5ad44bd97ae12f45f045e18bc22ca25b5cb6b09fa2dfa5c0c19709a52c165828b5904062e0268cc197049613c40e74d139b223d7a688c4e1187933ee2908db699ef0edc1d9832306e63b7a67ac1e700e6089a66ac175044517fe26e85fe99a70b7c2d44cc989ae38ac2874cc392e20cac4b14905923e0a743ff4135855204d23f7c8051312058444b415f8fde24140af887899830aa440a4cbf873e0f7a65ec143095d32ee559843b15cd32ce220900899571efc0518772858307741604ca78a361442649c4751c39293611d8a4c990b05847914bfb8ad22fea103c2d1040d31ee0088dca845706bc0d9816ba1c213120a4c32509c23f0a010c0850456052401081f7035a09147c5816a98b3164408a4c4389022cfa61ecfeb08823642618ccff08de113c612c039080114062938500984711dc2034c1f8a5e143a15bc1f5056e07aa454c8a9156a006a03fc08b00fd300e0cb81ce89eb13d42c5458988aa16225fdc4db1b8903ee07d80f701e6300a07dcbfb01f632f260bcbe3189603d461e45f181f603dc66045d38ba6220c26e88868ba7) (ReplayFast.packedGroup 6 0x127e0ae85e513310f2e02384a3079511a62b58f0e879705741e543d78256011a0aec3d7089a05721ebc2b1129e011c183829f1252159c23e83d70ede260c131893d0d96054a1ebc0470562253c1eb8307053e24a423480c713060f944b68fb9186202ca234c97907ce260a1ebc047084a04ac0aec027132e139c1598809053e24a4023847d02b90c1e0968eb282bb1acc1718a9882a703a427d40c18a4239da04ec4731be101261f28f1f08d2026c0a9404782ba26642b783d7084a027401389970dee1be41838f570d2e1a7434a86630c4616ac31f85370a5214ac4c8858912be309c4b6844f12f20c9c7e383710ac612e425d80470092030424f84108b1302740138997060e0f5c212815d13323d5c34e85ab0a7a08ec2c4894f0d420f5c2388307084a05744cc8f570d32159c0a486aa860f009c0ae83068b13057462f42e19b7a0b8229dc59b0cfa14ea2c1c56b145905761eb845512da109404e815d004e265c24a86810c4210d2093c6810c42049a0aec027132e0f5c24a845312f211544b68425013a10d429e861f0c6e37742f2895f101211c411f815c892b13ac2f28808886b1794404804b024f049c1b843d787ae253c215876f086a26642c1846f12da02dc05084430bca12522c1c3d70e32253a24ac80900a6012c58e443587ae253c2158435089a1dbc2b784951322160c708814908023ee401c81ff0669160e2b7876f12da11140508e111eae16b40a486970ac6257c3318f30892b11bc4b68983088a0f9405085ac886b009c56c8306885711cc65e43d785620f2e2c38998860f12544cc422d95760c4a0b4c569132102761e3809d12da11bc25684b108aa26643a5809d12da11bc0138997078e12b41e8895f0292109422a899909ce113c4bc85751c21030606085a082931dbc16f815c813b0f1c0138997013a12b423883d112bd02761e38027132e109421a895f08e212c404e897908a626642b7864d0d2e18dc0a480a11e3e260a04ec471084a15ac1f1809d0ede02841f88639085605766de889a813b0f8c1e38471096204bc2128027132e1bdc37c8143129e0f2c1eb8cfb1136264419484dd01fe24f41738307045a184c29586630c6e131425f83f302d2057425c809d0b4110d601383d1132d05263a5876e82773e44326412786522642013c589024e009c0a484430582257c192856b0b12049c01383890ede1c740508ed8804f0b044af851f086a26441708999064e160c4b684431db6009c72441278582257c09d8999024e1dbc3de85910a3e264444d80610f12115427a880902fe01dc02986288f131dbc4b680b701421e223dec1270ede04ec4cc82c112be3b9c4b680b71306028419284431f3218d431f87bd08a625e42ba815b0db51ef64af896d064a1f3a2c4c93d0b12253c093813b133224f43de858388aa160a3dec76f02762664160895f12da02dc050832508860fdc31a86470f7a25e422987cf8662316a3dec76f07c617d44c147898582257c3b78b0f1136018403b8006824f04ec4cc82c112be049c23981430dd63a9c25783c7101210942298455009625e44b683251bba18ec311837109ca26422c4c2cd0582257c158899909de160c4f68589084a25e44b683e3210d1c267f086e3855a202209dc44d027519462b38c0a886b147428f899112be226c3718651086a127c4bc46e39322164409387090ace1a64371876f095e1d2e0a186d48e4f2644384c56f09c22a82371c51f113610ae16f86aa82933b9c4b6413b829225b42378127085612bc22789791306121c09d8592893f121c4c14149829210ae0a086d48293049c147814912bd0a3e2388ff4824f049c1ec895f085625b41478df7133205260a4899088571c9c773428f9bee11344cc41278e4e049c2a884f1101237dc1598998824f37dc4cc872708fa14940938709084a15bc59f8da30d72136432185590912260c4bc83e7081e0cec2768809049e253c14c8b811251049e2928df713321c9c2378473093e25b43b7848912f210ac4bc8983133211f46d18127025a1b8c26c830f01d21564147893d049637a2393c47d0242122409d8df7133104ee4bc851f113614744af8991086a04ea389c2b31d4e202221ac42512f215d419384e101163d5c6d18fcb02c21a542928563101218fc208840f018613c419d8aa9125104ee2ba89910ad2147c44d851d12be16442468533096a0f1c2a68549064e10d42708f4b01161acc6ad8ce102c2022409d465f88820522328c425089e05244b6462982c2012c5804147828e363230ec89b05a20b7c49e800d0edd186e1ef84ac851f0a3c5c28809055e253a30ac5270e4e3d7a306c4750801008e1fe80228b9741bc25740b980720ff46ed80b885cb0b3c13b40fd81d20b4c09882e501fa172c15f4603828a170a07cc37501f213fa2fac48713c9178e2408e148bbb059c2fa82768bb310ec1948ae48bab15b432f45c992f2253c49e839f85ce39020d8c1b1073d04ee09d85e28b8f0ca41938a708a8315042c945c5885e11fc35343c9888e0f242428dde8b831adc30182be8b6b16d43a582cd0e9116d616b82d10f110e365d3838d1749169e5f88ca8804b169c2da884e804700e43e88336803f007c011802516b916ee0088015016916d61928f088b4f0ca478445a3870e0eba25ec1150062044a231c2d3182d0f1601880728787))) (q (q (ReplayFast.packedGroup 6 0x19843358e3b0bd617ec07548db8eb20b7444e489b8b221f3a208c4111786295c6c7483f807639ea404cd1b034e2e2a3f7c15509a51f9e0de84d68f9f300428947c39c1e382a34dc3270115104634d8411176d1ef623b840889ff13fc29b415f82be1fba3c8c4dd14511e267f88af109ba2bd2371d04b0dc625fa2e9c2f3061d081e2f5820689db174c2708fb509da22020ddc1bb009d1cce2b4856b156516c616c82d3133a16c441242af887a1dea14ac733052a1ddc14e87aa852b0a5415787868e671cbc3a182990e65169e5f885a717e60e44658476f8a4e35e2256c4b5024212b23a5c2d3059e1dca3a4c2b105562542393ca690546266a38cc2ab13251c4e06a80cf16311c2661780dd16590eae0f383aa8df305d413d418b8a9e062c73846f799f230340fd8d028dc7121c4ba44ff871613fa36dc28319491b5616787488d7b1af4216844513cd1af64e7843913b51a8e45a8291113d1a66094811d061e094233ec4710baf0f642eb46698ada306a2ebc3b30bae0eb207cc3e701d203e232cc133087e173232ac449088625a2322c3d30a7918fe21e8f1e8c5305440c142bb89c20aea30ec4891afd168615885a08b93172472a461382de05dc00d45c985ce0bac3bb45ad9956028404f89708b430a8c4a0459d8546263a2cdc06d065e419a294c5290ee60ac43b0452985560a8c3d544fb8a5213ea2c4c58910860a9c4a84589855a0a8c405455b87b21562296c1c11c460882294c2ad0546201a27dc94d054e20fa25dc7bb0975138e15589888977298c15189948973301c16782dd0f2d127e3c8876b0f220b4c49c4099813203ba24cc2cf0b5112562738a80886b0f541e88a7c886315bc6894411869a3512207c1f51b0d0fb623a87e687af093456043c582160f121b7c517183d0d4e28b88da82b715d40ad434b88ee3ab21a2c44d07d90bee18d840685c300dc7034147828e366c1a9834b068a2e9a0a3c14705c20d7c1ab8bb085c335ec1b28ba2828f051c6be42bb8ace1aac708862d0abe3d6a023c4471d6e195c32c86630d321f0c7ad4027804e266402386d4824f0f1c29e40d98b560bb2013c04701b21c74013861d1316049c4cb82fd0a3e257c73b898309c625b2093c2bb12da260c013898b0902049a15dc02713160f5406c840f05763534013898b008e253c24b865b0caa16ac508853d04860bec4048e411d4211444bc407f80fe127215dc4dd132105a624186a281b303644af80271316011c4a78169211108b628f8e7681b3009c4c8856901b208b42d482bb12da1adc013898b008e385c2e442bb93220ca42b48d4d0c1230e433385631f9212fa116ccfb001903664c8856901b2265c023894f004e262c3b78d4d07aa307206cc0470e12253a03fced10cb5011e013898b008e25e4217807f132e03644cc80271316011c4bc8149890615d46f040d9808e25e4013898b090601fc4cb80d912be0f4c24b86570cb6198c2d585e51012161426c89910a7a0c9c0d584c481b3011c4bc8983004e262c03f89970b0e11641ea89910ad205242e2404785c2011c4cc807f132e260c2b780270861011e24a82bb0ede011c70b896d01b20f5c4c840d9804e262c03f899707aa11e41b7861f0cae0dc424e80d9045a3b6a1b7c02713163d544c8404792be0dbc4cc8495004e262c03f899707a6104423e8047092e157c32b86631f8e2642208c95f06de2664013898b00fe265c1e9898309020f6c6ff8d9508a225b21b7c027131601fc4cb83d306de1a7c32e9065092d0dbe03f84108577260c07880271316120415d8499008e24f4365855b0ac2054a15dc07f132e009c4c582bb133215bc6f042bb80fe265c013898b092a179415d88090cb20f54025862106de10d419d8f6712d9126623e80470aee1b6a24ac07f092a265a208c9970ade193215dc027131604cc03f8db5132d01fe4c882bb1bee2664517807e881f009c832898a87af0c8c1948a6112d90aee013861d0a3e0aec4b68e7705c2009c4c582bb12da05244af861d13060f3c365870f004e262c17182ef125215dc24086a285770b841eb89991fc220244c8804b004e187427283291ea6187c1b883c709de0aea1ebc2e1132213840404149804e187423a8cfb02910f2e7e383270cd10b860138449131508b60138dbd0c39011e01380470816122a093cbff132101fe34b8726808f01fc0238127045a09346ac422d804e262c30e85851332159c2258e0b025e1c4a093c94f008e049c1588fe11331049e371894e80ff011c26c8533004e262c37b86f909de26642238f570d3e19743598da30472377c1e484990a5a01fa023c99112f2265c023812712d905761918668824f009c4c58de11c2e2662023c997004e2ffc4c54027893e2024170815d1332009c02385850b0e128c22a83d7016e170c7ba831281ff017c626402782ba266402389eb004e265c24f880902ba266427583cb08e612d4212845512da012c07f8127045a0b86156894e81ff05744cc845312f215d4013899708e6011c23e83d112be03fc32086450d7a167417182e11d66253a170c15d133211544b6856b05f20b842d440ff804e265c0ae899907a2257c22989790aea11544b683e3084a011c23e840f08220d0c25c859d05c63acc4a782e7127a36dc29080fe897305744cc845312f211544b683e3084a1adc31b80cf07e5) (ReplayFast.packedGroup 6 0x2a742c086970cc609743d48175113a33a42968cc5146514b659485810d3a16ac34b8619064e2fd41e88a810732149419d805f09ae14b42674ce98f52227412d819b077e3314670c08d135d331616c82cd0f1529ae7cb83b6937f0ca419389bf018629aa655c1750df2092465f8cbd0662399c350845f195532fe018802b0a5a073265ec2490df205d474680b1195201cc2964ae595ca235a65cc52102ea1be412f8cb11cce01b44ef4cb183e62b5a349c1750d26388c6544cab8df205d461280ab195213c429684cb03860c8465f8146995305d402681cc8a3f14c426b41d18a3e092c0e885df04512ff60ba8bfd19d132960eb81931d0233a263fc3ed184931d619489be884f15ec2134c0785621b5a069c0d313052b9619f84d6955f11343284a9d889a2ca432849d5970a167c13d478187aa2aba280c25f170a0adc46b408d8ae6160434e85ab0d2e061c10284b71a2a149c0c2850105d6023229cc5270cfe1adc54e85388d7b301c7084427884e0a6435e47798ace1aac31685a90d2e16042af85610ae61e040ed8f311e1a02843bc47818ae615844ea8ae50f01301e15889b297cb202c1678830941b301c39882df0fc5230e82182db05aa1f9245fc24903ad192e0a184730c9623ca230c57b08c20b5c2134797801a1e5a3aac7550f260b7c45f475585a20b4c3aa489d98ea1e4c16c8a0c8f2f2f9449f82d111391d66461879705a21d62461c2d305be230a111c521044531d616682d30f49318e092811482330464445c21900e91d7e55e8fb8844705d4124825d0326088a3a2c88b0e8a0b443af49f793ee10f44ec4c5f924a10f448f4c1b98362222215c2d30855136e26d857c98b70b743c24c4d826612725ffcabd01ed1b860aa84d08db31b8436c41d19c4a0742467cbff119d30be61782dd05b61caa617c72d05be1f7a614c12d061d246648c82d1059e222248cc8a105b62462612cbef02f2235a610c699061e307e096842297df09ec05588d6884304b409484208aaf155c7df84d491332fbc49d82d11131243648682d7059a2282486c99d05a2228a207cd5d081e24344464c1d853e0ac43bb488b85be0b4c4454c1b85b60b7c3ae4c0399fe07fc5e34bed8a4239aa5d8c29f1ed52e8e14f82ab12552ca65f68c028b9712242e5468996521a245d183591761244e158891298330a7c15587f6982f2f1c5f9c33f07d12fb65f684e117e5304609e8ea6981b05047534bed952e2fb25f4c0b7000d236e46d8be905be1dc2605c2df05b61d7a439c2d103ba30e42b18f148b8321ec417873f0b8221ca603c2d305a21caa601c4e709c22ecc5f84bff859a0b5c45f4bfd8bbe075a545c32515152fce5d9829f056226da5f8c29f13f9288e79f8a2297df0b3c16d88be97db0acc14f8bb309c22072412c2cf10490466019803702312fae18d901a97d309bc16d88da97cf09243504be585b60b3c46d800d118512be187812d095d2c6e155880a95fb0acc3fe461d85562f921aac44f0c390d365838355069a2bf458d4be5856225125f1cc29198a03d466f4bd585e62f6a5e9ce95116f047c387467d97a6147445b867c919f233c1688a0c916f14947b145b58b6a2f5416982df116d2f8600c801303012f7e4c482a910f12f6643482a912ed2f5e5ec82db059e1f8a5d9cbb304b62f5a5eec2f30e1d2f6e09e830e8aa719e42978b7d0aa636c2371c2ab0dc52f663fc82d10fbd154628b852f0aa12f5e2708a718af60acc5384b8581622e125eac2d90b692f4e28e8fee978f30c45e34bd1984a100a5e3c33501792ece5d98bd104b62f1a5e8c4d9049e2f36601860f17f92f1e27087ba976713845d94bb787ce121c0a94413867602fc2094bb389ce0aac12d8992970b02a400d458387c6160a5c0c0a7080d010e1ec823500fa010c1044725a0d60a4c3924b558d661a7423e85ab024e1baa046c08d0a6d2d4e29382ec8b830b4c17589d101d217025a7c52f1d85156e28e855a8b9711bc2e54b4b889e02f22e5c44f0b952cfe16f8a2e961b11cc0a18eb31d2a04b4092828f1e9d29361688a2e8c0301bc23c81148b5f149c526442b81d216bc3004307860e10aa554c15703e12646116847713210e3e1ef84b0819f03540678b20871b169c06a838b871a0e3c1c583911619045e554811696732f2406a8cb6966f0bec2694b35809a074a597ce5903a52b260918ac89617049408f8b0b1ed20ea462c4b2385ba160a58ecf5f06462b4a585c3df1ed10cae26d832b16162be258bc1b316e12c2e2af85610f8e12fa57ccc27162d2b96222858295b311e470e42bf81d2349c75a82be840f081c7914ad78a4201bc1134a4d8b56293429c4ad387c20822103c2070cd52b060ba824904f636ec0eb4abba11e0bb2557c49d211e3682554c11b02312a86196860c94fb19342738f0117e929c644182ab100d0e361c68b0a94d30f540df4a63869234b2530cb3b01c231da52bcb2701a22d1236dc6db15ae31fa51dc447155d28b6155802693d703540688b5493cb15a423149e38a32369a4e7ccd30d2d266622f8146932f0f8c346415385a6054a4c8cee100190126240804893170f942c147bd815e1ef211ac06f0469260e0578c2292f315ac7b6496d83462d6a4afcb2f12a303445a5494f9e6a0fba4a6c45d01ed06b60d68b78927b00e484549299d76226416f876c91f7)) (q (ReplayFast.packedGroup 6 0x641a0481f96f234bc1ad8d368b83170440f428195960a0464a84fd19152e4e5dd81a3034e2e4a5ddcb79036634725a2cb45050609fc6504b4599223492530cab7064a2a3a4f5c9eb14c1298e5318b4497730e3442849c9871a27223d1c03b06620cdc6d487a29763005c00980b4975f2f246c4835b07c2365a5d2cafb167120266448c7d09fa32020dbc57b005213da01bc1b7101200dc13d8e6708b60d14009803900562dba5c7c53109a100de30781b715f60d1422d880900ba00dc05a8017066e2dbe1a088a495f7096c1e14809901209ec733802b0072004c12d83c3036e116c07b814107c22dba404c809036e071c0bc81c915f6050412d83c308b60f8402e80b5002e0cdc5b7c341028d2bee22d8a83078603da532c8f113462442404c4f7036f17945048b6e835306dc53281a915f506de0db81a71012350427e8d34971b06cc0d781a719cd2dce1298b6989560c4a5accb6116d213f45ac4b5f96be2d8c1a18b5c96df2dbc2988b8c968b2d145bb4b1d963a00945b94b8d84f6399c009825b04be17940cc8d4e971705546a74b83835e069c6798ce509fa33aa5b7c58708b22dbc5bfc14106252dce06a83ee96df17942c3845916de0c3c25385930436094a5b7c30904f22dae09485c2968b2dc41a18b72963b069c531ca6306b60d3c6954a6394c634ca584cb89179613f45dd4aff971a0d0c5c74afb96d62dd257bcb7f04722dba344c27b0056399a208c689082117862f080d105062d12570cb83175e13f45d24acf81aa2b141f7495192a20fba563cb0116060ad45844ac586b60d246574ac195f6034457f4a9d81ba035457b4a81807200ec13d4a7581ba035457b81be94cb2ef45c584fd179d23de1ea88f6948719dc5dc4a41886e21b251ac52300e20eba519ca1d09ba28ae566848715b52876567848715c1286e307804d016209ea50cca1904c2097c4ea8321073a0e0a50cca0b0a4528562248437158d283e3068a0b865a1402504c055009e09ea381ce27061918467df81990c2209ea0cec7030339271608f889c93730f441ea89c493670f542b48a7486eb21541ba88769357077478a43cb87a20f2a412c04b104926a605089a291d728640ee88ea93470ca47e28f608f832b1c09987c0932f0774478490d879e2a420cecac5090e067247bd09b0a79234616982be919f0ca48548d82904b0f4441248cb8072367400b80b49193023427b48bb85ea09ea45cc56b0c12199c19484bf0ac630e2457c3d50ad23822455c3d514e922861ea8e9e913b094c1894825864a02841b88a6507ed0a3633181871ebe425c146481183262b5a3d3c8250ff5193e32788ba87eb12fc2b183f48f4b0a7441a47a18a4e2fd23cdc2eb1a29034e0698e8c884f0ac414f84270566204211ec23d11ed1e5619f87328eeb08fc465473388be0fa2232c04b08c91bee3d08c2b02c2223235dc8a71e3e22aa117c527030a3454816822f0a6d1a4e2278c16858b0c8c162464f85b20b343ba45dd812e032a2d2c46f161d088e11181310f4e296a2c6c2db0bb9011e27080468ae70b4460545718ace1cca161c2c3032508ae0db822a8a5b159c80a44618a3633d215ac19f05690b1656b82c50aa9109e014839684471e9409c87cc83b704cc4da4029889a096c12e81db00522a745948223084e1aec14f88af05a226a2213c6fb05a20a7c4d042239fba0b4414f89aa8053088c0ed8029015e31fc54b85231ced0bd601c8e6685af056417a422384b62a740ed825d04460b7c16885a484470a7c45082d30e8d076e014824902ea074411a825d0af632ac56041d184ba092437c817503a232fc0468e6683a30974124817504463292046c6f9016209741248693195232f47118bfc8053113412d8a9d005207440ed800d121a15cc54e802903a2076c0068b290f360b5c0468c3d119d0b5e12d80af121a308c2b983231a26233a0edc029153a096c3ca41d1889a2a74014825d084e16d4783808d1652096c48685730b021a5c7a988ce811b023446482d11411023616b82cd117100a62bd808d113a211412d82b10c9e0ac444e852d011a097412d8175153a2ca40e884610d2e16042b085731762076c01489b888c32ca43318f530b1a0efc58e8a2a811b1134213825d08c205d40e8825b0119118667f80b1089e0fa446f80bc884f2a74594842704ba16d43cd825b0ae21094230862f815e18ba3cac795053e1ddc16f88a29177267416987768b4b0a7c3ba4571919e15c42c086950d2e24342da85671a2612dc1918983117623441688a090b4a282a468c567201e265c46548bb8b6a15c46898323130612dc2c08695121a159c16b82cd201e22ec2d2c3e30b491e6e3cd88d105a2283a3cdc2d7059a23023cac2d705b20a643a3442782ea09740e884268ae315c42b989b3059a268a2c6ca1b059a2902233ccc5140e0b4c3cd442784ba096c44e8427011b32e42b78a9d03362ca42c086951422119c3ca808d0b1a2be450a82cd1469163650e82cd148502360468af919c20b3414c899e811b163404689b08b1b0b3414c89a088cf2ca42b7858d08ce2be462047958f2a314244ec52d02ea3a323cacb511dc9163614f89c88a5b096c2b7825d153a2ca444e858d0a5a30f4777452d84ba05d40e88bed0a5916363ca858c83a313c40e8452d889a14b23cac2d9059a1e52296cb290ade) (ReplayFast.packedGroup 6 0x2c23784070162096c26a8b7e80cf0fbc562806689ab05342378ee70a82152c26a4385870a34e2306c38d151d06865658b6881f3007c005805b01f211bc50588cc81f3002c02d80bd0c1a002c0d0805b08de101c00f80f90a21209e1418d3a835306a43c4c29b13911836005825b0342016c22a84ab09420c4c00f82530786156601489eb1466063a288c4111c560ebc46641a18016016c22a84f7038e2dfa07cc1e11c7d016e005805b04f602c446b85110d5a03e41fe831b07fe164c0d083dd042506862a5870281f3016c00585110d5a096c12e825f078618342c3840102ca16440d083dd0ab2093c0cc81b101f22ce20d0c05b04b6007c288860d0b0e002c356827b016201e41e183dd09e2051c7158165098e132c40f848b01ee047c5a2816d03421c3e1c688128c1b37dc22e45118016016c13d80b1003e235c28883ff065a2332288c01f00b6097c12e81f1001614442c3860d02ca0f6c0a38e2b0e1e209c0e98367099a2ebc3c483611611209e02d85110b0e002c0b2860d07b6096c38781471c5609ec058801f00f20f0c0db84cb039a03dc1848b4510130e344e6470f89ee13b41b38bc906b6365a288c45d0bca144223fcb4d08fe2542288c05b001609ec058801f07f6164c1f085111c5628d2288c25f12a911fe06880679f262cc202dc067152e016a1dccbe116dd016e033800b0d5a007c5f0805b0772007c005845d080a02c473d43b99bee019a047ca551469019e12d806707862ef2046c2790809019e00f845d0bca019c041c9c50619019e00f845d00cb1794129401f8016023c13d80b104be1c3c12d808d003e11bc0338455119206645c7401f8016023c13d80b10e1e023403285910a42019c00f807386260c341e282c30441019e12d8587080213dc288401f811e097c12d800b011a0664387801f1c56147a00fc08f0e1e002c13d83fd00ca0854058852100e6097c12d808d03320f6c1e1825d03ea11fc298801f071a213c39a88271096204c01fc5690855007e404819f035e2ddc5818b2715ee2dd41c583b9003e020c01f806690131b6c4e48b8316b111fe047800b00ca023412d830904f611742c283fd042a02c4290807304be066438783db078620244ef812d031e0e34426884908fe212a4efc19f0096295a404c9df17722a442638b5901aa2022548cacf16bd277e184804b164a03445a1406584be09744ef827b016201cc0328dbc94ab38ac2084a41889a290250ac32d11ad271e2c2845c811f023c0058703049a05cc715808d12ab096c0cc851e8d130fec2c9451191be1fba047c70302e6002c046824d0436023c773851104b606645f587ee8a23161422e84ed086b2ebc0b2c44d1429033623a83b4811f086c126800b011a13dc2c3808f07f2164a047c1e10016093410d808d09ee161c22a83e1075e05cc245825b03320f0c2c9853107f6023c184838d037e05940668a551392149c4e54165833a10d41ea8164870b2dec1ad8d30811f0f0c2e1400b80161a24307800b870a023c005851104ba09ec0eb81cd1cce132c26480130062211c6d88eff1385211e28d8c148aa70cc419b831d14de39ca288c08f02f2179422d8afb1cce01721c2c08f00160e1445d827b1cce004c1a0824f0bca116c0a383e113c60f7a1c2c511011e071c0bc824f15f60e140a0845b07c2084c1a08017016a01721c2c3850a231794047449b89362ddc1af8d2c89370d941ab8b70811f282404743d795122a4455c849b15d9023e04783d7001609742a943d787ae375412f800b011e093412e84d183d619e21ebc25f011e002c28b8e95062609742a281eb0a21023e1eb808f09a10f5e27b808f8b0e11640a0808e8317066426b408f811e161400588bb04f6399c01880130b0e11644f1842515f6097412f825b061e0c4c0cc82e31716131c0c5837f14c62c745af838b033e209c425873511a2211a001cb61164a2d045a18b0100062d8a047c25d07ad000e04780f5000522de5d58bc11769151e63a89c687af0f5c2c284d1868a116c2768ba487af0f5c6ea800b1a3e13dc2c38459094e096c7438fbf1ce2135c715851487af2bec44e817b1cce170a005c8b7001600de6dd827a801722dc01b800b035b093c27881d6801709740058dd50359002e01b88b704b6097c1eb819900150f5e0f983d6835b06b42c2838588b60e12005c8b7035a161401b825f03e20d1422d895509a2084c71082131c560d9c01283af001601c21b3cd891b020d9c5d444d18a8e13424aac95509ca2ca45128af1122207740258b88870b2bec07b41ad84ba22dc5dd8587068a2a5412f81f116f2096c01b8afb04f638a40d6890303322e4c3fa829f0fc106b613d8e67002638a445d825b0612152c2a2854f0b2618445a281210b4611c440f838502da0e340d38812834b06b47bf8b65034a34120d6cd1d035a33ba0d0cc0503420d6c687403980720cda5bcc8b704b600dc189827b0a8a184473380131a9d2a5645b80370e1f0f5c161870e916f183c5bc8037152a302c5e588b717fa097c0c080130682084a605cb79179600dc08f830d0a8e096c3704bfd8b0a116a45bcb79116e00da5e7c331028d2f2e5dd8afb177b09e402e4bbb806e13bc22d45a38b4611ea5bcc27915f6170a07cc4d10a4a2ca4441886d0e862214419885510ee12dc07c4acb8a9a3e5a26ac4d50302))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116403286a1034a086412981c70b0906de0968b0a834b002c047810d0232116423c8eb30286318a032c6a108f238745f7825d003207cc56b80648233282c4c1410d801604340d286a108e6050c13d811911e5069600580ab021a3acc350814307123bdc0928c58821b002c047845908ee02bc4c18e8d0b26087c08b409d811e002c22e814308e63acc22d80af024a044a047c587011e2a04005862f021a027419b831b04260e946db410d806a002c0478323060e059404e825b07862a0450786af177a03dc13d809b04ba13dc6128019141e15c423c84d90216164c290851903da06dc05e890303820c2426b8b450a4a26b4501887313b502f65328914813b002c04781a51c020cc2047c00b060e002c047803504b60f0c1f081471c560ebc02e810b01ed023e0058035011e0f7c04e408f80161ef41a2803507b6063401a83db021a164c27b808f006a13dc0058c25003209740a38e2b098e132c0e6824903d602f2086c00b0f7a0d1401a847307b604340c6c367031a0d641ad8bc8831b2efc1b08d96821b00d400581b909ee096c0e383c30626043402e4035831a08cc6fb800b08b6117405788f3006a282c19a831b04b619c463d81991dce0fbc2694233801608cc317818d1cca0cc20d2c47708f20cc20c6c18d1bee002c4c1845a831b0694005818d0b16260c1a28bd318220ee20d2c233001606342c58983068a164c28e830704b6097c7bd83671a7e00940cc81b0811b1394046418d834a08cc0c68b0f09e22f841a041a58466373c0a3418d8466002c29982f91306161c1a285931b9e152c29f851d09e2051c26581a5103e00946878ba91b16355c0c68237010a091a119c00b08ee11cc22c800b04663a9c08683fe846708cc1ffc25b07860172119c1b9001602ac0868e951cf506e612d800b04f60f0c08680f681f314bc4e140bd8a2a148a046c883151a012c1c5405b996a0d6c656401f97320d0c5cd400b8016286c005801f00b6023428b86ad049e3b9c1ee8232811b002c04680bd150203e413d88df11ae0ff419683df042503e607c8702835b2ce407280d7167503e602d81b9017a2a0404688d7019b0c6c26940bd80b6023407c801f001602f413d81d30162033205ec05b011a02f40ea8179003e03e4066c8d7035a38ac06641ad8642133412e8c010a2902f602d8179011a007c05e8e2b11ae03361be83df082102f602d81e102e2023407c80bd003e002c06683df035a1644200845d028230a425841ad94de144a066c519019903e60ba88be817b1614046c05b003e002c0468a8101f202f40d6826104b6097413d83c304be237c1ff88f9086a1c0c26c823b0382135c2928b95095a059407b8309168a141c2b785811c221a743ac87550b5611b2283c9ff0f0e27e450289b3135910d628d82490a1e0a0e26481cc835b023c02d40bd87fa09ec047c1c70e05023602d801f001603e4046808f141e02f420083db0b22051c71584c70a1d023e12f827b0162235c12e845d07f6164c28d808f03822dfa046c0f90016023402d81c716fe117207cc5e500b7007c12d805b02aa145c2978cc880b7002c02d827b04b60f0c00f80f90b0a13b40d683fd02aa06c45208b38835b016c00f80f90b0a13b400581ad017a10d20d6c05b035a007c07c858508ba050444e41ad80b6007c07c858509da002c28d8ee7138e10d207cc4f7001609ec058825f04ba096c2c3815507fa0fec743859311ae023e0338e2b098e07ac28a40678642141c26b405b803e016c033826104be29e41b7406780b6002c00f85171dce023c22e84050162019c7d7867880cf019c770408f9bee016a033c24d0d0a3a5202dc05b107e002c033805b0b0a00ec00f851b1dce271c2768a1502ca0f6c46f8f891791016e033800b04b60f0c00f808f09da03e45f081ad068211bc02d8400835b2f8422e816517920d0433b40f98a363b9c4e381651671023e2c2806784b6007c005806709ee161c04783f91d0d019e12d8067011f05345f08d4f113a047c738830c80cf002c12d83c3003e146c77384f71926164c2c3814d07f6332426383db0916019c5318acf050622dc0ce89b9037d016e5b98410803f002c00f805b08de03e413d80b10b26235c047832d0a4606b407c825b04f6002c00f808f00b611bc2c980b111ae0cb4291831b02aa1fbc1f7c53f09ad023e02d800b08de03e42c9808f0a22074c0e6854b0a62023c1f78e2b09ad0fbe1f78511011e03e40e6805b001611bc2c981d30a96007c13d80b114690a061d780e90bb6323c14182808bb70ebc40443ef811e03e428881cd0476016c005846f0b26074c2a580bd08aa007c12f825d03e2096c1e183c7095628641878e2b098e0b8c01483ef0ab200fe57887dd144e00fc56f45598bc203540708c7118d213f463c45118e06002c02d846f0b26096c28885410a961b82288c01f00b603e400580bd0ab209ec237889d1cf2144402d800b017a115427b455995962dca047c00b00b603e4237859304f602c412d801f0ab205545bf824f0382023a2acc00b00b602f422a846f04be096c1e184ab09420c4c0cc8e6f038215622d3ca1d031d14ee26e8a2b031d0fbe5028a0313ce15d4293853a81f3016c07c8c0d07dd135606a80e98b4e1ecc50b88e3150a07740748c6487df007c07c805b07de00ec3e580710bb50fbe07c805b003e) (ReplayFast.packedGroup 6 0x5ee3c88a24817b15c405e8e61143e1e644d48a24823f002c2278a0f0119023e005825d061209ec4f1808d1cce004c1ef848906fe226c258408d889e11bc15f4083801201b60a0830e8013096c0468df70012023400580830a4217942c384251c2e09740aa808f02f62a04036827b044e026c0ec83e1075e0dcc2df84d7082e10540d482e3023e078412382b5057a0cd43e481330f1d0cd6099878c857b0a6c4d342b5856a0af42b587db053627bc455877c857b0cd4240818e856b0ad41b182d3057a181431c83f71e3e0ca4568436385361dfa15ac29b13a5091e15a8363048e20b21b1c7db02661ce215ac2b5031d091e549886f11a2216a0f0c425048e078219aca9f0f6a26cc55141e183c215dc19a8829105a1f6c4154335866a28041b282b4866b0cd442d41a984f6026c0058587084a385c2bd82f904de0c3c09781a906ea091e1b1824686eb078465182b506ca23fc41643658ad60cd42408739115621d219aca930b9a21ba15ac85b090221620d4c2b503521b6c19a8246835306a41b1c29b066b0cd44d089a70fb6269219ac33507aa1e144f785cd13b10cd64f9877f13ca27a215ac1e10db606a4175883107aa20b20f0c8190e5e206c40a8659101d06a615a83850b2e34f2047c00b0bca05540418e171cce235c572853104f60df41d88702810717941298082811b096c38181a9049a093c047800b0d320234187845f013106a60d4808f00160cfc0f0827b04c20d5c2cf84f707c20cd20f0c1a903c2023c1af83e106c50d7e13c835d83ae132c0e641e18352023c00483e106ba09ec0f0826106ae0ebc18f859f06bd0d760d4808f07c20d741b1c35706bf13dc19a435d84921a0c12e80090352023c1ab8c01075e117c08c81d1898e2cf20d4c08f06b900fe01f8a02811f0024005808f067e14020c5c33f06bd023e004808f08ea39940d4408f8012283c5058f950162109423a8e65001609bc12e835f04be09e4190837d03a200a40f8851f011e0f840e08410811f0f8417c830d0252108c23e80710626008409789110eb6242c46282d31479002612d8009011e062c1b183650016161470b83db067e131c198825d06d2047c18681e11a3e094c653821b0b46164a1b4c89d06cf05ec46b43658bca023a1b1c00b0b0e105c2c285e509961c0c005827b1c2e399c01888bb05f209bc1b183090af60f6c1b3824700960a6c5638365172e2dc415a8b5c848f091c0d781a719d90d9e2bd83db004a02746b08d0d056a34b21b1c00b1c2e09ec733803111760f6c1b1804b048e0a6c560895f06cb0e442a3436387b6009404e8c6f174d0d6673884d68317023c00580090bca097c0c587031c2e0534298847b1d0d05367388584811f0534047800907b6002c1ac833f06be0d8c198833486c7002c19f835f04ba09241ed84c70662300422f88451f8200a41c083d71b3236046a88d9309fa29821afc26104be27521acc35906bb1ccc0054359829a023c005826104be275400983591f7e071c4544359829a002c130825f13aa0fa4047800907b609ec1fd83fd064210440e084d71d2e147a123cb63033e2dda0a6c24702990a060d8825f0331091e004800b048e13dc3f783db09da0d5c202841706b1023e140808f00120f6c005835d04f605e419888d7067e26621aec2790016075c0e684cb0626117c08e841e8503023c0a6c00901f7117c42280fa811f002c0a6828104f605e418688d70252023a140c0b111ae002c19f830d036b04a460f414d8012002c123827b029a05ec27b88d7067e1fba0a6c27b1ca209ec00583db09ee1fbc1ab840509da053420b8dd3036a016c387809d104d091e12f800900162e1419f81a989ee1fba004cdf704b6002204cc12108390236096845f08390026381800907ba11ec2c983310a960cd2032cc01048d0026381824f00160f74126869900ca09ec12e8d1f0352091c1ab824d049e184413d825d080a109468f8dd7001201dc04c828106b22ca40464359819e016a140c70f0b820d646478b2906e90266126825d04f6347c6eb824f0c2202642028425001201dc26c854506b209743c482b305010d6638785c1141a323c2bb8e1106e90d5e54088de848f19e41c041a98d323084090842280cb1c0c127824d0d32184400580b103520c3c090841d07f6164c2a5806483531c0c127824d0d32184400583dd00ee0c24178835706de07bc07b824707f6164c2a0854b03521c3c2ac85c086af0e0c6e98ee107f610821a8c49b103d0d264c1833588be0462199c4731cde122437542bf970e12d207dc4f701f5091e1fe89fa846f35bc1ad8d62831b084c1998119823206341b4835d06c62e9a119c8a50cee0d4452142198fb22b6c51285cd1565007e10c801f06920d6c6b2421f87162b8442842199ac22e5c1a78d5e80b7016c59d41ed888611343df40fb87b607b202bcb07162a0d2407d800700ae03d461d41ed866206320dcc35b069e354a02bcc490692312a010cb0500ae0d6c1a78d531a9600846854057960a238402b80210ded06963f687e90e56283415f87e28233063408c835f06ae2f0a08ccbad06ca3612086c44d088623c204ec09d079e0f54429409d90fa0f44426408f867e307a032cab511ad00de226844910fd00d630780368017002c01a860f04f5002e01a800b0156013201ac00b006a023c04e810d0232)) (q (ReplayFast.packedGroup 6 0x1e6213803f157a00a418f8683146a370c03985da804302c42278abd07fa047c1ef800300f200a200bc0030042109c12e8035002e025c2c381b0812f068400bc017006a097c37c8003028a2e1404b858717e605ea04bc0170df2097c5c28035029a008437c83fd07f602ac228825d0006098406581450916025a055c003028a11746de833f07b6063c014401784ba005c01080ab006a000c2c384270363211417b81450da206a65ce80e119a103ee07b8003157a09e403c83e88157005c0d0407984aa0d7200bc25d0006051403c801704f610140bc826111ae0c6c1f480cb01f5005e054801700f202ac0d4859f15420f720d4cdbb011a11d41ee40ab8152026c00180790042109c0a280ab01d300d407b40ab85ee0514065812b1c2e1b442478a2115aa27e452e80fd0fa501e600185b5002e03a40bc88d703520fb403c83dd00063f8422e80ab039206ec55a40ab828a170c22e8159024604ac20b80aa835309e4074c017004209ec05888d7006a03a20d2ca17139a2a1407e8a3681d33f8413d83fd07f6000c046868308ba0bdc21381450d1e1b440c7818a811b373c73781d6802f097401a808d02f2000c0a280170b8609e4046401791ae005c0ac80cb04f203a2046c003028a09ec130825f13aa023401a80f717e62af2046c0350119067657281c304810236010825f04c202344ea418f882e06061c18320811b000c213827b011a0fec1fe814503020d74190802908360f6a0c0c00304a9025e27982f7031e062c4f5819d09ba2d42046c3fd05ee2af4228841707c20232010c003004205d437c851b04ba00d40a680971cce22ec018822903420bdc0a283e11d42211408c81c106a206940c085c8834b08dc5ce418196a209fc3688181180e0ca466b41a18bca117a0c5c18b01c20344596418b98da03545a4418185fe076a0a6c4f11461025e01086f90162235c01a800304c2051404b8bf3019603da04bc0210df2146c3444021804205e404b811f84ba020e46b83790105025e04b8fe1012e3a8401083db0006025c0bc8079023e05c42a9814d11ae000c0bc8017016a180c0e48584829b11640a28123082e097413c860f00ad025e00181450042047c0bc80971cce03ea04bc09711ae1e54065411f823e145c010817911ae39ac278836f0a5e0c7c1ee8556823f00840bc88d7023e05320bdc017019625320a6c003006a005c065814504f2170a08fc003004205e412e8159028a09e407480fb806a170a074c8d707da01e41ed85b5024604ac50d80ab11be105c20240ab85ee05147b380ab17f230743c382970f5502ae02b832316a217241a68dc680af0bdc02b85c9003d008612e825f09a2008413d8e670056004c001825d04be023e0f582551f820a0c0eb402184f6097412f8b850042145c3e7837d1ba603e2010c27b016201c450d825f170a000c0a28021011e286c13d8003028a2af418080f6811f000c19f825d05ee09ec1f4845107f60ff42c9851907b60236368801e8043286c13d857b004211745ff40218006286c12f827b170a097417b826f03160fa41fd83fd0b260c8428c850b07b6095400f890105620082041c06511ad01fe1c68a170f6629cc2e68a8480e703a41c680c314f501961be8e728083245c57a8a29140a3cfc55c4033844208a428d8192800700d4001400b85e63aca001c25b0006002c0198eb30d420e2419981b68067000c005803300820cfc09e81b5061d01061b38bee806700cc001813d062500ce0018065011a09e41278be111ae00cc0208bda80cb02340a6808f01560f8413c883f04be060401983af1f7e097408f833b17c2347c0ac823b001603ec2c38585084a105c26c84c70a2a0da4097807300fe187c31286630d0e1314041872100c90536046808f01560f8441f8003029a16141a4414d811a3efc12e808f01560f8441f811f1a3e0742032c90f00ca27f203fc36b06da012c04e407380e605340bd83d500fd05ee5458ab0829b2a9c1928a8680e7171c5348072823f0d6420840ab8006002c61281c70b0a1e52047c00308ee02bc4c18a811416222c08b408d800609ec0558bef1d1a002c3ca808d02aa0534572408d8006002c7468bef0bca1e52041c3af071a2a1a039c327065229b2032cab114462bba02cc1411d29002608e8da4800700240a085d300122dfc0048141000500a6567847e800700a4126824f000609e434c85c28007002c0048029049a016418782c100ee093c799825d024a1a642448c2102aa300420e806506ae10946eb81a100060a04387838d053e2152001c07709b2151403989df0096000c0c74073804a28345dc870f043e414426a402980122dfc014800900da0c245b54059889e11bc257402984f2002413d80591b5200a418983c50452146c0394029801201646d4802900163ccc0418309011a13dc27683310502009466d80e11759020e004830f001609ec08e8da500b236a40148f3309ee13b4140808305ea009465680d51759020e2278b4b06362f1a02cc02904be09ec12e800900163ccc041830d0626055417181eb023a38a46d28357169613dc27681b100b204340d2408384a600a6004800b01060924014408384f60c4c08e835f1b4900a600480830612047c047800900160974171827b01363ccc014848902521074212803f017a05ec0d485711cc106a648884dd122d) (ReplayFast.packedGroup 6 0x109c27986d105ee0394505831d1b6e33ec1d28379008203dc2148457011a35bc1ea8aea81ef13cc3ca40e587c2007c0e184d68133026418d8017130602f4048800305ee0cfc1ed80e5084e1794214845701ed03ee5cb80d5193903de36883d71add039600c80e48133026404884ce8133005c04884f301320cc426b81bd1d19039628780a98a2a146c0f54099899e0f6c4c184d703862662048c017015202f404c8c250636260c0728003084e0bdc19f85e50da2024204cc017184a005c05480bd0636260c04c836f1fc2000c21386d105ee0cfc04840998bca03dc00b80a90636260c009845f006a026207bc4c7015102f618f8c248153005c05482fd0179015e51289ff1222015c55940ef8c123b6c61c866707d503962aa8c25019f0de403240bd802e02a423c8e1d0a6102a6054858509e602a205ac321184902a600b80a9017a02d43178331006a08ca05ac62f0a8602d205ec017015218bc1ed80b5806a2f3a058c9db137a28e44d640a9816a02c41b78003002e109c36884f105ee117c0578e8d08ee134c56481bb07ba02a205ac00305ee005c22f845d07b602bc74684771592108c23e80b509a606ec0548b510da229d427080cf167502d621282f70b6606f405483c10da102c600b8c2501620c741ee8035028d02c600b8c25063a260c22c8017184a0c744c185e50e6502ae6598cba81330f7c0c64097973e35a41a78d708123115c214848b10be35d203fcb510da2024404b84e106520fdc31d863d0cce1a7c2c0855f097d01e603c807f156500fe21386d1007d025e368844101231b5c17382e9134100fe01f8af0811f358c6a48a6100f223ac03fc32506522a3203cc327065229ca02bcf3f15e100fe5128e61122100e604788f0805b333c0708b9a804304cc0988a5c802f00d412e800305ee005c010803f007205d437c814d1cce22ec2c38031005a015c07b811b01320d1202bc6d101ee109c226851b00ae36e46df402d8b0e399c0188bb1013622ec17b8123023a04ac2598111005a0f7c11383b52066143403c81a9089a07b42218a4513b6287c07e8aa480f30bdc2e486d1089a2f8c0b6859701c2338a01cc03904f605e446b803f00ba09845f980ca807300845d8803f00723a840018021176200fc17b801700f201fc254811d0242164c20e8345068208cc2a483df1c3a109c368811a811b35b46a484fd1af101fe03f800305ee00842b885bb007e134421384f10da202340868443011f2adc7308a1e811b358c5ce83611aed01fe01f80fa80f3008401f811900fe0474278807880ff00fc08c84f101f501e60018e2904aa025c0bc8e66807f00840018017084a00fc0ba86f91cce22ec009803100f204bc25584a7023a00cc2c98dbd07760e1c21385e500fd01e62f2817511760534212800305ee005c22d8da900ae01e4252801f082e062a03cc42500ae0bdc0c5812b071d015e5a886d109c21de43d48eef0656119a01fc0210006005c01f805704f605c40bc82610036179408e8071094e12ac22d8da511be0bdc0468e1d00f2109c368408d884a16d417b80ab067e007a02bc5e5002e00fc0108e29094e12ac00182f700ae387421386d1119601e61d78dd1003d015e00b803f0042129c25580031c52047409784250662015c7708427070601fa02bc33100060bdc2da842504aa02ac1af801e807f005c01f826100ae3ccc06585c280af00fc130827b02e205e400d8021002e000c22d85c3082e015c1988553058214c43f3904c80af048c20b832100e2015c2528f97073a0f7c7708382807f179401088cb0006008417b8017011a00fc03c801708e214647cb8683076d00fe2dd809b084a000c095809104f20a3c12a80b503ae004c26c808f084e1b4405e803e811b00840468425000616d417b818b01572d4436884e10ef1023622d85bb00060bdc00b8417012209e405a801306fe02ac21386d1003e129404683de81570d4c04740218006005c237802102ea1be42d2825f01622e1407784011542237c1f4875f0b0e02ac7428033047639b410981c109ae149410984d905ee03945a886d10ade11342c08b450d3a193c2d582bb08da272a055c017004203bc37c80b108de100446f83e9015503be01086f90136000c00b846f089e11541fe8abd01de12ac6de8593078a146c2138383071a06943d940ef8006115437c844f157a0bdc0398079884e01e2039c46f1d0d0086010801708de000c2008a0b00e6047409080ef031e164c27a8522831f109c17b817b8da2035e06b811b994203545ce40ef9dc2186a072c0ef01af035c0728b2c81df35bc5ce834f1acd01ce00b802100e602ae3af80f680e7172c00b4021802e11bc00182f7084a113c22a802104f6101c0ac817904c2235c191831b0196170c25580731dc2109c05540738b6a0bdc03980ab8da202a638981bf153a2cb2039c56f01162fc427386bc8043005c22a844f08de000c17b83fd157a0084255811b1c5202a421381ef0da2109c00f8e2b0bb60ebc039860c815338a40018abd1dc2095413c809785ee075c0e68db10996007c4808acf1609008600b8455089e11bc01080031dc2109c17b8abd00f31b440c5402184f2005c22a844f07fa02c405488d700422aa40018427157a0bdc0778079078e12847cb85a70a460e7429d832106ba08ec29e867f031617244808b3f16a1))) (q (q (ReplayFast.packedGroup 6 0x15c40587fd1eae01cc34b869d004e061c2d584b7037e344a0e6c0fd04b60134538826103fa015a098c2ab14e22ecc02b81fd0ace0acc12387df0e5a273c7ab405793ba0acc222880b06561ff2026c0fd009a0aac07e825b04aa03f412d8bb300ae159c34586510b9e10e407180df12ae1d9c080889280af03f45d9825b03fa015c49482ab0dbe25aa02bc0fd04b607f4130805711b604ac098832b0399015e02b80fc84c303f402c825b04bf015c12ac2630319091e1598439100107ce3318ea2839b0aac07c404d8492348c177804d032e0732026c2491d0201344238221002207ca114d007031907f62278c0281fb000c0fe80fd09b62e8a113c8db14fe12e20fec1fd043f000c0f841fd8556087c0fe8693001203f4123820d1a4601cc1718027044e345210fc0090afa0aac07e81fd048e002410f8073004e2fec1918b4b20a608a4708421f8012087c328424780122e8a0fec1fd0467092411941fd801215bc10581fc846f074436e42339c4e348a114cbfb06462d2c113c29f055610e4490421f8ace0a7c07182ab01be1d744448fd31239084e328820d853e0aac60d420b853e0aac222891e83fb15f4328812b053e0aac57c891c81fb2f4c59480e501fa07c20f7cf5703de1a5a0f8c2b3183103f6004857d089a00247ab86970cc607bc2378ee101fa19420f7c1b50ca1025645e809483db102c35841e185ba19a20b4c42d0b0504662ba8168821b043454940fd82320efc07e40d98d2e1a7406c81db8ec62784498408785ba0b3c398401388c2004c1bf808683a30b741678792839311dc74341c38cc607061df8026837f149c27f41bd864a11920ddc7cd0fae2d4c3ea41b98d2224ea0dbc4471d6e0f3c19383bf0902120c1c9831906d506d67a9812a83632fd485381a98a4a297a0d2ca49054a41020d0c57b0e4506760a08a82822f11dc056811682eb00343cb81850ade009c16d81748327050c2398f4e831f0acc5eb418d8e8a15cc16e86d4831304f4541417b888a27720bcc027059e20ba0bac8ed120e23041678fac812b025444b41719982247a05fc0bf041905b61e88398829b225416f876882971d944f08932828f0b7416d8746826b04d4838880482631114095c12b05ba0b6c3a7412b91220b7c3b240f981f21d8a090c56f0a71047e223810d0ea60b6c3b5410d85be043208cc02705ba046208dc44712fd04663ab8026821b0b7444b40fd81f23e3c3b140f985be0b7444740f78c3219ca074c4411f3103960018090817f06ac10540bd8a2e03e205ac433201502c60f283a081531c1404cc2b11245023e04782b31039023e14e808e812f0f5483a409185660024489408f853e2072046c2b30fe1020e55d8d2880ff137445c400984b6002203cc4550b0d01d60dc8afe80cf1124455403986620f6c422845f007101761bf851280af11345d98650808314dc1e3828c804300843d5403f87fa0bd201cc3d700f23602017c02f16320384623402f81ba036c5a4401f884a100200cc0d70956062a00bc01705d60ba45034017933e0b9c4d7400984ba006400482c10032007c00b817902ea11cc13c8075022d007e00182f7002e006423980091dc2109c7468fa705823f8455486d1003e0cc422d8345011d007e00b801908e6002477082c107063a3419880b5067e309200ec7130e11002612e8017184a098400480cb0032179400b8473005e007417d845b006a017200ec02f003a0064004801704f6134c0dd801e805f005c0578261001200642f2813f0196116c074401d802e3094279826100060bdc00480170196007405e831b0996131c4c1834508b62d1401782f7084e1b44501876f140900be12f80a9199100760048019002e007413d81c9003f0984065813f0b85007613080090196000c27982f7002e026c057845b003a135c0e1801f084e05ea00fcfa9008100762798009002e02bc22d82610196000c17b801d084e1b4401a80d6803b132400b84f309b2002400c8003033613e413080cb015e09e404d825f08e6387417b845b068a15c4198832100fe00746928d491ace358c6508d0902960d0c03c89bf03fa10647698bf08013097400b8c25002e0064004824117e614c400f8013023e14641be8f9700f9007e19f82411e0e11cc1988e970641002600b8c2500ae000c00c8f33002e3c1c26c825f05ee11cc009833f17e6135c0ce87e7084a062413d809b0012019c7d48cb1084e1b440c58fa9084e1b4417b80bf024604ac08a801f06420c8c1d38099012e16543688571007e00e40588f530bfa0a1a00fc31d005e007a033c09b1e66010619883df05ee010202bc019002e131c2648c2500263c1c239805700ce122421140678246047408a853100de020a02bc33108e60c841c180670b25010603f801e8033097400b8c2501ca010404880f70032064c66a4019802e010404880e501ee006418d84ce803300640f88003084e0bdc4c18fe10da2015c120842908ae358c0468d4881ef145c287831f099d03962788040811b0ca404640999ad635cc1a78ba0811b2adc4cb8a1e8083024404682410132005c0018fa9084e0bdc2f286d1099e02f418d8555130610a422b804100ae13746bb408d8132005c00180911f52109c17b84f30da2039405e831b067e15544c1842908ae0de402b808d1ac60ca455b40e58006005c04880991f52) (ReplayFast.packedGroup 6 0xaac0a583d10029018e0028049889a03e47ab86970d3a1a7c33186190c46197415581b70295001603d8005182207c2002c00519262e8c516844d048d001603d800502863acc18382e3084a0124529828e809301ec0028307084a1a8411d8eb305c62e8c5aa8f56802b42647ab400580f604f403d80630a3200141918479025600547ab86970cc612fc2b184c50d2a2844324863700f601ac13a80490c5629340d48ec911cd01ae324863700f603941f98049149a2242031c005064628b40958430800b01ec074806300f611e4002801581da0242002c07b01d211e40958ba3026a0c2c00a806b0226039c5d1823b019e15bc28c85810d2e1a742d5853d078e0aac0024015847615bc28c807b08f204ac2c0869d0b5611b429e8525078e0edc851801503d62cca09ac07b01d211e41718135019e04ac70c85251f8104d60f581250ab903a603d800d026a3a9c074413580f604ac189823b02ea1942074c13502e215bc7d68bd7053a2462072c6370526163435d4093815a01aa044c09312b1012649c8933009224da031c4791dc10016324863700f611e419b80e9075a0dcc75781c280030e5469486451d222d4c1768481011208c412285ed0bde0004002862700c60dec64f409184d6429203dc4e100f602441cb807b889a000c072807b08ea36f4109407b80f6087a086c73905a620aa079c441010101ee03d8009041501ee08680091eae1a5c34f86370c9219740a681b5028e0a4c013807b0f3603ca0dacf570d2e00243288bd3036905367ab869d021a0024072814d03de14845d181c18b5e28b20a6c0e508e23d5c34b80090a3a0f647fc8525051a28b2086c00903be0434095c57b0e4904360ef81c101ca1464004819b1eae1a5c34a864914220894328814d021a04ac1f281a8844b09240f3869100ca076a0efc0e5001236a410581ee83830024119820b1eae1a5c0c68a2e82e305c4149890480f70024013819b05f215bc7ab82050d2e1a7434a81870b56284474781c10b720614719822f00f6077a0e0c009004e15bc688896e828f00240e089f718be051c11282dd055e1dfa0a3c56f028e089c4538fad11590706004856f01ca15a47ab82291c221a7429081c10b5e009c16e8782848f3d5c34a8a110ade3b945238184845300242b78f571c221a5c0a3875d19a62222112c0e50a4215bc2b486510c1227dc2d78224844f15bc2dc822593ea3eb44eb420d8ad2059c6d641db84d6184a0e8c5030a4a2422074c97f01d225a20e6c3d51899070e7a989668353310c0d48f48829b053416e814d05b61d420e0cc5b125503ce3b8898512de263421e863f1e2603cc76540e581ca00240e0800303850706270857b01ca0024009815903820a542db825d0b61070e0e182990f49070e84e89ae81d30ca407441c1800603920dfc6630a7106ee47d8f2281cb0aac072814b853e2472072c56f00260564193844d011502662b78327088e022a009c0e500261eec04c825b029506e64a382dd0f3d052e009814b0132098c36c414b81ca004c2bd814b128505b6155894a8297113415d40e584b6026600980e50131046e030871481cb004c2bd80d980120e6a009c0d90026039412d8a708027036408d80e504b6004c15987fd05ba1cd2009c2b3002501363b282d31265004e0b680e51766096c08d80d9009a052c61781b905ba021c138874100260f4c555873e8373096c39682d304c61fe20b6c0e504b6046c5e982548297201416e873a823f256c154884c8237036402680e504b6046c5d984470ca1046e15982ab1009039606c80e503e103e6155905481b303e45d980d9001215f207cc0d900122abc08d80f912ba0b743d6411b809a002406c84470f9a0b744c440f981b200245578929049207d40cd804d05f23d5c34e86950b56284407c811b0dea264c3b686f3045e0b4c0dc80268237074416e8013037503e606c8009155e2f4c49440d981b215fc155811f01f203642258009009a256c4c6811b093e004c01384b70a4e17fa08dc00912b6159c34585a90c6619fc08d87a100be211c013411f855603e402680d90012047c2258009009a159c34586330336256c5498897131a018408dc95b064e05b207ec0e301be040a07ccbd301b20024026811f0556002402680fd01f2256a07ec0d9009a15bc0048567200a0b8c766811a81f300242b386090cce04c40e040d9965208940cd804d05f23d5c34e86950b56284406c82cf05ba0b6c54980fd029603e43d886c70d8a1e2c11780130f5d052e7ab869f0cba1a54508869d0b5615bc004819b11b61afc360874d157e34a432282ed026e3fb207ec22501b20b7416780fd0f16401c7c740fd809a066c11280d905ba2a4c07ccf570d3e197434e86230d2e186433181b681b33d5c34a8a110d3a16ac34b82250012066c17c85670296036407c86ed0dde25840ed81f5045e004c01340d982963d5c34f865d0d2a284434e85ab0d2e18642b782250012066c02682f90ace06fc0fa8249038613e407e8691108e127c06c805f1a520e5432283d3157e14ac64f839901121204122831706f6189c2f741bf9eae1a7c32e869d0c461a5c30c86630012066c0db810c82972f4c112800904520832098c51709e22d3a07ec009044d015e2b385810d2e052c61381da809b0aac07e825b009a09840988a71176607342b782b3048e)) (q (ReplayFast.packedGroup 6 0x1f02066c265032e2f442008267019a006a072c2a3148a1bc452840e38cde291206fc00900161c9c26e816501be038c15188b912e1038e03f8a4481bf0024005872709ba11740b28265032e15a406f8bd10802100c13380b300c61fcc02e831b1c8a3c6206fc47508ee0f6c02e81451da633741828020819f059c0dd40c18ad2371c35582750c5a18e41fa40b987a205aa026c6e5009902563a5894105ba1e6201ec3290079024e049889f05a22502049c2db059e2312044c3d5092e423c29b401f832e007a042c5750906425474540818ad23b6c13a80ee807b13741ea8f5521b210ec30f86570cfe0ef41b8849d0a7a00f404283031fd901961ea8aaa80bb2a244868aec8047263c4a9897d073e2502009c23b040d002e01180030016004c02e8023084a0c1c2b482ab01c6037c222876512ce118c131893280270174011800b084a0c1c2b4802b04c60aac07180df08721d9c4b984631269002e02e802300262ecc005806480bb008c001805c80cb0954328405d889a004c5d9805d04c6063c328405d8046004c5d9805d0ade3d5c34f865d0556225c44a8ecb090204bc75388d880bb098c1558bb31eae1a7c32e869514221a5c01182f9002609f43288a4d012a24dc37386e918863b2c1de8481026e1acc11c85bc80af059c021c5690e21008e12d8022805730c467f82670165008e226801317663d5c34b8263081e28ba00fc4f116f9004e12d802b003e002c011801313ba00ac5e980f31766010c5168445048d010e0118013003e2ecc131804308e23a1a021c9dd088a015a009c02b17a6008c079801f176601cc5168ee70a42004c0ac8f230cc60482011c02b0492008a00fc02b1766024c124801f00ba1484021405d8056024c124801f02f601745e980f304762ecc0218f5708f201bc34e85ab0a7a04f41e38089076d007e01580930492017423b8bd301e608ec5d981c9145a12dc293818508da007c0f9867e80bb00ac049824900ca01740bd89dd17660202032c5210436004a02ec02b17a6024c12480f300ba004c23a859b0171017611d8bb319b219ec1088065084a09940c28183145a0adc02e402380462f3205cc2670182234a049c02b01230bcc1864065880a00ec314404186522182015c023176615ec15080650056065c0458c3102ee187459781d308820ca42ef8d89019e14842388a6a805701942bd82a100462ecc0728447032e045c3a483d5011605dc0e981cf005608ec29e867f1eaa187415b80408117065c55a88d28083010423b857b0542008c0728bb3032e111c08b874907aa250c1ed83271b2e36145718b2f017203da020c57b0542008c0cb80410116074c59a802b056d022e5d9802301ca15ec1508197088e045c3a4815904c6024a032c57b0542008c5d98197089a019430e845b0652362459781770d5e134a032cbb3004611342bd82a1032e049c237813502b2051c09f89430a4215bc102808b145a0c8c0328090827f008c2bd82a1024e065c09a8159089a15bc34d4135965e074c59a802b0321049e2bd82a100462ecc2b480e5034a065c08b874908ba0f546cb83db19f604d208bc57b0542092c5be81cf05ae28b207bcb370c2501a6034811680af15bc15580568047096c07b80230af62f74150411f8dc61aca07bc0230af613da021c17b1eae1a5c31b866313ba15bc57c80431c2209c457e40f385662c6a021c9dd023e3eb4260856307e209cc57e4023829a010c01180091766033c07b80f30c3903de2278c311542234a067c0090af6250c32f83550c39010e02180230133032404c40c181660fb204cc2f31531010e00480430342039430e84f100122ecc3a48f551811010e278800900861484072844717661d247ab8c9303821a72049c6d91475010e004857b01ca250c27880091766008c20580430e91011e7a3837080870c9c02383cf088e15bc7ab84810c2a125434b831901ed010600981590af6039404c89428047052c0608be7018205d40a580230086008c004844d018205d40a58bb30e92010411d8f570d3a16ac09380ce8083002430e823502b215bc54d402389e200242268bb3029603040ba85211eae1a742d5869700de11e43a48197008228b466485250a6e04fc1e38023012503060a5817500de1484004857b08ba03041248c151e8a05bc0bb8063032b00547b940c1889a052c0ba852100120394060861d09e200245d98749032e43647aa85250d2e33242c08a2d0ac21c1a0bac14b02ea2f9c004857b128613c40048327089a2ecc3a4819707a215bc30a8a7d145a149428d8cc882eb052c0ba8189849206220bac57b0012250c07286e3008d010e125804282e30c2c0b6c11d1531052e0a5814d85e6348a0a5c009028d01062938040828f11345d982630db2194209ac0090af611342948bb301ca0f54678852d1bbe120c0dc412b9ea61e72032c47500ca0cb41be82170769041e856802681f311bc77040e98b4224ba072c2b102d9033e0048209027e022603784791dea022408a409395423bd404980a70fe6184c0f28ad6804711e41db80231d0502465c0861280d706540834049800600162708004802b01bc28c8c1508f204f44e0400580f6001400a86a1049207c200ac0150091018e55087f2802b01ec00281f1027a11e40378115024a1c7a002c07b000a07c403186a1060e19c411d84251746) (ReplayFast.packedGroup 6 0x1f612d858509b2161c22a84251e66007c0438bd501de01f40b0804d07ca233c19480850f8e3e1a026c2a70099021e2c3858509b211542128f3304c606342b488b900ff01fc153896680ff0a9c3b28933176e2592020c25b007a161c22a8425003e024403f849317aa162403e804107ca1c1c01382a3108101fe01e858509b2161c22a84251e66007c131856900fe15a445c8087021a20043968bb70ff102462c284d90b0e1154212801f01222f5402088c31171024600f85870b0a136422a84251e66098c6178569117201fe42c873710ae2edc414407d80fa0a9c156894880fb20ec1518802808301043ff406587aa120c08c8a4711ed00f612d803c80830a8c41b403d9bee019404881f5003e010409c8589007a139403e82a70ca901f615390bb009b0ab44a2403d8b1204e4093815f054600f43ff404180ca024400f85850b0e13642128263008201340a582a712d20ca47a9804b0c3e01fc1b8849f078e0f444ad852115b201bc23c8cf7004d013600f858509b2161c212826300820a9c1318587084a161426c804d12de0ca402588b909723d4c30f8371037a0f1c4b0807d06e602ec4c2404d8b0a13642c38425027e098c85d8bd5009902061948f550c3e08ac1b840418082201442d882d01460ca41678eda808307d402087ff101600f6366803d00fd010607b886100822f9404040f783ea04fc16788290d9e00f2032c25b1bee0192042c2ad128d01966a6809100ca007c09c8589010a385c00f8589027203dc13182ad054e0f544a3892f02320ae4830894881ef007c2c481390ad20a9c156894707aa23a2042cd4d04c6007c2b48e1701ee1fec40087f9059a021207bc0f705aa1e9a07bc68b0cba0a8c41c83d52025019600f85850b0e13642128263028e019407b814b854e263207bc065003e161426c8587084a385c13181470ad20a9c4bd816d17aa12e2032c01f0b0a13642c384251c2e098c0a38065029603dc24f84771d0e0a9c4ba80270aea06fc79140f7a15a371c1538027064e03da0a5ce170ad205640b181ab035e25d42ba814b093e11dc7438027096e14e41e58663030e256c1628f5e8297385c4ba85750b523b4c29c83d1004e03de649895a80cb385c131801f0b0a13642c38425028e05d415383d500ca009c649814b07b6122c825823b034603dc69c417582c606ac0a5d04b11ed051e70b8569028e21f44358be502d9051e0a3814b100a20b416790ad1b8e21ec1938c931099052e70b8569029620043fc806502da0b4c0bc81c90e59052e2b481750a36052c032817882eb04fc73b808682db120c2ba8e8b1c8e38da0a3ce170ad2051c4028867105a15d439484990c6216ac29c887b0a36324c42683270361051e70b814682970f543db86fd1da5051e09f827110021fe440183d502320ae4830413f8ad222bc097831304761c6a093c83710860ca47aa84dd008f187c32b80468123096c6fb809081df0ab4153888c8123007c0488127027e03bc156814681df230c0a580ef02bf0a8c32a40ef8ad20a8c07787fe82971fec2ea8836827f02440938e17027e0ab409f801f028f05fc2c48259054e012c446823f00a62d6a09fc01f0272230c224801f0b1204e409f8a2f079904fe2b4883907aa171441d413982720ab4153894a82732014151883c826b0ab41538760824f37dc048825b003e1bec0af8589054604e415687df09ba11243c040c981920b92077c32901dd03fe07f8b4301aa319a090cc0f0b85045e6fb825281ef0a2418640919bee0242074c0e901ed03fe06880e1164903de5c6896d16ad03a60d5819f035e2db2048c091003e094a045c1ff05f5007e00f8009001603a42f280f704c6022a07bc2cd059e254a079c4dd1345019626e806481d73eec04982ef1d663cec3b940e98bca007c0748263001600240c4809481d3007c2f28009001603961318092819317e42f985e71c76083c07f8a58813309240ce401f803e02640a085d28133007c5ea8099003e002c2f280090b5a02dc072884508be313c06483291db50396179816c81932ab409987be8133179400f8099049e065c27881f88133007c00580c90132099423a845d15422f4446340e381b63822064c2f31532032406f40ad88ee02b449e8c2281bf122c42f83db00ba059422e8d948057002401540cd867e0df41968320808f110c1ea8046803f179400f4023885e37ea00fc00b0012007c071800b00120ca433284430ac9007e0118355003d008e0058009004615d40cb85690cca1aac24383e71d56190c35482e30a4a0a2c20984d681171684509402392fa0a8c528402195421fcc19780ad0811007e0058009004615a401080df019a1aac316863904c6002c004801f06ee022c07289530bb22912072c5690b420a8c1738e61113d037e1318021019a002c00484f1003e022c1bb84b7004615a435586a50b1e17dc71d85eb01be03a44a9889f05ce04e480188dd0c2e0f1c7f28f1481bf12dc1518a1311aa130c07584770a51022e2788d1902ee022a066c2630012002c39380230012066c005856907aa03348018952819b11241ea84dd0ad20a8c385870d1426126478c8ed30f6e195c1de8231026e036c02b85ec8047167452e402184c6008400580090ad21a9450880e50045008606f845d02ca13c40058569019a11dc245885f028a337c01082ff1f06)))) (q (q (q (ReplayFast.packedGroup 6 0x1a205ec069018201a405f80bd00d2111c07b40bb8176257207bc00b17663d5c34f865d1d4e0aac0978ecb1301033e44082a9132502f603480bd00161c62034c06900162b9c0058069018e01a400580cf132903966f58f1e819f01a40058883019e01a4068c00b14cd033e03480bd0016244456d8af305b61124240856d0f85031e1538994817b02f406380c98016138a063c0bd00d2002c57340c1801629c205fc00b0f7502f60348a3f0016098c44c83d50a5a1a2c32e8449092e120456d40bb85562a32059c00b09f501a600580690bca13ea04bc9770546292a048c9890546296a044c807110221a42b683d50b8a21c2034c5e505e601a203ec07d14c5021e2b6880680fb067c0d38b5e80d3045c186405993120a9c43c40418ad615b44b5403d91f20eca01bc0d11655002e12d800a803f07642938a7680273eec79d400b807a007c0058041101a1394034801f007a0a8401b805900d2010401b801304c6002c01e801f101a227c0b0817f0542250403e802711ba081c11d81a30d4202dc2d68c571b62315203ec03d001625c400f880d017a0cec221832900963d4c30f836c8027002c01e801f0082203444f816100d20a84131894100fa021c0098026810f00f400580410ee601a4237889f003e0a84075880d006e01f401388dd096e3214330866b0ca617ac28280bf06e601844b1851d0bad01f6034846f1dc200da034c00b007a007c020880d09ca00f400f82a1006e2f7401e80410016263c0348971087e039445c4069801600f400f8041101a227c0b0803700d211dc4c880931dc2041a034c263001600f43b98fbb003e203444f8161020e300433c4041806e007c01e82a1001601f402082a717a603ac3fa81670122218c051808717a613640348263110a0224419406997a6136428b80690b263ffc254855080d31364034409197a6136407c8263110a20cc5ea80898fea077425b81670e86027c17285f90bce19b408d867d10a901a633c8db116f9010603e8037003e00f4150805900fa00dc15380408027004c35040418016007c01e82a102fe010403440878d4211cc0a18eb304763ffc064406990c6028c3fa80eb00ad010601e801f00161fd40b3846f00d21d0c020808880d31fd407c826300d101f601b801f007a0a84005807d17a60a9c3fa808510c501f600f803d054200dc0058bd3054e21fc3fa807d0e8611dc4c88ee11066221403fc1dd05b615a47308a47041901f604f813303c20184356885480d322140678832809b0b6c02b4037803e00f4150800b00fa00dc274804d060e01a44b880b70b5a13dc2218c6080d301f400f803d05420134183800b006e266c274806900e6009c04385390aea01fc0e240878ee615a413189e1128101a6026803700fa002c01e899b003e203444f82a101d613a411f846f0ad23b4c1e384ac809b002c01e80371336007c40684e9010e01344b8843f21750136005803d006e007c406808709d201f402681ab036613dc2248d17009e2f22028c48102a50136005803d006e007c40680871336013427484f7089201a447288f6809b002c01e80371336007c406808700fa05fc44f8161047e01344b8843f04a63412026c00b007a00dc4cd801f101a227c11f816109d201f4026847704ca1004010832300ba05aa026c80d113e021c2b4877305be025a01bc2a700fa007c01e82a1001615a40288037060e1d0c16e804d10c60ca427680c0809b0c1c026807f97da07f2026c74310da098c4198bb710ed00de01e801f001621fc44380370099014601e801f00161fd40b382db00a217544314051803e002c01e807d054201fc183809119fe30c402880b309da13dc06381ac81231fd40bf84ed02ce13dc5208d1680ff00f400f800b0fea059c0bf807d007a007c27684f7006e345a03ec01f007a0a8400580bb0122137c03e80f712e213dc194804b17aa02dc2d68c5d1c362c8203ec0bb001600f404884df003e01f421284f701ee012c03f8073004e12dc1e58bed12c501fe26f817f00fe227a07bc2a70177109400f803d0016203405d8863014613b419488771e3e1594077c63b04e22192064c83305c6032205dc03d003e002c44382a100fa15a4237844f09da13dc43680bb1d0e22142ba84b70a721a341f388768177007c01e82a1001605fc40687f502ce022407580ba8113050c0298089198d02ee40687f50e86027c02b408981c22d9a03ec03d00fa117a042c16705b6175203ec425003e00f400584ed09ee117403e808701220214034c03d00160a9c1ea8569130e120404486a70a4a0904469826300d20252048c2a713350216005801f007a13dc276808500f9021e153898e810b05fc153889f009601fe0b0805316cd01f601e801f084a002c406888710fe013643b83d50ad2120435382cf04c620ca020c6a10a96164a01ec58509de096c01e80410b0e11542128f33003e013403e858904c62f5404281f707e218d432382a7130a25ec49f85f50ee101f601e8f33008201f402680850b0e161426c8455084a01fc04384930e0e0a9c0134087810a04d445c8b2305b206e409586d907461c1c2ba86b70b32074438e407f807a3ccc020804d010a2f5403f408587ca0f8c153897280ff01f42c284d90b0e109445c82630b0e109438386cb1d0e129c2e9404d807a161c22a8f330ad201341318bd500fd) (ReplayFast.packedGroup 6 0x33fc05f85df007e183c060800100d601843518d230492088442382c280b7001c4f6800f00f6017401580bf00e601dc02d4073800e27b4007807b00ba01cc015407782820312039c0c713da000403b8291140a01cc4ff4077818e27b44ca899b00e713740a0830f025227aa038c47100023874160844300e20a44013899b01e62652038ca03140a03cc4ff405b80021a8c060807700d6018402d406b800219d44b1405b8b9600fe2d68be8805700040f888fd000207c4048400f800e27b4001805c800f0254001807b017e161404a80c905220a6c4be880d0186001c44f80c51a4609245e9811d1336003c039843705c615e44cd80271dca1ae432180d0801f25c42d680b7085a30b461a8c370a6a12ac6194007819201ec2c2829112fa02fc060800712e217a44be8487130d001e0fa80c900f61614148897d01860a6c40680bf018203644ca800f0ab6266c015800703ea000426e80eb193602f40fd8c9719263762015ce2f03aa01ac0eb400f817e02542c280c9052201ec4be8437132a030c14d880d0002093c4cd803f0d0638bc038802b001e0cbc06584dd00b500fe2c280c9052201ec04a829b101a093c4cd899512fa030c0008007007e1d7c26e8cb6807f1614064829100f6025414d880d049e266c4ca897d018602fc060800109ba03ac01f8c3701b6050463b403f817e00fc6dd805b095627aa075c123023a2af42f88c3f01ea314a003c0c900f61614148897d0186000426e8bf715862af458880dd000d03662c2807b01920a4405f80c112c601844ca8a3f05be25f459f868b0c82173c07e80d182b6261a064c07b017e16140608095000224b404f82a7104603244ff8001125a279c0f680cf0d460b7402b40cf85ba15b40008d2317a601cc1718a050da6280a064c00100f6161449680bf01820b744f386f113b5031e127855a80f7031c14f82ab017e000403d8926818f000c04a40c181820a4414f829b0ee600243a140c180021e1c15582b30eba002439740a18142027c48f40bf812a3acc05f812d0dd502fe05f8eb302862c3444e81250c020f7a05fceb3028611cc5f3812d024a1bac08a81930752164a04ac58500bb025402e40bd990e080c64d408f8012023a05dc58700f102ce1a38592815738a4018810b078a182c1fd8e66815315dc1758ecc814b2ba44e8408f8002023a041c3d505da020c34080e10c420dc204cc97100020a444ed4095801201e2008c01118250016502800513f9004e0098fbb0ee502464118291101902263c388b50202273203cc001015101a669081a7172d0176000839a80b303643824051940622d400689ad05a226aa020c16702c224b4004882280570e9c0c84023800240ba005c00b0eea293a010c7e1052e1f92005c2430479000612d80210002002c0158f33004500ae000800b004600840008587001601e401584250166098c5ea80c10f7208dc4bc40218002002c27d8bd50002002c27d806917a6002c00080590042098c005805d09da02ac0058041046e194456d8a250fb22acc1f2805080bb002c13182370b0e1ee4060842508d22604153887080430084000800b1c2e008e53880bc80430004005802117be033c0a48bd8804300840058acd00162b9c24187d9132a0b745798a3f004500ae43482a712ed0086000800b09f6000400585850b0e1094131823700b2136404482a7132601944bb400180023f84034800b17a612ea00ac0991d9500060348001002a2f9c0108f33017d005601080011e6602fc00a8bb30016031a00ac021000201a40158f3304920c34177809511de002c0528994800302440058719001600540348bb3033607d4131857b00ba02ec2b784bb05f2113432680c907921a5c34e869f01e218642d5865d0001032611b852c802b002c2b78bb3002a28b4293857b00ba11341ea813a802b01a4005857b0976032464980148193002c2bd805d0ade11341ea8de10c9a120434f865d093a04cc3e240918122179405fc00b097502666fe8f1e8123002c04885e515e62b9c54683d300d2062451f89950fb20b74345865d0266370456d40978c260882048c00b00d2179451f8ae7132a02445598249012e08d40ac85d5059e098c512409780162b9c048800b15ce1f640998cbb04c60862048c00b049202443ec82351e8a05bc6498f728123112457982dd114100860108fe1001612ec0108bd300d1008600580210bca12ea010c021013201a202ec98905562b9a010c069001617940b284bb049200840b882e300ba2ecc08f405d95ce2b3402e81188043002c2f280690976092422e809108f23d1411a814f00420652048c0bf0016024404b82230866002c04b85750122120c3dd8a0104c6179463940c7889a098c11b8650817f0534034c06900161eec0348bd504bd01a605f80690016031c79980bc818f02fc059800b017a01a400585850b0e098c03c8df709b2109444c80c917aa030406382a713262574412876c819301a423881411cfa0c4a063c86902d21cf2060c85d054e25aa05fc00b017e17940688994817f002c03480bf1e66265451f80eb17aa0296799800b0fb200ac55980a50d1618f42218f1f15b502fe03480bf0bca03aa05fc00b017e17944ca40bf801602fc2f28acd0de22aca05fc06917aa098c03c8a3f001601e43ec8acd144a2edc56d40bd818e220a034c0bd0192)) (q (ReplayFast.packedGroup 6 0xf5402a80c100c601c416d80e300ad01562b68098808b003c00982ab0052113c01580450182015404f800c80ab004c000805d0d62033a006c00113fe0034021404580ba00fc0008be70d42050c2ee800d0396071c07f402b8026017416d82dd00e22f9c0604029884a0aac000803f13fe13644ed83291f0203bc45c89fe801f004400087f70bca003c00340118336014c0cd801b002204f400d830f16d6004c00d801106260244014801b06260a6c142803e8053012c187800102520a6c15385871ef200ac024845308aa192c3e8834112b200a2015c3d5079e24ac17e891c8023006c008812100220a6c01f82a70026161c000804b008a1d7426c842508a61154251811d1242247c0478f41005618ec3118d4306d9011614d803f0026047427782a700920a6c00083e114d224aa008c29b007e004c2c38001002202dc1fe83fb012e385c22a804502fa066404580e900fa153c1f0401b8002006a022c0b707f6004c22a80010022066433d8b0f1b7a0f6c228808b07fa015403e8013016e11441fd845501160ff402a8001023a36f458783db008a021403f409788a2000455e805508aa0fec1fe8df707c2022c0144085810a022c2c9809704a6152c2a68410812f164c743824d1b7a0854088853100f602747718bc50a4e170203fc7030109018e70b805d016211dc031813d0225018e04b80a9015e3dc403180a7000201fc1364063815202bc0008add0002025c0548f71015e029c170881100c502a604b8f71016202b481f831b07d1025e11683fd089e11dc7438ad3012e02c4056903f07fa0cfc0c04097815e029c70b800101520bdc0098249012e042c06240a9815e029c70b80a900260924188810b012f00041368add02ae025a058ce1701620414036805c814b029402e40b1816202d4092830c816b11dc38b80a4816311dc38b805c80ff054403f40a99c2e0172052c249002501c60078070814311240e6409985ba3a7a047c0a10ef6028c3ae408b81160d02043c569010d01ae035808f001d002e005823f0186228a04ac07b01270a6c15689ba80eb01d40d181a7165501d659381b31919016e0d18b16806f161c246805b00ea00dc04980e101aa332c08e8c9881273ccc255800101c2037406a8c45157a31aa01bc0751e6600245c88b5b09562d1c000833d019600da03acf33001201d4263809501262d6a04ac35b1a02131c004809389962f846a74091821e04242c9821d068e2272046c4dd064e02e2044c297106901ae000806a810b0004364406b8af601aa02cc00100b1020e000903c80ff146c0584045808a2b3a03dc07b10860a5c03f407b80f601fe000882080f70a44001880a80ef0eac0e3831480e70fe419840498092263c2f2800100e501262bd8989000201240f14073900a0a6c49240238046001a00dd03d0d92006c14d891a80e30004351406d818a004a006c00d116901ae024805c80c72b7419c40418af6004a007c57b001e0172015cb1f081a2c4a00dc2ad0d91003602089fe800f0174003800c80270174006c0030055001e0048995001a001c03680df000201740388073001a001c03680390012266c26e806b131e0f4c1938615004e15a43518f4b0182004c22480830a4a0f6c00d80e70592261c28a848106e611aa00dc26904d611dc056801b20f20cfc1f483fd1b76253a009c477024602b409e88b2800f004c278800680270024006898f00ba01cc80282e3000201c42b4892d0aee004c04c906d198602944c34013931e2644009807a801b0034036800900e211e423a80c100260264836898b130d0036004806d00e601c400680c1130e00244c7800100e21a8c2b48cd30cae11242f1400d80ba003417880ed027a0b2c08984bd022a07a4135903f2146018c066845c80db01cc02e82f100d901ce0008009125a01c44a0809305d615a42bb807f00020024496894100e615a402e8eb3018210ac4c3407380e600240388093128200042b4892d00ee14644c380a90856263c1c480c080ef04b40048001125a01c43518941012601dc4cd82eb0ad215dc02e806b07be0f441938f4b01821bac03fc98f00f73b344c3407780ba04c4039c001001224b44a080710d4615a479e802680e308cc02e4061807e001c2c28291053e0a6c4c7800910fd016e004803f000e0a5c14d8003107900fe0038001007e016c2c289f880b70004155808d00122492028c00113620ab440a403f8b0a000402e803f0092023c007403f80ba000c00089ff0ad2001c015892d007e2814030805100e2016c45a40718ad2000402082db0b52163c32b85fb00e2036c13b405b80ba0004124830b05c6016c17889ac80b70b3c24c858f0cae17ec303807111ea036c0ec82e502b21ad2028c0730002280c29384b70ad2014402d40738056031402e4061800227fc4968569025e01844d684990cae01c600084491d9627c2030c05d027a04bc00089ff007e2814496802b0ad20174060809f05ba18242d4858f0cda195c2e880b50206279c02f805b04920eac50185311c6609040ec81db0441016e00080c1125a027c02686a2807f0004496802b13fe15a402e800717a604c43518a0305b602142c789db0ba23a9c03f812f135a1ab44c88089013e0302007c001009215f2003c00713da003c03d80bf00b636ec67f85ad013201c400389ed001e01ec02e802b1b76) (ReplayFast.packedGroup 5 0x9a015c00100120552013c0090fd61fa401387e08043002417b825103d61b0c010402984ba000c00080090021009e21680e502b5008e70b800e803f002405d400f80d6003c002401b866200ec72d84710a4200f200bc00710360a5c41e40139162062a008c00711610036002800300020024003883b052e2062005c297000a002441b8007853600140cd801300160974003400b8336014a003c0030002001c0cd800d08aa0144008800b002e36a4198801b00962d740cf8b70802f004400580e90006066c6fb82588017001c008819b001a11543d1801702b23ccc0cd80011bee002c19e80ca802f000c000800d1bee024c0ac80110336001c22a805105ee1e8c6d4801b00d2016c5a8808d002d006e19285468017000c00080931e66066c12c803700ea090c0054011833600040aa400d8006066c05d4007801a001c008819b000237dc04a400783360a9c0208006802300340cd80791a9a13ac0cd800100360f5400282ad009626dc2b4801100a209744ce80670eee034c0ae89828037000415689b480230f54275843b0101003e0018058801b000c002c00505220a7c00385e5001a12340028291053e001c00880010b0e109400d800f00f60f5400f8459100211dc06185790bba021c40384dd090612440138e1d1d0e1ff41ed87df02fe3cdc641820111ed007e008800d001e01ec0028291053e001c70b85850ffe1364011880680370014148829f000e37dc00880050522201c008800505221cb4006807b0142196c2d583d500360b1c11d8702801f0014148829f1bee001a006c00505220a7c003801100923ccc00688010b0e1094007864102b6200a007c00505220044006829f000e201c024858708aa1ffc2128f331002018426c86630c6e309c7b08f410ffa009c56c872c801b01840028291053e13cc0034005800a003c00f800d0b0e109401f84d900220004014881b1bee01ec40e8023102a385c032881680530014279803e80473d541948046801b001401f84f3002200140078001007e161c22a800d01463ccc2b684d9102e3c7440e8639119e09c4355401f807e13cc041400d89e62052002c00f055600fc000805d002613c44ff80050052008c01583070182027c00680a500da04bc2b680430d1605642e7810300be211c110801f1405008e014800f05560004009803f13fe017427880050e021bfc26c8011004611241ea80550182011416d8271059e01c455589ad014a280c134869100ee079c28d817700de144c1a58038808b0a8c2b68e090d4e3c64769813701b61214118804d0bd900a600782ab0002004c01f89ff00ba13c4002856d084a00a4022802308ba))) (q (q (ReplayFast.packedGroup 3 0x44009c25d05ed0046000800f00223ccc00480130786009a009c00f002600440b98f3300122af400f8455006a062c00c8da9078a006c00380208027003c0088f3300120cf40658013004f013c00e4013802200240098df88043009407d401382a2004612e800900060004008800f1e6600041e1858704ba000c17b80350012001c0098019003a00847158341063602ac1c683af0112204a010c00f0012000c000803504ba0bdc2c2858708aa001c277801d04ae009c2dd8e67006200cc0104027801e00d4000825d00060bdc00485850b0e1154003801d013613bc009825700563ccc1c4810b0066003426b85090d86) (ReplayFast.packedGroup 2 0x3c01a80190136006c0c5812f001b0054006401b800e048c08e801b05fa02cc0398025172e0384666401b800e01ec1f083d50059006601a800304ba0bdc014802f023a0072007c587001d002e00580508027004c1e18009141200a4008800301ae00740c58145015e1162009c0030025004601480030002)) (q (ReplayFast.packedGroup 1 0x4001825d05ee004c011800700520044004800b002e10fc0078d55028a00d45a480dd0019003e00480110006005c0098023001610fc12e82f70052) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27289 : (runProg 6 (evenMask 217) (s27289,get4 s27289 0) p27289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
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
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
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
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5079,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1087,Z5503,Z1087,Z1087⟩,⟨(R (R Z2183 u105 105) u122 122),Z6937,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3589⟩,⟨⟨(R u7 Z337 7),(R Z5180 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1347 28),(R Z5728 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u63 Z2404 63),Z7209,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3828⟩,⟨⟨(R Z677 u46 46),(R Z5289 u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1614,Z6717,Z1614,Z1614⟩,⟨(R (R Z2741 u54 54) u61 61),Z7514,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4363⟩,⟨⟨(R Z913 u114 114),(R (R Z5391 u109 109) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6818,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R Z3092 u64 64),Z7808,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5099,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1123 u94 94),Z5570,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2240 u123 123),Z6990,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3654⟩,⟨⟨(R u12 Z453 12),Z5208,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u28 Z1405 28),(R Z5764 u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2485,Z7261,Z2485,Z2485⟩,Z3866⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5318,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R Z1706 u105 105) u113 113),Z6746,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u126 Z2818 126),Z7597,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4679 u114 114)⟩,⟨⟨Z973,Z5421,Z973,Z973⟩,⟨Z1957,Z6855,Z1957,Z1957⟩,Z3319,(R Z4983 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5123,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1197,Z5613,Z1197,Z1197⟩,⟨(R u36 Z2256 36),Z7068,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3718⟩,⟨⟨(R u12 Z497 12),Z5231,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1472 u25 25) u61 61),(R Z5793 u109 109),(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨(R Z2582 u54 54),Z7305,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z4055⟩,⟨⟨(R u79 Z794 79),Z5338,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6765,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2908,Z7632,Z2908,Z2908⟩,Z4918⟩,⟨⟨Z1003,Z5455,Z1003,Z1003⟩,⟨(R u7 Z1995 7),Z6875,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3425,Z5027⟩⟩,⟨⟨⟨Z267,Z5154,Z267,Z267⟩,⟨(R u121 (R u89 Z1271 89) 121),(R Z5640 u114 114),(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨Z2306,Z7168,Z2306,Z2306⟩,Z3775⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5264,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1521,(R Z5835 u109 109),Z1521,Z1521⟩,⟨(R u36 Z2680 36),Z7484,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4239⟩,⟨⟨Z877,Z5370,Z877,Z877⟩,⟨(R u36 Z1834 36),Z6800,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u57 Z2940 57),Z7771,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4939⟩,⟨⟨Z1046,(R Z5475 u114 114),Z1046,Z1046⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6893,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3519,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5084,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1099 u54 54),Z5511,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2188 u122 122),Z6950,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3603⟩,⟨⟨(R u7 Z342 7),Z5193,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u89 Z1378 89),Z5736,(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨(R u79 Z2434 79),Z7214,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3832⟩,⟨⟨Z683,Z5295,Z683,Z683⟩,⟨Z1640,Z6722,Z1640,Z1640⟩,⟨Z2749,Z7535,Z2749,Z2749⟩,Z4455⟩,⟨⟨Z917,(R Z5397 u114 114),Z917,Z917⟩,⟨Z1924,Z6825,Z1924,Z1924⟩,⟨(R (R (R Z3121 u92 92) u122 122) u123 123),Z7813,(R (R (R Z3121 u92 92) u122 122) u123 123),(R (R (R Z3121 u92 92) u122 122) u123 123)⟩,Z4966⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5105,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),Z5584,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2244 36),Z7031,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3670⟩,⟨⟨Z476,Z5213,Z476,Z476⟩,⟨(R u28 Z1409 28),Z5770,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2495,Z7266,Z2495,Z2495⟩,Z3875⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5323,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u36 Z1726 36),Z6752,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u63 Z2833 63),Z7604,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4715⟩,⟨⟨(R u28 Z979 28),(R Z5425 u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1966,Z6859,Z1966,Z1966⟩,Z3331,Z4988⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z5139,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1219,Z5618,Z1219,Z1219⟩,⟨(R u36 (R u12 Z2260 12) 36),Z7074,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3735⟩,⟨⟨(R u79 Z538 79),Z5237,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u89 Z1490 89),(R Z5803 u114 114),(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨(R u115 Z2646 115),Z7428,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z4083⟩,⟨⟨(R u1 Z817 1),(R Z5344 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1822 36),Z6784,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2916,Z7656,Z2916,Z2916⟩,Z4923⟩,⟨⟨Z1012,Z5460,Z1012,Z1012⟩,⟨(R u36 Z2035 36),Z6879,(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3449,(R Z5033 u109 109)⟩⟩,⟨⟨⟨Z290,(R Z5159 u114 114),Z290,Z290⟩,⟨(R u121 (R u89 Z1279 89) 121),Z5650,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7190,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3782⟩,⟨⟨Z609,Z5270,Z609,Z609⟩,⟨(R u63 Z1560 63),Z5847,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2684,Z7492,Z2684,Z2684⟩,Z4259⟩,⟨⟨Z883,Z5375,Z883,Z883⟩,⟨(R u36 Z1838 36),Z6805,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7779,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4944 u109 109)⟩,⟨⟨Z1067,(R Z5481 u109 109),Z1067,Z1067⟩,⟨(R u57 Z2102 57),Z6897,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3533,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5089,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,Z5518,Z1103,Z1103⟩,⟨Z2212,Z6957,Z2212,Z2212⟩,Z3613⟩,⟨⟨(R u65 Z415 65),Z5198,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5750,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2461,Z7223,Z2461,Z2461⟩,Z3840⟩,⟨⟨(R Z699 u94 94),(R Z5301 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6729,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2767 u113 113) u125 125),Z7544,(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩,Z4539⟩,⟨⟨(R Z942 u51 51),(R Z5404 u114 114),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1937,Z6834,Z1937,Z1937⟩,⟨(R u126 Z3207 126),Z7828,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4972⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5112,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z5602 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2248,Z7046,Z2248,Z2248⟩,Z3675⟩,⟨⟨Z486,Z5218,Z486,Z486⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5776 u114 114),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R Z2504 u128 128),Z7278,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3879⟩,⟨⟨(R u12 Z770 12),Z5329,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6757,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z7609,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,Z4907⟩,⟨⟨(R u28 Z985 28),Z5433,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1973,Z6864,Z1973,Z1973⟩,Z3372,Z5009⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z5144,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R (R Z1229 u72 72) u87 87),Z5623,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2271,Z7079,Z2271,Z2271⟩,Z3741⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5243,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u62 Z1509 62),(R (R Z5817 u109 109) u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R u115 (R Z2661 u113 113) 115) u123 123),Z7457,(R (R u115 (R Z2661 u113 113) 115) u123 123),(R (R u115 (R Z2661 u113 113) 115) u123 123)⟩,Z4189⟩,⟨⟨(R u89 (R u65 Z845 65) 89),Z5349,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨(R u36 Z1826 36),Z6789,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2925 u128 128),Z7678,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R Z4929 u109 109)⟩,⟨⟨Z1019,(R Z5465 u109 109),Z1019,Z1019⟩,⟨(R u36 Z2042 36),Z6884,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3458,Z5039⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5166 u109 109) u114 114),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u28 Z1299 28),Z5714,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u126 Z2388 126),Z7196,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3805⟩,⟨⟨Z652,Z5275,Z652,Z652⟩,⟨(R u79 Z1582 79),(R Z5858 u114 114),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R u115 Z2699 115),Z7499,(R u115 Z2699 115),(R u115 Z2699 115)⟩,Z4287⟩,⟨⟨Z892,Z5380,Z892,Z892⟩,⟨(R u36 Z1844 36),Z6810,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u57 Z3021 57),Z7788,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4949⟩,⟨⟨(R Z1074 u69 69),(R Z5486 u109 109),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2159 u46 46),Z6909,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3548,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5094 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R Z5545 u114 114),Z1114,Z1114⟩,⟨Z2233,Z6980,Z2233,Z2233⟩,Z3620⟩,⟨⟨(R u89 (R u65 Z430 65) 89),(R Z5202 u114 114),(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R u28 Z1401 28),Z5758,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7243,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3860⟩,⟨⟨(R Z704 u94 94),Z5313,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1672 1),Z6739,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2806 126),Z7569,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4599 u114 114)⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5413,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6849,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7845,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4977⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5118,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),Z5608,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u12 Z2252 12),Z7059,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3710⟩,⟨⟨(R Z490 u76 76),Z5225,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1450,Z5786,Z1450,Z1450⟩,⟨(R u57 Z2515 57),Z7291,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3883⟩,⟨⟨(R u12 Z777 12),Z5333,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6761,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7624,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4913 u109 109)⟩,⟨⟨Z997,Z5439,Z997,Z997⟩,⟨(R u7 Z1981 7),Z6869,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3384,(R Z5015 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5149 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1234 u72 72),(R Z5630 u109 109),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7112,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3760⟩,⟨⟨(R u12 Z557 12),Z5259,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u62 Z1516 62),(R (R Z5825 u109 109) u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2666,Z7465,Z2666,Z2666⟩,Z4215⟩,⟨⟨Z864,(R Z5365 u109 109),Z864,Z864⟩,⟨(R u36 Z1830 36),Z6794,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2930 u128 128),Z7713,(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4934⟩,⟨⟨Z1023,Z5470,Z1023,Z1023⟩,⟨Z2070,Z6888,Z2070,Z2070⟩,Z3500,(R Z5045 u114 114)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5172 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 Z1322 89),(R Z5719 u114 114),(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨(R u126 Z2394 126),Z7201,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3823⟩,⟨⟨Z658,Z5283,Z658,Z658⟩,⟨Z1606,Z6713,Z1606,Z1606⟩,⟨Z2719,Z7507,Z2719,Z2719⟩,Z4299⟩,⟨⟨Z904,Z5386,Z904,Z904⟩,⟨Z1893,Z6814,Z1893,Z1893⟩,⟨(R u57 Z3034 57),Z7793,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4955⟩,⟨⟨Z1078,Z5492,Z1078,Z1078⟩,⟨Z2173,Z6923,Z2173,Z2173⟩,Z3568,Z5074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5080 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,Z5504,Z1088,Z1088⟩,⟨(R (R Z2185 u105 105) u122 122),Z6938,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3591⟩,⟨⟨(R u7 Z338 7),(R Z5181 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1349 28),(R Z5729 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u63 Z2407 63),Z7210,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3829⟩,⟨⟨(R Z678 u46 46),(R Z5290 u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1618 28),Z6718,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7517,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4437 u109 109)⟩,⟨⟨(R Z914 u114 114),(R Z5393 u109 109),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z6821,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R (R (R Z3118 u122 122) u123 123) u128 128),Z7809,(R (R (R Z3118 u122 122) u123 123) u128 128),(R (R (R Z3118 u122 122) u123 123) u128 128)⟩,Z4962⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5100,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u94 94),(R Z5574 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2241 u105 105) u123 123),Z7003,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3656⟩,⟨⟨(R u12 Z456 12),Z5209,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5765 u109 109),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2487,Z7262,Z2487,Z2487⟩,Z3868⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5319 u109 109),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1712,Z6749,Z1712,Z1712⟩,⟨(R Z2821 u114 114),Z7599,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R Z4683 u114 114)⟩,⟨⟨(R u28 Z975 28),Z5422,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1959,Z6856,Z1959,Z1959⟩,Z3322,Z4984⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5124,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1200,Z5614,Z1200,Z1200⟩,⟨(R u36 (R u12 Z2257 12) 36),Z7069,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3719⟩,⟨⟨(R u12 Z503 12),Z5232,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u89 Z1484 89),(R Z5794 u109 109),(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨(R Z2585 u54 54),Z7337,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z4059⟩,⟨⟨Z800,Z5341,Z800,Z800⟩,⟨(R u36 Z1819 36),Z6779,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2910,Z7634,Z2910,Z2910⟩,Z4919⟩,⟨⟨Z1006,(R Z5456 u109 109),Z1006,Z1006⟩,⟨(R u7 Z1996 7),Z6876,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3427,(R Z5029 u109 109)⟩⟩,⟨⟨⟨Z268,Z5155,Z268,Z268⟩,⟨(R u121 (R u89 Z1274 89) 121),(R Z5641 u114 114),(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨Z2310,Z7171,Z2310,Z2310⟩,Z3776⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5266,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1553,(R Z5839 u114 114),Z1553,Z1553⟩,⟨Z2681,Z7485,Z2681,Z2681⟩,Z4243⟩,⟨⟨Z879,Z5371,Z879,Z879⟩,⟨(R u36 Z1835 36),Z6801,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u57 Z2945 57),Z7772,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4941⟩,⟨⟨Z1054,Z5477,Z1054,Z1054⟩,⟨(R u57 Z2086 57),Z6894,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3527,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5085,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1100 u54 54),Z5512,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2189,Z6953,Z2189,Z2189⟩,Z3609⟩,⟨⟨(R u7 Z343 7),Z5194,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5740 u114 114),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z7215,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3833⟩,⟨⟨Z689,Z5296,Z689,Z689⟩,⟨(R (R Z1653 u92 92) u94 94),Z6723,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2755,Z7539,Z2755,Z2755⟩,Z4461⟩,⟨⟨Z938,Z5399,Z938,Z938⟩,⟨Z1925,Z6827,Z1925,Z1925⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7814,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,Z4968⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5107 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),Z5598,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z7038,Z2245,Z2245⟩,Z3671⟩,⟨⟨Z483,(R Z5214 u109 109),Z483,Z483⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5771,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2498,Z7267,Z2498,Z2498⟩,Z3876⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5324,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1729,Z6753,Z1729,Z1729⟩,⟨(R u63 Z2834 63),Z7605,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4904⟩,⟨⟨(R u28 Z981 28),Z5427,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1969,Z6860,Z1969,Z1969⟩,Z3335,Z4989⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z5140 u109 109),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1221,(R Z5619 u114 114),Z1221,Z1221⟩,⟨(R u12 Z2261 12),Z7075,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3737⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5238,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5804 u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u115 Z2649 115),Z7439,(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z4107⟩,⟨⟨(R u1 Z823 1),Z5345,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1823 36),Z6785,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2917,Z7660,Z2917,Z2917⟩,Z4924⟩,⟨⟨Z1015,Z5461,Z1015,Z1015⟩,⟨(R u36 Z2036 36),Z6880,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3451,(R Z5034 u109 109)⟩⟩,⟨⟨⟨Z291,Z5162,Z291,Z291⟩,⟨(R u121 (R u89 Z1280 89) 121),Z5708,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7191,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3783⟩,⟨⟨(R Z621 u15 15),(R Z5271 u114 114),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u63 Z1566 63),Z5848,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u36 Z2685 36),Z7495,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z4263⟩,⟨⟨Z885,(R Z5376 u114 114),Z885,Z885⟩,⟨(R u36 Z1839 36),Z6806,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7781,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4945⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5482 u109 109) u114 114),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2145,Z6898,Z2145,Z2145⟩,Z3534,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5091,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z5519,Z1105,Z1105⟩,⟨Z2215,Z6973,Z2215,Z2215⟩,Z3615⟩,⟨⟨(R u65 Z418 65),Z5199,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1398 28),(R Z5753 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2463,Z7224,Z2463,Z2463⟩,Z3854⟩,⟨⟨(R Z701 u94 94),Z5307,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6731,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2770 u113 113) u125 125),Z7554,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩,Z4543⟩,⟨⟨(R Z943 u51 51),(R Z5405 u114 114),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6835,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7833,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,(R Z4973 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5113,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),Z5604,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2249 12),Z7048,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3677⟩,⟨⟨(R Z487 u76 76),Z5219,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5777 u114 114),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R Z2505 u128 128),Z7280,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3880⟩,⟨⟨(R u12 Z771 12),Z5330,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1760 u100 100),Z6758,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2878,Z7613,Z2878,Z2878⟩,Z4908⟩,⟨⟨(R u28 Z987 28),Z5434,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1974,Z6865,Z1974,Z1974⟩,Z3373,Z5010⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),Z5145,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R (R Z1231 u72 72) u87 87),(R (R Z5626 u109 109) u114 114),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2274,Z7080,Z2274,Z2274⟩,Z3756⟩,⟨⟨(R u12 Z553 12),Z5244,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u62 Z1510 62),(R Z5820 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R u115 (R Z2663 u113 113) 115) u123 123),Z7458,(R (R u115 (R Z2663 u113 113) 115) u123 123),(R (R u115 (R Z2663 u113 113) 115) u123 123)⟩,Z4191⟩,⟨⟨(R u65 Z849 65),Z5350,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1827 36),Z6790,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2926 u128 128),Z7705,(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4930⟩,⟨⟨(R Z1020 u92 92),Z5466,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2044,Z6885,Z2044,Z2044⟩,Z3472,Z5040⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5168 u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 Z1300 28),Z5715,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u126 Z2390 126),Z7198,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3806⟩,⟨⟨Z653,(R Z5277 u109 109),Z653,Z653⟩,⟨(R u79 Z1585 79),(R Z5860 u114 114),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u115 Z2701 115),Z7500,(R u115 Z2701 115),(R u115 Z2701 115)⟩,(R Z4289 u114 114)⟩,⟨⟨Z895,(R Z5382 u109 109),Z895,Z895⟩,⟨Z1871,Z6811,Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z7790,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4950⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5488 u114 114),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2160,Z6911,Z2160,Z2160⟩,Z3563,Z5070⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5095,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1115,Z5547,Z1115,Z1115⟩,⟨(R (R Z2236 u105 105) u123 123),Z6983,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3644⟩,⟨⟨Z440,Z5204,Z440,Z440⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5759,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7246,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3861⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5314,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1689 65),Z6743,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2807 126),Z7576,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4635 u109 109)⟩,⟨⟨Z970,Z5415,Z970,Z970⟩,⟨Z1952,Z6851,Z1952,Z1952⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7847,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,Z4980⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5119 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R Z5609 u109 109),Z1182,Z1182⟩,⟨(R u36 Z2253 36),Z7060,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3712⟩,⟨⟨Z491,Z5226,Z491,Z491⟩,⟨Z1461,(R Z5789 u109 109),Z1461,Z1461⟩,⟨(R u57 Z2516 57),Z7298,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3884⟩,⟨⟨(R Z782 u15 15),(R Z5334 u114 114),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1765,Z6762,Z1765,Z1765⟩,⟨(R (R Z2902 u54 54) u64 64),Z7625,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4914⟩,⟨⟨Z999,Z5440,Z999,Z999⟩,⟨(R u7 Z1986 7),Z6870,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3385,Z5017⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5150,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u89 Z1265 89) 121),(R Z5632 u114 114),(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7148,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3761⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5260 u109 109),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u62 Z1518 62),(R (R Z5826 u109 109) u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2677,Z7466,Z2677,Z2677⟩,(R Z4223 u109 109)⟩,⟨⟨Z868,Z5366,Z868,Z868⟩,⟨(R u36 Z1831 36),Z6795,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u57 Z2933 57),Z7728,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4935⟩,⟨⟨Z1027,Z5471,Z1027,Z1027⟩,⟨(R (R Z2077 u100 100) u103 103),Z6889,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3501,Z5051⟩⟩,⟨⟨⟨(R u7 Z303 7),Z5174,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5723,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2396 u109 109),Z7202,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3825⟩,⟨⟨Z663,(R Z5285 u109 109),Z663,Z663⟩,⟨Z1608,Z6714,Z1608,Z1608⟩,⟨Z2731,Z7508,Z2731,Z2731⟩,Z4303⟩,⟨⟨Z907,Z5387,Z907,Z907⟩,⟨Z1897,Z6815,Z1897,Z1897⟩,⟨Z3071,Z7798,Z3071,Z3071⟩,Z4956⟩,⟨⟨Z1079,(R Z5495 u114 114),Z1079,Z1079⟩,⟨Z2175,Z6924,Z2175,Z2175⟩,Z3570,Z5075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5081,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1093,Z5506,Z1093,Z1093⟩,⟨(R (R Z2186 u105 105) u122 122),Z6939,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3593⟩,⟨⟨(R u7 Z340 7),Z5188,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,(R Z5730 u109 109),Z1358,Z1358⟩,⟨(R u63 Z2409 63),Z7212,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3830⟩,⟨⟨Z679,(R Z5292 u114 114),Z679,Z679⟩,⟨(R u28 Z1623 28),Z6719,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7518,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4439 u109 109)⟩,⟨⟨(R Z915 u114 114),(R Z5394 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1922 u69 69) u109 109),Z6823,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),Z7810,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩,Z4963⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5102,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),(R Z5575 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2242,Z7024,Z2242,Z2242⟩,Z3658⟩,⟨⟨Z459,Z5211,Z459,Z459⟩,⟨(R u28 Z1407 28),(R Z5766 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2491,Z7264,Z2491,Z2491⟩,Z3873⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5320,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u36 Z1723 36),Z6750,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2825,Z7601,Z2825,Z2825⟩,(R Z4687 u114 114)⟩,⟨⟨Z976,(R Z5423 u109 109),Z976,Z976⟩,⟨Z1962,Z6857,Z1962,Z1962⟩,Z3325,(R Z4985 u114 114)⟩⟩,⟨⟨⟨Z141,Z5125,Z141,Z141⟩,⟨Z1203,Z5615,Z1203,Z1203⟩,⟨(R u12 Z2258 12),Z7071,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3722⟩,⟨⟨(R Z519 u15 15),Z5233,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u89 Z1485 89),Z5799,(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨(R Z2586 u54 54),Z7392,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z4077⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5342,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u36 Z1820 36),Z6780,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2911,Z7639,Z2911,Z2911⟩,Z4921⟩,⟨⟨Z1008,Z5457,Z1008,Z1008⟩,⟨(R u7 Z1997 7),Z6877,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3428,(R (R Z5030 u109 109) u114 114)⟩⟩,⟨⟨⟨Z269,(R Z5157 u109 109),Z269,Z269⟩,⟨(R u121 (R u89 Z1276 89) 121),Z5647,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨Z2313,Z7176,Z2313,Z2313⟩,Z3778⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5268,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1554,(R Z5840 u114 114),Z1554,Z1554⟩,⟨(R u36 Z2682 36),Z7489,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z4247⟩,⟨⟨Z880,Z5373,Z880,Z880⟩,⟨(R u36 Z1836 36),Z6802,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u61 61),Z7777,(R (R u57 (R Z2948 u25 25) 57) u61 61),(R (R u57 (R Z2948 u25 25) 57) u61 61)⟩,Z4942⟩,⟨⟨Z1056,Z5478,Z1056,Z1056⟩,⟨(R u57 Z2089 57),Z6895,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3530,Z5060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5086,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1101 u54 54),(R Z5515 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2207,Z6954,Z2207,Z2207⟩,Z3610⟩,⟨⟨(R u7 Z344 7),Z5195,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1395 28),(R Z5741 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2454,Z7216,Z2454,Z2454⟩,Z3835⟩,⟨⟨Z691,(R Z5299 u114 114),Z691,Z691⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6725,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2761,Z7541,Z2761,Z2761⟩,Z4463⟩,⟨⟨(R Z940 u51 51),Z5400,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1928,Z6831,Z1928,Z1928⟩,⟨(R u62 Z3190 62),Z7823,(R u62 Z3190 62),(R u62 Z3190 62)⟩,Z4969⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5108,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),Z5599,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2246 12),Z7042,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3672⟩,⟨⟨Z484,Z5215,Z484,Z484⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5772,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R Z2501 u128 128),Z7270,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3877⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5325,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1743,Z6755,Z1743,Z1743⟩,⟨(R Z2848 u51 51),Z7607,(R Z2848 u51 51),(R Z2848 u51 51)⟩,Z4905⟩,⟨⟨Z982,Z5429,Z982,Z982⟩,⟨Z1971,Z6861,Z1971,Z1971⟩,Z3337,(R Z5006 u114 114)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z5141,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1223,Z5621,Z1223,Z1223⟩,⟨(R u36 (R u12 Z2262 12) 36),Z7077,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3738⟩,⟨⟨(R u12 Z548 12),(R Z5239 u109 109),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u62 Z1504 62),(R Z5805 u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u115 Z2658 115),Z7453,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z4127⟩,⟨⟨(R u65 Z840 65),(R Z5346 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1824 36),Z6786,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2920,Z7662,Z2920,Z2920⟩,Z4926⟩,⟨⟨(R Z1017 u92 92),Z5462,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2038,Z6882,Z2038,Z2038⟩,Z3454,(R Z5036 u114 114)⟩⟩,⟨⟨⟨Z292,Z5163,Z292,Z292⟩,⟨(R u89 Z1282 89),Z5710,(R u89 Z1282 89),(R u89 Z1282 89)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7193,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3801⟩,⟨⟨(R u79 Z628 79),Z5273,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R Z1574 u15 15),Z5850,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u36 Z2686 36),Z7496,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z4269⟩,⟨⟨Z887,Z5378,Z887,Z887⟩,⟨(R u36 Z1842 36),Z6807,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7783,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4946 u114 114)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5484 u109 109),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2151,Z6899,Z2151,Z2151⟩,Z3545,(R Z5065 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5092,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,Z5539,Z1106,Z1106⟩,⟨Z2220,Z6976,Z2220,Z2220⟩,Z3617⟩,⟨⟨(R u89 (R u65 Z421 65) 89),(R Z5200 u109 109),(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R u28 Z1399 28),Z5754,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2472,Z7226,Z2472,Z2472⟩,Z3858⟩,⟨⟨(R Z702 u94 94),Z5308,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),Z6732,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2771 u113 113) u125 125),Z7557,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,(R Z4567 u114 114)⟩,⟨⟨(R u115 Z947 115),(R Z5406 u114 114),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6837,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u63 Z3228 63),Z7843,(R u63 Z3228 63),(R u63 Z3228 63)⟩,Z4975⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5116,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),Z5605,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2250 36),Z7049,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3707⟩,⟨⟨(R Z488 u76 76),Z5220,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1416 28),Z5783,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R Z2506 u128 128),Z7285,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3881⟩,⟨⟨Z774,Z5331,Z774,Z774⟩,⟨(R (R Z1761 u100 100) u114 114),Z6759,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2897,Z7621,Z2897,Z2897⟩,Z4910⟩,⟨⟨(R u28 Z988 28),Z5436,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1975,Z6866,Z1975,Z1975⟩,Z3376,(R Z5013 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z5146,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5628 u109 109),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2280,Z7082,Z2280,Z2280⟩,Z3758⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5245,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u62 Z1513 62),(R Z5821 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R u115 Z2664 115) u123 123),Z7463,(R (R u115 Z2664 115) u123 123),(R (R u115 Z2664 115) u123 123)⟩,Z4203⟩,⟨⟨(R u89 (R u65 Z851 65) 89),Z5363,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨(R u36 Z1828 36),Z6791,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2928 u128 128),Z7707,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4931 u114 114)⟩,⟨⟨(R Z1021 u92 92),(R Z5467 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z2047 36),Z6886,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3489,(R Z5043 u114 114)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5169 u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 Z1302 28),(R Z5717 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2391 126),Z7199,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3808⟩,⟨⟨Z654,Z5278,Z654,Z654⟩,⟨(R u79 Z1591 79),Z5869,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2710,Z7503,Z2710,Z2710⟩,(R Z4291 u114 114)⟩,⟨⟨Z901,Z5383,Z901,Z901⟩,⟨Z1879,Z6812,Z1879,Z1879⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7791,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4952⟩,⟨⟨Z1076,Z5490,Z1076,Z1076⟩,⟨(R Z2161 u46 46),Z6912,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3564,Z5071⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5096 u114 114),Z35,Z35⟩,⟨Z1118,Z5548,Z1118,Z1118⟩,⟨(R (R Z2238 u105 105) u123 123),Z6986,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3649⟩,⟨⟨(R u12 Z444 12),Z5205,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u28 Z1403 28),(R Z5761 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7257,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3862⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5316,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1692 65),Z6744,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2812 126),Z7584,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4651 u114 114)⟩,⟨⟨Z971,Z5418,Z971,Z971⟩,⟨Z1953,Z6852,Z1953,Z1953⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4981⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5120,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1193,Z5610,Z1193,Z1193⟩,⟨Z2254,Z7061,Z2254,Z2254⟩,Z3713⟩,⟨⟨(R Z492 u76 76),Z5228,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1469 u25 25) u61 61),(R (R Z5790 u109 109) u114 114),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨Z2576,Z7299,Z2576,Z2576⟩,Z3885⟩,⟨⟨(R u79 Z787 79),Z5336,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1791 u51 51),Z6763,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7626,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4915 u114 114)⟩,⟨⟨Z1000,Z5441,Z1000,Z1000⟩,⟨(R u7 Z1987 7),Z6872,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3388,Z5018⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5151 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u89 Z1268 89) 121),Z5636,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7150,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3762⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5261,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u62 Z1519 62),(R Z5832 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u36 Z2678 36),Z7479,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4227⟩,⟨⟨Z871,(R Z5367 u114 114),Z871,Z871⟩,⟨(R u36 Z1832 36),Z6798,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u57 Z2936 57),Z7731,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4937⟩,⟨⟨Z1032,(R Z5473 u109 109),Z1032,Z1032⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6890,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3503,Z5052⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5175,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,(R Z5725 u109 109),Z1341,Z1341⟩,⟨Z2401,Z7203,Z2401,Z2401⟩,Z3826⟩,⟨⟨(R Z675 u46 46),(R (R Z5286 u109 109) u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1609,Z6715,Z1609,Z1609⟩,⟨Z2735,Z7510,Z2735,Z2735⟩,Z4307⟩,⟨⟨Z911,Z5388,Z911,Z911⟩,⟨Z1903,Z6816,Z1903,Z1903⟩,⟨(R u28 Z3080 28),Z7799,(R u28 Z3080 28),(R u28 Z3080 28)⟩,(R Z4958 u109 109)⟩,⟨⟨Z1081,(R Z5496 u114 114),Z1081,Z1081⟩,⟨Z2177,Z6925,Z2177,Z2177⟩,Z3574,Z5077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5082 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1098 u54 54),Z5510,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R Z2187 u105 105) u122 122),Z6940,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3596⟩,⟨⟨(R u7 Z341 7),Z5190,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1367 u25 25),(R Z5732 u114 114),(R Z1367 u25 25),(R Z1367 u25 25)⟩,⟨(R u63 Z2413 63),Z7213,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3831⟩,⟨⟨Z680,Z5294,Z680,Z680⟩,⟨(R Z1630 u64 64),Z6720,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2748,Z7520,Z2748,Z2748⟩,(R Z4447 u114 114)⟩,⟨⟨(R Z916 u114 114),(R Z5395 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z6824,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z7812,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩,Z4964⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5104,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),Z5582,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2243,Z7026,Z2243,Z2243⟩,Z3663⟩,⟨⟨Z473,Z5212,Z473,Z473⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5768 u114 114),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2493,Z7265,Z2493,Z2493⟩,Z3874⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5321 u114 114),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u36 Z1724 36),Z6751,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u63 Z2827 63),Z7602,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4711⟩,⟨⟨(R u28 Z978 28),Z5424,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1963,Z6858,Z1963,Z1963⟩,Z3326,Z4987⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z5138,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨Z1207,(R Z5617 u109 109),Z1207,Z1207⟩,⟨(R u36 Z2259 36),Z7073,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3733⟩,⟨⟨Z535,Z5236,Z535,Z535⟩,⟨Z1487,Z5800,Z1487,Z1487⟩,⟨(R u115 Z2645 115),Z7409,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z4079⟩,⟨⟨(R u1 Z814 1),Z5343,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1821 36),Z6782,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2914,Z7641,Z2914,Z2914⟩,Z4922⟩,⟨⟨Z1009,(R Z5458 u114 114),Z1009,Z1009⟩,⟨Z2030,Z6878,Z2030,Z2030⟩,Z3446,(R Z5032 u109 109)⟩⟩,⟨⟨⟨Z270,Z5158,Z270,Z270⟩,⟨(R u121 (R u89 Z1277 89) 121),Z5648,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7188,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3780⟩,⟨⟨Z599,(R Z5269 u109 109),Z599,Z599⟩,⟨(R u63 Z1557 63),(R Z5841 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u36 Z2683 36),Z7490,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4257⟩,⟨⟨Z882,(R Z5374 u109 109),Z882,Z882⟩,⟨(R u36 Z1837 36),Z6804,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7778,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4943⟩,⟨⟨Z1058,Z5479,Z1058,Z1058⟩,⟨(R u57 Z2095 57),Z6896,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3531,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5088,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1102 u54 54),Z5517,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2210,Z6955,Z2210,Z2210⟩,Z3611⟩,⟨⟨(R u1 Z398 1),Z5197,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1396 28),Z5748,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2459,Z7221,Z2459,Z2459⟩,Z3837⟩,⟨⟨Z696,(R Z5300 u114 114),Z696,Z696⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6726,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2766 u113 113) u125 125),Z7542,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩,(R Z4531 u114 114)⟩,⟨⟨(R Z941 u51 51),Z5401,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨Z1931,Z6832,Z1931,Z1931⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7825,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,(R Z4971 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5111,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R Z5600 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2247 36),Z7044,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3674⟩,⟨⟨Z485,(R Z5216 u114 114),Z485,Z485⟩,⟨(R u28 Z1412 28),(R Z5775 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2503 u128 128),Z7273,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3878⟩,⟨⟨Z758,Z5327,Z758,Z758⟩,⟨Z1756,Z6756,Z1756,Z1756⟩,⟨(R u115 Z2852 115),Z7608,(R u115 Z2852 115),(R u115 Z2852 115)⟩,Z4906⟩,⟨⟨(R u28 Z984 28),Z5432,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1972,Z6862,Z1972,Z1972⟩,Z3341,Z5008⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5142 u114 114),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1226,Z5622,Z1226,Z1226⟩,⟨Z2269,Z7078,Z2269,Z2269⟩,Z3739⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5241 u114 114),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u62 Z1507 62),Z5814,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R u115 (R Z2660 u113 113) 115) u123 123),Z7456,(R (R u115 (R Z2660 u113 113) 115) u123 123),(R (R u115 (R Z2660 u113 113) 115) u123 123)⟩,Z4135⟩,⟨⟨(R u65 Z843 65),Z5348,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1825 36),Z6788,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2923,Z7668,Z2923,Z2923⟩,Z4927⟩,⟨⟨(R Z1018 u92 92),Z5464,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u36 Z2041 36),Z6883,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3456,Z5038⟩⟩,⟨⟨⟨Z293,(R Z5165 u109 109),Z293,Z293⟩,⟨Z1288,(R Z5711 u114 114),Z1288,Z1288⟩,⟨(R u126 Z2386 126),Z7194,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3803⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5274,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1580,(R Z5857 u114 114),Z1580,Z1580⟩,⟨(R u115 Z2697 115),Z7497,(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z4271⟩,⟨⟨Z891,Z5379,Z891,Z891⟩,⟨(R u36 Z1843 36),Z6809,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7787,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4948⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5485 u109 109),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R Z2157 u46 46),Z6900,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3546,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5093,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z5540,Z1108,Z1108⟩,⟨Z2224,Z6978,Z2224,Z2224⟩,Z3619⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z5201,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5757,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7236,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3859⟩,⟨⟨(R Z703 u94 94),Z5310,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1666 1),Z6733,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2800 126),Z7562,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4575⟩,⟨⟨(R u115 Z952 115),Z5412,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6848,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u63 Z3231 63),Z7844,(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4976⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5117,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),Z5606,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z7051,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3708⟩,⟨⟨(R Z489 u76 76),Z5222,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1447,Z5784,Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z7288,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3882⟩,⟨⟨(R u12 Z776 12),(R Z5332 u109 109),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6760,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7623,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4911⟩,⟨⟨(R u28 Z990 28),(R Z5437 u114 114),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1976,Z6867,Z1976,Z1976⟩,Z3382,Z5014⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5148,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1233 u72 72) u87 87),(R Z5629 u109 109),(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R Z2289 u100 100),Z7083,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3759⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5258,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u62 Z1515 62),(R (R Z5824 u109 109) u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R u115 (R Z2665 u113 113) 115) u123 123),Z7464,(R (R u115 (R Z2665 u113 113) 115) u123 123),(R (R u115 (R Z2665 u113 113) 115) u123 123)⟩,Z4211⟩,⟨⟨(R u89 (R u65 Z854 65) 89),Z5364,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨(R u36 Z1829 36),Z6793,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2929 u128 128),Z7708,(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z4933⟩,⟨⟨(R Z1022 u92 92),Z5469,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u36 Z2049 36),Z6887,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3498,(R Z5044 u114 114)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5170 u109 109),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1313 u25 25),Z5718,(R Z1313 u25 25),(R Z1313 u25 25)⟩,⟨(R u126 Z2393 126),Z7200,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3809⟩,⟨⟨Z657,Z5282,Z657,Z657⟩,⟨(R (R Z1601 u87 87) u127 127),Z6661,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7506,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z4297⟩,⟨⟨Z902,(R Z5384 u114 114),Z902,Z902⟩,⟨Z1888,Z6813,Z1888,Z1888⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7792,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4953⟩,⟨⟨Z1077,Z5491,Z1077,Z1077⟩,⟨(R Z2162 u46 46),Z6915,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3566,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5098,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1121,Z5549,Z1121,Z1121⟩,⟨(R (R Z2239 u105 105) u123 123),Z6988,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3653⟩,⟨⟨(R u12 Z452 12),Z5206,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R (R Z5762 u109 109) u114 114),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2484,Z7259,Z2484,Z2484⟩,Z3863⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5317,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1698 65),Z6745,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2813 126),Z7586,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4659⟩,⟨⟨(R u28 Z972 28),Z5420,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1954,Z6853,Z1954,Z1954⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4982⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5121 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1195,(R Z5611 u114 114),Z1195,Z1195⟩,⟨(R u12 Z2255 12),Z7066,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3716⟩,⟨⟨Z493,(R Z5229 u114 114),Z493,Z493⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z5792 u109 109),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R Z2581 u54 54),Z7300,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z4053⟩,⟨⟨(R u79 Z788 79),Z5337,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u115 Z1805 115),Z6764,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨Z2905,Z7628,Z2905,Z2905⟩,Z4917⟩,⟨⟨Z1002,Z5454,Z1002,Z1002⟩,⟨(R u7 Z1990 7),Z6874,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3390,Z5019⟩⟩,⟨⟨⟨Z247,Z5153,Z247,Z247⟩,⟨(R u121 (R u89 Z1270 89) 121),(R Z5639 u114 114),(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7164,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3763⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5262 u114 114),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u62 Z1520 62),(R Z5833 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2679,Z7483,Z2679,Z2679⟩,(R Z4231 u114 114)⟩,⟨⟨Z875,Z5369,Z875,Z875⟩,⟨(R u36 Z1833 36),Z6799,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u57 Z2939 57),Z7769,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4938⟩,⟨⟨Z1044,Z5474,Z1044,Z1044⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6892,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3505,Z5057⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5176,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u28 Z1346 28),(R (R Z5726 u109 109) u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2402,Z7206,Z2402,Z2402⟩,Z3827⟩,⟨⟨(R Z676 u46 46),(R Z5288 u109 109),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1612 28),Z6716,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7513,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4361⟩,⟨⟨(R Z912 u114 114),(R Z5390 u109 109),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6817,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u28 Z3091 28),Z7801,(R u28 Z3091 28),(R u28 Z3091 28)⟩,Z4959⟩,⟨⟨Z1082,(R Z5497 u114 114),Z1082,Z1082⟩,⟨Z2180,Z6926,Z2180,Z2180⟩,Z3585,Z5078⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27289 ok27289)
