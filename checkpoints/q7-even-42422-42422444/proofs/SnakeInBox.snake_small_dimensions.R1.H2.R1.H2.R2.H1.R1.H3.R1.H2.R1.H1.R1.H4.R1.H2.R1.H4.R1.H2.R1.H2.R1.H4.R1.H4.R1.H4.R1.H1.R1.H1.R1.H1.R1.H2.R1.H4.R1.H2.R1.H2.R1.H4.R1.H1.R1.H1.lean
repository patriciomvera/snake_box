import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s41122 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293535) (lf 828753600967917590) (lf 57349)) (node (lf 15235080355) (lf 9371972893730832941080) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114947140) (lf 1035937872572366920) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2040039) (lf 138000521019440) (lf 2040039) (lf 2040039))) (node (node (lf 9740205143287027277830) (lf 83571943931928) (lf 7969849213937586257956) (lf 9740205143287027277830)) (node (lf 846771849111306380) (lf 136354072559706) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916739) (lf 9150612004428334268512) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 1130534362850115672) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 116557561364544) (lf 114361557975110) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 9150566939844758159404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272217) (lf 1103492968776024076) (lf 15101272217) (lf 15101272217)) (node (lf 17249067233) (lf 909828288926007304) (lf 17249067233) (lf 17249067233))) (node (node (lf 119307280490633) (lf 1144040757645852683) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111747289221) (lf 981894675969933376) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587355) (lf 1130517866014703642) (lf 17114587355) (lf 17114587355)) (node (lf 3326251) (lf 909828289194442764) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335429) (lf 3441003) (lf 882787995034877974) (lf 1335429)) (node (lf 1026915284114751620) (lf 12214337590) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990906280989720716) (lf 981896876067078220) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7315742797) (lf 138002669437008) (lf 7315742797) (lf 7315742797))) (node (node (lf 9887652990688889487364) (lf 1143997876691730443) (lf 1071957877524906022) (lf 9887652990688889487364)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (node (lf 12544200349672429731908) (lf 1103463281693196296) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712130743) (lf 666607516339306504) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 1117002668079775816) (lf 972885277557702724) (lf 14161207443)) (node (lf 4362592311) (lf 900819985864589366) (lf 4362592311) (lf 4362592311)) (node (lf 52232909840411) (lf 1130496974890811412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 999873890375745544) (lf 3547567) (lf 3547567))) (node (node (lf 1269901) (lf 139648178307096) (lf 1269901) (lf 1269901)) (node (lf 44535120453701) (lf 116555346772032) (lf 44535120453701) (lf 44535120453701)) (node (lf 123710025179345) (lf 1130514568150859812) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359035) (lf 7674584206371291693076) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 855785094605422618) (lf 2483101701)) (node (lf 1035927981531652230) (lf 15301640256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 8486484175180238897236) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 1130525565012131902) (lf 16040911055) (lf 16040911055))) (node (node (lf 647179) (lf 15301640203) (lf 882798990151155754) (lf 647179)) (node (lf 11879686289) (lf 1026915279751872556) (lf 11879686289) (lf 11879686289)) (node (lf 14967054547) (lf 1130507969201946632) (lf 14967054547) (lf 14967054547)) (node (lf 16711884985) (lf 7231817306008113594376) (lf 16711884985) (lf 16711884985))) (node (node (lf 30238650343447) (lf 1026937269984591883) (lf 30238650343447) (lf 30238650343447)) (node (lf 21475369022) (lf 8265060179407863906358) (lf 21475369022) (lf 21475369022)) (node (lf 1810525) (lf 1130494776001740822) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 7231790286609372577804) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 8043600154838469885976) (lf 2080595991) (lf 2080595991)) (node (lf 13490495625) (lf 126450951569472) (lf 13490495625) (lf 13490495625)) (node (lf 15369789635) (lf 1130511269750145062) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 7674638249566820237332) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 828755800930730020) (lf 13221666949)) (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448521) (lf 9372062998708729348180) (lf 14027448521) (lf 14027448521)) (node (lf 974947) (lf 138003205521478) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 1035922481355735084) (lf 972874282441424944) (lf 1695903)) (node (lf 101717107957927) (lf 8265060173910305767468) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332377) (lf 1130484879725854732) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 7969741112153366380552) (lf 2089087) (lf 2089087))) (node (node (lf 48929945346069) (lf 1144034161180262490) (lf 48929945346069) (lf 48929945346069)) (node (lf 46734412161093) (lf 9150566945342316298294) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810645) (lf 1103512760656707606) (lf 1810645) (lf 1810645)) (node (lf 3195163) (lf 828752500785184780) (lf 3195163) (lf 3195163))) (node (node (lf 1302681) (lf 8412616101106624823320) (lf 1302681) (lf 1302681)) (node (lf 8043708269824413548682) (lf 8486457146985404858440) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1892455) (lf 1130507971483648042) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 936830091722801172) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548869) (lf 3440993) (lf 7969759134248457289750) (lf 548869)) (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 1144024264971468872) (lf 114912724082829) (lf 114912724082829)) (node (lf 1876169) (lf 1130517867491098672) (lf 1876169) (lf 1876169))) (node (node (lf 900803497552822404) (lf 918817895927611416) (lf 972867685371658276) (lf 900803497552822404)) (node (lf 3288719399) (lf 15033253984) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 9371981940512506298464) (lf 1728659) (lf 1728659)) (node (lf 2040053) (lf 6051162634893771505672) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 139647037456448) (lf 936859785516154954) (lf 1204243)) (node (lf 16644513974) (lf 1008900881645305900) (lf 16644513974) (lf 16644513974)) (node (lf 123709622493385) (lf 1103500665357533196) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162371) (lf 1071957875511640072) (lf 3162371) (lf 3162371))) (node (node (lf 14564139161) (lf 94568200896536) (lf 14564139161) (lf 14564139161)) (node (lf 7822338331541218279556) (lf 1144024264971190336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587343) (lf 1103473179177041956) (lf 17114587343) (lf 17114587343)) (node (lf 3244337) (lf 882782497476739084) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3244399) (lf 7969930271034297679894) (lf 1335431)) (node (lf 56628540203047) (lf 119858981978166) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 1008918473831350348) (lf 6376005711) (lf 6376005711)) (node (lf 7315497005) (lf 138003608961118) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797121270128132100) (lf 1105984) (lf 7969930279830390702118) (lf 9887797121270128132100)) (node (lf 12819226791) (lf 7822239236948668891180) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 1130488177992351752) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023655) (lf 8191020976244990836744) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 981896874993221643) (lf 8191291225207982391364) (lf 1220629)) (node (lf 69823350956063) (lf 1026920777310011446) (lf 69823350956063) (lf 69823350956063)) (node (lf 12765570287955624935450) (lf 138001058529300) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227913) (lf 8191291192222633558024) (lf 3227913) (lf 3227913))) (node (node (lf 12684845205) (lf 7527046284777389129752) (lf 12684845205) (lf 12684845205)) (node (lf 44535120453641) (lf 1026940568519524416) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101305049) (lf 1130525563267301412) (lf 15101305049) (lf 15101305049)) (node (lf 3506491) (lf 7010510426915794632724) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 972878684917268506) (lf 4630618117)) (node (lf 7181017131) (lf 17046683712) (lf 7181017131) (lf 7181017131)) (node (lf 53331750412361) (lf 8486511196778003169364) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 1103492972534120516) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187979) (lf 15435874315) (lf 7969930282029413957674) (lf 1187979)) (node (lf 100067571941522) (lf 1144008871808335916) (lf 100067571941522) (lf 100067571941522)) (node (lf 16577667223) (lf 137997836664840) (lf 16577667223) (lf 16577667223)) (node (lf 893021) (lf 8781343808202534502408) (lf 893021) (lf 893021))) (node (node (lf 10256632915856673923078) (lf 1117009265149542484) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4765294659) (lf 9150503894947532996662) (lf 4765294659) (lf 4765294659)) (node (lf 6510321749) (lf 134702523662358) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 7969660049559096819724) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 9371765728147973521432) (lf 6375596055) (lf 6375596055)) (node (lf 14564270217) (lf 139646433312832) (lf 14564270217) (lf 14564270217)) (node (lf 1035953273856082082) (lf 1130514568285077542) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293511) (lf 101165002440724) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 3539327) (lf 828759099465662500) (lf 188423)) (node (lf 97318390292645) (lf 139651667968076) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206733) (lf 9150593986731289870426) (lf 15101206733) (lf 15101206733)) (node (lf 2023669) (lf 138004682096710) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 1144008871808172043) (lf 909831590682116158) (lf 1140957193)) (node (lf 101717107859607) (lf 9150503889449974857772) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 1130493675819008012) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884563640382) (lf 828755799051681800) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10268893333) (lf 1035951068658057312) (lf 10268893333) (lf 10268893333)) (node (lf 97926090784102505085681668) (lf 1008906379203444790) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825498701855) (lf 1130494776270176282) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195173) (lf 747674508655378444) (lf 3195173) (lf 3195173))) (node (node (lf 1843345) (lf 8412634115505134338072) (lf 1843345) (lf 1843345)) (node (lf 981897982089117834) (lf 8265123239698251857992) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 65428391780391) (lf 1130514568553513002) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424597) (lf 7674755343157132083220) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 855785094336987158) (lf 548875)) (node (lf 6778363941) (lf 116559775957036) (lf 6778363941) (lf 6778363941)) (node (lf 121510062301381) (lf 8412670172889455689804) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076801099) (lf 1130534360165761072) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 221195) (lf 1008889888743620632) (lf 7969786164642314584102) (lf 221195)) (node (lf 4228243499) (lf 15301689444) (lf 4228243499) (lf 4228243499)) (node (lf 48933972369429) (lf 9371981942711529554020) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523817079) (lf 630578719320277000) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 954873081494143048) (lf 972891881070067792) (lf 1812127763)) (node (lf 16644513944) (lf 1026915280154820652) (lf 16644513944) (lf 16644513944)) (node (lf 136903762026649) (lf 1130534357749841932) (lf 136903762026649) (lf 136903762026649)) (node (lf 3252619) (lf 882780298453483528) (lf 3252619) (lf 3252619))) (node (node (lf 6107160603) (lf 112160387203096) (lf 6107160603) (lf 6107160603)) (node (lf 8412670172896167501956) (lf 1026932871938015296) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690051161) (lf 1103478676735262756) (lf 53332690051161) (lf 53332690051161)) (node (lf 3424565) (lf 8781559983183671934988) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3482023) (lf 6272640667264605274138) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 12214681654) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 9150611993433217990732) (lf 7449731147) (lf 7449731147)) (node (lf 61030076833839) (lf 1130511271360757822) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 13758472325) (lf 13691314252) (lf 7969786166841337839658) (lf 13758472325)) (node (lf 1450033) (lf 8486322023603420708908) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 1130494775062216712) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161176) (lf 7231799291609604079624) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182981044251920580612) (lf 1035940073810214988) (lf 972888576092618822) (lf 10182981044251920580612)) (node (lf 140200551833759) (lf 7527172402059630149686) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245066907) (lf 134700107087892) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 5534689831825006821388) (lf 3178765) (lf 3178765))) (node (node (lf 1548437) (lf 8486276976612030644248) (lf 1548437) (lf 1548437)) (node (lf 48933166948361) (lf 1144034160575987776) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248821457) (lf 1130496976098770982) (lf 17248821457) (lf 17248821457)) (node (lf 3408193) (lf 7674593213570546450452) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 882790194058133530) (lf 9463472261)) (node (lf 95669055742090) (lf 123158724870216) (lf 95669055742090) (lf 95669055742090)) (node (lf 101553310987325458780586000) (lf 1026937270387376212) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958097) (lf 1103503967650562116) (lf 1958097) (lf 1958097))) (node (node (lf 1695889) (lf 16644104312) (lf 936849889374634032) (lf 1695889)) (node (lf 20669825044) (lf 8265042159511796252716) (lf 20669825044) (lf 20669825044)) (node (lf 122060287918230) (lf 1130517864806744072) (lf 122060287918230) (lf 122060287918230)) (node (lf 2056381) (lf 7231862342004387381256) (lf 2056381) (lf 2056381))) (node (node (lf 100615985504407) (lf 1008926172627337306) (lf 100615985504407) (lf 100615985504407)) (node (lf 13624713411) (lf 8412670160794827784246) (lf 13624713411) (lf 13624713411)) (node (lf 15101305051) (lf 134700241305622) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 675616914617319436) (lf 3162391) (lf 3162391))) (node (node (lf 1564831) (lf 1008889885857677336) (lf 1564831) (lf 1564831)) (node (lf 99739700883462732043010058) (lf 8265060189303468556360) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1603340847750594596) (lf 1130522264866586662) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3195211) (lf 999900282278887444) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 112159246352395) (lf 7969786163542802956324) (lf 1237127)) (node (lf 95119232770189) (lf 126458065109076) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 9150612001129799385178) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007219) (lf 1130522267282505802) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 954863185621057590) (lf 1071961177267748926) (lf 5435957257)) (node (lf 100617327796375) (lf 8412670155297269645356) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210304249880) (lf 1130496974353940492) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140204310257855) (lf 828759097586614280) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12416393367) (lf 1117015861950873696) (lf 12416393367) (lf 12416393367)) (node (lf 117111747289283) (lf 9150611981338590085174) (lf 117111747289283) (lf 117111747289283)) (node (lf 12913288357382577569822) (lf 134702523695130) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227943) (lf 7969759128750899150860) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 954846691000483864) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 9371927884122838220872) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911075) (lf 1130525563669954602) (lf 16040911075) (lf 16040911075)) (node (lf 3277145) (lf 8781587009179482718228) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 936849887629803542) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 126455380754476) (lf 94569074278532) (lf 94569074278532)) (node (lf 990906280989769924) (lf 9371900864724097204300) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13355938164705535279146) (lf 16443179078) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1269899) (lf 83571944275992) (lf 909828290939273254) (lf 1269899)) (node (lf 7449600047) (lf 136354877866086) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076869) (lf 1144040757645885542) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800631) (lf 6124985639985762959368) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 1035937874518523976) (lf 1071978769453793374) (lf 12013707411)) (node (lf 172627486654490) (lf 9371981911925203976236) (lf 172627486654490) (lf 172627486654490)) (node (lf 52233044189259) (lf 1103472078591655956) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326211) (lf 8781532959386884407304) (lf 3326211) (lf 3326211))) (node (node (lf 14698143899) (lf 125354526933016) (lf 14698143899) (lf 14698143899)) (node (lf 12027736542807803314182) (lf 1144026463994478656) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1585320401457348688) (lf 1103489671851704356) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359031) (lf 7674521155976508391444) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 7231889373497756303386) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 13690830912) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448523) (lf 1144026463994724428) (lf 14027448523) (lf 14027448523)) (node (lf 13503516619794991923246) (lf 1103496270666399806) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 139271) (lf 14630838362) (lf 972878685991010346) (lf 139271)) (node (lf 1369121227842879504) (lf 918828887084367916) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834406036) (lf 1130500272620437512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130777) (lf 8191029983444245594120) (lf 16712130777) (lf 16712130777))) (node (node (lf 14295408773) (lf 1117004867103031372) (lf 8191327257303536304202) (lf 14295408773)) (node (lf 139650795946142) (lf 9150485880549023481910) (lf 139650795946142) (lf 139650795946142)) (node (lf 9224371956933029675162) (lf 1130534358286712852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 6272559594774731063308) (lf 3326221) (lf 3326221))) (node (node (lf 12684796045) (lf 819738699360550936) (lf 12684796045) (lf 12684796045)) (node (lf 14027399365) (lf 1117015860944044096) (lf 14027399365) (lf 14027399365)) (node (lf 7181475939) (lf 138001058676774) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 7969759133148945661972) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 828753601907441700) (lf 10000375941)) (node (lf 26941055131685) (lf 136352864600136) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632368042000) (lf 9150621005030519259220) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2105521) (lf 138002265882694) (lf 2105521) (lf 2105521))) (node (node (lf 1302663) (lf 900814492534374444) (lf 7969849220534656024624) (lf 1302663)) (node (lf 1396180759832092710) (lf 9150485875051465343020) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 135254830104726) (lf 1130525561388253192) (lf 135254830104726) (lf 135254830104726)) (node (lf 2007261) (lf 6494001586253917896712) (lf 2007261) (lf 2007261))) (node (node (lf 12282224791) (lf 1035947770391609434) (lf 12282224791) (lf 12282224791)) (node (lf 15235375299) (lf 9371900852629469298742) (lf 15235375299) (lf 15235375299)) (node (lf 15101305045) (lf 1103496267982045206) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 693631313126834188) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 7527172385566955733016) (lf 14966579355) (lf 14966579355)) (node (lf 113813212455107) (lf 9371864833728054919240) (lf 113813212455107) (lf 113813212455107)) (node (lf 15369789637) (lf 1103478677137915946) (lf 15369789637) (lf 15369789637)) (node (lf 3457357) (lf 7453367392674450538516) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852274697) (lf 774702701744422923) (lf 936849888569327652) (lf 40133852274697)) (node (lf 103915460010125) (lf 123159932829786) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1144034160576118874) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 1103500669920936016) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1144014369970962486) (lf 972885284000301124) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 8265123224305089069100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 1130507969470382092) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 8781442887394336833544) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119309428007063) (lf 1144039658134208523) (lf 119309428007063) (lf 119309428007063)) (node (lf 125907840344261) (lf 9371981917422762115126) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114603743) (lf 1130511268944838682) (lf 17114603743) (lf 17114603743)) (node (lf 3162411) (lf 7969786150348663422988) (lf 3162411) (lf 3162411))) (node (node (lf 12013838499) (lf 8486511163792654336024) (lf 12013838499) (lf 12013838499)) (node (lf 59928820162629) (lf 9371954905720602493000) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 1103486374122078256) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 7010456384819777716246) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 747680006213517334) (lf 90117)) (node (lf 12013887651) (lf 9371981900930087698456) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114897932) (lf 9150620998433449492552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1892553) (lf 1103492971191943216) (lf 1892553) (lf 1892553))) (node (node (lf 684626317392527492) (lf 83572212367384) (lf 882795691616272420) (lf 684626317392527492)) (node (lf 846773498580074636) (lf 139652607492186) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916691) (lf 9371972933313251541088) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 1103512765488545886) (lf 1859763) (lf 1859763))) (node (node (lf 1450129) (lf 123151745286155) (lf 118759604551750) (lf 1450129)) (node (lf 9076653868811560468630) (lf 9371927868729675431980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 1130514566540247052) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 936849886690279432) (lf 2105593) (lf 2105593))) (node (node (lf 119309428007061) (lf 136348770959466) (lf 119309428007061) (lf 119309428007061)) (node (lf 125907840311429) (lf 1008916274136809536) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070879) (lf 1130522264061280282) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 936849886958714892) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597573) (lf 3457387) (lf 7969876227838769135638) (lf 1597573)) (node (lf 125355869642884) (lf 109963377180726) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 9150566957436944203852) (lf 1695823) (lf 1695823)) (node (lf 7315742765) (lf 134704671424600) (lf 7315742765) (lf 7315742765))) (node (node (lf 9887797105876965343236) (lf 11543863340) (lf 882796791127900198) (lf 9887797105876965343236)) (node (lf 11745452199) (lf 819749694476828716) (lf 11745452199) (lf 11745452199)) (node (lf 12544200349672429731860) (lf 1130484879457419272) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 17114783975) (lf 7453151213295266594824) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 1144024265575612488) (lf 999906875724578884) (lf 12013756563)) (node (lf 4362592287) (lf 918834384642506806) (lf 4362592287) (lf 4362592287)) (node (lf 50033349713947) (lf 1103478675661520916) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 7969903241739952013320) (lf 3383707) (lf 3383707))) (node (node (lf 1548443) (lf 6715389545532692463640) (lf 1548443) (lf 1548443)) (node (lf 48933166964805) (lf 1117009263874179136) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101321433) (lf 1103496268921569316) (lf 15101321433) (lf 15101321433)) (node (lf 3391803) (lf 6272640663966070390804) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 101165405093914) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 15435874368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 9150566961834990714964) (lf 16040845519) (lf 16040845519)) (node (lf 16040911023) (lf 1130534361105285182) (lf 16040911023) (lf 16040911023))) (node (node (lf 385055) (lf 15301959780) (lf 7969876238833885413418) (lf 385055)) (node (lf 97318457409680) (lf 1035922479140831276) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564352151) (lf 1103489669972656136) (lf 14564352151) (lf 14564352151)) (node (lf 9445854497302812229816) (lf 693629114103578632) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84022336846697872777953286) (lf 1035944471588290644) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926223028272) (lf 8412634131997808754742) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321755) (lf 1130496975025029142) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 666609715362562060) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 8264961083723387158552) (lf 4228112411) (lf 4228112411)) (node (lf 14564335817) (lf 1117019159478976576) (lf 14564335817) (lf 14564335817)) (node (lf 15369789603) (lf 134701315047462) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7969786154746709934100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 7010528450110397169700) (lf 13221798021)) (node (lf 59926672416805) (lf 125358016593996) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206735) (lf 8412724223781565628506) (lf 15101206735) (lf 15101206735)) (node (lf 974931) (lf 134705073340486) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 94567060553772) (lf 8191327243009885143088) (lf 1695919)) (node (lf 101717107957911) (lf 8412634126500250615852) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 1130485979237498892) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975227967) (lf 8191102041038283653128) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 48929945346057) (lf 1144034160575987723) (lf 48929945346057) (lf 48929945346057)) (node (lf 55530505183301) (lf 9371927874227233570870) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810637) (lf 1130534358420930582) (lf 1810637) (lf 1810637)) (node (lf 3277083) (lf 738667309400621068) (lf 3277083) (lf 3277083))) (node (node (lf 1843359) (lf 9150485864056349065240) (lf 1843359) (lf 1843359)) (node (lf 927853687049044106) (lf 954873079279550536) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61029808365607) (lf 1103489672254357546) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277139) (lf 972858889278636052) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 286727) (lf 3490145) (lf 828759098526138390) (lf 286727)) (node (lf 3020202019) (lf 11543248940) (lf 3020202019) (lf 3020202019)) (node (lf 121509793849541) (lf 9372062992111659581512) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040009) (lf 1103500667773452336) (lf 2040009) (lf 2040009))) (node (node (lf 900803498022609030) (lf 954846692946640920) (lf 7969930278730879074340) (lf 900803498022609030)) (node (lf 4228259887) (lf 136354475212896) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 1117015860944126048) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 6272523563778688778248) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 918844284206678088) (lf 972888582535184458) (lf 1543675923)) (node (lf 136351858475160) (lf 9150593961442522431532) (lf 136351858475160) (lf 136351858475160)) (node (lf 136904298930389) (lf 1103503963892465676) (lf 136904298930389) (lf 136904298930389)) (node (lf 3187075) (lf 7231979435594699227144) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007049) (lf 100065759117336) (lf 119309428007049) (lf 119309428007049)) (node (lf 8412634141899923931268) (lf 954875276826345536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587295) (lf 1130494776941264932) (lf 17114587295) (lf 17114587295)) (node (lf 3309873) (lf 909804095509413900) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3285391) (lf 8191327228716233981974) (lf 1597575)) (node (lf 10846928735012479320070) (lf 123157516910646) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449747535) (lf 9150593979034708475980) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 134706147819630) (lf 1957999) (lf 1957999))) (node (node (lf 11611021453) (lf 524299) (lf 8191327237512327004198) (lf 11611021453)) (node (lf 16040452263) (lf 8043600165833586163756) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 1103472077786349576) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781943) (lf 8781316786604770230280) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704425491) (lf 981896878281670732) (lf 8191327254005001420868) (lf 5704425491)) (node (lf 8523341879) (lf 1035927976698970166) (lf 8523341879) (lf 8523341879)) (node (lf 12765561280206010400794) (lf 1103486372243030036) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260681) (lf 8191327221019652587528) (lf 3260681) (lf 3260681))) (node (node (lf 12684845197) (lf 7822194189957278826520) (lf 12684845197) (lf 12684845197)) (node (lf 48933166964745) (lf 1035947767908483136) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101305041) (lf 1103512761596231716) (lf 15101305041) (lf 15101305041)) (node (lf 3522875) (lf 7231871355800711905300) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 999900282681540634) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 112163608428616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 1008922871877861460) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 1103496271069052996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187975) (lf 15436177510) (lf 855785096081817648) (lf 1187975)) (node (lf 2523172) (lf 7527172396562072010796) (lf 2523172) (lf 2523172)) (node (lf 14967005335) (lf 1103492968507588616) (lf 14967005335) (lf 14967005335)) (node (lf 25502253148) (lf 6272631650169745866760) (lf 25502253148) (lf 25502253148))) (node (node (lf 10256632915856606773254) (lf 1144030862645379156) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033730115) (lf 9371864823832450269238) (lf 5033730115) (lf 5033730115)) (node (lf 6510321741) (lf 138001058545686) (lf 6510321741) (lf 6510321741)) (node (lf 3227925) (lf 8191020978444014092300) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 900803493190172696) (lf 6375858207) (lf 6375858207)) (node (lf 972891882211803272) (lf 1144050653250650176) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1876069) (lf 1103496269055787046) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 909828289731313684) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 83571943604235) (lf 7010555471708161441828) (lf 319495)) (node (lf 103915728511147) (lf 119860995244116) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085556881) (lf 9371954915616207143002) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056437) (lf 1103496271471706186) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 100064618348598) (lf 936853188446388286) (lf 3288473613)) (node (lf 135802102669479) (lf 9371864818334892130348) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287234073) (lf 1103473177566429196) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720444884563509310) (lf 7231889363602151653384) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84122774184073) (lf 123154362876000) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681079912863791333380) (lf 9150593966940080570422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825364451359) (lf 1103475377529241626) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227941) (lf 7453232280287582666764) (lf 3227941) (lf 3227941))) (node (node (lf 123155906756752) (lf 8265096191712208519192) (lf 123155906756752) (lf 123155906756752)) (node (lf 1679437) (lf 8412697192288196706376) (lf 1679437) (lf 1679437)) (node (lf 61029808136231) (lf 1130517867088445482) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 7969903248337021779988) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 882806692101259286) (lf 286739)) (node (lf 10773348923200854310916) (lf 119858310889516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724033677) (lf 8486457149184428113996) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076604459) (lf 134702926594110) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 1026904286984699928) (lf 855785095410728998) (lf 352267)) (node (lf 7449468971) (lf 136354743648356) (lf 7449468971) (lf 7449468971)) (node (lf 51132995625029) (lf 1117018059967381604) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 7969624018563054534664) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 981894678989979720) (lf 999913478834339920) (lf 5570224147)) (node (lf 4228210715) (lf 9150611975841031946284) (lf 4228210715) (lf 4228210715)) (node (lf 136904298930329) (lf 1103464382010146836) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260675) (lf 7674728314962298044424) (lf 3260675) (lf 3260675))) (node (node (lf 6107127827) (lf 116558433779736) (lf 6107127827) (lf 6107127827)) (node (lf 56630151028807) (lf 1035940071326974016) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332690018385) (lf 134702523777060) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 828744804740546580) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3359091) (lf 828753601236353050) (lf 1335443)) (node (lf 100617059360931) (lf 136351656640566) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989319) (lf 1035940071595622476) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324303) (lf 134702925660222) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13758734477) (lf 14228185172) (lf 855785095679164458) (lf 13758734477)) (node (lf 35737416622125) (lf 819749697295401004) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307415701) (lf 1103475376321282056) (lf 119311307415701) (lf 119311307415701)) (node (lf 25233924214) (lf 675614715594063880) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268876947) (lf 112157300195339) (lf 972891874627551302) (lf 10268876947)) (node (lf 105015575691422) (lf 7822320307239519846454) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245001371) (lf 137998641971220) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 5682263784414951669772) (lf 3195149) (lf 3195149))) (node (node (lf 1810581) (lf 774702705905336344) (lf 1810581) (lf 1810581)) (node (lf 48933703852041) (lf 1026943867054456896) (lf 48933703852041) (lf 48933703852041)) (node (lf 9445746397716005191888) (lf 1103478676869480486) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440961) (lf 8781397857995132813332) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 909811792090808346) (lf 10000343173)) (node (lf 94569476931722) (lf 125357748158536) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396576851988690042896) (lf 9150611997831264501844) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958065) (lf 1130525565414785092) (lf 1958065) (lf 1958065))) (node (node (lf 1302667) (lf 16643981323) (lf 972878686393663536) (lf 1302667)) (node (lf 1499191) (lf 8412616112101741101100) (lf 1499191) (lf 1499191)) (node (lf 1108007568621060246) (lf 1103500665089097736) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2105589) (lf 738665110377365512) (lf 2105589) (lf 2105589))) (node (node (lf 12282175639) (lf 1026940568519524363) (lf 12282175639) (lf 12282175639)) (node (lf 14161584323) (lf 8486457137089800208438) (lf 14161584323) (lf 14161584323)) (node (lf 14832853205) (lf 137998776188950) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 7969669056758351577100) (lf 3211543) (lf 3211543))) (node (node (lf 1826975) (lf 1026904284635594776) (lf 1826975) (lf 1826975)) (node (lf 99740291179273090748661770) (lf 8412634141893413404744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1603336999258325028) (lf 1103503965637296166) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 1071957876316946452) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1368199) (lf 10201653272) (lf 855785095276511268) (lf 1368199)) (node (lf 103915728511141) (lf 14227947604) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399313) (lf 9150621008329054142554) (lf 14027399313) (lf 14027399313)) (node (lf 2056439) (lf 1130525565817438282) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 1008906381149601846) (lf 107764488126532) (lf 5436219409)) (node (lf 105015642742935) (lf 954857686116761644) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900403601361141784) (lf 1103478675124649996) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 140203773386943) (lf 7231916385199915925512) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14563877015) (lf 1117015862219309152) (lf 14563877015) (lf 14563877015)) (node (lf 125907840311491) (lf 9371972910223507357750) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321435) (lf 138001058578458) (lf 15101321435) (lf 15101321435)) (node (lf 3260711) (lf 828759097855049740) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 9150539907251877609496) (lf 2886000675) (lf 2886000675)) (node (lf 59928551710789) (lf 8412724213885960978504) (lf 59928551710789) (lf 59928551710789)) (node (lf 15504007335) (lf 1103512761998884906) (lf 15504007335) (lf 15504007335)) (node (lf 3359067) (lf 8191327227616722354196) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 972878684648833046) (lf 1106053)) (node (lf 125355869642914) (lf 11543593004) (lf 125355869642914) (lf 125355869642914)) (node (lf 936861435992506508) (lf 8265123241897275113548) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13355929156955920744490) (lf 134703731900490) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1400971) (lf 1116976279532273688) (lf 936849888703545382) (lf 1400971)) (node (lf 11879702699) (lf 139653412798566) (lf 11879702699) (lf 11879702699)) (node (lf 51133264076821) (lf 1144050653250650218) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986798647) (lf 6493920521460625080328) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 109960223342664) (lf 7969930293024530235454) (lf 14161191059)) (node (lf 21072527386) (lf 1116987273641803820) (lf 21072527386) (lf 21072527386)) (node (lf 51133398278171) (lf 1103473178103300116) (lf 51133398278171) (lf 51133398278171)) (node (lf 3350935) (lf 909801896486158344) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 126454038577176) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106405347334) (lf 981901273039798336) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1585320401457315920) (lf 134701180829732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408183) (lf 693635711173345300) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3506547) (lf 765696603746287642) (lf 1089541)) (node (lf 819750800901554310) (lf 14227767360) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966989007) (lf 9372062994310682837068) (lf 14966989007) (lf 14966989007)) (node (lf 13503584176538449985582) (lf 1130517868430622782) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 253969) (lf 14630871130) (lf 999900283755282474) (lf 253969)) (node (lf 11215908654132681342992) (lf 954857684640202796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9002984002601856041108) (lf 134702523547656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249018073) (lf 8781325793804024987656) (lf 17249018073) (lf 17249018073))) (node (node (lf 954846693886673028) (lf 1144026463994478603) (lf 8191327260602071187536) (lf 954846693886673028)) (node (lf 1144019320927797406) (lf 9371846809433940754486) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9224371956933029609626) (lf 1130488178931875862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 6493920523659648335884) (lf 3162383) (lf 3162383))) (node (node (lf 14832279693) (lf 7379517368183718068248) (lf 14832279693) (lf 14832279693)) (node (lf 114912455598217) (lf 1144037459110920256) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778806339) (lf 1103486373450989606) (lf 6778806339) (lf 6778806339)) (node (lf 3195205) (lf 828759098391920660) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 747687702794911780) (lf 11074117765)) (node (lf 26941055131661) (lf 139651399532616) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 9371981933915436531796) (lf 123709085573325) (lf 123709085573325)) (node (lf 1712305) (lf 134704133701702) (lf 1712305) (lf 1712305))) (node (node (lf 1433735) (lf 918828891312324652) (lf 882802288686039088) (lf 1433735)) (node (lf 1396180759832092694) (lf 9371846803936382615596) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1777753) (lf 1103512759717183496) (lf 1777753) (lf 1777753)) (node (lf 2007229) (lf 828753600028393480) (lf 2007229) (lf 2007229))) (node (node (lf 6715326495144419672198) (lf 119856096428122) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1017928978064244931) (lf 8265123229802647207990) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15101305037) (lf 1130517865746268182) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 7453178237092054122508) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 7822320290746845429784) (lf 12819095703) (lf 12819095703)) (node (lf 120410416455883) (lf 8043735289215570313288) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369789605) (lf 1130500274902138922) (lf 15369789605) (lf 15369789605)) (node (lf 3178833) (lf 7674728321559367811092) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9739988966106397196292) (lf 774702708119928856) (lf 972878685588357156) (lf 9739988966106397196292)) (node (lf 846773498580123812) (lf 125358956118106) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12470404363979179180050) (lf 9372063002007264231514) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056419) (lf 1103503968455868496) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 109960223064128) (lf 999906881764573252) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 8412697176895033917484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 1103489670241091596) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099197104318) (lf 855785093397463048) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10268876937) (lf 126452897759334) (lf 10268876937) (lf 10268876937)) (node (lf 125908377215173) (lf 1144014369366818870) (lf 125908377215173) (lf 125908377215173)) (node (lf 140202833862863) (lf 137999044624410) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 855785093665898508) (lf 3195179) (lf 3195179))) (node (node (lf 15235063971) (lf 1008889886529028120) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 8486529204579442917448) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365720846502) (lf 1130507971886301232) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539291) (lf 8191048005539336503318) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 7969741119849947774998) (lf 155653)) (node (lf 15235113123) (lf 1143997876692402200) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 9371981927318366765128) (lf 114912724082885) (lf 114912724082885)) (node (lf 16711999689) (lf 1130514568956166192) (lf 16711999689) (lf 16711999689))) (node (node (lf 7379382255801213173892) (lf 900803497418096664) (lf 7969876235535350530084) (lf 7379382255801213173892)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 1035951066711900256) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 1130534363252768862) (lf 1728691) (lf 1728691))) (node (node (lf 1712273) (lf 9329000512) (lf 122058139484230) (lf 1712273)) (node (lf 136901614297241) (lf 8412724198492798189612) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564270233) (lf 1103496267310956556) (lf 14564270233) (lf 14564270233)) (node (lf 17249018081) (lf 972878683709308936) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416393353) (lf 139646433312779) (lf 12416393353) (lf 12416393353)) (node (lf 125908377182341) (lf 109958276907072) (lf 125908377182341) (lf 125908377182341)) (node (lf 140202699612367) (lf 1130525562596212762) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178801) (lf 972878683977744396) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138823) (lf 3506539) (lf 936831191234428950) (lf 1138823)) (node (lf 1368103) (lf 112162400469046) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 9371927886321861476428) (lf 5436465227) (lf 5436465227)) (node (lf 7315693645) (lf 138003206307928) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017446539126980612) (lf 12214919222) (lf 936839987327451174) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 7379517379178834346028) (lf 12819226795) (lf 12819226795)) (node (lf 12544182333624451366932) (lf 1103464381204840456) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2089207) (lf 7674512142180183867400) (lf 2089207) (lf 2089207))) (node (node (lf 14161240211) (lf 954875276826345483) (lf 7674755369545411149892) (lf 14161240211)) (node (lf 8523358271) (lf 954863182198341686) (lf 8523358271) (lf 8523358271)) (node (lf 12765570287955625001034) (lf 1130500273425743892) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178761) (lf 8191264170624869285896) (lf 3178761) (lf 3178761))) (node (node (lf 1810587) (lf 774702703086764056) (lf 1810587) (lf 1810587)) (node (lf 40136939708425) (lf 1144030862041055296) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321425) (lf 1103500666968145956) (lf 15101321425) (lf 15101321425)) (node (lf 3440955) (lf 6494001592850987663380) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 909828290133966874) (lf 1409392645)) (node (lf 1400875) (lf 868416) (lf 1400875) (lf 1400875)) (node (lf 1071978771065200842) (lf 9371927890719907987540) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 17114718415) (lf 134703328313412) (lf 17114718415) (lf 17114718415))) (node (node (lf 647199) (lf 15435874311) (lf 972870983906541610) (lf 647199)) (node (lf 12282388643) (lf 94565114052652) (lf 12282388643) (lf 12282388643)) (node (lf 16577716441) (lf 1130511267736879112) (lf 16577716441) (lf 16577716441)) (node (lf 2089211) (lf 7969687068957837836296) (lf 2089211) (lf 2089211))) (node (node (lf 10256524826167014998022) (lf 116555346771979) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 21475369008) (lf 8486421108292781178934) (lf 21475369008) (lf 21475369008)) (node (lf 6241869909) (lf 1103478675795738646) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 7453151215494289850380) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 8412535036313332006936) (lf 6375596059) (lf 6375596059)) (node (lf 119311039013001) (lf 1144040757645852736) (lf 119311039013001) (lf 119311039013001)) (node (lf 15504007363) (lf 137999849930790) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 855785094202769428) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3441023) (lf 765702101304426532) (lf 1105927)) (node (lf 11068532859376786292772) (lf 13691076684) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085556937) (lf 8486511200076538052698) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 138003608223814) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 94565113888779) (lf 882809992917844030) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 8486421102795223040044) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 1130488178260787212) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826438225983) (lf 8781397851398063046664) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945329673) (lf 1144034161448697946) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042054213) (lf 8412724203990356328502) (lf 55531042054213) (lf 55531042054213)) (node (lf 1826911) (lf 1103472078994309146) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 7969732107153134878732) (lf 3326235) (lf 3326235))) (node (node (lf 1253521) (lf 9371846792941266337816) (lf 1253521) (lf 1253521)) (node (lf 981897982156300426) (lf 9150539933640156676168) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 56631493189671) (lf 1130511270018580522) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342675) (lf 999880487445512212) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 792716002487304214) (lf 155659)) (node (lf 6778298403) (lf 109962706092076) (lf 6778298403) (lf 6778298403)) (node (lf 112713566560397) (lf 8043735291414593568844) (lf 112713566560397) (lf 112713566560397)) (node (lf 136354878750920) (lf 1130525564072607792) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1138699) (lf 981868290710913048) (lf 828755801064947750) (lf 1138699)) (node (lf 7449485359) (lf 139653010145376) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1144037459111002208) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 6493884492663606050824) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 918844284475113544) (lf 999910180299456586) (lf 1812111379)) (node (lf 136351858475160) (lf 9371954890327439704108) (lf 136351858475160) (lf 136351858475160)) (node (lf 123709622493337) (lf 1130525561656688652) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195139) (lf 7969849198544423469064) (lf 3195139) (lf 3195139))) (node (node (lf 7969822186296669536392) (lf 10201071640) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8412670170696942895236) (lf 981896874993221696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9371954918371161129118) (lf 1103475378200330276) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375413) (lf 936825693676290060) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3309935) (lf 8781623039076013375510) (lf 1204363)) (node (lf 10847144907794593103878) (lf 125356540198966) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 9371954907919625748556) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 138004682702958) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 13758505101) (lf 13422878792) (lf 8781623047872106397734) (lf 13758505101)) (node (lf 16040583343) (lf 8264961094718503436332) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 1130493675550572552) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023607) (lf 6124994647185017716744) (lf 2023607) (lf 2023607))) (node (node (lf 5704458261) (lf 1008918475777507404) (lf 8781623064364780814404) (lf 5704458261)) (node (lf 8523341855) (lf 100062672191542) (lf 8523341855) (lf 8523341855)) (node (lf 122610379350219) (lf 1130507970007253012) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 8781623031379431981064) (lf 3293449) (lf 3293449))) (node (node (lf 14832328845) (lf 8264916047727113371672) (lf 14832328845) (lf 14832328845)) (node (lf 48933703852101) (lf 119853881704512) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101272273) (lf 1130534359360454692) (lf 15101272273) (lf 15101272273)) (node (lf 3350935) (lf 747678906701889556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 1071957876719599642) (lf 4630683653)) (node (lf 783720904639398026) (lf 116561655005256) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388905489) (lf 9150593983432754987092) (lf 44535388905489) (lf 44535388905489)) (node (lf 1144045712428351662) (lf 1103500669115629636) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1302673) (lf 1106026) (lf 882806693846089776) (lf 1302673)) (node (lf 2523156) (lf 7822320301741961707564) (lf 2523156) (lf 2523156)) (node (lf 16577716375) (lf 1130514566271811592) (lf 16577716375) (lf 16577716375)) (node (lf 2105595) (lf 6493992579054663139336) (lf 2105595) (lf 2105595))) (node (node (lf 100615582834835) (lf 1144030862041055243) (lf 100615582834835) (lf 100615582834835)) (node (lf 5570601027) (lf 8043735279319965663286) (lf 5570601027) (lf 5570601027)) (node (lf 6241820749) (lf 1130507970141470742) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 8781316788803793485836) (lf 3277077) (lf 3277077))) (node (node (lf 1302683) (lf 954846689523925016) (lf 1302683) (lf 1302683)) (node (lf 1663051) (lf 7822338331533634011208) (lf 1663051) (lf 1663051)) (node (lf 59930162520133) (lf 1130517866820010022) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424585) (lf 936849887495585812) (lf 3424585) (lf 3424585)))) (node (node (node (lf 581639) (lf 1105931) (lf 792723699068698660) (lf 581639)) (node (lf 97318390292621) (lf 123159530176596) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432081) (lf 8486529214475047567450) (lf 14027432081) (lf 14027432081)) (node (lf 2007267) (lf 1130517869235929162) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 900819990092513334) (lf 972881985465417790) (lf 5435957261)) (node (lf 105015642841255) (lf 8043735273822407524396) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769369) (lf 1130494775330652172) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884026638398) (lf 765686708141637640) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101715094462613) (lf 123152416636939) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926681115941660810297348) (lf 9371954895824997842998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12913153249393756454942) (lf 1130496975293464602) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162407) (lf 828755799320117260) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 8412670144302153367576) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 981894677043822664) (lf 44535388921925) (lf 44535388921925)) (node (lf 65427854647335) (lf 1103500667370799146) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490133) (lf 7969930269934786052116) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 101165136658454) (lf 548883)) (node (lf 125905692565667) (lf 123156845821996) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301325) (lf 954875278302806092) (lf 121510062301325) (lf 121510062301325)) (node (lf 13355938164705535475786) (lf 138001461477438) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 614411) (lf 1026904284635267083) (lf 882806693175001126) (lf 614411)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (node (lf 51132995624981) (lf 9372063007504822370404) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 8781280757807751200776) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1008916276754251848) (lf 1071971072872398928) (lf 10134659219)) (node (lf 21072691242) (lf 1035922479409578028) (lf 21072691242) (lf 21072691242)) (node (lf 9150593986187708924056) (lf 1130485979774369812) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3293443) (lf 7969876220142187741192) (lf 3293443) (lf 3293443))) (node (node (lf 10404368998033136959498) (lf 119856968712216) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027628456416746422278) (lf 112157300195392) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 12986944728738600517712) (lf 1103486373316771876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506485) (lf 7231799298206673846292) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3391859) (lf 7453232287984164061210) (lf 1597587)) (node (lf 127005338427555) (lf 139650191573046) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449731143) (lf 9371981929517390020684) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 138001460543550) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7527046280383705464964) (lf 14227767307) (lf 882806693443436586) (lf 7527046280383705464964)) (node (lf 35737416605713) (lf 9371765739143089799212) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330671253) (lf 1130496974085505032) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161176) (lf 7674521149379438624776) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14295408787) (lf 112159515033676) (lf 999913472794427462) (lf 14295408787)) (node (lf 139650796011694) (lf 8265042165009354391606) (lf 139650796011694) (lf 139650796011694)) (node (lf 120410684874907) (lf 1130514567077117972) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 6051198665889813790732) (lf 3244301) (lf 3244301))) (node (node (lf 1548429) (lf 9150359763266782461976) (lf 1548429) (lf 1548429)) (node (lf 12101460469257547055112) (lf 1035951066443415616) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1859683) (lf 1130500274633703462) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 828755799856988180) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 936833390257684506) (lf 11074084997)) (node (lf 95668988559498) (lf 126457259802696) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396644407632502292496) (lf 9371972926716181774420) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040730801) (lf 1103512763743715396) (lf 16040730801) (lf 16040730801))) (node (node (lf 1433739) (lf 16644137080) (lf 999900284157935664) (lf 1433739)) (node (lf 34638307581975) (lf 8486403088396713525292) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254427451542) (lf 1130522262853320712) (lf 135254427451542) (lf 135254427451542)) (node (lf 2105565) (lf 7674584199774221926408) (lf 2105565) (lf 2105565))) (node (node (lf 10671546515) (lf 1026940571136852058) (lf 10671546515) (lf 10671546515)) (node (lf 15235326147) (lf 954863183674900534) (lf 15235326147) (lf 15235326147)) (node (lf 14832853197) (lf 1103492969447112726) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 6272586616372495335436) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 83569997774872) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385855918090) (lf 918844282260521032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13134568224772871192612) (lf 1130525563401519142) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293515) (lf 855765297758978068) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 10201686040) (lf 882806693040783396) (lf 1122313)) (node (lf 97318390243469) (lf 136353669906516) (lf 97318390243469) (lf 97318390243469)) (node (lf 8265082710607389065360) (lf 9371981937213971415130) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023651) (lf 1103512764146368586) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 1035927978913873974) (lf 909834889216999492) (lf 9731940489)) (node (lf 135802505322663) (lf 9150539918246993887276) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 1130500272888872972) (lf 15101272277) (lf 15101272277)) (node (lf 9445881521099734106334) (lf 792708305905909768) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715094462601) (lf 1144037459715145824) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377182403) (lf 1035927976967716918) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202833862875) (lf 1130507970409906202) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309863) (lf 792710504929165324) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 8412697165899917639704) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 1008916274808094792) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577847527) (lf 1130534359763107882) (lf 16577847527) (lf 16577847527)) (node (lf 3391835) (lf 8781623037976501747732) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1071957876451164182) (lf 1138821)) (node (lf 1026915284114751620) (lf 136350985551916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990906280989769868) (lf 8412697194487219961932) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13355938164155175485482) (lf 138002266783818) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1663115) (lf 1116976279800709144) (lf 972878685722574886) (lf 1663115)) (node (lf 11879702695) (lf 16643981418) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 1103458883646619656) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 828743704423596040) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403111059) (lf 109960491778120) (lf 8781587032269226901566) (lf 10403111059)) (node (lf 1548461) (lf 1144008871808679980) (lf 1548461) (lf 1548461)) (node (lf 51133398212635) (lf 1130494775867523092) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 936823494653034504) (lf 3449251) (lf 3449251))) (node (node (lf 981871590588432522) (lf 10201415704) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12027736546106338197510) (lf 1008922871206674496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1585320401323098192) (lf 137999715713060) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424567) (lf 828752501322055700) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3252619) (lf 7453250302382673575962) (lf 872488965)) (node (lf 1035923583015338118) (lf 14630469696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 8265123246295321624660) (lf 16040730831) (lf 16040730831)) (node (lf 13503584176538181550126) (lf 1103500668712976446) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 253963) (lf 15033491552) (lf 1071957877793341482) (lf 253963)) (node (lf 1369129474381430800) (lf 981879282807078956) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9003002017000365523092) (lf 138001058430984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018041) (lf 6125012661583527231496) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237015) (lf 981901276328181844) (lf 8781623070961850581072) (lf 1237015)) (node (lf 1144019320927797406) (lf 7822338321638029361206) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9224362949183415074970) (lf 1103472078725873686) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 828743704692031500) (lf 3211535) (lf 3211535))) (node (node (lf 990895282450497676) (lf 7527091320773662916632) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14564270277) (lf 125351439925312) (lf 14564270277) (lf 14564270277)) (node (lf 7181492323) (lf 1130507971215212582) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 7231916391796985692180) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 7969741127546529169444) (lf 13221601413)) (node (lf 24741897609229) (lf 116561923440716) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 1117009263874359380) (lf 14027448525) (lf 14027448525)) (node (lf 17248690353) (lf 138002668585030) (lf 17248690353) (lf 17248690353))) (node (node (lf 1695879) (lf 954857684640038923) (lf 7969876242132420296752) (lf 1695879)) (node (lf 1396180759362191382) (lf 7822338316140471222316) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 53332287332425) (lf 1130534357481406472) (lf 53332287332425) (lf 53332287332425)) (node (lf 1810621) (lf 7231871349203642138632) (lf 1810621) (lf 1810621))) (node (node (lf 1253401) (lf 1117012563684425818) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 8412697182392592056374) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 1103500666028621846) (lf 1843421) (lf 1843421)) (node (lf 3424537) (lf 8191048000041778364428) (lf 3424537) (lf 3424537))) (node (node (lf 14966579351) (lf 8043681219631762702360) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 8265096218100487585864) (lf 120410282221763) (lf 120410282221763)) (node (lf 15369543845) (lf 134702523826218) (lf 15369543845) (lf 15369543845)) (node (lf 3211601) (lf 8781532965983954173972) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760533807327459983364) (lf 819738704125280280) (lf 999900283352629284) (lf 79791760533807327459983364)) (node (lf 792728653582860428) (lf 126458467762266) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1745107) (lf 8486529217773582450784) (lf 1745107) (lf 1745107)) (node (lf 2056403) (lf 1130525566220091472) (lf 2056403) (lf 2056403))) (node (node (lf 1187977) (lf 109960491499584) (lf 1071964475802632260) (lf 1187977)) (node (lf 9076653869361651925142) (lf 8486484153190006341676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 134699570216972) (lf 15101272265) (lf 15101272265)) (node (lf 17249067257) (lf 882806691161735176) (lf 17249067257) (lf 17249067257))) (node (node (lf 12416393365) (lf 1117019160485757030) (lf 12416393365) (lf 12416393365)) (node (lf 117111478853765) (lf 9372062982216054931510) (lf 117111478853765) (lf 117111478853765)) (node (lf 140202833862815) (lf 1103492969715548186) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 882806691430170636) (lf 3244331) (lf 3244331))) (node (node (lf 11476983971) (lf 9150593950447406153752) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140365) (lf 1026930673317609544) (lf 51132727140365) (lf 51132727140365)) (node (lf 1892581) (lf 1103489672657010736) (lf 1892581) (lf 1892581)) (node (lf 3342685) (lf 738672806958759958) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 828755799991205910) (lf 286725)) (node (lf 8338730055520019054755) (lf 9372062965723380514840) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301387) (lf 1117002666804592712) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040037) (lf 1103496269726875696) (lf 2040037) (lf 2040037))) (node (node (lf 900799099506311300) (lf 900803497686532120) (lf 936838887815823396) (lf 900799099506311300)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 9150621011627589025888) (lf 1728707) (lf 1728707)) (node (lf 9224480056518695862450) (lf 5460866824533992112136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027202705) (lf 136348502523968) (lf 130854232637510) (lf 14027202705)) (node (lf 12416630936) (lf 8486511174787770613804) (lf 12416630936) (lf 12416630936)) (node (lf 16711884953) (lf 1130517865075179532) (lf 16711884953) (lf 16711884953)) (node (lf 2105569) (lf 999900281473581064) (lf 2105569) (lf 2105569))) (node (node (lf 14563877001) (lf 1144050653854679160) (lf 14563877001) (lf 14563877001)) (node (lf 8412670172896167502018) (lf 1117002666804314176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140202699612319) (lf 1130534358689366042) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211569) (lf 855760899712466956) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3162479) (lf 972859988790263830) (lf 1204359)) (node (lf 56628540137507) (lf 116560447045686) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465223) (lf 8412724216084984234060) (lf 5436465223) (lf 5436465223)) (node (lf 7315693613) (lf 134705074077790) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797121270329483274) (lf 12214255627) (lf 972868784883286054) (lf 9887797121270329483274)) (node (lf 16040452267) (lf 7527091331768779194412) (lf 16040452267) (lf 16040452267)) (node (lf 12544200349672429617172) (lf 1130485978969063432) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114783927) (lf 7969660047360073564168) (lf 17114783927) (lf 17114783927))) (node (node (lf 7748434236364146507923) (lf 954875280517398604) (lf 7969930296323065118788) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 981884780365217846) (lf 69823350956087) (lf 69823350956087)) (node (lf 12765570287955625000986) (lf 134702523645972) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211529) (lf 7969930263337716285448) (lf 3211529) (lf 3211529))) (node (node (lf 10403094669) (lf 7379472332187444281368) (lf 10403094669) (lf 10403094669)) (node (lf 48933703852103) (lf 1008926169741606976) (lf 48933703852103) (lf 48933703852103)) (node (lf 17248821471) (lf 1103503965503078436) (lf 17248821471) (lf 17248821471)) (node (lf 3473723) (lf 828753600833699860) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 936849887898239002) (lf 2483134469)) (node (lf 58826892337187) (lf 16643981376) (lf 58826892337187) (lf 58826892337187)) (node (lf 1712209) (lf 8412724220483030745172) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 138001863196740) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723245044590002182) (lf 15436144742) (lf 7969903260431649685546) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 1116987273641459756) (lf 12282388627) (lf 12282388627)) (node (lf 14967054487) (lf 134699301781512) (lf 14967054487) (lf 14967054487)) (node (lf 2056411) (lf 8191047997842755108872) (lf 2056411) (lf 2056411))) (node (node (lf 10256632912558071889926) (lf 1117009264881107028) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1597507) (lf 918834386655871030) (lf 1597507) (lf 1597507)) (node (lf 6241869901) (lf 1130500273559961622) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 7674512144379207122956) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 819738702179123224) (lf 4228112407) (lf 4228112407)) (node (lf 14027399305) (lf 136347495776320) (lf 14027399305) (lf 14027399305)) (node (lf 15504007331) (lf 1103492970520854566) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 882806691967041556) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 3506559) (lf 7969759141945038684196) (lf 73735)) (node (lf 11068532857727317475340) (lf 136353133035596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027432137) (lf 1008926170412744794) (lf 14027432137) (lf 14027432137)) (node (lf 203417570787410) (lf 134706147213382) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1187857) (lf 94567328989228) (lf 104465953243198) (lf 1187857)) (node (lf 105015777091735) (lf 918828889097732140) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865689) (lf 1103472078054785036) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884563640414) (lf 6494019600652427411464) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1261056275853246472) (lf 1026943869403299936) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 55531042086981) (lf 8486511180285328752694) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825498701915) (lf 1130493676758532122) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178789) (lf 828753600296828940) (lf 3178789) (lf 3178789))) (node (node (lf 1843353) (lf 7822338305145354944536) (lf 1843353) (lf 1843353)) (node (lf 981896882577490058) (lf 9371900862525073948744) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 65428391780423) (lf 138000118366250) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391829) (lf 1071938082557181972) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 7969786155846221561878) (lf 286731)) (node (lf 3020201989) (lf 112161729380396) (lf 3020201989) (lf 3020201989)) (node (lf 121509793849485) (lf 8265096220299510841420) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030211084363) (lf 1103512762401538096) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 106507) (lf 1008889888475185176) (lf 828759099599880230) (lf 106507)) (node (lf 3154468903) (lf 126459138850916) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 9372063005305799114848) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 828739306377019400) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 954873081225707592) (lf 1071967774337515594) (lf 5570207763)) (node (lf 136351858475160) (lf 8486529189186280128556) (lf 136351858475160) (lf 136351858475160)) (node (lf 119311307448473) (lf 1103512759985618956) (lf 119311307448473) (lf 119311307448473)) (node (lf 3227907) (lf 8191210127429340741640) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 109961363914776) (lf 1269787) (lf 1269787)) (node (lf 8412670172895966150788) (lf 1008918473160097856) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 1130496975964553252) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 972854491232124940) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3342703) (lf 7453223280784909303834) (lf 1335435)) (node (lf 10847144912193109417990) (lf 126456051843126) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989323) (lf 1026932872340865100) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833871) (lf 1103489673596534846) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11610988677) (lf 13422911560) (lf 828759099868315690) (lf 11610988677)) (node (lf 8781505959783715651750) (lf 8412535047308448284716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237829) (lf 1103473177297993736) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 828744803935240200) (lf 2039929) (lf 2039929))) (node (node (lf 5704425477) (lf 1008918476045942860) (lf 936859778536783942) (lf 5704425477)) (node (lf 140200551833775) (lf 1116992771199598646) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245066955) (lf 1103489670777962516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 8781650052977196253192) (lf 3326217) (lf 3326217))) (node (node (lf 1220749) (lf 8412490000317058220056) (lf 1220749) (lf 1220749)) (node (lf 44535120437257) (lf 1117012562409111616) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248821465) (lf 1103475378334548006) (lf 17248821465) (lf 17248821465)) (node (lf 3375425) (lf 7453232284685629177876) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 8191210137324945391642) (lf 4630814725)) (node (lf 783720904639398026) (lf 119860189937736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750363153) (lf 9371954912317672259668) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105583) (lf 1130522266879852612) (lf 2105583) (lf 2105583))) (node (node (lf 1433745) (lf 1138794) (lf 101166881488944) (lf 1433745)) (node (lf 20669825044) (lf 8043681230626878980140) (lf 20669825044) (lf 20669825044)) (node (lf 135254830153938) (lf 1103496267042521096) (lf 135254830153938) (lf 135254830153938)) (node (lf 2056413) (lf 828752500516749320) (lf 2056413) (lf 2056413))) (node (node (lf 10268893331) (lf 1008926169741606923) (lf 10268893331) (lf 10268893331)) (node (lf 5033746499) (lf 8265096208204882935862) (lf 5033746499) (lf 5033746499)) (node (lf 12839366271999406669900) (lf 1103489670912180246) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3326229) (lf 828744804203675660) (lf 3326229) (lf 3326229))) (node (node (lf 1302679) (lf 981868287690801176) (lf 1302679) (lf 1302679)) (node (lf 58829979623499) (lf 8043699260418551283784) (lf 58829979623499) (lf 58829979623499)) (node (lf 1603340847750594628) (lf 1103500667102363686) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3162443) (lf 972878684514615316) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122439) (lf 100064618266635) (lf 7674638258362913259556) (lf 1122439)) (node (lf 103915460059301) (lf 125358553464916) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206729) (lf 1026940568922259546) (lf 15101206729) (lf 15101206729)) (node (lf 2007251) (lf 1103500669518282826) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 918834388602028086) (lf 999903583229689918) (lf 3288473609)) (node (lf 105015642841239) (lf 8265096202707324796972) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426767385) (lf 1103475376589717516) (lf 66526426767385) (lf 66526426767385)) (node (lf 141304358756543) (lf 7969759126551875895304) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10268893321) (lf 1117015860944044039) (lf 10268893321) (lf 10268893321)) (node (lf 117111478853827) (lf 1026920777712959542) (lf 117111478853827) (lf 117111478853827)) (node (lf 105785658228184424664121374) (lf 1130500273828397082) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 7453250294686092181516) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 8486457120597125791768) (lf 2617548835) (lf 2617548835)) (node (lf 59928820162635) (lf 9150566955237920948296) (lf 59928820162635) (lf 59928820162635)) (node (lf 13208400242012121219110) (lf 1130522265135022122) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539285) (lf 8191291198819703324692) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 909828289865531414) (lf 548899)) (node (lf 125905692565637) (lf 125355869110316) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793800333) (lf 9150539935839179931724) (lf 121509793800333) (lf 121509793800333)) (node (lf 13355938164705535475754) (lf 134703329247300) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1155211) (lf 1035911486239457304) (lf 101166210400294) (lf 1155211)) (node (lf 7449468967) (lf 15435907174) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 1117019159479009382) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 5534689829625983565832) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 1008916277022687304) (lf 1071975470918910040) (lf 10403094675)) (node (lf 21072691226) (lf 9150620983040286703660) (lf 21072691226) (lf 21072691226)) (node (lf 1794139) (lf 1103466581033435156) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 8191237149027105013768) (lf 3318163) (lf 3318163))) (node (node (lf 10671579283) (lf 123155503644696) (lf 10671579283) (lf 10671579283)) (node (lf 98531217785703672605851654) (lf 1117004865827602496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348696) (lf 1130507971080994852) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522869) (lf 675621312663830548) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3424627) (lf 828755800259641370) (lf 1597603)) (node (lf 127005875298467) (lf 13422362688) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1117004865827848268) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 1130514569895690302) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 139275) (lf 14228217940) (lf 936849888971980842) (lf 139275)) (node (lf 11215908654132681342992) (lf 900814488306450476) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406084) (lf 1103478674856214536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 25233924184) (lf 7969669054559328321544) (lf 25233924184) (lf 25233924184))) (node (node (lf 14295441557) (lf 1117004866834595916) (lf 999917870841004102) (lf 14295441557)) (node (lf 139650796011678) (lf 900819988146356278) (lf 139650796011678) (lf 139650796011678)) (node (lf 9224371956933029675210) (lf 1130517865612050452) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 6124985642184786214924) (lf 3293453) (lf 3293453))) (node (node (lf 1810573) (lf 9371720692151699734552) (lf 1810573) (lf 1810573)) (node (lf 119311039013061) (lf 123152416636992) (lf 119311039013061) (lf 119311039013061)) (node (lf 6913040483) (lf 134702523793446) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 7231889370199221420052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 972862187813519386) (lf 13221568645)) (node (lf 1417261) (lf 13422641224) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 1035944469642133588) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105553) (lf 1130534361507938372) (lf 2105553) (lf 2105553))) (node (node (lf 1695883) (lf 17046683659) (lf 1071957878195994672) (lf 1695883)) (node (lf 65424633159703) (lf 900814490588217388) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254830153878) (lf 1103503963624030216) (lf 135254830153878) (lf 135254830153878)) (node (lf 2105533) (lf 7969732104954111623176) (lf 2105533) (lf 2105533))) (node (node (lf 12282159251) (lf 1035947770123173978) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 9150539923744552026166) (lf 14161633475) (lf 14161633475)) (node (lf 1810651) (lf 1130514567211335702) (lf 1810651) (lf 1810651)) (node (lf 3277079) (lf 7010456379322219577356) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 1143997876692058136) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385788735498) (lf 9150503904843137646664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1603340847750348836) (lf 1130534359494672422) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3391821) (lf 882786895523250196) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133852209157) (lf 774702707851493400) (lf 101166076182564) (lf 40133852209157)) (node (lf 103915728511117) (lf 139652204838996) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1117012562409242714) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 1130534361910591562) (lf 2023635) (lf 2023635))) (node (node (lf 1187981) (lf 1116992772206690358) (lf 936856486981271620) (lf 1187981)) (node (lf 135802505322647) (lf 9371900847131911159852) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564368585) (lf 134702523580428) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099734106302) (lf 7969786148149640167432) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 119307280507017) (lf 125351439925259) (lf 119307280507017) (lf 119307280507017)) (node (lf 117111747322053) (lf 9150620988537844842550) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321423) (lf 1103489671180615706) (lf 15101321423) (lf 15101321423)) (node (lf 3326247) (lf 7674638245168773726220) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 8412724187497681911832) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140421) (lf 9150593976835685220424) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911015) (lf 134702523875376) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 6272586621870053474326) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 8191210135125922136086) (lf 1204357)) (node (lf 125355399856260) (lf 139649520484396) (lf 125355399856260) (lf 125355399856260)) (node (lf 990904631520952460) (lf 8486484170782192386124) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315742821) (lf 134704134553680) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155085) (lf 1143997877296545816) (lf 999900283486847014) (lf 1155085)) (node (lf 12819243183) (lf 17046683754) (lf 12819243183) (lf 12819243183)) (node (lf 51132995510293) (lf 1130480481410842632) (lf 51132995510293) (lf 51132995510293)) (node (lf 2040055) (lf 7231790284410349322248) (lf 2040055) (lf 2040055))) (node (node (lf 12013723795) (lf 1117002667811340360) (lf 936856480001867844) (lf 12013723795)) (node (lf 1564735) (lf 9372062976718496792620) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 1103475377126588436) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 972852292208869384) (lf 3514795) (lf 3514795))) (node (node (lf 1269909) (lf 136349643374616) (lf 1269909) (lf 1269909)) (node (lf 1646665) (lf 1026937269984591936) (lf 1646665) (lf 1646665)) (node (lf 123710025212113) (lf 1103492970386636836) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522871) (lf 738671707447132180) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 7674611231267590848538) (lf 1409359877)) (node (lf 1035927981061849222) (lf 15033172032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 8412697198885266473044) (lf 14966972619) (lf 14966972619)) (node (lf 17114718439) (lf 1130522266477199422) (lf 17114718439) (lf 17114718439))) (node (node (lf 385035) (lf 15301927012) (lf 7969849217236121141290) (lf 385035)) (node (lf 11879702701) (lf 1008900880973955116) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834291348) (lf 1103486371437723656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303956054201) (lf 828747002958528520) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 30238247673875) (lf 1008922873824018516) (lf 8781650096957661364312) (lf 30238247673875)) (node (lf 175926223028272) (lf 8043699250522946633782) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224371956382669815962) (lf 1103473178237517846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 7010429357724455305228) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 7822239225953552613400) (lf 1302559) (lf 1302559)) (node (lf 119310502109321) (lf 1117018059967332416) (lf 119310502109321) (lf 119310502109321)) (node (lf 15504023779) (lf 1103489671985922086) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 792714902975676436) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 6494019616045590200356) (lf 11074183301)) (node (lf 59926403964965) (lf 119860458373196) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573321) (lf 1144030862041235540) (lf 123709085573321) (lf 123709085573321)) (node (lf 140753461969072) (lf 134704670638150) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1433759) (lf 1026915282369413164) (lf 936845484885590064) (lf 1433759)) (node (lf 105015777091763) (lf 8043699245025388494892) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769429) (lf 1103463281961631756) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058959936684220) (lf 747672309632122888) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 13745439023113) (lf 1144034160575987719) (lf 13745439023113) (lf 13745439023113)) (node (lf 55530505150531) (lf 8486484158687564480566) (lf 55530505150531) (lf 55530505150531)) (node (lf 14832804045) (lf 1130525562327777302) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 8781343810401557757964) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 8265042148516679974936) (lf 14966841503) (lf 14966841503)) (node (lf 120410416439491) (lf 8412670170690432434248) (lf 120410416439491) (lf 120410416439491)) (node (lf 1099004218327990436) (lf 138001058709546) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244369) (lf 909808493555925012) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205138888510980100) (lf 819738704393715736) (lf 855774093852000292) (lf 9740205138888510980100)) (node (lf 846773498580123788) (lf 14630600794) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698586323) (lf 1026943867457142880) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 1130534362313244752) (lf 2056371) (lf 2056371))) (node (node (lf 11879456905) (lf 116557292929088) (lf 111063023042630) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 981879283881033772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 137998105100300) (lf 16711950553) (lf 16711950553)) (node (lf 2105599) (lf 101164197134344) (lf 2105599) (lf 2105599))) (node (node (lf 14563877013) (lf 1144040758250029158) (lf 14563877013) (lf 14563877013)) (node (lf 125908377247941) (lf 954873077803057216) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070927) (lf 1130514567479771162) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 101164465569804) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 1026904285038542872) (lf 12013854883) (lf 12013854883)) (node (lf 59928551661581) (lf 9150611991234194735176) (lf 59928551661581) (lf 59928551661581)) (node (lf 15504023753) (lf 134701986136112) (lf 15504023753) (lf 15504023753)) (node (lf 3277151) (lf 7969732112650693017622) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p41122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x333495080ef23394afe06380a3257b1cec4268730a577017405a52b981d6098415c52b78da21b3c93dc05100a606f2385c03d0e2e01fc1168725002e1c2c3e08396a44310e4910476d886210d472c471b8f96031c38d87448e2f1db43ba870b0e2e1c943e4927aa56b1c44959c73f018d4ac6063873b0e7e1c2c38887250f8a49ee93d807ea55f0d2406383970e7e4ab641e87c4a557163426752a98eea200c3e452a780d601b46e252a583da0952951d2131c514a860f9822ca53f17ac94e5221812e1b1c910529d869e0e7294dd1ed054a4a660198254a52f0a9412a520d8132483294ac75502854a4e0848111246235b2948c07b000a050a947c733109e1e1a946c09d08720392945d287018d4a1694280c6a51320f43aa52878eaa20f439f52858e824a0e8c98142a503031c39f87110eaa052a3c5c7170f1549fe8b1865ea4fb07040e28d5ea4f700241cb52798122024c6b6527781e603bc6685275909a1d42939c05124e3180c043523780d248da937c15d010549b603d80c724134824392526b855201cc172823aa4d30744934476390561d8a934c2a90d8a0ce2933c6c51436287c3168a18a3d31b141728334866f0cdc9208e10866f0cdc8f486d1056209ec932c2a52475498e144806b0d8a031c39f8711066a1dc4169822a866f074419b526185a60cd2913d2270ed9497e0e08142a4b30aa417f4337866e0b4c92c91e904ea384492f8cdd01de019c1388df5050e1b1419c82a9035e375c69c920f007e1db4385872500f638b40af82e71ac5497e92c805b22f638b292ec84d0ed9496e0378082a4b347a492bd24124a549564278760a4a71b4413f828301360a9492752518506493e0fb8254a2d30fac36386c5081a10247348e571cfe01b421383490742492c742843f0b1a163c8b4524d909a1f02925c42700da0714924c0c70e7e1c44923c7c5072949160ca80c70ec2490e427873ca4830744362923f853e0ce28f4d1e91c59487e90f8742a3d347a491d523d819a0b0a91dc6c52473074419c5237822248d606392338e7e1c443aa8144a463075c8f651e98d8a47a419a522d822a056a8f4d2151bea47a414f8e1104b236b412d8d110552375c06f82d305ce358c02d8219006647b40d7922ca45f1d5c4158772a45b361c08881c100d634e48bd8cdd02be00fc077922b828601ec914c751244f21343925225909e1d22911c8611065485604d9214a44310241f25187813a461a90fc22b243b1c5c3ba521b830a0144041521990c6207e42a881ea42f1dd406387170e854836363920ca42b0a941284223a2c63a1210dc21b0042088a909c6c505ce0cd2908c0992419483e0f9822aa41b04740ce42b7856e482e06387852413213439d5207886639a2902c0d901b60cf2901c0cd019e0cf2900c1f5047547a68f48336a3fb01bc8fe408980de02228fdc4b3027547a68fd91e90d8238b28ffc073055207d411e51fba3f628728fec187011147ee18f91e909b647e43628a1ea3f31a448e786e8a3ef008c01b8218a3eb1a5c8f9c6e923e3217c391885190a21b2a8f4d1e923c947be07e8082a3db1b1c8f5c09903394536348914ca3d30b9c71651e78d221aca8f2c67d0ce6135219bc6c5066b0cdc06f8334a3c71b14156864d01c20ce28f0c5452361477e37f863f0ded1e7e34683770abe12da390c7210f3d46d68da87a0a3bb1a3427c86c2840307fc10086868e3f128c35ac7ed0d6a1c7c42451cf90be1c8c8e751db82a60bfa8ecc0ad0841475e34986b0a3ab1a4437551aba3561e828e9c84123a321543c7471d90861c743d9833ea39f20fc35851cd888e197a8e5c15309a946ee16280388b331b2c2cc91bb10a5472609482cca38f1a4435a51c583f600e28e1c6990dd5470639187af8f5e0d028dfc34105b61ebc3ccc8610f3146f62ca87e72377215440351b98d1a11f427d8561026e12e23c8c79106821c743d951b790be46d6430878ca367158436f5189859a1b2c8c48790a36311e42514837906e199a3f4c8450fd146be362869d0ded46b63fc880d0f511fce43087f2a357218441f51a982060b0a8d3c8450f210936152824ca34b0a8c12751a38b2a210c422880885b31a6419382d8a343007c01a838884df07dc137824ca33f01bc07f8082a33b0ae48cdc76d109a1e128c8d19109a9466603780fd02f602128cbc009000a000421383a7072a05148cac7c7232720ac3ab519183a61a942c6518f81ae037401c518d8bae462e36588132313211442b41fb83f207ec3435187887e0fa28c2c6c12307062428a518180de04140c383c5010945fe22180e4a2fb156c20e517b81fa01bc8bcc185010545de07e806f030e0efc042517582fe14528b9c55b084145c603783c7010d45be344869d0d8545b603780ff010d45ae03783c1010d45a61ca845122cf1f042d8c84d0fb5135e26b867709a116ae2d885ab0dbd4596666852119b1457e04e835122bd458e0e985a522c310ec2c6515f880a10e41f0515d8d960cfc42988550f61456e2b1831d0dbd45662b186dea2af151c1e786210a4a1b2c3f9915590c221428a9c2a704a14546420881190aa20428a7c55b0dbd149e2a383cf0a5511c62a1852688bf117c23880e4a29b1acc374914b907e4526430885ea28f13a435b51458d2a1ad2241c481090600e28a1c321062945060fe82a30485) (ReplayFast.packedGroup 6 0x4e4c189930b1be200a40128254a75f00ac072524b8ca24ebc04886cf0d8e4f5c04e844107ca0fa41a383510842027c9f18285055a4ea49258e34a7c74f5c04e86c708820f9436783e906a2108401593e2a7bf096493353d7a75e14849808e36a75f1484363831327ae00a4012802b01b6037412a93aea617024499d86d1062637c404d9335054e09449ed82551baa39cc0f681f7052a36a4020930b1cfa10f49ef530b80ce03c421280c70e7a213c386930b1cc94f8e99d80ad01c9487e90f80c6a7c311b407253d78a420c4c9eb8de727b639629efc0e50caa4f7607d8282a7b7026c1538255006e1b1c22083e8a7af0c4c0c8865108661484048933b0d9e1b1c6d0809d08820f941f48037068e0d4421093d701ee4f6407282a71bd536860338de91cda026c99a82a701e236829ecc091249703c41d4924aa7af0a1414580e504aa03e46ed4da184aa0ea46e481f7052a36849eac0c700824f4e39f872900fd4f4670086551cb94f3e68692211cf94f3668892211cfd4ea67208e3b19f214849d453cb9be233c46f58521244237a29e4d1e91bbd1d163a280c6a78f38d49e2c3131bcd4f0e9ac8de6a78320f438753bfa6ee37841498e42a77b0fa49b983511c614eee3728570a7730fac1f253b782be05129dad3232626361a9d9c61307ad4dde1489376a6e71cfc41e87c5068e00dc03383a526e60e5a9d8c2d304754ebe1f48de8a563019c95853ad8e360e6a998c34706a24cc41ca533b8ce619f40e7933aa52b20f494a476d8eda39a42168e76a7571cec06353a9a44238da9d3d379051637829d2d2791ada07cc90b53a3a7460a5c14c8dbca747375c14a8e42a743095c15c539f8d8e1b146f08de90dca148463a539d81223704676804301454dd62f59374a42f485c116539b802a06529ccc1bf27294e5e360830a906b215441a8666a72b1dd4401875902954e4e91d8e408e6f1cdc3ba5391862637c29c7c13d271b15949bd537186424dc29c5c6c70d8a2c9c1958bb0a713019c020807aa70f1ca43c4538584ae4e0e01e80a0a7031784326537f9bea4d546d6537d814233b29bdc6730cfa13629bcc291050e37ea9bbc2991be94dd61d28396a6e7178411e529181660a02915c0672522200c3ba822b0026001c915529180ce1cb43ac9290a40f10dc90353718d8e1b141928b62a6df095c16152438032031c921870ca49f026c927536da6da361a9aac1f726a94db61898df48f7b20f43de536b8436087c9b4c1f704fd4d9e14d8db0a6cb045493153638f5a1f2a9b0c09704da094295ed2bd018d4d7e02d827103ee08629aec73d018d4d6e1898dfaa6b3026c99a5357a66e0d129aac09b04d2094a935c1f524d54d4e0be8310a6a3019c07480a100fa4d3e3948734a6971b149a5534d80e648029a5c1d7247d4d2614e82c2a68f1b441418281268b0a6c12a47a390aa1e8a9a1c8410f1f21543c782cca6831b04188533f8fc24cf63d68738a677074c26c477f8efe1cde4018736a67349046b7533790861eca974c32525d14cd60fe82a304a94cce42091e6a6630e946bc532f853a08ea996c6b326571b2c420885510a54ca6339867d02e206242695209818e482403e5327859a4c963cb87b71096479a96bd2d705991c7e23c84e70a8a1c7a900c29d2401484e9098db48feb21543fa51c18d2a1aca3d0d1c10f414c8e52286c5153e0c9498ec341263a1ec2421c84510854c863a180c6a63f35d49068d4c8fcf21543f3531d90aa1e8c18b531b9c6e10c472153198132094c128803301be47b2906c1d524194c5e01e803f19f2069c696531586560c5a42fc86110be47523a4c749109e1c9a933c67b0ce64c0419b926924cd4c4e6b686131afd4c4607e816f010545968b28ca8a61f0ab419c456b832215ac6c2530d887a0392949c0691be24a4c0e4814aa6170d3c00c53098d8a076c173833ca60f17dc3265301855a48ea931c07103b64c028cec2ad051201ac36281f324c6108c32685e1233a4a82982c4390cbd4c0e95b917aa6030b9c0ad51ef830a47ba941d28300d61d043b980c70c6a08c2933c5fb24cd1de64268778a5ab1a5496c4d8f9b1e4b5467852ff8d9a4732930c0f501051c46035828d018e1cfc388877124c14bf604d82a504aa07b493152618d8a498490752fb9cda458c73952f98d8e0f9496d83eb007a028a97bc1f30bd608c297ac06b241e08bc2f58de6a5e720f43b852ed9a86348465a92df82be050a969c0ef01d6327a6c7c26104b6363a94dc17501051ca641e8728a43701ac9695213a42649a494d921b0d9a1b1c3628d4125be072493f8dd4a537023404880931ad236c40eb929aa437039c0778cb100de486a96fd2691a824b7c19b92ed051a1b1419a82d325014bc60348144a5df184c6e452ed886a3712940c0692501486e07780eb1962486c67652df8212044496f52eb81e6031a974c2cb236a0c5a973c8610f414b9608292e38b5a07aa970c0ef01d649dc9108c9ea5bf48c46b452dd81c20cf296dc6c7013a0f9467f84091cb94b6616592d7a3a61aca96ac25919d146660299198a5a700fc03d52d19b9217ac72c52cfa51e0292966c84f0e65482e90582b8a5970b4c90752c99ad217ac6bd51558cce1b2c8aa8832a58f47c437547238e46217c37552238cce488c40752c58ede1dee427877aa58701ac95052c19b92)) (q (ReplayFast.packedGroup 6 0x484e7429213052610d4048806703e64ad62f592169ce703a407893ce9ca700940538e850ad6399421a809d012237c499a8dd5052e17ac73992651c82070c7294e73814e37c42b580ef27f60a6c7064e539ca64ac47324e538d8e39941d283a91ca6457c73e456b814e15ac0778e0d01e2196c73e45e985364d822b5c025014e3a1473984310bd239049328df10c2615ac909d2691ba915ae01280a71d0a49946f88091031e1b149208e0d153e15ac3884d0d854a0ce22f4c0a70bd24d649c845e9814e4e440538dd5004a3a1421880910386019c14c80c70a3a148c68685e91c1936a62f5839c8bd3026c14c920b04ae094c0f681f7242e36a42f485e304c64552686c09b0e76213439880a701220a6c9b08251270a3432053c0a724260c4c95a80e901e249a49d452b5814e00949eb92130626390c149809d240e071404880670d8e031c39d873f109a20f439887db0f8a4c249348dfb1c6a4be471d92b52751492e12d924aa613009490380a727ae484c18993091c854be604e806725f14c2699d829d06d602440e28293261238ec8f48e20a6134c240339373818e1cec42687db0e7e20f43e2809d25f31b1c1d4845307d60e541a383e6a56b096c21c924ba7724fe2909c0a727ae492c189921301de03a407893a9053e4be2909c02527ae029c92583131c86027436380e307d20d441a38285240e07140488067018e1cfc41e87c5256a0a7c9e593e70bd6484a95ac0251c86019c71a8dbd26ea38c2925d3d7256a492c07780e901e24ea492092f8a497029c01292b51c860a4c36393d7013a481c0e2809100ce031c39d873f109a20f43988771275e4f2c92593732442457c21c83e507d20fac1a393e50bd64e72925d20701220714721829300ce031c39f883d0f8a4f642f5924aa7b336f4909d2131b714f2e7218e351b8a1c4470053af804a481c04881c5014e4ad4721829300ce031c39f883d0ee24f5c99d836b27b202440e2829300ce031c9d793caa7bb0ce471a53d9a6e639729d7d3af26114f2e99d86c5067236f29d7c73f107a1f142f5819286d70274363836aa6e70a4c99d80670d8a373471d81f30bd60cf41698230a613490471a52b58626029a949c35101f210821b5c439020e4ebc1f440a7a67619cc362867d014e0dac9ac8de1055245a619e82f309b10dae01280a71c864f5c04e9207038a0244363836b22d2038c14282a505360fa471a8dbd1bf60d442f580ef27ba38c28b4c36b004a029c72193d726761b149fd916906724e8a8b4c6c7013a095401b83e707d60fa421c825104ae481c0e2809100ce1b34063873b109a1cc49fb4e43866e390a1b5c0a727ae009490381c50122019c6fa8db11bc20a5c8b493fb256a0daa8b4c0251bea36c414b8de727ae027436380e307d20d1c1a893d927c50dae3aa933b0d8a0cf416992931a864c246ef40a7a7ae02740129207038a024403386d10d8e45a4071828507ca0fa41f5803700460d1c1a880a726b20a746f38de51bb64f6402183a501de4f2c063809f0e7609fc42687310f7202941b58d8f0b960872053d3d7013a1b1c8b480e307d200dc14293730536094c05380ef01e24be667a92211c11029e12b80250d8e4f5c04e83e906a2481c0e2809100ce031c39d884d0e4a4fc437293ff088e48840488067018e1cec4268731013a1b1c1f283eb014e4be467694018bd61d0a9ffc6cd0cbd4fc60338e691cae010c1d2807ea6e74f5c04e86c722d2038c1f48347050a00946f38df527b24fc407493caa2d34f5c04e8025240e071404880670d8e4fec8b4807326b2379c9bb80c727fe457c21c8de526e60fa29ffd3591bd60ea49038091038a019c9bb80c70e7e20f43e2873b109a1f6c0c985e100e60274363823d006e0f9c9fec3eb08a54fee04e933b01ce03bc07480f12796095401480e5087238249b08d06a2d3009418f93a30d8e4f5c04e9207038a024403386cd018e1cec426873122d24fc4128825504ae00dc1f483e708720fac9fbc65f26c24fdc9fcc03d01494fde6838ced19fe0ea49fac5eb25614fc601292070122071418f93a300ce031c39f883d0f8a1cec42687310d8e4f5c04e8de71b6217ac0c98deb279610e401e93b9014545a604e809126761b1c6fa825104aa095c01b81f707ce36b41f591690082029468853d78a42009490381c5012239dc9f893f71bd24fe471b82a9053e4f5c9fa53f98a424fcc9fbc025240e02440e293f1050a019c290829b1c0a03bc06a93351cee0a9471b86e525a21d0e0638743100620b431e53d781de4f5a9f9c3131bd14fc629093f3004a148473b9207038a02449f880ef01d238149b08d02a7eb37243888e04a7e737a499d86c506260ce471b53f180ce026c99a82551b9207b414b92d1242d4fbe394877ca727027422086c72725459e21380f10d8a19342f0845322ce4fb29f5c42500ce0d3c9f553ed80ce4fae1d48396a7d302ac14152bb84ae4aea9f3c06708664ad49f24cf581de03a467a53e580ce1f143b88397074a4a846e053e3838a024403393cb1bce3794074803d08660e949e9d3d3018d4f8642687db08a54f761d292b0a7af4904702539387d200ac9c9530b81360954014930aa7271b1c04e93e107c94c2e368809b04a2095407281f727b9492e214819380ce0ea41cd40258322064c925802501b60ab49858e40804b) (q (ReplayFast.packedGroup 6 0x33b66d885e919d936861ca839b068e0d3c9f892d11ced1d861d484270122019c3b08e411b7a07143298e43274617ac9d647cb99f217a46f04761884e024403381c30f964e8c063873f107a1f1439e884f0ec2070c1d48427004a0244033939b07291f2e22081c301c6035c1d484270122019c6ce80c705220a546d08db1069e17a4128839519da095c3e583f1267a4fe26cec0670e7e20f43e283950323070c048834f06263682012c0251b3a064407780f125fe49049d74191a7ee06443638e8100494fee3288e42a7ef111c36693f727f6490432f53fb8322367471a53f79b3a06449808e34a79f031c39d873f109a20f439287c500fa33a60048394832333a401286c70d8a06448b193fea5ff1b1c36292fe8323064401286c70d8a36749fb933b0d8a19449e753f7855a4bfe8b18e3a832333a436380250d8a4cec0c8858d0b1e367497f93e38752109c03393e3055a4f5c1ca8347069e4fc471b4ce9804a36746748e56a7cb0bcc19e53dda6b21b1c362858d0ce619f46f58de10b420cf417984d499d34f9499d86c7004a1b140c8858d253e367467480670322009436386c5267616342c783a9084e4f729f1c4270d8a19342f093e2a7cb367401293e51caf1b1c3629163248238ea6e8c4350d8e1b1499d858d00ce37441a3834f27e24b4472b839aa7e31b1c9f3c09d07d1374621a86c70d8a4cec2c68067072a0e741d585eb1ba14f966ce86531c864f942f592411b794f960338191004a1b1c362933b0b1a163c6ce86531c860ea421a93e3a7ae0e6a9eec34f27b30e549ebc7c1109a1f6c22b4191a6761b140718d9d27ba4cec36280e31b3a009421d8191279f0ce471d4191804a110c21d86cd0322197a9e6c3a900ce4e4a0c8c025087e36740c88ce9a48238da0c8c4230122367401284431c8633a4149806703224f26063873f107a1f141d49393869e0e52674c025088610ec366865f1b3a33a49ac93c91bc133a66ce842301c6024499d86c503224e4c6f28ce90bd20ce46f04ce99b3a00942218e43084633c46748ceca727367401284431c8610fc2118de91b9233a614b8ce89bcb00f41a783f101461cd441e87c51bc936760128d9d01de03a407893af06264e4a9e5c43b1cb94ee6039829d01c94ebe36386c522c638229c9c6c70d8a458c9bacd070bd237aa96dcdf50bd23442967c6c508564dd47344e4f87560e94727529f813a1b1c1f4835100560f9414e836b01ca03e48b94d9d862636728fdc6c71d031b148b18e5c9ce71b149ba456b838602442b54e71888639a272bc3ab075239c42d08e6c9ca70eac7404e478876110c73f4de580ce4a7a6cec1c3004a02443638e73013a10fc1f283e907d600dc1a88d9d1b824f6c12a82530536095c6f28e691c02391c215804325b64b3c9d74de5886a109c72b93cd27e2010c9a780a49b831b1c3628de7084e458c6f54d9d8d8e10fc04e83e906a20d1c0158037063e019c6f2933527b609549d1829b018e1cec39f884d107a1c943e293f11b8236746e24dc180ce0e541ce83a50bd637026f2c6c70d8a4cec21f858d0b1e02741f48351068e0f941f580671bce379472983a50f821f14426883d0fb61cfc22880c71bd60a149c993769ce7009436386c51ce647ec215843122c639b28fdce730532070c012809100ce031c39f883d0f8a47ec9ac8de91bce4df69ac8067069e4df4729d33b00ce1b1c362858d072a0eac1d48e52a6fb10ec6f5929f87520e528fdce730532070c012929f19d247ec0e180911b8a0a6403380c726fa036c6cec09b0e7e20f43b8873b109a1e1439282992676019c70093af04ae094c01981ed03ee08ac6ce82d305aa4e246a9815d02b54ebe14c82b8a6fb026c128825726f94e7607b80e4a6fb1cec426878505320ae470051fb853202440e18067018e1cfc41e87710f8a47ec6e492d1045a005c1ce51fb8122019c063873f107a1f1499d86c70d8a0d3c6d48d8b01c616341ca83ab075237466e885a11b99362e04d873d109e1c3439d884d0e4a02440338255004200cc0f681f71b16010400c807b00fe04340ae83ab074a34746e891fb1b8136a61a78067018e1cfc41e87c51b5133a604d809100ce031c14d93550bd2094412a825703da33a49be5383820603929bec73b109a1cc40488d9d19fe01040504ce98122019c063873b109a1cc4674804126fa4ad603392b499d31cec426873101224e0c674529f853202440e18067018e1cfc41e87c51bd236c46f38067253d39ce0128e730d8e1b1473b939d084a4ea68b18e7ea73b37d404d9335063e4e8c0e1809100ce031c39f883d0f8a39a499d86c70d8a0d3c9ce83ab07523a0473f843b0b4216329cec06707294e1639f883d0ee21cec42687251bea026c99a8dd7063e4e8c99d806726fe0a6c0f7938904aa08ac0ae802900660b4c16a815b1ac539ce36284431ce64dd615593069ce7194c97c93091ce54d8616a922aa6134c2472c84250ca23972984c42d084e194473652f985160a546da4e738886070c04880670d8a031c39f883d0f8a1dc47398de725474a8c1539380a547019c6e28de701360a9c12a81ed045939ce36386c52676110c2c680671b420d3c1ce83950bc20eac1d4864d054e394e6f585a11bdd36863288da08ad70444053c2d52501009601280a70ad639947298e730626390490992a324f9) (ReplayFast.packedGroup 6 0x2440338bab12ca09540fb86331b7a37ec6cb828927a918ce1d483d50122019c97c86329757110406880d707520f54048806726f2031c39d884d0fb6114c6ce83eb1c6e37ec1f883ed241633e495d8e3092cb11044adc3d50122019c6ed8de1051618ce6ce80c687ab009499d86c70d8a0ac41ea8073053a2eac2118da124264f0c9e892070626390c2188e57020e03944b2863312b5484e6d08423053a10b42198e5706d619543b64e578d8e1b1473e8e6d253e16326d0c4230d8e1b142138425281e163494f8e58975736845d581c32482395c7294baba4822eac9de83d4a3d30c4c71a4de59cd210f472e4bab9b420f5414e935901224cec3628de5063e0cf48f482d305e64a945d5833726da04449c6921327ba0a4c94052a59bca0f5499d86c5053a0cf41798da126b200940488067254a0cdc9c69213087610fc6f58e6d05264d9a9b6cde507aa4cec362829d067a0bcc6d09359004a02440338d5b1a860dac1498d5726cf031c9e3939b0e794a96339867d270937966d083d5053a4d6401280912676019c6f28653277e031c39e884f0fa24db49be809100ce0f549ac8653277e4a926f2cda107aa4d6404880671bca4d9c9df80c7275a38ec21d8e40a75b1cf442787d11b420f549ac802501224eb49c8843b087e391c9e38e6ca6cf110c21e8e7c9bcb36841ea829d26b20094048933b00ce37949df80c70e7a213c3e8936726db378471d8e4306d64f1c71b4de5887a38ec1898dea9b430f5414e807301224cec6d0936d0386490408180e5012e027471a8cf91bca38da9b6d24107aa4db49dece3526b24f129b6cda107aa4d6401280912676019c36386c526da194c9df80c70e7a213c3e8937d1bc2390c72093c70b1a4a7c71b537d87aa4d6499d86c70d8a4e442c6929f06264df29b6cda107aa0a749ac8073004a024403386c70ca64efc063873d109e1f449b68de11c864f1c71b809d27794db66d083d5053a4d640398025031e4cec36386c5020603944b286e526d936869208da0a78f0d3c9d95213a42637c29c2c44309b139860e18e349b43368471a83d526b24f146d0cda107aa0094048806707524e140e181c11ca6390c6a6843f1c6e0d3ca0287d3107a1f14730538587aa4d646d093bf004a024403380c7270a1cf442787d1278e3904721843f1c6e0d3ca0253c787aa4d646d093bf0122019c063938506264eb69ac8df1087e4df639f883d0f8a4d649be8de8a70b0ea46d083d50122019c063873f107a1f149b3938d1cc3398470a53678122019c952c0c706261d0441587ff004a4eec9c24e61853a01cc17482410bc20e6a6d0c3d526b2110c7298da1278d394e0e181c51c81368604880671ca6031c6d08e6105223852730c3d526b236846ef4e539b4211041d48d9d1c29368622183d5053a01cc339867d0c82090417484d883231cfc41e87c527d64fb40c88e369757195471043d5a4820f523b0c28f241d0f561ea87610cb638ea3b0c3d5004a4cec3b08bab0ca647ec99d818f086a1db473f836b05364db25d5c4230ca6481c742843528191d863b083d51756070c04880670ca64e8c063873f107a1f146d08dd123f5368636386c5267616340338e7f1cd216847298da097570094363867b0ce61b1421d84431c8e4f2c6e685fb0bd631d41928baa8ec30f54012933b0d8e1b143b086531cc237546e68dd70dca041c4b0896501ca0c4c9b34e618386024403387610ca64e8c063802526761b1c33d86730d8a17eca0693f70bd6255c63a83130dca50246f847618ca64e8c9d681c30122019c063874110561ffc012867b0ce617eca0181c30122019c063873f107a1dc407180d7004a1b1c36287610bd631d4189832b0dca37c495282308ec3070c048806727ee031a1eace6107aa36f43b0933b0d8e1b149fa858d0ca6163c71a83a927ae4b429fac0250122110c21f8e351c8638dc2f5834f27d650149e6c7c32737213c3e843d587aa3986213842b0ca639a21eac76107aa194c9d18e609d03026c14d80e49cc31b1c362933b0ca602440e18067018e1cfc41e87c525a21cf442787d10e7621343ed87250b1a163c6e28e690ad6354c2638e61076611441f58e811cb24cf604e83e49d0300940488e8107e24ecc67f85e91bcd4b4603383a91b410f560e187610122019c221843f2746031c39f883d0f8a0f546e293cd1b910f5604881c300ce031c39e884f0fa21cec4268731087e038c06b802527360ea47388e5925a20f541e8861300124cf29cdc0910386019c063873d109e1f4439d884d0e4a110c21f8025273639649688e8107a14e6e18980910386019c06393f527091d863b0939b1c69503e2148e64a7374e6c3b080252676194ca06c6c70d8a399473486e512c20c4c6f3940985365022a05c067018e1cec426872500fe001c90b540981360944a03c2c101c94e6e3b0939b1c6950169d983d11bc20fc42f48cf8a7371d84033802527364eb2a01cdd52776375a9fbc31327094eb601286c70d8a399473486e515054e6e0e1842301c6035c04884411cb2371414a80c70e761cf4426884f0e621f4496883d100120c4c99ecde70bd2094467f825701494b461f88cff0bd24f12740c067001201fa3b0c09100ce109c1d487610ca64e8c9688e41038a3a02968c7610ca64e8c1d484270122019c0e18e81818e1cfc41e87c51b41)))) (q (q (ReplayFast.packedGroup 6 0x1c6e21180252646019c38d8093018e1cfc41e87552426184c6e48d57233a34d2909c0671ac634e48ce8dd68e37108c07180d700ce01d438d8db11a86025416a80c7250e4bb28fdc0251af51c2e07180dd01ae194c012932326761b1c385920d033a00cc08b825526ee0af411e85e123f610fc8f483a901e2108c07180d700ce064438d8d571a6a024c01f815f241147ee32991690e150af607180d70d8e4cec0ce803304aa045c084920d004a4c8c33f8673060645a421f82bd23d3071c6b18d571cfb184c6a142bda6ee03c421180252646019c73e8e570126031c39f883d0eaa0af403385eb1ac634e48cec2d525bd39f6339867b0bf603c421180e301ae019c36281911cee372438d8d571a6a07cc0498e7ca2d348349bd4d118342344273ec2d502be4a0c5bc4e579bea17ac6d84e538d8a37d46d88d430dca0b545bc470b81e2108c012932300ce361c14c870b26b249e4989843f07aa4dca385c0251b0e0a641d480f108464c8c6b485eb0e164c4c21f8e088e17009403385e90e163392704c0251b0e35a42f586730cf617ec14c80f10846019c36283d51b0a1b944c08dd5818e1cfc41e87c5032537066c08d9da41a13626afc2951b6134de04c819d004e4e0a683c02501d203c468381a11b0131d69db8d3697e349343924633804a4cec3638d751bc202643194a7f804a4cec3638d7b0c66379a38dc02526761b1c6bf8de90c674a640ce43d5838e072c6af920d1b090ade06393e10e75064603380950e364faa012c025032203bc15b83d52602395a1ead241056f064407783d5056e4d6a1eac025032203bc07883d5056e33d49d78ddb012e4cd45f88e00856f064407780e901e2196c15b43d5832203c4077933b07aa10f432a935b0c650f560c880f101d203bc15bce091c760c4c9ba4191804a36746ea865107aa064415b8d9d18ea108c062802501221b1c7048e731b9a46741248a7e98eb18ac18f93fb18e936766e08313056e367490381911c86394c7204d9d8ca236746e04e65a6e24e2a6e0c2b70d8e1b146e092071cfa088c21a91631cc9088e36386c5044539f615b9207032239fc73e8e53886a47ea6e0c2b71c62379c2198dc11be138c69ed93088c6738246ed82a726150ade01282b70c66375619b92690d8e19ec33986c5150629fc3168e309ba3038c19c4c75a4ca37aa3e8c11103824a02319d301056f37448f48dd118ea0644729809100ce18cc1ea82b726b24e9c063873d109e1f4439d884d0e6200943638dd51c76390c9e38e37013a488421c924b19f137561898dd1856e4d640c88deb1bc231d46fa8e530122019c31983d5274e031c3a0882b0ffe009436386c522c64eec9c84c7583220adc36282ab1ba20c4c63a8e3a9ba30aac9ac86c51bd631d621e9306857b4bbc6eb42b798ea38d40c88e530122019c15b93a3018e1cec42687850c66009436386c515060c9415e4c758322394c0488067056e4e8c063873f107a1dc463a83131b7a390c2f592a098eb0adc9d181911ca618cc048806718ea36f46f08e43013617ac90b81ed04a6362e12b920a98eb00941ea8191056e4ffc729809100ce4e8c063874110561ffc39f883d0f8a31d46eb8db11b1637449dd8dd49b17038c21c8d8b069e372263ac02503220adc339867b0bf6394c04880672746031c39f883d0ee21cec42687850c6631d404d920b057a095c9b8825305a607b41154c758d8e1b146fa92f50bd60cac63a4e5383864bfc72942b7856e19446cec191062638ea15bc6510c6606446e68deb1c760a5404d82a704aa09440e181ed04ae0ada319c3d5004a18cc6ce8e579cae3802730d3250595395e9348db51c221b1c33d86730bd638c62fd8a7c8c670f543198e009b430c4c6ed463387aa37ec0e1809100ce36747088299018e1cfc41e87c5032200946d093590c66376a6d0ce111c122fc421d8dd09b3b0f540c886511c1106460c88427085639a4980842b084e1094734940f1c6a39649ed83131b81064622383d50d9a064432f42b78122019c063873f107a1dc401282b704560b4c9b84191a60206449de81911cc2064471a83130122019c0c88d9d0516031c39f883d0ee236846f386c525453686012809100ce035c07184431ca6371471a8295018e1cec39f884d107a1e143b8920b057a095c9b8825105a6483c6f34d9d87aa38020c8c44707aa1b340c8865e99d31cfc41e87c525a12fc6339867b0bf61b1c3628dfb1b6a3844706895b8dca17ac63a419192b60ea401286c70d8a18ac0c8831f055a1934301860117e245345f7419192b639cc99d86c70d8a06440e18e530b1a163c9f1419187520f54048806703224de44b2c0c70e761cfc426883d0e4a1f14674807e8c670f549ad419187aa18cc0c892f9051236f20c8c63312b60ea404880670d8a031c4b293db054e4e040c849658122019c063873f107a1dc439d884d0f0a1c946d88de100fe001c1158321057918ce1ea8dfb1bb64f6c319495b888e0f54366865f12ca038c99d86c50886256c72993e524f9256e221896501c64cec33986c50cfa45a422083d50122019c4ad9379018e1cfc41e87c50752019c6ce93931c6d256e220896526b20ea44ad4965888e0f54366865f01c64cec362844312ca0ce4729496581c64cec362833912c92eae03f8725109a1f041ca49658882038c06b83a907aa) (q (ReplayFast.packedGroup 6 0x19c6c38d6f1ad24b2421a80ef0eae4fc41a88d79074a502c38b800f04591d5e0128439087e38246c042bd804a4cec033844127b64fc401a835123da35e46b78d7b24f2010c1d280ef00fe1c94426873b018e109c3288d8084470094991878504464d64385920d23d21e1411193590e161b1c04c933b033a045c084836b19ea48349bb82bd00ce1b143ab8d571a6a37a40af809319d2031c21192cf240e4bea674c06724651d5e3c2822326b21c2c36380992676067408b810906d633d4906937700ce1b1404a8757018e10bc218842527523a123abc02526464d6468380670e7e20f43aa87570c2634423abc73f107a1d540338d3884471e141b580250d8e1b143668d3306d61e1415e93a323f61b1c04c933b033a045c67a920d1b821e149d1836b057a47ec3ab8ce9085e10c421282231cfd33a698c80950d8e026499d819d022e042467a920d00ce031c39f883d0eaa33a404a80671b1533a60338d471a4a46746da47578eae39a215ec78506d6009499182bd26b21c2c9068cf523d24ddc38586c701324cec0ce8117021248343b680252646019c6748095018e1cfc41e87551a0e34843098d39a76e34e2690c0671a234edc6904d079cfa358a674c0671bd2355c69a809302be48d238dce051bb6184c70842bd8f0a0dac01293a31a0e483438d83d51a3a0af4688471b86d61e149d18d070d8e026499d819d022e04240198673241a33d4362867d0e3633a43c2836b274645a4683471b81c6095438d4d078eda009436386c50d9a361c6bf8d691a0e34ce93f83d49a0f02540128d6f01de36a23c2cd071ce61e1268aca0b064a287a3c2c36b1a0e1e148fd8099241a4cec67a86c7033a045c97c8dc51a3a293e6a98d831a651e166838e731a0e1e149068d1d06d633d436380992676067408b92f9149e0a9c68a8dc19b92355c69a8d8385aa057c9154d1d804a4cec36386730d8a19f41ea8ce999d2163267ac1a119e934561a7842d012a4be436380992676067408b8109241a019c063873b0e7a1cfc426884f107a1c9438687550ee234dc68a8d41276e347268ac6c701324cec0ce81170212483403381f3003200fc68a82d5241d34de36380992676067408b920d1a42350c69b8db0949f1b1c04c933b033a009c90686c501ca4dec0f4858c8f0b341c0128d7f069e10b41b580251ade03bc99d86c70d8a1e142c68a4f0b46360a527c6c70d8a4cec2c6858f004a019c1d5839527ae458c6c04785804a293c1538d6d085a025414580ef2646019c1ea80c70e7621343c282490571293e1a7802526461b1c362864d0c0619446c083a922ce0f3c5274d9da6f24e9c6ed4d3782be486a683c36b088645a4012844307aa10f4683842300ce35bc6bf8d811af60a2c04a93c892ff0d3c924436b804a4c8c99d80670d8e194c1b58d75263e390c04c819d262e00d408b8d2d02be25fc04982930c2638dc1f48e35084610e421f8d071c7639041d481c9241125fe1b58633053637821b5c65326761b3c363836b12fe4d6414e8a7f1b821c2c223809d07ca0fa494993b892ff0dac012933b0d8e25fc69b809d07d235ec01a819c9a6f25fc32993a306d60094991933b23f629fc14d8e69249648346f48d43038e1d5e36380992676067408b8109241a00949918067012a10c43098db11a42350c0af82d502861d5c4158741018e03a44c0c1a119e125fe32993a306d6009499d80670d8e25fc04e83e9006e00d41a391ed1b0e35a49648435073a1f244018775268a009403392a11ad925fe1b586c70d8a4cec4bf858d0ca64e8c339867d13024834674c5a309a926063b6802500ce361c6b48d7f0e1617ac1a79355073a359c3e481ef10061dd4116497f8ce6194c33d85fb27460dac012933b00ce1b1c36283d512fe02741f48035068e0d448f68d791b0e361496483a5086a1b941cb89810f8a20f439f80c701d2341c9108ce492ff19cc329836b0cfa33a46ce86730cf617ec012933b0d8a36046c38d691b0a1c2c08386e50bd6026c14d897f01c933a6329876d004a0f549d1836b2676019c33f867301e234dc9068a7f06060a6c729809319d2031a69bc0f10eda00946c38d691afe17ac0c84a7f8d8e34da385c02527690dae32980250e1634441ea8a7f26b24ddc07180dd0ca64d646e0920d0d8e035c99d819d006604246888423265e0b4c6f2836b1a0e356c6f58e4781264a026f2c65b088937060129323267636046c3836b262529fe012870b1a22038c06b932326761b1c53f8de51af6067401982551bce184c72c836b1cb9344607180d7004a4c8c99d86c70876391c21f8d811cda0674309803304aa37aa53fc6730e16038c012933b0cfa29fc1b58dc094ff00941ea86532746038c06b932326761b1c33f867314fe48340ce83030066042408b82550e3603a47298d110c2606846814e538ce619ec2fd8df11cae394a53fc42301c6035c01293231b0e35a46bf9313012a17a412a8ce503da03a495a470b8846037406b8653004a4cec03386c701e21c2c53f83d51ce24d649bb91fb241a06740198109022e379c6a98d330126057c063932f0e7e0b4c94a4e71804a1c2c53f83d50ca64e8c9094a7f81c6035c01293231ce210fc53f924b8c263962909c0f10846038c06b933b00ce1b1c8fd920d033a00cc084811704aa379c6e28d531a66024c16a815f2509) (ReplayFast.packedGroup 6 0xc4c39f4755884a4baa39fd2f9038602446ed8deb1bde03cc21280c70e7e379c41e834f074e491a385c70b062601440378df10e9b1484388873b830a4982385c6cf083a0c4c385471b80aa45ea388c67f0ce60bec732470b8da209fc363867f0ce61b146ed8cf11be237ac29083f115be30946c7832b00aa45ec17d8b3e8c2300941898cb48bd3460426943e985aa044414a806b03e60fa20c5c18b03a64dec0e7818a866f0cdc6f8418b8316026c14d8255005200943088ca901fe03943298d871ad235fc6ba85e90d9e19fc33d86730d8a17ec6bd85eb0e160c0c69d82d50eaa2de420e86e508763612385c611004a32a40c5809b053609543858d728c23062c12286110f964d546cb80471b7a01ac329931b1c8638dc048809b053609540f68e35069e17ac3888d4d02220064386884f0f864a72388c673004a33040c5809b0536095401980290bd21b44367867f0f811c2e07f87108c23070c04886532746062c04d829b04aa00a42f4867f0ce61db438d83030e761dc43088dc91aae39b468180ed0ad5184636785e9083a026c9aa829b04a2095c12a80290122070c38586730cf617ec95381ed048a1d343e2895b0c2236e24adc6cf083a1b1416a8d5b19c6354c1f885eb065630d23e2c5e9048a1b143aa895b19da1f146e647558d8e1d545af495b8d8a17ac72e8cff0f8b0fc45a3862d16951d565ba83cf16891d360488d631cfe4b6c9bf8e6902221d3239dc091038619cc33e871b09b11c2e3b692a7004a333438587710ea91c6e33986530eda4a9c0c5809b05360954019802904a2095c2f493550da21b3c33f871b0ee21cec3e0c0ff0e220bec0ad816b03791dc608387578876039238dc6530316026c14d82550eaa03fc38d47558ce619ec2fd80250d8e1b146588cdd199245944ad8cd88ea303b4940474d869e011c1f880ed014a00649e087348e7700943858ccc8e3700cc014867f0ce619f438882fb02b605dc26747118052008494d470b804a32c46688cad193e0a5402383f101da1b8e95e80a48c2303fc2d8c185256e020a1f4d3950461062e33983e9004a19f42d88cc100de03fc70a92b70106062c26a45b18ca616c418993b48b63194c9da867f0ce60fa41818de11bd236c46a182d51bea1b1c33d86730d8a379c2fd8e5716be2de45ba85230a3a1b8c308860f22a90fa62d88653276a0fa4319c02506263302317c15b003e4c422d8c025196a0fa6038836ba56e4c4219bcdf50cf619cc6f385fb1cae4e7a15ec16b0105088e1118291051e36f2111cd5f1bc105162908e28804b00949348144804b051499d86c706d60274012819d006a0fa4071923a804b0514012933b0d8a088c6868d6c8447088c0128d6906d635ec15e80c50176030c0a2932300ce19ec3398633066e17ec964824914324a84929871724420ea46c0436b828a4cec363836b0132067401992970d8e0dac04c933b033a007c0198223028a009499186330e36068492992670432363a1f2c82b0e990dae0a2933b0d8a34340a2933b0d8a4c3c38542bd828a0dac93482bc86d716c40a242bd86d6027499d86c7057a067401a83e901c60f9215ec36b0446051401280670cf619cc6b48d7b1ade0a2415e83370bf610d42f593a511924bf21b5c14524d205141b585b18b624d2c67a45b181de0514012933886d70dac0a2933b0d8a0a1419c436b828a4cec363836b0132067401992970b62088c0a280252646019c03a8633066e1c6c21a84310c5e379c12492c08c674c040a245b1828a0f9415285b1012602546f445b1804a4c8c111814506d60f9415282ad0e360cdc03380c70e7621343928d370c261c446e443e5a47605121b5c223028a0c7c0128d6f1afe35a41b58431084a4fec6c0436b804a35fc04a81452676019c36280c725fa1cfc3858d6d107a0ab43b892cb0679088e9208145804a4cec03386c706d6088c6ba931f013248340ce8cf5006600d40848117028a38dc1f483e71c6a038c2118441087210fc1f5863304aa4efc7208093039231d40634145804a088c98f8d750d8e026499d819d022e34b40af8109004e00cc1b58cf5264602540a28dbd26b237846ce86131c860aac2d883e5039239042218e7287cb019c1f280c68b6310b471a43e580ce1cfc41e87552762050a0a2c095004a088c98f8d750d8e026499d819d022e34b40af836b19ea4c5c90d8727109e1ccc0a281c91c824bfc0d08cf907e2028a0a2c36b0446009498f8d750d8e026499d819d022e34b40af8cf524361c9442687510212019c0a2422386d6009499d80670d8e1b14111809d0eae4d646ce8a4f0f8a02ec06283d5087e16349f883e51a3a0d1c1a883eb241a131c6bd8e4f0b4a0e546c087c10b6234823e2c6c7013a009499d86730cfa1f146888d7a8f8b1b1c04e933b0ce619f45d58ce90f8931d6033873b0e7e213441e87db0eaa348463a8d5a9a430ea422947c5804a019c3e24bab804a019c90687c59ade49e46c380ef086a031c39f883d0f8a2eac99893f097571b349824a4f888239ca3abc223004a019c3ab80bb018a0f5421f93f11a3a0d1c1a8920d098e35e46bd8e4f00862eaa3abc36b25f21b1c111809d004a4cec3ab8e011af63714077920d033a045c527475786d6088c363809d267619cc33e87571a234834674c19d006a0fa43c2c43f09b11d5e97c82bd004a))) (q (ReplayFast.packedGroup 6 0xf8e04e83e287cf02741f3424380e6090a11fc073047d08f6039823c848301cc120425581360952127c09b049d094604d825084a7026c12946fb8d8a1bea37bc6c50ded1bd636286f48df31b1437c44b98d1a12e229cc6c70a7114ee363853a8a7b1b1c29e45378d8e14da0adc07102b502160378084811701bc04545df8d16177a25fc68d097d12ee34684ba896f1a3425b44bd8d1a12f2043c06f010d1b0e34486c28a7f1b1c29f4cbd879a051265cc427281d0f560e183d4996b05b49b24cb180aa45b2656c05722ed32a60399140994f009466e4ca3804a336264fc02519a931d60128cd0975700946664b5f804a3322591c025198929fe0128cb8949f009465a4961804a32c24afc0251959256e0128ca6900b009465147cb804a327a3e2c02519511f060128cc08f071c0436f4775855a4c323afc07100a24c423aac071039e05c40ad4751839e01c40b4922c8e7f20c43c1473d81de486a399c64f0dbd195603881cf02de056a317c071039e05bc31745e980a203d4037926e8b631634242853c8a47426416a9016857b01548cf419d80a60af20a2d2410105031e426875e8107148c70e80830a463852041c145241a148c0e6818f0cfe19cc17e932301064d643638099033a009c019823b05561f2a041c145031e19fc339920d0a460bf49918083018e1b1c04c81cd033a007c0d086cf0d8a19f439f87c1083a458c2f4456d811e03ac13080470141148e04181450132009436381cd033a009c00f91ef199a3304063c095033e068490680250d8e1b1465c8ca725a6327c651828b00d2071c022852301421ccc427873d0eaa031c668842f22c63362291c02504ae096c98c8cb48107020c14e935900e605149068099004a1b1c0e681a1020615b40ce8a7f033e00cc00f8423047a0b0c2fb865b04ae49c49df8cc9199a329c6688c9f194601b404a81c701da01141f886e2844702640ec87708107051404c86c7039a067401993450d8e051404c81cd033a007c0138103241a19fc3398303004a088c04187751981020e3638099039a0674084801f004e040c0d0818f264648342918801010e020c0ae873f0caa0f1c2d886cf083a1f146f48e771aae39b46818093038e050c21580ed251519563638099033a0424013818f2646483436782a10caa039420e842308860f543e08de91aae39b468180930ea11f063e08e648e7f1cfc6a54801804a32f2291c10322f2399401286cf196233346538cb505aa0f3c309852319ba195420e47cb9bbe184c71647c59cca341c1e7852305aa36c43098dd68f830f3c291473f85aa36e2291c52316451cee30583088b6301a40358d40828b05142d88d7f1af601b4216873b1ade35d46b98025195203f49ac8d6d052249e403981850e36020c6b3801f0076014402b82590eda33946bc8d3b01d60fd40e386e28e7716c40a293590ca64ed22d8c73f1c2a1cfc0a28025198203f403985b08adb009466080fd26b201cc368856d0e760a0402887758106061470a476d80e6073c174815a8e7f0c4c39f474d83ea0aac3a0c0730bee08f239fc14526b201cc6ef8025196a03f42d8473b82064d222b6c71b0ad91c460e780e48adf00dc1c7456d80e619fc339805524024c4417e418b818e1d0441587ff0ad905160a2818b1aea35cc6b7802519521b44362871b0ade359c6b6827b04b23452319c09b22a505160c586c70d8a1b340a28e370e2249fc31947119b7a37ec36386c50c66074c22192ff0b1a168c71f86c70d8a110c2c6858f01e610940358e35069e0e9c9ec46339c82148470a802519821c6c2b78dfb1b2e1b443638de104f609645094611854e193219bc06f00aa021a0a2c14503161b3436386c524fe0cda291c6c5064a2d2a1b5c5230a3a455219bc025066e33349f9856f1c390cde0a2818b004a1cfc319833706d63364714856f81fa01bc04d81850e361cec041436b88624be40e186c70cfe19cc36285210dca1c4473289610606073c0b8836b0122009430880f703d606bc2c78ca30ade043440281950f5a1d92308c6c70d8a257c30892d3019e031c0f587410b1e20ac3ff856e8c6738346d085210c661c4239fd2f90386009433f867319ba375c74280fd00d6481c29087111cca061438d82d3060636b40e781ef03d608ac2c78775100620042b646338136009465c80fd030a1c6c319873b804201449a382528c67009492d8cb8866f051418983368c23026c368925104a10fa621d865e828b062c01286d107d2026c153825104aa008401481f7050618440a28ccd0e763872308c6d103160fa404d82a704a209540fb828301ee07b401492f90d8a038432685e124e6073c0128cb1194e01ac116811105aa4e620a2c6d103160fa404d82a704a209540fb828301ee00a401092f90386024471880e5087a110c95386110c661cec0a287108c670a9c04d825104ae49dc9054611804a32e43a68e0c87d3070c362861101be038432685e10c6637246f481cf07d2355a319c6c50c22038406f864d019a03640e781d30e7e1db493986328edb033406c802524e632d239fc18b06261b4413f867f0ce60c0c01286c7196a376c6d88df11a86148416a871115561c6c6c74611a7e6184418986c70d8a458c6f885210e2200949818cb48e171d0406346118c220c4c6d846118316184436386c500d61c2c221858d0b46) (q (ReplayFast.packedGroup 6 0x4ad63f6883a8ff71fec3d59226a54f154c23f84b8a3d3187c8f452a58fce20442e7866509414a8e23e84f509714a8623f84bc86330c9418c47ad8c4621443d68618a53f054c94ec6ad09b14a6e35682fc897711f425d52998aca1b9a94bc32705b54a56419881d0c354a4e23e84b8a50f1e8c913528386fe177a93fd22724fb1e948d382cca4f31c1c36f47f78fee49de42186b2a4e74b9c913527183521b7a937c47d24cb158425b52618ace14a23f4c7f70fd2128a92fc3790841494642086b0a49704e425e52478b86170401c523389be12841ae8421088e1672916c4850a71489e04880930635486e15f9406a42f485c37a452b8a8a14aa90bc6470c8a078a909c64701c9483e358920ba66e0d020f1c1e903c60392904c6a50df1481e40e8832a4030c7c1a0426f854a09ba8fdc85125ce0c6a8f7c1f7049d47a604a809323b9477e99586b0a3bb16e430d452b88f214aa8d2c06b0f924ab490e92b3001e08b28cec095086220328bfc097273945e600f8218a09f155429e501fa67a4f9c1a891729ff7017c10f4ff99ff2070480f4ff99ff63fe40e4904e9ff7071c0e181cb1ff5407e0e281c3203d45de96687c29eef03c407480ef1eed45c61cb916f97e201fa8b6c1d3020a1d5a217c069085e46540a5516b8d16087a8b4c0eb07ea012405250dd80860e941cb90db97e201f27c8cf9121c20ec486d4f91874a0eac86e4f8b9f2217ac7c55167823a19528b2c57f22c7121429b515381fe450602b916a9d0b05b40ad4e7f838e0b540a14d1d81de0a3c0f98d1c9cfb12142a885730a6d39de0d98e738362355a738c1b50dbd39b6048806b052a070c90f4e69839e07aa732c3c5011539760db81b51aad09de13b86de9cb31a9c37a4e578af216ca729d3630729148e29190e89c9f33fc1c44e43836e06d432e4e41878e022a71fc47d096d38ee32286f49c6f0a7c8d44e35853e07441994e3183de4e24913822a9c5b01c40ed80e49c531a2c10d4e1d8b4a07aa708c6a50e0215e437c4e0d807a0ebc1fd8e0980fa38169a780a29c030ecc03e872f0fc2115a6fdc1b10dbd37d60da8dea9bdf07740ad4deb8cb21b7a6f3c8271bcb150c3fe471180e21c426f0c3eb0145377e07184749bb7077c1994dd78abe1b7a32ec65d0dbd373614f81df0ee137060ef8dc08efb07c4125877d04251e7e27b847d0f3d37261a483949b8b0c74140477583b601c43ba42f785ee0bbc3434dc1855a45fa6dec0c703291dfe01e80e90efd36d68da83149b630fec0514dad877e02226d4c10122e1368601b821e9b3b0b2c8e887b1067d365e97891930e25363e0dd81b91ae909e613c86de9b1700dc1c54d8580120e526c1c49d0261360637786de99cb33943a34d479a8e0cca1f2c3e50e2535e60da81b71aeb195c36f4d73836e1b7a6b7d25d0456359e16983329a3b096c01e8d1c9ac7355c0f54d5f83f608826adc72900fd355e2d786de9aa7015492d4d4d8de60ce26a5c33506661a946a3c2ad0de935061a483969a771a9437a4d39822a056a69bc1c102224bc269ac6f3055a0cea699c1c125e134b62ee838c9a4b1fcc2924d2181f6104c05a4d1d84964fbc03d477f81421dfc1254d15a45201ea688c6cb1a0f1ed41a04cff86aa0d4c3434cf9838a203267ac07b2452335235ec6df0d7a0c22676c6fd22dd33a638086a50af21bd2672d27525e1338e3cc878c8efb1dac3be4cdd81fa05ec029925a99b320ec405859490c3041423a485d8a8e216e3fe91a70595216696680a08ee71dcc8c9814a90af1ab418143018d5a0bea17cc2f90cf20c0242ad2a9072d214e01e80a0909f04440a546e3811e1b8a426c06b242d064621681908e2f01b438b4845812a4eca41ec095278d15ae14a856a907301b497b442f885e4a7241bc08f26a120c60379272905f109c9f6482d811e4fe203fc06700fd01ee033807a80fb019c03e408180ce0202115c06b0455029604780a48153023c054424b8126092a0cac09103290e660368398872f01b41cb40a1811e02821e9c09507a50e560368394873b01b41ce439b80da0e6a118c06b046108b6035822c845f01ac117414b80d2052a0a3c069028d05260348148828701a40a143d1812a0f42051c08f01450f5e04a83d6833b01c40ce476d82e21db2413c845106d1f3642287cc8f3b21143ce475d908a1d72409c8451025208e42a88388faf21543eb470f907a1c3a3b5c83d0ed51d2e41e874a901b21349d54709909a1c223e7c84d104d1ede42687ce8f6b1edc3da47ab8f6e1eaa3cbc7b70f2d202e406880a8ff320343fc47ed901a1fb240ec8311045206e418881a8fb320c43ec4815906220523f1c8610fc51eb6430881c8a9f1eb42a7447b8f5a11ea415c7ad105d1f863d687e08f7f1eb43df4803900620b238cc82b0e311ffe41587fe8fe320ac3f8470d909e1c323ddc84f0f751da642787688d972174365483b90b61b2a41cc8530d9520ce42c86ca8ffb215c36546679076199a3f2c8390ccd1f8e41986668a9f1ff42a7447b8fca11ea38cc7e308f5006638c80188e2b1c5400c47138e260062387c70f00311c3638680188e131c2400c476180d61d8266ac11100d2497a668c0f500a2496a666c06f2621332634f91dc998b1b148ef4cc181364692126c09b049909be04d826e87c302741f040b5812e02d211dc0730475) (ReplayFast.packedGroup 6 0x194c778422984524174360949309f20e7c037802b00365274a478efea93b0e7c037802b00360ea41d0911b1df9526ea438efea9274174a3f9492a93315242cb5497802e001c8b85495864e43baa49c50720ba140c4425491875e4082a47c3a9075e181c1c690f2a91b01bc77e4e9f9d3e0ea41d78fd69d3f01bc75083a11d3d52262a192c6827f050409f9242a90f0ea41d790f2a8e31c949268394a2ef45dc051542f825a129a848c06f1e560ea489b505da0ba08a434f948b1166181c45f909100de00ac00d839f06ca0e3478a83a9224144f62a484a0a237181c1c650dd86924372856c07300de0e9c1d98ede845351c482e8228a15301c426a505d8d3e22f482e90918c1622b282ec4dd291622ca114d48728de0c140ae948928e2182c1144d35a7960b2a114c07300de006c0148607043e08a477090a920ba196c3288041285e424485680ef051a44b403d42298d3e181c30088a5118e08a469a8651270e196c88d913d21c14e1e0378f2d0bd63c7a89ec01b0052087c077911b211250bc9c4912da70e0ae288dc8ad0056006c1d285eb225a522c1c64d3581b201c4814913305aa17ac88d8d352279521606e80d900e252142c6548b80e211f426a4ebb80e201bc7598ebb0bd6231aa44d4712689521ea38934501ba0364038939f0dfa163434f9485890a13523b9c7730461520e013801b027552060af9018a8ff0574a374f0f80e201bc75c82d51e1d51f619391c328f70cfca3cc7b510d151de2b18388a8eb155c36f54738dfa3322a38c50728df036406581eaa8db005c1ce546b803600a410f53af8db64ebaa34c3c90115519e39587c707520e54a32c00900f9518e14491a4a8c30a2442647178e2e08b2a2fc6810d0a081aa2ec34907460e52a2dc1ef28b30a5c1165265a4ca04eaa2bcd5b0fbd515602880f5010936b602b8dac9c771bfc71d5453881a51461a883e0a89f04340ca544d8d4e1bdaa25c28d01d64aca298c53123d51f561e9863910061f52427c1c1109d512624383590d0d511e1478230a88b071c0a554438aaa0f6c8b2544181ea021aa1ec5eb0c2607cc116943d0eed50fe1258781287b20ac31c543ba4161ada22fc4fd0b664d1422f543988820d641f154378af213d4a1ac47d099d50ce419881d0c2950c60c78316a85f084445f542d80e608f401780e4a857210440885cea85318fc35186f4a84f18a4200542588fa508e3568686a82f1894a0b542180a60222a0fd3cb059950762dc85cea837054c35694188947198c2515419890a1362a0bc3630b9d50560e89304a827185490c86e6892f199424b85d4880720cc3ec8402a8231ab4267540f8a86159c292540d863a02cc13f540b864e0d02a04d0fd1e120e9488354079db642541d29096a80b423484c86132141500e2de9154998b1a8c66253fb863e1bda9fcc54906564e327b6c2611ed94fde04e80990aae14ea9fac28f10194fce27f939ea787156c9e146678cce4fbe3f684a0a7db158c20e49358c5224d29dec55127794f8e166879710961ac29f0c62111cd4f7604b801d013600bc10f8280a7b3025c04d827ea7ab142425b53d18ba24f2e40a8792a7931aa426a52a38ab24a8a9e3c32b22994f169a88840a787027404b846908394f062dc85d0a77b027404c85750a7524d63118934a36313848d84619849218629ddc09d0132154c9dd44a389461fbe16687970fdd4eee23f853ca76f025c04d8280a76b00f403d45f18be21a1a9d9c50727631c0c9cf53afa2d60a029d6c81d0f4d4eae41988150b9d4ea600e802f043d481e90386168e43027404c84850b0214fa16dc2db0e42212a9d3c4850a794e9601e807d269e20b29d1c0d301aa0cca8dfc695064246fa9cfc69f0d854e7695a84a0a7330a8c0fe823ca72b0a749c0539380ba02d29c8ca6f14ba0d8c52651f58c4618b48fa538d8c46092442892e706294e2e36986cd040b080c1028686a70b024c1439320a70307d411e537f863a4aea1ebc42d069e0e749e683d68e1301ac0f78708a6fb10c41a785eb07394de61f193e70aaa48b29bbc29503964aca837c0ef01e241ba9bac6970dd14dce081937183a203929b6c10326cf074c0725365a1f20ebc8884e35a19e38d48734d5381fa354a9adc3410f624d468e882caa6970154042485f90be20fa9a4d1510d654d1603884d6a67716e42ea5331a6620c3a892c363079e449299cd32b22894cc634f81d12661436e86d83949feb3ee43098ff4a66b3d240b18f30a66307ac27f870526494cbe0af8165201d4c9618386c2a63f041407b8f46a2df109c1d4916f07354c6e01e83f101454c5e02f813aa6271cc40505311853e0b0a987d2cd01454c2e405883a9bc303a401e85a51bc211d2984c0f1084a48d26c1c04d1b054c1e309863aa60b026c15280e48e971d2c0985303836e39c23a4c3b1093a01f43a48130a603048c8f552ff819e0cca42cc8590e4d48d60349234a5fb018c97dc5dd043d4be60318038a5ef1c0437a52f58b8a1aac34352ef850e07c412c824aa5174a2c0a452ed83ae0a9419952eb89ea13f41c452df81f202d28a5d1a70f651bae195914522961baa96dc5b70ba14b4e2ac86dea5a3156425b52cf88fe12da965c50b254d4b0634492c0a593204c410439181660a0a1c3c38700460e42960c7030dbd4aee07d80b4a56f017420683510711))))) (q (q (q (ReplayFast.packedGroup 6 0x168c7f24ec790821f9c2534ea992ce3f942d28ea782ce22f24b3c167117a259c1d583a91d4e3fcc2d68fee9d4f16942d18fec92cf059c0378ea91f46259c74e839f1f4a3a941d38ec7230a3a9a7d2c06f00e63a6403886511d5617ac0c489690d5217ec34084d492cf01bc4b34fa380de259ca374f1980de01cc74c829705123aac3298e9a9dc71ac44b5c7e3107d259e2d185a51d4e0e9c75245ed86ba16d42ec896712d6187c2e7416780de163c77185ed02ce3a744708ea68ebb1f1c95691932566003497841678b1e059a2f6c58f0452037406c807109b613a426e894709ae52ac2c68167254d166e2dc861f0ba1059e771889904523c64037859b1012210c3ae81670bda05f40bf8f048bdb451c44d45e58d0219d426a413f83060c42089c28900ca4d7499094610e1a48742f685e5022608ac3f1813f107e1ac444d4f2f8b6e173a77cc29526c13b8e77c8ee302fa51ba792c6a929153c6627484dd09d6251c09b889a9e1747441684ef991320e7c11480dd01963c2c7f084751df2136c27484dd128e3c3e2af92929e1722641d582291df3234468ec6b71092202c2cd48e38056006c346868b071a34ba3eac0dd019611d432888e300e63eac7ee85eb052e10d41f580db005234747ec834f0faa184c12a8fb69a3b01cc7d5865b1f7a03bc7ee829707d6036c0148407081235d47a0831d049e3edc12d92c30e6e20b2471c65b080a104c2088d7511c634744708fea9a3b036c014831d049e51bc0ae81891f863d247fa8d1d1f71238e0398fa51e6e0c740398fb31f5e036c014824f1f46096c30988e29dc722641cf80dd01b6032c03980291dc63f347e48fa708ea0e941f58fc7080a19447e58fd3085a0d3c14b85eb0faa184c12a8fb49dc73b8c772c17f28dd3b8e44c839f294e03740658ee31c46440c88883a508ea43e432b84111bf53b8ea37822909d2137409b89469dbb440476cc3a521ed34b6015801b1a5934cea318011073922661cf822900de112444c8eff0766521c8818d331f9212cc8ba4d33913211240378eff290e01c480a844b089e057c0858ed90e4a1c9c93a92cd1dba3dfc0d08d3320853b760378eff007e028a76cc06f1dfe01c480a815f271241dc764c5dd28d53b062ee827504393ab636f81b51d593ae634586de913351fc44c4937a8561ada44cc8f5075e0ecc224844b089e0e7c015801b126e22647638eb9071a3b02763c0dd00e213ec23e9091254e464275cceb9075e0ecc760c18922413ae61d985dd03123ae275ec555270d3aee436880c9d7301c48138fe3211200fc08593890e4a1c9c93a92cd25e2070482b81a11d5b028c7c74899875e0ecc22582291136222435b88411092204440588990b2d250e34886e691331b242a08549111611f425e837f1126173c2dc8898926f23d41d98229025205f4a52889a91eb112c11488f509b613a426e84eb126e251c44d855f02fa4a4a47ac44900de3c7c470c18928dd229605984208893113c2258449074e0ea4452864f073e1bfc75c88e11d5a23d44a14ead81b2032c039806f1dc23b6c74ac18903d523d6242851700de23d42998ead1e5a3a5479148f581b60364038806f1e5e13642f586ad0d520cec78788f49d5b08a4015801b28de13ec1c685fd00de52642f581891e113a561a7937d279a0f424bdc32523a9250e1d083a9074e0364065806f1e2a3bf4a4f94ac91c30e7c2278449074e0ea41d088a50daa1b5c37f864f0cb23ae428b94a70452037406c807300e201bc91685b112f6238476e8eb11e323b0414b894292f7036406d807300e201bc75b8ee1290a3b14356856b06763c32470c0d90196527c470494380ca024408881c124892386039807100de00ac00d838d0a2a4adc2fe85dd02ba0a0c47089431d5a3af47728ed9012207041469236928701bc75d85eb1df23a547648289011e52ba470c97b128625f447085490d6e188c9954eb981ba0364039807100de0194015858d1dc63ae47978297270e3b1c04881c10e8a4d8c9f3937d1e4922961d083a90892113c06e80d900de009c4528efd1e2e52b4938858d243e1b8403780711d6201cc76e8065012207042b58f0b0de63c6414b9400a4e301bc78b80711d6201cc76e94a701b6036423f8553097a16049388ec10ad60ce4785527180de330c93854ad80de0e841d483a71e2a0e7c8c254a9869e0f4290fd1eb1d8122961d484490896113c1cf822900e601c403794a9114a14540ae921f295a3b6c7838eaf10e2523c2c093871d7e52be0e09236a95b52a41cf918511494e1e06c802723d54a2e34284d8a43f08a406d80d9067214540ae918500e601c403780651db63abc4388efb291e071c16a928aa40b155482781ab08392296015801b073e52a41c685dd0bfa0ea41d38449089e08a4039807100de424475b8ee11dae487ca4286ad240a3c3416a88a4a43f01bc0398ee1243e1bcc9c39499928625f435b88491016526290fc07300de3b840f780711d6e019478681c705aa0a54436921ea9530ea41d3806f2942424478294a929571a94a4554a98452037406c94850b1a1ab495381370615529e06e80d900de1b14363858d194552969a186b6a947084431385d6a9430364065949f89f607aa438c06f011e02544388e8f081a3c02435d23509f621aaa4ec06f00e23abc0e081a31d7d523e14b82891e12) (q (ReplayFast.packedGroup 6 0x34ce2b2807126f5238e037802700361a347d58ca083170b4c0a4413fa25204fc2d6912911c2062a255c5630979062e0c591291dca3f2209fc4ab075e062c8949101027e3f82459c6a909b11f56352889e8a1b098405244ab83160094089912921e63f5c7228e77030651ba1c9c8470d6d062e1c9818b02ba0ea41d2811309560e4c2d69128872751fc0c5c3a9074a059c2198113225201cc0378065116607240c58edd212a194432d9409219a17ac0778d330009062e1cf912902260e941d484db0316060c28087d48317059c1cf912902260e941d483930aca062c23484ab8a1a3f6a0c5c4db0faa01c436085150956062a3eac02511c61f547ed48b380e2404c09f8f9487270ea41d2811322520e7c06e80cb11660e4c0c1850108ea3b72459c02509b63f1c4718fdb0b5a1f521c9c3a9074a044c894839f072643dc371c8e10a1b3edc894439381ba032c7db8474822744a41cf802b0036044c1c484fb00360e7c0158113225222cc36083890952059c2b2807103171364356830c822722cc894802700363ebc2868e9700de044c2348ea4822744a445986c102ce062c2868e971d3607242ad83eb08660e7c7d284db00e61b8c1c98ea1082610347d88fc11fd202541a781129d4316b47a34393873e3e9421983eb0ab63a6c0e486e308d20e4c7e046e380de201413b865b1e8e00f407486e29d3701c42d68f989d2f1434037880502ce062c21988b3073e3e941ae912909b601cc0388e970d821f547cc8fb103923a6c7a38417081a3fa41a782771f820254089c28901de019400292b302ba01dc9568113073a004c113928084ef036c06582c30cb209da74dc06f100a0e7c7d284db06ba1f541f5803d01d20e4c7e086e380e63ec406d80cb00ca0b0c32982571fe20a5c371439381d200f40398fb100ca006c014828907261b8c7d082571d33177410e4e9780de10cc0388ea51d2e3a84202841303923a8c743806f00e63a6403286510cb63aac74d937d255a512a286c167031610cc4599129073e0ea4286837f1e32163c8c24f1980de3a841bf8f1900e23a5c0e4880507d60e7c06d80cb00ca3e6c07680f31d0e3a6c20b91850b5e0b0c18e8eb89d43023c04a8e87081a3a8a286c8b322520e7c015801b071a13d4470418b916644a40b380d9019614347d98fe10316163c74a418b80de3a847de86c100e23e5c0e4842901e201cc7d6839f00ca00ac00d818b1f764acc3a2872925e61f847cf838b1fbf0fac22a4f9f8bba3e7c0f79389045605747dfc2d306153e6e3a287e108a9062e28b806f1d423ef40388f97039210a407880650316023c0488f4303423e6a7dec0731f5a0a2414b8fbf0ca63f9a7ddc0dd011e02547a194531fbd3ece4598fb322513e7612491429d8f01c4340867509b114364599129073e3b1c015801b08d20e24286850b06213b1e45988e1225122ce1cf8fa502ce01bc015801b100247947de921f071210144598fc91d8e06a46ba4ec7a1fe1594821853b0a4222e2459c06f225248dc7ce839f0056006c90f838d06ba44a426d8fbb0c0e22cc46888bd0d6e15247634fbb8a02520a7cecfbd073e00ac00d921f0712104c1f5816700e601c40328f931f4e3cf40e4803d01d234b47ce83931f75487e7de91290b5a52827ddc65b1f753ef6894921f1f7a3f3290fd21f00de44a41d492379f7a3a7290fd1291f7a3f228f2c39f0056006c89484af28ed475634291358cf21362895c3ab07463bf2894c167215b15949a250a581b60364380833a800b03bc144880d246a1c94002807aa0b7037406d802b27e248ec0414fe39fc63ed67da83ab1fd70ea48884fb5a2063ca61d991009e2f397c1d88e449d4f396c6fdc3af1c89059e1cf81671d4e3c5c7da8dfb07520e941d58f291fd644ac2cf91269e53059c7538f171f6a37ec0d88f289feb07cc4264ff38c4e08441688feda796175a794c39f074a0eac7f687071e513fb67d28e4c9e53009436f4dfb82ce3a9c78b8fb50e0e01c47948dfb07664404812816302fa21ca6fdc025073e44cc72f83af22423fac6fd4fdd851e4b0a794cea702ce3c5c7da85a51e513da6077807320b63da40208261105a4d3c03d4f29804a0e7c89b8e6307620ecc89191351e5206c46ba4fb59e2e3a9c0b3839f00de3ed47ee8fed1e3e3c741d68f110e0e01bc7f58cc71bf53fb60378fb5073e3fb46698f2707423c547f587071bf53fb60378fb5073e0e9c1d18f130e0e3fb27f7c85f23cd3fb67f5806f199e37ea7f5c02b003612d47f2c55b07113f8e0378eff1e0a0e9c7814fdd9d4e3c5c7ecc5a526893f2e1d18ef487270a240f782610dc602941c9873525e608b27dcc47d25a13ed603891e49f4b00ac00d868d0d160e32794c02b0036104425a83889e2f3a9c0b3806f1f4a3c5c2d08f07027f1b0409f4f179f4a059c0378fb51f963ca478383a103063ee478b4fcb8b463a9a7e1d3df149d32f665e8baa9f6b3e94753816700de3bfc0c18fb69f4b3a9c0b38fb509ea0e941d7835d1f8616847d291049f87009c00d8fab1db93ed675381670b463ed27dbc4f529053ed67da83a91f6e3ef60bf8fb98966520a7dbc5ad22513ed689191051f6712cc7d24faf89663eae0c1813a9f4b060ca414fa38abe38fa754c073214e42b48524967a1120ecc843416782ce22f44b3806f1d423aa47f083b31fc6) (ReplayFast.packedGroup 6 0xfc1fe83ab00de20041cf80dd01b6032c039807100522334062900120363d3c2d684750ca20fac202865b203a029480b900b086a17ac14686390c26095c1279006818b0e7c7d2872524ea044c01f83fd00de200406e80cb02161af42d68475080a10446ba92f1028e02f406281c107a2068c82243d187d61c943db924d0e4e01cc032834f07a20e743868517044e4e1c81946bd80de044c09480710d79226608592f090df0724978473d87fa0e940399095075243dc396878b0e4a497406d806f0052194432d9409219a17ac14682b92586095c12790b487fb044c1cf80dd019601cc038806f16be339401f83fd1c32425c80a815f116221bca4391010b5a11d41f5865b219e03bc39e8727259a158c6ba80a3036a3dfa437c8b1022601c41fe901519ca057c01f839f003600a4470910101e221bc392938925f641da437c3fd19ca044c038901502be042c1cf803f1162238488080f11132168c88281c9085221bc18f927502860b4c71a8073212e01941448eba91330ff4672811300e240540af810b113244140e492f119ca0ff41cf8113007e01c480a815f1162238488080f102161d4c8c992250e5604c49c4848f1a5a41da437c071202a01cc84b806505f2439c14a82d510de4a121a1c343266e1ada44ccce5022601c41fe901502be0e7c01f88b111c244042b2889911792386038901500de2d7c06e80cb00ca16b446684750ca23dfc202865b220e023c07490ff00f6433c14684310e4a1c9c40692cd0392378488248b199ca044c03883fd00de04a47da86bd831a16a67ec946e87fb33940898129073e037406580710056006c45883fd0b521af499790e10766437c72e806f16be23347ba80e907d6238439393891d9241b2470c0e9007e4c3a35ec5a9073e0ff47d2811319ca00fc0378b5f01de23840af810b19ea233475482890e7a1c9c9128ec912ce38c41698ead082e06d435e4ead8056006c753cebd07113a66202915f254e0e2267ac8e102be03bc01f839f19ea3aa439e8727259a1da476489671d323e341d98f8e9d3307bc015801b014609841f582130b960e2a67ac12901ba032c015801b19ea397623a92a3071133d61f5810b02be03bc01f80db01b201ec392872724ea4b347648f69051239fc0518f871ec6359c71848e181de00fc0378b5f073e01c400d8029204e0ecc0b2902500f61c9c39692cd0f1623347a888e107d6029412b82611d323ff2470c07100e6400c144802b00360e2c2ee82b904c23ff2466cfa5003606dc6ba841326fd16a61fe811319ca22c403886c11d9216a40af8079201a3ff446688e11ea12336038807302be400c0c4803f03de0a24466873525e63efc11548e1873e3e940378b5f1cb9233613080a090ef07240a145a9831221ca1fecce5022604a41cf88cd1dea0ff48c2813f8ac204fa1fecce50226233477a86c1031223840af889b09b63a9c458803f00de2d7c2d485af0dbe397418e81a31eee45cc43b830b0d6e222416988410c5233d4411905507fa3d62470c07129224092466c8b1007e01bc5af839f00e601c44668f9101de3c5c7729027214e057c085873d0e4a1c9c93a92cd1d5a16ac2d281a3226e238482b4ead80de2d7c06e80cb08ea0fac2b186571d593b96077803f00de2d7c1cf80dd019601cc038816507624084851810b0e7a1c943939275259a3b9423a83eb0ac6195c36f80a3036a3e22772c071204201bc5af85ab0b4a068c891905111c3071497848cd8b5a2382458c39f11623e9432d8ea6916304a4772865b1a6622c245cc189062122c61cf80dd0056006c77a8389254e0f8446688b111720f3c89783b322613bd677a83b30762447a77ad121075e44ca772c06f16be036c2b18deb063a46a272ece5d11c13b7e2b182769d87042c75ec48f02613ace098848f1a593aae25783889d4b155420e4ea3864a3fba750cebd1ae93a7e20a8d749d2f006c014916b1b353396037811319ca3bfa748c09303e61c32739c6e1067533960378ce51e3e34ce0c493408b4f169c9a24ce5873e3394247802b003601bc24e8f1107120fac27184dd00e23acc0b0810b0252036c2b18d331d2201147398ec3037a070418e92f10ea64b3405180eb1d2d39ce26d806f198e2d7c0d186df215a01bc79085a720ba25c2699c39f0056006c1c4856300e601bc76f80711d66331c5af92b708263c6c78e8095084a09dc77a828901e648d40e08e9e99cb01bc0388eb302c204a47398ce51d2234cc74fc1a11d8534ce0948e7300de01c47598161021607049788753244a49546728e9101ba04c40ca804d1e22514c78d85211a663c8274dc561252534ce0378cc716be037406c81b7036a1b7c2d386ff0b19339603780711d66042c9c38ec3038233946994e97a3523bd2739c4db00e24a9c26b8573045224fe49f84e9128d34ce022813091c700ac00d85591fc91b8e9fa873083071a0425e4113a252238c470811282cf157c09fc47d0979044e0c1813f0226059c039807100de01944008cbb1d3a3bfc76d8eaf1dfa10cc0e483490ca2196ca048ef10bd60e749b18e9f1b1e3a3a0c1c13f022601bc0c18eff1dfa0e847814183822604fc74b912903061b8a471c13f022644a40b38e9b0b5a34cc2ae88e31ce63a5a74fc08f051203ac3a24e9b827e044c894806f1dfe3bf41d085ad1e053a5e0378e9f1d49))) (q (ReplayFast.packedGroup 6 0x3b247ff850d0e6e516a438c071014a09dc1fe811305ae0eac1d49029215a169481542d780e201bc0948eb7074e0e8c75a8eb11fb20b5a052cd33014921ae09f85148fa3158425e473d8a8a11e425046f190820f462a2847907a11bbe8e786e6880f07bca304277880e09dc9a080a48dc7487411645afa61616722d4c66f0cd213622d3c2190bbd113e2b1841e889b0b4c97644179ce618f2203c277031202921e8c7e7094109de1e881e704ee044c0af887287a30f4411488d087a309dc1fe83a9075601c426b85651a3a22f213bc3fd022604a40378277074e0e8c1e88f13080e0b5e1cf80dd01b201c4015801b09ae0b5c1c492a729561632203c3fd04ee0e8c1d3806f07a23c4c089816102520e7c20384170056006c951911a882f079c44d440784ee044c0b0812909c64a8c0f3888a87a3044c13b81291fb20e7c06e80cb08ea0b5e7878229127e1374271897084ef101c1fe8113073e01bc20b8f270742109c78a85a905ae238c226827707a2042c037806502864a143a9808f012a000c9128e931e461034756427780de334c64f80ed01e63a4c13b8ef687a30e7c03783fd082e3c9c1d08f1505ae238c0e08ec503460f42226c0d905a601bc20b8f2707fa036c0398ee105aa3c3419d82d7073e0e8478a88e3214a395a16bc3fd082e16a4089810b080e01bc79384270b4e113491a80d900de044c085840707fa105c7938427089e3c3406d85af05a60cec16b8cd3193e07240e090911d8a1bbc2f6c1a50dbd16be05283fd082e01bc79381130216101c213844d0b4e16a40329285039223d445e45a980e601bc7708289052e3bdc3298f2c889b01bc6698c9f0899113e03785a719a601cc7708c9f00ca0a5416a81c7250a1136227844d01da03cc4968e931dbe3bda2d3c08f01223a4c0d08ec4882f0e7c06e80cb0226101c7ec847507d601bc08580db0ac6105c74980450b4e1d4c96680a90146095c07582c31ded169e0378cd300e63b8464f80db01b239fc97881471e1a07041698ec50676068c224c6ff0dbd105e0378cd3193e1af2203c06f07fa0364065815d080e3c541d08f271fb207aa203c15d01b2032c0f5839f11c60ff4037815d0b523c9c16b83d180de334c64f85a70dbd0b5e213807300de3b8406d80d9005206d40d1831d1d263b14127808f01da3bbc14783130fa2359c78640a5822601bc05282d707a2057c0b08f0487a30b5c1fe807100de3abc1d5901a85af044c052815d00de0ff403882d71d5e0ea41e8948085af044c052815f05ae01bc052815d07fa52341d083d11e050b5e16b806f014a044c0af8cbb02ba20041fe839f07a23c0c213947f11c616bc2d18f070392101c1f588710dbe01cc0378edb01b6019401481b5063a3a3c12780ed01461b8c77444078056006c97543d181b2032c97142d780de0294089815f19760574400839f01b2032c022804d1d1e3bf41e881b51ac503162d781ea814b0ff4089839f00e201bc00d8029018a3abc08580a51fc63c0c1d084271dfa0b5c0e484171de2101c022804b1d1e3b0476744078bda112403780c5073e044c0388eaf0216029478183fd084e0e8477e82d70392101c3a9922500e63b6c03286f11a5a3b3c0f7870d069e3c042068e8f01da523c91a46f180de01c47618eae8bdb01bc062839f022601c4757810b014a3c0c1fe83a11dfa101c3a992250056006c1c4838b091e1774767804b026111262038753244a031403783fd014a3c0c1d08efd022601c4757810b073e000c43883eb1d59105e03780711d5e01cc76d802b00360a24079923510d621c41f5838885af031403783fd014a3c0c1d08efd1fc6136c0398edb00e23c1c2d18449045225c416b88f305f20c7c7f789750de61bc478482ff0bd61a0c2fd896885af08a44b8806f1e0e01c475780731db60b5416b8efb1fde1ac44ba88410de61bc44088f090bd625a42f685fa880f031403783fd014a3c0c1d08efd1fc6136c08980711d5e042c0398edb1cfe3bec4378f070b46112411489711fde25d437986f11e1217ac4b485fb0d0617b417f881511e6211c16b86b0814b01bc06283fd082e44ac782839f01ba032c2d6847507fa01bc20b80c50ca2502421a865b1de201cc76d948f02263bf40268cbb100201941f5873d1d1e023c05280eb080e35d4a4e92be8e7b105435ec1b51ae902961fe806f018a3c04216809507d6044c20b8efd009a0d240388eaf021601cc76d8cbb1002019404f80a5083e1b74a47865b1d423bc475f80eb03824d7220bc11300de01c40628eaf021632ec40083fd073e105c74780450d7a0fac20284111e020d3c05287530e7a070475f81a31ae90296047807300de3b6c06d806500524b343868e9103de3ba4767824f04ae09a405280eb1de11cf6062806f022601c444c8eae8d7b044c094839f01ba032c015801b1cb9105e06e80cb0036104c23a937f0e0e238c36f40c5818a03bc07483fd07520e940378801073e105c86890cd119a3dca20bc65b018a03a41fe83a900de20041cf8fe31dba387c7c18df507a300ac00d84171d550316089803f00f61c9c39e80c507a2044c1fe83a900e24064085839f244a4b3401f802b00363a9c1f5840d01463e0a1e8c11307fa0ea40389019021601cc84d8727244a1c9401f839f221202541a787091d6641e2062c73d0e4e4b3439287cf0226) (q (ReplayFast.packedGroup 6 0x12e22c8c327214e16441a09479238549de031805f097931061938fee982731042a38c12a43318b493b921926e9518662285471831516e310861f18212d365a68543169d5166576854315dd1c7638e86b2a87b188ca1e54538d264cb2a25d1a3238d511e1ae93498c3e4d24a0e544185620d12a1ed27724324f52a1dc62710454bae1b292eaa7df4fbc40b54378422282aa19c46d23b3158c8ec542b8a8a153460e518ba3165072a14c8030f91509611d85faa81f18941b3939ca80313741b284a0a7eb218c9ea536188724d829f9c5450a9a30929f0c06307194f7e2ae85b29fcb3f9493b53db8d26477a9eac62d0d2e1b9a9e7c47927394e1e1b392a4a5d74bac3f584a0a6f718847a8537788ce229260dc5450a9a152460d53738a8a15246355365825a128a9b0c46926792b063118ac0a61f156c98753439a6a4b6a253c7ef094d4d0634d87e2a6771214a085337a78a4512999c6b1108220448e88d7f093e0b42997c4850d5a054c269530f88d216ca985c69d0de94bee3159432a587498496152eb902a5072971c6930d654b0e93283e2a56b18ac32f529584220b2a942c833103a49da571c61f15c5498601b802324c1499607180d124c949de2de862d0c2949c63fe881310e130be08382c295cf30bc313862515cd30be5888629185d2b8e311862115c5499616191e4a4c30d641a885a6a497177c922c6090711490e9e582cea4770ac413d523789be128e25193e2a467188430f8c26a43f188430f8c30a413463c1f151e58872110432f51dd88720f8a8e9c6250e6d3f6e3108fda9a0f4ad425348699a0e21a28e7cb63228a31ea8dac47905ad46c60528914a35f462c2e851ad855a197a8b7c55f080a10e425b848108fe4f9a759ceb309ad44a63629128a263027424184b709720d4409a8038a25f474c35b512ba7ce117421051298d4a1a1a891c03527cd446e2af83812495438641088132839437e37f92089f4b0c847d250db8dfa3da285ac0a51245247e052891ea15b029447d50a7864e3e9248dc0a512354296019803504aa038c9f3500581be038480250a383ae0ce2848c035004604ea82ecc9f230a20027bbc6591eed0de61bc88a4a0af04b416650558c3e4772828c4df204a1ada822c3111b2540b634c83270dd140ae0f080e4a05304a40c781bca04f0d649f350258ac6210442487e7101648ca811c6a9099d408635485fa85af16f434982d6904f16f434b8826a02f0c948f391ab062940368d6852aa0171fb440b500788820a9c8024eb18c563ac2802c255006e4f9a7cfcf9f10c9400e0a984d69ffb137c2718bf49fe346dc3744fe7a78a1ada7f2c69124ee20827f1c8410d6d3f8631694089fb716f494a4f0b9e1621023fbc479281e1a443fb4fd989121a1a7ebc69d1c753f4e26c84cf029e14527e8c48902ae4a727e0c1571f7f12240934fbd80c6087a7ddcd7508413ede9b28f049f6b008c10f40298052036c12a4fb381be07aa7d8c31b236a0b2a413c8270c39217e42f86b08c3b16f4316861c9f5f17ac07984069f5b036c01c4faba68645127d2d20b22893e867e28fd30dca3f427cfc84323cd209e41388209f3307340724f97870610827cac82326653e3e3d191429f13137426f8bfe9f0f137426f8c069eef17741414f75a49e0a0a487c0a5121d3da634e86f89eb307dc10f4f538c3e16e494a4f518d22477a7a7d32b0d6d3cb61848e229e470a1ca1e4f2189da50ea375c6990dd53c6e07894669e33023ca254f1780d64dda787c0f122dd10be0e4842e832303c40c8450d820639a2023c0470a193a460358e909e1b15148d84ef58d1a50926d8c0ed1b613ba614f93729d7b150c9304e0d81da3832422c431108920f6216883c90730a4c41c4837807a20da6c3c55927a925c60c3897092d307644b448a58ac622926bfc61f267535ee35294369adb0c9c8e1483181ea20c2416c0e9105935a604880951afe35ec0498d6d26b235a49ed8d870cf619cc75e453183b214c2470c5f311c13b9638293f29dc318a49f04edf8dfe50a276ec05128813b2637e91ae9d8b17ac38b4ec389ee38fa760c443054e039275ec5eb0bf62322133c21104cd3aee28485b29d6f07d411d4eb58ae613f42d94eb3a8221d42758c31f28993ab628284d69d570a741204ea98066007c10f4ea7a79e000c00890da9d4307d411f4e9381de1c5a742c68505fd39fe1a483988e2f525c38b4e738886077c379858c9cbb07cca234e598d4a12142c084ce9c6b16049164de18ab212e26b3c36706ca292a42cc03d10b114c60928530829348bc0a44d6383de0a541154d2d8bba07dc10e4d1d88fe14e267ac5c700711bbe34886ee998307f4660485981d2216403d4ce5824a14d48f5497181fa51a24b5c3391cb20cca4b4c43f0a6616324b3c10303d60b0c49fc55d063a49e2496c02306a2499247ac11505c63a12479c1db0675238e0fa824291c319d4336867b0d020804466c29d047922c61d683fb009203b4213834928ba1f0c95687bb0fbe0da42708450911f024408881c1248521ce02b83c1010921c631285ce8e6f1a4c2db942b0d650ff62db82d792d61aca13bc88f09be524c44d41138bd65162052c0dd019601cc038806f073e044c1fe827712b6029416b83ab007e0e941d49005204640a4466865b1ea6403c074887108ea19441f5902d0bd6) (ReplayFast.packedGroup 6 0x13745dc54dfa9be138c26f8b82ab63302c63084dd191d564e27184df17f12d865b18b7710c61e8c5b0914316ad2dde81695930d2e2dda5b0c7a30fce1cf48a18b60ab270c943744b63864a47e25acc7a30fce2d8c39e914316b12d8e8a18b62a3af56b4ac94bb1ab5656b4593d5b1238e21043f3873d278e2c9a378cbcb178a2e945d886f123ad52561648cfe9cdb525473650d5a28628d283ec061027539b678390ef213e412c86a907d01de07bc7364f0fa0fa3c1c882911300823c3aad8d3c7164956be0ac929cab5b2ebc2b38bb8ab571f64ad54b4996c22d245ab8b39237a2daaad5c9432b262ee2432c79d10c956a608c811b0d0d569e06880e103d5497e2b1925eab4b021c0f28088a057079481555a382fe06f2ad0c54d23f5567e85a959b215956762ab8536ab370b2c1928db4ab330cac8775531aa6240b2acbc65304f556560a984d8ab272e5c5d78ba3237a2e1aac8cfe7191d563e5c38b971f3e2e8aac6c6c121ed3e7e2258f9eab170b2c3cb884b0d66479cac4c693178949e62ae9278ab0f01c406c833905f1561624685389f3f0d8426e912692873e7c4a15461815609fa9f9d3f328c1560e348934909323e529e8c21127a10f661ec917cab0310741ecd01f07b2461aabfd57f09c6139c4d3557f959a13bc4d5557d9736138c5c04fed9fda0b2aabdc4d51bde133aabcc5b9282d236605288d8aae70914ab9557787521c5aabac3a91d4d55ce1e6861aaae30c4417f556f8b6615ec0f146158b721852ab6cb790d6155ae14f833aaad30d7439b55678af23b7aab2c2111421395e3808e56aac715749604869864e21a48164c23984615142a38c169847310c2a68c22a42f0d9c1b28bce88d71c0490b445b88d6116c07255618ac212e2aafc5670b2d55762de8616a3831e5c42591c096b715145ad555b86e20d6aaa5d54b15ed34d62a38c288ba334d42e855598d521a1c67ac5c519e9555e313951a90bf1a4442f555587261742aa9c54914d555461088e609aff34d46bf53c18c3e4f02aa7c4db2525553627b92929abf018c6af554b960611e47718ab4aa93189c30f8b1a88a34cfc228554789be15247a7554581e6114aaa1c6ff0df1402e805873c8f6f1edc39855418dfe1bda1c9c815072554fe37f944ca1c34384a954ee38d2a3b8a999c61f15fd490e99984990936490a579c6270c3e2bca9e0c6b122a24f02692cd25101d4dce9b98c4eaa7b29842a38a78aa77084450f4c458a92150c622553989f24a4aa9bc12d231154d62a49458aa6735b4a98d1b7059554be09b8511097154b63168ac2aa5716e430b5529860a1b0aa93c5490a8630faa92c5490a862f6aa91d3cb27815486108951f9a6a4f02a8ec3412297452c166551b8422216aa8cc0fd01154bae26e92ea95cf150c9e74ae395c62b9aa8bc0590275545609684a6aa2713ac5f2551181c211d2a87c62b0aca4c2aa86c48706b5542e21f933caa13121c34345198a323f92a83c3cd06ba106262cc5fd18b1489691287c2a37b0d8422584dd237a1cf2786c05d037916be09687ef1e1914a622585ae8a4f0f3c29385290cca159430a862b261554162ab92c0aa070d849ce48478ac64b0240dc43f07c517be423881b0bdd52d6a5a8f50aa03139c9b24c1b8aca1be2606d4f31f291f6660d8c0c880311e41e784dd06c2112c25084010fb21faa35ac6950d6953fea7f86290c422acaa7fcb470c462a9a35ac6b50e7953f68d186b0a9f753ec314862115e553ee60a862315b953e60de94f781ee02d2a7ac15310ad3036a7a854b0a863032a7acc0f0a8e30f21e8c3d1296b52d4310862315bd53cea7986210c462b82a79cc290c522c22791d10b222e10c479154eda9da278aa78c4df09c6139c4ef54ef8d2a1a4c5a94f978ac602c47cb54ed89c213945fb54eb989e13a45f354e996d6137459c54e78ea21342a72cc8b23ea321aa71c5490a8a31a2a6fd4df1739538663484791899537e2748b7ea9bb2d3c2718b3493fb15244f9c545174d278e4fe89e309ba27caa6dc54323e9536605692b7082611140724f23a22e440c84e90d321723c8c8854b798d221a543498b788b4f00dc01185c10b4d535e2b0813703ca4e4c0de54d5887e110498554d381b2163476354d188fa44a2a67c0c901a607aaa66c099012e06f2a65c1bd01ee07aaa64c021016944ae895841ea98f0a6c12754c58a8e2b82a61c35b007153063458448a97f0dfca5ec35107c52baea5e86210c462baaa5ecb1d0c5230e2a13c44b284d52ee27684e9297346e44f245af89d616baa5bd4b70c42188c57454b7963618a461b54b595fe18a461051c988ee4722a59c561292311f4a484519a3ce3e5441f91490a324f52a3dd02d064e51ea8e4d1c9097952c610492d8a95b07ec10c4b158e6e2c52a53c35107cd4c2e37e930aa94304a40b34f0b9e161adaa4fc54b0a863082a4ec4db02524a4aa4cd3cb25b5525e2a585431839524e1088a14a92313e425b548fa91e151c2a18c2aa91f31a42a58c22a91b2d845d7832718f5520e35585c70d0d52061088a1c984b52042a1854b18495206616854718d551dea3b8b8f0a8e2e9aa3bc5430a962e32a37cc270a8e318aa35c2111425519e8d38813059e519c2ea5469a2a21ac261ac6910d2630d2921d2431afd2b0630f8ac0a8cf0d7409484bca7a34f4416854638a1e)))) (q (q (ReplayFast.packedGroup 6 0x199e55f86671f5f3a8c3734f098aca0cd418481e10b62038c12090d729be53ac7518325163643c487486132165132635691ca83ff236402e85151f5e068476e85150312565c0ae841311b2017404b904f29b244d401c81ff066a0aa416291da83ff0a1426d82af046607fcaa58f090992130c3434f099ff2412c88a842921761b9485e901d221e3c24826809302224c2285dd0cb1df6439c07980672ae9412e82590bb062643ba89ac133029e122489a8126a09f078428a4faf812e131426086870342159426d8563209e06240f085b101c60ce4a0982c51f5d504e01c82c71f5f3ebca09954aaa5b11149c543efab8a0fbca09c6e71d462c6c3168b168dcf54b456243ef8dde2c6c5748b170dce2c2ca5b85bd0d2e0fbca0955c5961a2c7c58c8aeb2b424f6aae1c4450d16193c02e95c3016a158cae380e301c20ce4ae255c989b6400ca894abf8cce1a4437786b1229a21043f395c9064a2afaae4d5350ace1284576466796362c5c5858af50b7a1a5ca9a8666ab8f0174ae180b50ac6193415695c5810639c2aa5cb1f163a2c642de954aab87033c068864ca97f17742ec844500ba094406782a7016a104c941865f0e0e177412880cf054a0a9c07180df04a600a466094beab132c7c58e82d7163152fe02e80b50826158c0198edd2b12565c8f594bf03d6135c0b890ab21ae53acad5d1150b262852a5fc24509b614540c490ab2b6631ac55a8ac9064252faacbc4852b3956260419577834216c2a89d57f13c553b65858567160152fe58f831523561ada9c5c0f7272511162ee8444a53f0b1c01c51f1887611d28e7c0a5115944fe155823ca26f478c04151198876438a886d10d13b613b45ee510d89ce137c4ef4fafa09a42f418990f09f43110c2d880df0c991bb65f38bf918122f642a4862110b51b9e37386ed0d2e0c945e148678c42301a002c06b00090fbe433880b2292152c2ca83ef10a12e665cc958917953be6adb95a11cdb3f9c64d95cd181511160598445256e0d442b094bf07ce10fc23f8b61834214e2222c31d1dba1a2c5b084451bd749e4627c31110011116222913716c20c7476e85610d160c44616c8011bd525ae2a5913a8a47074ca654445a26e2d8402e80b32b2e02ac34585d91f660c742b080ab0166111432b8d7508ea020c070843b12d5111618e827b0cbe11142914c25a21a44642188e6c888b1b3412a820300524e642b080ab1dba025c77a847d066a0c3c9c58445035e4a4a5a5c32b165d111625984c509923e8422290ab01ca44540df842916961b947d7809521d12d2e77c8f0902be4072291c52304a9281e17f8c4f05f5148e3668203273209142b080b31dea11f49c58523035e12e2404c4eb140d148e347830f066a136c26284c91732567461285232b861e9440495c922762d2a291cb6d185a148a89dc44b0b3942ae84f91052156446289bcb6100ba02cc18e8edd0d160e2401b81b7227209ec89b825524f20a9404151398cb232f436f513780ba02cc1c48037063a09ec12a80df015607aa871d41102b6135a4f1d4ed13c6544c62650d7a222442c84e90ed22063c1488b9049052e17ac0e1819096c30c745b0827b1dba1a2c6b9c659197a35ca5dacbb70c5a2ed25b0c05d01662d840718255006e46e41c44b9997962e645dd8bc90a9618848ef4b61a3722d82646c621171d31ae0ae818902e650547fc91151df210a4ae24c4f854a076c19c4c2d991a30b41e78c6a96c34e64136824500ba02ccacb80ab063a0d7476e868b0712468401b835304aa037c14282a5010649e423a865f0daa313c5b081a10a793cae3778fef06562cae596862d16553c3e5d88bc717722f0c5cb93d50a9618848f84bb1ab8e479a5b0d1eb0b1a2d84a6f8f0f253e0c245d891150dca10dc89b90e69e1f537cad58f2b0312438a5b0c15d1e1e2d8426d90030612435c82086e52099435e88a8429012207147d790a1220e3c2486b806b074e03bc7535115a22a1b948754b61a53e2d8418486e5086e439c8759137a196424c8e78efa9e1f44dc26d900306123c3c88c86351cd944de79594e903122d84871d09f220a42ae2f58f0e9e5744fc8719139226e42ac795913b0862473e2f59576989f02cc12291cf0a7a063c62755cd8c42100e22584029697450c5a555c9a2862cea627d4eb2b92313aad0c5490a963062627cc8d189e30b431095a0ab93572464d8c6118761884ae5c54923f5572635b95c790821e8c18d51cfa9d61634378929f239d55de0779576a39f1f64a758b59108255b48e78c9b1816318461d8c8f0803188420055c58dca3ebc04890409df34284784901d21ae43c40778ef89f5f1b9483990e721d6432c7d79092ab87210cab68aa0910b029448f891511f62214790c3251e4156f6072819903a614e2acbc31d2b2e1a2c153861104aa038422080371a1a020cade83888e3f2a8453b8a9b1506268409686930e3d25d64a5898709be25d2ae0c6ad09120b1c34355bf9452159c51555bd8ac21ccaad8c561090600e409a84b8a1ab435452451d78fb2475c5dc5593837a07848f5558fab1e2ee2a75d5b12b2653aaaddcfe72b71215e739858d03ba215a639c6ed26ea31cc2b38c86ab73302c1b08c60a3b71ab48ed55b79fce30eaadac0b327d92ec65b08bb0ab67054c17c54e9a53e14525abd4e916ad537ea6f8b871746) (q (ReplayFast.packedGroup 6 0x7040af8c73050e10ac85d43df9fa600e21adc31d1dba1a2c1ad92791002079c188435b9df217040ff85df0bfa1a2c7cf8097063a02cc055827104ea121c104802b06b641ec84086c707be1b7c343864f209d4206a6f94eb09b64cf421f84cf2822135c34792d9027a2d5c671c2cb19c64a5a7cfc68b03fe17f42e085df041209c413a8ef9036e00ac055831d012e3e7c363848b0dbe1a1c1ad864f07be413e356900f866a3a8415795bc9fc3066429c4f9f813e02cc8074ef98b8207fc2ef8275041200d401b80ab01660c742fe868b0d0a19fc33c82c924f2413c83d86df1aea193c8408ef909b6504426a858302a607aa77cc0b31dba3be45cc8f9f1fce563a7cfc51503123f9c5c38bc71fc22f0a77cc0b3013e3be2376c6ed1f3e56da77ccfe720123be285fc7b121570c941a04ef9ab2256dcadc8ef8a1034cf421f8f86a0f71b542ab91e52679413e342835aa01f1f647368ff920130c949ad4ff99cc2475a639c2cb0f1a45241928c729cdb5644adb95bb1cd93ebe5998b3509be2ce27c3d4e9282139c652c8a7509ba2a2a63cca591516112c5334c6b947e159c51e41ff8bfa07fa62cc6ab209a1a1a5a5c3251695300e99b8b3a96f74f148a34b27807e01f248ac515029e04cc0d0812684672f9c6048c0517f2152431193db181507fe0ff825700ba3b74345823301f2196405a8563081a32f473844a1a9d631142508663122a318423c8c7a922b1adc8ef88410c461f9c62f873d18f1199e190824916f508ce0ff8257209e07fc12b866704661c1c32f855d0d1606d46904263946a0c8452442338bba17640ff825706ba027c11992b706a210349c980d128264fc4593830904c6245413182452372300c4cf8a8b14b2299c31485298a9614a2601d1e710821e8c80b8a2116f30cac18a4b2784ae3fe248acb5908070cac1928a20846707fc119837f2715098e5468a5b14d218a4201423384660c2419a85dd03fe0d74131891516b22c9c19291e3165e2ee49fc8bc6964f310c85e85650dca565c5934b59a16641cc12c90ca922b24545be8c611796323c64d83210a924e3248ac25700ba0d7448a83890ac631645bc86b3108253ac62286f123be2d6412f8fe6922b2de4359884106e62bac53b8a8d0a92208a131c23306120cd42ee81ff04ae199c02e835d048a245412980370712158c0568c03146629d45458a4706561524acd831521961eac13186ca9807095c129803306123b749cc91cf048a24546218c0318b306849d34c43974e537a601c335164e18ac12880df01c647ac2c681eb21ae31ac8554b2796c62c9a48ad4eb21aa2a843d288432ad908ce119809700ba07fc12b837f2726032c2ec83752826020c7d7447188fe5672201c54b080508ce48a8233055248e2119c08300ba07fc12b8915226a025c039904d0bba1764333835d1dba08cc041868b0d5a1a1c23b848508e2537ca758ba71bce310ca7194e509ba3e1c8fa8c029887316462e8c4d29b6310a6f3c32529bd2e9e34891e71082474419290170596096438e447184ae330483d84a106220ba40ae8de71ffe11c49b991e288e31adc5d388410fce1fd42384fffa1b2420412c90be88e30a6423881c70122044418990c721924c247774de79ffe402412c900e8467025c02e807304ae44d482683890bb20d7434584db0a2a1ab488e8687007211dc26084850466128489e937318b231746268c430d2e16f43118de6a6e7538c9ce86231539478e1928ba2a27b0d7404b8ba70c560784a6c44718dca11c41928bb488e311c489e4ba78d6e21043f3914d0dde478c536873d064a2e9a8f1c567227b44f41928b9a894331142508c9b2a963182250c6b709422102622cc4526e512863f384a11046188c62f5135806e0dcc11e80cf2725245648a809700ba07fc2ec85dd04ae504c05a83730cce478c3459134aa5b077c26b513584ae23ec90a9134a3c71b348f1865ea827033c0668338922b0174a09952d06e655d247dc90f216a029447d8919122a246c2a4832523e955d604b86ad2aea0c44784904d05f555d6a7a86850991552e311939c940f1ab4a7a8311140d2b9e1a28a77151a2a0c1318ae6a717095c9c5507ba1a641ec12c90b8a97f0b8c26a54138a2a0624ad9529f84922a725d8d1e712863a8c4208bb517624744165825f1ea2152c51c51db8492326a8e5c6b71092202c54695a10b2a112c53451bb898213140fd5137864a1c72222d4f50a2907fe76e844500ba07fc07c80b5081a32f42b1868b1be944d68268207007244763568fd8a21f2b4426f8acc83ff11140ff904f881a4e2a7fcd3930196017404b8fafa09a3bd258dcfaf0ddd2c5e58b94df1ff253aa58bd04f217a2c6c5748ac715b22c5c192862d223a112c58550bd9d463caa827cb0d163e2bacad08b7923bd4136162929e9e1301cc06d95869a43193c89b86de83ff111433395c30cbe1b5c38381fe8dcf3f448dd8ef48ccf017469041ffab861114a5f85dd0bb23b7434585cb2a5a158c209928306e6197c36681ff1e12199cacb9003066a0c2437394df29d62afcad58ea28dcf0cd4373954aa03b0c948a646678342199a784c3112a2642e4782907b2216445c14980410c261df2373d11721da0c94373466786ba3b7433381af0a45199e9d385651e12132423b95890cce537c7fccea3157f2b6458584dd15e9) (ReplayFast.packedGroup 6 0x18b448c402980521a2c76e81e7036a37aa1f7caff0c5a2bf2159d1e710961ed410cc33f04b2405a0fcc2fb02f20c0a058c2a9047900a60fc82b3090a53ac26d85570d8e169c01481ff0bfa1df410c85df0cea170c05883ef0a6e45942c1957687df206c26740b18d06136c04b80b1007231cc62185e5029e544a10cc5fd00521df40fc84850aae1b1c345805b04324d7c0fd81b50dbe193c32c94f70d5a12142ab8097015a510c80742b383f2155c363802903fe1a2c15983ef088a10246fa805b04323b7446c848511f52c5e156864c91f7155c5b048d98d8e14bc29981fb03ea1ab426691bb066a0c2480d911121da440c8248f0521a6427421380ef0ad51116242844487df016ca7b435b8d7a0fba159c1ff0bfa00a43be81f90b4e025c2ef85c306b60aca3bec8fb11b111162ab86c70a7a10640d58d7485670acc340855716c2155c2b2881b0a7a0fbc0c784450d7b3c3c5d88249178d111675194b7253e29d4ae58a8a856719d43418681012e42d4159835b815a02c401c86810aae066c29c858306b617940a781ea86b71a0c3408515098e04cc09342b384a6155c5cc95c506b60f8c07180d101c210fc1618339047a14e40c782b30d6e21043d18539031e50642678515088a05e45ac866706350d6eae285570a6e14f42b2818f06b60ace5758c8f056656848fd435ba39608ca0cbc197039e049a159d1db163d07e65bb85630efa08242d3802903fe17f43458b2d03f20acc1e684190d7a0c7c7308ac7175e2ee45e394db17850aceac5835a83f32cb402d821903ea07e4019935f015a158c76e82b30cae102435e8335162e327c26d95c92006374264fcedd03a206d40f586df1002062464f4dd19886278a159c56308324f9c8c380e301c2108c22082c3067247ac15981ea856b1a6494b42b382ba53d41848bc520960c94a769115219643948208efb21ce0ad415981c500ce0ebc7534b2d84122cb235ec0830d7934861908b7c96ef1df402d802929ed2d8ea758d208efb00a42fe8b630efa35cc2b18b769ae7537c3ec91d70d2231ac1f791df184b18a451c477d836e1df45bbc68b03fe177c33d80b10b86169c04b8b771aea11740d581b9184a19d43408fd31ae5309634186810b1a35cc0ee812696ef19d43408419204e461c7e9918e8efb07fc2ef81b70cf61a2c6fa85cb03fe17f401485a70bbe170c5b181b70d0619ec340868b16ee1af433a86810cbe1b5c3be833528262c5c0e8959503d52c5e0ef8dd10b191df612986750d061a040d781a10efa136c485823d099e159429184d529ea05c458b832516b11df60d781a129f200ec00d83e704a63b747368ef901c6569c11e94f506123094adf83270efa43c277cc3e704a63be47c3823e9df30abc8bf81e1062214547914e6d84a615941f7832516b222e47ff4b778fb22dda3bed0e921662d64839861305261df25bbc62b227e39b407180e108860ce45bb4e6d8c56193406f82ad0b1a2dde80e94b710a245245bb844528212d8e0ff85df0b86169c014868b0cf61a0c33a94eb1a42158c85a8097016200e43408b630832461c7e94b63a16a025ca758d21016200e42b18d7508ba06ac0dc812702aa2d8a690cc4515d63d3c5504bc5a3ce2eae42587b521552cb6a758b2ba78a1adc55045a7805207fc2d346198aae479c85e88410aca1e8cace8539079a063c30c9315165518668f38841103e4f1ca7f8b2d0c322a8a487cbc915922f2c5e2862327b50f7e3118fe486b72b1cad68bc7287a2f0a014c1ff0bfa3b743458257063a02cc1ad80290aba49e433d86c70bbe0f9c13882751a422eac0418a4f14fe329c19a9269050e184c169896116be07cc41c92c5049500a61ef85c30cea1a0c340835b015e02cc04b802909b6537c639890f0afe3e7ca428038921f53ac26d85c30cea1a0448582550bb61a4418e827b056244da485c0df01c64aaa014c3df0b860d6c05780b3012e00a42bf8039216a246c48780a5123e242c8d886210a923d42014c3df0bb600a26b9d18f29a600e2014c0b306b60f7c1f385c30cea1a0418e8edd0d1600a46b9827a805302bc04b82550052037c071803916c716347e9457f8aae2d8a1efc1ff0bbe0854104835b015e0f7ca75857f1cc231ce04b891f13c600e40a781a102663efa2bfc4db1dba025c16587971096479c48f89e3007241340a78133061206321efc1ff0bbe09c413a821506b602bc05580b3063a17f404b868b18e60f7c36385570dbe193c2bf4b63891a066c7cf8915903614f22bfc5570d8e082424286871f3e1ab42bf84c50612403cacf83e32216445c309891a87bf09d413880af015602cc18e87d907ce082404b8e6d1ff20f7c24480391236029448f937b12150f7e04b81b71a420f7c48f8039122a3f4488e91f127fd245619a8309064a245487643df836e3b7404b8ea30aca2d8c339905b07bd2d8e3438d750d5a0cd41848b63222a1b9477d90b321d2521c3098a569cdb1f6404f8e6c98e707fc2ef827104ea0854104835b015e02ac05985fd1df231ca7cfc5572b3a14e41f1819b231d1bb6ac886ed1fce318277cc5570cfe025c77c857f0b060f8c2d8819b00723f9c48f4ef98cf21a14acb8fd3241131ce04f87d91cda3fe433c86851dba025c7f3891f0072413408f8fd3066a0c24192901123e23bec85990cb21d6046409190411f8a))) (q (ReplayFast.packedGroup 6 0x39f23ebca7514ce153441343ef94fe37443e5421984320fbc3eb8bb487df1a44358884123a2243c15983ee921f1a44358884b0f6a42ac55d8ab706c22ae210cc219143a1f5e611890e8433066438392c31cfa1a44358884b0f6a21048e882190d221ac442587b510821f9c85587d69d4b11a48b94ea397462e1c1b08b96976b2bd4574836115b11f5e55d873d157908661f7832504320b2a35ec259067d0fbe5da8a3b0a9a28e20ccc5fd07de42d40cc8de700523a8c3eb841f08420274930843908da44ac23f84bd223604d435e4ea387de06641bf87d79542287c5348a8d0c52152c7a743ef8bfa06646f3802907de0dfc20f8421013a498421c846d225611fc25e911b026a473c35ec68b0072170c2ef8a490cb6194464f900e87df0fbc6154619a4c20f9a1f7c7d70332379c8e3883f22920fbc9dd847f097a04a409a81390c321af4238856512f51af68e792610072170c2ef82091e1518667518de70fae06641f7847f097a04e409a93bb0d8e473c35e9261103600e430c85c30dcd1af623f84710a7a15940c786bc9d47379c3eb819907de11fc25e8139026a4eec8e78b1b0aca11c493080390b86177c1048fe68faf1f5c615ca1d148e2a2c413854b14cd2ec6a4788268faf06646f387d707de11fc238853d0aca063c7518bb114150fbe6158b5907dd31ae1658c4d84b20c525acd1c710824744159c32505660b2a1f7cb1b064a47e41f78567298a2d62615d47714162ed66128f508faf471c42587b506ba0f348558841141628fc3eb8a39146e152ca134b49848a0c52597c6a91fb12c0e0e8941303d506660cc8aa103322874545890f156b152453a490f948e209e54e832527191df63be8c4d0a96305a3bec5490a9a30aa333d5ad2b322cba250d0af1eda41821add0e521f61b9487e4233813a209a0cccde700521a2c2fe86b71082212c8e887e70f6a08cc1ad84a10d8e066420e8d7503464e9a0ccc5fd0d6e21048e887e710961ed4119835b0942212440587a30efa243c6f38029156a06642b286670842111c54685951547152453b4667a4c202742ee840515460cd418486671e4529263638ffe83331adc42091d106b617f40148de70f46212440587e710961ed411984a1156a29241ed877d121e2d24210865108da066458147f78fee42c47bc825d20e12d2652485dd1605199e524866721a92c0e242922d1f0e063c19a83090636199c7914ab595ee2c345649589059a125409689b7156a15942cb4ab5a45a506c0c78ab50de30c8418b44a19bce00a4378841f06ba128458146f19bce00a4930912b06ba1bc2551c6c70d1610847cb85d91ffd066664f93f7090a48b47c38199066a3a8415780e48fef1fdc12c82611ee11fde7b2825b20cd1bbe192831686b72f1411986b71092202c2fe8de700520d6c3fb841d088e565c2b286ee8fef17f41e68aa30aca1fda551c3df16351fde0148de704660d6c35b8841090a48b40c78f870f461fda1efca4507be290a3fbc7f7148a28fc51d93f914411fde98a8aa286b717f41ad83cd083a111c35b8849101631ac377c6ef176a16542a48a3a8b4f29fc0418b4912bd0d6e51f8a3b0fee28f2119c5fd0b4e08cc82482330b4e41042fe82331bce169c9d3818f203a0d6a119c5a70d6e17f49308f9f2b8a08cc424880b151a3a945344f9f90363e7c7dbcbab0d6d2b9e9a981bc8de31bc41658ae716072bdc39e8b029e5708241654ea5ab4244ea161c0c901aa0b0a736c68b0cb6196436f86c727e24cf41b9842097330beca7a8310921f243c15893570d6d243e2fe8b9917762e942a4890e97333edc5cc80291cda196c7524e6d9f6e42b45cc8fe51bea39b47538de7005202749308103277207ac363868b0cb619642108f970dbe17740d18f2b1ff214e4a2f80389e571594795904d29e93ede7db8b99973237d47e185fd0b4e4104824d5c50466565c2b291caa0833a8c80ec5652b2d3ffe8268fd29ff3066cac24fe5853609427e9c48528453ede6fa8de7005237ac32d841c973337d47538de70b4e1b1c7e18b990a7716c429d4b998bfa2e647db85a69f8749841f14df581c637d27dbc18f06b615947cfcf9f090a3e1a7cfc4850c31169e3ec85a69bcf15842ae8f9f29d6537c2b18541181a379a63bc24906293036a758c771819379e6f394b71a213e7e2ae85630ac2155c2a085a78bfa169a6b9c0572b492d8e06695108b4f2d8c6b983250b4d3c8e8658f7b04c241ca77cd0b5215a247c052914d064e23b2753c0df247939b6a0993109beb03441614deba4c24f9a6e8d21524ce096c5274db1809236c264fc1f704a5326e7c2911121f23edc1fd8bd6990f075408e815a98f711d432f4c7383ae47aa634c2491f612d860199178904f0d4401c45a78b4e53cc7a88c8b104e2c2a2d3cc7316c2169a413d4e11856321c6348249104d31de26f94fb1f292dae6308b6b191d31ce7f785672969310e010803724952d865b0938d18ed2dde6268c2b06c22fda5b5cc9b181630ec2008c7a904f0f3c4134b61a96e169c2b392c70d2e4e3464b4b01854a09522d3cae916022bd4a7685a696b353cc7a84b49a42a3f0a125c61304952cb601b80330d8e47ac91880e112334fc404141ff86ae0f82014c1ff0052158423e81af097923eea6e84e91f5d23668eb87d9291a0c9c5b585671691169e8de8ad8888b) (q (ReplayFast.packedGroup 6 0xc741bf856104310d6e2fe81a903320c74014868b088a1b9c10b866706b649e40f3808910010d6e0148199063a06a422286670dce085410b82090ac21a2c3be835b1e12120c25e84b7026e508440086df0cb2195c327827f048a4e643bf81d11a191dfea1084db02520be42638b2b0efe3c2c3d646678ac20c4409b8189097d0d6e1ad819900520c7422286e7042a0c240d4877d042e08242b0868b090612f425b8129026a04dca1084db00720b2440085c10dbe1a1c32c84c504fe0914333819f24591eb6acd8b868ccf0cd4184866710121eb4601480996fa2f2c190935a8f5b55b45bd884116da3e3c5dd46679e16566c333477f8efe444ca438f068eff4454a0494870dca3bea222c199063a06a4014856106ea11123bec561299a04dca6744458d1617747bb82830dbe454c36383e719790d6e22290b4835317f40d44203a4ae020a0d4c199063a00a40d483110406158c3be82170112200418e856306b51df634582830582022c616420383520c440cc831d00521a2c101891b042e0854044880124f21b7c32c827f04aa1c7e0678fb28ddb06f41efc1cd23d5080e0d4831103320c7412b80290daa155c2ae86ed042e085404487ad04d24e5438f82b10a2a194c10194df29d60f7c4f1471fab4e4cf2376c31d1109080e85c910b213a3e147829117051e07cc309877e835300a40cc81a9040608542b1831d0d161bb413f8255019e0cdc38f844f084235d4363880126a64294ac9471f833200a40d485dd04051bb6014819903522bac101435b8bba08620d4c02903320c7446c81e70e3e0a0c10b820904fe07dc9cc809b048a06a412a87ad019e037c07182a5054e195c2ed85dd066e1df41ad94eb0dda3ec40c795a286b70d6cad9941b15ce15940c792e91e1d0d6e242891f06120d6c2b288091936568c4b4819b29852026a6f953316ad0d6e916835b031e4ba4751477d8efa4e645b5858d101256cc5038ae712170b1c8f54809866a202246cc02903320c7438f828304fe07dc36a855d0f59202618488d906b62a04877856716ed1c7e0cc831d00522024485871f0dcd242e0d4890b04120ac42a085570aba2dac8eb83251b3920262ee819900520c742ec8c4305851f5e6908bca8407158c18e868b05061b9c1608383010e0b0c01986590dbe1b1c40093532b2506a63eb856303320c74014868b040608540d48b1b04fe091412a80cf066e2e9c2108d75101241725d3c7d70bba080a58dc7d704062bae2b1871f833200a457541a98ac614040d442038ac6066418e80290d160a0414186e727320b0415f8383010e0b0c1018c2d06121c7c57347d7833200a418e87d71236082457581e7063a09fc12288091fcd2bae18e868b1962196489c86df1cda200421f932892371b9c140809b05061a2c2ec865918864d1c36f47d7921615743eb490b83320c7401488858586209e2e18c429013537c80b94ea888b029477c844512351f5e1048e6129d63f9a3d6c27f04aa033c07182a718f51c7e85194f48dcf0a0414185df057e170c12a45198d5a54221efd35723cd0b0e1408283057e09520ccc5fd03310ace1928ff1059506a6383927908d21b1cac085b2833306a4383819909b6379c01483df05862a8434581a91bce1b9c15982c383521c1c0cc84db1bce00a416183df88d216cc2b9958085870664161868b0352379c26d851903624a4a161c2c303521c1c9618e7d03ce1c7a161c1a90e0e066426d8de700520b0c234917d0b6649942b98dea858706a40cc84db1bce1a2c161851907be06c495343df978a0f7a132c24904c9146693c88270cfa4b421efc3df0a310b0e0d48de705861a2c373c6c724f2068c30cc57324590b0e0d4819905862e9c0f3957e858755f428c8c251f2a15142a38b8a8353066426d8de703521864a75837f058612fc6478c0b026e202230cc1a90332136c6f380290c320dfc20f916f084118666f38199035239c426d861906fe38fa0d4c199035253ac55082c3a9762a320d4c19909b6379c0d482c3259e537c30c87d7157d0b0e61581a90332136c6f3861908fe4a9c09b82c3033e14f2161c38506ea11fc9dd86c71036176416185388c332f14a6f42c392d24d1426886e7190d06a60cc84db1bce06a471f87ac8353066457586190f5a1b4436b81991bce06a42ec819909b6379c23e91b9252604d41c283750332136c6f385dd110a2c6c1618baf0cbe184432680d512160aacad88679040d2ebe5b184750b6203245d742c39d4e0b0c2d88baf89ae1b9c0ad4b1b81c237d458d865f1f42438a58dc0e1223106a626d81a925252bae0cc8de700521eb457584db037a535c25695a71d6616340ee919095d70e141ba809909b6473cad8803323d60754487c1d909ad209e33e84b91ae64d4c40047ada9be1f646068bb1143908663458fba833317f434581990e0e00a410c846922e645f41b99265203e4fc493c857303464de210cc19904322bac38392c3154239f453487ad0a8e2a0a3d6d3db15350acea5b82b3143908660cc870725860864a5b8a1d1cfa0ace159832514ce2a6454e8a81079e4862159cbc717862e5c5d782490c5a0f3c2a387ac8433066438392c30432209c73e91c71082474415983df87be28e451e83cf1489209e8e3884b0f6a2c6c2b28471215614665618abd158a2ae431085188433066438382192586) (ReplayFast.packedGroup 6 0x3862791c68d14d9224e1fe816509231a241888cba88f705940b0847b0d120c446a48e69197511ee344868d03d2127453a41e98d120c4470b8cbb03d221ca1fec3fd0d12267a1fec3fd0d1a264a1fec4e3131e224c23d849107fa180c4fc447b89b642f4854847b1342136c85e90a908be0a1424e8c4909c6124444983fd0d22159434485a506224d244a18e1f1c32109c791839a912742f426d868b0d1a224c4f684df13ee11ec5008c490aca3fbc19289d2989319a433784ce97e32fc448f4b1b8c4e421a22fcc4903d2117a23dc6d91c2233a472b82ad18922c6a00cc34d08f600621fec69307f943e691185ce88bf1b64369845f01c943c692687b8a1df10341c74f0d887e103478650e981da247c1f89176a1c71b6c36c81bd0a66564a86cce1b1e1b1b6434586db0d1a0d44a28838f0a663c3286bc1c7113143562db93aaa1a703c45bd50bb806242ea6f1c61f2315325e3448de31b7e39247228e550c2617ac64b50c995ce33a2575c69515d5431e2c48e3a989319a433781d3039e134a22fc57708bd27be62484ed13dd27e626f84e713f142f609486d90db65332854c6690cde42a285dc6d90d161a3400e809d083a0e3a47fc04d11fd42e6124831aa16b0c848a1833f048a48ea859c68d063a46ca858c3570a5e4f9a857c129059a136c89750ad8c564fea843c2111df14206ac69126a0f74a949284ed59daa0eac8434d8b8042362a80ed01d252541c62af837f096d1b9e3738038940f110c50350678d4a162c37c5061890a07fa35fc6bf062141760fa8ffaa09f11f4264504b8dba09fa736c5611cd903d602880f4a09324641a880828d6b137c35a4d258a8a11e42dc836710e20f3c6925041a546156427a901d80c212da3c4c789057108be14a822e9d8b10d47625017854e09525bec3a3069207cc21a8b7c923b184c48e500f808201f27ffc241047a0bac1004ffd80620e2a7fcc205049d3fc628b8fe5887e51427ecc1fd0e813f562f986869f773eec3954fcf852a20327ddc7f109e13ece01e807c9f5b10e4a5e4f9f803e3e7a7d4c06300720dd41104fa1812602447aa4f8d885610d47c64f9f806a0e2a7cbc037006a52527c7c7bf0e7139960808e649cd303f47344f8583ba45827bcc1fd054608ea7bbc1cf29953dc6029813a9edb03f40f5484d8022005c4264f6991c24e542ef4f6586a2206a791d4290c710b76034806b05b93c6e2a885750a713c3e15582409e17154c71a4ef9a5b219842e84ead81de44b403f4ea3884a114a110c06304410d6634085390a7a0d6440d4e7d8d8e54124d6c43f07c126ae73e89ad09be26aa749caf5161613844da4e7d89da139c5774e6d890612da730c48909a938fe8c384ce9c13018c1194de78b02565a671c69919c537461448e929a3b324c64dc625186d310603393d29837072444c497d886651724bac42728b91d5e080806f03be1d5a491c09b0546039248fc42d069e0e52489c3b107ea38223a4c03f0e91241e0e4814a91ff0d241d1849d06d123de2a98d1c91df427416a90ec91db0c7c60d48eb81de01fa440c5df11251f562a5862523bd0d162a4923680cb1a7c45e8065068a13b426f88810d4a1f52440c8ff237222023eac8bd00ca0d1427684df09b61ab49a285650faa310447891b910f91f564ba91b9113d13168db82cc868b0d1435289870faa159435688f7045335b4a3c90aa80cb01941a2822901b603643ea84c50d5a1a9447b898706760c9c18490ec8fab1ab435486a5268a247c4be84f719350d1634f890680cb01941a2947f11010d1603288eb0aca01c475690ac80cb23ac45e80a500ca51fc3ea856500e20d1475689128fab22342b387d480cb155c47588bd014a01942a4854b12461ab447788f10f3e23b2491c8eb117a01942a480a50aca429c3529345124613dc4a5434580e21a94756892280cb1a3c45e86b110961ed41a2884910161674079806506820a2c0e584290cee159442087a3244e14dc05280dd00560adc1f583e29213152c41148eb8d5a1a946e888eb0dd624226e8c6ad0d4a1a3c9078321064a23e26cec43503de2df26b9c561026e518a690d1d31125244e2b389129937251c013801b123e141444d813b025a23dc4c380db01b201cc19e82cd06561e347d48fd5229217ac9ba4c7b8d4a01c4621c4850b021362432d02d10ca0b62616c07300e230ae341867505fd30368e887e3104615048e44c038306177a5e5d361203d2f1e2138f1a889f02cc22746158c3e18525e1c5612a5d2eee30f952a976b1b14a604bb18c3e5072023c0eb008d2dae37e8b6a8c33154430c4baf8aa64b3a496c35712591d76034875c974f17ac9be92a9045d2df62f5885502252dee1d7804300f92dde04894ae96db151c3fe4b6b8d3a1bd41568f6896af014c04246a38d46192c37b45138a261b0a595c06107112c6e082930c95d7482c3594ae78c8a484a2bdc57b1c75281e150936c9237452c85548fb8a0a063246ccffd17c613a462548919f9e3c140af901a910b015c0444809812e027420f47ad82ae13523bfc15705fd1b9e826911c8ccf1a1494d40f581ea02d232bc5450a9a24aa222c545279d0f4606a8fac86b70d6c27484ed110d0d6e44884ef122d086635684d4835321041e894fa833323ec5ab402983320c7401481a90ac20d6c1bf84210cce11b437383371002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c37a8da7032e48e46ca419780ce1a240e5880d0e4a065a489c2750562116245ac275056203c422c4785873e44ec6a88e4a829b053441b456f86a243ba0a6c68902990bf61f68ea2832f01f40a6c15d2089051e021891282671a2c34680210add030e34480c3028e04cc18841478186051c0a680e9035e33da0a6c027005a053490d80c3028e1a2c7548d9300820b0412b8035003e04cc211868b0d1a06bc0f58cf70b1e118c0508e1f0e721f8422b839f075e0e3470b414d828e1a2c7548d930082030c08a8d49004e00b401986690ce20afc12b80e11dd206bc17e8e1319ee08ec07480a11b6e1cd416a92f31ac5030e013802d0ce219bc16082bf0186065c07240c38f0a22d40a38689029a0c443458ea91b26463c32d8e1f01e2042401a801f00661a3415f80c28f0b04740e78027005a1a240a683111ae2463c71186d90cd21b6c16082bf0f0a07aa45ac1470d1205341889151231e388c013802d0db219a436d82c1057e057c6a4811d0e22073c6b895a70f0b168c23581bd04da37743b8c33906bf0c4c709414f839e4b920a6c14d0ce219bc0cb414d829e04243458ea9028e053415f8027005a486c3b88e310846057401a801f0d1a0d7c6d18d191a7a00fc3c2839f00fa1c9439792750fc221bc2298da707d610fc1c78d9f07da36623c2c4230d1619a4346866f071a36641d78b7b0e5e1f8422983ed0f0a367a1afc1090d16051c0a682bf004e00b490d87711c6205748c78035003e00cc346919101870d7c1c684230d161a2415886530c1a22d40618725201e2dec6a8c3a91c89030e344868b0c1a108c93a87cf1aa217843368669284a0b4c0a180c30392071c31e885f1ac20ea46fd4d618d1229626a8c5e11caa437473348b58bc23c321afc1470082108c0848035003e00cc345868d057e0ac412b839f00fa1c94393872f24ea49743f0845307d60e3c3298603047a0d7c6b08d511a7e17ac786435f86be36fc43783ed1ba610fc6e3435f8ed20104033868d03de084c7418e4506ce0d7c45a870c9d0721bc0898e551d060fb421f8e74a323051c0208109029a0afc013802d24361dc4718815d006a007c0198d5923221c9493a91ab1cb621bc73d843f0c0639ac11e8095069e1c246e551ab88461a2c344868d071a392c30685e121ba396a8c8c147006a007c345868d201e0e7c1c68e4b1c7b0e9472d4e3181e2062470f4771804e00b4334866f0ee2053c26c414d82ba463c0a380750d163aa40848da500823cb4169814d031a35746e7814323261cac718807d01e2196c73c4e31828e00d400f868b0d1a0e7c1c6865b1c9a0ebc73c4dcf85a6030c05d81c71c6238f41728dce9e5b1a24796518f8cd219bc26d81e922a2053c26a51518d120c446934e0181e238021fec1e91a4d051e00f82c122a2051c04383c9029e0ff28b9cdcf03d2346a8b2c1e91a61051e0a3865b199d051e160801f22a245840a6803500661a2c33486710d1a0afc0a3838d0c060ef411e8cd305fe05f48b94147a2ca0b0415f8cc3003e45448b0814d006619a4338865319b610ac0a38603047a0bfc8c5c18902fa45e6669917383d232820a3c01f22a245840a68ca505a60574084868b0d1218342f08cc706920e5c3e39193028d459600f80350d161a341cf838d19860e8466351618d120c2465d5151a4b612428a6d33f08a5452e34586db0d1a0a0489e93e0a28f4e649ca8280a27b00dc01193aea2771b64345868d070e018c20e8351071944e61499306a26f48d43ae9135802a0e52897c325137144b6556821116c91fa623c87e90a4914ee2c6853b01c944760808b56a23312741d189daa22f50dc520511581fe022a296c40b0a5a3f92110c38d006e0882885c021006e0e326f0c01d005e087c49e44a38a92128a4a8d1452356450a497c55f06fe2022495c951125e150c49549518a8e152c4a8493d812e026c6e249278a12378232bc657127a151c4934fc586f63b0a29dc6c701ae034c04e80990a753b362ae90e29d1b057c7e24e8b8e6a4ab448f4e899d163b3474482591d193b3612d825d1d993b9e2f0839c9d9712cc1c64e8b9d163b2c1308ee68307157c1bf8183250543f6a0f8bb09a6b51a45d847838d8a1e0a633d49f1a6a319a87dc5811a7543669a7882c80f7436403d45d3a2a2174a871c4fd1cad43660859229028d3c367868d511a9e03c486e50bd8c4a3be2843c0f101de381a0f4c1e91f77136c1fe4f238216051a786cd590cb6351222ccda30cb636420f4c1e902e205bc65d803f1f76057409490bd21b23c8c70f80f1210e385c78684589e4707a40b8816f1976436485e90e3210e03bc791508783d205c40b78cbb007e05743a4807d002a0434393872b1ae21eec3f881a106d20db42798cf70c4a421c41b50e38d1a385c1dc8a4ca1b332ec1d58e18a17b07a40b8816f197600fc7dd815d02521a2424e90bd08b2138c54544599c2e438c70f80f100fa1cbc3f084570846115c22c8429084a0fac86c8e26a1c7385c1dc8a50a17b05c470b868909ba137c7868e1f07722962786c14f02e205bc65d815d01e2164c03e8e270e4a493470c891f1c363c348714fbb83ce07a2791c65b1bed36860318da10719224ea498a8488f73eec03e43fd8cd219bc26a41e987fa11ec27384ed02ca224c79180fd0116334434481e9062233dc1e38e1f1162) (q (ReplayFast.packedGroup 6 0x78631588391e620af479d8da503c10af66d291531e8210d44b88f4928ba1f2490e80fd057a022c92d8f350042333414e8603047933366708cdf1e6e0a5c2f581ef04620b5479f881b853e07444b341e181fa496c07e88731e8210d4011897101163d241cf83c728ba3d1c95680f30fbe114c22b83eb03c2164c40d8f4a907303f40b788391c823d1a41ccf4d01fa05bc0e78ce119be36ac79d8ccd003a20e40718966907301bc9dc8e811e6e20e479c4dab9e9a10d407e816f10e63d041a48d63072a4ab43ef81cf01e6115c2c781ea9b4f03c403f4da5830a3cf26b2d17b1e79358e1d483a707423a1c7a48cad1e8120a612c82b88f0f34ac79b81f501e620a49568803086a01b419485e127324e0479c82a9270a3cfc0e38f31047e1e061748f3c86530ea421a839a8577184c143809325de09643c0877b10561e1c9ae913906520aea6b0ceb71e693576149943e86af0a6c9ac8f370d0219dc1ab80e1088210fc7a68f430bf63d2c71d85eb06723cfc3728a9a86af0d5c24293e69ab710fc8584d5185ca3cf26a4c0931fe934ae68d8e870e363cf268fc5eb086a4ab49798397002e044a68dc0f3052e345e1d48ec49a2710147d64d0f880a3d02685c1bf1a163cfc0e181c71e663cc429992109a1706fc6a648f3884e23cc41487cf255a1f6c1cb9545068e0fac40d48f3851a03cc213863d0dc2342c1cb92ad0fbe115c2c789691e66070c0e08f3f1e620aa417988f29a1706fc1a391870a663ccc0e181c11e7e3cc415493e490ab215479e4ceb9e7a05d60ba81791d0e0eac7a44855837e1d540b8811d1e66070c79f92ff266120e6675839f22a63d041e38f431f1a17ac1a48855107133ae07f8ceb011520e641c82d30c5d33ae0ba8f3c99ab17ac1a4843507392dee93e83168beb0c7412645f18bea17c25a5c6ff01ca2b9c1f48e3a93d727ac78a83a9224d27ae1d083a51e4d278e4f1910d29e213bc27489ea935726bc4d4c62913d122e631289a8916b139c2768c468fbb0c9453b47d78f0a0c844eb4785a25e27223b8cb4b0fad160e2c1835e8adf10a4700449193563a4a22cc56308410ff6826929a86bf155c7f042ff8dfe419a134c563083107860f08fe907ea3d1a0f0c3fb07da3d120bec17d20be0a2c831417d850e0a4483540c381e2515c17e402b8056030c248918b005632ec061c6890186061418840c3818625c471140c387fa030c346817b1ee105361fe8e22828717ec306413383d2388a015c14d0d120c440b8817d06120b4c0ae813304da00ac68f8d130342345c66a87590626487469582e50ec2346a015c14d0d120c440b8818906120b4c0ae813304da00ac020806703d237b46ae809303e2042c6e781430ea61c341a3868b0d1a02bc059838f1c9a0d2472f414d826609b401582c1057e06bc0f091511bba09a46a4814d03d606840e8835f1ae1053632d858f02be010470f80f1029a388c70084271c3109a66ee809700e21c440e795a7034243243b88d7083c3057409981af04da025c16082bf1bba349c0d081e11ae207a4711817306be35246b88ddd0cd219c4199833905a60bfc3708cd500e64ee43ac8ae7084638ec4018e2b087e44e470d414d8b1e168c713842904d21c943ed8fdf029909a671381c924ea22620a6c68b0d1a403c5bd839f070e385a099c13319ee15bc0c4814d19be07a4684414d8d124d4a099c1331aa2053407881330056010412b815d0ade02846ad8734829b1a240a6815d0622196c70f414d8266095c0a6414f886e20320a6c837116904ce344865b0266396c1d58e791172387a099c3b307521a2472f88b91c3100ae0158133029a111c0a783af0f09053e0a680f1005604cc134913d0d164ea415f814f0ade057422c87dd19f62dec39787e108a6108c21484271a163a5c9b647dd805604cc134913d029a053c2b7845902ba03c43458063043e07d467586531a1e10ac2298cfd0fbe17ac956872928ca20ba22cc68b0d1a0fac22c873980c60e3a22cc15d01e233ec5bd87250ca64934687842b1b9233f20a7c14d005604cc134913d0d164ea406182c1057e095c6b0814f07f6116434487dc829f03c4344868d274a20b40ae873906224c5c0a74d6181e21a2c344868d00c60e3c1f593a5105a057439c831120fa053e8a887e102be114c6a484230e210536015813304d244f4061868b0d1a095c0a7814d2296018c1cf838f07d6119c682891381d24e920a6c9130299354612b8836922704cc015865b1c7a1e120a6c02b116a030c099814f04ae03a40a693a4829f1a24346815d06224c5c8a88e1f02ca057c711814f1a910536015814d116b196c682456f8d120c4467b414d87d600ac0998269227a1a2412b814d0ade0fd441b815d0fbb0c4470b456f88b21a241888e1a829b1a248ee883702ba0c4470f41338056095c6738133029911660ae8836832f1a248224133856211641d48d9a8057194c48982751b360ea421388b504da363415f8dab005603746cf8613069e04cc1f587dd08a504ce345868d070e04cc1de8603034206bc6d2823d1aca34640b28d89007e043403e8e910e4d037602e868b0d1a15ba015c27504da36346d582931226366c1d48427088e22d40498097057e366402183491aa2367c0cb802b01ba22941f14197832e10fc9b64d5187da0bf430987dd8fba4e6c1e941978cd2) (ReplayFast.packedGroup 6 0x3cfc16981210aab20ac199442f82423d0c013802d105610bc79d8fe91a9110be211842721dd04860908417823a3cdc0898f3103823d0c3a085eb086a105c2178f3b1fd2155416a87ff1e7d10be20b8f43023a3cdc2f581131e620a6c7498f38882f3d0c08e8f370bd6044c798882b085e105c19e88cd85aa200e1998f3e882f044c798811d1e6e155416a8f3f1e8610d40e08741012201a49908803085e17ac41584168aab36ac7a1442f9e8610d408e8f370bd6044c79881c101221d0408482d325020cf67a181131e620424013802d1056039c7ec80e51e8e10ec21c8f4b085e3d1208ec0330aaa04747f488cd1e7504760c78555023a00cc19e8d48823b3d0c0898033086a3d34155811d0485155601985550552354411d45558aaa3cfc2fb8d1f1e863d346d5c4351a93044c7988091038204243a092809a3f0b4c7bc8f1492ff0d3c1ce47ff853e0a9479d8f391fd23522083c1131e62009c016882b1b9a041c79f93b905aa3cda3bac15d25c917c62f8807e8e1723ac2f8c007045515c69178e5c872f1d04084803325020cf6169823e823b0b1c7df4113823a3ccc19e811302433d3415682a71e2a3cfa089c11d1e660cf40898f3b053e3cfc14d8f148227044c79b8f3d023e048401982e91faa08fa089cfe9072e3d2c21b857100d6047479980910e824acc9569321243a3d0c2f5946d02250e5e7938fe91fbe15c4035811d1e6602443a092b31e860e5c68f4571867a033c08e8f330e82009c01680bb038a070c7a58f3f1b8207841548f4d1d0e3cdc7a18ec5072f0eac6d5433d9e860cf47a6802d004e20ac1cb80e51f5a3cdc3a080e703c24c7c1f1cd631d8a3a1a19ec035023a047c0908397005a009c41580e519c2337c7d68f370be24434073906b1e7e01ac79980910e820cf43798f4b038a1c2c3ff857107c63d1219ec82b067a0b9c79e4571838a148458b86e10ae10e5e7a187751e8e3eb479b85551bf63ce4211806b023a3ccc0488741072e3d3422184411e963d140e28d6312fd0e5e0f98423023a3ccc3a0801f022617ac3bb8d4926c607141cb8f4b069e359621f8f448eeb15546fd8f39084603448358f3f1f5a3cdc08e8f330e8200b43ba843b1e863d347a585eb038a35222aacfd91e8e07847138e86872f108c0688397105e0e7c1d38e871aca02121f1d3e707c6155429c510da21a3d2c2198f42a21b338466f8f43084e3d1c886842d1e8944362369439099a1a1a877d31f01c94376013802d1056039c7ec80e5087a3d1a858c2551e7141ae08e8f330066095478a4fad8f023eb27eaccdf19c21aa47ea4fad806608ea3a0d06b050a00cc11d906b0e823d3414c8fac8e8341ac14280330e8141ae79b8285051e3ce46fdc03304a915be2c9856e9bab3cfc0e58f4b02063cfc0e38f3103863ccc08e882b02e207ac2b991ea85e705cc9724193875210d40c981cb03923cfc798829f05e617846ea42f3853e0ea421a82f31bab3f644158ce119be259c0b98f490b2637ea179c5eb1e6e0bcc755419387523f6421a806d0526024c4068725032637542f58f37272a3cd4020807e9bab024c149843500da3f646ea419380da3f643a293630325418e1d092ae84974e6411e8f3903da08be149824a82930b540a4822ea0bf487472e4fd981e23f7a415cf4310563f62822c3a11b9137ee9eb839a905737ec7a3842710563cdc0f081cd03a23a1c7998f3f01e215aa6fdcfdf1bf6403e3288f4c9c4f03bc7134ff5840a09527f4c0ef1fbd3f8607793889fbf0784743482b839e07844154fad9aa23cfa415cfad1e9a3cc44158e869f5b3eb40fe8f39039a074479983131e7d3f660e78f309f5b037c3a04f8d83b654b26fdcf27039e07340e88f311e663cfc4158f371bf615aa793c4351e8520ae034882b1bf703bc0788dfb1e7520ae0e88f3f0532074c7a586e5086e07347998091037e1d14415863d0bc24e6478ac3131e713c360088f39073a17849cc4ea39ef2024c79c4d5385a608ea15ec1031e75064e2f0819283c33d0c0f08f4d1d4607847a689711e920af4213871b8ca23d1a15ec0fd22823d0415e8f371b4a517438d87c91e624874317816f05a6354c79a81ef04553a8e3298f3a9d2f071c03482d50ee64acc94092f3002608c23b9c00d001e1dca414c0f3050a0aa41528f371e7234ac79a8fdd233620a2749c285053a0a7c79b8f3f03e60b54118922f109d3a4613e825914193a0e79882f31e7d399e14388289c83109c7a14e3d82b63cc2718c1c9038a3cc47999167111f223c7434e278cb63cea6fdc65b1e8d37b61d483ab1e8e16847a44ddd81260a449594dd399fe4be26e7c1c71e7a0ba47984dab898e3d226d2c285050e0a241468f391e6e3f647a64ccd83de0a24079844308823d2c6668f449acb05dc7a44ccd812a109c0368d63123e1f24956921d256608ac0e481c505a63cc48b38f32911f358c79d80f3008201fc392924d111e3cdc68d8ccc911f358c79d80f3008201fc396878b0e4a493444785e116f633367a68441123e3d125bdcf3b01e60a349cc82b904b23ce2447d3eb1e8a11041948f4c907303f498f8e871ac601046d3471b857a3cdc14480fd00da25c48a08f491e820d2479e81850e3645ec0458f3500760f1c0f78f47084e03cc4ba888f0f92487411582d516f50af60f08f4d055617dc11e80211ac9))) (q (ReplayFast.packedGroup 6 0x3d1c08381e11d0e029c4158113075619447a48f4d0326062c0e4822f9e6205cc0ad4193851a0d3c21680951fd20784743806725664ab41ce828d1fd207847438067233a1c9441585e127023cd43ba9388822710b404a81251e8e041c7f481e11d0e19447a6828d02264ac462085e100824e0479a411383c23a1c053882b0316072c0e48f3f1e62044c0ad872502ba0202092c1071e8604942f085f71e9a0a340c98fe903c23a1c217803b0012010c020882f1e823cd43e485dd03ea1e2c9d0821c832707847438725249a0ca2092cf43020e0ac40f08e8710564e0479a8041085e1cb43c58b7b047a0a84a164107820e3cea061c043075e030a083c65b020e3d0c4158f47024a3ce404d93b91e6e194c14b8f4c83230b4c42a8f30824b064c7a28f4303c23a1c7a383a9020e20ac0c88f37053a50b409293b90c0624747a64191872e078474393eb0f861dec0f9828f0322194c79e8f4d1baa08bc14f936e8327041c415809d27723cdc7a186531e9a0a5c7a341079e860e5c0f08e8719c2337c211826b0dba37d4329865b1e9a3d1c14b8f3711c2451c14085f90c0617f42b88f45087e3d2c0c98f3906ae041c343457183c23a1c1d48fd927d64ab43ef82fd08a63d041f58561070d0a5e14b81e11d0e3f6468b42819ef24d34140426b9e8637d412b8397084607847438ce119be194c32d8f4d1e8e196436f826b04e63ce479a81f1032635747a586131ac910be1d48da6872f194c7a683971e6e17ac7a143e397e201fa1cbc5e110560a74a168df5063a451a19ec20104790cce21383a11a8108ee7a18f3704763cd41998f4d1a363f7a11dc28900da3f642118d2b1e9a11042218f451e9602541a78d632492029c41581c91e620784743891f0f924d8c90e872f010217c40ae823a86670ac4666888e85430ac47a684411e8a110c7a58d63069e02540368fd9084607d40fe8f351e720a1c9248e31031707240e58e82823b029c08e876d1e61047639282a11e7e49d40e3818b01ce033c08e8e41263d0a86067882b05ca0cca125c04101ce01fa11dc2d302b5088e7a483ab24d63a8479f82e91e624cd40e39136829702547a24125855617dca16411d80ce32a44718f391e6a024c148804124d9044e08e8f3902263d0a08ec431273249342f0897f1e85044e154834f249a1de4218861302264bbc79a8ee72701044e218834f249a3cec77382a90ef2092c12b91a8820f0b8479e40a7806a3d0c08e8f33014e108c219842d1e963d1429993e6814f009c016882b067a3d2c05381071e9a110c072931f014e041c7a687ff067a3d2c21781251e6e3d0c0898f3100d21d04013802d03c2281c6b18e871e7625940a587c926c64874397870b028202020a5cf431ac6041c7a6833d1e96078474381131e621d0403480a7085e1ffc4b2891f1a163d12083c0a7067a3d2c013811d1e66041c79d82231e8e3d0c0928f37085e1d040f083e2820f3d0c0928f37067a3d2c0538027005a07848b68e871a363d1a053c1251e6e3d0c0898f310e82029c083823b1e9a17ac74b8f3f053e0a9479d8f3910523f747a3877726c64df466a8f4522be3d02083c0e3024a3cdc19e8f4b1e86044c798810901763f647f48f471e76041c150829b02963d3479c87590bd6417a11dc1251e6e044c798874102120ab41538f3f1e72071c16a8e46814f049479b833d1e96047479981131e621d0408485331e8a025411d83971e9a0ab479f81c7014d0e5e11d811d1e660cf47a585331e8a145c0928f371e86044c79887410bd63a5c1eb8f3f0c260a9479c423b81c60cf47a581131e62042405d8fd91fd23d1c79d810705420a6c0a58f4d1e721d4c9cd8396824b08ec08e8f33024a048c7ea4397823a3ccc7a185170a6620f47a2423b84760a7479d8fe902263cc41548f3f038e0a8c79c8093072d08ee08e8f33024a00d400f8027005a00cc6708cdf047608f42f98c58885f009c016882b01ce3f64072843b1e8d0cf6019842f1e6e15c41548d53085e3cdc2b882a902263cc40e4874102120cf4940809326b23ce219ec033067915c62178f37006615c43b98fe91e760a7419ec33d1007178411e47739e7e1dcc7a1810902263cc42b889070eb64d8c944842f1e6e072408e8f33024601a43a08033250237740088f39073a0a8c2f0929b04851dce7a1810902263cc42b889070eb64d8c944842f1e6e072403487410ee64a046ee8f0c8ee70474799812519c2337c7f48f3b053a3ffc2f0833c8ae310bc79b82d30226159408e8f33024a00cc459823e885f10bc79d8f43119a3d342f5857102263cc40e487411056213405b87731d2e0b4c401484d885e3cec7a188cd1e9a17ac2b881131e6220ac68f884d067915c60898f3102120a6c14f8f391e7e0b542b889069a3f10bc79d81131e6207243a081091056338466f923502ba259a466c42f1e76044c79881c90e82042441582a121ba1ffc940884d85a623323ffc033012642c2217c42f1fbd1d162f58120885f3fa40898f3103923d0c3a08033024217ac7a6842f0126405c79c442f82263cc43a081c91e7a042491a928102ba4cd420bc2d3272d04868d2884d0739047608e84171e9a009c016882b054243749c184171e9a044c79881c101223d0c03487410846110421e87451e8a3d1c9b1834f1ac60e5208ec1131e62047479b842f05aa) (q (ReplayFast.packedGroup 6 0x4c7a003c0071e6e0034009815d1e7a0b94183401381021cb43c58725249a00340038f37023a3cec00982ed05ea3d0c00b8f35014e3ce40fe824d0bea0a0a053c0c501ce399a00bc0c5263e033c06580c9014e338466f81f502963d0440183328027031400680cf0aa9001e41580071e6a07bc06280cf001a004c6b78724802705d4003c1070e4a001c3bb936303c23a1c062931f1e860ea46c2842e800f031400b81e11d0e004c98f81070e4a001c79e933502ba105c115400783c23a1c003842f1e85041e00681e11d0e005c7988013018a039c0338ce119be4974083880d028207040e487611e663d2c79c826f034a3604a094107812602440078f391e6611341154013823a3cec00680171e62031406781e11d0e20ac009810703923d2c98f8f431a3635347a64081818a4c7c07381e11d0e02046b18f42820f047479d80171e6207840028e868027005c79880c501ce07847438093012202f479c8f33089a48aa006c0c501ce07847438067002e3cc479f81c7020e4acc9799289001a3cdc16a811300265112006c00d002e3cc479f81c703c23a1c03380c501ce041c4068725019e3adc0bac1751e69044e16a822a820f003400b8f311e7e041c79b82d5114d041e751800d9e7e041c79b811303123d0405380931e7207f404a8f45018a032c7048f35001a0b4c00b8f3102ea1c9493a944482eb05d40624189818a0af408980911e6602547a280931e72031498f8189249a064c9cc418983c23a1c1d780c501a2338466f87db27323cf42f986ab05c21a1caa2853507d607fa089c0171e62071c06280e703c23a1c033880d0e4a062c0c481131e81064e7a185e10665062e98f80c48313005c79881c703c23a1c03380c501ce203439280cb0192029c6708cdf1e7a0b84175814b1e6a05d641c8f42829707d46e9411d82060312083c0c5002e3cc41128f3f038e039c053882b0d5a15ac1818f330d0a47ac0f08e87018a4c7c00b80e71e864a741d481250a66052a00bc0c502063d0c79d811d1e6e0a240838725249a49740ba818903e608b400b83988313041c392924d02ea3cec08e8f37051249740538f47084e0e5400b822b05a61d5479e4175820e1c9408e8f3703c23a1c1d483ab1e8e3d240f984c703123d2a083c1e11d0e031407380a71056041c0ad815d19d60202083c1e11d0e3cec08e8f37018a039c06580c9014e338466f82d30d5a05d47a584cb098e3d241d5824b00fe020479a8043020e07ec6e98f4082eb0a240f08e87018a10cc98f8d63085e1c2c0048e530eed0476053882b023a1e040ad411d9e86054c0ae80c501ce033c0f08e87023a1c949c48d60823b054c0ae80c501ce033c0f08e87249a3cf40ba8eb71e6a4e2408e85e1073610d42fb8f4c831310cc92680c503c23a1c1cd83a9263d03160628f428227010c1d78da6820f029c415815d02b60b8c79e40c58316031479b81131e8e07cc083828903c23a1c7f480a710561c5c1d58f4903260b4c117818903c23a1c08380c51e6e0a240898f4703e63fa438b83ab1e9220ac0e48f4b1e7a37b474a414185a6029c415815d028238f20c9c1131e8e078474381071fd2031479b828903e619447a68717074a3d045d3819283e717ac807418b885a10cc7a28f4b02263d1c21d81e11d0e062c1cf83a51bda343c23a418b82263d1c08380c51e6e0a240f08e871fd23b148074189820e031479b82891fd206247a684350e89062638d8113820e031479b828903c23a1c7f4882b1a3608ec1d484271e9a044c79c809b054e03940388f31031621b40924113818a3cdc0f08e87020e0a242138fe907521c5c2f08d1b1e9a08ec0898f3f055a06240c58f311c5a026479981c51e9606463798b168317338466f81c11e66193c0d185ec8313031479b8093084e078474383a9020e0a247f4812580ce2592089c0c51e6e07cc049842703c23a1c1d4810705123fa40338965084e078474383a9020e031479b8289022608ac3bb925d0e4a23ac0048e528227071c0c840c5820e3fa40f08e8700ce044c14282ab05460aa47a68f391e7e024c0928f4708563d0c1d4818b1e6a07d43c380c50bc218f431c86e50c263d2c7a292fd11e6418c7a040c583c23a1c0838fe902260a141558f4d05463ce40928f471e860ea40c58f35056210ac049882b1e7a088c0c480c50cbd04960898107024a0a141558f4d05463ce41548f3f046a0e7c7f481e11d0e029c415826b04fa1c94040815d1e7a4b943b6933484fb024c7f481e11d0e019c3e7880d065a18ea135c2ab1e4e3d3211ac1e11d0e3fa41cf809300ce029c3098f451a263d04021807f0e4a3cf43b68f31038e3c9c406418b808201fc396878b1ccd04967a181250316064e6898f448317044c1518f3905563d34092843505523cfc0838fe903c23a1c033818b05763cd20c5c1f525f904960f08e871e820e94092811305463ce408382b103163a847488f34831707847438f41074a010c08982ab1e9a10d41518f3901260aa479f8285020e3fa40f08e871b9e3102092c11305563d3421a82a3020e3fa40f08e870bc208d40928f451a263d040218349074a45c2092cf4d1e720ac40f08e870c26295c1d28f4125fa3cd413e82591435044e039882b024a3d1c9468f451e8604947a380731056044c7a5843b1246039479c86511e9a184c4674113824a) (ReplayFast.packedGroup 6 0x4d142bc8565113e3fbc18f8327004f0be443e401b9cce473c06580db20b601c403790a9268a006c44d818d036606c40f384491a2d006e9a2856500e217942478345117a15e40f38073004e006c09d889f1f923e9c3c388970bd6250a06dc4db0a0a13f444d84a31179032e8e7807100de009c00d815d0196123c06d40cb82ba473c038806f004e006c06580db8276078427e947e8197032c8e784f72955032e8e78e67115201c403780cb128e261c27b81e101b304a448d40cb9152252c0ae91cf01b60364065807300e207ac28488f905a60cec16a88ef20350b5606d80d911f20b4c19d806f115201cc8df81631df60b5476d48f981b2032c0ae807100de473c0f5850903c204a44548f09123623e24a5c15d00e601c40378027003604ec4a581e10d22136c35890a7109623c43da920105f13a0e03980710cee4a72734c4b320f9399e30591ce9cbb3bcc7e58ef68bdf4b8c2db85ee9ca7156475d478780e61e1c8104e4780de01c40c647ff8d421ffa720c33105fd38f61f8882c9c772ec4718d2c90c2938b602980869c4f0c7413d4e1d81323e626fdcdab157d20f612c8f608dcf0c74141452f811e02547ad41ff8a5e10fc0ff448d8d5a13542f2867d0d0a123225fc5090ab212fa28cd3cd1079123628c86e686db1274026836c89171b1c343848d091600e26f6c42b08ad16ce0e985b2887b1c0421e4ddd80b6087a6ebc62523f537567468efa9ba7026c7604cf9812233e26e7d3c50d6137363468dd69b57138c26f8ad09b4b015c1c74d85890a134a6c0c6f7140e1be26b7d1951a6d359e0498287256535965158a3309be289a6b1ccd5279a247a6b0c1d9087e47b401a93f096273584618862916253586313862515d13576aa48b130c46324a6a9c56522ad1a8e19786a29aa341c434092829a93063c98e42358dba08d26a3c3210f421bc26a0c047251e4ae2476c0fd066d201e00e8ffc8b2f201c3d8834111da165a1fed1c105990ce619c829f2359035606a904d0d5a49641fe4d2b81d24ed221ec6f9087a395a3f7c7ef23c105260e381489a3f45249ba42958ae620e2148c2950522423268dc065291525ee262897a9a2f0194a424d0f878e197a685c6790ce219fc3428ff499d70c5c18a8d37245e3f723c2c6250f0910f6082843c99c31524a0047e98a8a1fa2132c62304c9337e0e98e1c99b310acaa2457f806615fa66ac42d295133362139044845b163c1164c65839e0bca1f7d25307dd30860748fb2983705bc7344bf189f6413a491c16118350f16039892285470f141514ba78d4a431a5bdc08f1f412c5e23e904093f3025c85d49ef83aa48424f5c61f2b05149e2a3852692ff187ca8f49658e064c9242bc44310ad255e2a492ea8aff007c2bf491d8c465482133c62704cd241e2b0913091eb1b1c7e948f38b1e54d2471c61f21c110062a2840091c30b14a4148cd8436087c0fb904a9167017c8e2485384b6214a453c069038e4c82448c05d06a210341c5488f8a66461a436c2a723dd19de33b8e848e87072c37287428327064c4f583ab074e0e8c7894193832621b41d883ad1e3921b688f83b31e21064e0c9912090ab526c880484d827204d467a48398e0e4c3a417c54b06ce137c83d42ed89be11e441d84450ff20bb4292482ba6d60a0a134c5950a4a111c1e68268905313e41aa8cc8900706c4a9c47ff8a2254a23ebc1f7202d16162c28e3a8f9f15847614333a6c60cca3e4c31d25811e1e315894287230c741c84207846e081a3c2c54d270d1e062a695028ef71aa4a1a443d887a029a3bace1103a243223b9c6a508d51d8638393de84df1a341374759865e51320c9c19322651d1603182208e6f1cdc1ae92e31082303441f4741830a022a38dc61f0c4e2b1238bc5c704a91c2e30480288ceb157c25b439789660e5a327c5ad10c119260308eca8c7b040c0f5463b89aa0454abd46398d8e51d22fcc61f15ad17d635083050a0e1c0c36145f18552090a2f6c5b704990d5623e9293096e01841c5803506aa0d4426784d503ba05b4931815b11ea020c77a45718d2a4cb22b5c581265d15563d8834088a7109c229453580920da47c780a2889b08449a8442389da471a20bc62d2ab90fce2a4953687370c141ccc507273d0d5e32486f4845f10fc117432d865a0d5c531439780c242441c64381813e096c2504357a7220cb41b08a52865b359c9c843299a8e1be217ac32106562e22176c3ed07e63362175c10d0e910b8e217842728e10b8630b93ad06290af635295408577137c8ef42a383024472150c033003e087214bc05501110a060ef8cc484fb1c1c8a7426f8e0e4b4a135c6250c3e3082126c36710e1092e1c084aa847729e4116c23b19d208b411dc691150508b631f822c846b108420e822f86a24f9a116c69318ca1a4c2bc895712b21a3c235422b8872102499e422593f227ba111c09d087e4d9a0fed0191f9a057c78141f383b247aa0f0c89103c23e4c0b28eae83c3058c0b08e9c832727ac1d78f1e831711fc34892a7097a136c1ae8d348313063c189853d079a48620bac47d20e1052e1248b7882830d749bb411d8072120c089c3710fa1041e341867505f5031621481cb1019029e1569370810301bc1df95b0802f1034a5340138f0a0cac3eb400d80ba08ca003c007018a040c6d28f3a800f001c7a180c5084e)))) (q (q (ReplayFast.packedGroup 6 0xbb45f38b8915b253ac7d24ad98d2a07840f389e483c3139c0f0497b85da2cec5908ad912f62cd479091b9137525ee59d8ad9164211f495184f50252539c2b2897a95b31a445908beb03ce2ccc56c81e113752fae7d78fb697770cac8a492e7238615945dd831694931ed45244be18ace52225e9c2291a8e15945ddc18f11ed2d2e1768c0b0d322ffc5f284790a8a45542dc8c0695b32ccc27389ba85eb2b6417a8b2095b30c841928b3a85db0bb456c8a0c8e6f16dc349873696631b1437f90b285db1bfc17686c521652b9e1248bba8a3b147482a443d88fa23ea125c43d0de9049e093824b007116262c480e495b3294c48e8a5695ab14846b14ad395a62b541f883ed1ef92b5687a83fb1f012b4e7c1910907ea43da1abc6a50b120d5a568cc7320ce47aa567c35d09752b36165820914912ade4118596954b0844506411da2360472524d4410721281e18e929093b3076c26c49a783f63ef24c3cc871eed252e1088ad889471574251401b8036374a246c01b0919122e00d848a887b006c21e48b3803622ca4a3c01b1b01035600d80d4909b006c42642238036088a483c01b19e923ee00d955891f3006c946400d80360032478c01b1c11029e00d80a6823b006c08e48ef80362d2a468c01b18b1231e00d92468a77006c29d445f8036117a45fc01b1f5122f600d8e6c915b006c57348a98036281a44fc01b205508ce00d82329137006c5244897803656c2235c01b08d5116e00d845a911b006c826488b8036241a444c01b2829220600d8e8090fb006c9b6487180364c1242fc01b1dd120ee00d921a8feb006c8bf41e38036078a3f9c01b1b81039600d80e48073006c01c44838036120a3d7c31f05791e1e2ad867780361a742bc84ff0ced1dce1b389d88947006c380956e85db1b143b982ed0aae128c42381a31c69128e362869d0d121bfc242858121f6379c86d84a328720bdca0c477385da1ad437f84850d4a16041af8f8706511af600d86a708d51ad600d93bd0aea1dca33ac33f048a0ac4a064663a73a198c8ef40718a9a0d9c03886610cc64fbc43845f98f0a4942293c4e70d790bb652685f90d120bb437f86c522b61ad452985270cea11e437f8ab715a218042d78ad5134e1e1c1cd8aa48f0f16dc19093410f5d1ad627f84690d8a1bfc344883926060f6233ac2110c4e151442d45f98bf22f7c5f2878716362b322fcc7870d6a17e45f58527959e2fa431385268bf31e1c35a85450bf237ecaab8f8917e517e63f985f90a8a19d4a8d8ad88ceb1514aa386748fe715145ff8ad31e9e188c5fe478785da1dd637f86c522b619a40158391281a07dc152c255202e0a9437b46b585da1e1c3f985f90d6a2fbc567822d17da0844921885a8d6b156c23486b50bf2006c2a28479278611a49ce835d23b21dd23f9cbeb17fe1514a8087e583ce27822fcc6270bf11e1e17684690dfe1b148ad80b32b6a00ac8f2901e8d6b136c72b45278422549442d42ed94960bb435a8bdb17be2f8c3c38b7f079e18942a3883310a23f6c688881d0fe60c4c29347878c022f8235ac2ed0d6a1e1c39d8bec8f0f0d9c312854d0f0e43543008c008d6b2fac23c86b51dbe15948ab8bfc8d6b2fac23c854d17f62ff42de86b51aa64c2a35ac3cf0c424bea176c2ed179a006c5e7854517a624345eb860d0c7e3b7c662831f03be2f5430f885125ce1ad434a8315271a2cc41228acb065e2e9c18e921b28c20392292d24f04fd0bb61768beb17b6485c2a68de317d90bb62a387f50c4a0bb45f18be5079e20ec3fc945317c23b7c2b285250cc64cb2176c7e51dbe15943128d251dbe15942a38c0705da559c5fa47e58dfe11e41b386250a8e217c2dc8d25176220bc2b288150c561bd434787e490bf4354600482f879e38ea3fac54717be2ffc23c8bfd0c42455c2b28edf17f61a4ca01478786ce0f3c692950f1c751cee1b3854d1bc51af63c28fe28d6b0aec6748bd08cef10f46744675aa362b422e6c55306b1143e34e85530a16006c2ba93bd087a15d497b44a38d3a1bf41af832887bf0dc433a4345803602cc1c882bf0582158c0de8e1d08ba56d41ed82c300660f7a16ac34906d109de1a48d9c84d304a496b42198c4a2db20f0c12d27c506362a992a081b7063c37840a5884e0e52037c51707c1006e00d8e6711a1009e19086bd2285006e00d86af0622036c05291cf003601bc18288d1117e231c97186930b6e20fc3f18477004d036e30491ce8197188499640a58c06473a037c0a500de22b2039c0bb00f901c6312882e80df1cec00d40658c4a16dc938402780e2141410c401ba39e399c065801b004e226c44580650ab214243cf8fb91e4a3f14444835d1a42225a032c0cb0036009c44591cf09ee346a013c1e7004e01bc00d91cf00e601c42828e470252019426a867707fa23c2037c01b1cce251c013d1cf0a1e04dc723401b8196473c1cf8e67115201c4037801b0252036c47d8065117a01cc038889b04ee06342b280270d221a54349889f10fa225c17c8c2d0de64082013c54929fa1ac4420883f10921f9c3fa91491016009c44f8c7b111a11e439e91df06ba0fe41348888831b15240388e8309b23b1c43e8477090a1a5499b9145111a082442086b5104620d41ae85cd1101036e09484fd01b5009e039807110be35b418f802681b701cc0388e471136) (q (ReplayFast.packedGroup 6 0x1a54358884123a20b3c51d905713190b3e167882b0d5e18240148d1b03064a0c09c8135125e231a68dce1d1e9e346ca3b42cf9f4a1abc4158e670d2a1ac442091d11d0208241678a3b025a2632740c31d0d16182401486c50dfe1dd4736c82726060b0a733c31d1c6b1584712c6091595345e2ac826f1cce345c7124c2d859608246164d179b5a2002616c31d216920ae7d2882a934b0f24400451b8d2a1ac442088110b362ec440f861f107e1e643d191d123be30b428d482b8d2a1ac442088111cda1abc1878e81134a2e7c4158b910c42345a415c47d063a1e7c059911b0112200485986591055345e357830f1d021a543588841102239b418e8e351a2e2eca740c6950d6221044088e6d103e187c2dc859b176208241ae844f1d013a0e7968e25127d3a065d8835d0d2a3a043e78a3b0bf228e2740ca392af228da736ca41286e166a733c26f0cfa200425e8d87284113462c185731a72134272bc12d2949391e2a4912c9c6b09bc27a8e249c3b188c55cc6211571346e352857f0b0616040ad8bba93e7477c15d89f2985b187c8a2883f0d2a36148ef49a58d2a1ac442091d120ae274a38cc81f0f462aec4d28249287641542a0831b079a30b2389c55d1a351bc67ce89ae8a37013c8f485b90d2a0b341068ee305ba0d3408787130e32146c37845898b16162269ac61f1a691da63b4821296a32d4458d8aa897cf0bb45f34aa78c4618845534d35a78216e469a8e0984120d742274dfb8a9615c20a3c0e9028d346e3528d1a85e319e4178424b8d4a092a038c4df00e10d1618e83449bdb03cc6f6485381d2214a08dc4ad0235337e0828cde8aff00d42bf4bf38e022fca297c0910a5d044e24081128da31b441614053803e1b4436786c700a2014c3764ddd8a9241426e9c549204924b601a892c90531a7c41442bb8a920aea040c05701010b8e1d482e287030ac41c042eb82ca0baa22fc4fd08bd1d260b28748957f36ac55f49578c3e255a227ca072ae6113a6d5d10f1b5613a45774b7f96fe139c27189ca96ff27342778b7e98cf319c5d8949728dd37063ec8f4e93cf0d941b189e69b3b24ac7a74d858b724d2424987e298ab31542a48c8296b7020c11784d895672d442a48b648a3b00d4559431b9f3a092418d851d17352d365a6854916b53606a938c469aa72d5485c8aa8969f2bcc4e19365169d351e2ac89b89a7715245424a6194c229b42a58a5c9a4b317c5d28f9d15ed348613a92de9a3713f412549a5934a2e92579caf309be13b44df4c8985123ab2628c1db0df130462c58d3a97ab1bfc83388ad05792f06a158c110a8e30fa5dacbb30a922e7a5a9c5830b020ca2579c9c309ce2d3a501cc5b09ce280a578cc5b09be32224fbcb6709be2d4a45ac8b513ed26e635484f708fa18ecaa6414b829626e256bcad7168215345a74ad78a96152459e4ab3890e55ea4d2cad715751d0e21b8742829727540a589a4955f2bc4557861f15652bc6311862716dd2b5e0a58ba095831c6c5608bbc952f2bcc578862318a1254654b8a2f143225445214acb976a00a2561cbc10c462b0a314c6291596188456b46298c4618a45ea4d178a964ce207dc0fb04fd10f6346843c92a309244a84cf589de138c4f6490b92160c0a63dc54d0a8e2bb2479c8f328b2151457c4c01a732300262cc5611f8930ce19786472a7d30b62c091628237046c83e4c01847a0a7413d4bff950e15245384bfd83be16320a8c15105f11eb635687ac97f7223477a4bf989f605d25fbc6af00512fd6236845d01c92fce35383310afa1be25f5c621079e4a125f2c6250c3e30ca4fbc9f709be27b25f0c36f112d1f5634887d4921318944844bdf8aa21b7a5eec46f1d992f6e01b802304392f4e333833c977711f426c4583890a160a530c5490a9a29823bdc4f70ef52e2634686870d9e12e21f7ccbd07dd1186230847301c92e0e19780e485e31a1417884d8970333446e24b4b8ac21a0442684b8966709ec6ee827e964300ac7534ad9a84220024bdc5612039252e58b84f507163ee208ec137023912360ab848c849715e412548fb8ae64cea125c70104951f9609a80388e47152c2a48c108dd7121c47d4555815e0e2a0f0c62710b5036e0f0855517ee0bb46058b8716722ffc06d8be50dd62f4c5f740db8a921c8c06d46eb8ace08a206dc32b0d322f8442892c717de4b9c2b2855701b648b22aac1e10e0e0bb46058b87066a2ce45ff832b0e46155468887e517ca079c1858e1521661baa3f2c49b123515560f082ed18162ffc59c832b066a1c8c2aa81e7061613d487647238c3e301a2aac1e105da302c5c3833516720cac5ff8b4b17de1b1c2aa8e13127e1bae4a5935a8aab079c185442386ba0ff627a8fb885eb15cc6c241e192f607841fe82f50aaa2e0c8dc89cb09da108c375883f0ace2eec5c045559f6e136c2b080d925250bd64bd82ed05ea07841fe869508fa4a8c27a812929ce0b342b287230f190ff61768b8907fa2fe47d284ed29710ff6951812907f907864bd869505da0bd456c81e10aaa537c5c186eb0d6215942b3884117021e8c2ab9431245915562aa8bdd1fde15942b38d4717b6063c2ab922c8aab3edc26f8a5083c30bb419a82f512f62b6434a87e50aaa2dfc0f081e7139515560f3830b1c26385449f8fb72afe11342aa47e58d2a2f7c0f087e495b3) (ReplayFast.packedGroup 6 0x20ec284940c81971a5400c86af002646e45d08bb709be1ac442087e7063a17e45de8609170a2b2c1b085570e7a2eb200cc7190026006415d8bf90d2a032c35988410f461abc0f381410c121b5c014849906364cb43118dab1f490c6e7ce88f286171abc13442bb8026079c8dc80cb0e320aec30f8623152e2c1426f8fa48577004c065871903ce1a5435988410f4615c418d82bb06163e74582430b8d2a0c2c28d431b8026079c8dc80cb0e321a543598841103e1e8c24d85910a86349437f849915da0c6c61f47198032032c34a86b310961ed442091d115990cae2dc93491c12166a065c01300320cac5fc80cb0d5e18240f381410052537c36b85fd09321a5438c89f30c462b0c8da8abc8e332aec5ce8b9b0c46150c2b844998d4a2d4a195c0cb15821a5400991b903ce1acc9968841107e2ed46c2871881971abc065801904d30c740a0c5631c49032e00c80130d2a46e40f380cb0d6621040a08bb317522e7c23c82688283207c40886af1a6a2ec40a094de81970c749ee86950b06510c41d94b10721006600c81e70025006606580190d2a004c8dc87990d6621043d1832b093612647ce8ae089373e74577432b8d2a1acc42087a309be126c7ce8adc8197004c8dc801902ba0cac39180cb09c612643048bd081971a5435988430d5e303c3108b6d019630f2391c01302ba00648dc832b09d2137c24d86091799126e3108dfa86571a54359884123a21c8c919857106560b3424d8c468e47137ca2d857106561c8a3ccc019002646e434a86b30f32210426f8c8d0fa900667d280132372006470e86950d621e643ea88408033004c8dc831d00321a5435786b110821e6430487d50c422b2c2ab85fd171a46d45c947d590460aec2a68b8e8f332e745c586210a964cb2106c93d10764fa407240cb863a20aa00cc7130d2a00645da80cb1721006634a86b1108220442cd85b90c3e173c027881f23d220fc3cc91df28ee145c7d5820d1dc60b746c2810f00311c4e8dc80128617187c18593488de33604a93854518c5134636e8c02896f4eec49544998c4215342b8437981e201f2185c49926590b6e2dc90f8859f36f43a34269816637720a5c47f122a23da009c2cf0026052c4e384ef09ce13b459b8b5516d21e7c2ac83fd1a8e2d1c7e2835d16ea474c5b7414b80260b3c34a82db13aa1acc42587b504d227c426f89fb0296502c502414b9c220c7c5754013859e004c0a5830b096e27144df84e313762bcc43f8713139213447ca89bf09c626ec57986af0c4618844d18379137913462a2854d138226f430c84650342497a25bc14b00260b3c18589bf09c626ec579887f0e2627ac4e4430b8026052c16784db061605d44de862109b605d44de847d0ac24a4c7e28129137646242748547138613444e0430b8026052c16784db138a11f42b09293061612da0a5c2cf09ce052c378437988de0de2378c013144d052e16784db002613bc276856102961bc47e292931af62cec09493268de33f1459a414b859e136c2b0801309de13b40a5929302520ff41ae8d7b21fa4c9c5b9459da54e2ebc185c12906ba43f20a5cb65166a187c4dc8ec32ad22d9a009c2db04d2004c34a82cf02961acc420883f0f464524185859d1f3a55fc43d8713136e40b431685ff13611676167801304d20b6c0a5830b0d2a1acc42087a3102216743ea86230ae212645d886f08fab55fc43d89af0e2627ac4db459d859e09a416d832b13d90c2e34a86b310821e8c3578f9d0921052e16d8269059e2dfc2ce88830e26275c00991e710821e8c0a542db86160b6a2cec9cd09be2742195c6950d6621048e882cd25aa20fc3cc82dd06550f9634a86b310961ed442087a323a230b2195c04b0d66210440f85b923d24d241068835021e0d341f28d828027004c185c32115d5004e357830b059e0b6c441832b139a2dfc26f89d10e260cd40098e131c2a24fa195c6af06161a54195868d166224fc19a80131c290cae2b089d109d2272c7e287cf288e274a16dc695059e139c276826916fe24045ce8713174a4b5c359832b02c20b6a134c2cf0ac21a5426d826925250b3e1678a31059e26743ea859d0d2a1ac442587b510821e8c8e882cf12d70b2c0138a1a92a30cd470a47d58b3a1a54358884b0f6a2124405884123a20b3c3578acd20ae1f5418789a50c12399c6258be312d630523eac6950d6221048e8859d20ae0b3c357830f14e61a54358884123a2212c3da8acd063a2cc468b8a9f15122a443ea8a648b3b0b3c5224509848a2de2167c2cf13161424167859d0c4628222cec59d1cae289a2cec59d14423d3c35b88410f4647444218a09059a0b2c5ac90b90252082451a818f030617f4512895116da152c16b8a29145611dc78d459d945a2c6c50445098a121adc424880b059e1abc18789a51cce1e147418621169e167422383792a022cf21bcc31d0ac60de45654e838d5e0b3c284830f134a399c7a78785863a150456b8acb08ce0de2284c2cf0d5e0c3c35b8841103e2044516861f0b7255545d8820906ba208c2278a252af2152c3c28a231456289c2848e829057155c71242cf8d5e20ac167860900522e9c6748e110c8e4e8c0f14e819d563c3c32f49a58aba1a2c18e8e83127e26945654d1b827204d446342cf9f4a0b3a3d7c2b10ca61ebc19f42cf8d2a1ac442091d11e56))) (q (ReplayFast.packedGroup 6 0x2f8445e490580ae0e3244bcb9b0a862e721efc3df112d22e689191ea8be3088c2f847fd8d5e2c6c24844bf8ffa397a232c0371f69106e6c58f9f00190dde23283771ca6361c25f8d5b035e106a2f2c5e50d65203e96d8d1f101d220e3128367103521ee2f0860c90374cb433093aa8ee727a44f6836113c1171e4f387728aa3172c2a845538b9624120a5c55302951206920881a86b71c1c1ad42078b8e081a1efc48107bd049e08981268e870a643a1418b8aa6062a415c6a5188502061b78080904f11f475947fd874a39323d7c68d29a11eb626d8ace8bcb4d24420883f06ba30322cad3cb294515461b3836317cd13463fe882a871326ac44188b8870b084450c435b88de154475a41a9893621ea083c5fd0c122fdc362868b0dfe041c18e90b31cd9041e1c486af020e38d40d485df09a227cc09484b7122a46220d4c01317ee041c1c486c50b2a06a426d835b0f5906a61c2837517ee0e2400981a9111a1b144e14595a372041a0d4c91513b9041e1c48bf7002630cc35788270bca278c28a87af0352177c11e83110d02041ca0885650de616520d4c6af13c60d740d447af8d5e0e242f285151cb22fda2f2c82707122fdc0098c3312d628142ef823d0d061a040a994f50bca4a7437984db0aca16563ec86ff0d6e3704424884b29e627ec40587b50b2a1ebc8e64a0592d60e245fb80130d160d740d48c330d4e1b1426d84c9174e1a145028e4e83531adc0d48dc0940b007444f496b97ee004c35385851f86379a1c4c3890aba25ac4ea438993aa35ec00989d50d5e079c18d8ce9003a00c40648389010a0c44328849b115d15d6158834288d74ef42ba846a93f7309455c8ac493ef1604a0d49f38d02346c3e8490b93de242a4f8d293026a27aa3d6c47d0f5a27ae1c2837506151bb62b0801f02721bb24eed3bb1b39081e16282068dd74a2c37549db99f21cc2487c90f23d5275e8c4949d1e9d2756357870a939b15842ef8d1b180503fe07f82829397436469549c9a1ce43ac1d48efa8dbb1b7414149c783b203924e2c6ad0d0e1354173808290ff1c1c43f47dd8fba28ea4e1c5d91de9270650a8549142108961128f4e918f2c2430f8b048917231c2454225a8a608924dfc02f006217224dec331170511263628448937709244dcd38d215a481a4dbc05b1a4126964d2953c936b290451c8a3f00e228ea4d8d21f1a3926a63628205054901961b38064934b150c2a58a5e88b7116c8be49a385522f522f8c4410de9090e26383288197090c2f880ca8c6718cc90a86f69317074437c46fb98e647ac0ec86fa86bf161c1af442f808210ba280c5790a0125ae23790e28a0314048014935982615142a68c1e925716dc41186cb0f621eac01391ae920b487c64d48f78a9a503a3b9c9db0ee62782419cc87098e23da24bc8331a0e4e7440a8496920324044828c52922b24d477088da920b0d841b28c3092030d8c1b28c169107189c4d4487f8d8e2f7a43dc09d012e2b4c48648559baa4042415cc4706c2309a3fec36306ca303a2b8c6cf0d8e020c82485708fcf1aa448385fa8fab27744f2856713bd1bae59786eb00711e66abf8af509ca26d23c2c03507191cf639e899f09d2265a39ec4ef09d62a2a391c5610ac60e1a34ac5c30bbd142628486948c2b185476d471982be4052389c06307151af62af841e8d6342740b190008d2b440c7f58f048c2b425c1d4909a8bf33b5c84583a92111173e1c381928b3717740c94591a0ee0ea483c42218bba08822b9d0591ece0974846457188424cf229ece310b35001e01f803d000d146e63a8b2307422d7a24dc85509363b6478145098a123c0c1d38efe8a130eac794449ba90e0e8477e43e581c64b721ecc833102a0d942e7866527390bd6356850102a60bd218dc5790d790c2e4638bfa859f204440f8bb12a0e185215dc46907b220e20a5c47f02960d4429e4199a5ea241c46841418722281c14d8ff480331a9caa140138032004c51841318ae6121481140cb85561bda009c01303ce0aec00c80130d5e032c8dc86090331032e35b884123a20b2c0a0801901960aec167801306162d3428b86b710821e8c8e8815d0262083e2a48a2a82632aa45928d53041e0b341248315021a04c2185c6af0f090b3e35b884123a2004c09b8f2b03050aee0a086c90032004c15d91b915662d447238ef8826304c419182ce85770504065801900261abc15d91b91ac90aee8dc86b71082207c40886c9156616e4aaa8e091761050615d871301960064357814106162ab43118f4f265a066434985ff13ed050638982bb00321abc18d81411e9e4cb40cc84df0bfe53ba0a0c0cb00321abc3118aa90282182436b80290bfa126455891b515550c6e18e82bb01961abc0a042bb8e2600643578d650196006435b88411096474441187b50c3e2abc5668b2881970064009831b0196006438983e50576188400c932d0d2617f44fb43e58032032c38986af1e9e18845538b3d063a182456585fd0aae2d148da8b3e8197006400980cb063746e456b42bb967a137c5a040cb8032032c35787130ffa210c3598f4f0d26066430189f68197187c3108b428033006406586950d6621048e8884b0f6a1e8c4b58a4481970f9400981e70032004c8dc8ba1120a1a545db84df0d6221043d180cb172a02cc3ba8dd3179211e45d685832886) (q (ReplayFast.packedGroup 6 0x169e07b8f668917041407e861487df21b484643db8ca2428218bc6fd0d3a4c2c6ed86f6841f28d424583db041e0c5c7ce87a5234e17fc16543db841e0b4c00986ee841f083c1ed83ee8ad708442e843ef87de27745458bc514690fbe30086070bfe15ac5ff89dd146a0c941f7848a87b7169c1ed86ef8c0e2a2a1edc6ef07b51bc610893428ddf1b242ff93430ad50f6e18b856b0dde24741ed46ef862e24743008aa68b4f29e42d38bff0b023b7a2d3c6930d6621043d191d1062e29e451a82cb0b4e0c7c2c080188cbb210408391d11e5517fe18b82571456224c2a48a6e8b071a2c8ac456b9a7629ba245ca890a9229ca1edcc850a92315a18bc31714c10e4626d8e58862f1ccc18b89c10bfe279a18bc73313820c5c0598269063a15049ee848b04120e440158a790d8e19741ed85831075122e3648ef8862f09a45da86ef091609a4378831d0a820c5c62a86ed09b615ac45a46ed8d6e3f9c376884a891709a45da848b15651bbe6298549190117fe18e8541062e1dd44f6448b864219d2170cc3301c9085e2ff802883130c942a086c90d2e18b42de937505c2218c3d188350dde11dc0c4420f841e289a10ac215042e122a399c6890e061ccc3a085410f921b143638c45112e0c9433a87d88e8318e44794733863a2702180c88d060109a630382688e3b40148f646ed84122922355c6cb0f56216c104915d062a0ac41228e268ceb1aac09482cd0f1a474497387b10cea0c52355c56301660c746a481bc862f0c9405990ab0f6247443d182cd20520c5a350c0fd0e81122686d8ced09120b9c26b448999da1a7424445cf8b9e0bb2244c4cf09ae12243aa467d8c0e0bb233bc607070d190629989ac8bf31edc05144a989520e322f7c6930bdd174ea408a928ae31b1476e808701a2040490185708a271c1428945a7989a1c722cbcdb50599146e2b08828895b0c9ca8e44ab8a9204b4270878f0b2d11ae2ae867687df18b430f880e800f0ea400343df8bf23b541d983a71da50f76303870a8783085c10a80388727042c43b42fb860e1a841884007800e01f211bc89b02b508be6e7899e82471a1c0fd812311e1087652383251541081e86f85812a15076e0368095085a4aca0cdd33f08a5062e1e08884827f140c0458089019a007c0ad41378d3a1bf426381db21b5020600986ab2372020208ec06300ba0b0a040c13701021abc188811d063a1a3449f887f0cfa20043768927011104760408137031604fc1ae8b31023a066c363813700261abc188831d0ac21a342e586df08fa2384399865916660bec9ac86832041066e35b884110222ec4424880b134a206c312826b1852557c61c413f810204fa0c5c5612a9d04de2e5811d15c6020409b819b0b962894103854b0a8e224ca35818b08d654ea103c81b0f5a3d3a0cdcb1b141d04de08e85cb15c63be2040c1b1040e12b43468013026e1abc188819b11c20204259835d025215843018d750a1243f452b4081826e04e492d808901920202103d0af24dd066e3018ad8823b1a3408e86c708fe4eec88d8013033623441ee955a833704749dd801308fe446c483884d03362aa208ec11d0d0216d41038b4b109a136c255835d043a0d1410485d30d6d087626d821d0c4e24da10ec4db07262ec450d4207a7861df418e8af2823b172c2f0847d023a081c10e955b045e026c9d48a0715e508be88d868d11a2004a10ec47d023a344c8b790af0fa1081e233911b08da021c22e83eb0ca2196c6538a7f040e344c91093e725c22d7c59187cb068e10d402491770739081e04183ef0166086c2d3411d88fa446c2b085cb164a004c10383df045e047430195b523fa087465e85a6845f1584592847d2236172c009820707be136c34688d115de044a08ed11b0bc21b3408e823926b2180c2fb865f237202245278c751002329c04982e50f8208bc45291a8845f2d7c036822f002e328c3e580ed0e8504762e582070ac22c942fd8603200e190432993e7281a00d41b8811317b60474a10895f0a362a92103c68d006e238411b820727ce2ca632085fa840f020cada92150436081a592c097013a1072579cb1b11452bbe09494a495d73c0478385211d7d2b862f58dd095af151c5f54243848613b42738a6c8487264c26f899683b7076c12144538742114a567d275249a10cc89a886e880707440e990da84c7100c1314acd9dde43141d290c29587569c4304aad955a06f23c2c01f0f092aeea2483e09573334407f808a956b033c6ef4437886e10d48824ab1a12e10cc84f4aaf81fa496a3bfd39504fd02c6058913f1d9103560ab877f01aa08f22e1c5c3042a177a556c1cd0c791dfe356877e95571a2436286fd22b52aa61638fc087072fd4210437386e60e0c4464aa798ba15246454a8b956a2a2a53ccaa714da151453c4aa78a86554a551c31d1cf928d651d8549147d28ae10889c0944b084450d4a218d421a245e982f8940b26441b3899293fb08444c4477f858e1dfa333c15903a6199c94e49fba8920f9a45ec4f7117a0df609c837d0fa127b6647854918c127a6272942e80cb153403249e7974615245dc49e18c4e08448d749dd95462a3244bc9fd112d197632e841c938743c416a49ab82021082198c33117e91bb605786ec85f72c049ac82fa92d70d941b18b8a90130074018838d101105461988150917b) (ReplayFast.packedGroup 6 0x333402483fb138506ee27b80a1213606ec27d80a1213612cc84a834b091e011c0528b571db6010c86987270f760b5484b434b8742425a0ddc4b3212a04a41fb83f92311028602380a5014210ac1f081bb08ea47c484f8471104e0a8ca0384fb174e1f520ddc42b07c242641cf90950696123c76181bb1ece01241fa83690f72493448f909687c30284052843908ea0f8427b909c87c3028421c842b09b62ebc1f080370046222a215c3b90142029484b84b3213a12d403080471b6e36e45b18ab511f242646ba937f1ece047c0438eda824709844e540a1814236e409143e58e5e0596610814f835e3d9a091c1b11b99047e1d5811b869e10b4a388c208143157c36b811a808f02940ae81231db6028435881cf03d636e4023909b0142048c76d909d02ca3e9c0d88db70b55028608f8f6702463b6c01e80e900ce023c023909b02ba194432d90a1211e0a3418080a10e624b9466f81bf029e427a180c25704b609848468c9f20b1048e023909b078e048a08fc1b5036e011c84d811b9b6e36e46ba4047808e057405281af1f4e046c76d815f2002073c0f58047035e3e9c08d8edb02ca42740da81b71b6e36e46ab411b8bd2011e02390950602046c0e6903303a6427c0708f67088e425c30a811f21320d449bc4301808e42540ae80a510e5047e1f88ad48237047c023909502ba029408d86b110e63b6a08dc047212a046c08f900102ba36dc6dc8dad1db6057c7d38e770c79047e7b381cf02ba0c0469c8fa7008a046c0ad802d0856007c0768447014a425c036811f213243a41cf80850c29047e0e7815d1a723e9c0228c872066056c01980a507ca424c0e18313211a0a6c08f43e5839e056c016829f10be14341f286a50e0217c2180cf67008e425408d84cb1f4e0114076808f088e05740528db710e63b6c0338165213a130c26390970c2a427c55890e9213202741a885350902424c18081cb0522018c4068573262514d67b38fa7008a1ab40e7815d014a36dc6dc829b1102081422085350a1a33a491c4535a126072c08f44cb8236011c84a8f6702ba02946db887309160fbc04e90991db603b4223931b0e6a4ab484b8615123d122e76d803d088e0d4484c90970c2a43a21f7c06109020c0208dc047212a3d9c0ae80a510e63b6c01e83ef213a0ecc0b28fa70236114e496909921d2425a08dc0a502ba011c84a88731db60fbc84e81651f4e1ac43a886ad022a0ecc7b3803d212e43a484c811b085f027484b8db71b72133c459842f07d63d921f7c0a502ba011c84a8873088e18547b380a502ba011c84a88731db600f484783ef20b215b49a78da687df011c84a83ef21320d4403183bd0bba086c1c58f5928190fbe7b380a502ba011c84a88731db600f41f884250135033608a8e68813703b48a680a2808f05740528047073e0ebc0458eda808f3d9c0ae8db7008e0334240809a819b10ac1fd80ed229a36c204dd0930132026c81983132119011e2298edb211e3d9c06683fb0e6a1f7c416804719b2095c12d905907de4282066d2ad0199114e2298f6682470574091445382ba029404583c90c924272215c42b08524284454909e88a30fec29a412799a23d9a091c0a50115047e047824f202e095c85080a105324af2052c0a50ddd04661fd84511b6103de92680cd999a425a052c0a5212a041484d909701a2033406787f51ece0fec22940a5820a426c05280e7884e425a052c127020a426c06680a501ce42742639097200203dc07e8edb178e464c2d18d3720664c040f28581160503de0ae8dad02ba049c76d815f1f4e046473440e7814a049c26d80fd1db6039c358816505de1d447d340e7814a3b6c093848b01a2033406787f51ece3084392927501ce400469b90332602160485140e7824e0bbc08f81e51bdd029609386830cf21a1424581052136034406780c91b6e36e484980f71ece03f443e8edb211e0a2c265909d01ce070c81990970b4e3084392924d014a247c1a390990c82048c1f5842e8b4f05940cf8fa681cf3b6c01e808f0916039c62044cba126032406880cf10fa423c14580f71ece03f476d803d011e122c07384c72002071c62041278b4e049c84e81052136132c84a85ff0c9322c484b45ff8c92032406886ef019e21f484780fd1db6122c2ff89128997192406480d10dde033c43e908f01fa3b6c24584cb0e86244a265c6490192034437780cf10fa03f476d8127213a041484d8db71b721ac40b28fa7022a13342658cff116610bc84b46498dde041484d83eb0e65049e07e80f71ece041484d90970dde122c06880cd019e03246db8db90b4621f43a0842f08a642541de81270bba4264176858d0a2e358a229c1052136039c22987df255a3332217d08f20b210bc9a78046824f0d441de85a300c617749f0864905da12a41c58969098e46ec093474187d61bbc07b8f67020a426c399c3f121320fec7b290948ddf425c06680cf01a2427c3fa8f670e66426437787408e270ef4389474384ae098412d9059211a018c6964741819a033c06887f51ece040c84785ff019a033c068810521361fd47b380fd1db610a424580e7229a20b2399c1052136040c84780cd019e03443fa8f6701fa3b6c24587331d1638f2399c0cf0bff095c130825b0bfe4162377c105213603441f583fb297a4252217cedb085e41622ffd1ef2119))))) (q (q (q (ReplayFast.packedGroup 6 0x427c0048fa70a66001c8af9095093a0d24a2e8e7f09e60db421a85ee80fb002403e9095016a001a03ed097213a039c08c900100123e9c023849d06920e8c03e82d50136001ca2e843507b5046684e80091f4e011c052816f010a015c84a84bb2231039e1e380068137127402287c30f8e1eec3f8836909e2152c1ff859880fb248c8ca897c802b3b6c074909d213200247d38edb007e011c00a856f2135005684e80091f4e3b6c01f8047014a10e400a809b08ea0e7c03e8725249a0ee484e909512fa425a04dc0091f4e00fc02383eb081210147b390950762018200acedb002a163c84e80091f4e00fc02390950762127423d40159db6005482c8047014a196c2348651211e4284077828d1fc21cb43c592b905723d9c12b9392802b0ee400480a500c617742318469002a0e1c4038d8b0906193c25c4015882211d42ac8386800f426c07680091f4e01140238119213a001c84a83ad093a36c42288735002a1d2a003c119213a426c07680091f4e011404f8047212e0e9c213809b07d60fc484c809d06a2039c296864103fe3f9481984b90a2e051c76d80cd000d051e1a88057248a3692073d09b212e109c84e83a7008e029484f85931c02115c76d87db159e039c8004119a13600247d380450232425c0a38cad2129051e21383fb0742026a08cd09b00123e9c02280471db6383484a861500c20fc40539098822f045c0048e9b0012051c02e840d06a218241c74117814a10349c9831d077a4adc20d84f9095e2b2a053c3bd014e426c21c84050c9d029e0538edb023213ec6d640a781da045c84b842700123e9c0228351008e2f1c03e87630e4a1c9c397924d259a1f841ca801502ca4004263909f014e40cc0e2944f0146145c1f594a6814f0d4484b811701da011c0048fa7008a01f439787e1084e1c949268395002a059480081d5098e427c261806d011e02740528173190e05fc22080e5014e0a14062909282ff425c213804700123e9c02280ed00fa1c94036808f214205fc8498299018905fe02380091f4e0114076807d0e5e1f843948db71b72120417b908f0bb237b478c82ed0ad227920b2c047178e464c2138d3710de40cc84f93fd0c81051e74d92b682334adc7b380ed06a2425c21380a500ae0214656816f008e029480084d704460a145bb888f2065045e2239097074e1854656909c821306847b340cd80123e9c08687250e4e031c9668195014a07140e1909f212610fc444885f0199039e0b78872816b0d4402b83bb1d31016628b915e809325f49128d82801336e46db800900923d9c0528059016a01247b38009037236dc6dc827c816b24fc05a40cda11a214c847404999ba3b6c01e8049212a0024023819f0c32033484d848b0c2a01841f583f107ce4262066c0470b5a457c84e9099023e425a050d0a1051a423a024c04901d20592024c0090b1e0294024909d01420a8c0c0909b212e0e7c21381188143011c76d8e0d0b5a426a024c0a50142400406684db0092002402383b100c238340a383eb2136426421c85a50ea21ab483084ce819b067476d40a1801203343e380a1212d033602383e0814325d44be909b0b4a427a030cc2101d23812004c06100120e7c02380a11ece0f1c32d8edb211e0c0441b40a180c236dc6dc8d8e80c3042484a909b0142018480080e7019901860308115022d033684b80cd03820d2a066c0cd213a426c004839f008e465c09d872519ba0de476d413ba49a49d41ca801525e1045e0b4813a82130d2c84d81172002011c0849096822f02940ce81171db503360048505019904266b78ccc819b426c004839f02fe42541df909b1db603c484b8047035e067c7b39033007a30843928727018e4b34051931b07d6426473480cd021240040e08acf032a3fc484f417f822e059666e8eda822f011c0d781ba801308dc08b817f0012425405281811db6425c0b28725249a372455881d303d505960238164846f045c05281810012501a0ddce0d1ecd06060c08b5682d702941f583f516c62ad447c9098829f244449084df122d045e05093b1213a537c004909502d63b6c1d8811705da0364a7541178252028400493b102d6425484e8edb0762045c0a78abf0c462364603414f8012425484e816b1db60ec49d88257063a3b6c0238acb106e06dc7b34117841e4622004c009022e02848ba850720f9002684b8047213a06ec76d83ab029e08dc84d842701e200249b183e480130fac84b80a1008e247c1ca909900124adc03e8e051ecd08de0238413080a3d9c08f9098829f425c050804716560d4484c811f029d06ee03080a5010d045e84b80a1008e045408b91a1200240cc69b9193037642741fc872b008e0eac5e38c212136104c7b341bb81421e148ba8db71b721a7c2ec95a882d7029471640a1a12e08dc0dd909d0142426c24780471b6e0e9c23e83f7022a05ac2c9909f233206bc0b48751099a3b6c7b3888705aa00f408f909508a642641f7842e87ef028484d823720020fdc1fcd1991db50fde0238bc707c3464c69b834b833e40ca0b5c1bb213a028484d83a7046e123c02389df09e205ac3f88bc71db508de1cf81bb213a028484d848f008e02946db847d0f3e425c6b98139026a1f3c439836f1db62f1c8c987f109e2164c84f81af03a6067c7b39033023e34dc84c9001013a0f9c2e6823685ab) (q (ReplayFast.packedGroup 6 0x4245258a570c42296408382ed14a6296c2dc869123ce4d24420883f06ba30341964117a17a294c2a580a714a104260848a51022e296c05382ec822f296408b826914a602cc348810914a23a941ae934914ad045e0848a5114b22834053955114a504262c78a59022e157c08c85fd06fe295434986b3108220fc8e891c9021104665288013023213b45f8898e8233046451b411794b228dc5288a4d041e137c7a781170233294c58d86ed1419045e1348a0d0c46295a085c61f0655042616587e3041216d405a40f7895e0e1a076c5911d9d039e23e88bc809b08442dc862304920b2c7d88d7f0f261e34026873f103a4b9c13382650c2e186c18a80eb07ea0a6421881c3257d033657390ad18ed031ea2a808b110a26aa05ad283020d02a6658859a814f02a430386090bba029c2ad8ea5036a2b2a053c55d014e19443038ce90e15029e303870b014e1a2c18e8782814f02a438380b50cbe182447685dd0c0e1a2c1ee86450f06191c7e181b503ce0c440538ad3121a078a05ac0cd01521c1c2c785dd0c1223b49aa86530bfa3da44db80c71d7209cc71b860707ba1bdca2680b500262b4c24d8bd6819b02a4383858f0bba182447693550ca617f47b489b7018e3ae41398df51f85031e363814524824efc5918c750f82293c3e589612a160fec65c83d5012603b40358f9a8177256442e8930816b079c17d40a98c0e18240548ce9005102a638586470c8a02a408393c303c502a638586450c8e23540f140a78bba0c4424d40a58622142204dc6ad173101f65048211145901cea9d8a9480b3174c6c9405193fa2662024c78502b5011e6198e4117e9011661986ff0cbe0cc4a26402d852e2ae200dcca91d5609ea00aca1d153a174c6344009805a00cc2464007a12e006c0038009002a0f1c08c401582de3992004c0070036073c84b8edb00120eac179909c801300247d38007002a426484b80471b6e36e408d891f1ece4d8c3978b2701de026a003c045000e3d9c0da81b70342006c84b839f0c2a046493d91fc808b001c7b3909b0036012407880448093005484c9097123e4d8c39780071ece006c0048fa7008e2c9c022c75f1db5006e02880091f4e400408580152132425c1a7842d00da025402c875327364b3466a83d30036427c290903303423d9c02280a301d602a4386908f04ae07b412394c72119006e02880590ea64b3400d804880c3110c0c8401b80c2006c819406180123e9c04c81a111523d9c847804501d6028a00dc1d3014a006c846831321260ab46a64049a12e005484c834f085a40040288061073a01643a9939b07a616f466a891f073e012405290a10bce183c19b905900e60dac819407380da005484c809500123e9c085834f00961c340048fa700964b340d08f67041602a202cc0152132425c800805100c2247c1cf834f085a01240048fa7021601b404a8047014a3c8c4378d3721ae0b4c84f903321260cdc82c804b00b20f4c3e9870f03e24bb48464059814a02643f9801500b101860048fa70216005484c834f085a011c05287c30f8e4e6c8c983d31e4621bc69b90d705a6427c819909301321fcc02cd2ed280901268009097002a42640048fa7008e3b6c01f804900e6247a024c05900123e9c76d803f00a2400408580152132425c1a7842d00da0254023839f0c2a19448508049213e07244378d970ea61d6c0f6939b26c60f4c1ce94050c6248d407780e9211e3d9c13694c68093011c0528db71b72028420984111aea01247b380e916ee068c819405980123e9c76d9001002a426484b842d008e01f484a405180123e9c80080152132425c216804700b2426c030909507ea3d9c0288edb00fb501c0268dc900e71f1c9b191930e5e01cc44c405180123e9c0858015213210b4023805103424604819909d03820e8c6c1813b0e8d0186800805921360fac84b80a500c23d9c03e8edb195a0eec26b80a18b4a47c203ec0152132011c03e811f213901f607480091f4e042c00a9099085a025402380a5076e16b48f8909f0392012491a4061a002016484d8db71b7235e202cc3eb00123e9c08580152132425c1a7806d012a011c05283f107da3d9c84a9393034240cc0e0805901e203cc76d908f195a09b413a909d211a41648cb81f11b2d01660e080091f4e042c84b8015213201643a9928924aa076c0ca82850a42427c0e987f5088642841468293211e09b48464059838200247d380471131012632d86510141005600a80591ece012421c84090786193a024d09b0092425400a804700fa1c948698edb030e018203ec04901ee4252030c12700b300540308059000d018676d80091f4e012484a804d002a011c00385ad280e01841e1816a80b3061c7324049802a045c0538f66802b01f484f909d212e00247d380592066043400a8f67008e012408b90948137390c847407d801200547b3807d081a42547d38059206604341f58047213a360c3a787bf11fe425a03ec07d212a07fc21f80091f4e0164819810d002a3d9c84e80471b6e36e46c18747018e06dc99e857f06b2145c0ca80bb0382070c3a4900121263b6c17b865480fb005408b8f6680b3042400ad09d013a00247d3804700fa3b6c07490970756308400a903305d6033400380592129005603e8edb008e427484b83ab18421cac3f887270f761c9492683cd002a) (ReplayFast.packedGroup 6 0x7ac31e80cf0151059636a82c517e20c7423e816481ff0b1c162831d0efa03fc01c4165858606bc0d080a481ff1b545f880ff2a720c4207fc2c500621b5407382c70cfe1ab407f837113d612cc1aa40ff8daa2fc4a488310817720ec14140a58a4656bca654085a8aa03fc0424087810e075408286c50d16053c2ec95c1017630cc30480870bba27ac303810703aa2e9c07e8a59113e1454052414f8c0e059430488ed1866021c0a781650d4e39040ea80bb0352310c1038b61174e4cf444f817e840f2e9c37f831d1076170c05582988353181c043816502ae2e9c05d81a90c12054c14b814f02ff0c440bf41a98d4e1a2c1038fc3267a0bbc10a417f810e182424d8209017617f43628de702fe06a41e0862904da083c112426d88fa1f4409c830a83531704a86417f8936523c42d886717ad0596043814f174e1bfc30486a70bbe181c340816513e63e1c379826d0cbd059635385df0d06181c61985fd173208f49c08694829f021c08281d48177021c0ea80ad010e30cc7208bf503aa2e9c37f86c50d16160c8ec85d906e623d411a40a99a1609fa043c8cf0e4222ec04380a90bfa24bc45b847905ae232a054c60711a9021e390860902ca021c30385fd02fe02ec4b9895d12722484200852912922fc444e40878dfe021c1cd94ce810f245418e93d90562032400e8609010e025c01782c3174e11d437f86a70d8a1a2c2ed85dd0ca61bdc37a831f03520b7c34384c10152248447e83430f5e053a0bfc98302fe216a05dc165020e08249968693017503ee32d80fa857f349c69486de85471aa428e4299854a09fa149c595252909d69e58f2e80d701ac7e7405585060154466427380a615c2136c85f128d09963b889c8849b033c125c57b03c5091e380857d1315090e45680e50dee0a7c32f423788fa18ea117c6c10af233a432887608447194c764829f062d088637e80cf16d60afc323865f0b3e182c8f8420d986231c46498ad71929082e7c88e5c83ff16dc4f041ed859a04a4795834483c3157412541d5974e390417041c1a2ba216c36582b104121eac5a4827a83773544083418989d6139453640b5838205040c489a1032202d44c8854b0a8e265c2878994816b06244d0814110ea1e1c0c489a10322050434e86fd0382150436480b51332265c2a18995155611fc4c48051133a16e4a3387a5104203320c4c1410382150405a899903aa06ec4c88601133a266c0f089970a8626540c4898c83c318b4285846910720b3c2b293f48377050438181d5038202d42a58547132e265436392cb216604a402881ba83ab26740e089930a9a264405a899902821a2410787050a8a2654363915b00a225fa0a0c1c10d9202d44cc899f03c2136c0a089a10d22471c4208811103e07544c9854d1322267477c832b00a107560f084db133e05044d091c71082207c408869103821b2405a899909ee036477c8051133a55e419589908283267c0e086c9016a266436281910d1a3be4104805103aa11fc35a89970a961a940a0899083c3267c0e086c9016a26644ce85b91df2082402881e113421a448f39349108220fc1ae881f03da113c50241ed83821b2460641e1816a26640e086c9133e3be4028899d032216740eac1910d8a07044ca85430a8e0c744cb89910e0237320c8c1c11326083c2a28190838302d44cc88750382264431281d509b607b40f0899f048615741258f95134107b605a89990382264431281e1133e3e544d08b3100a242f20f0c60b016a26640e0899101b20d8c0f041d5816a07040ea87030c16146c0e08991016a26640ea860b01b218941ec899283c3378c4ce41d5933e070405a8999132218947a889a110b6014436286ff2166264c502866283770b449e580b5133218942eb92db06c606ea0e0c0b5133226340e0899f1636262437681c1133e02d44cc8b1b131202cc18e856303aa04a4aa781bd1326090c0c7849d1bc607a4991827c83ab02d44cc81d52311071619286748383070405a8999038a075630f899c838b26844c683251a21070605a89991556262402881e08377266c30280d8816b029c30381bb016a1cf462c80d8816b267c0dd86b71082474405a899f045e4f8c10481290306041a05ac693133616fc79580b48377267c0dd81070412090c2fe899b0d26373a0ddc99f0486083c13489890bfa266c9ed86231339064635a89948303189ca4c929482ff08240834009803e00220bbc6c70e3904fe0bb813e82df0d4c254416b83a2199a050c1050141059625b820e82931aa43754147829233aa0a2c48709a904ee30f82da824f0c74106411f873e1e6208dc06304410466270824d06ce402a06cc0d90236263a06cca37023203640848507060a33b408f411b946e036408488af023611ac08f411b946e0364528811b023f0c9452d411b946e0464084869f115e1b1437e82ed095629342b0949109f227c208cca3714460c8406cc11b144603640848119131e28dc8dc820f149a181c3008a5314aa01945258675141a189c495411b821204642fa898e8233042408d8a4d0ac213e423e84b90252046208dc12d0233547451b40d9946e03640f3898e81b3036408488af08d6296c0d892a3149a045e096891a81b30424457846b14b60364084815d2a324a8c526812d100a558a084c119041204245258a570c42296408b885a8233))) (q (ReplayFast.packedGroup 6 0x35a405981772166083c048809302fe04e46eb892882ff02440498dd7124905de0a286fd010635a404880950c0e254c91387a921661fe42958940828b0c7473e80831ad21c0c8598091012a051409ac963026a25320a2c31d1cfa020c6b487032166083c059817724e6051449488510c4a181c4a94177812202540498903129e29b4806831882cb077c29d40e193de1a2434f91d509b22aec0708ce4810706b4041411d8aba0474041c0830f91055e80290a523d5020e04a808f01261b1c6b4808319e2055c68140839ad22cb436380b302ca2c0412a808301c64cf20b2cd69241a02540498d431bd24e3c6b08df0823b023c049811d1ad24c644c0411daac6079c0b2811d0122024c0bf817711b905fe2ae880282ef3ec410880a711810596047809310f2489c3d3873f04ce029c44a4157a14a05da0a2c091012a1fec75e4139812a024409ac7fb0a550476096927e822702045834111864e344207fc35d06ce1f3c57640fd8d1a14544f18e2280ef01dc06c4039810a0c7423e8561237200e407f92a301fa1aa44c3852309b103f6598847d01fe1f4401c8561063a06f4059814b06ba4a8c06d808500262a64a478111136203f207fc11d063a02942b091b9233203fc09480db16620214346830f0026044c19a877121da3bec1d98d7521d504765988085066a12cc05291b9233204a406d8b31010a0c3c009877121ca3bec08983a521cd044e5c38c0b095a2ce207fc0db23722cc4042830f00261dc44a840dba3721584042847d09f21a7c31d95388073036c8dc80a5010a00e41608b57060e200432c90b28073036c0d3831d050604e409a809901a200e413f808525da03fc38180a50ac22b2c23240ffa16605dc04140db810a2cc405280db0ac246e4951831d022203fc0598aad0e3e3dd4a0641118ac254e4052831d159503fe2b091b908fa1f4495180a5063a0e2c0f59277155a1b9a06dc5612a72004c8dc830f254611f43e895610046044c1ba95a70e3e21840e691fd0676099406d40fda1aa0832073c4fb106620aa05dc31d174e02ea068d3690505029618e80a504de182c06887cf06f613dc042847d2ac22cc40948013177e2dc42568c9481a3182c27b879f08fa034407395610252154c07f40e789ee4a9c3e7879f033e052a068c085002502be1848ad314cd02968dc84f7010a19cc23e867f0cf608dc5c4408588fa029408e8085237202bc3cf84f70f9e0dbc06886c707ce020c07e86ad23fe55c403186ad01cd03f603186ad2792039e0ab8aaf035d0346042868d02fe02bc3e786ad08fa269a057c17f02221584057868d0d5a021423e81fb02fe49dc10f40afa37202140bf86ad08fa19ec36780af1652034482e84bc815f02148dc847d0d9e05fc14b8801015e41741729049097902be04291b908fa1b3c052817f015e00d414b80370d8e19ec36286ad063a17ec32990171ff609fc95184bd1122215c0d48bba815f11f436792770cf61a3407380d127e202bc27a89c502c90346363867b0d5a03449a5880116520b941748b5a81cf1b3c33d86ad08fa0ff425e80af20ba2ca2057c6c70d8a1ab448c93f117fa3f445dd8297035102168dc817f014a1ab423e868d015e039c598808481cf00bc04b89bf0da21a1a042c0af010a1f3c1b7847d06fa039c09a811d0d5a1a3401c80fd273208041888b81100103f623e808509ee504408e80a50d5a55c4042879f0f9e3d9423e837d06de039c09a803909ee047405286ad0d1a056407e82050d5a2e6491f8e2681fb06bc04194130339039e27b8e9a815f021427b879f014a1ab423e93c90ef6055c057867b0d8e2e24a8581a901fa0672057c08508fa1a3447080e702fe3782042c085023a0c7423e80af0d9e12f40a2828322a6313a0a2d455189d02be0a280a508fa1a3497a831d010a05fc0578dc504f606640f5c5550fa1066618e86591b9902be18e93b7028a029477a85f308fa1a344708199087a02bc14d8b010d5a0c0c0ac8966815f0c74057828283331ab40ab8b01060505160bf8111823a1832042c139063a4edc356847d0d1a0214088814504021f920a2c1990d5a02940428ef518560c7423e868d09aa12c435f86de822302940428ef503320c74356868d028a12c436f81110d7e30aa088c31d010a029477a85c5006e3002042c199063a02140f583fd05a6257c591895b009e01a41018037068e0b0c0d38d690f8a213c08887530e1a07bc0f8896126b2293a101c6c70d8a1b3423e8203040e461c0418bfd00c232f41f442078d5a2eea101c8010d5a1364363867b0d5a461c04182e51ce617ea0f5c6ad08fa12cc26a41af8d8e06a41a88e3e83532004931808283330c7409c8085023a0c440ab831d276e05fc08e80a508fa1a3440081990c1905fe62c8561063a04745654165ab4a200208ec4f908fa52cc05286ad023a1b3433d86c7199205941b880b31c7e080a0b2c47d0d1a529c4e24149859a1e4c8c4881518cd047618e8561258102a6a85933d088202a207fd48f2311029616280a501fe13e427d84f7162e0c7408e80af0586017c43540ff88fa25ea054c2c705e21f9a052c0a50cfe42ca052c67f063a09bc18e80a50efa2232052c2c500622fc407f86830cfe0c743468165014a06bc05480df02b2074c0e88d0b05f205243bf40a58daa2fc407f831d08fa02940b581a10153) (q (ReplayFast.packedGroup 6 0x3012089c113010a1adc359869323ce052427481770c062c6458d8c9082ef294c58d8ada8293320c58d8b0c82271adc359869323ce1abca75860315e101ae35b86b30d26021c035811314da138c1768603150d044e04386b70d661a4c8f384df09d22f9c3018a7080d7021c35b84db08fa021403584e909da0bb43cf91b90f9e55841c4835d025239640a4406b810a021c3598693150a2c6c0894003800601aa0a2c003114d04960018124818b000c06241398006310209ac003080d00160018004824f000c384411d80063c5a084c003056d0416001880c81ff000c95940fb80061c52071cc3704922ba2070c3d10479006e750801a802f005ca3580e10302005c50940e18c0229f205ec2811dbd005e5558016816f1b0424d4017816e08bc00b40559dba015205bc0bd0d8a172c5d3831d27ba4b04110889f016d03067c682fe816f1b8418e8b31174e030472080b68183172c9ee86fd0d3a090c41d80ab824e02ac29240bd8dc202f404940bf873e030408280be81831a741178512817b0e7c05e40bf88ea47c47eb40bd974e02a443040178dc2024c1cf86fd0d3a1a2467680170ca24c2c2d0843b08ea0c7426089a901f5005e3708093073e172ca39838719da0e7c283831d002d02de5358093016e0d941078a830d3a259426d9514816f064454140a989fe15e424440939506024c05482ed0c162a02054c6090cfa2fba04ac6231375024e05b809305da2f3c08380a704122fa42a5885b0c422fb2049c093015208b4053846f12aa30740098c6f186618849968095178102a604980a90412041c60e8c63292e31bc310932d0d26180c63640a985961e5c42580a904761aca054c09300263f9c27684df0c1227d45f88c3e812702f458d826b01262cc4107932d1e9e02a411d40bd963608b4359884123a20b2c104801304d6024c3538c33127a092a05bc0b705da1e7c3ba8013017e083c05e80c109be3d3c0708afb0c4631ba070cb1b266503065768b1b187d02fe61986a708ce158c5928bf30af6093407240bd98c62c6c57c40b78c121abc08440a989be2cc4535409589ee128a049caff15be024c07f881a812716e42a58c7b04761792048c39f0051023e047825d04c23762047cd8d04b63642046c4a10702097483440838876271a038c20f10b5016e1288253019e5322026c0030099005e016849a801f188c20b400381c2000c04680170105000e001805b011a24cc0418013163625b44728071001d0236001808323d2208442188130d6e2ec426d835d011e49bc046408f8106000c8f4882110262ec41ae801310861adc26d91e7104a1fe40488095028a0ff447d813480b7000c04180130122025402d91e91042209442188130ff2479c35986b71762136c1ae8fa3011a05144a6852b09ce08b417a88a0811b0254049820f1ea5016e041800300b62c6c472896d011a038435b408d8106004c26f800e80b7020c9438841002f479c0a28984801f02144a24003801e000c1ee8976801f000c041800f1042210c8f386b312f21a4c09c400f8106000c00788c9002e04744bc4017810600463578216801f025404985bd0c3a186c4bc86230c4223a4134893a8013029c043400381c2020c35b83910106004c35986930d5e02dc00880c1017a02fc04880930006003c004903720760ba4188839d1fee05743ae40098106004c35b84db0011003e04180130d6e136c3598693001e002604686d30011003e041801305a6003c05f8091012a023c0498f55207a40c400b822b046240e481d903f06661dda001c08300261a9c9ac800300b6037c197890a80b727bc9ac82551a1600cc639830280074d6402d808300261acc34988c905a602a412887170006401c810400384ae003c00180bf01220254817903504621da43b740a981061acc34988c9016e030405e80bf01220254071864b02ae40d4090905280b7020c00986b30d262324353805b015207dc9ac8c9f249e405c580827101be038c485852f02af409c81040a98dfe02a2004c9ef0012243a054c0830d661a4c46486c501220254047809306ae02346b58f55207a09e48fb93e6811b020c00986b709b61a9c046405b8106004c359869311921adc26d86a70daa1a8c927805b011b27bc7308ad080b71b6404180130d661a4c46486a70d8a02340488095011e024c7aa903d00b6103c05489fa828b020c35b84db011a078209cc5fd119104d64b1852b129904768f380e1a50e2102041c8d3023a020a06dc12d14d9020e45580830122024c46b83190f4642fa041c08301b603845bd86fd0d8a1a2498140e18dfa1a7431940db81b65354070853303b222e2070d4d50dfa1a2486d81d71172068c31c40db81061bf434e8091012a024c06d86332079036e04180db0dfa1b1434481ab035a1b7a06dc6fd0d3a025404780930c663dba041c08301b60254047852f1a060c740d292c081b7036c0478083012604e45bd8cf115460c7442380e081b704e4551900726160514686815702724c2c5518083012202540478f5d1ebe3d5c37280db0269051655190048273074c5518083028a542c34f8689012a023c0498d031ede14bc8f593010a6200cc34381390b1a1bf41524139811e02540498f6f01c6110c38b813911910516555858d087e10ec9f641399f1608f47b54083810635a409c85570f9104e60a286fd0106) (ReplayFast.packedGroup 6 0x34623680030d121a3434586d9101203641d4811d0cda19a432880d1057a1624154814281a3194420980e9080a000c21d86890d1a14540ae84c701b20ea434587850aca047c2c68bfd03e6037c0df812101fe1a34107802b0d161b6c34480d1050609440be85d31126512c03940ff869e10b4345868901fe076a090c02b1c0639d46aa8d7d051a10d45bb411f882603a420286890d1a14540ae83eb0056145c08f8e031a0200f405187350e523f840688d9e823f1a2c344842d069e335407f87d2823b0fac001802b0cd219bc73c8e0b08d2101420980ef1cde342401e811d09aa3e1428b85f919a904760238f2c800719a43378003099d03f625f83b107563912036c2e70611000e07e806d036a000a07ec11d000501b6001806d0b5203f408ec6690cde0f0c26740fd8d161a2434680d9023e03f423485ad070e0474711411f8db21b6c369816902e604cc15f411d8762385a036c5a900061a24346806d018a334c2d683c30a2903fe956887b073903160158cb70db61a2434681e919420454a8b9317193a0a0c65582610922047c23780d880db32ec0bc816d22f1000e0628cbb018a073465281b719a6331c0368ccf19ae10a4079868902f2000c6618ccd255a0c3417382e901fe32fa001c1b7018a334c0e68ca502f2333c66b842901e61a2c344868d077a14541c387850b1e0fac93184550eda32fc3ed8caf0396000a062c1b700561a2c33486890d1a19bc03390870b52054c090811d073e0ea41d781d7070e1e141f584cf0332398c6ff851524c610a42c78e33018a115208ec0d90cd219bc26783bd0272386408e8e16827300ac344830d05ce04e47228dfd1ca238bc213828b0396049209cc02b008604747318dff1c6610a40e5828b02710476021834905c503fe01581cb023a03fc1458db2824300ac84386891cf239ec70f8e5b0866048406c83bd061a392c17382e91b9238e46e592ad0239048673d84331c3e00ac70390870d161a24346839f074a392c3c2876d24c6372c71c8289039621ec09041538b52054c0db81df01b2141479641df8b5219a433784cf02f20662062c7db051603120ebce451c960ea466140c38056381c65b80c31c05073609e85a881e700ac84380f3196d06f60598738836f136c62441ab80561a2c36d81f50355023e015808f19e6339c12c8cee836b1a2434685ad230506be0f48d22835306a470741ad9986331c6558277195d06a60158dfd1bfe364413b8db281d300ac07780e919e5013e0d48cc3009e32aa0d5cb3304350346031802b0d161b6c346821b08ca45ac1c7841301a106a602180411b3105ee1e4817b02990166345868904360162015c1a900562c8434483090d161a3410d8d930ba6445c03e80452ad601cc1938e12835319a4338868903520a7c14e8b98835300ac8d441a58a0a13220cfc68b0d1a1ff445a419d995e331c2f58cda8323064406c41999c3e06461d48e1883031a2c344860c82ef1534a9b41678026004442091d103d9021e0f380b4808b004c0228167010d01160228175863a4f74055cc33063a02aa022c167041e0044420817523a200244118ae315822a5c0bb88c709be01140bfc61f144a0b2a022c8df162205fc662863f063e15d4022417f961e0b5c23c89f715f505de58d8623152105d6008884102ce05d4004820f10462a5ca8081771636187c4d94177935e188c4ff41759866059c18e94cf015707545d38e41058202aa0b3c013002221040b38c330d4a15ec053831d27ba078a0b3c6b506364f0c32b89151045056e9e186b50fea2f2c22d408d8942023441e8f7282af468c35b415591260b2a073c0290dfe12640538029029239c453a80d915322a0423c86a501ce299c0aa878081cf0524053820f0dfe09a450e80e71539053ead3871081770f7405d85dd014e055c0a7801282af0f741348607017608240a480a7041e055442d40bb84d202ea00cc587003105565338621153902ee08386090c0e055446a831d00520a0c37f8653182202ea0aac6090c0e0c740db8aca82932cc40484131a78a0042089c31d005903d62c589d920cd039e2de8094815f30cc35380e51bea23ba048c0a7010e004c30388d50d4a11f405380870122181c05780e7237218ea073c4b3139902be23e9561014e021c184801301ce1a943048ba71f861bfc27d899f015e03d426381130df205546a540f5958631e40fe40af81ea399444280ae8227131c628815a812311f435286c50d1607ec5b08091117e1f42073c6c50dfe37341bf80a7010e2e9c0b3817501ce37ac0dc86bc8123017c36294ac80d74cac008c06b00221c1c35b84db0d661a3c35780910226156c2348839052a0aec2d983390aee1fd432182391062197c5cc8157197a19c40da827c8227044c0a4806b23ce024400880a70d6e136c098808127e605dc5ec8c090e762f9a0bbc4e31832317c2a88de2829301ac00880a70d6e479c52984ef03ce2802089c603012301ac00880a70e0e1acc34986610d6e479c6488c990c3e02441cf811306b6024c50183fd06ee0d7461a85472755044e0f3801081231acc34986b723ce30142718b1b18b6021458c406b8022029c35b84db0d661a4c33086b52ace2f742bc8d7b0a020bb441c8cf509de24d42e38be527550046357806b0226024403581130d661a4c8f3814900d6004408941498c12)))) (q (q (ReplayFast.packedGroup 6 0x110c315868b0db61a24346804527ce1194803827b15262a742e9853c802b000c00a85330cd219bc01789ef09a900be346800509fa00541e680030aca14cc1cf89690dc2024c3448505008a267c26d8a75025a1fa200ac003003600141cf856500561b4c017803d0076013c01f865f210e18ac03f872f0fc2027c12b801500c20f8c0598d9a802b00fc00a802b00060764369865f054e110c3fa403f800a005401e803b009e006c017800301320e7c015847308ce020c3288285007e016c12b8ead035100fe002839f005603a403083e31bfe366c0218cfc8077001400a802f00360e7c015868b0db64d7c10d936b04ae00ec02f8041078600fc6449172808300ac36987d70cbd00f6002801507721b64345868d00b200ac36980050772197c315802f00360e7c0018565007a37fc6e18d9b051201047568257016500f60158005077200bc84381a1000a0e7c03083e3007a01046734061803600141cf802b1c06371c6cf8d0105120104021c2611d5900be00a8245000a180c001802b0da61a34017835d0772197c31584430c220114021405988ca4d7c20e873880871a2c3448a9d11c62a4a017c0050d12006c3018ccb073e000c36c868d198600bc0d68cdb088619443088419199e01141f68a66805f0014663802b196e1a2c36d935f043632749b5825701d645a41fa805f0e6a066c65087bd199e23fc1e18cd2802b00ac34586db005e18ac00a80430436068413f40438006159401586db195609ec059403f805606bc7054015802a1b6c0028603000600bc030862b0aca00ac021827b007e02cc6c8403f807e018c02c403f807e00f40208ce7034e3462031c005073e32240d0808e80b3006c002839f1b7636bc1458d890082096475640438db600ac345868d00c6119410d81bd26d5005603380050036180c001802f00c218ac0c7839f0056010c02c90870796032c00a8dc31b7e372c6dd8dc7084e0a2c1f68109038e131c69f4015803600141cf80030aca1a2c33486710d12322412b821b002a02cc00981f9032d032e00283cb0036180c001802f00c20e7c0158e071bfe37f46fc8dd91c0636cc213828f07da04240e384c71a890166328802e808700fc021803d1a5e069c67d402f8006076404c80050036180c1cf802b0da61a24346865f077211cc04182af005e01143ac8c9722c20c2402180591bee001c12b8c88805f001401586d30cbe11bc001843b0786006c1cf86690cde163426a8517005e03440658dd91be636bc069c43515c1032e002802b0da6197c1e183b90036032c7248e751cde2df46e340d19cbe459465a8e18819700ac369865f000a0ee41cf834f123e1f0c9b1939b0e5e21147078e55008623aa017c01b198e332c6598cdb033a184c1eb401b800a0e7c00180d1087611cc237801b198e00bc06580d303b2020c4b483c50b1a0aac6658cb30a2e336c28c891e81a70014068846701a6477401b860301ba08fa069c02f000a0344237800308761b6433581d30b61032e36c866b0132027406985b0805f037400280d108e619a4369866f01ea180c065802f1346118200dc0dd000a03442338473000610ec1cf86690db61a2433780fd09aa07741e28603047e06ac00d802100664aecabd808f02ba20dc1848cf681fb00141e180d081e71a2406fc0130ee1037601586db000a180c9cc81ab04f603441e1846f0cd219bc26a81a505d2388c0cf805881a300141cf80030aca00ac34586db0da61a3432f86030e9a18ac89f8e81273209ec0108037016632ac6d18d911b3641bc6c68d9300ce109c14382e905ca34f46ca81c71ace042495683eb071e33346cc40b38d161a2434685d3008a02ca062c6f3055a0592061c3091c2502ce4a18072813f00141cf802b013e37f46448dbe813f00ac8438005073e030c6448dc705fa372a002c0c5000a036405983ab07620ecc04f84691cb5031600280d901660eac26d86690cde13540f4868d0d12278c698816d1c3102ce00280b301a2329406281e9194205b465d40d1827a3eec00240b3800a036466783a7198d00160028cbb000a334c66380d90166330c1d081b5199d02ce0c0800501661784345868d070e00ac65b80030da6104c02e80dd0cbe333c1c68ccb0886190c2fb80f3084a11946578cab026a06fc3fa40b38d1a1a2c1c383eb000a368464e802b196e1b6c65582831a820a241438caf198232ca002c0d90006159434586890d1a00141c380fd013e0ebc1d289011cb61684107815709a1027e06c868b0d1a0e1c00180a103ad001606c800501fa027c1d783a51cb606d470c409f81b203f4346800300561a240eb8dfd1c8a168407786510a2a3954263815d051a10d46a78b771aee00ac6fe86511caa0a341f5809f1b3235040d08cfa813f19440ae8003013e33ec0598e28813f0fac36c868b0da6027c4e5841f04ae25a429982a10df500161f5800300561a2c344868d000a397c6ff80d10b42104c28a8cfd02ba272c12b82610e8a366a068c0d10d1a396c8c2819081a3168c00140058d161a3436c880901b2000c1d4811d0b461a3434586d9101203641d4811d07d6000c01586890a2a131c0ae80d11c0e35640028e6b06a203749f08d050246368a002c0d9075200ac70386d30cbe0574345868d0db220241e6842d083a06042fb80df1b9606fc00240df8006110c32180ad01c9) (q (ReplayFast.packedGroup 6 0x36208ed15d01e500160028a9281cf001407340e3800a038a08bc0051531045600285d28223001410e410d800a5202085c0051ab904260028900820f00145894101800a308a07fc005291d03f6002893881f700144b940f5800a2ba2079c005172d03ae00288d481d3001457a40e5800a2b1a06ec005163d03560028c3a81a7001453340cb800a287204fc005148d02060028a3280b3001453a4053800a2a72026c563013d01163628098806b00140048d5c80331e7c306401585920162009c033003e00d406a4011937a00640724005809a00140088045152a005453784df238e2eac5204011800a013400a856100a62a540088a630a96275c5988ae2802301340028053152a290400a879f01b2004c27480110dda21044218a170f462a4431190b91bca063c785801680a7001402680150d5e46e40a08f211481013602686af02921c2a026c04513a900560098005002a01345208005118600445d5831b1529013605380158026004442091d1000a2a1451f804d0596082400a804517562a32026c005150a004c32e8010800b013401c8004809b004c0408005063a1abc026809903ce0c444008cd100a6467c141404d808a083c02680cb1f2a29dc4418a688197013402280cb0c4a29a2065c011009a172c5d589b481030824098404d82ce0012020c537002d00160658013002220fc020800516360134040861f17562c72040c0050196010458d88230026004441f804d23a220445e282cd163a2bdc24f8bb0809b1c6c5648ac51476208c3488d84800b2c6c04080410196204400280dd08460132002c0410102004c00888430196172c06e80d3002e379439b800481bb172c30f8ac1178a2c72069c811009a0d745d790af0319010600980111086032c40880450ac201049dd801701a6086422688da81a7025c018912b16360d745d888e68083004c02080cb23a205fc58d804501022044026835d28660752068c561013e11fc0c6835f03720e0a026cbb11629010600980111086032c8e885cb0d5e2b8c020890916da005c02682cc8083172c571804501021cdc02040cb9082004400940558a0e2e9c1cf86fd0d8a2cc418e93dd00b620ec5558055017e173a026c6b50252145c026804500260044247818d10820d7440891d10f460b2c0688b0518fe2ecc31190b918ee0c8c411818f021a0654065876507d6153a068c21117622c22026c96f19162c2c0268a928197052c0c640c5818a032c068825921060eac84240d1a1820eac56640cb818a0ec41d28acd04b24222062c0cb018a096477783a31dd9032e76882591dd5031676983a31dad030e0c983cb01b1000e0018d5e8167000c19e409f8006112204dc0030c710266001893e8127000c74f408f80063e5a041c0031ff101fe001915a80db000c981406b800656a2031c00322510186001820080bf000c6ba405b80061b7a02cc0030d0d008e01080230b91013e00186ad297e1a1a020cb1b15c900f637180fa805f126c06c4017947a0164020802f007a005c541946b009d016602d854100b1016e01e802f002e2a0c02081110c4a01642b18a5e80b300bc01e80171506010419382d30f920cd430582730f81010601780410bea28a2020c03d00b20104108900880b3284c01c80b50082045c535404f864e4d6a021c4eb01b101060178a83002e00f201fc325038100f6017860714f500be540803f005e2a0c0228149007a2d740088841103e1e8c5988afb00821bfc63782490c4616f418a8eb10c2d00f60178a81150601145988149163600f2020c02f15062a040228b310082020458d8afc808300fc0178a8315020114598814917522d7457d8c6d00223314420884b063e47443d187b518d60cfa01fca8105a6004a017ca81005e004a015c02b252900be5408041005e013c54080111082474416582cd041204a41a28107178a2ea2017c04f007e2a040088841103e2044348810b0086057401f8a81002221044088bb106ba187c2dc883f0d2230345e2802e808700fc30f805915021a440088841103e2044027810b00d6010c0f3947680b32a045e289ce809f010c55e404180221b8438595510081010e5e28a8080832eac5d4403f95022f145d6403d95fe2a0400980111082204457d8bb106ba16e48e886e1008a024ca0b8adf29420b32017ca81139e28ec2938b8c80570c9c3c8401b86ca036200ac1bb215e060a002cc7d16362c1a001c003000a00ac00d801509b6000c8cc814c805700ac3698d0e802b000c0178101078e000c0458185002a000a017c00500561b4c32f4005800a000c0c286890621006e3508002800b001400186690d1a19bc1e4801b09aa053408a8f70803705ec00140058ca2001470c4015830e388a002ce1f01b200141d08e16800b000c36c868b0d1a015c1c3838d06a23b7420e400380561b4c0028015000611bc27e865f07960ab44fc845e80070054002802b0cd21b4c344866f0006197c1e184d500da00ac65d8df70cd219bc002802b0da6197c1e184d5002a006c1cf80d11c56034c00340038006005436c8443018a1bcca094015802a006c33886890136030a00ac03d0006160415e8651005e001400a801b073e00ac33886890136458418490871c3e37dc6b88e191c36109414581c3024900f6334801b0ce21a245cc80f2807705c426a402f879a000c01586d30cbe) (ReplayFast.packedGroup 6 0x4a400786c50436062c4af8601015d003e055800f0c161c0c6e68828801f11f405480ab09f21b5c664804f109a02ac27c8085015a02a409486ad08fa002454880af099e0b442b2878d22922a549ea800f161d02be5488073222e003c58782cd064a18b468f878c801f0b3412487930b2e2074192800f0c02290a056c0ab29220d740548129010a00247f98a0b1236287a055c005015204a402985b9010a042c00493d101ca246c06e40a9aa72021423e84bd06ba0014029810d1afd025604a91088137006c00240118b6e00440ff401d803a1dca04bcf8321a2098483c4095a2261484823409180720452037c43900dd023e1da80d881030e8406c4079874a0362038c3a901b1018e1d780d880bf01e406c405d89ca036202ac4dd01b1013628b91ea802f14e400b40478a7e005a022c557002d00ee2428016806b1b1c00b40318e3e053a014c0090e1500762e585c6803300241ee4015801200a2008c6c927a1002600480151866006400886511b523b24985801d0ead0046004804d002a00643058edd0022181c37f8ae30ac6031c21093ed0ffe0d444824019809a005400880090c16181c02286ff15c6158c00c804710121ffca6740198d8a0024026860700222b8c42380150436182c06c869d0076011437f803511260064361830500a212ac54b95a700da06c495382348033002430580d9002a0244619869d0c0e00c43628019016602c4010816e8033002430580d9009a181c022821b006a224c008803b0dfe006434e8051095613e454b401980121b04026860700222b8c2b18b25002a05440f280ae8023005400486070062011437f86c50032004453690b3112605543c98815150a4b6c54340118012182c01d80450dfe1b1400887c9166215041cd80d90d3a02d40c48ab6802300ec00c8c330012182c06c869d0c0e1bfc362821b00aa29bc3ff88c3142e02d429484eb156e298c2a1801708fe004404180ad23521fdc360808c80ab002401d80191866182c06c869d0dfe1b1402a8a1111461ffc05a84eb0a522adc5078543108e011c00b847f01a248141ae8a1b079a38ec8d492b480ab30cc004869d008a1bfc04095570422083c2a585431fda005c1ae93bb01a2299201ac3df0d8203b200cc0090c0e05d401d8045091e083c004869d0c0e1bfc00f801909560e6c0284019808a123c03840098062011408b8015009a002400285b70032123c10780a9002a013401a401980aa00540268009000a00c402e8627003203a202ec04d002a002408a8031022e00540048045000a01542db91af0032083a02ac015009a00240028031022e041c02a86f101e9015600a804d001200c408b8045000a16dc08a92db235e20642a5879702a9013605d831d27ba02ac00a403b807600c408b86ff0d8a013405d807f1662001407980651475013600a803b0062045c0728009000a16dc313856a8077013459886c50dfe01fc30580d9007625ac18e809b002e28ec23c87c90a8200c4022801500aa33844f4839b13a101563f58815148617b451c403b809a2cc451d86ff063a026c00b860b0c0e1b143e4872300fe03640228bb3007613741b0844b210202fc2d789d2809b181c5208607222e01345609342809b00c4521403b81e6181c5c8402386c60362008c6a70b0a30cc008401f9126216a00ac05f0d3a1bfc01d8965002a13042018328802b017c34e803b12ca04dc26c80230062182c06c86070d8a1b0466f849b0112008400f80148047017c30580b70d3a181c01886c5011e1e141c680210592008c031403b80be1a7437f8507073200ec02f86ff0732061402f860b0d3a141c06080d90c0e1bfc19480550c66121c23b821b0aca025c05b8045017a0e3402e80950fee3a241d9821b041e1fdc74483ab009a224c26e8a970b3102f623b820b018a025205bc05f0d3a13e4050c47d1786259204bc22300bd00560118014812b284450d8a1512ae285a048c0b70185020610882cb0f261e3440e92e70199017e040877500bd0206018811700a616f40408091000a045408585d0810300c408b85bd008a1bfc10786a5012a032a02fc0d300be182401880e680bf00143128097022a017c040809f06421aaa04bc0050c4a00c49a1811680bf011437f86c52166083a026d0651ec6096c83640318dfe00c4026863f0cbd0136026860301423b7a018c6030c7e1bfc87d8ba7006217f43008005009a011407f8cc501b20ac418f80bd1076041c08a918d06c60472018c0d9009a011400e8031013a032406b84750e42005c30085fd01f6014c07e80050716112c892404d8dfe1b1403f8cc5012e0a7c02f863f0dfe01346fa8c2f21f608d204bc05f198a02f431f80450dfe1b1432f845d08da18042fe8871000a014c30f85b9012e373413f820f015304548d740978dfe18fc30080bd0cbe025c0758bf4812f1bfc31f86011866331418480bd0cbe117423688710bfa017c18e821b011a032a02fc63f0dfe1b142fe8601000a025c32f841500be014c48e831d0195025e04b8cc51dbe0a7c07c8588808b04846bd80a90d6a040435280a7000a042402280f500a616e430f86ff01c626e2084c0a90d6a005c02983cf0152014c053800517ba33a4084862b0a79042602980d90b961ad46748d7b002e18ac0228121021220bc10880f4824333a432386a5174e091c0ad411f8896))) (q (ReplayFast.packedGroup 6 0x1ecc3b58789067d005604383270c6a18dc34b801305b20ad42f182270bd604f4114856503920d043d887b323a220d43e682cd059611dc087804b0426134c3b384db012e49d408281271132017c1a6808e80271e743d98340801b28b48a18a408007026c00140079a66000a002c307000700240298059000a008c035809700060a5c0064003800a0064003802300d6025c009801500a23b3c83b90751cca020400140158032008c0358097001e0c7401688011dfa00bc04f801d0cb6024c36e4013800a008c04b8013001a008c03580970226008c0358e650006025c007942100f2036c08f808b019e0224010911528aa02a4127808c8027001400c802300d6025c00780131cca515402b40138046025c006c00d005d0016002801300320214003802300d6025c0078dad1cd20e1c6d0910b10020fac76780150e3e01b491c91a9047a093c7478ef11df60a446a040158046003c00c8097070e36841a24007804601ac04b800700ee02d2003c023012e001c038800d0005001e0118007098e00340029015004a01d4011806b012e0b4c001802f01e2010c7e4806300f5001e00c8037220e001c006c02300d600140b592e4800f001421b8fd1220a00940338075004601ac04b800f000600bc00380f101060e5c8858387013a00ec006801507d6016c7bf80310346433c0519043051a276a01bc02300d6194400384410e3e1932003c0051fa2441403a802300d6025c0078003005e0e5c1c38015098605640034015800a3f2407882d3202a018c68a8392800f00dc0268563008100160118097004601ac011800718ca001c01180050006006401c80148077102c07b4039839e003c02440378072011a019c0450149001e02c8023012e02b402980330012006402a8007006e2b8c027800f041e0cb4411907510c6224c03e91171ada00ec01f404f80320024011838700fe12cc05a833504c6215201bc019010a200412b90b3014a0e1c19681b320263bf44008fc702be21640368f7c800f014c0568033003200dc00380851002008c10d84651d52095c85980a50e260cb40228efd2026013c4db8f7d10b205740af93171f8d013e77e8009219a0a2407782b90f1600bc55a8b6300de0cec02790f321ea10b40a24037848208fc55a8d8b005d00ce2b183eb015a200400480a5066a00cc0018263015500ce0048335003202b44008023015e08fc0108033006e0254030816f04c6013a057c0090032086c04280ad0cb6001c19a880104c6432c83982891a8201b47bd40ad92e2008a055d0e700e23bea054c12d15b9013e0278efa814f002402a4005827e0012052c7c90009026e1828004812f140c00240958d720012043c69f00090216381800481071aec002407f8a220012030c06101c100c6081803080e7123c0f3820e80070014305800280d7141c0024003800a4ecc001405788b2015c3c2910b04664fb2001c0052762000ca8c8084800700140078e210d76000c03f867680070014001811b20f2181c02840439cd20e5c00286b90bb201aa001c00500e6000c0fe81b1005202940d98e210d76016a001c0050052003c7728003222201740218a6c800700140e7815d1dca1c7cad387f51f0618f4868800f041e1a7c0398f03005201dc02f8e21098602141ae86bb00320e1c1f5807f0146000c04187350e6241e404b90b70ed61de40f892ef1bc6084a039ce2102ba01cc02980052a321c7c7b68c1b03a21814510407382ba337431795191f9a40640b083c92221015604d8005012a021c54685490c0e182c54a80550036029c2228497006a1f24039409fa582001204ac005010e2a342b1804514d211e4014805511ee181c54a408780322a54054808714ee46e404f80b4810f021c00c8a950152025453440a9800a181c54a8087014e02ac0078a77025a02a401a8545231102ae546800f07e629da054c0050e0a01fca9d82cb0f2620540078a771fda4b6c00d86051535029e30f8a9e813f29a404a809b801e29da04ac62502ed0246002860714dd01e64428e651f8e3f340408fc880b3180400240539dca001201dc567007500fe002869f0aca1362014c60b0009008e9d88004803f189400f4005801e001200fc02321a90016002801f041e00a404a401f8052027c002820f00120c7408881c0800b016404f801f005200fc3c9879723a220543d886cb0a8a00d404c90ab014e001400494a301b900fe166812d03ce050200fc09f00b20024014801f063a014c1078091007e0d9c03c409186ba09a49bb809a807f00fc06a40538132079c01a81410a8a54da00fc0290152024400c8005003e079c0a0812d05a2548c029401f8052083c00f40a98a92025642d80918032045203cc0bb000900a601480050c3e014a031c0710e323f2201cc09515d601c488290430a4243fa00ac0151dfa01c487940158102018c77f400f8072005410d800e809f439403c90e6801f46e4007804f061e005400480df066a024483940a1809e00541fe835d254604a4050894b09ea02a4002800f23720a8c1668275022d02a600a804f0072041a052d0192222058c8cc8f02802b02840278014814318240278009014a045410d804f001e0c2419a80df20e5013e27c800f0d3e0282007c00f0c0e003c0278014810b43dc78180792201013e304800f8ac202b446180a9015652445f88085015a) (q (ReplayFast.packedGroup 4 0x1c007800914ed001e00380b5025a005400b86c90052006c79788170fda002a00bc007016a00a4096801b00ba129a003c007000600a400d80731bc628c2003c0290036029c149869b0b6e001c4088835176211e40098a1a800f000434d8863205a001c09d8a44800f021c00384772532133a005c01b094a002c253401580520172009c035006500360f7803c800b0164002815d001a0004521832700260ad416c83410f621e8c0a34011948600ac50c400d8002016451740018c5a00045188029002a003431680191522286c008812d001e29ca00ac0030169003600180b5001a00543168085002e1f0400c8a45152216dc33a80a5013242cc53280451512046453940178c5a0c9452240158006044a006c62d063e00a452280191522003433a8a6500ca007c539854b01422a22006ca252011000634b80010b6e001c043800d064e004c15a813d04520d042b287b1106a11dc269400d8c5a2912005c6c9092a124c13a82cc8003002c00c82d30dc20cd4193800104ae1a5c10d801505b2178c2f58017001a41fa00bc3270f41003619382d3262a009c006818f0f62096412f883528fa457423b851f0aca150400b40158f361e748e887a30f66009c16540018002002e00c8a40800318dc34b8327002a01a4000800b01720b74671879d0426) (ReplayFast.packedGroup 3 0x14801900b200040048003016a001400d800100ba04b40038013059a129c3c987950d9220543f684a50cca0e142ea4007825a01743f7400580022a3a001c0a700022a3c0018005000e000c0008a2f118a12b434c947b205a54c44328011025e04ac14488630026003423c85bb106900260078a70800f01645218001814e001c34b800100120064520800b10d228b2005c003016a04b400584c50dd1002e00c8325148100260078091000f003c00580070012000434b86e114ba189400a95650026151c3ee91f2802b003c51d80010d2e0aca005c00f0012000434b800714760714ab282b28013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41122 : (runProg 6 (evenMask 217) (s41122,get4 s41122 0) p41122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h96 h99 h107 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s41122 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3755,(R Z7217 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z4893,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1945,(R Z5698 u117 117),Z1945,Z1945⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6508 u99 99),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R Z166 u20 20),(R Z3998 u96 96),Z7535,(R Z166 u20 20)⟩,⟨(R Z1127 u118 118),(R (R Z5170 u20 20) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2117 121),Z5841,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z6700,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4432 u96 96),(R (R Z7749 u28 28) u99 99),(R u71 Z367 71)⟩,⟨Z1392,Z5290,Z1392,Z1392⟩,⟨(R u107 Z2275 107),Z6078,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3293 126),(R Z6842 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z587,Z4707,Z587,Z587⟩,⟨Z1756,(R Z5590 u96 96),Z1756,Z1756⟩,⟨(R u107 Z2439 107),Z6276,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3525,(R Z6995 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3805,(R Z7265 u99 99),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5089 u20 20) u84 84) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1976 u118 118),(R Z5728 u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u62 Z2780 62),(R Z6552 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z268 u14 14),Z4047,(R Z7596 u28 28),(R Z268 u14 14)⟩,⟨(R u71 Z1165 71),(R (R Z5192 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2157 u58 58),Z5958,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3048 121),(R Z6741 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4508,(R Z7799 u99 99),(R u65 Z428 65)⟩,⟨(R u29 Z1554 29),(R Z5431 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2310,Z6124,Z2310,Z2310⟩,⟨Z3339,(R Z6866 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z4767 u20 20) u84 84),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1819,(R (R Z5613 u96 96) u117 117),Z1819,Z1819⟩,⟨Z2485,Z6380,Z2485,Z2485⟩,⟨Z3589,Z7090,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R Z7353 u28 28),(R u1 Z38 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),Z5763,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2857 120),Z6592,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4167 u20 20) u84 84),(R Z7660 u99 99),(R u7 Z310 7)⟩,⟨(R u120 Z1224 120),(R Z5241 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2216 107),Z5996,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u116 Z3117 116),Z6771,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z499,Z4567,Z499,Z499⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5457,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2348,Z6184,Z2348,Z2348⟩,⟨Z3386,Z6893,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z4805,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 Z1860 116),(R (R Z5643 u96 96) u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2541 121),Z6420,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7123,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R Z7502 u28 28),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5141 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u120 Z2062 120),Z5788,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2939 57),(R Z6640 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4234,(R Z7714 u99 99),(R u71 Z331 71)⟩,⟨Z1369,Z5261,Z1369,Z1369⟩,⟨Z2255,Z6032,Z2255,Z2255⟩,⟨Z3211,Z6814,Z3211,Z3211⟩⟩,⟨⟨Z550,Z4646,Z550,Z550⟩,⟨Z1723,Z5486,Z1723,Z1723⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6230,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3443,(R Z6949 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4843,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1919,Z5667,Z1919,Z1919⟩,⟨Z2613,Z6460,Z2613,Z2613⟩,⟨Z3696,(R Z7153 u99 99),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3760,Z7234,(R u1 Z7 1)⟩,⟨Z864,(R (R Z5058 u20 20) u84 84),Z864,Z864⟩,⟨Z1954,(R Z5704 u117 117),Z1954,Z1954⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6516,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R Z191 u84 84),Z4006,(R Z7548 u99 99),(R Z191 u84 84)⟩,⟨(R u7 Z1135 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5846,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6717,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R Z4466 u96 96),(R Z7754 u28 28),Z387⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5294 u117 117),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2279,Z6086,Z2279,Z2279⟩,⟨Z3317,(R Z6847 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z591 80),(R (R Z4751 u20 20) u84 84),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1760,(R Z5597 u96 96),Z1760,Z1760⟩,⟨(R u107 Z2444 107),Z6350,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3547,(R Z7009 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3821,Z7283,(R u65 Z26 65)⟩,⟨Z935,(R (R Z5094 u20 20) u84 84),Z935,Z935⟩,⟨(R u7 Z1986 7),(R Z5734 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2792 62),(R Z6560 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z272 u14 14),(R (R (R Z4138 u20 20) u84 84) u96 96),Z7623,(R Z272 u14 14)⟩,⟨(R u71 Z1172 71),Z5212,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z5968,Z2164,Z2164⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6745,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z440,Z4523,Z7809,Z440⟩,⟨Z1563,(R Z5437 u96 96),Z1563,Z1563⟩,⟨(R Z2319 u61 61),(R Z6132 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3353,Z6875,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z684 78),Z4773,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1825,(R Z5626 u96 96),Z1825,Z1825⟩,⟨(R u80 Z2493 80),Z6392,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3595,Z7098,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R Z7358 u28 28),(R u1 Z42 1)⟩,⟨(R u29 Z1032 29),(R (R (R Z5126 u20 20) u84 84) u96 96),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2035,Z5769,Z2035,Z2035⟩,⟨Z2868,Z6606,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4171 u20 20) u84 84),Z7678,(R u71 Z318 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5246 u96 96),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2225 107),(R Z6004 u99 99),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u62 Z3191 62),Z6778,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z518 u43 43),Z4584,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1663 1),Z5462,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2360 62),(R Z6194 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3413,Z6897,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),Z4812,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1864 116),(R (R Z5649 u96 96) u117 117),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2556 u117 117),Z6428,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3649,(R (R Z7130 u28 28) u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R Z7512 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z5147 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u120 Z2070 120),Z5821,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2949 121),(R Z6652 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4251,(R Z7735 u28 28),(R u7 Z335 7)⟩,⟨Z1375,Z5266,Z1375,Z1375⟩,⟨Z2259,Z6048,Z2259,Z2259⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6819 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z573 80),Z4654,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1734,(R Z5490 u117 117),Z1734,Z1734⟩,⟨Z2411,Z6244,Z2411,Z2411⟩,⟨Z3489,(R Z6964 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z4853,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R Z1923 u117 117),Z5680,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2631,Z6472,Z2631,Z2631⟩,⟨Z3710,Z7158,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R Z7248 u28 28),(R u1 Z14 1)⟩,⟨(R u26 Z882 26),(R (R Z5063 u20 20) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1961,Z5711,Z1961,Z1961⟩,⟨Z2731,Z6532,Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4024,Z7584,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2140,Z5856,Z2140,Z2140⟩,⟨(R u57 Z3019 57),(R Z6724 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4476,(R Z7759 u28 28),(R u1 Z398 1)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5299 u117 117),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2284,Z6100,Z2284,Z2284⟩,⟨Z3322,(R Z6856 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4757 u20 20) u84 84),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1764,(R Z5602 u96 96),Z1764,Z1764⟩,⟨Z2455,Z6358,Z2455,Z2455⟩,⟨Z3566,Z7026,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7320,(R u65 Z30 65)⟩,⟨Z943,(R (R (R Z5098 u20 20) u84 84) u117 117),Z943,Z943⟩,⟨(R u7 Z1993 7),Z5741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2838,Z6572,Z2838,Z2838⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4146 u20 20) u84 84),Z7639,(R u78 Z291 78)⟩,⟨Z1182,Z5217,Z1182,Z1182⟩,⟨Z2175,Z5980,Z2175,Z2175⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6756,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),Z4536,(R Z7819 u99 99),(R Z462 u14 14)⟩,⟨Z1598,Z5443,Z1598,Z1598⟩,⟨Z2334,(R Z6142 u99 99),Z2334,Z2334⟩,⟨Z3372,Z6884,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4779,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1833,(R Z5631 u96 96),Z1833,Z1833⟩,⟨(R u80 Z2500 80),Z6404,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3615,Z7102,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R Z7370 u99 99),(R u65 Z62 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5131 u20 20) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2052,(R Z5775 u117 117),Z2052,Z2052⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6618,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4182 u20 20) u84 84),(R Z7692 u28 28),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5251,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6012,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3199 126),Z6798,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z525,Z4624,Z525,Z525⟩,⟨(R u65 Z1692 65),Z5467,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2377 126),(R Z6206 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,(R Z6910 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4831 u96 96),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1893,Z5656,Z1893,Z1893⟩,⟨(R (R Z2582 u52 52) u58 58),Z6436,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3663,(R Z7134 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3931,Z7518,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R Z5152 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2074,Z5826,Z2074,Z2074⟩,⟨(R u121 Z2953 121),Z6660,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4330,(R Z7740 u28 28),(R u7 Z341 7)⟩,⟨Z1381,Z5271,Z1381,Z1381⟩,⟨(R Z2264 u43 43),Z6056,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3256,(R Z6829 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u80 Z578 80),Z4666,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1743,Z5497,Z1743,Z1743⟩,⟨(R Z2427 u43 43),(R Z6254 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3501,Z6978,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),(R Z4864 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,Z5686,Z1928,Z1928⟩,⟨(R u116 Z2640 116),Z6484,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3729,Z7166,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R Z7252 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5068 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1971 u118 118),Z5716,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2743 u61 61),(R (R Z6542 u28 28) u99 99),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4034 u117 117),(R Z7591 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2147,(R Z5865 u117 117),Z2147,Z2147⟩,⟨(R u57 Z3031 57),Z6735,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4494,(R Z7767 u28 28),(R u65 Z421 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5306,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2297,Z6114,Z2297,Z2297⟩,⟨Z3327,Z6862,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4762 u20 20) u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1789 u43 43),(R Z5607 u96 96),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6370,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3572,Z7048,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,Z7335,(R u65 Z34 65)⟩,⟨Z961,(R (R (R Z5116 u20 20) u84 84) u96 96),Z961,Z961⟩,⟨(R u71 Z2007 71),(R Z5749 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2848 u56 56),Z6582,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4158 u20 20) u84 84),(R Z7648 u28 28),(R u7 Z303 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5236 u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2185,Z5988,Z2185,Z2185⟩,⟨(R u116 Z3105 116),Z6761,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u78 Z484 78),Z4548,Z7837,(R u78 Z484 78)⟩,⟨(R (R Z1603 u93 93) u96 96),Z5452,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2344,Z6168,Z2344,Z2344⟩,⟨Z3380,Z6889,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z695 78),(R Z4800 u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u116 Z1856 116),(R Z5636 u96 96),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2512 57),(R Z6412 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z7114,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R Z7491 u28 28),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5136 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z2056 u56 56),Z5781,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6632 u99 99),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4206,Z7701,(R u71 Z327 71)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5256,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6020,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 Z3205 126),Z6807,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4632,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1704 65),Z5472,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2386 126),Z6214,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R Z6925 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),Z4838,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1898,Z5662,Z1898,Z1898⟩,⟨(R u116 Z2589 116),Z6450,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3675,Z7146,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z159,Z3983,(R Z7526 u28 28),Z159⟩,⟨Z1119,(R (R Z5165 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R Z5834 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),Z6674,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4366,(R Z7744 u28 28),(R u71 Z363 71)⟩,⟨Z1388,Z5285,Z1388,Z1388⟩,⟨(R u107 Z2271 107),Z6068,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3260,Z6838,Z3260,Z3260⟩⟩,⟨⟨Z582,Z4691,Z582,Z582⟩,⟨Z1750,Z5502,Z1750,Z1750⟩,⟨(R u107 Z2433 107),Z6264,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3517,Z6988,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z845 65),Z4884,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1936,Z5692,Z1936,Z1936⟩,⟨(R u116 Z2648 116),Z6498,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3739,Z7179,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R Z7220 u99 99),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z4897,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1950,Z5700,Z1950,Z1950⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6510,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4000 u96 96),(R Z7539 u99 99),(R Z188 u84 84)⟩,⟨(R Z1128 u118 118),(R (R Z5171 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2119 121),Z5842,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z6706,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4443 u96 96),(R (R Z7750 u28 28) u99 99),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1393,Z5291,Z1393,Z1393⟩,⟨(R u107 Z2276 107),Z6080,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6843 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z588,(R Z4716 u117 117),Z588,Z588⟩,⟨Z1757,(R Z5591 u96 96),Z1757,Z1757⟩,⟨(R u107 Z2440 107),Z6280,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3531,(R Z6996 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3806,Z7268,(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5090 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,Z5730,Z1977,Z1977⟩,⟨(R u62 Z2781 62),(R Z6554 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4124 u20 20) u84 84),(R Z7605 u99 99),(R Z269 u14 14)⟩,⟨(R u71 Z1167 71),(R Z5209 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u58 58),Z5960,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3055 121),Z6742,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4510,(R Z7800 u99 99),(R u65 Z430 65)⟩,⟨(R u29 Z1556 29),(R Z5432 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2313,Z6126,Z2313,Z2313⟩,⟨Z3341,Z6870,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4769,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1820,(R Z5615 u96 96),Z1820,Z1820⟩,⟨(R u80 Z2487 80),Z6382,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3591,Z7095,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R (R Z7355 u28 28) u99 99),(R u1 Z39 1)⟩,⟨Z969,(R (R (R Z5122 u20 20) u84 84) u96 96),Z969,Z969⟩,⟨(R u71 Z2023 71),Z5766,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2858 120),Z6600,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4168 u20 20) u84 84),Z7663,(R u7 Z314 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5242 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u107 Z2219 107),Z5998,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3120,(R Z6772 u99 99),Z3120,Z3120⟩⟩,⟨⟨Z514,Z4570,Z514,Z514⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5458,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u62 Z2351 62),Z6188,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,(R Z6894 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z4806,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 Z1861 116),(R Z5645 u96 96),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2542 121),(R Z6422 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7124,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,Z7503,(R u65 Z71 65)⟩,⟨Z1089,(R (R Z5142 u20 20) u84 84),Z1089,Z1089⟩,⟨(R u120 Z2064 120),Z5817,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2940 57),(R Z6642 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4238 u117 117),Z7727,(R u71 Z332 71)⟩,⟨Z1370,Z5262,Z1370,Z1370⟩,⟨Z2256,Z6036,Z2256,Z2256⟩,⟨Z3229,Z6815,Z3229,Z3229⟩⟩,⟨⟨Z555,Z4647,Z555,Z555⟩,⟨Z1724,Z5487,Z1724,Z1724⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6232,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3446,(R Z6952 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4847,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R Z1920 u117 117),(R Z5668 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2626,Z6462,Z2626,Z2626⟩,⟨Z3703,(R Z7154 u99 99),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3762,(R Z7238 u28 28),(R u1 Z10 1)⟩,⟨(R u26 Z869 26),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1955,Z5707,Z1955,Z1955⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6518,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R Z192 u84 84),Z4010,Z7557,(R Z192 u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5176 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z5848 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6719,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4470,(R Z7755 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5296,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2280,Z6090,Z2280,Z2280⟩,⟨Z3318,Z6848,Z3318,Z3318⟩⟩,⟨⟨Z592,(R (R Z4753 u20 20) u84 84),Z592,Z592⟩,⟨Z1761,(R Z5598 u96 96),Z1761,Z1761⟩,⟨(R u107 Z2446 107),Z6352,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3550,(R Z7016 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,Z7287,(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R (R Z5095 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1987 7),Z5736,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,(R Z6566 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z4139 u20 20) u84 84) u96 96),Z7627,(R u78 Z287 78)⟩,⟨(R u71 Z1174 71),Z5214,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,Z5974,Z2166,Z2166⟩,⟨(R u121 Z3059 121),Z6747,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u26 Z450 26),Z4524,Z7812,(R u26 Z450 26)⟩,⟨(R u29 Z1566 29),(R Z5438 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2320 u61 61),Z6134,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3355,Z6878,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z686 78),Z4774,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1827,(R Z5627 u96 96),Z1827,Z1827⟩,⟨(R u80 Z2495 80),Z6398,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3596,Z7099,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R Z7359 u28 28),(R u1 Z43 1)⟩,⟨Z1046,(R (R Z5127 u20 20) u84 84),Z1046,Z1046⟩,⟨Z2041,(R Z5770 u117 117),Z2041,Z2041⟩,⟨Z2869,Z6610,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4172 u20 20) u84 84),(R Z7688 u28 28),(R u71 Z319 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5247,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2228 107),Z6006,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6794,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4586,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1666 1),Z5463,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2362 62),(R Z6196 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3415,Z6898,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R Z4826 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1866 u99 99),(R Z5652 u96 96),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2560,Z6430,Z2560,Z2560⟩,⟨Z3651,(R Z7131 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3895,Z7513,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,(R (R Z5149 u20 20) u84 84),Z1104,Z1104⟩,⟨Z2071,Z5822,Z2071,Z2071⟩,⟨(R u121 Z2950 121),Z6654,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4318 u96 96),(R Z7736 u28 28),(R u7 Z337 7)⟩,⟨Z1376,Z5267,Z1376,Z1376⟩,⟨Z2260,Z6050,Z2260,Z2260⟩,⟨(R (R Z3234 u61 61) u64 64),Z6821,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z574,(R Z4658 u117 117),Z574,Z574⟩,⟨Z1735,Z5492,Z1735,Z1735⟩,⟨Z2417,Z6246,Z2417,Z2417⟩,⟨Z3491,Z6965,Z3491,Z3491⟩⟩,⟨⟨(R (R u80 Z809 80) u96 96),Z4861,(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨Z1924,Z5681,Z1924,Z1924⟩,⟨Z2632,Z6476,Z2632,Z2632⟩,⟨Z3712,Z7159,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R Z7249 u28 28),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R (R Z5065 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1963,Z5712,Z1963,Z1963⟩,⟨Z2735,(R Z6534 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4026,(R Z7588 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2141,(R Z5858 u117 117),Z2141,Z2141⟩,⟨(R u57 Z3020 57),Z6727,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4482,(R Z7760 u28 28),(R u1 Z402 1)⟩,⟨(R u29 Z1461 29),Z5301,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2287,Z6102,Z2287,Z2287⟩,⟨Z3323,Z6858,Z3323,Z3323⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z4758 u20 20) u84 84),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1771,(R Z5603 u96 96),Z1771,Z1771⟩,⟨Z2459,(R Z6362 u28 28),Z2459,Z2459⟩,⟨Z3568,(R Z7043 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z7322 u28 28),(R u65 Z31 65)⟩,⟨Z954,(R (R Z5100 u20 20) u84 84),Z954,Z954⟩,⟨(R u7 Z1995 7),(R Z5743 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2839,(R Z6574 u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4150 u20 20) u84 84),(R Z7643 u28 28),(R u78 Z293 78)⟩,⟨Z1184,(R Z5218 u117 117),Z1184,Z1184⟩,⟨Z2177,Z5982,Z2177,Z2177⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6757 u99 99),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4539 u117 117),(R Z7823 u99 99),(R u78 Z467 78)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5444,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2336,(R Z6144 u99 99),Z2336,Z2336⟩,⟨Z3373,Z6885,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z4780 u117 117),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1836,(R Z5632 u96 96),Z1836,Z1836⟩,⟨Z2501,Z6406,Z2501,Z2501⟩,⟨Z3616,Z7106,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R Z7377 u99 99),(R u65 Z63 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5132 u20 20) u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2053 u56 56),Z5777,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6620,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4183 u20 20) u84 84),(R Z7693 u28 28),(R u71 Z324 71)⟩,⟨Z1341,Z5252,Z1341,Z1341⟩,⟨(R u107 Z2238 107),Z6014,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3200 126),(R Z6799 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4627,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z1694 65),Z5468,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2380 126),(R Z6208 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,Z6913,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4832 u96 96),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1894,Z5657,Z1894,Z1894⟩,⟨(R (R Z2584 u52 52) u58 58),Z6438,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3665,(R Z7136 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3978 u20 20) u84 84),(R Z7522 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1113,Z1113⟩,⟨(R u120 Z2075 120),Z5830,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2954 121),Z6664,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4342,(R (R Z7741 u28 28) u99 99),(R u7 Z344 7)⟩,⟨Z1384,(R Z5273 u117 117),Z1384,Z1384⟩,⟨(R Z2266 u43 43),Z6058,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3257,Z6831,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z579 80),Z4668,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1744,Z5498,Z1744,Z1744⟩,⟨(R u107 Z2428 107),(R Z6256 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3503,(R Z6982 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),Z4866,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1930,Z5687,Z1930,Z1930⟩,⟨(R u116 Z2643 116),Z6490,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3733,Z7167,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R Z7253 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1973 u118 118),Z5725,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2744 u61 61),(R Z6546 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4042,(R Z7592 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5186 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2149,(R Z5871 u117 117),Z2149,Z2149⟩,⟨(R u57 Z3033 57),Z6737,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4498 u117 117),Z7787,(R u65 Z422 65)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5308 u117 117),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2302,Z6118,Z2302,Z2302⟩,⟨Z3328,(R Z6863 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4763 u20 20) u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1790 u43 43),(R Z5609 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6374 u99 99),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3574,(R Z7061 u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3840,(R Z7336 u99 99),Z35⟩,⟨(R Z964 u84 84),(R (R (R Z5117 u20 20) u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2012 71),Z5752,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2849 u56 56),Z6584,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4160 u20 20) u84 84),(R Z7649 u28 28),(R u7 Z304 7)⟩,⟨(R Z1206 u56 56),(R Z5237 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2186,(R Z5990 u28 28),Z2186,Z2186⟩,⟨(R u116 Z3114 116),Z6763,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z490 u90 90),Z4551,Z7843,(R Z490 u90 90)⟩,⟨(R Z1604 u96 96),Z5453,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2345,Z6172,Z2345,Z2345⟩,⟨Z3382,Z6890,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z696 78),Z4801,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1857,(R Z5637 u96 96),Z1857,Z1857⟩,⟨(R u57 Z2515 57),Z6414,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3633,(R Z7118 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R Z7494 u99 99),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z5137 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2058,Z5782,Z2058,Z2058⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6634 u99 99),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4212,(R Z7705 u99 99),(R u71 Z328 71)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5257,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2242,Z6026,Z2242,Z2242⟩,⟨(R u126 Z3206 126),(R Z6808 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z540,(R Z4636 u117 117),Z540,Z540⟩,⟨(R Z1706 u99 99),Z5481,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2388 126),Z6216,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,Z6926,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),Z4839,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1899,Z5664,Z1899,Z1899⟩,⟨(R u116 Z2590 116),Z6452,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3689,Z7147,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3984,(R Z7527 u28 28),(R Z162 u20 20)⟩,⟨(R Z1124 u118 118),(R (R Z5166 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2105 u43 43),Z5837,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2958 121),Z6678,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4422 u96 96),(R Z7745 u28 28),(R u71 Z364 71)⟩,⟨Z1389,Z5286,Z1389,Z1389⟩,⟨(R u107 Z2272 107),Z6070,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3261,(R Z6839 u28 28),Z3261,Z3261⟩⟩,⟨⟨(R u80 Z583 80),(R Z4694 u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1752,(R Z5505 u117 117),Z1752,Z1752⟩,⟨Z2435,(R Z6268 u99 99),Z2435,Z2435⟩,⟨Z3519,(R Z6992 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z847 65),(R Z4885 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,Z5693,Z1937,Z1937⟩,⟨(R Z2665 u99 99),Z6500,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3741,Z7185,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,Z7223,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z4900 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z5701,Z1951,Z1951⟩,⟨(R u116 Z2700 116),Z6512,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z189,Z4002,Z7542,Z189⟩,⟨Z1129,(R (R Z5172 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5843 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2963 121),Z6708,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4456 u96 96) u117 117),(R (R Z7751 u28 28) u99 99),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1430,Z5292,Z1430,Z1430⟩,⟨(R u107 Z2277 107),Z6082,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3302 126),(R Z6844 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4719 u117 117),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1758,(R (R Z5594 u96 96) u117 117),Z1758,Z1758⟩,⟨Z2441,Z6284,Z2441,Z2441⟩,⟨Z3545,(R Z6997 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3808,(R Z7273 u99 99),(R u65 Z24 65)⟩,⟨Z917,(R (R Z5091 u20 20) u84 84),Z917,Z917⟩,⟨(R u7 Z1981 7),Z5731,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2789 62),(R Z6556 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z270,(R (R Z4130 u20 20) u84 84),(R Z7613 u99 99),Z270⟩,⟨(R u71 Z1169 71),Z5210,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2160 u58 58),Z5962,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6743,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4515,Z7803,(R u65 Z431 65)⟩,⟨(R u29 Z1557 29),(R Z5433 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2316 u61 61),Z6128,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3351,Z6871,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z4771 u96 96),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1822,(R Z5616 u96 96),Z1822,Z1822⟩,⟨(R u80 Z2489 80),Z6386,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3593,Z7096,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7356 u28 28),(R u1 Z40 1)⟩,⟨Z1023,(R (R (R (R Z5123 u20 20) u84 84) u96 96) u117 117),Z1023,Z1023⟩,⟨(R Z2024 u99 99),Z5767,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u120 Z2859 120),(R Z6602 u99 99),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4169 u20 20) u84 84),(R Z7669 u99 99),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R (R Z5243 u96 96) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2221 107),Z6000,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6775,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4575 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5459,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2354 62),Z6190,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,Z6895,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),Z4807,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1862,(R Z5646 u96 96),Z1862,Z1862⟩,⟨(R u121 Z2547 121),(R Z6424 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R Z7128 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R Z7505 u99 99),Z88⟩,⟨(R Z1098 u30 30),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2067,Z5818,Z2067,Z2067⟩,⟨(R u57 Z2945 57),(R Z6644 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4239 u117 117),(R Z7733 u28 28),(R u71 Z333 71)⟩,⟨Z1372,Z5263,Z1372,Z1372⟩,⟨Z2257,Z6040,Z2257,Z2257⟩,⟨Z3231,Z6817,Z3231,Z3231⟩⟩,⟨⟨Z561,Z4648,Z561,Z561⟩,⟨Z1726,Z5488,Z1726,Z1726⟩,⟨Z2401,Z6238,Z2401,Z2401⟩,⟨Z3449,Z6955,Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4848,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R Z1921 u117 117),Z5670,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2629,Z6464,Z2629,Z2629⟩,⟨Z3706,(R Z7155 u99 99),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z7241 u99 99),(R u1 Z12 1)⟩,⟨(R u26 Z873 26),(R (R Z5061 u20 20) u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1957,Z5709,Z1957,Z1957⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6524,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z194,Z4018,(R Z7568 u28 28),Z194⟩,⟨(R u7 Z1139 7),(R (R Z5177 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R Z5849 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6720,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4472,(R Z7756 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5297,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2281,Z6092,Z2281,Z2281⟩,⟨Z3319,Z6852,Z3319,Z3319⟩⟩,⟨⟨Z596,(R (R (R Z4755 u20 20) u84 84) u96 96),Z596,Z596⟩,⟨Z1762,(R Z5600 u96 96),Z1762,Z1762⟩,⟨Z2451,Z6354,Z2451,Z2451⟩,⟨Z3563,(R Z7017 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,Z7289,(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R Z5096 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1990 7),Z5737,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,(R Z6568 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4142 u20 20) u84 84),Z7629,(R u78 Z288 78)⟩,⟨(R u71 Z1175 71),Z5215,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,Z5976,Z2171,Z2171⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6751,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4526,Z7814,(R u26 Z456 26)⟩,⟨(R u29 Z1569 29),(R (R Z5439 u96 96) u117 117),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2323,Z6136,Z2323,Z2323⟩,⟨Z3357,Z6880,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z687 78),Z4777,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1829,(R (R Z5628 u96 96) u117 117),Z1829,Z1829⟩,⟨(R u80 Z2498 80),Z6400,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3613,(R Z7100 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R Z7361 u28 28),(R u1 Z44 1)⟩,⟨(R Z1070 u93 93),(R (R Z5128 u20 20) u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2043,Z5772,Z2043,Z2043⟩,⟨(R Z2877 u117 117),Z6614,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7689 u28 28),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5248,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2234 107),Z6008,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3195 126),Z6795,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z522,Z4587,Z522,Z522⟩,⟨(R u1 Z1668 1),Z5465,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2365 62),Z6200,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3417,Z6900,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4828 u96 96),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨Z2566,Z6432,Z2566,Z2566⟩,⟨Z3654,(R Z7132 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3903 u20 20) u84 84),(R Z7515 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R Z5150 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u120 Z2072 120),Z5823,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2951 121),Z6656,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4322,(R Z7737 u28 28),(R u7 Z338 7)⟩,⟨Z1378,Z5269,Z1378,Z1378⟩,⟨Z2261,Z6052,Z2261,Z2261⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6822 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z575,(R Z4659 u117 117),Z575,Z575⟩,⟨Z1736,Z5493,Z1736,Z1736⟩,⟨(R Z2423 u43 43),Z6248,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3498,(R Z6972 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z811,Z4862,Z811,Z811⟩,⟨Z1925,(R Z5683 u117 117),Z1925,Z1925⟩,⟨Z2633,Z6478,Z2633,Z2633⟩,⟨Z3713,Z7163,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R (R Z7250 u28 28) u99 99),(R u1 Z16 1)⟩,⟨Z897,(R (R Z5066 u20 20) u84 84),Z897,Z897⟩,⟨Z1965,(R Z5713 u117 117),Z1965,Z1965⟩,⟨(R Z2740 u61 61),(R Z6536 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4027,(R Z7589 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5182 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2143,Z5862,Z2143,Z2143⟩,⟨(R u57 Z3022 57),Z6730,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4486,(R Z7762 u28 28),(R u65 Z415 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5303 u117 117),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2294,Z6104,Z2294,Z2294⟩,⟨Z3325,Z6859,Z3325,Z3325⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4760 u20 20) u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1787 u43 43),(R (R Z5604 u96 96) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2475 u64 64),Z6366,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3569,Z7045,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,Z7326,(R u65 Z32 65)⟩,⟨Z956,(R (R Z5101 u20 20) u84 84),Z956,Z956⟩,⟨(R u7 Z1996 7),Z5746,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,(R Z6576 u99 99),Z2842,Z2842⟩⟩,⟨⟨Z296,(R (R Z4151 u20 20) u84 84),(R Z7644 u28 28),Z296⟩,⟨Z1196,Z5221,Z1196,Z1196⟩,⟨Z2180,Z5984,Z2180,Z2180⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6759,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4540 u117 117),(R Z7824 u99 99),(R u78 Z473 78)⟩,⟨(R (R Z1601 u93 93) u96 96),Z5447,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2339,Z6148,Z2339,Z2339⟩,⟨Z3375,Z6887,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4782,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R Z1842 u52 52),(R Z5633 u96 96),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2507,Z6408,Z2507,Z2507⟩,⟨Z3619,(R Z7108 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R Z7378 u99 99),(R u65 Z64 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5133 u20 20) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2054 u56 56),Z5778,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 Z2914 120),Z6626,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4184 u20 20) u84 84),(R Z7694 u28 28),(R u71 Z325 71)⟩,⟨Z1358,Z5253,Z1358,Z1358⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6016,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3202 126),Z6801,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4628,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u65 Z1695 65),(R Z5469 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2382 126),Z6210,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,Z6920,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4834 u96 96) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1895,(R Z5659 u117 117),Z1895,Z1895⟩,⟨(R Z2585 u58 58),Z6440,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3668,(R Z7138 u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3980 u20 20) u84 84),(R Z7523 u28 28),Z141⟩,⟨Z1114,(R (R Z5155 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2078,Z5831,Z2078,Z2078⟩,⟨(R u121 Z2955 121),Z6670,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4350,(R Z7742 u28 28),(R u71 Z361 71)⟩,⟨Z1385,Z5275,Z1385,Z1385⟩,⟨(R u107 Z2269 107),Z6060,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3258,(R Z6832 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z580,Z4670,Z580,Z580⟩,⟨Z1746,(R Z5499 u117 117),Z1746,Z1746⟩,⟨Z2430,Z6260,Z2430,Z2430⟩,⟨Z3505,(R Z6985 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),Z4877,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,(R Z5689 u117 117),Z1931,Z1931⟩,⟨(R u116 Z2644 116),Z6492,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3735,Z7169,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R Z7256 u28 28),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z5071 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1974 u118 118),Z5726,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2745 u61 61),(R Z6548 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4044,(R Z7593 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,Z5954,Z2151,Z2151⟩,⟨(R u121 Z3045 121),(R Z6738 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4500 u117 117),Z7790,(R u65 Z424 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5309 u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2304,Z6120,Z2304,Z2304⟩,⟨Z3333,(R Z6864 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4764 u20 20) u84 84) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1791 u43 43),(R Z5610 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6376 u99 99),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3575,(R Z7085 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7337,(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5119 u20 20) u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),Z5761,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2850 u56 56),Z6586,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4162 u20 20) u84 84),(R Z7651 u28 28),(R u7 Z308 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5239 u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2187,(R Z5992 u28 28),Z2187,Z2187⟩,⟨(R u116 Z3115 116),Z6766,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z493,Z4560,Z7845,Z493⟩,⟨(R Z1605 u93 93),Z5454,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2346,Z6178,Z2346,Z2346⟩,⟨Z3384,(R Z6891 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z703 78),Z4802,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u116 Z1858 116),(R (R Z5639 u96 96) u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2518 57),Z6416,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,Z7120,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,Z7497,(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5138 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u120 Z2059 120),(R Z5784 u117 117),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2924 120),(R Z6636 u99 99),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4215,Z7708,(R u71 Z329 71)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5258,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2253,Z6028,Z2253,Z2253⟩,⟨(R u126 Z3209 126),Z6810,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z546,Z4644,Z546,Z546⟩,⟨Z1712,Z5482,Z1712,Z1712⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6218,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3434,Z6929,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z749 71),Z4841,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,Z5665,Z1902,Z1902⟩,⟨(R u116 Z2602 116),(R Z6454 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3690,Z7151,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z163,Z3990,(R Z7528 u28 28),Z163⟩,⟨(R Z1125 u118 118),(R (R Z5167 u20 20) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5838,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2959 121),Z6680,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4424 u96 96),(R Z7747 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1390,Z5287,Z1390,Z1390⟩,⟨(R u107 Z2273 107),(R Z6074 u99 99),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3291 126),(R Z6840 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 Z584 80),Z4702,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1753,Z5508,Z1753,Z1753⟩,⟨Z2437,Z6270,Z2437,Z2437⟩,⟨Z3521,(R Z6993 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z849 65),Z4887,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1939,(R Z5694 u117 117),Z1939,Z1939⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6502,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3749,(R Z7208 u99 99),Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R Z7228 u28 28),(R u1 Z6 1)⟩,⟨Z859,Z4903,Z859,Z859⟩,⟨Z1952,(R Z5703 u117 117),Z1952,Z1952⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6514,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R Z190 u84 84),Z4004,(R Z7547 u99 99),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5845,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2964 121),Z6713,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4462 u96 96),(R (R Z7753 u28 28) u99 99),(R u71 Z370 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5293,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2278 107),Z6084,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6845 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u80 Z590 80),Z4730,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1759,(R Z5596 u96 96),Z1759,Z1759⟩,⟨Z2443,Z6292,Z2443,Z2443⟩,⟨Z3546,(R Z7002 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3818,(R Z7274 u99 99),(R u65 Z25 65)⟩,⟨Z932,(R (R Z5092 u20 20) u84 84),Z932,Z932⟩,⟨(R u7 Z1984 7),Z5732,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2790 62),(R Z6558 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4131 u20 20) u84 84),(R Z7614 u99 99),(R Z271 u14 14)⟩,⟨(R u71 Z1171 71),Z5211,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u58 58),Z5964,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z3057 121),Z6744,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z436,Z4516,Z7808,Z436⟩,⟨Z1560,(R Z5435 u96 96),Z1560,Z1560⟩,⟨(R Z2318 u61 61),(R Z6130 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3352,Z6874,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z683 78),Z4772,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1823,(R Z5625 u96 96),Z1823,Z1823⟩,⟨(R u80 Z2490 80),Z6390,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3594,(R Z7097 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R Z7357 u28 28),(R u1 Z41 1)⟩,⟨Z1030,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1030,Z1030⟩,⟨Z2030,Z5768,Z2030,Z2030⟩,⟨(R u120 Z2860 120),(R Z6604 u99 99),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4170 u20 20) u84 84),Z7674,(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z5245 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2222 107),(R Z6002 u99 99),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6776,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4582,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1659,(R Z5460 u117 117),Z1659,Z1659⟩,⟨(R u62 Z2356 62),Z6192,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3412,Z6896,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R Z4809 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1863 116),(R (R Z5648 u96 96) u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2548 121),Z6426,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R Z7129 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,Z7508,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5146 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2068 120),(R Z5819 u117 117),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6650 u99 99),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨Z334,(R Z4240 u117 117),(R (R Z7734 u28 28) u99 99),Z334⟩,⟨Z1373,(R Z5264 u117 117),Z1373,Z1373⟩,⟨Z2258,Z6046,Z2258,Z2258⟩,⟨(R (R Z3232 u61 61) u64 64),Z6818,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4650,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1729,Z5489,Z1729,Z1729⟩,⟨Z2404,Z6240,Z2404,Z2404⟩,⟨Z3488,(R Z6961 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4849,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R Z1922 u117 117),Z5671,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2630,(R Z6468 u99 99),Z2630,Z2630⟩,⟨Z3708,(R Z7157 u99 99),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z7244,(R u1 Z13 1)⟩,⟨(R u26 Z881 26),(R (R Z5062 u20 20) u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1959,Z5710,Z1959,Z1959⟩,⟨Z2722,Z6530,Z2722,Z2722⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4022,(R Z7578 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5178 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z5852,Z2136,Z2136⟩,⟨Z3018,(R Z6721 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),Z4474,(R Z7758 u28 28),(R u1 Z396 1)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5298,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2283,Z6098,Z2283,Z2283⟩,⟨Z3321,Z6853,Z3321,Z3321⟩⟩,⟨⟨Z599,(R (R Z4756 u20 20) u84 84),Z599,Z599⟩,⟨Z1763,(R Z5601 u96 96),Z1763,Z1763⟩,⟨Z2454,Z6356,Z2454,Z2454⟩,⟨Z3564,(R Z7018 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,Z7314,(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R (R Z5097 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1992 7),(R Z5739 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2837,Z6570,Z2837,Z2837⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4144 u20 20) u84 84),(R Z7633 u28 28),(R u78 Z290 78)⟩,⟨Z1177,Z5216,Z1177,Z1177⟩,⟨Z2173,Z5978,Z2173,Z2173⟩,⟨Z3071,(R Z6754 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u26 Z460 26),Z4528,(R Z7818 u99 99),(R u26 Z460 26)⟩,⟨Z1597,(R Z5441 u96 96),Z1597,Z1597⟩,⟨Z2332,Z6138,Z2332,Z2332⟩,⟨Z3359,Z6882,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4778,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1831,(R Z5630 u96 96),Z1831,Z1831⟩,⟨(R u80 Z2499 80),Z6402,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3614,Z7101,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,Z7367,(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R (R Z5130 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2048,Z5773,Z2048,Z2048⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6616,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z7690 u28 28) u99 99),(R u71 Z321 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5250,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6010,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3198 126),(R Z6796 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4623,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u1 Z1672 1),Z5466,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2370 u14 14),Z6202,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3420,(R Z6907 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4830 u96 96),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1879,Z5655,Z1879,Z1879⟩,⟨(R (R Z2581 u52 52) u58 58),Z6434,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3661,(R Z7133 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,Z7517,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,(R (R Z5151 u20 20) u84 84),Z1107,Z1107⟩,⟨(R u120 Z2073 120),(R Z5824 u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2952 121),Z6658,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4326,(R Z7738 u28 28),(R u7 Z340 7)⟩,⟨Z1379,Z5270,Z1379,Z1379⟩,⟨Z2262,Z6054,Z2262,Z2262⟩,⟨Z3247,Z6825,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z577 80),Z4665,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1740,(R Z5495 u117 117),Z1740,Z1740⟩,⟨Z2425,Z6252,Z2425,Z2425⟩,⟨Z3500,Z6976,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),Z4863,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1927,Z5685,Z1927,Z1927⟩,⟨(R Z2635 u52 52),Z6480,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3715,Z7164,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R Z7251 u28 28),(R u1 Z17 1)⟩,⟨Z909,(R (R Z5067 u20 20) u84 84),Z909,Z909⟩,⟨Z1968,Z5715,Z1968,Z1968⟩,⟨(R Z2741 u61 61),(R Z6538 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4030,(R (R Z7590 u28 28) u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,(R Z5864 u117 117),Z2145,Z2145⟩,⟨(R u57 Z3029 57),Z6731,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4488,(R Z7765 u28 28),(R u65 Z418 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5305,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2295,Z6106,Z2295,Z2295⟩,⟨Z3326,Z6860,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4761 u20 20) u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1788,(R Z5606 u96 96),Z1788,Z1788⟩,⟨(R (R Z2477 u16 16) u64 64),Z6368,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3570,(R Z7046 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R Z7333 u28 28),(R u65 Z33 65)⟩,⟨Z958,(R (R (R Z5115 u20 20) u84 84) u96 96),Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z5748 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2843,Z6580,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4152 u20 20) u84 84),(R Z7647 u28 28),(R u7 Z302 7)⟩,⟨(R Z1203 u20 20),(R Z5235 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2183,Z5986,Z2183,Z2183⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6760,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z479 78),Z4546,(R Z7827 u99 99),(R u78 Z479 78)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5450 u117 117),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2342,Z6152,Z2342,Z2342⟩,⟨Z3378,Z6888,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4783,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1855,(R (R Z5634 u96 96) u117 117),Z1855,Z1855⟩,⟨(R u57 Z2509 57),(R Z6410 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z7110,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R Z7379 u99 99),(R u65 Z65 65)⟩,⟨Z1076,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1076,Z1076⟩,⟨(R Z2055 u56 56),(R Z5779 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6628,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4187 u20 20) u84 84),(R Z7696 u28 28),(R u71 Z326 71)⟩,⟨Z1361,(R Z5254 u117 117),Z1361,Z1361⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6018,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 Z3203 126),Z6802,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4630,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1703 65),Z5471,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6212,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3427,Z6923,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),(R Z4837 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1897,Z5661,Z1897,Z1897⟩,⟨(R (R Z2586 u52 52) u58 58),Z6448,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3672,(R Z7145 u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z156,Z3982,(R (R Z7524 u28 28) u99 99),Z156⟩,⟨Z1116,(R (R Z5156 u20 20) u84 84),Z1116,Z1116⟩,⟨Z2083,(R Z5833 u117 117),Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z6672,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4362,(R Z7743 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1386,Z5276,Z1386,Z1386⟩,⟨(R u107 Z2270 107),(R Z6062 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3259,Z6835,Z3259,Z3259⟩⟩,⟨⟨Z581,(R Z4679 u117 117),Z581,Z581⟩,⟨Z1749,Z5501,Z1749,Z1749⟩,⟨(R u107 Z2432 107),Z6262,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3506,Z6987,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),Z4883,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1935,Z5691,Z1935,Z1935⟩,⟨(R u116 Z2646 116),(R Z6494 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3737,Z7176,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,Z7262,(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5072 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1975 u118 118),Z5727,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 Z2777 62),(R Z6550 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z247,Z4046,(R Z7594 u28 28),Z247⟩,⟨(R u71 Z1163 71),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2154,Z5956,Z2154,Z2154⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6740,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4506,(R Z7798 u99 99),(R u65 Z427 65)⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨Z2308,Z6122,Z2308,Z2308⟩,⟨Z3337,(R Z6865 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R Z4766 u20 20) u84 84),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1818,(R Z5611 u96 96),Z1818,Z1818⟩,⟨Z2482,Z6378,Z2482,Z2482⟩,⟨Z3579,(R Z7088 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,Z7338,(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5120 u20 20) u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),Z5762,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2856 120),Z6588,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4166 u20 20) u84 84),Z7656,(R u7 Z309 7)⟩,⟨(R u120 Z1212 120),(R Z5240 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2188,Z5994,Z2188,Z2188⟩,⟨Z3116,(R Z6769 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z496,Z4562,Z7850,Z496⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5456,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2347,Z6182,Z2347,Z2347⟩,⟨Z3385,Z6892,Z3385,Z3385⟩⟩,⟨⟨Z705,Z4803,Z705,Z705⟩,⟨Z1859,(R Z5641 u96 96),Z1859,Z1859⟩,⟨(R u121 Z2535 121),Z6418,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,(R Z7121 u99 99),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,Z7501,(R u65 Z69 65)⟩,⟨Z1083,(R (R Z5140 u20 20) u84 84),Z1083,Z1083⟩,⟨Z2061,(R Z5785 u117 117),Z2061,Z2061⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6638 u99 99),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4232,(R Z7713 u99 99),(R u71 Z330 71)⟩,⟨Z1368,Z5260,Z1368,Z1368⟩,⟨Z2254,Z6030,Z2254,Z2254⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6811 u99 99),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z548,Z4645,Z548,Z548⟩,⟨Z1718,Z5483,Z1718,Z1718⟩,⟨(R u126 Z2391 126),Z6224,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,Z6931,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),Z4842,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1908,Z5666,Z1908,Z1908⟩,⟨(R Z2611 u118 118),(R Z6456 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3691,(R Z7152 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3992,(R Z7532 u99 99),(R Z164 u20 20)⟩,⟨(R Z1126 u118 118),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2115 121),(R Z5839 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2960 121),Z6688,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4430 u96 96),(R (R Z7748 u28 28) u99 99),(R u71 Z366 71)⟩,⟨Z1391,(R Z5288 u117 117),Z1391,Z1391⟩,⟨(R u107 Z2274 107),(R Z6076 u99 99),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z6841 u28 28) u99 99),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u80 Z585 80),Z4706,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1755,(R Z5588 u96 96),Z1755,Z1755⟩,⟨(R u107 Z2438 107),Z6272,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3524,(R (R Z6994 u28 28) u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R Z4890 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1943,Z5696,Z1943,Z1943⟩,⟨(R u116 Z2695 116),(R Z6506 u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3754,Z7211,Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41122 ok41122)
