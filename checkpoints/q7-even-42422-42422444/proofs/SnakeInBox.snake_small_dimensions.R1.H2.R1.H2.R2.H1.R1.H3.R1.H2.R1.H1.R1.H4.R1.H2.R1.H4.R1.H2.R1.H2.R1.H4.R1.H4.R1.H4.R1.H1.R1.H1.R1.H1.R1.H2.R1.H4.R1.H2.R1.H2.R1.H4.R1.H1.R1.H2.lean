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
private def s42231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 7969759134248457289750) (lf 57349)) (node (lf 1351717) (lf 7822239225953552613400) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 8265096220299510841420) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 1103489672657010736) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379382255801213173892) (lf 3473789) (lf 972878685722574886) (lf 7379382255801213173892)) (node (lf 792728653582860428) (lf 8486322023603420708908) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 9371972933313251541088) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 6124949611188743929864) (lf 2007219) (lf 2007219))) (node (node (lf 1712273) (lf 1116992772206690358) (lf 936856480001867844) (lf 1712273)) (node (lf 9076653869361651925158) (lf 1035927976698970166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601361141784) (lf 1103489670241091596) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1720444884026638398) (lf 792708305905909768) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14564139161) (lf 1144030862645379156) (lf 14564139161) (lf 14564139161)) (node (lf 112713432342661) (lf 981901273039798336) (lf 112713432342661) (lf 112713432342661)) (node (lf 12913288357382577569822) (lf 137999044624410) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227943) (lf 855785093665898508) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3342687) (lf 7453250302382673575962) (lf 1204359)) (node (lf 1368103) (lf 7527172385566955733016) (lf 1368103) (lf 1368103)) (node (lf 990906280989769924) (lf 1026932872340865100) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 61030076801099) (lf 134703731900490) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000834017446539126980612) (lf 83571943931928) (lf 999900283755282474) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8043681230626878980140) (lf 11879702695) (lf 11879702695)) (node (lf 51132995625029) (lf 1144050653250650218) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523817079) (lf 7674512142180183867400) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 9329000512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 21072527386) (lf 8486421108292781178934) (lf 21072527386) (lf 21072527386)) (node (lf 136904298930377) (lf 1103473178103300116) (lf 136904298930377) (lf 136904298930377)) (node (lf 3187075) (lf 7674728314962298044424) (lf 3187075) (lf 3187075))) (node (node (lf 12684845205) (lf 1144034160575987723) (lf 12684845205) (lf 12684845205)) (node (lf 12027736546106405347334) (lf 1117015860944044096) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 53332690051161) (lf 1130507971080994852) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522861) (lf 7674584206371291693076) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3539303) (lf 7010528450110397169700) (lf 2483134469)) (node (lf 3288653833) (lf 8265096191712208519192) (lf 3288653833) (lf 3288653833)) (node (lf 14027448523) (lf 8486511196778003169364) (lf 14027448523) (lf 14027448523)) (node (lf 61030076833871) (lf 1103500668712976446) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647199) (lf 1116976279800709144) (lf 882809992917844030) (lf 647199)) (node (lf 35737416605713) (lf 8412670155297269645356) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307415701) (lf 134702523547656) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 6493947543058389352456) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 109960491778120) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 139650795946142) (lf 9371927874227233570870) (lf 139650795946142) (lf 139650795946142)) (node (lf 122610245066955) (lf 1103472078725873686) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 5682263784414951669772) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 1117018059967332363) (lf 6375596055) (lf 6375596055)) (node (lf 114912455598217) (lf 8486421118188385828936) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248821465) (lf 138001058676774) (lf 17248821465) (lf 17248821465)) (node (lf 3473723) (lf 7969786154746709934100) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3506547) (lf 7969876235535350530084) (lf 1105927)) (node (lf 24741897609229) (lf 8486529178191163850776) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632368042000) (lf 1008926170412744794) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958097) (lf 138004682096710) (lf 1958097) (lf 1958097))) (node (node (lf 7600842271574581133446) (lf 94567328989228) (lf 130854232637510) (lf 7600842271574581133446)) (node (lf 65424633159703) (lf 8486529189186280128556) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568621060246) (lf 1103512759717183496) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2105595) (lf 7969732104954111623176) (lf 2105595) (lf 2105595))) (node (node (lf 84122774184073) (lf 1117004867103031372) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235375299) (lf 954873077803057216) (lf 15235375299) (lf 15235375299)) (node (lf 15101305051) (lf 1130517865746268182) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 6493929530858903093260) (lf 3227925) (lf 3227925))) (node (node (lf 1843345) (lf 1144050653250650123) (lf 1843345) (lf 1843345)) (node (lf 120410282221763) (lf 8412724213885960978504) (lf 120410282221763) (lf 120410282221763)) (node (lf 1603340847750594628) (lf 1103478677137915946) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3260743) (lf 7674755343157132083220) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3473749) (lf 936849887629803542) (lf 155659)) (node (lf 6778363941) (lf 819738702179123224) (lf 6778363941) (lf 6778363941)) (node (lf 100344827939109294114947084) (lf 9150539935839179931724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16711999717) (lf 1103492971191943216) (lf 16711999717) (lf 16711999717))) (node (node (lf 1138699) (lf 3383707) (lf 7969849215037097885734) (lf 1138699)) (node (lf 1433647) (lf 900814488306450476) (lf 1433647) (lf 1433647)) (node (lf 12470404363979179180050) (lf 1117015860944126048) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2023603) (lf 630578719320277000) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 109960491499584) (lf 8191291225207982391364) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 7822320307239519846454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 1103496267310956556) (lf 14564368537) (lf 14564368537)) (node (lf 140203773386943) (lf 855785093397463048) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6107160603) (lf 1008926172627337306) (lf 6107160603) (lf 6107160603)) (node (lf 117111747289221) (lf 116555346772032) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114603743) (lf 1130522264061280282) (lf 17114603743) (lf 17114603743)) (node (lf 3408169) (lf 972878683977744396) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335435) (lf 3490145) (lf 972878684917268506) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 8412616101106624823320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990906280989720716) (lf 9150621000632472748108) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13355938164705535475754) (lf 134704671424600) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 13758505101) (lf 918817895927611416) (lf 7969930282029413957674) (lf 13758505101)) (node (lf 12819226795) (lf 900814490588217388) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 1130484879457419272) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 6051207670890045292552) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981044251920580612) (lf 139647037456448) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362592287) (lf 8043735279319965663286) (lf 4362592287) (lf 4362592287)) (node (lf 1794139) (lf 1130500273425743892) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 909801896486158344) (lf 3252619) (lf 3252619))) (node (node (lf 1548437) (lf 1035951068658057312) (lf 1548437) (lf 1548437)) (node (lf 48933166964805) (lf 1117018059967332416) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401457348688) (lf 1103492970386636836) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391797) (lf 828753600833699860) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 792723699068698660) (lf 4630814725)) (node (lf 162730942431240) (lf 9150539907251877609496) (lf 162730942431240) (lf 162730942431240)) (node (lf 16040714443) (lf 8486529211176512684116) (lf 16040714443) (lf 16040714443)) (node (lf 13503516619794991923246) (lf 1103496271069052996) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302673) (lf 900814492534374444) (lf 972881985465417790) (lf 1302673)) (node (lf 11879686289) (lf 9371900847131911159852) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 1103489669972656136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 25233924184) (lf 7969687068957837836296) (lf 25233924184) (lf 25233924184))) (node (node (lf 12282175639) (lf 954875276826345483) (lf 12282175639) (lf 12282175639)) (node (lf 21475369022) (lf 9150593966940080570422) (lf 21475369022) (lf 21475369022)) (node (lf 9224371956933029675210) (lf 1130496975025029142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 6493920523659648335884) (lf 3195149) (lf 3195149))) (node (node (lf 1564831) (lf 126452897759334) (lf 1564831) (lf 1564831)) (node (lf 14564335817) (lf 8043735289215570313288) (lf 14564335817) (lf 14564335817)) (node (lf 6913040483) (lf 1130511269750145062) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 909828289731313684) (lf 3375425) (lf 3375425)))) (node (node (node (lf 581639) (lf 3408249) (lf 8191327236412815376420) (lf 581639)) (node (lf 11068532859376786292772) (lf 9150620972045170425880) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448521) (lf 1026940568922259546) (lf 14027448521) (lf 14027448521)) (node (lf 2105521) (lf 1130522267282505802) (lf 2105521) (lf 2105521))) (node (node (lf 5435957261) (lf 1144008872412823596) (lf 972891881070067792) (lf 5435957261)) (node (lf 105015777091763) (lf 1035922479409578028) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 1130485979237498892) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 7010510420318724866056) (lf 2105565) (lf 2105565))) (node (node (lf 12416393367) (lf 1008922874092453972) (lf 12416393367) (lf 12416393367)) (node (lf 55530505183301) (lf 1035937872303685696) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305045) (lf 1130534358420930582) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 8191048000041778364428) (lf 3211543) (lf 3211543))) (node (node (lf 2885984291) (lf 7527046284777389129752) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300426) (lf 9371954905720602493000) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1603340847750348836) (lf 1130507971483648042) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3424585) (lf 8191327227616722354196) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 548883) (lf 3359067) (lf 7969930271034297679894) (lf 548883)) (node (lf 125905692565667) (lf 954846689523925016) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082829) (lf 8486484170782192386124) (lf 114912724082829) (lf 114912724082829)) (node (lf 16711999689) (lf 1103500667773452336) (lf 16711999689) (lf 16711999689))) (node (node (lf 614411) (lf 3539327) (lf 936839987327451174) (lf 614411)) (node (lf 7449485359) (lf 1008900880973955116) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 9150621013826612281444) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 6051198663690790535176) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 119856096297024) (lf 999913472794427462) (lf 10403094675)) (node (lf 136351858475160) (lf 8486403093894271664182) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711885001) (lf 1103503963892465676) (lf 16711885001) (lf 16711885001)) (node (lf 9408965512754617893054) (lf 936849886690279432) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14698143899) (lf 1035947767908483083) (lf 14698143899) (lf 14698143899)) (node (lf 7822338331541218279556) (lf 1026940568519524416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587355) (lf 1130494776941264932) (lf 17114587355) (lf 17114587355)) (node (lf 3195179) (lf 6051207677487115059220) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3424613) (lf 6494001601647080685604) (lf 1597603)) (node (lf 127005875364007) (lf 9371846792941266337816) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 9372062994310682837068) (lf 6376005711) (lf 6376005711)) (node (lf 7315742821) (lf 134706147819630) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046280383705464964) (lf 1008889888475185176) (lf 972878686393663536) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 8043699245025388494892) (lf 16040583343) (lf 16040583343)) (node (lf 12544182333624451366932) (lf 1103472077786349576) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2040055) (lf 7010438362724686807048) (lf 2040055) (lf 2040055))) (node (node (lf 14295441557) (lf 954873081494143048) (lf 14295441557) (lf 14295441557)) (node (lf 4228309039) (lf 954863183674900534) (lf 4228309039) (lf 4228309039)) (node (lf 51133398212635) (lf 1130507970007253012) (lf 51133398212635) (lf 51133398212635)) (node (lf 3350935) (lf 7969903241739952013320) (lf 3350935) (lf 3350935))) (node (node (lf 12684796045) (lf 1117015861950873696) (lf 12684796045) (lf 12684796045)) (node (lf 48933166964745) (lf 1144040757645852736) (lf 48933166964745) (lf 48933166964745)) (node (lf 123710025212113) (lf 1103503965503078436) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522869) (lf 7453232284685629177876) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 855785095276511268) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 8486484142194890063896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 1035944469642133588) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 1130534361507938372) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433739) (lf 981879286095626284) (lf 909834889216999492) (lf 1433739)) (node (lf 100067571941522) (lf 981879283881033772) (lf 100067571941522) (lf 100067571941522)) (node (lf 14564352151) (lf 1103492968507588616) (lf 14564352151) (lf 14564352151)) (node (lf 17249018041) (lf 6272631650169745866760) (lf 17249018041) (lf 17249018041))) (node (node (lf 6715326495144419672198) (lf 1008918475777507404) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4765294659) (lf 9150611981338590085174) (lf 4765294659) (lf 4765294659)) (node (lf 9224371956382669815962) (lf 138001058545686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162383) (lf 666609715362562060) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 1117019160754192486) (lf 14966579355) (lf 14966579355)) (node (lf 972891882211803272) (lf 954873079279550536) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15369789635) (lf 1130514568285077542) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 855765297758978068) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3506553) (lf 792724798580326438) (lf 1122313)) (node (lf 103915728511147) (lf 9372062965723380514840) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724066449) (lf 9150621008329054142554) (lf 114912724066449) (lf 114912724066449)) (node (lf 974947) (lf 1103500669920936016) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 900819990092513334) (lf 1071975470918910040) (lf 9731940489)) (node (lf 105015777091735) (lf 1144008871808679980) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 1103473177566429196) (lf 66526426865737) (lf 66526426865737)) (node (lf 1810621) (lf 7969741112153366380552) (lf 1810621) (lf 1810621))) (node (node (lf 119309428007063) (lf 1035944471588290644) (lf 119309428007063) (lf 119309428007063)) (node (lf 97926681079912863791333380) (lf 954875276826345536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810645) (lf 1103475377529241626) (lf 1810645) (lf 1810645)) (node (lf 3326231) (lf 7969732107153134878732) (lf 3326231) (lf 3326231))) (node (node (lf 12013838499) (lf 8412490000317058220056) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 9371972920119112007752) (lf 44535388921925) (lf 44535388921925)) (node (lf 1099004218327990436) (lf 1130517867088445482) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244363) (lf 6125057705276382412822) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 7453232287984164061210) (lf 1204357)) (node (lf 1026915284114751620) (lf 1035911484024553496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301381) (lf 8412724216084984234060) (lf 121510062301381) (lf 121510062301381)) (node (lf 2040009) (lf 134702926594110) (lf 2040009) (lf 2040009))) (node (node (lf 1663115) (lf 774702701744422923) (lf 828759099868315690) (lf 1663115)) (node (lf 4228243495) (lf 1116987273641459756) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 9372063007504822370404) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 7010429355525432049672) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 125353386082368) (lf 12013723795) (lf 12013723795)) (node (lf 4228210715) (lf 7822338321638029361206) (lf 4228210715) (lf 4228210715)) (node (lf 136904298930389) (lf 1103466581033435156) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105593) (lf 7231979435594699227144) (lf 2105593) (lf 2105593))) (node (node (lf 1269901) (lf 1117012562409111563) (lf 1269901) (lf 1269901)) (node (lf 8412670172896167501956) (lf 1144034160575987776) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 17114587343) (lf 1130500274499485732) (lf 17114587343) (lf 17114587343)) (node (lf 3326251) (lf 675621312663830548) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409359877) (lf 3359079) (lf 7674593222366639472676) (lf 1409359877)) (node (lf 1035927981531652230) (lf 8486421091800106762264) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 981901274113589332) (lf 7449731147) (lf 7449731147)) (node (lf 7315693613) (lf 138001460543550) (lf 7315693613) (lf 7315693613))) (node (node (lf 253963) (lf 1035911486239457304) (lf 7969876242132420296752) (lf 253963)) (node (lf 35737416622125) (lf 9150503889449974857772) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530389) (lf 1103475376321282056) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783927) (lf 7969669054559328321544) (lf 17114783927) (lf 17114783927))) (node (node (lf 84022336846697872777953286) (lf 1026930675263766600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551833759) (lf 8412697182392592056374) (lf 140200551833759) (lf 140200551833759)) (node (lf 12765570287955625000986) (lf 1130514567077117972) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3547567) (lf 8191327221019652587528) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 1035953267681312868) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852041) (lf 7822338331533634011208) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248821471) (lf 1130496976098770982) (lf 17248821471) (lf 17248821471)) (node (lf 3522871) (lf 828759098391920660) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 972878685588357156) (lf 11074183301)) (node (lf 95668988559498) (lf 8412724187497681911832) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553310987325458780586000) (lf 1144030862041235540) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203773452495) (lf 134704670638150) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695879) (lf 1035922479140667403) (lf 1071964475802632260) (lf 1695879)) (node (lf 20669825044) (lf 8486511174787770613804) (lf 20669825044) (lf 20669825044)) (node (lf 14967005335) (lf 1103500665089097736) (lf 14967005335) (lf 14967005335)) (node (lf 2089211) (lf 7231862342004387381256) (lf 2089211) (lf 2089211))) (node (node (lf 48929945346057) (lf 112157300195339) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624713411) (lf 9371981917422762115126) (lf 13624713411) (lf 13624713411)) (node (lf 6241869901) (lf 137998776188950) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 8191020978444014092300) (lf 3293455) (lf 3293455))) (node (node (lf 1302681) (lf 136347495776267) (lf 1302681) (lf 1302681)) (node (lf 99740291179273090748661770) (lf 8412697192288196706376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1035953273856082082) (lf 1130522264866586662) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342661) (lf 936830091722801172) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899086345) (lf 3375485) (lf 882806693175001126) (lf 4899086345)) (node (lf 97318390243469) (lf 7822239236948668891180) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206729) (lf 9372063002007264231514) (lf 15101206729) (lf 15101206729)) (node (lf 2023669) (lf 1130534362850115672) (lf 2023669) (lf 2023669))) (node (node (lf 1187977) (lf 1008906381149601846) (lf 936853181466984510) (lf 1187977)) (node (lf 100617327796375) (lf 954863182198341686) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 1103478675124649996) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826438225983) (lf 828755799051681800) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119307280490633) (lf 116557561544788) (lf 119307280490633) (lf 119307280490633)) (node (lf 125907840311491) (lf 1035940071326974016) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825498701855) (lf 138001058578458) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 7453250294686092181516) (lf 3195163) (lf 3195163))) (node (node (lf 15235080355) (lf 9371720692151699734552) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 1117002666804592712) (lf 42336231399437) (lf 42336231399437)) (node (lf 13208400242012121219142) (lf 1130534359763107882) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178833) (lf 6494001593950499291158) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90117) (lf 3342675) (lf 7969786155846221561878) (lf 90117)) (node (lf 3020202019) (lf 8043600154838469885976) (lf 3020202019) (lf 3020202019)) (node (lf 59928551661581) (lf 8412670172889455689804) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 1130511270421233712) (lf 16577781927) (lf 16577781927))) (node (node (lf 900799099506311300) (lf 3506557) (lf 999900283486847014) (lf 900799099506311300)) (node (lf 846773498580123788) (lf 819749697295401004) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107603027) (lf 1035951066711900256) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 6272523563778688778248) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 1116992772475125814) (lf 972885277557702724) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 100062672191542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272277) (lf 134699570216972) (lf 15101272277) (lf 15101272277)) (node (lf 141304358756543) (lf 7453277314084833198088) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 119309428007049) (lf 1144030862041055243) (lf 119309428007049) (lf 119309428007049)) (node (lf 125908377215173) (lf 1008922871206674496) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321435) (lf 1103492969715548186) (lf 15101321435) (lf 15101321435)) (node (lf 3260711) (lf 882806691430170636) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3375457) (lf 7674611231267590848538) (lf 1335431)) (node (lf 3691307043) (lf 7822320290746845429784) (lf 3691307043) (lf 3691307043)) (node (lf 936861435992506508) (lf 9150611993433217990732) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 61030076801067) (lf 138002266783818) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 9887797121270329483274) (lf 83572212367384) (lf 1071957877793341482) (lf 9887797121270329483274)) (node (lf 12819243183) (lf 8265042159511796252716) (lf 12819243183) (lf 12819243183)) (node (lf 51132995624981) (lf 1103458883646619656) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147495) (lf 7969660047360073564168) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 136348502523968) (lf 1220629) (lf 1220629)) (node (lf 1548461) (lf 918834386655871030) (lf 1548461) (lf 1548461)) (node (lf 123709622395033) (lf 1130494775867523092) (lf 123709622395033) (lf 123709622395033)) (node (lf 3195139) (lf 7969876220142187741192) (lf 3195139) (lf 3195139))) (node (node (lf 12684845197) (lf 1144034161448697946) (lf 12684845197) (lf 12684845197)) (node (lf 12027736546106338197510) (lf 1144037459110920256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 53332690018385) (lf 1103489671851704356) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211569) (lf 7969732111551181389844) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 7969759141945038684196) (lf 4630618117)) (node (lf 3288637449) (lf 8412670144302153367576) (lf 3288637449) (lf 3288637449)) (node (lf 14966989007) (lf 1008922871877861460) (lf 14966989007) (lf 14966989007)) (node (lf 61030076833839) (lf 1130525565012131902) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81605370723245044590002182) (lf 1143997877296545816) (lf 104465953243198) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 8486457131592242069548) (lf 4362477585) (lf 4362477585)) (node (lf 121510330671253) (lf 138001058430984) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161176) (lf 828747002958528520) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100615582834835) (lf 1117002667811340360) (lf 100615582834835) (lf 100615582834835)) (node (lf 1144019320927797406) (lf 8412724203990356328502) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 122610245066907) (lf 1130493676490096662) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 6051198665889813790732) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 1117018061242564708) (lf 6375858207) (lf 6375858207)) (node (lf 14564270277) (lf 918844282260521032) (lf 14564270277) (lf 14564270277)) (node (lf 17248821457) (lf 1103486373450989606) (lf 17248821457) (lf 17248821457)) (node (lf 3506491) (lf 855785094202769428) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 3539315) (lf 936838887815823396) (lf 73735)) (node (lf 59926403964965) (lf 1026904285038542872) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573325) (lf 9150593986731289870426) (lf 123709085573325) (lf 123709085573325)) (node (lf 1958065) (lf 1103496271471706186) (lf 1958065) (lf 1958065))) (node (node (lf 1187857) (lf 1116987274648551468) (lf 936859785516154954) (lf 1187857)) (node (lf 1396180759832092710) (lf 1026915280154820652) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 135254427451542) (lf 1130534357481406472) (lf 135254427451542) (lf 135254427451542)) (node (lf 2056413) (lf 8191093033839028895752) (lf 2056413) (lf 2056413))) (node (node (lf 101715094462613) (lf 1144026463994478603) (lf 101715094462613) (lf 101715094462613)) (node (lf 1017928978064244931) (lf 981894675969933376) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 14832853205) (lf 1103500666028621846) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 6272586616372495335436) (lf 3277077) (lf 3277077))) (node (node (lf 123155906756752) (lf 6715389545532692463640) (lf 123155906756752) (lf 123155906756752)) (node (lf 120410416439491) (lf 8486511190180933402696) (lf 120410416439491) (lf 120410416439491)) (node (lf 1603340847750594596) (lf 1130500274902138922) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3293511) (lf 7969930269934786052116) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286731) (lf 3490133) (lf 972878684648833046) (lf 286731)) (node (lf 827429) (lf 9150404799263056248856) (lf 827429) (lf 827429)) (node (lf 100344827939109294114897932) (lf 9371900864724097204300) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15504023753) (lf 1130514568956166192) (lf 15504023753) (lf 15504023753))) (node (node (lf 106507) (lf 3408255) (lf 882796791127900198) (lf 106507)) (node (lf 3288719403) (lf 918828887084367916) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 1144037459111002208) (lf 1745107) (lf 1745107)) (node (lf 2056419) (lf 7969624018563054534664) (lf 2056419) (lf 2056419))) (node (node (lf 5570207763) (lf 116553870213127) (lf 8191327254005001420868) (lf 5570207763)) (node (lf 136901614297241) (lf 8043681236124437119030) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272265) (lf 1130517865075179532) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099734106334) (lf 882806691161735176) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6107127827) (lf 1026940568519524363) (lf 6107127827) (lf 6107127827)) (node (lf 125907840311429) (lf 1117009263874179136) (lf 125907840311429) (lf 125907840311429)) (node (lf 140202833862863) (lf 1130525562596212762) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424553) (lf 909804095509413900) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597579) (lf 3514795) (lf 999900282681540634) (lf 1597579)) (node (lf 100617059360931) (lf 8486403077401597247512) (lf 100617059360931) (lf 100617059360931)) (node (lf 1695823) (lf 9371981929517390020684) (lf 1695823) (lf 1695823)) (node (lf 13355938164705535279146) (lf 138003206307928) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 11610988677) (lf 954846692946640920) (lf 855785096081817648) (lf 11610988677)) (node (lf 16040452267) (lf 9150485875051465343020) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 1103464381204840456) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798647) (lf 6124994647185017716744) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876947) (lf 918844284206678088) (lf 10268876947) (lf 10268876947)) (node (lf 8523358271) (lf 8265096208204882935862) (lf 8523358271) (lf 8523358271)) (node (lf 52233044189259) (lf 134702523645972) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260675) (lf 936823494653034504) (lf 3260675) (lf 3260675))) (node (node (lf 1810581) (lf 1035951066443415563) (lf 1810581) (lf 1810581)) (node (lf 40136939708425) (lf 1144039658134208576) (lf 40136939708425) (lf 40136939708425)) (node (lf 1585320401457315920) (lf 1130514568150859812) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424565) (lf 7010510426915794632724) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3506539) (lf 7453277329477995986980) (lf 9463472261)) (node (lf 1400875) (lf 9371900836136794882072) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 1026937270387376212) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538449985582) (lf 1103500669115629636) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433745) (lf 918828891312324652) (lf 999903583229689918) (lf 1433745)) (node (lf 97318457409680) (lf 8265123224305089069100) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002017000365523092) (lf 1130511267736879112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130777) (lf 8191047997842755108872) (lf 16712130777) (lf 16712130777))) (node (node (lf 10671546515) (lf 954875280517398604) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028272) (lf 9371954895824997842998) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224371956933029675162) (lf 1103478675795738646) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 828743704692031500) (lf 3244301) (lf 3244301))) (node (node (lf 1826975) (lf 126450951569419) (lf 1826975) (lf 1826975)) (node (lf 119311039013001) (lf 8265096218100487585864) (lf 119311039013001) (lf 119311039013001)) (node (lf 7181475939) (lf 134701315047462) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 936849887495585812) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122439) (lf 3424633) (lf 8781623046772594769956) (lf 1122439)) (node (lf 11068532857727317475340) (lf 9371981900930087698456) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101206735) (lf 9150612001129799385178) (lf 15101206735) (lf 15101206735)) (node (lf 1712305) (lf 1130525565817438282) (lf 1712305) (lf 1712305))) (node (node (lf 3288473609) (lf 1144008871808172043) (lf 999913478834339920) (lf 3288473609)) (node (lf 101717107957927) (lf 9150620983040286703660) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 1130488178260787212) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105533) (lf 7231871349203642138632) (lf 2105533) (lf 2105533))) (node (node (lf 14563877015) (lf 1026937272333533268) (lf 14563877015) (lf 14563877015)) (node (lf 55531042054213) (lf 109958276907072) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305037) (lf 1103472078994309146) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 8781343810401557757964) (lf 3227927) (lf 3227927))) (node (node (lf 2886000675) (lf 7822194189957278826520) (lf 2886000675) (lf 2886000675)) (node (lf 981896882577490058) (lf 8486529204579442917448) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15369789637) (lf 1130511270018580522) (lf 15369789637) (lf 15369789637)) (node (lf 3457353) (lf 6272586621870053474326) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 7453223280784909303834) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 981868287690801176) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793849541) (lf 981896876067078220) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040037) (lf 1103503966308384816) (lf 2040037) (lf 2040037))) (node (node (lf 1155211) (lf 83571943604235) (lf 972868784883286054) (lf 1155211)) (node (lf 3154468903) (lf 1026915279751872556) (lf 3154468903) (lf 3154468903)) (node (lf 1794259) (lf 9371981942711529554020) (lf 1794259) (lf 1794259)) (node (lf 1859763) (lf 6124985639985762959368) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 123154362794048) (lf 999917870841004102) (lf 12013707411)) (node (lf 136351858475160) (lf 900819988146356278) (lf 136351858475160) (lf 136351858475160)) (node (lf 14564270233) (lf 1130525561656688652) (lf 14564270233) (lf 14564270233)) (node (lf 17249067257) (lf 972878683709308936) (lf 17249067257) (lf 17249067257))) (node (node (lf 14698111123) (lf 1035947770391609434) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 1035947767908483136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070879) (lf 1103475378200330276) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 6124994653782087483412) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 828753601907441700) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 7822338305145354944536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 8265123246295321624660) (lf 7449747535) (lf 7449747535)) (node (lf 7315742797) (lf 138004682702958) (lf 7315742797) (lf 7315742797))) (node (node (lf 139275) (lf 1008889888743620632) (lf 1071957878195994672) (lf 139275)) (node (lf 8781505959783715651750) (lf 8265060173910305767468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544200348022960848916) (lf 1130493675550572552) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130743) (lf 7231799291609604079624) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 981894678989979720) (lf 14295408773) (lf 14295408773)) (node (lf 8523341879) (lf 9150539923744552026166) (lf 8523341879) (lf 8523341879)) (node (lf 52232909840411) (lf 1103489670777962516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 8191264170624869285896) (lf 3449251) (lf 3449251))) (node (node (lf 14832279693) (lf 1117015860944044043) (lf 14832279693) (lf 14832279693)) (node (lf 48933703852101) (lf 136347495776320) (lf 48933703852101) (lf 48933703852101)) (node (lf 123710025179345) (lf 1130525563267301412) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359031) (lf 7674593213570546450452) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 882806693040783396) (lf 10000375941)) (node (lf 783720904639398026) (lf 981868288764755992) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395977) (lf 9150621005030519259220) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 138002265882694) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695883) (lf 1026915282100977708) (lf 936856486981271620) (lf 1695883)) (node (lf 2523172) (lf 9150566939844758159404) (lf 2523172) (lf 2523172)) (node (lf 16577716441) (lf 1130514566271811592) (lf 16577716441) (lf 16577716441)) (node (lf 141303956054201) (lf 6493992579054663139336) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1253401) (lf 1008918476045942860) (lf 1253401) (lf 1253401)) (node (lf 5033730115) (lf 9371972910223507357750) (lf 5033730115) (lf 5033730115)) (node (lf 1810525) (lf 1130507970141470742) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 1144040758250029158) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 9150539933640156676168) (lf 1663051) (lf 1663051)) (node (lf 15369789603) (lf 1103496269055787046) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 882786895523250196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1140924421) (lf 3539321) (lf 7674638259462424887334) (lf 1140924421)) (node (lf 97318390292621) (lf 819749694476828716) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 9371981937213971415130) (lf 15101206733) (lf 15101206733)) (node (lf 974931) (lf 1103503968455868496) (lf 974931) (lf 974931))) (node (node (lf 1187981) (lf 918834388602028086) (lf 882809985267433534) (lf 1187981)) (node (lf 101717107859607) (lf 9372062976718496792620) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 1130494775330652172) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153058959936684220) (lf 8191102041038283653128) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10268876937) (lf 1035944469373550603) (lf 10268876937) (lf 10268876937)) (node (lf 97926681115941660810297348) (lf 981896874993221696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810637) (lf 1130496975293464602) (lf 1810637) (lf 1810637)) (node (lf 3408153) (lf 828753600296828940) (lf 3408153) (lf 3408153))) (node (node (lf 15235063971) (lf 8486276976612030644248) (lf 15235063971) (lf 15235063971)) (node (lf 59928820162635) (lf 1035937872572366920) (lf 59928820162635) (lf 59928820162635)) (node (lf 1892455) (lf 1103500667370799146) (lf 1892455) (lf 1892455)) (node (lf 3293515) (lf 6272631657866327261206) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 828755800259641370) (lf 1335429)) (node (lf 125355399856260) (lf 83569997774872) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724033677) (lf 1008918473831350348) (lf 114912724033677) (lf 114912724033677)) (node (lf 136354878750920) (lf 138001461477438) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1155085) (lf 774702708119928856) (lf 7969786166841337839658) (lf 1155085)) (node (lf 7449468967) (lf 1144008871808335916) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1117019159479009382) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 7231790284410349322248) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 125353654517824) (lf 14161207443) (lf 14161207443)) (node (lf 21072691242) (lf 8043699250522946633782) (lf 21072691242) (lf 21072691242)) (node (lf 123709622493337) (lf 1130488178797658132) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249018081) (lf 7969849198544423469064) (lf 17249018081) (lf 17249018081))) (node (node (lf 1548443) (lf 1117012563684425818) (lf 1548443) (lf 1548443)) (node (lf 12027628456416746422278) (lf 1026943867054456896) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 17114587295) (lf 134702523777060) (lf 17114587295) (lf 17114587295)) (node (lf 3375405) (lf 7674521155976508391444) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3408231) (lf 7969741127546529169444) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 918817893981454360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 9150566961834990714964) (lf 6375989319) (lf 6375989319)) (node (lf 7315497005) (lf 1130514569895690302) (lf 7315497005) (lf 7315497005))) (node (node (lf 385035) (lf 1035911484024225803) (lf 972874282441424944) (lf 385035)) (node (lf 4362477615) (lf 9371864818334892130348) (lf 4362477615) (lf 4362477615)) (node (lf 117112149942421) (lf 1130496974085505032) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023655) (lf 8191029983444245594120) (lf 2023655) (lf 2023655))) (node (node (lf 10256524826167014998022) (lf 1035937874518523976) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015575691422) (lf 8486484158687564480566) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287955624935450) (lf 1130517865612050452) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3383707) (lf 8781623031379431981064) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 1035953265466703883) (lf 4228112411) (lf 4228112411)) (node (lf 12101460473106039078920) (lf 8043699260418551283784) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15101305049) (lf 1103478676869480486) (lf 15101305049) (lf 15101305049)) (node (lf 3359035) (lf 7231916391796985692180) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3391859) (lf 1071957877390688292) (lf 13221666949)) (node (lf 1417261) (lf 8486511163792654336024) (lf 1417261) (lf 1417261)) (node (lf 12396576851988690042896) (lf 9372062998708729348180) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140203773452463) (lf 134705073340486) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433759) (lf 1035922481624170540) (lf 114361557975110) (lf 1433759)) (node (lf 1499191) (lf 1008900881645305900) (lf 1499191) (lf 1499191)) (node (lf 16577716375) (lf 1130522262853320712) (lf 16577716375) (lf 16577716375)) (node (lf 2056411) (lf 738665110377365512) (lf 2056411) (lf 2056411))) (node (node (lf 48929945329673) (lf 112159515033676) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161584323) (lf 1116992771199942710) (lf 14161584323) (lf 14161584323)) (node (lf 6510321749) (lf 1103492969447112726) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 8781316788803793485836) (lf 3326223) (lf 3326223))) (node (node (lf 1843359) (lf 136348770959466) (lf 1843359) (lf 1843359)) (node (lf 99740291233317385788735498) (lf 981894677043822664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1876069) (lf 1103503965637296166) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 972858889278636052) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899151881) (lf 3391869) (lf 101166210400294) (lf 4899151881)) (node (lf 103915728511117) (lf 8043600165833586163756) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085524113) (lf 8486529217773582450784) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056437) (lf 1130534363252768862) (lf 2056437) (lf 2056437))) (node (node (lf 11879456905) (lf 1008906381418037302) (lf 972881979022819390) (lf 11879456905)) (node (lf 105015642742935) (lf 981884780365217846) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 1130500272888872972) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884563640414) (lf 7969759126551875895304) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119309428007061) (lf 1117009264881107028) (lf 119309428007061) (lf 119309428007061)) (node (lf 125908377182403) (lf 112157300195392) (lf 125908377182403) (lf 125908377182403)) (node (lf 69825364451359) (lf 1130507970409906202) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277083) (lf 7969759128750899150860) (lf 3277083) (lf 3277083))) (node (node (lf 12013887651) (lf 819738699360550936) (lf 12013887651) (lf 12013887651)) (node (lf 59928551710733) (lf 1144024264971468872) (lf 59928551710733) (lf 59928551710733)) (node (lf 13208400242012121219110) (lf 134702523875376) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211601) (lf 828753600967917590) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 855785094336987158) (lf 155653)) (node (lf 6778298403) (lf 8264961083723387158552) (lf 6778298403) (lf 6778298403)) (node (lf 100344827939109294114947140) (lf 8486457149184428113996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1108016365720846502) (lf 134701986136112) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 900803497552822404) (lf 3539325) (lf 1071957877524906022) (lf 900803497552822404)) (node (lf 846771849111306380) (lf 9150404810258172526636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5704933443) (lf 9150621011627589025888) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 6493884492663606050824) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1144014369970962486) (lf 999906875724578884) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1116992771199598646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 137998105100300) (lf 14564368585) (lf 14564368585)) (node (lf 140204310388959) (lf 7969786148149640167432) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7969822186296669536392) (lf 1008926172358901850) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111478853765) (lf 1026937269984591936) (lf 117111478853765) (lf 117111478853765)) (node (lf 140202833862875) (lf 1130514567479771162) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309863) (lf 909828289194442764) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3408225) (lf 7453277323980437848090) (lf 1597575)) (node (lf 3691372583) (lf 8043681219631762702360) (lf 3691372583) (lf 3691372583)) (node (lf 990906280989769868) (lf 9371972922318135263308) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 61030076604459) (lf 134704134553680) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9887797121270128132100) (lf 900803497418096664) (lf 7969849217236121141290) (lf 9887797121270128132100)) (node (lf 16040468655) (lf 8412616112101741101100) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076869) (lf 1130480481410842632) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 8191020976244990836744) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704425491) (lf 136347495432203) (lf 5704425491) (lf 5704425491)) (node (lf 1564735) (lf 9150503894947532996662) (lf 1564735) (lf 1564735)) (node (lf 136904298930329) (lf 1103475377126588436) (lf 136904298930329) (lf 136904298930329)) (node (lf 3219847) (lf 8191237149027105013768) (lf 3219847) (lf 3219847))) (node (node (lf 14832328845) (lf 1026943869403299936) (lf 14832328845) (lf 14832328845)) (node (lf 1646665) (lf 1035953265466703936) (lf 1646665) (lf 1646665)) (node (lf 12986944728738600517712) (lf 134701180829732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309873) (lf 6272640663966070390804) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3391851) (lf 828759099465662500) (lf 2483200005)) (node (lf 162730942447652) (lf 8486457120597125791768) (lf 162730942447652) (lf 162730942447652)) (node (lf 16040730831) (lf 9150593983432754987092) (lf 16040730831) (lf 16040730831)) (node (lf 69826438324303) (lf 1130534361105285182) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187979) (lf 1143997876691730443) (lf 909831590682116158) (lf 1187979)) (node (lf 11215908654132681342992) (lf 954857686116761644) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406084) (lf 1103486371437723656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 25233924214) (lf 7231817306008113594376) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268893331) (lf 1117002668079775816) (lf 10268893331) (lf 10268893331)) (node (lf 1144019320927797406) (lf 8486511180285328752694) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 122610245001371) (lf 1103473178237517846) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 6124985642184786214924) (lf 3326217) (lf 3326217))) (node (node (lf 1302683) (lf 1144039658134208523) (lf 1302683) (lf 1302683)) (node (lf 119310502109321) (lf 9150503904843137646664) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445746397716005191888) (lf 1130507971215212582) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522875) (lf 882806691967041556) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3252619) (lf 972867685371658276) (lf 188423)) (node (lf 59926403964941) (lf 9150611964845915668504) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448525) (lf 9371954915616207143002) (lf 14027448525) (lf 14027448525)) (node (lf 16040730801) (lf 1130517869235929162) (lf 16040730801) (lf 16040730801))) (node (node (lf 1140957193) (lf 1116987273641295883) (lf 972888582535184458) (lf 1140957193)) (node (lf 1396180759832092694) (lf 9150611975841031946284) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 135254830153878) (lf 1103463281961631756) (lf 135254830153878) (lf 135254830153878)) (node (lf 2056381) (lf 6494001586253917896712) (lf 2056381) (lf 2056381))) (node (node (lf 119307280507029) (lf 981901276328181844) (lf 119307280507029) (lf 119307280507029)) (node (lf 1613893) (lf 1008916274136809536) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 1130525562327777302) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 7010456379322219577356) (lf 3326229) (lf 3326229))) (node (node (lf 1335331) (lf 774702703086764056) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 1008916274808094792) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1603336999258325028) (lf 134702523826218) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 8191291198819703324692) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3539285) (lf 1071957876451164182) (lf 548875)) (node (lf 3020201989) (lf 9371765728147973521432) (lf 3020201989) (lf 3020201989)) (node (lf 114912724082885) (lf 8265123241897275113548) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040039) (lf 1103496269726875696) (lf 2040039) (lf 2040039))) (node (node (lf 221195) (lf 3441023) (lf 7674728331454972461094) (lf 221195)) (node (lf 3288719399) (lf 954857684640202796) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 9372063005305799114848) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 8781280757807751200776) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 116557292929088) (lf 8781623064364780814404) (lf 1812127763)) (node (lf 12416630936) (lf 8265042165009354391606) (lf 12416630936) (lf 12416630936)) (node (lf 16711950553) (lf 1103500665357533196) (lf 16711950553) (lf 16711950553)) (node (lf 9445881521099734106302) (lf 101164197134344) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10404368998033136959498) (lf 1026940571136852058) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377182341) (lf 1144030862041055296) (lf 125908377182341) (lf 125908377182341)) (node (lf 140202833862815) (lf 1130534358689366042) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457321) (lf 936825693676290060) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3375461) (lf 1071957876719599642) (lf 1335443)) (node (lf 127005338427555) (lf 900803495471939608) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436465227) (lf 1117004865827848268) (lf 5436465227) (lf 5436465227)) (node (lf 13355929156955920744490) (lf 134705074077790) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 13758472325) (lf 981868287690473479) (lf 882806693846089776) (lf 13758472325)) (node (lf 12819226791) (lf 9371846803936382615596) (lf 12819226791) (lf 12819226791)) (node (lf 12544200349672429731908) (lf 1130485978969063432) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114800375) (lf 6493929528659879837704) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295408787) (lf 918844284475113544) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956087) (lf 8412670160794827784246) (lf 69823350956087) (lf 69823350956087)) (node (lf 52233044189211) (lf 138001058529300) (lf 52233044189211) (lf 52233044189211)) (node (lf 3318163) (lf 972852292208869384) (lf 3318163) (lf 3318163))) (node (node (lf 1548429) (lf 123154362876000) (lf 1548429) (lf 1548429)) (node (lf 48933703852103) (lf 126450951569472) (lf 48933703852103) (lf 48933703852103)) (node (lf 1585320401323098192) (lf 1103496268921569316) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473717) (lf 7231871355800711905300) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 7674638258362913259556) (lf 10000343173)) (node (lf 58826892337187) (lf 8265123213309972791320) (lf 58826892337187) (lf 58826892337187)) (node (lf 1071978771065200842) (lf 9150611997831264501844) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 13503584176538181550126) (lf 1130522266879852612) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695889) (lf 954857684640038923) (lf 1071961177267748926) (lf 1695889)) (node (lf 12282388643) (lf 8412697176895033917484) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834291348) (lf 134699301781512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130745) (lf 8781343808202534502408) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159251) (lf 981896874993221643) (lf 12282159251) (lf 12282159251)) (node (lf 21475369008) (lf 8486529194683838267446) (lf 21475369008) (lf 21475369008)) (node (lf 9224371956933029609626) (lf 1130500273559961622) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 7010429357724455305228) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 1117019160485757030) (lf 10671579287) (lf 10671579287)) (node (lf 14027399305) (lf 8412670170690432434248) (lf 14027399305) (lf 14027399305)) (node (lf 7181492323) (lf 137999849930790) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 972878684514615316) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 3449251) (lf 828755801064947750) (lf 1237127)) (node (lf 11068532859376786243596) (lf 1116976278525526040) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085556937) (lf 9371972930014716657754) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248690353) (lf 1103512764146368586) (lf 17248690353) (lf 17248690353))) (node (node (lf 5435957257) (lf 100064618348598) (lf 1071971072872398928) (lf 5435957257)) (node (lf 101717107957911) (lf 9371981911925203976236) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 1103472078054785036) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007261) (lf 747672309632122888) (lf 2007261) (lf 2007261))) (node (node (lf 101715094462601) (lf 1026937269984591883) (lf 101715094462601) (lf 101715094462601)) (node (lf 55531042086981) (lf 1117002666804314176) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843421) (lf 1130493676758532122) (lf 1843421) (lf 1843421)) (node (lf 3277079) (lf 828752500785184780) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 8043555118842196099096) (lf 11208532131) (lf 11208532131)) (node (lf 981897982089117834) (lf 1026930673317609544) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15369789605) (lf 138000118366250) (lf 15369789605) (lf 15369789605)) (node (lf 3162443) (lf 7010456384819777716246) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 6272640667264605274138) (lf 1106053)) (node (lf 94569074278532) (lf 1008889885857677336) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 9150566957436944203852) (lf 112713566560397) (lf 112713566560397)) (node (lf 1876169) (lf 1130525564072607792) (lf 1876169) (lf 1876169))) (node (node (lf 1269899) (lf 112159246352395) (lf 7969930279830390702118) (lf 1269899)) (node (lf 4228243499) (lf 1035922479140831276) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 1117018059967381604) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 6493920521460625080328) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 123151745286155) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475160) (lf 9150485880549023481910) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711884953) (lf 1103512759985618956) (lf 16711884953) (lf 16711884953)) (node (lf 2105599) (lf 999900281473581064) (lf 2105599) (lf 2105599))) (node (node (lf 981871590588432522) (lf 119856096428122) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670170696942895236) (lf 119853881704512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140202699612367) (lf 1130496975964553252) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260715) (lf 828744804740546580) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1089541) (lf 3506533) (lf 7231871364596804927524) (lf 1089541)) (node (lf 1035923583015338118) (lf 8043699234030272217112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 8412697198885266473044) (lf 5302214727) (lf 5302214727)) (node (lf 7315742765) (lf 1130511271360757822) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 1026904286984699928) (lf 7969849220534656024624) (lf 253969)) (node (lf 1450033) (lf 8412634126500250615852) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429617172) (lf 1103473177297993736) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114783975) (lf 675614715594063880) (lf 17114783975) (lf 17114783975))) (node (node (lf 954846693886673028) (lf 1008916276754251848) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216672799) (lf 9371900852629469298742) (lf 69823216672799) (lf 69823216672799)) (node (lf 50033349713947) (lf 134700107087892) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 7969930263337716285448) (lf 3482023) (lf 3482023))) (node (node (lf 990895282450497676) (lf 1117015862219309152) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 44535120437257) (lf 139646433312832) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101321433) (lf 1103512761596231716) (lf 15101321433) (lf 15101321433)) (node (lf 3408183) (lf 8781397857995132813332) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 101166076182564) (lf 11074117765)) (node (lf 95669055742090) (lf 9150566928849641881624) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535388905489) (lf 9371981933915436531796) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718415) (lf 134704133701702) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302663) (lf 1026915282369413164) (lf 972885284000301124) (lf 1302663)) (node (lf 2523156) (lf 9371927868729675431980) (lf 2523156) (lf 2523156)) (node (lf 14967054487) (lf 1103496267042521096) (lf 14967054487) (lf 14967054487)) (node (lf 16711884985) (lf 828752500516749320) (lf 16711884985) (lf 16711884985))) (node (node (lf 13745439023113) (lf 1035940071326973963) (lf 13745439023113) (lf 13745439023113)) (node (lf 5570601027) (lf 1035927976967716918) (lf 5570601027) (lf 5570601027)) (node (lf 6510321755) (lf 1103489670912180246) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 7674512144379207122956) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 1144040757645852683) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 9371900862525073948744) (lf 58829979623499) (lf 58829979623499)) (node (lf 15504007363) (lf 1130517866820010022) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 7674728321559367811092) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1677795333) (lf 3187075) (lf 7969786164642314584102) (lf 1677795333)) (node (lf 95119232770189) (lf 7379517379178834346028) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 1117012562409242714) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 1130525566220091472) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 954863185621057590) (lf 7674728344649111994430) (lf 11879456909)) (node (lf 135802102669479) (lf 900819985864589366) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865689) (lf 1103475376589717516) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089087) (lf 8781397851398063046664) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 1035944471856726100) (lf 12416393365) (lf 12416393365)) (node (lf 117111478853827) (lf 1008918473160097856) (lf 117111478853827) (lf 117111478853827)) (node (lf 1826911) (lf 1130500273828397082) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 7453232280287582666764) (lf 3424537) (lf 3424537))) (node (node (lf 11476983971) (lf 774702705905336344) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 9150620998433449492552) (lf 44535388921869) (lf 44535388921869)) (node (lf 65428391780423) (lf 1130522265135022122) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457357) (lf 6493992586751244533782) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 7231889373497756303386) (lf 1597573)) (node (lf 1026915284114751620) (lf 1116976278525181976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301325) (lf 9150593979034708475980) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030211084363) (lf 134703329247300) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 9887652990688889487364) (lf 819738704125280280) (lf 855785095679164458) (lf 9887652990688889487364)) (node (lf 7449600047) (lf 7527172396562072010796) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 1144040757645885542) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 666607516339306504) (lf 2007253) (lf 2007253))) (node (node (lf 12013756563) (lf 126452897726528) (lf 12013756563) (lf 12013756563)) (node (lf 21072691226) (lf 8265060179407863906358) (lf 21072691226) (lf 21072691226)) (node (lf 119311307448473) (lf 1103472078591655956) (lf 119311307448473) (lf 119311307448473)) (node (lf 2105569) (lf 8191210127429340741640) (lf 2105569) (lf 2105569))) (node (node (lf 1810587) (lf 1144034160575987719) (lf 1810587) (lf 1810587)) (node (lf 98531217785703672605851654) (lf 1035951066443415616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9371954918371161129118) (lf 138001058660388) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391789) (lf 693635711173345300) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3424615) (lf 6494019616045590200356) (lf 4630585349)) (node (lf 3288653861) (lf 9150503878454858579992) (lf 3288653861) (lf 3288653861)) (node (lf 7449731143) (lf 9371927890719907987540) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 1103496270666399806) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 83571944275992) (lf 7969930285327948841008) (lf 647179)) (node (lf 4362477613) (lf 8043735273822407524396) (lf 4362477613) (lf 4362477613)) (node (lf 121510599237829) (lf 1103478674856214536) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781943) (lf 6051225685288554807304) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632912558071889926) (lf 1035937872303685643) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 139650796011694) (lf 981884781439172662) (lf 139650796011694) (lf 139650796011694)) (node (lf 12765561280206010400794) (lf 1130534358286712852) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178761) (lf 8781650052977196253192) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 125351439925259) (lf 6375596059) (lf 6375596059)) (node (lf 119311039013061) (lf 8265060189303468556360) (lf 119311039013061) (lf 119311039013061)) (node (lf 15101305041) (lf 1130500274633703462) (lf 15101305041) (lf 15101305041)) (node (lf 3391803) (lf 792714902975676436) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3424627) (lf 7969849213937586257956) (lf 13221798021)) (node (lf 26941055131685) (lf 1008889886529028120) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 8412724223781565628506) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1144045712428351662) (lf 138003608223814) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695903) (lf 94567060553772) (lf 118759604551750) (lf 1695903)) (node (lf 34638307581975) (lf 9150593961442522431532) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830153938) (lf 1103503963624030216) (lf 135254830153938) (lf 135254830153938)) (node (lf 893021) (lf 7453223270889304653832) (lf 893021) (lf 893021))) (node (node (lf 1261056275853246472) (lf 1117004866834595916) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15235326147) (lf 1144014369366818870) (lf 15235326147) (lf 15235326147)) (node (lf 6510321741) (lf 1130514567211335702) (lf 6510321741) (lf 6510321741)) (node (lf 3178773) (lf 6051207673089068548108) (lf 3178773) (lf 3178773))) (node (node (lf 1253521) (lf 139646433312779) (lf 1253521) (lf 1253521)) (node (lf 113813212455107) (lf 9150566955237920948296) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930162520133) (lf 1130525563401519142) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211591) (lf 999880487445512212) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 909828290939273254) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 8264961094718503436332) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399313) (lf 1026943867457142880) (lf 14027399313) (lf 14027399313)) (node (lf 2007267) (lf 5460866824533992112136) (lf 2007267) (lf 2007267))) (node (node (lf 14026940553) (lf 1026920779659116598) (lf 7969930293024530235454) (lf 14026940553)) (node (lf 135802505322647) (lf 1008906378532094006) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 134702523580428) (lf 66526426767385) (lf 66526426767385)) (node (lf 1720444884563640382) (lf 828759097586614280) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12416393353) (lf 1117009263874179083) (lf 12416393353) (lf 12416393353)) (node (lf 117111747322053) (lf 1117004865827602496) (lf 117111747322053) (lf 117111747322053)) (node (lf 12913153249393756454942) (lf 1103489671180615706) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 828759097855049740) (lf 3326235) (lf 3326235))) (node (node (lf 15235113123) (lf 7379517368183718068248) (lf 15235113123) (lf 15235113123)) (node (lf 51132727140421) (lf 9372062992111659581512) (lf 51132727140421) (lf 51132727140421)) (node (lf 13208400238163494748198) (lf 1103486374122078256) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244369) (lf 7969741119849947774998) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 909828289865531414) (lf 548869)) (node (lf 368677) (lf 8412535036313332006936) (lf 368677) (lf 368677)) (node (lf 100344237589254090412032012) (lf 954875278302806092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1892581) (lf 138000521019440) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609030) (lf 3359103) (lf 7231979452087373643814) (lf 900803498022609030)) (node (lf 846773498580074636) (lf 9371765739143089799212) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5704933395) (lf 9371981940512506298464) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 828739306377019400) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 109960223064128) (lf 7969930296323065118788) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 7527172402059630149686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 1130514566540247052) (lf 16711885013) (lf 16711885013)) (node (lf 140204310257855) (lf 8781442887394336833544) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1269787) (lf 1008926169741606923) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 1035944469373550656) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321423) (lf 1130517866014703642) (lf 15101321423) (lf 15101321423)) (node (lf 3326247) (lf 936849886958714892) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3440993) (lf 855785094605422618) (lf 1204363)) (node (lf 6912663591) (lf 8265042148516679974936) (lf 6912663591) (lf 6912663591)) (node (lf 990904631520952460) (lf 1035940071595622476) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13355938164705535475786) (lf 138002669437008) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 11611021453) (lf 900803497686532120) (lf 7969903260431649685546) (lf 11611021453)) (node (lf 11745452199) (lf 8486403088396713525292) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076821) (lf 1103463281693196296) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800679) (lf 8781316786604770230280) (lf 8523800679) (lf 8523800679))) (node (node (lf 5704458261) (lf 136348770959424) (lf 5704458261) (lf 5704458261)) (node (lf 4362592311) (lf 9371864823832450269238) (lf 4362592311) (lf 4362592311)) (node (lf 9150593986187708924056) (lf 1130496974890811412) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3227907) (lf 8781532959386884407304) (lf 3227907) (lf 3227907))) (node (node (lf 1220749) (lf 1026943869671735392) (lf 1220749) (lf 1220749)) (node (lf 44535120453701) (lf 125351439925312) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401457348696) (lf 137999715713060) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375413) (lf 6494001592850987663380) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 7010555471708161441828) (lf 4630683653)) (node (lf 162730271342600) (lf 954846691000483864) (lf 162730271342600) (lf 162730271342600)) (node (lf 14966972619) (lf 9371954912317672259668) (lf 14966972619) (lf 14966972619)) (node (lf 69826438291535) (lf 134703328313412) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187975) (lf 94562295316491) (lf 936853188446388286) (lf 1187975)) (node (lf 11879702701) (lf 9150539918246993887276) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 1130507969201946632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716307161176) (lf 693629114103578632) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100615985504407) (lf 1144024265575612488) (lf 100615985504407) (lf 100615985504407)) (node (lf 175926223028272) (lf 1008906379203444790) (lf 175926223028272) (lf 175926223028272)) (node (lf 120410684874907) (lf 1130494776001740822) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 6272559594774731063308) (lf 3178765) (lf 3178765))) (node (node (lf 1302679) (lf 1144039659006836836) (lf 1302679) (lf 1302679)) (node (lf 13490495625) (lf 9371864833728054919240) (lf 13490495625) (lf 13490495625)) (node (lf 1859683) (lf 1103489671985922086) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 101165002440724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3375481) (lf 7969930278730879074340) (lf 319495)) (node (lf 26941055082509) (lf 9371972893730832941080) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 8486529214475047567450) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105553) (lf 1103500669518282826) (lf 2105553) (lf 2105553))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 1071967774337515594) (lf 3288473613)) (node (lf 1396180759362191382) (lf 9371972904725949218860) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 135254830104726) (lf 1130484879725854732) (lf 135254830104726) (lf 135254830104726)) (node (lf 2105589) (lf 828753600028393480) (lf 2105589) (lf 2105589))) (node (node (lf 10268893321) (lf 1008922873824018516) (lf 10268893321) (lf 10268893321)) (node (lf 46734412161093) (lf 1026930672914726976) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810651) (lf 1103512760656707606) (lf 1810651) (lf 1810651)) (node (lf 3162391) (lf 7453178237092054122508) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 7379472332187444281368) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 9150593976835685220424) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13134568224772871192612) (lf 138001058709546) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408201) (lf 8781587009179482718228) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 286739) (lf 3277145) (lf 8191210135125922136086) (lf 286739)) (node (lf 6778363941) (lf 900803493190172696) (lf 6778363941) (lf 6778363941)) (node (lf 121510062301387) (lf 8412697194487219961932) (lf 121510062301387) (lf 121510062301387)) (node (lf 1892553) (lf 1130517867491098672) (lf 1892553) (lf 1892553))) (node (node (lf 352267) (lf 3506559) (lf 7969876236634862157862) (lf 352267)) (node (lf 4228259887) (lf 981879282807078956) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1035953265735155812) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 5534689829625983565832) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 116557561364544) (lf 972891874627551302) (lf 10134659219)) (node (lf 16644513974) (lf 8412616117599299239990) (lf 16644513974) (lf 16644513974)) (node (lf 15101272217) (lf 1130522263121756172) (lf 15101272217) (lf 15101272217)) (node (lf 9445881521099733975230) (lf 909828288926007304) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10671579283) (lf 1035947770123173978) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 1008926169741606976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070927) (lf 1103473179177041956) (lf 14967070927) (lf 14967070927)) (node (lf 3522857) (lf 8781559983183671934988) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597587) (lf 3391845) (lf 8191210137324945391642) (lf 1597587)) (node (lf 127005875298467) (lf 9150485864056349065240) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 1144026463994724428) (lf 5436465223) (lf 5436465223)) (node (lf 13355938164155175485482) (lf 138003608961118) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 13758734477) (lf 981868290710913048) (lf 101166881488944) (lf 13758734477)) (node (lf 16040452263) (lf 7822338316140471222316) (lf 16040452263) (lf 16040452263)) (node (lf 12544200349672429731860) (lf 1130488177992351752) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130791) (lf 828744803935240200) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876933) (lf 954873081225707592) (lf 10268876933) (lf 10268876933)) (node (lf 69823350956063) (lf 8486457137089800208438) (lf 69823350956063) (lf 69823350956063)) (node (lf 51133398278171) (lf 1103486372243030036) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326211) (lf 999873890375745544) (lf 3326211) (lf 3326211))) (node (node (lf 1810573) (lf 123152416636939) (lf 1810573) (lf 1810573)) (node (lf 44535120453641) (lf 1117019159478976576) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025212121) (lf 1103500666968145956) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506485) (lf 747678906701889556) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074084997) (lf 3244399) (lf 7969786163542802956324) (lf 11074084997)) (node (lf 7181017131) (lf 8412697165899917639704) (lf 7181017131) (lf 7181017131)) (node (lf 1712209) (lf 9371972926716181774420) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1103512763743715396) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302667) (lf 954857688331354156) (lf 107764488126532) (lf 1302667)) (node (lf 12282388627) (lf 8486484153190006341676) (lf 12282388627) (lf 12282388627)) (node (lf 14967054547) (lf 137997836664840) (lf 14967054547) (lf 14967054547)) (node (lf 17249018073) (lf 6125057697579801018376) (lf 17249018073) (lf 17249018073))) (node (node (lf 12282224791) (lf 981896878281670732) (lf 12282224791) (lf 12282224791)) (node (lf 1597507) (lf 1026920777712959542) (lf 1597507) (lf 1597507)) (node (lf 9224362949183415074970) (lf 134702523662358) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326221) (lf 7231790286609372577804) (lf 3326221) (lf 3326221))) (node (node (lf 12819095707) (lf 1117019159478976523) (lf 12819095707) (lf 12819095707)) (node (lf 14564270217) (lf 8486457146985404858440) (lf 14564270217) (lf 14564270217)) (node (lf 6913024067) (lf 1103492970520854566) (lf 6913024067) (lf 6913024067)) (node (lf 3506497) (lf 1071957876316946452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1368199) (lf 3473785) (lf 828759099599880230) (lf 1368199)) (node (lf 97318390292645) (lf 1143997876692402200) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432137) (lf 1035947768177016922) (lf 14027432137) (lf 14027432137)) (node (lf 140753461969072) (lf 1130534361910591562) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 5436219409) (lf 100064886784054) (lf 999917876880851032) (lf 5436219409)) (node (lf 105015777091751) (lf 1116987273641803820) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 1130493675819008012) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007229) (lf 7674593206973476683784) (lf 2007229) (lf 2007229))) (node (node (lf 119307280507017) (lf 1026937272601968724) (lf 119307280507017) (lf 119307280507017)) (node (lf 97926090784102505085681668) (lf 1144024264971190336) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832804045) (lf 1130494776270176282) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 7010501415318493364236) (lf 3293463) (lf 3293463))) (node (node (lf 11476967587) (lf 8264916047727113371672) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 9150611991234194735176) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 1130514568553513002) (lf 15369543845) (lf 15369543845)) (node (lf 3195211) (lf 8191048005539336503318) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 828753601236353050) (lf 1138821)) (node (lf 125355869642914) (lf 1026904284635594776) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793849485) (lf 9371927886321861476428) (lf 121509793849485) (lf 121509793849485)) (node (lf 16711983305) (lf 1130534360165761072) (lf 16711983305) (lf 16711983305))) (node (node (lf 1400971) (lf 126452897726475) (lf 8191327237512327004198) (lf 1400971)) (node (lf 7449468971) (lf 94565114052652) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 1144039658134257764) (lf 1728659) (lf 1728659)) (node (lf 9224480056518695862450) (lf 828743704423596040) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 123154631229504) (lf 10403111059) (lf 10403111059)) (node (lf 16644513944) (lf 9371846809433940754486) (lf 16644513944) (lf 16644513944)) (node (lf 123709622493385) (lf 1130534357749841932) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249067233) (lf 1071957875511640072) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269909) (lf 1117012563415990362) (lf 1269909) (lf 1269909)) (node (lf 8412670172895966150788) (lf 1117012562409111616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140202699612319) (lf 1103478676735262756) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309867) (lf 7010438369321756573716) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3539301) (lf 747687702794911780) (lf 872488965)) (node (lf 1035927981061849222) (lf 8412634115505134338072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 8486484175180238897236) (lf 6375989323) (lf 6375989323)) (node (lf 7315693645) (lf 134702925660222) (lf 7315693645) (lf 7315693645))) (node (node (lf 647185) (lf 1026904284635267083) (lf 882802288686039088) (lf 647185)) (node (lf 3288719405) (lf 918828889097732140) (lf 3288719405) (lf 3288719405)) (node (lf 119311307530437) (lf 1130494775062216712) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089207) (lf 7674521149379438624776) (lf 2089207) (lf 2089207))) (node (node (lf 1237015) (lf 1008916277022687304) (lf 1237015) (lf 1237015)) (node (lf 140200551833775) (lf 8265123229802647207990) (lf 140200551833775) (lf 140200551833775)) (node (lf 12765570287955625001034) (lf 137998641971220) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3514795) (lf 8191291192222633558024) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 1144037459715145824) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 1144050653250650176) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101321425) (lf 1130534359360454692) (lf 15101321425) (lf 15101321425)) (node (lf 3424567) (lf 828755799856988180) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 936849888569327652) (lf 13221601413)) (node (lf 94569476931722) (lf 9371927857734559154200) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750363153) (lf 1117009263874359380) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718383) (lf 138002668585030) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433735) (lf 1035922481355735084) (lf 999906881764573252) (lf 1433735)) (node (lf 20669825044) (lf 8412724198492798189612) (lf 20669825044) (lf 20669825044)) (node (lf 16577667223) (lf 1130517864806744072) (lf 16577667223) (lf 16577667223)) (node (lf 9445854497302812229816) (lf 7010501413119470108680) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945346069) (lf 1035940073810214988) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 9150620988537844842550) (lf 5033746499) (lf 5033746499)) (node (lf 6241869909) (lf 134700241305622) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 7969660049559096819724) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 136348502524010) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 8265123239698251857992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007331) (lf 1103500667102363686) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 909808493555925012) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1677860873) (lf 3219847) (lf 855785095410728998) (lf 1677860873)) (node (lf 103915728511141) (lf 7527091331768779194412) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027432081) (lf 1144034160576118874) (lf 14027432081) (lf 14027432081)) (node (lf 203417570787410) (lf 1130534362313244752) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 14026940557) (lf 954863185889493046) (lf 7969876249829001691198) (lf 14026940557)) (node (lf 105015642841239) (lf 918834384642506806) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 1130496974353940492) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826975227967) (lf 6494019600652427411464) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14563877013) (lf 116555346771979) (lf 14563877013) (lf 14563877013)) (node (lf 117111747289283) (lf 1026932871938015296) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701915) (lf 134702523695130) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 828755799320117260) (lf 3162395) (lf 3162395))) (node (node (lf 12013854883) (lf 9150359763266782461976) (lf 12013854883) (lf 12013854883)) (node (lf 59928551710789) (lf 9371981927318366765128) (lf 59928551710789) (lf 59928551710789)) (node (lf 61029808136231) (lf 1130525563669954602) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 7969732112650693017622) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 765696603746287642) (lf 1138823)) (node (lf 125355869642884) (lf 1143997876692058136) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793800333) (lf 9371954907919625748556) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030211084331) (lf 16443179078) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 9887797105876965343236) (lf 819738704393715736) (lf 972878685991010346) (lf 9887797105876965343236)) (node (lf 11879702699) (lf 7822320301741961707564) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 9372063008604333998182) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 7453151213295266594824) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 126453166161984) (lf 14161240211) (lf 14161240211)) (node (lf 172627486654490) (lf 8412634131997808754742) (lf 172627486654490) (lf 172627486654490)) (node (lf 136903762026649) (lf 1130493676355878932) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162371) (lf 882780298453483528) (lf 3162371) (lf 3162371))) (node (node (lf 10403094669) (lf 1144034161180262490) (lf 10403094669) (lf 10403094669)) (node (lf 12027736542807803314182) (lf 123152416636992) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1843297) (lf 1103486373316771876) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 738671707447132180) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 828755800930730020) (lf 1409392645)) (node (lf 2617548809) (lf 8043735262827291246616) (lf 2617548809) (lf 2617548809)) (node (lf 7449862223) (lf 8412724220483030745172) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324327) (lf 1130517868430622782) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385055) (lf 1116976279532273688) (lf 8191327243009885143088) (lf 385055)) (node (lf 3288702993) (lf 8265096202707324796972) (lf 3288702993) (lf 3288702993)) (node (lf 121510599237781) (lf 1130500272620437512) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023607) (lf 6125012661583527231496) (lf 2023607) (lf 2023607))) (node (node (lf 10256632915856673923078) (lf 109960223342664) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 139650796011678) (lf 9150566945342316298294) (lf 139650796011678) (lf 139650796011678)) (node (lf 122610379350219) (lf 1130488178931875862) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 5534689831825006821388) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 1117018060974129252) (lf 4228112407) (lf 4228112407)) (node (lf 14027399365) (lf 8412634141893413404744) (lf 14027399365) (lf 14027399365)) (node (lf 15101272273) (lf 134702523793446) (lf 15101272273) (lf 15101272273)) (node (lf 3440955) (lf 7674638249566820237332) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7231862348606289805445) (lf 3473779) (lf 882795691616272420) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 9150593950447406153752) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502259728) (lf 8486511200076538052698) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105583) (lf 134706147213382) (lf 2105583) (lf 2105583))) (node (node (lf 1695919) (lf 94565113888779) (lf 122058139484230) (lf 1695919)) (node (lf 65425170161703) (lf 9371954890327439704108) (lf 65425170161703) (lf 65425170161703)) (node (lf 122060287918230) (lf 1130525561388253192) (lf 122060287918230) (lf 122060287918230)) (node (lf 25502253148) (lf 7674584199774221926408) (lf 25502253148) (lf 25502253148))) (node (node (lf 10268893333) (lf 1117004865827602443) (lf 10268893333) (lf 10268893333)) (node (lf 14161633475) (lf 9372062982216054931510) (lf 14161633475) (lf 14161633475)) (node (lf 6241820749) (lf 1103496267982045206) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 6272568601973985820684) (lf 3195157) (lf 3195157))) (node (node (lf 1843353) (lf 1144050653854679160) (lf 1843353) (lf 1843353)) (node (lf 120410416455883) (lf 9371927884122838220872) (lf 120410416455883) (lf 120410416455883)) (node (lf 59930162520101) (lf 1130534359494672422) (lf 59930162520101) (lf 59930162520101)) (node (lf 3227975) (lf 1071938082557181972) (lf 3227975) (lf 3227975)))) (node (node (node (lf 684626317392527492) (lf 3441021) (lf 936849888703545382) (lf 684626317392527492)) (node (lf 846773498580123812) (lf 8412535047308448284716) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8265082710607389065360) (lf 9150612004428334268512) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007251) (lf 6051162634893771505672) (lf 2007251) (lf 2007251))) (node (node (lf 1450129) (lf 1035927978913873974) (lf 8781587032269226901566) (lf 1450129)) (node (lf 7010591510958326464662) (lf 1026920777310011446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210304249880) (lf 1130507969470382092) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1720444884563509310) (lf 7010555456314998652936) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14563877001) (lf 1117009265149542484) (lf 14563877001) (lf 14563877001)) (node (lf 125907840344261) (lf 1144026463994478656) (lf 125907840344261) (lf 125907840344261)) (node (lf 105785658228184424664121374) (lf 1130511268944838682) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 7969786150348663422988) (lf 3211559) (lf 3211559))) (node (node (lf 8338730055520019054755) (lf 7527091320773662916632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928820162629) (lf 8043735291414593568844) (lf 59928820162629) (lf 59928820162629)) (node (lf 15504007335) (lf 1130507971886301232) (lf 15504007335) (lf 15504007335)) (node (lf 3342673) (lf 6494019608349008805910) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p42231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20b2942c77f250721dc3c852818186027c93fc75110ea1d1a93ec6e50dc649ee025804d036947f622091fca4f310e421e8e528e631f9406187310eb549de39492758eaa030a939c35101860e743aa927190ca1f7a937c59d09b949b63c2881f0fc549ae03380691b9949a60f28258a4cf17dc93251fd81261b6c8fe526586ae0e8a931d1d5055249860168258a4bf0aa412c525d887a381a8f7c09523dd496e3b58138a4b3041408692071ae5495e027914ca4ab026422080e0a4a7493c061524da49a030a928c8650ed5493e3b588650ea949363ab924ba2e204e23d2c0c30eaa1ca43b581408e5b030c3ac82c50e5a1e92924d13f0cdd491e0dc81bd1ac94916046808f1ae5490e07780eb19ad49066b981b91a9148fe43a8766a47b012c91dc60f0105483e032920ea473054c03f51eda3da1cf291bc2ad00de0bbc1195235839248d23bdc8510ef548d615686d9068148ae36c82ef06790cfe19f92191c2d0cfe915833f0dca0ad413f82a9242548ae0e4922aa4670b6c19e5231837204e2917c2ad060948ae915833f04f2385c9178ce30db20d0415682411bbd48be915805522b238ca916c06b00fd48ae19f9229a4324892913c8770ef148963728283050e025c1549144a4470a1c8a2c1ef04b139461f786db0db210542088e611ca239dc034842f06a20e9c90f8e7b088e16742cf9144a44321d43ed521f885e01a40de80c30eaa1ca490ec7df0735486e0c680c30ef221dc3a9521983921b6490bc2a306810cfe719833f2425485606482caa4271b64908c1c90681483e086920d8186482e3aa92098e521dac09d5207839e4752901c10f02a10cfe8fa8df9067e0a8c70b825d1b6e097c68b82ad1bbe015490152058eda21443c15203a2b20904671520190ee1d7a19fc1c90db20d0419f82ad0546377c70b823d042e36da8ffc88910b147d604b91f4a3fb10441f45165813245928fdc72d0f0947e60be804b00fd47de445884590fa21128f7c6db23dd47d61548254843f44fc73d4217842e006c10f51f38db20bc419e51f1812a47be08b8194a3db21d43a851eb887639828f4c0d501ae0d128f3c50f09c1479636c91e38192032c1a251d180de0ab42fcc1ed04650cfe2fc833e8e6b01ac8f2408580d602122fcc5f923a21b54719473380de0ab40f682348bf3185439a86d915e62bbc8e883251556479c671860715d6173435385f9107a1ccc44686fc8bf317e48f185faa3cf238c47491e48e6b474427486d9064a478439a86a30c0e2bb28f2c17f010923a6345867b009e01442f84735864a474427491e10db218545568af111d21b84361886710de1cec39a88390fd6181c57685cd0bf217ec8f18ce323ca113c1d3866f1ca203ec0288082a3cb338c345867b1cee0eec07e83650106013c2f851e3875e090473b866b1c2d478635091b50df9477e00e91dd806208528a0c0512281476e35386fd23b3221c39d887990f21b7a8e8d1d12399475e07c807ea3ab1b6c8e9c0950329448e3509122a3a30bc471951cf8d421b128e6c68d0d06138a19fc6d9067b0cfc06d833ca3971b64158865d01ba0d028e4c557231d471e38a864f0e191ee634e837d0ade131239cc7390f71464e8c987baa38b1a7428386d683f307dc0fc86968e6f202c363873710e146d6443873b2369470e0a48304a38302a421451bf8d461b0a8dec6a10dfd46168c287baa37721a48dcc87d0f5146de43587330f9a0d1a8dac8670d8546ce227866ea36305242715199859a00ca2d4c6df0b52466443d51af82460b528d6c77302b946ae41487370f9e0d228d4c6a10d8d469e0f980328f931cec3e451a58d521bfa8d1c73b23431f241a4519f86920b948cec7c90f6722243d9519b8b4a20148ccc87d1049465e34e848b0a1215c409884c68f571eac1a487330f994656443919391121e9a8c8c5710de545a616a86df22d21eaa8c7c483095d463611382e290bb217433b518b88ee19ba403c86d100d462636c86ad0e19461e40c882b0f8520464448810a30b2224433518381fe0b2a8c0c86d0f5545fe1538252a2fb16948bdc86b10da209a8bcc6a9065a0b8a8bbc019005e0e428bac06b01f601fa8b7d16f09c5001603580f902e60202000c007000a000421783ad073604ec8b9c7e122e321443b6516f83961adc2ce516d81a60364019516b8dbe20c48b4c86d10fd07ce0f881f30d2d459e04c8cdf22cb111c1f651638daa45860c08526a2bf01ac080817f079602028aec44b01c1456e2b58424a2b303e4035915782fa01fa8aac0f900d605fc1e28080a2a714a436c913f228545460bb8526a29f15ac214514d80d60f34041514b8d321ab436b514980d603ec041514780d60f1c0415145873611643ed85c390ea1fe2272c4e50d0e137a2dec5c30b7a1bca8a1ccd30a66337a89dc09906b244ea8a0c06b01fa0f04041513f839616dc89ec4430b3944ee206844107c944e636f834710f621f43e551378ae60c8c37951358ae61bca899c55907aa18cc29b86df102244c64448878a25f0aac12a512d8d8a178c895c869105f21f441751298ab218ec13486df0f3e215c44051278d1a19fc892c56b0de514e62ac83d50a7911ee2aa853888cf119c23d80e0a2471b1437e912190ce447e4448886a23b13dc364511b8d4a1b1a88cc48f092200ca88bc327063544560fa82a70475) (q (ReplayFast.packedGroup 6 0x3d413c82ca8ecf1b1c16d812325da054c6bc816902fa060469f8caf1b12019401c92f71af606fc948876710ea1cf497c8d7525fa01f497dc0ed25f54bf61dc92fb8cd6361a97cc0eb00fa0ec46c052f785de486497352f1a5ba1f32976cd7925e24bb465752f1a5e20c5c97a815b0daa362297ac6d914de286c979c32b25494bc636386d91af24bb4657823f1ade48ac1798d7b1a7e0554977ca6f0656286a976c12300d61b9437181b524fa1c92975c1f5054e0962974c869239d4b9e6b782411ae94b8e1d58d7ea5a30a8411952cf8d8a482636f886910fa21ea8fcc7ad23db215c3c651e78d061a340b4818109c1479606191ed00f91b1e96886c6a3af0b544ebc7b10fa621cc8e748e9a5260b523ddccaf00d601348eb45f9854217e2363c6c70f762c0a3c9d2090f2521ae8fc8dbc902721f440947bba59e1aa4971831d0f761efc3e2888910da1f4c3d387b711220b4c17282e3041608fc09b822710d6275c64a86ff23ce0c4c70d8cc323ca23a403f486ba34a4b9c30485750db61a0c3468c6f0aee21ac64152e78aea1b6c341868d18d215dc4358c7ca5c71aa4362886910fa1ef496252cf8d8e1b645da46c78db20cf496c81370d8e0c743dd87c511121f4c3d3886711224b8c97292e7259e0b4c1058613192d4b3e18e87bf10da1edc3dd88890f4e4b3c8bc823d05a54b9e36c8ca1234a479e36c8ca10db631d4341868d0aea15dc8f38c88a5cb1a9436252e38db20cf41868e1aa5c315d436d86830db21a345378a530aee2974435c50d09c11b1e36c8b5d067a4b6409b86830d1a4b845ad86a106921f343e8886d0fa621ac44886c7237a13a42ba84e0a5c30c743dd88890f4e0b4c1058613169d468e8d187baa5bf0d2496bd2d70f9545ee2d3917b0d8d4b76436886aa5b71d6406152d99af647bc6a9480590fa201296bc87d0f7a0c7296ac6d915e20cac54b52d39af61a3c341830925a31b64968832706662ed2968c6d916ba0cac58152cfa58a1f261a387c90f754b36239866ea59738ec21c8e44a593025412b8255005a036c8ea51ef839a47ba963c037007233fc0cf8d30a58b0ccc18e48879112221c8de475f8ebe21dc39f52c39ae618946c240b7a3e648d405b8dc1047a09046ce8cc301f20ad437092570cdd4b0607c816700fd450e8a18caea57f0ac41a052bd888a038292cc0651bee49640e08140a5770d5c00952b38db2074c1788344a55f090c6c840b7856a02dc8f991f8a51f180432e40b7816e47ce15892128af701b40e991f2816f02dc0db857b00d648cc8ea80190f29490e220866ea46749f48ac51f385e205423cac17d23ad15ee05b80b9036e0a3403391f50db61b643ca8ad115e2090495881890af632ec65781eb23aa09440168019005e041408887930432459c65488650bde334c3938ccb06a6011c0094795816e0cfc8fa91f32426034406f8795048232ea3cac625048206dc36d8cad19a606e41f68caf005e475205bc2b5067e0a3403391f523e602dc0a99243246609040be8175195a32ec654808f03d6041c09c876d10a21e549478251253a4aca925d24b251d4a4609c810d020e346a947c0670eae1e0c0618647045148ce36c9232a4870cfc19286d9047a490c19e52638d4a4a52921c6d915e20c2c57982d30f621e9c3e98889106e21cc3dd86c5063619c4351861f15da178c3038ae69b2b36549478cf6a2a71b848d9472581e201fa390c06b01fa0f3404340b7a3f20cfc95791f305221b6c36c921301a2037c154833d05b602dc3929225015e06641f4872124c603ac9218cbb195e454c31282c31729498e92292908e4349146c28d5d19a6043407587a4816f1b6c36c80b7017a10cc21c843f087a333c93187210e8e1ca494bce65227e39aa394c6db07d24a5c1f78037013d1c9636c833d05b6484c15480df01a2019c14886db0e4a0fb494e802f240e491406187550e521e041208cbb199e49060f585f704511c96392824119a51e4643287808e4b1b6419e82db24260aa48f980670522024439281990f2218949209291848232b4657810d0f49490636d80eb248632bc8a982bf15a11e466a4925925224902392c09100ce0a4495a80c30ea61d5439287290f221dac95d8d4924b249040cb92b8a577024414881eb0c4a0904128825f19494ae66a48d2719764ade0aa8138a56b03ac0738ca4a56703ac948862519a54ac611e824119653656133825f1b294abe03581c901f201fc93e801923a94a6e0b6807e8e8321943a0526380ce0a443a880c3087a090466751f9a3e648d493191f90dc21b6c36c8d47253607049248ddca4c70224046808f1ade36e40e79262a3f3038c0758cb700d647e294dd2351a8e4a6c19f92a905221b6419e82db0f494ab6032813aa55718946e852a9887a37323d2c0650f4947e607580e7196e47e4679529b820a043494d52a781de030a952c2d323260c72951c8890f754a86080929f8b7e078a94ec0eb01ce490c8fe8ca4a537481c6b7529981ba0d1294bc6db01320fa468284111cad4a561699293a3761b12920c09124821e92948d1f501c603bc07580e71be232ec67b81c900d605f40258081012602c423681e2a51f09746774005809a0012946cdd10bee394a945c8770e914a266b785f71b0144c633b86df22622162943d1d90dfd1cee39d88870dfd47fe2f1867723fe) (ReplayFast.packedGroup 6 0x345a9acc53326b24ddc71d82ad05464dd29bbc53326e6007c8f5808d037a4d6414480630a660a7c70580eb01a24bac73782a91c761be4946875981861d6440f88530c994dce18c8deea6b314cc9b9853326b14dd66e882411c154dce6f792ed0db20c641a08e3aa6b3025c9759358a653026422486db26514dbe216806306ae4dba9b8c06326df0ebc1ce536d85924dae05382869b674bac12c8ddd03de08fc6d9536980c610ec93b8e0299f703ac0728cfa9c07018c3ef839d075637241208e02a6cf378c9b1c2411b714d6e43a87f908b54ca61f6802526514aee04b825900464aea994c6db01324d9c1f452bb8dca025c12a825901c207bc9b1521f8862062e03183af0741007e0c4818b243e007c06b82b12576390a00fd32906324aec6fb8023003e096299ec02501c1487e330933d011a1b8c36d935b013211241f483ed069e0d64214809b26d20a241589337243e38e29b4d35b01321b6c22483e90dc60fb41ac8429004a4da29b2c25d016d4d6e99e853323e638ea99ec5330db60c649ad8023003e009406b80d904b24cf295dc08d25da1b9418c8df7012e4bac155825526c209646ee8e6b03ca07bc14c8db300764aec73a844526c94aee03180ed085a030c3a988770e464aec72e5369a5da02a4070536788ee03829adc53306324d6c6f693611ca54d96070866526c703dc1435361812e0aac12c80310db611241f6535b8632198429992ed0dc61b6c9af809908920fa41f68031069e0d64214935b01e64d7407082ab1be14d7e6f7809725d60aac9ac535d811a487e07683af243d4d6e144828f01c2096407a8de2a6b309646e881ef1b5708fc6d553579c0e199472b53379c8638fc67f8533266d4d566fb8cf71be214cc8fe8deea6a748ac6f3475b8eb6030a9a8ce39269f0c646f6534d9b3a37b29a5c8650e4d4d269868de9052e39129a3c3ed26120d6471a45818df216029a2c3ef07d104ee0aa813aa6871d9c9a0d2c31b190f6e31283daa61b0a5498653098eaa21943ef834f0062018c1d5930907394cfe16d8232a67b0fb46f7533b8e620e82971c34f06b24b8c1cd52ed8d061a340e392eca4b7219492d5279a4f2398421a8e6ea6731d440615337a3fa38ea99ad311051e37a2999d33305360a746e253339bbe0a6472253318db61b646f48def0df214cc639532f811a3724679803d013d4c2e2fb930aa65b00440c6485b90fa216c33b532b8f0a207c3b78140a653484c7215327863237da992c137264715d49895305864e4c12990c6db0db22bec1998b98a63f037406d86d90c1a197298ec25b263700dc04e53198be6197298bcdf91b1236da98ac09d19e54c4e341868d09cd4c4614a828b1bfd4c3e01b803919e6067c691530d853a37e2985c3ab07394c262f98234a60f02bc14251eb887e47aa982c6db0db20cac5a0530384b60b2a6cccd991bc6451604b9144a6034c046c64d8983de3622980c3191bf14bfe10b821b25fb07bc14152f7853e36e297ac7c70fc94bbe049827304a949fe93f80c2a5c3015413a81ef04294b563a980c2a46f0c646ff4d9d812e4baa6c8d2f10699362604b826f04ad350e0f692369a3f05d418b47bd80c6039404e807d0f1b1d043a5478b80de17e23b3c0751a861b1c97087670f1a347c8f780950dca1a3c34181c523aa06640109229061208849758283056a0a8411a860d048a1e3c3c587d310da21cc3e691cf0f7a2eca6a1cd1f00ea02540e291d5033200b43dd4d1f80ea47bc3b38d891a864b24363868f0d0606640cb8d1f02aa367497a81dd1b220c246d092d51b2a346c6cc4d91a4320bbc6cc82411b21362603a86c71b120854970d1ef0d1e1a0c01681ed240e0c22952c2bd0699362604a86db003207140ca478d80ea066436c876723de02543638d8915e21b943478683254a0b4c19287ad0612215c11092eb0f1a0a0c15a82449b1307148ea8019005a06648f7868f0d06096c96482151b2a366490c80ff0612346e15082ca8f7b0cac1a34767840201d404a86d9038a47540cc802d040e1eec5788767152d1eee3728287050a1ea614f82588ecf0cac952831d04861f2203bc87d0f7901d603b87671a361eec03b80751aea1b1c1208d791ade4bdc1798d7b1a7e1ea46c4815925211ea66bc807725a51e5e434816590fa1ea416a40778ece346c0ba8d7880eb1d9c68d807500d6013407d817300fd01d665786c70f2e48640b2815300ea01dc347868306024b4e36a831680ef1b1c1798d7880eb1e5c90c816500ea01dc0a992e10ece346c96982a101fe0b2c12d92ef03c6167c2df85b5034e361c6c58ceb0862117c045809d25f71ffc97cc7c70e9d4bbe341868d25db072c27352e18f2e1d9c68d86d900f60594151834103a6075c6c58d7902f64b8418b41658ece346c363868f0d0635ec948817b02ca0c0a948c6d925dd1e5e6c4929125fa1e5a948c6830db21a34151834103a6075c27047979b121d9c68d86c70dc619ec34786830d1a35ec07f9291060235bc969823f0532043c0b18d6d00b204d426285ef042e086c12d827904de07946758d73248a039401b8251013a1d363cb881f0e994a4603186c705424a4497d92ed00fa05646bc82f31a7d4bb639e8875109a0a8403787671a361b94165866b0cc6361c6c6829d086619242f9823503da07d40d38284a52300dc01d8ceb1ada))) (q (ReplayFast.packedGroup 6 0x44fc6f84dc98db6111c04c83ed06b20d3c018832500c637ac975936104b24ccc14f80c30eaa21943ef9377270a018c1cd83a3075617dc6e44deb8db61b6497684470b3a167c04c83ed06b20d3c1f483ef00c637b46f58e3507561f6c3ef887510ca1fe43aa8459018637c414493292619487e00f86db0db2487c9a28433087244fc7325345a43e0a740dd801f011a018c061875510ca1f7c9a28d9d1bde37b49b4cd9d00c60d5c9b48e35a5da018c36d86d90b3a0e6c1d883af1c694da62218df126bb0ebc1cd5345a43e0a740dd801f24ce33bc9a29384a6b303cc0705345853a06ec9ba808d00c6030c3aa88650fbe4bb436d86d906ae344c6de931b01be16741cd83b1075e37666ec85b31ba94c6e04b825903de4aba689c35700c6030c3aa88650fbe344a677c097053e3624735825504b633ba98ac0ff01c133be046806301861d4443a874719de00ec11f931499df1d4443a8747011a4c6c6775267853a02340dd806301861d5443287df1bde36e46f6806324cd487e00f921f0db61b647379345085a4d5689f8e76a68b37e404b92eb064a4ccc0dd808d00c6030c3aa88650fbe398497686db0db20d5c9a283b1075e39e473b84430b6616729a2c06307354cde6fc809725d6377c11f9316a43f1b64225921f265f0abc947521f8cc64bbc90f931da63a394c21686611cad4c7621a842f0cc23992977c28f053236f290fc6630376023403180c30eaa21943ef93850db61b64976844b0b3a018c9af835707460e6c2f983b1075e19741558e359be216cc6fa40a3821a0b743d2401f8146007c18c8e431b67487c997401f8146007c6fb809925d6377471a8099053e36ca00fc0a3003e03ac70a80ed0cd639d2735c29f25dd007e0518e6b003e390c98e932fa46a377298ec0a3243f486471a472985520d0200fc0a3003e3674993401f81464c9c0518ddd003e39ec21c808d0376018c14e80c30e5238d61208e149a2717dc1d14729812e1d4443a87470146023414f92ef04aa4c7468940a381461ca418c8e3501ca03b491a93369c6b028c00f93590e520c647228297013247ac0de808d00c61b6c06187510eaa21d443287470ff21f7c99792351bfe38e490f8e3f1c6a4cda701c25f1c054cbe00f91eb01464d643948319265e391290fc09900c6487a997d2ed05424c2404681bd052e4cbc71f922b1c4d4cbe9ae80632617030c3a888750ff21d5443287df0132487e36d83af08b60fbc1cd834f07d538d612f84411c074d149bd472981464d6470183191c6a03ac07280ed266e0a8c3944e35803e4d640518e030632391404c86db01be0fb41ac834f051247ac0de808d00c6030c3aa88650fbe38d4151938526d217dc4354e35803e39140318e391b8a4c2c71a4e03a6b24d5470180eb01ca03b499b92190e51380e051801f26aa391414b86db26b202648f581bd011a018c06187510eaa21d443287470f024df49c2921f26f247f489d844107d20fb41f7834f1c0617dc997521fa3d602340de8e45052e018c061875510ca1f7c9c385f7243d4e1e6e2886b90d637029c2cdcd0482381a9bec01f23d602340de80a326aa391414b806301861d54432878126b24bb49849387011a06f414b806301864df49c25389868238e29c3d3791cad4df69be935ca70b4bb436c83411b894df63aa88650fbe17dc0c5530981321b6c9845379852e4bb403186d91baa38fc0f585f7068a0b6c114535da43238e29aac31901454cf61ac80f508514c2622081031ca34cf41f640a3a5da1a0c36c868d014639446ce8de9055a49661a282fb09cd39460518e5124b20aa414f92b39b8a49de1208dfea4b3394400f935925da1b649be925906824cca92cc6db0132096401883eb07de0fb422081ef04aa096c8f581bd011a018c37080c30ea221d43a393789c8b0cfc7224e5181464d6400f91eb037a02340318df91b7237a414d925926fa49dc7285259814637a415193669ca31dac97686d9068a0b6c92c8d492566379a051d3590132007c8f581bd011a018c37286db1ca2037c14483e907da0fbc018801d069e0d640518d9d054237b46f58de326ba00f41d580eb26aa030c04d8751050621d43a387d501420dc46ca85db0431028e9ac80990db6394406f83ed00620a24984829f04ae028c07580ed0e5333ec8fe8e0e8147096c00f935923d606f49bb86f92702113c8fe808d00c6030c3a888750e8e026436d83e907de028c3948cf3270717dc3ac53818dc219ba9bbcddf0482385a984d35901321b6c72880df07da0d3c144801f1bda37e49ae937701ca4d52728d3590132007c8f581bd011a018c36d937d1ca201bc6ce8ded261a030c9c0913b088237ac98483eca70336746f883af23d602340de8063261a030c3aa88650fbe1d4443a87f9031617cc03780990db608d401883eb26ff0fbc22d537d81324bb407180eb01ca03b49aa8259004603842208e0f25de342a728c01f064a4ccc36d9359013247ac0de808d00c61b84061875110ea1d1c728937704aa096412d803103de0fb41f5844107de4de633792ef26f24dee01b80a0a6f333cc11f8ceea6ef007c8f5808d037a0c94999806301861d5443287df0ea221d43a386db26b202646f68db90bee062c6f89355088200dc9a2809e9ca3026404692ed0db637e412a825904b600c40f783eb1b6e0fbc728803b0142) (q (ReplayFast.packedGroup 6 0x1bc00f818725da1b6c36c80ff01c2268c37c93009b4f48646d343db86ae0f6a934c44b09cd369e6d38e390ef236749a78da79b4e1de400f808d00c60ebc99681bb037239e47228d53088e38ec1ab93990fe221943ef9268a65b1de46ce8da72692007c046806301864cb43a988770fde4d447218e45088e38ec1ab9398a6a31de46ce8da72692023403180c3265a0c6499dcd9d1bee111c99bc75510ca1f7c6ce93691bdd4cb61d78da70ef2023403180c30eaa21943ef92f7264649a69348e1aa5ef0234031928d81860c643ab8851103a007c2c09336a4d30a8403782f3047217cc1d04da78ef236742258e791b4e4d4273cc1bb037a390a6d3c08d00c639e40618da724d20a5470d52698ef236746d38de69cf3369c22483af1b92386a6d3c44b0ef20a8403786830d1a194411c82f309cd06263aa88650fbe4dbc9b881891c751e063328e268ef348643bc87810cd638fa3c0c779003e4bb43c08da70cc64de49768187087a49e473b9309053e4c026d3c42b0cc647ac73d843d274d1e063c087791b4e06ec04680630cc64ccc061875510ca1f7c73c8dd926f139e636d86d925da16740318e771cc216cc73c928c9b4f007c36d868b0d061b64221844b243e4e546ea86050bee31cc1958b928f031de400f92ed0db61b643c086631b4e37746ea8ddf0df2040c4cf89a301c20c6497b4da78f02198c00f92ed0db61a2c34186d90c0a4e9c99d85f7131e31cc18c86f9274a37da3c0c66326664cb40dd808d00c6030c3ab8851103a007c34586830c0a4d7c0dd808d00c6030c3aa88650f02037c069801f0db61b6499d85f718e60c6419986f91bee49a41144779a72e369c6e2877925da1b6c36c93b10b3a198c2cf8e39075e4e246d553b1803e023422584471c72391471d85f706ae4dbc9cc93af8fba4eb643b87ee9b4f369c9cbc42f0866198c7304da79b4e198c9999396a757025c14f80e0a72f198c04681bb00c6030c3aa88650fbe36ac996526781320fa26d5c063075e4a326d3c1bb0ef20234031844b088e4ccc061875510ca1f7c6d38dcd272e37426d3c44b088e369c18c808d0376018c061875510ca1f7c99b92670bee36249b78daaa75310c472e53a78db61b6472e8e610df2267c18c8ded274b0a7c04b825526ef0b2407047798ef24ddc71c539987b60f5c6f483f51cd633fa9bbc77926594d7e6ee85811bbd4cee18c9336a65b37346d3c3191bda08fc6c48da68ef30234031842f075e1de433193332676390c0de932ca6771de43319333075e10bc046806303764cb6061875510ca1f7c94652f99b7239ac679528d87360e841a7835727464a347374779875e10bc04680630ef2390c6e281bd0cc6391499985f726751f9667f8e6b1bd11de6217808d00c606ec3f2933301861d5443287df0ea621dc3bc81bb075e10bc00f808d00c64cb41cd47e5889206ec06f80d3075e10bc04680631b92030c14a829926be36e41ab8e6b04aa0e6c679825b0fca0fd497c937a9b93018c3aa88650fbe0e6c0c4c35706324d7a00fc01f1b92062407580ed22a648649c84189a732062436d9377003d4e6622786e127324e9490c866ea74b06246e48e38a73337240c491f31c7133be06187510eaa21d4432873d0fbe01f4003839a831333bc00f86db0db2062489f9380a2a71b6c36c91528313062400f86db0db237249d292ed0db219849cc53a58562454e89f8e3e831333bc36d801f0db24bb40c4859d0b3e37248a9939d875e10bc031939d05624e241cd834f06ae4e8c71d4cef803e37246779328a73f0bec1a2539b9b3a1b6c36c859d0d061a346f88de90b660d1417d84e299df4e7c97686db003e1b640c4859d26fa372467780630312007c36d86d925da16742cf83af085e4e6a9cec42f0db219742f9939ca73f372400f939f26531b6c36c913f243238fa6ecc43d0db61b64976859d00c637641a7835727464a3499483a0a7471b6c9d0c09907d9376621e86db0db24bb42ce806307360e8c1d885f71bb14e7e6e486631c8a4e7c2fb92191b894e7e0318189003e1b6c36c92ed0b3a167c6e486631c8a0ebc21e939da7120e829cdc35707364e263ed88750ff2117a0c4d2ed0db2037c6e4938925da1b6406f8dc9003e110c0c49399868238fa0c4c01f0896110c37081890cdd4e5e1d7806326a5062600f84471b920624677d2191c750626215808d1b92007c2258e4519de0a5c0318189271f030c3aa88650fbe0ebc9a9c357073533be00f844b08861b843378dc919de36749a98de899df372421580df011a4bb436c8189271e38d46778e6b068237a2677cdc9003e112c722842b19ee33bc679538f9b92007c2258e45088e10ac6f78dd119df0a6c6774e35806e0d5c1fa809f0e9621943ef8e349b93007c6e480eb01ca03b49c88319271d4e562218e56a72701bc15080e0a7231b6c36c913f1c1d4e3e36d86d9227e4e366858e6b1be14e2e6fc8e6b1a2d4cbe36c8433265e39829c3c3b1075639329bec0990db60fb41ac802507d20a8498480e101ea453a6e4c3191b914de636d93778db244fc72b535d8db24cba051c1bb011a028a9a2c44b1cc14ca61d883af1cd216cc7324e79876239e290fc443089639da71ac06326b937260dd801f011a1b6c90f8099088e0fb40188dc91bd64bac9b08259053e4e1421e93769bd71b6c36c8ded085e) (ReplayFast.packedGroup 6 0x7ac0478e349cbb47bc9894d178332345a71ac2dd02aa492c5ac4e0f9bf217dc6dc4e038db237e46dc8d490df20b745ac4ddd81da10ac00f876700c6363414e8ddd1b3a491496184470b024c2a6eec01f1b1a1d9c6b78e032586111c6ee4e03803e37ae6c4823f1ad9377600f8d8d1ade17dc341868b0c0a0a74076842b00c61b642c08d8b0df227546e4c0c30eaa21943ef818a9b4f361c6ccd1ef09cd359614c8db89a7702540ca80212629342e00f80e501da342c0cc8d8698df04ec69d486ba4421cf2322c01f25da1b6c6bd8de9012a19123f7c01f25da1b6c6c086451bd91de600f92ed0db636146f78645a4c206522c0c1bf038635948f78d8a867f030c9ad87508313018c048873126dd007e00f818901d603b419f85811c1e47cc6374581a4320cfe0c480eb0b020cfc91b4581803e062407580ed0b020cfc67d93911bc6024c9758da71c0d0cfe0c480eb01ca03b4335833e8b03062407680eb25da16042228665246e1de22c0c18901da0394075833f9c1e38fc18c938c831319142c087ef03120cfc91a886b04824aa20c4c6610c8a06242c0842b1c1e4d746cc47ef8fde0c642c08ddd23d606247228dc91c85377633092470fdd376698293208fdf160436d86d90fde47ac6ec821f087a44fc72e421f8db61b6410f4dd98b0247ac0c48e771cea372621e937890d7497470b47ef8b021fbc6f6843b1bd637da3f7d36126391de67078de305564aea2c0c6450ef216043f7923510d533fe06f8340932b04340dc87a48fdf47cc2c0c5811c6a16046e481891cf2023403187790c8a26546ce933501861d4c43b87ef0ea221d43a3801f0db6376471f8e4507b638ec04c91fd0882380c67f4dd9863216064ca8d9d031237c46f48dc91bf239e404680630ef2191499a80c30eae214440e801f0db61b6489f8581264d37260c489950db20abc6ec83191b9238fa6ecc2af1b3a1b646f88dc9888a4a3a4d1d2ab1bbd26564ca91531b9926563bc89a30ef2265400f81891b9239e404680632666030c3ab8851103a1d5443287df0ef2454c6ef8db924b237642c08ddca4b3037c98d515384821de273cc1bb22a639e2923c189063238fa6e4c6610ef206246ccc2411ba91de60c48645003e383c3bc8dc918df31bc70349d793ae0b4a637d2351b7a385c37286db0d161a0c2fb860518de08fc6cc824b0c4a093c7058acf23fa0a0a6cccde3055236623bcc6450ef2381a915c3191bc51de63228dff037602340318dc91c2e0a74061875510ca1f7c0c4801f245636743bc8de2a457385c7078da7088637626e4c645031219847074189831210bc2198e6123e610cc217842d1cc24ea471c8e5326c20c646f54189889e191437081890cdd21ae120886a831347cc0c493370c8a4e140c4c44f0c8a1b840c4866e9b571d5443287df1b55369e341868b0c0a1b6c36c8dff1b7a385c70a87818df217dc63941898f020ebc00f86db0db218f40c4832505621974307860d17be448c5ee41898f024d7497686db0db206240dd8e790b3a167c9ce418983121de44d1c319132b09046e247798c8a48da0c4c6450ef20624977828d1b8906263bc8781011a018c36c80c326c64d84155931903111de63228dff1bc64d843bc4781889e1914370866f132a037c97686d908961e0473c939f248d1e06225899501be4bb434186d90d1a49642248645011a018c3c0931101861d5443287df075e018c6e493531c751e0622489951b3a0ebc3c04995889e1914370866f01be4bb436c844b132a0d0473c499581be4bb436c8341089219149598779875e1914046806325de1de23c0c645011a018c6f18de9051e1de66e480c28c8b007c97686db0db20ad43bc806f05421e042158da724d24d349ab91eb0632391421c922b020603844d18645132949a66d3842b054210d421d922b2612199493c522b8db61b6473a8e6526fa16726d3c42b0db61b64217842d275216749be8e528f03369c3c081bb24324ca473c4781a4321e0499b87789c6b0c6471c4db39cc2111472b47819b4e1de4150808d25da1b6471a8325068a48ac16d82fb24d21e0419f92f7021a4c8c6d9939b052e1e92934ce350ef24bb436c82a1068a0bec6d38d9d003e02340319269067e4c8c6d98443088e37c4732829725194bde71a877925da1b64150834505f6369c6ce801f011a018c6b08d4926120a5c6ae928d81860f6c9d68752a4d31a0c34692689c6b369c3bc82a11b3a007c04692ed00c638d4331934901861d4c43b87ef26024cb404680630ef236743319349251938d66d387791b3a02340318e3525ee4d24061933b1c7e110c721533b8ea621dc3f78da70ef2367400f808d26764c9c2218447243e0f6c73252f78896111473a4e359b4e1de41508d9d003e023497680631c6a4d24061875310ee1fbc97b93019bd238fc722930907b638ea71ac4451c7e0c646f84da78ef20a84037808d25da369c98081bb243203fc0708093013238e467f8e351c754c0690c877926024cde71c8d9d269d4c066d387791b3a007c04692ed00c61b6c36c93010cc64d24061875310ee1fbc9968de91c8a390c1ed859d26fa38ea996c7791b3a4bb436d86d9264e16749be8319266d4c066d3877905423674037801f011a018c36d86632692030c3a988770fde4c046f48e4507b638ec04c9346a603369c3bc82a11b3a)))) (q (q (ReplayFast.packedGroup 6 0x11249ae477985be04ec36d809925da1a0c34687ef0edb47bc243c195005e0fb410fc44709cd04ee00f87670eda087c6ce8d1723de39e43b6821f1b3a345c36d809525da0654088810505be33ec8f7930d0ef2018c36c813b1aba34e46f78155011e121c061842b265e47ac94b448780c6482a09dc76d043e367468b86db012a4bb40ca8111020a0b7c67d91ef261a018c36c80910276030c21b8439085a4d5473d413b803e1d9c6ce8d2300c61d54432876b02761894693413b8eaa21943b580630275087e3b682df003e1b6c36c86e11a260b7c3bc821f1b66381a10fc76d26660b7c3bc9153090e33cc21b8439085a087c73b4cf3a592096c04886db012a4bb40ca8111020a33ec8f7806301861d443aa887510ca1d1c3b58d0b04824c3c04e8cf304ea4aba685c0631a9a34a473a8dbc890f121c73047798eda0b7c00f87670ef2367468b91ef19f639e49868d170db602549768195022204148f79279003e1d9c0318d0b0122030c3aa88650ed6348c69b8625027704ec69e4d3780c6349e09d8d269a4738d46b44d0b80c637bc6ae8d39011e055490649a39c16378c3128e168ef31db416f801f2666342c8f787790b0236ac4d18da68ef30b7c3b693331a161b6c04a92ed032a0444082802d0d0647bc67d86d90d1a1de46cc876d05be4ccc72e8d0a8ef3037c12c87789a1749e400f86db0db21b846c68d851ade342c689d2490b01342e048801f1aea03ac689476d8eda4d7416f93850eda4d743b68d0b23de36ac16f8cfb1a6e0aac69193749b6709046e84dab803e4bb436d86830db21a342c08d999b56167267dc19919f5348e1ab843501224bbc36d809525da0654088810523de018c06187530eaa21dc43287230ed64d9c6cc8d470276348a6ccc6db012a4bb40ca8111020a018c0f58013007209046944d378db602549768195004247bc36c80e1262607842ce4d0b8eda4d7416f87ef803e4b9a3c2d311266a378a3b6c2df0896397400f844b0b021114685842b00c635d46c28d871b020a3c048938e85bf007c3b392ed00c61b6c33182df1af64b647228095032a4b1c01781111a6205543b6808f052e189471d83ed1c7210ac22084471a1638fc72183af038247923b6c2df0c8a0a7c6f442df8cc64bb437186db0fde0b7c6ce82a11a7636cc68b844f01320fa41f6933d27250b7e3f7801f25da1b6c16f876d01320fb46c0802f03291db616f866326661fbc00f876725da454c69d829f1cc248dc8f78def1a9206fc243c6db012a4bb40ca8111020a47bc00f876700c6024421c86251b72349c6a4815505ba04e43b688510eae030c0728371833233da16fc66326661fbc00f92ed00c61b6c69b809907d20fb41f78031005e0d3c1ac91d51afe36346b79289007a0eac21e83a30fb61f743f1887510ee207c3ea87230f0a0dc41b787a9003e1d9c31885cb00c649146b981eb2482004c11f82df090e47fa69bc7ef0db61b649768d990b3a198c341868d1a6e47bc6d5c5b509c5366634186630d16181499987ef003e4bb403186db0db216046cc809907da00bc1a7835923aa35fc6c68d8b25120eac21e86f9073a27543ef88650eaa030c0728d0b23fa33aa6ccc6830cc61fbc3468dab1b321a0c3458605003e4bb436c8d871b1a35bc6c58d1702061be42fb8097053e274c0704dab8cc649e400f858126661fbc97680630d1e1a0c0768ddd23de34ec184829f1b9a023c6d580c29bbb03b493c801f1b1a35bc6c285f7031134ee36d8d3a9a2f007c9a147ef8cc6007c3f78da70b02345c6ce930d01be03643318d9d1b6647bc36d80d325da065401681051b4e10ac96882db1bba4c246858d611be237ae04787a49bbb19ac2264db3803e1d9c9768d871b1a4c249614d17803e1fbc6d380df01a61d9c97686db1a2e36cc6c08195005a09646f686251ca64c2472b4da781be034c00f876725da1b6c221921f088e361c73281950c4a00b412c8df09a2f1a0c3f780df003e4bb43468d172612369a68bc01f0b02198c99980df01a61d9c97686db0d1e1a0c69b91ef032a0c240168105022209643bc80e51b9a345c31281991a0d3736341868b0c0a37dc7078e029a6f007c3b38d8d1ade37ac96147ef885603640698663003e4bb403186db01da37743f785811b9a3674986915323de06540168105022237b46ac8d37011e055406192d10eaa0b6c92d4dcd803e37743f785810cc64ccc6e647ef81be034c00f8767268a111c3f792378c4a394a6e6c0ed0856037c06992ed00c61b6c8a991ef032a00b4082811104b237b46e68d591a6e023c16e815524991de6215801f0ece018c3bc808f01861d54432876b246e18946e88d5d1cea34e291bc0631ad234f473a8dde8ef310ac06f80d300c601c43bc8db91a92024416e80c3249e4ae28a9c01f1b01377606f80d901a6198c00f876725da1b6c6ee91ef032a00b40888259261a268c11a85f322a6111c73c83af01da10ac06f80d300c606243bc8d5d1a72023c01c815523c9454e3318e5d1bb9268e06f80d30db64bb40ca802d04b2044408291ef003e1d9c34786830612397422389a31cf306fc6b48d5d1c6b18946a449a3a61a03b4215801f0ece018c71a8e0f011e030c3aa88650ed6268c03185f71ad234f473ac2dd256d38d6341868b0c0a03b421580df01a6018c36c81891cde37443bc8d5d1a72) (q (ReplayFast.packedGroup 6 0xfb629a853122610fa600f83e919a64dcc2bf8e2287d303040c1801f0eda1d541f483ed19be38bc2bfc0f900d6025c0be87810ec601fa1f6c43925de06ec36d868f0d061b6429986f90ef237644cf8309038e05a41f6808d003e1c9407981e3034e167c654857f021220840c687c70ef91c9636d86d9133a1c9495a80cb0186078c3ab859f10a220742bf47559c2a48ac29987550ef11db600f8ce31c2e377c73d85330ef21e0411e8db68eab025c00f8cbf01f205f43c087550ec7006c02587bb04ad1d5600f922d197d0fa6060831907d11c9604b86e5244609522e1c4430cdd03060c1801f0dca170c04b82ab04aa096400d802303de0a1c3aa80c119a61c9471147558dca060c2e180970556095412c81ef050e03cc01186d901ba19743aa923d0ed9030637281830b86025c155825504b207bc14380f30046006c070844b0ec61e1439280c10ef11e16155809704b207bc3b6c01f256232da3b1c01f197e1e1470a47558046006c00f923b197d170e0dd86d90eaa036c06e865d0be61d8c6e88def038e170c6ae47638db21d5406e80db0cba032406a81c703961db44d1923d0ec5268e06480d5003e48f465d476d83060c6437282830d1e1a0c184801f0db632ec6f18db91bee352429982dd0ef229ec3c08d948eab4dcc3aa83190db61b6489f8df70a661de400f923319751dae3ab80c28eab1d5418c8db88eab060c3b586db0db2019c3b6844b0b3a16d418c87548fcb10b49534755a5de06ec0468de31be237d4077842d01861d546f6886506ae0eb490e476d8eda0c64025806b1bee1e1629987790e4b05f4392476d8dc6109418c876c8f03013c8ac47798d1e1a0c1808dd88edb1b9414186db0d1e1a0c36c8de319ee37dc6f8853307ea2ac460b8d950666013c8ac830116351dae00f8319197519168af84e08b870b74086829900ce07ac2e141838306072c98981c703050fa61f48df68307060c04b829f04b2008c00f8645195e03ec07086631b1a35bc6c28d7b1cd61b8c347868b0d061b643028d810bee1dac1848d3f05ba1e145ac84250df2110c6c5476b8c8a007c6578183012e0a7c12c87671af119160c1824b0c8a1f946c48da10082371403386632596391471d808d012e0a7c12c81e51c720d5c2fb876b1aa60434009872310ee1f74932476b8d06007c6638183012e0a7c12c802d004639ac37286e30d1e268a3b3c0fb0ed519160dd808d0cc64ccc0c18097053e09640118e6b0d1e1a0c93c876d06121de43f786451ba235747328d0701d2028a322c6e31cd6109404b8d89053e095412d8259004602340dd87670d061a2c302926b03ca092c3c08b3b18de19146e04c6f8dc6109436c82dd1ac233a46ac83f50bee0ccc6154b3b9cd6092c36c878519e64be46378dd48f0b1b6c3c28b3a99e71b642fb8e571a0a31be1fa8b230c7e2c9a3c2cb5507aa2c823c0c08d1ad239dc9c593171cc204343c24779811a06ec341868d0eda139a3b3d27924d6007c66987670fde1e023b6c6830cc649e49358183012e0a7c12c802d0046095412d8e6b1b121b94371868f0eda1fbc3bc89a381f61dac180815102c206d23f7c1030fbf110c070476d8cc6060c04b829f04b21e0407d876c8f031a0c3458605003e1b6c36c8cb719c6333c8a1878119bd1f6e07487a48f0b0d5c02083f501d20284009934b0e951de600f876719a51db601680230d1e1a0c346876b060205440b7c16f09b91dae011801b25351d9e00f8cb719ae32cc652829900820fd407486f7a4fe0282322c0fb0c4305f493e807e8b874cac11441838d06170c00f868d0c42331c03580fb1c3649f403f818309c518863318621063201d2310c66300ea1a3c34185c3061237a46f78db91a920b746fc86db0d161a0c36c8ded0c0a383c59d8b5916aa14d429886f70c42187489845c38c8a198c03a85c30ec501d69a080748ec7007c18c8cc68ea3054400c92c08c8b007c65d85c380da0fb693e92c087d337e434586831bda1814707933085bf058403f413b82760a541498dc4827735946f440c18a6638ba00fc01f246a030200fc0c125da1b6c00f80990276065401783ed01be484a09dc13b0fdd007e06092ed0db60fa404a8195005a497c36d83e9012a4bb40ca8019005a04ec060801f0ece0b7c4d18199244a02dc10a8d94890f21443b143e981824bb436c872901824bb436c92bf1a2d0b7e8f980c082774864060c01f25da018c36d82df018235ec96c809523de065467d802d005e0414088813b1c760fb41f58e3901be10ac2248441088e0fbc32282592692390c04781c10ea2030a09dc01f01824b646bd86db012a4bb40ca81111a6205540828021005a0b7c67d8767012204ec6e28d9d1bd21e143128e45055e121c1f481c11c86112c9ae43e980c60fa40614487886a38e21f4c0630eaa21943b5933f027104ee16f927701830b7c00f92ed00c61b6c36c813b01321de46ce878519e6121c05a80c10b02111c2ce93a307d236ac1a7835907de47bc26a8d81270e16dc1cd8d870fb6170c68944878db6026400f92ed0d061a34243876d1b01121e36d809925da1a0c3468d0b090e1f7a3a8c0630ea21d5443a88650ff21dac6898c6f1ac1344e1d7845a8fbf007c03187de9a17007c03191ef0fbf35d49228d8d01d610f4061875510ca1f7c68592e32745342e370924299e7) (ReplayFast.packedGroup 6 0x33ce91f92ac99d71ecc3d3488981f205cc026922c910b21ec41485a49107040423f47f78fee21ea440c55910ff217c8c082d28f071e0c8b8814090fb1e9c16948778d7e0c22183c6bf06010bfe17f8689060d21d6936839c90db00dc04e4865821a050237bc08b0ded062621a818887b702441ed40a38532028a431c069248110de21b92648f7b022c3de485d80d648f242bc42f26e12156045937a90a71b6c8b3407d80c601f2050c08b0141029604580a484a3023c128418d811a06321cfc069073d0e76034839c813b022c04e43d981220f621cdc06907350e8e03483a2874301a41d0422980ce08a20a0c065028104f6032813c827f019409f413980ca04e21ebc09107ad027e045809e827701b409d478582d21e12426c86d10b920f6436883c8fd321b43f447b790da1eda3bac86d0ee920c64368830909321f4431479d90fa1e72393c8650e4d1d864328760905721d499c471f90ea1c7a3f6c87510991f4e43a87ec8fa31f4c3e847c58fa61f123d8c7d30f611e863e987a08f1f1f4c3c74829905620a240cc82b1031202e415880a8fef20ac3fb484390ae212241fc857107d1fd642b87f48fd7215c3f5483390ae20ca400c889100120e644488428f8f222441c44898f8e1222428c7c710a91ffe3e387fe8fb31f1c3ec481f903e214a397c8510e5d203e428880e8e4721dc39147d790ee1f5a36fc8850dbd21ee44186de90c721ec36f486191021b7a42fc87f0dbd19de431867690b3218433b480390be19da400c8590ced122640184888e5f200424440138e5e004a395c72b00251c9e39380128e471c8c009471f8e3e004a674c10d00ca48c2671c0f1009648b266fc06f25a1336e03592c099af1ac48e24cd38db2471a667c09722fd0f9604c83e48163024c058423380de08ca1f3c09907cd0fae04c83ea847701bc11d423780de08da11ac06f046908e6037823884b3025c12c4253812e094a12ac09704a9095e04b82568e231b64388470d8db21c32385c6d90e151c3e36c870e898f1a74263454b8db6152a2a6c6db0a99153e36d854e8a931b6c2a4415180da0542040c06b0101021e03580868be31a6c2f844cd8d3a1332264c69d0991131634e84c489971a74265408380d6020a36bc6990dad154636d855099970f4c0614cc7885e4ea22c0c1bb0b01330e0279148997f03f492b4cbb80a2455265bc06f222932ce00f8ce2995f007c66f4cad803e336a654c01f19ad329600f8cd298df007c6674b3b803e332a57bc01f197d268e00f8cba933b007c65b4821803e32ca40ec01f19591f9600f8ca88fb7007c65247a9803e32ba3cfc01f198d1e5638b86f28f2701b402592c08eef01b40e3816902a11db60e3806d02be480a3b1c7ad0ea7215c3cf47518cbe1bca3a4c06d038e059c0a846c780da071c0b387508ccb012c078806b2471191608680650f2515fe2ce84930a9d0b7e83e82dd200d065602791748277013416f40c3a43200d203ac8750eed00d609d8e23006a04ec70d4035806a47bc09d81c5030e1a3c34183030d8e01d46ce86db012a0654010802d04660abc4ce4075806a061c347868323de04ec18186c700ea030c36d8095038a065400c81990dc61b6434687630eda109489f86448afb022c07382670082027209dc075006a025400f86db038a065401080190f2a334c66380c38122065c0cc91ef003e1b6c36c8cbf195a4ad46528ca9051e01940df803f027602743a488770ea61f940618cd7086e44fc66f413b803e096c12f92c9197501d603a82a11b3a01bc01a91ef012a007c36d81c5033203fc2be81951a76065c0168019085608d416586010cd6096c91d9349199e334c6568cd7194a32a40348091037e03a401f83f50ded01fe04a81d10fdd01d601a80950db607140ca802d0f521b6c01a8095038a065400c802101fe47bc34786830612007c09d8075103a331a03ac6db012a07140ca81050032008407f8199030e1b1c8f7857f133e020c03f81530ec619941e680750dc610944108def1cde35747328d07011e06fc09c843301d2494a332c6db012a06540828021030e1b1c8f786e3054a199407084250856112c2c0876d1bde35747328d07011e1f6a3b6c76d1bb11d8e3b18d50933f007c661457f81fe455c6ec801f0dc632dc6698cad19760b741ea86250afe338c3328424933b379c3128e329043376469183d50afe0b746dc86251bbd1db61ea857e8ec70b746e0457f8afe2bda310c20b2259030630c830e80eb01940338d46806b03043108d851b0201a421a80751aea35ec6bc801f195e03e46ce8d73052a4914037817d0f0201fc6b68019006a012c028825d0f0a33ac6bf8d3f01ce0fe40df86f680eb18840608d9d0cc601d2310c76d1c361db4060801f198e03e403786208afb007c66380f91b3a01bc372857d0ec60a14025881d80fe05f470d478580de071c17981508edb0c643b6477d83da0abc3bcc06f0c0208d23b6c0c11b3a01bc6f3801f197603e4310476381fe346a2bec7810af91d5e0e380e08bf300c41cb457d80de1a3c341804f0bf24b04181418381861d5c428881d0af9030606081831ade35e46ba801f195e1e0411e8d6c8eab025c89740c1830603046e28e1b1bfe007c6638781047a3682392c2ab0cb90fa6035804f0105030606081830dc21b6c36c924907d115fe36c832b164d))) (q (ReplayFast.packedGroup 6 0x4aee0f1850d0e364ada95cc71b0d62143495bc30d0dad4ad608080f31ea94ace01b83f5013d4ac602c8134a55f1d1c04e52aba516027a954c82910f54a9e076842d23fd35b60238d6c8c971894325528f812e0aa40705259855a08ca3b0c7610251494e0d78e568ebf0edc254807d0ebe04a291ec11d23a54836065833aa3ff0194906517f80ba17bc10d512180ba00ca734c5d50d7a1a5a726c28b03d20974128413fa4a604fa687c1cf05520cea4eac5030a160e424e7c0f5016126ee8c087cc93570ccc88d91210dfd264688f86fa92e7089c83b49558b92178a49ec5c923fd22ee2b486f2880f15a4262426b84d6101c9478619139d09ae1358991251e273c4aa89ab127a13a42aa928f139e48f428a81271175255694789cf04d6264427485250a3222ec4b98557024e48f249ec50712e5236624684c484d709ac2b386db127909ae94789cf011a022c047832311b20c843e0875322fe09ac10789ba927b4a3c4e7881b8d324a9a203d259080d10264188846873302bc143438f871e00741cc440792aa24f42048973103626ac4ea832309d6101c94789cf0d32022c72691751a1d393649e840912e6206c4d589d5064613ac2038e6892ab24f42048973080e206c4d584eb13aa0c8c726836712aa4a3c4e78699011602bc6874e4d927a10244b9881b1356275419184eb080e4a3c4e786991c9a4a9a4eac93d081225cc40d89ab13aa2362687cd0f254d39a694789cf0d32024473492a78e321bca94dc0f7016145d602b841506b20e424ead28f139e45fc4dd808f0116156c430875322a5206e94789cf127a10244b98091011a205c8a4881b1321225e405887a90371ac4249858309b9205e40d87c5243d101e203856d1355101e2a991750aa6024404588170fea225c4c8856512aa114c1b38406912f205440384eb0aa64a3c4e78483095a0dac4dd4409a51e273c44b89d5011a024404592971322497c2a9856f0ad225544d584532482205c3fa84090c6e26ee30989baa52f158c24684c6a51f49744348897239e27528aac63122a94a36402882f0bc219d425652898916140c263527d891a132a18fc32b063d49e631a8879107218aa93bc14924db1afc273526b8d7e0c0a934c48b0991499619682e4a4c32184421862ca4bf122c263525d80ee487a92dc3870be149660919257a43e1efc8c082d4a49f1c74379524ba5ba1b12924d2a3243d491e0d086f2a48b122c921c571098949062bb853aa47b023404891490906205440384aea4770dfc214523990d21b0a44bc715112d48de09984caa467174c2e88032a463113c2d2522b89da12b41b28429089e16b2911c4930a95487e046808f064148761639376a417482c38551498aae4522905c6570caa47aa901c65701c147ce36189cba5e20d2244bc9cb1356162435b870b0caa195c44b808923d707840ed80e0a3cb1adc38751c5908621828bac08d012215c42b391e4939747148ba857312aa18cc4e551e5932245244b951c7864a0d228e2d175238a26ec31889caa38b45d436c869b0de60c8c46c917f8c6a272a8bac6d9011a022c04791750aa6156c4b9869d0de60c8c46c83210f821d4c103826aa2eb0234047916790f24a8c190515d8b221c3a8abc1ef04a54556048808f2295454e104826aa29b4824361514b8b9618b28a4c4830a791c4635b8710a28f024c9ac514380320852817c5650a9d403e93393a106b2453a7f7c05904353fb67f681b9201d3fb67f78fed038240ba7f7c1bf0376070c7f7500f837a06ec807512fa5161f7288ac1cb02021f7a21bc065086e45cc0a050b98d36086a85bc03d07560e74435c86b00f9401e7c790bb076e42da7c7c3ab076242e27c5cf8f0bee3e2a73dc58f1cf3124c2a44e778d6e1c3273ac0fb00a2451a737c16302a139ae0df82dd0271399624985610b061522730c1ab1cbb06a46a84e57835a1bca729c1c703c539161e5808684f709ec3794e438d721c2a71fc71b0de538ee2c485c49c6b15ac21042df85be4312719cd0b072119b60d781ad0cd938be1e680869c47122c2624e178caa1c2a70ac2a32305383e24185369c171d8c1344e078b6e078a701c6b70e2e16243874dff806e0ed42008df980fa37d63c6809e9be30ee403e87450ffe117a6f6c1a90de537a60d68de29bcf07540a84de38cd21bca6efc1d305460bc419d4ddd909a37662aa885e8eaf01b43ab4dd581be11fa6e8c1d7067537362b786f28cdb19b43794dc58546075c3f74db383ae36ca3dcc50509161ee26dec351073536e619182849b6f157c36f42fd85fa0bdc34b4db385624572322c64504a136ae03a818c8e9b00dc072874c9b4f0b4c6d0d19306353666200809e9b2b0f140424d8b81fa45326c3c031043535fe16991b90f960d1a6bdd2ad22e21caa6bcc1b30362358213ec27d0de535d601883929adb12a40944cf399e61d7269ecd3d0675121e243872a9ad3008c10a4d65835a06bc6b0c6670de535760d786f29ab30b6c19d4d5383c635462e086f29a9b20043d34d47809e48b269fc709068134f6158870a9a770d441ce4d398d6e1c2a69bc10f02a134c60dc810d255934a63e886de9a4f45ac2f34d238bde0e5268dc8110a6d19de17187390ced345e07b841b01611d3604e874d04a1344e36f87d10691342e1ae835b0d2d3416389914a99f71c5c35b85890e15) (q (ReplayFast.packedGroup 6 0x4ffe3098394a06b186421780ed093a25ac03688f128361ac427184810c2601bc01280150046086c49c8395285a082c81a90b786a242da767c67712d601bc035801500461864309821b1272082c767491984162462777c6191ddd41c6037806b1dda40de81b824320e13bbe33b896b283e24ba4b5c06f00d60eb41dc8eec8cef01bc03593ff2826505435893fb0616508ca0c8613285e50c433b8eef21220ec430c941d125d19de358940f0e261834240866123120c94a0e88f512e225ac35585c90ced50c6358907380da138a81cc06f00d63bbc81c824320e550be358806d09c61ac4a0c86130c1a50c447c942f135150c635886190c1a506430984eb11e224eca17c481002a008c10d8619093a01bc0128015072a50b427589a504160dac81a542d8d5624e410585c91a9a0b4aa0cd3f7285a1834a0c84eb283a25c2a16c5f3044e5064275941d11e94fde306861927ed23f610588fd044e26e2a11d3ff284550ae11e823f1e0950969ab82d2a84701bc03580150046184c10d94231de2425481d866b048641d2a11c0150046184c10d806b284608fca12542380d63b848338241284550a60358f3b0bee3cb2a13d427283a506aa13c8b1114a507427588aaa81f036406a806d281e1672a12cf3500de01ac7788015004619ac3098f05043608f47705423802a008c33586130436413a748ce9102ae3aa2a10cead02ae3a52a0fc6b128393e4e037806d00d6507c755815b1f25507e037806b02b2055c7494ff180de01b40358ecf02b23fc2a0ec06d0916138aa0dd41b09e613bc49a541b92ce13e4497541991f2089c4d4541780da01ac754823d1d5950569ff92caa8274ffc965941181b2035403693290e261674358940f8926138a3c1c7830451503601080150269502e0aa90089e3b054c9fd499180da01ac75d82dd1e39208e4c88822a8130d1ca03c7d11121501613782caa807159c37954018e26335a9ffc51527f54ff6037806b1dce41bc1219032a7f7035406381e2a7f3090411f9044a7ef23c4113893aa7eb01ac786823f20a942be12090aea7e70054011821aa66b1bbc99a53f1879e021a9f7c7430fc20ebc1cd93ed800e01f28cfc1b90376467a9f5c35107520e6a921d24302694fa602580f1010136560288d949c2f1c5470b53e7882a4f961ac83e4a7c704240c653e18d721c329efc29101ce49d22a1c54323a51fce1ec8649103e1fca432c1b910c94f7624a83610d2d4f6e1498228a7b315941ef8e7aa7af03c4041535380d217dc048862503d64d4c9eac2510f3221443245353857e4d4c32453d393961b22233c50b0b8a4b2c23353d188920d841f353cf8b12140c9e6c48b09b94f2e43088430c4d20e641c87a6a79301bc11a802901c14f1e434882f0bc14f1632786b50e154f0e31d8404a783122c9dfc6bf0d2d4ea631b93a8a77b013404253bb86d64edc25886750bce4ee69ab82d4a76f20343d882d6a76b172c2f053b382921afc9d844af8ce612ba9d8c49309cd4ea61b485e0a51f072494753a78c4e47dc37d440b90c21fd420553a58d7e13729cec5550aee14da9cdc323015e0a0a9ccc63904120af41365397865a0d229cad0d91e2e0eac87053919dce41e41d5907a8f1f20dc3c78244a71f41b483e862521094e36355938b8b9a44c29c3c32519a71ad46695385864a1c329bec55b06664c727bbc2671eed4dee149882aa6f3143499453478ad64d1a9bbc85926eb202c25653738ae610924adc63b12b54d0e2b09342a6e30c94701536985aa1ec443986c2a6cf18cc47053638c7a1c329afc093002e025c014821b05094d76049809705054d6e28b84c4a6b3178c9abc8330f594d5635d84e2a51315a49445353903e4b6a9a8c33322454d3e11f823d1ded4d36103887ea6974b8c43453478132024c2398424a68b172c2f15343813202542c2854c92b718d44ad518f89de463a315c24f0c554cf604c80950ac64cf2257c4af26830b5499fc7b110194cf6246854ea677024c04b8284a673145499bc71926514cd685c8284a667218441985e0a663005c014821aa38b471431445518132025424985910aa14cbe172873910e523ee249854e8f1b00dc03e878d10a90fee01380cf02a204dc0b5816907f623ec996c0cf01a20cea48bc96509da262247dd32d232e23ec995890f09da077c48b48fba32e23dc27681df11f54cb604b80952052427c18c90c8a6571a94193919e87f7009c067815102d205ac06883fb0dd60c8c19d80972652240c49388e7064e427412789da87f7009c067815102d6034404c8093012a1db43bb833b036a1ba42a98573265225844818927064e3e04862834907f634a2994c6b10dad225e44b84aca64f0a9c0fa8234a6470a8498b532180ae02c28edc6350c7e476a98ec635049e21e4951831aa6371b9c37081fd83f607f434b5319811e0a2c96d531783da08d2988c32325351c7e03381e70e3d4c3e21c83570bee0e8a986c5f707414c2e1f393a10aca488a984c299038649d2826c0eb01da4132982c6a70df94c0607f92f98392038297bc0ff25df072c07052eda1aa0ed48744d4781f2351a975c34925cf1f2c971d1b905a54b660278080910f221c43352d1a2561b12965c06d09c94b1e2e585e6a5870fd41f88f4ea5774aec18a52c1a412446a95dc6b103924aea435c86b07354afe7ab81591e7d) (ReplayFast.packedGroup 6 0x16ae2cf85aa917b167c33b80d901aa01b427484f709d625ec272943f0b3a16ac94b47758b9618c42f145ab8fe622f433b8fb100d616ac41392dd0eea05747e4817502ee3c4a7e4d11d117d3ede348868509c53e860bd83168fe73e847db87f29f8317bc7f74fbb9f7608fc12190950cd641d27ddd03b20ce0904335904e9f6f05d49fd4fb58d7650727d8c4f709d613e44bd8131117d3e9e8dc82d89f4322f47d08fa69f5b15bc92f4fa780de3ebc7ec8fa58cd609047de4fa18fe622f41d2943b07560ec469988dd1e673f547998fa527e63e827d2c06f047e3eca799c06f1f6617bc11f8fa09a67009400a869d0d360e5469948dd81b2031c23f866111ba01bc7d6866b04823eea46ec66b081a106c20c8d6111ba4fec0c082411f8123760378fa71e8a0c8c0378fb51f62035c01182531f4a097c31288dc8fe722f41d280d901ae031c03780231e663f2c7e38fa908fe0eac1f78fc5081a19847e48fcf086a0d5c14d85f70fe6189412c8fb69e673ccc79ec17727f53cce45e83a5287603640638f331c52437487483ab08fe435433384191bd93cce9fd867709ee13ac098897a9e4f436c78cc3ab21a53c1e12090ac9a47009400a8d229deb4fe49fe48bd917a04fc0358f0d282a01ac7868eeb80de41ec11f90551d9717bc9f94ebb8bde09e410c49918d361bca45ecf1d11ae0ed41dc813f074a009400a8991117a3b3475d83951d953b3606c806d0a12122c767929722dd3aee75d83b507723b2e0c091029d770ee42f781811d753b162b2943c9d7701bc849823f20c922f61da83b908a619dc45f88a90d9221a4438882f105222f42d349c98d421bea45ec6dd0aa6156c455848b09960e1c45a85e10b9622f24c8c8d7077219dc0918175286e22fa46bc4530cee235c27484f709d613e44ae897b117e15bc0ba925e91af04fc0358f2d0e6306049fd4705815e10a2228c73107450f5e0bd84c10a4d04fe22b845308a20eb41d7813f0cbe0e9438a870511ae26441eb89c893230354063806f00d63bc477388ff8302078a1ebc4930a5201ac47f85451d763cec1eb8f3091ff035c06a806d00d63cf427385f70d7e1aec1a1899111fd3aee33b8025002a4fec28483950c0e01aca2185f703023c5a1ebc357261e4ebc1eb4e8d865646f24e4c3a7075e0eb406a80c700d63c8c78594312881235e1d2845708a20eb41d783a7027e1ba437587150cbe19a43828529287619dc06c80d500de01b403592230afe3a3446b8eeb1d663c9c762829b13913a3606a80d700de01b40358eb91de2503c76486bf01460d0c78d48d781aa031ca1888d693930184046810d0372486a46bc06f00da01ac0128015072a149c8ba86070bde054c14388d713923aac75f8ef51dca02340dc8291241d272603594170bee3c1c7468ecd051a022ca2248d7939225c44e688d70ab61b2431a92088e0b036406a806f00da01ac03080250b3a3bcc75d8f3d053650f4765808d03721d6c97a93a1261e3cca09fc3a7075e114422b80d901aa01ac010813f1e163c94a2092470b3a1c1437a806b00da3acc0378eeb00c202340dc80a31e321c24793829b2705491e0358f2500da3acc0378eeb2876035c06a848d0ac6132c2c892471d8a028c1a08f18a48f01ac6649246a88301ac1d383af075a3c8c1d29162a8230d5c1eb4705a3a63b1209fc3af08a2114c22b83a50cee01bc036806b28221c142938153027e51047738f151d5e225481a8591287a3b0ca22c1b9241d5106a0883a522c61c12a1ec0d50042474a8f4c69509cd04fe33b80d701aa0d04293815322c601bc036806b00c23b9c75788951e1240d40df82dd027d1c160128015074a50441ca85ef0c0e0ebc1d6867700de01b40358ecf1d723bc47708705281e1afc8f48f1b05ba23fca1e94288e0b01ac0378ef10e0a51043849429288725c44e686c910e220a4a16544180de01ac778870d287b198c11e8f04a8230ebc1d6806b28663b3c789943f28791c16037806b1de201b475c86b90e0a1ad4383942928223c6aa1fc6b7283950f633b80d901aa503c2ce86bf252e04c4188543b81b2035403586d90db61674657543984160b4aa1bc7970d9150d610786390bd150ce06a80c7286314240f1489580d6022c04888951d0e10547874893a3fe1424449542380d601b475781b903363b0a81ac29b051a3c5c3318efc8cef19dc81a86d5284e141c1d2806b004a0054a1894231e1950c61d2806b004a00541d783a727fe3c2aa17d4151e19509e81a8f1d284d50b62ad85a6a84f145481a85111149508e1d783b50c260e54867541b80d63c2a74dce9b075e0ed47e94e9b80d63a741d38e9aa83315549435415875e0ed486754138e7a48841cd512fa25e027aa08c2dd11fd4fde09384b4a06b23f49fd4ecf80d63ce41d7911291fb3b3c33b92cb28220c2c0378015004640d447e83af2126184c11f821b20c923f6037806b002a008c778861304363b8430688fca06b184c03780150046086c9fb903b0c32082c49c4eef8ab612b2767cecf0d663bbc30c94269ddf1acc06b80d500de01b418586d705fe1c4c1a04ecf8c323b3c33b80d701aa01ac00a80230c26086c77783ad07723c347978edb0d9a1b44a07823d1e02198c19d91889ddf23c4113860d12753b3e33b806f004a0054777849d1d9e40d483d830d0c3205d47d784a92116))))) (q (q (q (ReplayFast.packedGroup 6 0x146c47f83a51f4210ec1f7856b1d26070437b84731d1e3efa37bc06b0fca09ec3358f55006e039437b4e9380da16fc7cd48ff8a3601ac3f283d7030610ec7f283a51f420d948de84e900de01b447f88dd1f363ecc0e08e931eaa107c13d82411f7d09ee06b80c7059619a413d4e9380d61f941d28fa109d20d9446e83ef006e03947478fbf0def01bc7d980d7018e0184165866304b63f9c14d86f69d1f01bc1208fb291ff01ac21d806d1d423a3c47f840d0836070474f8e7d00d601bc74980610cc219ac7538e95261e49c49ef451b87ae060c21d8fe5237a0e941d7851b070e3ce42cf91629e7301ac47f83871f9e01b474781c10fca0fbc1d280d7018e01847ce80e901de39f474a841f22c617041658e9d8646264247fc08b012239f420a8e9e8a373f948de83a5004a00541ca85030e61060e7f291bd07ae0354063851b1e723f640c1859f11fd060e0358e9d1f7a01b47cc81c1086203b40378faf074a0184012801503063f5c3ad87ff1f3e0e4c7efc3ef08b93e7e2f78f9e9f3b1d6c3ff845c830714a40358e9d1f7a01b47cc81c1086203b40308183011602347a881991f393ef60378faf051a0a6c7de86631fbd3f5e06c808b01223d449f38fd69e733f9479c91bca6cb093c88b524780da1a4434284e68a373f948de83a5248e009400a84730722146c28c8316a48f3f9439891bc9fcb01ac8de93651fca0e949238d230cd63bd2923cfe5237a16fca194fe5a37a491c7f28fcaa48f491c03591bd075e4d967f28e96a48f46f47f28fc6a4371a54909c68909cd47361d883a91e1546f61eb91138aea4b2a888c0d701aa1c5c1a150df81b2035c01293a3242600d2792d0df1e4a0ec47d2c3af21d13c9686e8ded8772436a45ece550b570ed472343d7874a22f41eb85ab1f4a37b41d783ab07623c948de910b0b62441a792c8bd07ae16ac7d28ded03523c92882c639041e0b642f4d3570bd13c961d283ab07623f0438e8f249f833e847254f25803e1bca6f6c8bd07ae16ac7d2871d00463c944b58ded076e0ee48808fc1047e418a6f6c01f074a443c72c83b5220646f46f64f2587ae22f42d58fa50b6e3c9285dc2b5048241c2792c01f074a444c72d83b7077244148888f25035235827d2c5ab07ae22f41d2806b1f4a42ec8e68f2d1e560ecc78f871d00d646f46668deca39b01ac7d283a5239a336479a83a71e4646f438e8deca39b01ac7d283a5075a0ea4790871d2399483e44391cea39b46f40358cd51bd946f60128015098644262b58390a1bf01ac7868f13075a3c4285dc3d70b5642b62db92ca9fc7122c2034fa580da47327d0c025002a1a7434d83949e4b009400a841909860e422d5c3d7117a01ac2d58f250b663c5479bc6d51f413c962d588bd00d63e948568f371e2a0e9c0bd8fe31e4942b62da83d6a1234d944d14fe98042005434e81349997332c6524fa58b560f5c45e806b1e1a05ec7ee45ab87ae22f47d2850307560ed41b28fe90b6616ac86f4fe98042005437f8f269f4b0f5c45e85b51f493f76281940c9f4b3e941d78fdd1fcb05dc7f1c4c128193f762df91089f4b441486f8f39898216aa783c4c10dff05ec09a45ab82f650321ebc5ab0cee26c41eb89a90dfe13a4351936887af1bfc45e83a5004a005479c85ab117a0f5c37f8f0700de01ac7d28ee71e160e9c788866b0c0e3bf411e93f31da93e9637f86771f4222f2783c3a5004a00547838f398982181c1ca4f33847e415a783c3ab075e01bc03d88b102f63a967938985a0f219ac78346ff9e660f5c2d58677136201bc035896709e23e9477886ff1e460e9c1b58f351fba269237fc06f0b5619dc4d8896709e201ac7d28ef100da3ae479c83650d9221a44338805223e12d42588557090219cc4c2859109c626dc35f8ea50dfd3f763308607285226a27d2c5ab0cee26c44b384f107ae0e941d78fa51f73348c7dc4fdb847e419a7dcc06f1f753e961d583af00de441c847866b04823e3a1ebc5ab0cee26c445e806f00d60f5c7d2896709e23ee4796909322060ed4887866b048242ea7dcc677074a45427d2cfa51e6616ac2848fe29f4b22f4799867700d63e847864ecd8ade388a1ebc5ab117a3ee47d2844f0cee26c4035802312ce13c41eb8ecd12d50f5e1d2806f07ae41ec69193f49f7316ac33b89b1117a0e947dc896709e245440358f2d00de008c7e08fba9f7322f47d2c4c11e6716ac33b89b1287e475c4db4ecd9e5a3f04751c23f1d4525ae037909312d64242751d0650772418a45ecf33117a01ac74e85ab1fc622f40358e9d1d463f641dc8f331d9a01ac74e8e9b00de3ebc1d28d231f3f08fc7cf4f33917a01ac74e8ea31fb20ee47ed85b51fb93a8e45e806b1d3a01bc7d28fae917b22f41d883ab074a3a8c7998d3300d61f9403788dd0cd63ea41208fb89e670eac1d78f329fc701ec4584ea585ba23e2751c8bd07620ebc7518fe90b7e3f92751c5b70b6a3f8a45ec5ab00d63a9485688bd1d2e0e948de8ea1075a3b348b18ea2a37b01ac0378e9300da198475385f7030226a435d86050d22138a45ec06b117942b603588bd27f53f3e035806f1d260a6c1468ea70cc63a527e4c6c3135b200443348bd8b6a16dc75183ad1d411fce1b285c70bd626944d686310bc116ae035859f0fe622f42d58e970e623a8a7d8c7e124e245c493a80092559) (q (ReplayFast.packedGroup 6 0x1ac00a8023130a3abc08380a11e4a3c441d3842f1e1604fc0e082e11dfa103c01f80451d0e3aec76a440f8e0e10740358985074a05ec0368eaf020e028478885bb085e0e9c785813f0382103c3b4920100de3b9c03087311a463b540f3872306ae3c3c20a8e8701d240d48ff473180d601b47948eae8e0f01ac4c283a502f601b4757810701423c442dd83a71e16103c3b49201004a00541c88393093a17bc76a80450251107620787692402261403585bb01423c441d38f0b02f601b47578107074a000c44a83ef12d50b86035806d1d5e01bc7738025002a0a3407791ff112622541f78390827f261403585bb01423c441d38f0b1e4a13a40378ee700da3c542da813f0cee26c417088f905fe0c9490789b70e121c1c78b83050bee1a4c30289a885c319dc4d8806b1e2a01b4757806f1dce0b741708f09241e1b0c4db88690e121c1c4178f170bee26a43f98604881f261403585bb01423c441d38f0b1e4a13a40bd806d1d5e041c0378ee71cd63c2447e8f150b6a04fc33b89b1241e26dc38487071e2e17dc4d486050d261fcc182883311f221bc17086c2814301ac4c285bb0e62473478983a501b2031c2df847f0b7601ac39889850cc24e5421e866b1dfa01bc773903502f63c2c0238cc1133e01841f7841d1d0e022c05080e7081e3584a119280883b1074753c1ad1ac102862dd806b130a3c3c21a809107de05ec3988f0b008e0d440368eaf020e01bc7738cc1133e018404d80a1084e1bc481a866b1d4e3bf476180e703724b52398c17b00d601b44c28eaf020e33044cf85bb074a3b1c743803f0e620fbc20684191e1e0d5c05087691d9606e4761819b1ac10286045806f00d63b9c06b806100464a2c3918e8f03ce3be476a825304b609bc05080e71df93b2e4c2806b02f601b47758eae8e6305ec09183a501b2031c01280150e613b1e06c80c7002a106c23f93110e3a3974379441f804a005420f8ec6930b16ec1d7806f130a3c9c83f823f1d96415a4c2c5bb075601bc4c2866b1d963bd2775c107255923f60e092ac8b7701bc47e85bb20f63baca0a90db0cd642ba775c5bb1dd623f275ac34b25e21b22750d0ad27f525ae01280151e0e0e4245ec40d22764a5c1c8473188fe4a241c845bb8b7623f44b58ecb1d4116ee47e817b02460e943988f390b76458c0c1c571030516ee47e87311e7222f40358c6f0b76170475a86f28e6325ac0378731200e3cdc12090929e6f01bc1db824121151cc62df873092d70e944b58fa10cd622f24b5cf370cd633cc4b54ea383020c5a4b5c3a5004a00544b58f39072617bc7514f399e720ee41db91009e73440c1da910e9e6f01ac63780d70ae6378c19191829e5f15cc13d4f29820e3c1e24e81289d8f12f41c84eb58646035c0638eb49d8b0cac9074eb5859635a47504ea79d8a3582752c41d1ac13a8685d90711d3708fc8244e95802a008c85c8da49ad300546b448fd80d605ec47e8f0c9d1f023c0f587229d131bd41a148fd80d623f47968cf383024b4a2dcc5b9259523f61d28cf3093a009400a806b09523c7c1c883ef09e213ac0368eb502ae041c09180d70ae63a3c744803f11fa3b1c0da81b906464ab43b4928b013e039c74d48fd89d201ac6668c6f03361bcc88980d5018e01ac79785b903c623f44d84e8f874a009400a83910ae601bc0358eed00da3ad46668c6f22ea106c7948f2b012210b413d8f01051a03bc8ff81b91d4133ce035806d1d6a055c0918e9519e63a247478ea183323b1a747c1231d2a01ac0368eb502ae041c0dc92ad0ed248049138cf31d120364094818d008e3c7c9f38f290a663a3c7974e9f8ae2497a747c06b199a31bc06c80d5035e06b437985b90e2a1672679c06b00da3ad4083943d1d8e06e46798e8e9d37460c7804e9589d201b494b84e50aea160c33b896792ce13dc4bd4e8f807e04a272ec025002a15a488447e5a6f61d1a37fc691099505ee8de86ff0e6205ea25cc52707af15bc0c1c48b099505ee0bd84b903060f5c037806d00d601844cf8cc11d2e3c347738eaf1e1610ec0e083510cc219ac9ca8efd0bee0e8c97a8e9f1af23a1a0bdc4b9030601ac0bd8f0d1e160e9c788417b830612e474a91bd02f63a3a37fc4b9030646f41eb8e9b0b7e1f942b686ff1cba3a5274fc08b051a039c3ad4e9b8972060c8de806b1e1a3c2c1d385bf1e213a560358e9b1d411f962ba806d26251bfe0358021002a1a7437f8ca6897346f43f285bf237a1cc425c4e938ae6132a25cc4b9237a3cf47e347e58fca0ed425c91bd21b63cdc7ec4d338d76139a47fc6b71185237613380a08fcb12e400f8183237a433c7e98e471cc205ec9fd46f790de1b2225cc3af0756060c0378ea5074a46f40c183ab075e13a425c817b0a1e237225cc3d7074a46f40c183ab075e1f942ba84b908e623fc7ea44b989d2237403686d50a4e12e437b48dd803e34cc46e8fd48fcb0ebc1d58183237a0e9406c80c71d261f940bd850f08fe3c9a749c01f09d23f146998fd50b7e23723f2c3af0756060c8de83a50fca434c747c73111ff3f748de47e581b2031c7ee847e830746f41d28025002a060c1c88509002a0e940128183237a3f9436a8391096e0f5c2ba806d0def139c35f831283073f948de8021002a3c1c0c1451b8fa20d1a0c1c51b11fe01ac0c184731d41060e8de83d70306) (ReplayFast.packedGroup 6 0x3ff64e5911a9fcf4b748e74fe5909a211a7eec1c501c13f6e1c584289fb321249744fd780ee445a7eac4eb09da2fba7e9c4eb09da2fe27e7c5ef050d3f068a282869f7f4edc25a492f814224ba7dec6ad0e1d3eee0f7821a9f7318c42e592609f671a848a64fafa4121b227d6c30f1c513e8614593529f3f13ec9e949ab8d5226aa7cdc0ed27dd3e6604593de9f1f019c9844437838210da0c4c0ed0311237607f8e528083010446e4e8f80ce3a3a79ec557231d3cee34e93c09e7310f49864d9981d23662783c2a326013a1e2aa92409bff03a46ff43db886a0f6a431c29710c51ef601b87bc9b1b15a49ad4d8580ba3a1a691c17f1a4526b60e889ac8e0b15cc3824d818c624b1a6b9c6b7279d217619691a490ab03c442e485381ca215200fc01f10a535be04680911b0a36040478d731b3a35bc9b08d8d0d161a0c783454383a2150a47cc5ff11f13cde283941e9e631c6c9bc4f2f8c764d9a794c71527893c9e02593d69e4b1c4c8c44f0f8a0a388a781c44b0556038276ecf031dba09048254f03847a08fc7814f078bee18141354ef98a2e171277ac1ed04653b3e2c1850b0b893b2e9d2876c9d930c949f04ec78a261392761c2090c722552677c2a1047121ae01680190435000e6778003001a21aa75dc1ed046d3ae634a8304873f0d441cf4eb78896075c384859c9d6707ac9ed4ea18d6e124c2c884dc9d3716449114e8b8ad2131a744cc5306da30a22a1c11f0a853a1e1378e6f8bde07bc10c4e6b80f629c272ec48d0a95390e2eb8032883b1a8420e4ccf83ea333a6acc11f0a8e474a6a9d03704823a6a691c0f927e127561a08e43067526b622385450b39265608b857a930b03fc0f182cb12d715b4191924e92cf00741ac924292a3043c1768e6e9227074c1a148f98d0a19f4345869103f2235e150823491630ecc200804301d210bc1a893eb0fba49c43eb87fd06de13bc22c489580a20f1c04048938c6e17822ddc6a30b924f1c36242e18b9209ee4d686c482f722c403684ed117e13942ba9426814301bc036817b0b7609ec05082e107620ebc7fe90110cd6090480142e180da01ac0918eb9075a0ea475b8eb3215a0b82050ccf301411fce0c185268fcb15c426547cf8aae120c256473190d2103e2ab8483081d10768da86fa84f7107413d92d301411c1e95485ac8e0719fc33c84e688af08542f844558ae6109a20fce890c99107613d81810141103e40284ac84f70e9420785bb04f60ebc1d883ab083a441c72e806f1f82007c06b841f217a378c8c182771f75107e037824121291076856840f881e09ec2dd83ab076201bc335841d1f1e0904847441d8b7609ec1d883a501b2031c207847f02f60ebc091841924be3ee2207c17b04f616ec1d783ab0762048c1d29107081e01b427280d901aa107a207c06f212a348c7ed427b8b7605ec091806b04f60eb41d4840f1e421074170c3a501b203540368025002a13941708391083f4a5ca1f859c883b16ec13d83a9075a01ac2078f2102f6055c09183a5083a107c012801525124ffa20fc1df117d107613d817b02ae048c278928903be22aa207c17b04f6048c85683a501b2031c23f82e180da13947d685750cee259c27584f1136109ee20e85bb02f60e94035841f1e6a0e9c2178f230e620b8472e845504f6103c083806b00c204e492687690116024400192011d163cc420a896a84f701ac66c8cad01d203bc745827b1e09103e1d2806b0b76107c79a83a71e460b8472e81b91d92066c207445581aa0b6c035841f1e6a16ec06b806f1de20b7478d834305c20e941d38f231cba444471d42e18b76107c398817b020e10740358f35085e1c1c22a91ff01aa01ac0bd8107083a16ec20f8f35085e115c78d80d70f9e0b6c1a182e119b232b40e081b91d9e3b24381819d0de51f3e05085bb083e01ac79a817b020e1074217845508ae1c1c170873119b201bc7788cad00c249340e081b911ae3b24489819d1bc63c1411e92ea8e6301bc0358ef1051a0a6c78286631e7511560358cd9195a115222bc06b0e0e33640378ef1195a018414c82dd037e493422ac45708aa03a407789511d163cbc78247078116023474581991d91107e1d280d9018e05ec20e90ad08fe0fbc035810701ae15cc20f8e8b007e1c1c3b4928b014a027c12d80e705963c12383c06b19b201bc7788cad01ae035473592ad027a3c6c0dc82db1d920d0c0cd85c18e2a1bca2dcc8290f9d107e0358cd9195a3a9a20ec06b0b7603540638153083a3c8c1d38f35215a078a20ec15301aa031c0f183a51cba16ec03581531d423cd4170840f80d6336465685b90de50b86217806f00d63bc406b80d5004606b40cd83231d163b24129808b01d23bec1498319132a356478d40a182f601ac05082e1081e05540ab8f12881f0b842dd806d00d63abc1d8900a85c305ec050815300d616ec03682e11d5e0ebc207940a85c305ec050815505c201ac05081530b76506c1d3840f1e210b86170806b014205ec0aa8cc102a6267c2dd83a5081e3c442178f1d1cba17042da8f15038210741f788950de601bc0358ee701ae018401181ad06463a1c12980e9013e1f9477c441d804a00544ea440f81aa031c94f42e180d602840bd81551982054c4cf83a501aa031c01f80471d0e3c2c20f81ad1aa504fe2e081e2814316ec0bd83a500da))) (q (ReplayFast.packedGroup 6 0x2ac2aa5d54b0c6618d4559554b983618ec56d4fa18aee2a3a21cd0e521e210e47d05545aa8a54a2aa4c4ed09e213d451355478d4a1a8c5974fdb8ae602b47ed554589de13cc5f35543988e13dc5ea5541969213ac58a553f8d4a0b8aa9ec76d09bd54ee64491db190954e62ad855718c554c6a988b82aa6f081c55f5535857a0d1aa99cc6309063112a98c4f716c154be59584f1161954b62ad952b8aae2e3aa94ca5f145e13ac52455278aaa476aa92c0a111491136054917508361134070552388ee10927d0d0ef21e2402c86e90812162427c87281c11f41548635086a50d462d6222bc031003a174422b551f8ae204c40ee932103695476223844928d1546e06a859d248d546624593f0aa2f031406781e2aa2b025404981b4aa2706d407981e2aa2315742aa8b1aa7e74fcc213550f853e094aa86c5591565542e1b18032aa131a6c2e055078f62157436f5505870e540e1ac83e6aa035404319863515755406578863b185d53862b894e0a9ff13ec27b94fda32e28c2383c4f90e0d53eea7d86330c6a2ae2a7dcaef0c7630b2a7ccad10c76304a8d7c481235d5026a0486fca9ef15c4a6dc48b29b553d68e78fd910ce447c2959494a9e74d4c1969408a35f46bc26554f1966e156458e54ef84024a52a76c1f3042914f60c3853ca9c3147ca7054eb840e0b4aa74c35907d551a63899468a9cf1a843528b5ca9cb048c1eb51b5a36a1b22a71c55d0aaa304aa70c1310999537e9ab8954a9bb15742aa8c0ea9b7141c26254d98b9a3242a6bd4d70ab2155460e54d798c6157460a54d5967e2e5c1968c78a9a71af42eb869682bb01ec0ae4c17a9a615542ae8c16a9a7307c2ac8c64a997532c5ba8559171d532e2aa855d16e5460660c855918b90b5e8c0883105ae532c2f354d1a2561b0aa67c20715bd30ae35086a3185553361b28123289f513c6c054818c625202a65c3650246132a9acd35905b1532628e84c6a98f0cb49e785a10692501c8d254c59902157461254c380ba016426554c1865a483a61bcc370ab23012a5fcc3f1d862afaa5ecc3d0ab2302aa5dc6330c62300a594cb290aaa2caaa5ccabd0aaa2afaa5bc20704d146de8db86c4a3ef18d48fb54b58d464b3aa59c2b50cdd52c61058d9aa95f45f48d454ad86ca4b4631892d1276952ae15a834ca3ef517c8fb9494a6eb18e44244835a6ea20d28e0c573238152a62ab855f181d529e8b593b4a94b207c3f154a384661812a50c4eb06d612b2a42c4412909527e2ab855f182d527641887cca93701741ca54998ada1712921d24328bd525e351914ca92b18fc35386faa927120c44b549186da4a32896c2092259523e3198fb2a91b11bc382548b8aae157c2ad8c0ca913155c2ad8c64a90f049c257548588e6499aa41c4ed1685520631a8a92a8d715aca35547fa84a255225ad341096951f62af8860a8f7189c42388432302213443084a305a951e62e486a3225951de3558800a8eb1f44952547389264e92a38d34b223512ae3618869105e46e46c084ab05b151be249946d8d7e0524270546b88e61712a34c6ad0e154f2e31e93caa8cb515ca3254678d461b12a32d45907cd518e10782d2a8c32184421945ea8bb18c4a2e545780620074a2b545981be0334a2c545f8b9a18fc3134c2190be20c44494ab7984218e431b8ab698432b8c31d8c20a8bb18d43198ab4a8b7048c2575459859650f2a2bc36106b2115aa2ac5f128a718541c85451814223c2a27d35705ad513615a827ea89713b4257c4af26d1512611e8346a88f18cc3188c18a88718cc3188c22a88345b41f3543d88821124337543b84162552a19c44107cd50c631b85baa37b18cc8de542996520cb461e54279682446c63c5423890609eaa0fc0a11269506e2e58631282f45ac2f1540b856219ba9ffc56f081a1104262848f091a4e82765cecb09c94fc636c93f0a7fb026488c84c5098e0d640968032a37746ec36453f589ee13ec51453f3a742119421453f18d6e1a5a9f7c02f274148de2b78389246d479638a91e49ffb0c9c7fe53e78e263ef29efc0a1128d4f6e0508942a7af028448353cf865a3ff29e3c0a1127d4f16016802f04b2037c9d052a981b6037495453c1839e0d029dbc02f003a04d29c1ccad22c6267a984c69b015e0c8c2b993090de63f3e3348fcea6f70dfc3825379824e0b52986c025261938fe34c8e3ea29718c48a5536782923b1a9b0c4ed24561b229adc3171b354d4e354832d0df94c4e0ec80e0a61f048c0c381b4a61b03649d053098d3602bc191857321294c061b093a0a45715cc4348871100a20a491552f18d761372976c6bb0c0909ee2e686a304f53f962e686a71fc94ba619591cf230a0c6a8c3d18722914b1e22482ab25513b2631e8ec8a553096401893a09fcf3f9c446529f82921392940c4ed09e22f92926d1950df9492e9a586c8a4871a849258846a48321a436451cd8c7e4e528dec5cd24c146d67d38868a327120c9ce518f892e1a5a8c4c6ad1c2d444e27384dd028a149a888c497029a49b2884c14d219f125c09050bd80ba086a849d093191142ee4dd834ca15b223c42e50959ac210a2849c57718e9423e9768f12a117007410d50718cf21bca825c02301ae096281bc0db03c540d6190919305a53f967f2862e910f221c361462f8b9a18fc317501181ae00ca3cbc7972235) (q (ReplayFast.packedGroup 6 0x425c5d98ba1175e2df4a4a855d0c66476284bd665239d41a68e9859d212e54c48349277061e5984b165069aa6241a284bc153212e42fc274929f061e438687090270df240b2870d0ed086206f4b30908521c23c5c8598067075a03ac00150eda1da1be486350bfa4ee59141879660a12f41a4274929f061e58da834d069030258da834d069217e08f484b5427815e092ca13854f030e5882b35c63308a6102a593d117164d599e88b8b16ac43550cb339620acd3156c2ae8c0aac43322c6238c1f0c665882b33d6671942316c61886330ab6459ab33c6c92ccb21a403b8320a84f550c2ce873124ee2024aa1963f10d25784a138ca117fa316c6188c8d0feb18cc3fa5663a10a416c11e90b2acc31be482890ab047a41dab2fc243047a3b9a3f4d2dd0fd257845fe8c311cd6114c1dd48a581424f6c49a8907114a3e7e1958f9eacb703840c881cb0a95585619196150d360aac392825901ba11240188729006a596c1c849b79302277c27689b6acbb1afc24b82cf0d2d596e2b88750ac9715c488c8033025a131ab08c8092c222e82b24c1b503b2474ab06d60d1741550eb2596492a855966925965490ef3adc2ce81d510ed595e380930518e215dc642565597fa0d9c62d51c38d7e470ab29d24b186159460579372ac5b5914b16564f82920bfab26c6bf0d2a0c02aa0d2770a4d2cceaa08b32aa6354c45b68b8b09d62e82a98d53109e213b45b2564b97fa316c2758c8cac9313c42768be8ac8f2edc5b784f117195916b209643111601dcb2291171665590e9a996430d4e2d5ab22c077100a1f3c88b8b3eac870cac37e564186564782b1fc077100a58fc3e79117166958fe88b8b40ac2358c4b08562dac5a58c4b1ad635235221a440287cf26a22bea398cbb717622e345cc8731237d58f6195831a9dfb41bc9fc8efcac770b44685563980b604d2b1bcf1527f2420ab1ad35115f158ce0a7926cac632e5c2bb8ba0ac5b2024b16562f967e2c945998b152aca2d22b16c9c92c222e82b15c7b7111958a608981150d2d589e06680dd03c548ee2b9923aac4b020c0ee8084a6270774989562382ee06d2b10c55f22cd587e9ef961b27ad58762b38548ac370b4c1958da0ac330ccc8655595ab2a4d4ab0bc22722f15856331827eac270524273561196fa2e5c5c5956516d9583e9258c8cac1b2db45be8fe71715582e36a90d29fcf114c7f3560989da492ab03c2d30f6221cc36291cf2c0b1a8c5d85603844e3212927c56d249d580603680d506820bfaaffc49b0a953f9e1b384eb220d27267f389c8abfb029c14154bd94ae13cc5ef549fa93e52f2afdc015004a01ac1cb83d0abf31a8496884a51fb14d66107935887bb0f748ad55f7884a0f7680783dd22c957d655684fd2be7465c4fc55f1abe213c427a89e6abe32a7c27e89eaabdf2e042788b628bd317a41694de789c6379c26e55ed81422322af4c24b2bd157ae1d78002abd30f4c31655e7862e0c12af2c5c50b1647aaaf1c5cb0c4d5786a9086c28a370af428d55df8ab24532aeec2a30685576e1b285baabb3162479455d1aba2380a99fd33f0f9d38ee38b8e3aabaf049c9dd55d58ada206aae9c1df2575574679881df03c24aeaae7d5cf0aae156460455cf9876157c60a520b86da0dac5dd44758e2e482a231c47508c60382ae6c571098d572e2bb85a6ab93173431452e58f6221cc97255c78aae2cdaae2c37706c556bead78ac8ab87156460d55c1824645a2adfd4250bc556f635d86971c87175472155bb8c7255f2896c5cb0c6244b2443c6a1110d56e637b85e2ab6f083c4eb55b586ca3606a128d80a25718c489555b389d2497aad8c50524bd56be56a84831f922a1a426c6a910991e763ce87caab5b18e43188aeeab5715dc52a4459a5f61162ad4c4ed0ab63ebaad3c0ef08b51f4e3e98746ab4b1c5438646f790661bdaad1c71527c13f263528fc8a89f18c456844ab89561294253944ea68b18e43188ac4a2571b0c89593449a37346c4165489a912311a728c0991ca1568609185712b39567e2ad855518795676283925ea253081c15e9128a99b141ca6d94cd24bd566e09391689047208c2d355998ab652e2acbc85d2b2b465416955938262147c26355918c7e2a52ac7c5cb0c51560e1059582ab1b0c2c36b558b8ab6155461a55898ab615545e45587a6ae4d12ac2c20f2b0750949a25581869226ee4dd82d4aaff089c2fd557d841e21faabdc20f2775517607c8086956f517455b557980a604d2abbc127096955d627c8bd2aae7037423f55718c7a15d4a34556f8c7a0c94792556d892a0d8aab5d4750dbd55a62239266a9eb125434b5243a9ea490aab3c60718a5480690087dcaacb0d9c22984eb102b466c3e74807902a201c3e74f3d80ae06d2383c12726823cf229dc4530e0d14e61ea85390a7619d42ba86270c7a51a2ab1c5671035477602e91dd072155862b9881aaabf111c1f3555d840e492aaadc86f107e17eaa7cd4f91f65556627a9486a91715d43874bffaa963f62404d48b17fd1fd624183d509d60d9c22984ad080a1fd440447378d4a1cdaaabd5570c7618cc5415557964618d453b47378e6e1f3aaaad17d0d85554eaa9863b0c662b12aa9cc070c6a2abaaa8c1b52a9f03cc058554d829221da5ffd54d0aba15545ff554d98021564619440f881e53e6a7c86330c6a) (ReplayFast.packedGroup 6 0x311461d86a70b9a18d46ee5537aa723bbe256880d0f6253aa5cec32b1715113612d83650126107431e81d9089911ee37c847b06562e7223dc47b1ddd10763648869100a46e4891841d2d0254dc3e7832b171d54dea9b82d2ad0315dc777ceef06562e02acfd4892b3e3284b408c5aab3f1b24b428868a913567ca445685900a12b4424863518b156460188379046a032c9905213ab22024c02b81f70bd617bc12d967301620de438096850d36484ab43c1d709c9484e12d890723ea484ab42c6e1239619bab39c0cb01920d02ac8c0572ce656441bc9684920f24bc9ef80a1120e24ec49a93c70ab60cac8ed568581261afcb428317201a40bc1805685aa9a1a547f656818c6a225a413c6bf2a9a0c5c413565f84b6597ab3ad0b120b2097484f42ed85da138ab39c5270302593ab32d1cf2cc721a4b00d1b929d557d61278ca0abd7133c26981f2ab5f0cac8db42dfaa9a149a0fbcf2705be015c0fb80f50162105466585730d3637a2909d02f03fe00cc8ecc6bf231d470e55184ed153d07de16f81f723631054b2f50ffa642031c02b809321c340bc79d502da05a1072862d0e12a624314aa150e1a1c246645778ab915322aac575832b0c7e43fc2298adca3333b148ec50e195be2bcca8096692a424532817c2cd2ce5403603780d72c01345e32f966b0de507de16f87012b5e19bc375871d03ed2bc688891991e751c0602b8d1683ef56bc16f90e10bde17ac793869b2b2215cc20d925b06f219bc37081f7205e4034b3f929f067a0c3c38095312a86428c8e78ec510ce43b43d985a315b2585c53e4701867a1c0457850e78656448a806c199201943361768696a05f0c5cb3c8f132162090c82c4701a1e243241958700a01b0d94793900d034e2752806c8fb0aea40347f684812c6e40bca9890c59d8a428e5558add09d62b1a817d6812cfa40b67628700a01b15d419e830f03b215fc06f82392cc654c4aa18ec506562bbc86690c50c4a42727f6c6bf236107deaf680571e4e149c81781991e4e149c0c0967f02a6106caf68057012657d42269213006607dc19e82ad059a470a0fbc28909d20acc11581f715e23fb426b84d10d2d3fb67f6902b21da10c485086f9214640348738f17205a023c08692a6a14342ac78490c301de018caf5502ba056428418c90caa42704ac0a2849724260482afac1d90a4d40be04984d3099e1a5c0cc84e90ae640bc0c081d90afe037c1a0966503f20b34afa5665806608d416795f5acca2bc4380832b1dfa4142ac8c2df2cbd4e9eafa8af287e759141f987011d8a2bbc31f8aea8e03564454b43f3883a2bbc55c8aeb0e022b74a7d85cd0d4e0fcc9d3564595be2bcc57695012cd2525aad7c2df0d36197c02b9645016215ccb3a80df01ba0d04ad7568389d24a7cb3c5681acfa1a8420e86c3224621a4402968106562a42b40d5990aee12b455e567d95de2bac56e8ac70b9a1a9cacc9376aceb015cb2280b10ae6197415895af806a395a578caf315e22bb42e695aeac8b032c066865ca1c317bc2f582df00ae095406582ab0162106c92d866f0e3a17bc12a80cb05520aac14480df01b6095c8258ccf21c158de5798af104f62bb2870c0570162106c2b9802d1e4e59f4b3f91d32c8a078c272815302d258dcb3190e12a85591612584e90a4e0604b1b964f2c8a2a1c54d83272ce959fe249961cacfb00d4b3dc1990afd59e6af89544acef2b742bb8ad2aceb2bcc18d91850d91597e07993209dfb597c77e42df8bde0b7ab39c2cf006559c6221847eacdf0abc11a566ba39600d2b33c4432ae92f2eb338a2309f62f2ab33c4f509da289ab32d02d21460c64866562d889615fc06d865cac432f545f48bfb178e156cb02c63310fd1c0637d87010d4e0cac5d7488f8c662fe21f9c88f1052447c2ae85a507e621e25bfcb7f2c0a2edab0ad6532cd2509e9258ca12cd62ff216fc0af05be45d41ac85712a0a0fac223848d20d306642a542df86463c9c34d906905be4c6e9278de3862e267a16fc2df2cca41a41918f270ae21a6c18b8b27933e378a4eac1cb2a250b7eb32906900ae02bcb0a80a70d3617ac81b83230ae2029c05782df0cce358423f803501ba110c4ea42df864609fc33782df0dc209640fd93270ae23c9c79d848b067a0c5498d8b27034e497a60bc33316092c9e269962d2c6d0b7e12c836505bd209e182962106010b7e37081fb264e092c2b880af1e76122c98d82df034e131a3f4c4f914e10b7e34f8315067a13a426984d716fe587460b82df0fd21efc41396672cde2c9a16fcb4b284e0b7ab37c4530b5959968348057015e0c8c793869b072200c40d7966d04fe599412c924f055200d2b36c66919961bcab32c057015e0e44018832304fe096406d80a703c555d69d2815109c95516aa295292aea3112b31d0e921ca420486490dd1e2643c4814829b0bee06ec0c45069864641a413f8f270d3635763348ccb1ab92e765cf863f173941a602b80af20d2037c12c8031232e0e425bfcbb716fe2e8c5da855d0c664532834d19720d159863198b74ac8b0604947962dacc2598ab10c2a903a60d02a13cc8b183e0f546325069a64e09cc1258057015e5854053832306ca3c9c34d839122ee00c41ad825901b60a241548035249e11fc33786e9284e41a40cc854ea3b310749078333217f2c0c31f8b00a12f)))) (q (q (ReplayFast.packedGroup 6 0x17c42e984570226181c34d868b0d261a14aa18ff70ae64f7c04980ad00661a440a5842122ca444a0a5d3df0126550c7fb80ad006615cc6b08465034606c4090814b1f853fdea4496452a023ebc7fb5199a39e43be43987d12b3d42feaa1934b0d922bcc802d2e72a69115e08980f508ad18ae2b391cf233221a42ba80772c3a152c1e981870c564b1485f462ba39e21a442293512aae2c0c3158a729a2f0f84210492b976a2a6c5db8bb10c6a525a1b1ca992c622ecc8fb8bae822703d43038f270d36096c19180af06c6044c2b6924f0d161b6c2f883eb04ea09e468b8ca5006a268c57b8cb3067a48d4145862505b6267463781eb10c64a1412841138226174c34286930d220d8c05580af012624ac274953107c643bc0fb9005281e00ca877d54309d2174c34286911aba09642f686a1064609fc15a95ae9abb036c06f926e9257044c2e98363015602bc0498d5d03ee00cc9ef93c7125e02849ed892b283e18cc2ad8fb2a1430c3c84e4d5d822617b46ae504ba2da546c0194d5d815e0d8c08983eb0ba61a1434883231e4e1a6c8258d5d04fd412e055809304b2412c06d80df00663f0e2ce911283ef159c7e1411381ea17c4108820106c602ac089954303ee275c1f1c09327b655140198145033204ac86741f789d23c9c04982d30f6221cc8e793db2a8a00cc817814502560c3c0c2411381ea17c413a827904220d8c05580a7015e0c8c30380930d36044c1f181f6a13b432487786f921e10f8e36d85670de6197c1f14fc38936064c802858faabe153a1f1c5670db608042498697200a1afc2c784d3061e509cb0f83e721ca43c431293c683ef09e405580a7015e0c8c40483eb0402024c7e192a703ee125c01993c701424f6ca47892a83ef024c0d78d1707c64f6c01981f722224764b38938083ef0cf4187832b03ee43221f1cf2701263b142ba909d0d06437c1f1509d8d2e1afc19e830f1d76590437c8f092156090483b4fc39012026c8ed411381ea17c413a8279042208041b180ab014e02bc3038fc3022540162b3961d0a960f9c0c9916c9fcf583c7f3924b18b53f0e2b3868f01263f0c2c7859307ce15fc0c9803324964f6a7e1c6890d2a59fc88994408227026c40491db254e1a2434a8f270126492c9ed8033205e0464889833d061e0cac80296711e12427485590c7022604748138fc303720554909828b086642821f1d11300650d8e1918f270d360d8c927899f03be0c5a1b1d1cd0ba203d42f886070d364fe40498323015e029c13a8279092a080401283632a76564436d83e30de61a5c32f9566ab2354c4aa184e924ce111c26e93a509ca1a7c94a813716660b4c6759264a7f31a6c07a86070ba217c4100827504f247340d78025014e0c8c04993f90db61264379869706c6197c1f195678d7e509e19e8ebb0566596a0c8c1910a954fe604d80af27f147362e880f50be209e4100802f0062029c05783230c0e1a6c34a868f0d120b4492794272a761bcc6b0865f2ace473427493a509c6164c0a481e2a39b02bc793959116fe4734925960ca39b149c0c0924b16da2ecc8e68baeab2302bc04d95909fcf58847f39652ab23492c9be9590ac2b1f2cacfc32b06915646b0796532caa5852ab3d267088e44a2a9dc6e90ace54dea1e9266a84f1a541b153f99012476c953937d86564baa953c9d72c21484e16987a7223e0cacb2b51dbac1e594cb2c9426a3632c2458684ed162944a6aa093a481eb181c07a511d9716315c87fc24f2c35438635e902f0d2d305e1958c16a15351c458b4e57a6964472115c03900f907de29381450256066409040f583ee096c02b8f270d3608ac07a8669016215cc20a8ccb1cad2d76aa194892b3e19cc5ae8c5b090631e25aec6c9229a21a431a880518b21f3c63b4701864e093c5ae422b83ee096c8d881f704b61c04115871d0cde15b434d81ad1a2d08ae2f785eb03ee096c793822b22ea0d6420a9321019603349d190a9061e08e477e453b8aba14ea85ac333063542a612d90fea14b081c81a505d8fa240061959534845707dc11583872cbd08ae115830f067a17bc0fb8365214a4174853900106562e745828ba126fa2eca800d003233215d437c967f2001429e84e905104ba42aa82ed05d16be316c5db8c8d19420c9c2ad931ca0bb096c187805706ca429c1c8857320ba548436288692a865224398914d2c7e098c92550a78bde3c9cac88efca14b08ac18785ef1e4e4c9c77e505d833223ea801c44d2a614006b2096349dfb3bf476a93f9206508ae115809300ae07dc12d83872642031c2f5837b2ce600d48704ff7abea30c45db912918f13bee246961c883b081cb29422ba42608ac1569210845700d402b81f704b6484cac8809300de40bc2f785eb0e020d94793822b0839333e1038244883b00d434d86bf0d2e1204249841d2a62550c226847b199e54e4a9d84eb1fa6476c5fa4ccfaace315c6229527187511ee1959530889b1a848e7886923720cac97482d304ba46da20ec25b199e59d4acf831705e6054c2268ddd083a54dc5ce441d8d9210744348805102611ea6eed0b520ba0974852447b853a11ec0df808d021a0c6485390a9254e3bea226cff720020974801422b8126015c037825b2b2240bc1c885eb06ca1a6c27485270d7e476434b80330902133c249822b2b3e1134a9b956718ae) (q (ReplayFast.packedGroup 6 0x410a0b7c16f27614986195831c9f43466430392610aea3e82930d26124953e8623d8fa10d9221a42499223030e44a403b92e3040e4b145394fa18c0e492c7d09261840e40b2801caf7006a400c4104b7f8c0e2dfcaae96449d8b2a342ad8a9096ff2dfc1598ec50c0e2dfc23d82b311f6061c970836296ff0acc364860728ae49845bf964528eb51d4439509d836a454468f909ca4c3557c9309497a1de1b22a47cd1f03691cc639892a528832b243e78ad4a83f080416953f9a99e0b4a9dfc18704960c829c0c55b0aba2dc29a8c0c501a20b2a98dc0c701ae0b2a886c69b0cd619a437986db2746499c1bc8428a217442c37c910ca5cf0c04aa683169d8b3b14970c5752cfd4a9e817926ea50b064caff526f89264efa2a6c57f0a994996a2b83e6a3ef037c8fb5261a4c2124c8945261892618aa159c809056511ee2b8856d24c2550ca9885730aa62ffc23d50c5849e0c6a5ffd543218a2ffa23dc47b29f6344a930c56d0ae615c42b385530567181c1595235844e2e4a7e1c0512c49115e064957285670acc7e1832b08ad3e068558f8104ce4142843cbdd18e230ec60a8b3f06ce089c8435215857a0922909d3df27ae4f6c0509123065a23c2903c0db242947de06682caa3b7515c9d040b7a3ea02dc12f89a29b33010c6cc516d83de095a86acf8921d2435484784011789450e0e6811702a1447606580df222711fc33750bf839e474a825c24f20693f96016914298c70d64019445788ae552c7d98c8918c62b7222bd0bf2096115a631d533183a3214631824f1fc9431627695531fb141a662d9069191942fe907857729f1429e00d803128a9412e825931d18e942466228c1d06ce2f9a834cca117fa30c43fa8c789fcb0f547f2504ba9f6115c2bb92870d4e4c7464d50298552096222bcab915a62b1cb3b8456a04f552c7d95003a3ea4242128c62504a139ee018802d0db6474c90380dd1bd34e8c01a40f586be0f92001c0f5000615c424581a7099533fe56990ff18e924aea9784f72361241eb08880929aa0cb45a485772c5d115eab28aaa887357b4a9a93d687e718fc49d43e39e2642c412090808007000c34d8f2703be06b498d42c195a218fc5674113a39e21cc3e8834704ba4ba2056c2ad0469000e00182c10926550c27485670db6115c08980f50c0e241c1f985f10d0a174c05683e30a9239ec2c9967a87c7557c26e40ad8d2613a404980ad00660f8c8018fb7028a59e21f9c6070226241c00184930ace1b6c34d8055042a4b840f981ad0de6197c334954f0d7e124c2b3809301524f64a1342c18006159c36d811301ea1a6c16083f3087210446f48055042a3c9c495849319fd3a9e158865c99ff159c834492b8db615042a281f303da1afc26d95eb067a0c3c80590e9219243748148f132162420421780eb014510e6249843887e70154aa743638e020fca160c0f50c0e044c483800308ae024c2f885d306c60b02483c9072bd910e62b386db0a9e10840d18d6085830b04348856720d2159c2ba955f0a9e0fcc0c384390e03425cb32824f176510e610392f285831a14349869101264f7c1608363815202b401982df8d22159c0c9854b0b260b7c7db814503c50b7e34986910a4e135409581208583095c2b38b7f2c8a0d8c1f380df019a037422382cb068208d42a5818705821b2443480770a96061c9d884dd0a4e0b7c0b890a70e020c821b1d6450ace153c0c3955d05835404646814b2cd2459a0c7c18f038e04820a5d5f515e5000e67f8573029601541008457022603d4303869b042a174c495800305820f4c2108ea7064a275c54c8b9717422ecca938bae8583581c1b140039256015410a81ed03e200b497080a90ae63c9c001866708223a9c19e8439204e13a4b41929f0581409e79381c9035a078c81386f2a05744745635027933e060465642c1a0065512001c57308424e848b280df01ba10ac22482cb0682474c00181e285731aa4932400382a65534187919920560cacb3b90ed215643048138f0921860b0415c81bd00c60ed4001492b80aa08540f681f1015215cc1009543291224ac85f832520961044753c0351d4d412ea449543125642fc192857308420f4c9d080df01ba1124165866f0dc2078c8628697090258dcaa6904b0ce2548465095f50c6a4982862d4892a8624ac85f869f0d7e412e94a8ff7864e2d7a67fc14b00aa044caa742b3aa863fda0a5c1130c0e052c1598fc30ae633fa7e1d531254e3e8410383f29f43081c6eecfa115210ace0d782b319ff1a6c07a85f10d1602b42e98457012633fc6b08465034606c46ee86850d22444c8254ddd8d261a442ce904b03aa048267fc6850d2210849809165222645b2159c0f50be206bc345869b1bd203d4303811308ae17c42e9814b035e1a4c34586910d363f0c75386850d2219bc37582b3067a59cc21c81c92c26078a21cc1d719fe1672159c2570d0a1a4c34881a703320acc2748d5d046a13742ba89d509c655340b490c50656429a159c1a70332554400a8f271bba0acc06f9627046a55341878efc85670fac12b82b3225208da159c2b3228e07640e383170a4e10e26eec2570aea0fcc19590a71d4637727e1c8091f854736aa0830e9f8718f4b3791cd01be037422583411f85473631e865d01b60ac42ce8fc3a1ce53ec43c911f2c860b7c9d2414b81ea) (ReplayFast.packedGroup 6 0x10e68cc9530858326b496584df15e2450a0d0c05f09d211ec0d08e231121068602f84390582224437286eb00be11ec0d085eb00be13a423d848b232e497c096838d06f6017c274847b0bde22946948e0b1bba19bc392865d01a23574157964b0d1207fa6eec45708fe15fc0628ddc9c17481c9a8857f1bbb139457881509a5303748fb8d290cde58b4aba4d2981ba599a0d0c4e90342497a21cc05f08f6000c4488265087213a40da951f0976589c765859d03aa45ba21cc38d06f6025427491cf10e61f4421c964b005a474c0e68bff83a2139255dc68d098e3f0c68f899e912354c44048bff1dde0aca089c69b2129017e303869b00be1c74001811308e6453c8ad837928b2403c9d1924f0b06066c985411380be044ca80871d28ca052c732889082972edc579814b057a081c70594ea9123557455d8aed15aa1a8caef426584ca0aca089c05f0e3a519408982b31cca099241cc24f29d620e4314426589462ecc5d78b7d172e093c31f83d50ab249e2089c05f0e3a51941328113235221cc3e8902d0aea3becacf862b952a2a3c54b8a8b0c66490a132c05f0e3a0994a328e6489470cac20e40b795ee02dc3ed426589462244132862a9123044c35086c310e61f44acf8a8d15120d9c54544a389460acc132d5cf29f634a413244a380be1c74a328e6502261a8436188730fa221a4402959f09451fae239914e8e032e2c5b6836716f918ae5638ab906ce2aaa251ca8d0f9e2a3a20ec207200909965c58b7d040e18ec2af887e8227598c8d4405f8c0e044c9ef805f08f6000c251841d084e10a404c9457088211dc9f9848d099648dc0968264883b540420e870115e51076a80841d157618ac56f4701991a30c410387ea883b10743648faf10d215748dc93f88947044c02f8365070e128c3808363991a0d8c61847eb8aba21fa380c4a30d9221a48dc841d27f218ec315c55d1f5d128e5798abb15be2ab4364845310de1fac1dd807b2be5044e303805f08f6000c0898387084e10a404c9457088211dc9f9848d099648dc096813101060c5c132802300de4c6c10a8efc84cb1a6c01985d30be21cc4335866122da509a089c05f08f6099408982b3080a3bbc24684cb024626ec80042c1a8ae0faa089c26500be11ec8d48867223e044c99e848d0996048c09681330582128c77d85751d19128e8d488730fa210e4a2b80330ba617c410091b485830b0423d826500be044c24684cb026604b499e86db235221cc3e884390946515caaf80330c56174c57844a3891a3bec2a78575030e1c02160c47b04ca017c089848d099604cc096933d235221cc3e88439205a15d477d94570066174c2f882012495044e160811329962242160c2c11bba40b2132c05f08f6000c13282b3080a3bbc195848d0946153c0c392d72001128e2f585ef267a0e341bd869b2a0a47dc2514eefa9f6535c694cd29200133fe16988fb84ba0c6a089d1a910d246e4195811305a50b06816832b23c20b042bb950d204d22467d9883d8c7618d45bd4265a35221cc3e8805f06ca567c43787eb10d2580413244a3a7b60cac8cb8731062e0cf47c0440595322e845be8363840e0b4c31d950685bf092c18d426595162a245488453077601ec8cb89e484af1aec8c7416f839259cc0f1405f8946017c6508af318b6323431a855b2699017e0b784a327b611ec001860704ca109c21483d328ae19ac23b93f30566095c100805e84af40ac47d812f8656401202fc0990be2174c16f825700663dc4293812f1a46017a159ca9915d62bbc19586a70b9a18fc37e888b111a22448dc883d0fa20b4ca2485fa84cb181c0b784a327b6000c34d85eb0bde0e2c1bc82b306c6081c815826517662e8431a840484cb33fc2ad82d30f6246e436f87cb04ca0c94a9a4cffa1fe3222132d61b065609947b748fb97662ebc31a86a70b9a18fca3d436391ce2a645758aef06561a9c31f86fd111a1edc398961715090ace1b284a30566081c81595391dde120c67f8b9685672b1c56984832cf905be25194fb18c61b7c3d0816f176e2bcc0a582bd296d05be251860702de0acc23d94fb18c621e4951967f11f615d40c3926106c5318e6318c450aba3022631c55b0abe30720b7c4a329f611ec001945724ca0facaaf80df01ba112422091f7068219bc375909d0a8e05bc10091dd2056318c7bf91cd207d318e84884058ab621fa0b7c4a329f60f4c202945707d6000c23d926501be03741a0955f089211048fb866f0dd642742a38255250a02649ed8c630be21a142e980331ee2149c0b7812f00bd10165638add15722aac1b3840498c7515c1f5800308f6499406f80dd0682557c224844123ee19bc375909d0a8e181c1c8801b00a208d46318f7b2c4d410e10382bd21760b4a202c4530ab61fdc202503fa21643da7d0d6312c322c127bbd0991eee40fa7bfd0c121ae1be486c4f7ba8da3dea631d1631df910e69eb832b0871307eb348c470abe307a5bfc09918c51cc636d92a689471b2443491b91f42181c23d807710e220a440288730fa22dfc39894eb09453dc67b8909b1efe098482744a395922b7c54d963705aa128c09389f9208615d42d35043a4464ecc0c38a8716bb0c9c18e473188f6000c398842706ca2d74a20473188f6000ca2b93f306ca1cc27bdc33d21413dc67b8825d04ce3dea7b8cf7104be))) (q (q (ReplayFast.packedGroup 6 0x3ec631893b48083039c0204f6f8e263dba160c561058123662b188d89f431acc38d830b1cd5259e1af89669f1301947d84f81876a00f403e4f7f811a51127bdc55910bd3dbe356870b05623ef278ac04d01013bbe35a865b0e1939ae29286d68723016c1c84e5782024af2711c9cb0d89382e32a92029bbb0f7c2a4458b8b16385a694c2a525ed26ee4dd959e976f144c0c24b5fa5022f4427b8c4296973f34789815520152cce0288084964f024c04c84269577025404c854e9257053427148b3829a0c12452d02f23b1209e34a926a81e303c405846678aae157c4a7465f8aae524a23dcb690c7e2daa207c0d120210fce1f984f709f6229a1f9c8b309fa24da0d0c6bf09c5044e434840f2aa5017e4958b328007017c1918003034215c41f983870852229423b847b07d2267c19183870ae2044a1f9c60707e51976246849123a50fce0d0805f0646000c34d865d08f6084c45283f3249e077c042899e87e7000c02f832303421974452847b0422084c10085710d361d341f9900d2232132c2628131277a267c37986690cce197c141824b264e209c483c1c90e51209e9de84e902460bfc26a8827120e46d45fe4907ac1e4ef49a586c9186239ac2298f10904f209c8da8906914b15c418b8131030213321f9c3f300be000c191865d08f6084418781a10e9a084c10085710d36446426584c5024604b409893bd09d200cc168899f0ba21bcc34b866909a60a0c12588a5032e488a483d61b16d9229619e830f114a2aec48390a895772d7c5db832725d5241eaf08e5710d22d2c7eb8ba2914b46d4b0d8fa0904f209c87594151e29209e8769395282a1be478447bb87d600d232ec05f06460684001857106f619723a6c5712a2a04c4a8b465d8d3617bc7e782870de639d436d83eb19950fce1f993de8343181c0d041fba45200d20d0c05f0646000c0d0831703f615cc3a68213010a267c19185730cb91d3634d82870592021c59341fb83420c5c02f832300061a6c0fd87bb04260844042899f249e1bcc334828304b21c9606590368e0306d4202c1c523a507ee0d0831700be0c8c12d80030dd2159c2b6870104260844042872504de4c8c3a682b50a4e198c0fd95312a861014aa2474dac4e499a380c323114907ee84f90e521023e2478990f1052607ac312874c8343000c02f81a103f608442b983230d361c04141825901960fa441384550852358436d899f1a3e4f14b24482780be000c0d085ef03f51c06001805f034234a40fd465d8bde044a0d0c00300be0c8c55d81df0cba0a1c1098201050607bc99380970496068412c87250196036c06f82a90556199c2f685ef07d2209c38095431fce40d40c396228e031c04b2793b3291e15d40c392f3212d1c0624993db061e1c042ba890721aa588c4d681932a15241ea98959716651c069118f7f030e4bcc380482798c64c9c834859d120e593c413948f1abb0b3c8e94907867a241a55dc00300be0c8c32e8287050607bc374856d0e49241e18789071efe421c86585772121197602f83230006357455d865d08f52aee0d08abb04020ad42a985670ada41a4b088d91865635fa6aec5ef00be000c19185eb214e0d8a403cff7176d1fa683b823f1e1107ee2b983230d360a1c23d82c90716020c1b1802d0cd21bcc36d899f1a3e59220d0c7e90ae6017c19180030d3607ec10881a11aba0a0c125825901960fa46c884291ac2201c9c14d918fd217bc0fd4d5d8fd207ec694c5730cbb017c0018d28834315cc28781a083f715cc02f832300061a6c142828708f64c9c16482c70716020c1b181fb164e0c3c32e948e8fd3017c00183230fd21eec1008d2903be0c8c141824b100e492a694c3230d36330c334966d0de644344cf844723cd1eee23d8285012e0a1c34d85eb0cd2429c3dd86f28fd32aec2b687e895e31a84a774abb80be0c8c00188a586c622462e990a6900f54c4974954287e7028490983f3278d1fa610089d72a86492a392c28304b2032c06f82ab222519769e0954c88f70a1414385f1058e174c12c44398d7e53d2202cd91239d0d8e1428287058e0962159c8072325017e303805e84cb0cac92682d283431c7492784730db657dc2e2414b925e0284276893480bf068438e805f09d211ec0018405056609946188af30c76052a132c69b034211ec1b182650567068438e805f09d211ec00182b3080b11cc2e285832bed0ace02f82b30d36068423d84e9087206a492f42b38566068438e805f2c8e51947329501293e21243e581df069a0af4af842b383421c7402f84e908f6000c159847322b61714a2c858323b50ace0d0805f09d211ec34d82b3087210140d49296880b4664202462b849e09a221cd24f15761a342034405acca18aa159c1a108f60acc34d83638db6493c0cd82c18b06488a159c1a100be0acc22681df2be10aceaf7862b107a3f642ab855916e1068602f84e908f606841609543070e0acc2668c8d17fa04c43f442c18342017c274847b00060b041c3842727fe10a2160c47b00be06841b182c12a610d8e2748439070e388a0d0c05f0342550c9d38363056753fc64393f90d464a4a0d0c05f09d211ec0d082b311b254c421c82c18946428a159c2c1080a128c15942c18342017c274847b0872123494b81310582065c2a742c1871a0dec246933d0db6557c2f582c10a95) (ReplayFast.packedGroup 6 0x351c0288da2a1e3338c6a38ced079a36b44588da49c7f1a6418b8d4f1ca63302534c69b0d321a742448317095233046268d472961122634c83171c3a33040f0889485c30b8434c84e928da1a7452484a9091254a434d8a650416183c53488b58b9250942f244898d321a6c532820b117e076c37686ef0cf6530471f83818d361a7470e8d9b042e21ac02e821b00620e5c1c0839485c313a445a82e120e61a741058489148a127e3519294891313a4a36869d0c1e288c27b8a410912512452542e189e222d4a3682e12892523a170c8b521e2127c170860f28f543c6274946d20e6122425388b521e2082ca0d8a6ea1e313a4a36907308ce0a24254950709e2127c45a82e10d4215d434c85b7062e4b444e48e251c3e10bc87883a0916b51b4274869b0d3a22d452184ed14b2122453395070aea483c1958a16aa0f19e433f84dca91f13a4839869d179612245184e578c724362233d48f03c2119a244c6ed1c0633ec71d82b1291e395a009c3550912004a170c6a305c1119e37686e708ce0382a82d2210fa9540620a8396a7cb111c20a93e4a9ff03a46fc83f5225d53e637786ed036a1514b2454f59c424f96376869b0dde1a741ac93e5072e151479e54d5837e3baaa67c5c9266553260768f80a8cb00aca3254c18dda1b9c2c3846b0b89529e31894a6a96f382c67d4e238d4a388aa52c5991c2d425e83986790cfe425aa49c69b0d321a745f08fd51799523e33c867f0396071c27044678b0e119aa45cc4109f62912a42c20f14c951ee27684f514b551b609186ed0dde5452839c6790cfe41caa32c6ed0d361a7400b8099084a0e5aa2cc6370815515e34c812714d12436023890ca89b093c19054498416275aa22c6ab2afd51068fc8cce8f8f1aac11394eb0bf61f1c3d35427864e445c1a3824b2899464634e83232321501e1af8541274146ee09182d509d246ea9c2c63d2709436610790d8a7f3582c883528da51a48e2831cedf0762418a6bac01b1ae938d671a925ea7e7082c86c53c18ade0e1c26248a5914a00ca694c44b1a514ed635b859b0e1d4e9e24980f49c7f38fc18b53958dca09fc80146d38da60c5a9c1c1ed1fdd4c6e2458feca5e71a7436d85630de54b863788282a15315c485440f1809603c296bcde906b200d239bc4ed0e6d346e2ab84830b960db444983d51a354b1694485690a0638d602d84c4976311cc71a4b0197620ccc58052bd85560962953c6ab044e26a23e4d117064e1f22949c20b040e29fa4a0c62512814a1601d807ca5030ec48245279847208d417a81f8a49f00ac1c9524d8a52490e22393e4a45307d43bc52138bfe1a5a8f9d1f30e85480e14c882aa3e7203c27f51e7806e01f28f0c4412a05473600c91cca3bb0174019837b04394766047808d1ec53e36219843d1f1947360178392a32b00c4017963aa3271f643a74e4581fa39128c7c3232ba9394e07c8e52a27b075489e516f83ea0a9c119514f838e544a88ac04d0269444e07c81e2a21b31ec62484ed1921442e47c93230be143fe1ac955ea1e3529432450ed80ca019c17350eb855e08e2872c5631d35436694a86712b7d435e216845a843b017410e43618d22152c2a783612abd435636d9562a177111c1f249efa17627bc27689eaa1972b1c56e84ef13ed42ee27d84f5157d42a688c84c4a14f125c271438188de48749cd8705015e0c8c1c0828703de00ca850d16509b9427e02e8b7ea13b1644b3f509b992a426631b8c2ca12f445426e509583f208da848c1c11dd5421e21d93ea9f5710bc9f547df81fa01ac0eb87de9cbb025c15380e09bf310d41ab839a936f0edc1fc8df88ebf00e43af492983820502486c351075212a41b749018ac6397247fd08105ba4322479c325291522862f888b489a7156ca2543458d6224d4269834509f613b445086b711e522864869197114123ce49a84d3068a13ec27684e90d7e4b2c2ba88f3298223d48cb889c91e726dc8cb88c291db465416a434591da1adc4ef83450aea1afc480854990ba501cacf44d38a9223b4479867701ae03541a284d30d7e1adc48089df06860cb418790c891e715242ba86b1068b1afc35d86b725964f6c4e68505068923b635889228a9315244768f1d114123b62a488ed0aea01b476393d68a9323b449a80a10a923c74479857500da24a47638faa91e722bc2bb88fe8a93159c4768935014215242ad855d210e1afc47988f50f7223c2843c8ed126a15242ad80a10aea4f3c35b92cb128e14144c0492980da1adc76389468a931a7c49a86c310e61f441a68871105216b4077806106920a3c0e184310d0e15d44348077243e152405080d9004a0cfc1f783e691db1afc35b908711da26ac49450878d7e1adc34f91f3064e0cac48250698ae204c4a644fd1a86222d27d5c57712650d164bd8021002a4f6c28988bf026a049c48089df01ae0354037834505aa0ccc3d38fab1fa2447c2fb9304a07f1adc036903789261644273502da6a658ac8bc502b80de01b47f3c6930d0a0c124d8d1b9100221242a991ae934b3b9c2fb8f0c926b26944d880a10c3224d24d4c32705c5269605089350c2a26947f389a9204f1a8c808c6c5200b21a47fbd1b928713f9e050860f12693f5e37f85f09f9f52148074f9b885e3e6a22ac0af08a93f3631895e29f8715c4ac94fbd8c62563a7d9c6d92a11)) (q (ReplayFast.packedGroup 6 0x50e34c814286070fc486b418f80fa050e0a9935a827b00f44db412b8d361a7400d85f8817f1a6405f813d02560c5a09ec0bf027a050c07281a719f9050e01080270286487405f813d0d3621ac6cd803b0592096c0178019025610ac34d869d034e078c67e859f08d60274712874f0ffe117c1d283b5072a38720a1c13d0d3621ac6cd80bf021e0084013802d0cf21a0416380dd1e0e0c0c119823f1b7d02fe01080270d0219fc16482c7017e063c07040bf8e3e1fbc09e869902860c5c34d886b1b3654e43358e2501da04140178019005a1a7416380be8e3f045c0e38021004e1a640a183171aee54e471486ed0cf21bbc16482c70e3e078a3f7c13d0d32050c18b952f2a7238a401080270dda19e437782c9058e05546a781170eae071c6bb96270e3f16d423a81b504e63794230c341043f0c6470c4145838e4a820a1c1430d0219fc0c74143828a041434d886b027a050c1638021004e48743f7953b0856054c01780190d3a11846d68d1d1a8200e410f83a500fa1cf43a2923f0ffe23f422d8db107de111c1cb8da907e2368a10fc42b0d3619e434e867f072a368c1da8f810e8a1ffc22d83f1043e36a2230c1050d3604f40a182c70042009c90e87ef2a76054ca9c802f003200b434e871f017f35141ca842b0d361a6415a86630c36118405f873d250a3e042d5c3af1c8d02fe34c869b0c3610ac91f87ed1aae17cc33e867929460b6c09c80bf038206fc32688871abe0ebc2d54d5f8d361a641058bee9aaf17cc72790b71cbd11862f984609a8b04f401d842b020a00bc00c802d0d361a7416382b5074a01f439e8745247e1ffc22d83ef072e198c30782351abe359c6ab8d450bee11826afc23f1b8e23f41f88ddb088e373a38fc13d007604140a182c70042009c90e87ef2a76054c0178019005a357caab873d247e558c72a88fd1ce6111c3078e63046a02441ab871f1ba5558e215869b0d321a741ca8e490c3617cc85b8e54aaaf04f401780190d361a7494283a5072a3924aa9c3ab1ca954ee07681811c491fbe01080270cf219fc3f7814509cd050e0a99539027a01c434d886b020a36bc01d8fad05b6050c0c28d631c8204e48b887432a7601f4076866b1ce154ee09e802f00321a6c34e83a5072a19ac72583b51ce139060df823f1c820bbc6eb4fad8d323eb2a9cc6790cfe13a4170952f028a138aa97c699062e34aa6f8c0ed1be112261708d2a827b0064164952f027a020c1e78145091104f609e866b19a904f616480192a5e54cc0a1802f005a1a6c33c86810d3a0b1c09e83950c1e0f0c11a8cd9060a05d4a9d413daa720b241638cc9003254bca998143005a19e4340866319c210cc09e860f046a0c14aa8c18102ea553e66c953b85c2329a09ec0192a5e54cc0a18cab05b6054c082869b0d32186c2f98ccd06a20e743f09171027954e600c802f0d361a741d2839519920e9c66655338d320c3c660552fa45a38fa97dd2fb08b554a634d86ef0d3a0a1499a949aaa4f4c9c9918284a66b00c400e9334aa3f1bb434d869d071e0174212951b86b20e52325c2970c9554568ff8f892a1b00441cd550b865627eaa84c1270c7255ea069c59d01a60382a7cc0fd1e2953d625483a91445538e31b8a9ca9a303ec02880828a7f03ec0434413882614fc921421d872a00c410e54c1803600c41ca54b18c6218e44705185802e00a410d8964895f156c2575117a236461488b49a7a68e254c4d3855513193a2e2b795b292a715bc1c38b26929f3a2c4a98555129d3a2e2ac855d1311259604980971b71252e28b8e8a8ccf199c4b28559129515361c18f0e81a71b6c06980cf013202542a654938ada47ca742c74b24e237e2741d1f905a539fe74194931cfe0974742549384be0984769548f86460d8aa36c48b0a06138a77bc4c107293b461058ed69d073a0c76882671ded1bfe2b783870dfe496aa12c6312b054ee69dc8fb0a7cb53447d852958dba4fca3cac6d90f293186a7195c318c134e62c88d38a3e7142c71d446188c2355c6aa80ed216d43c607680eb1c190b86170909789d212226a5c107027911866af866b1a950fee0f382d2870336b43358d9685c30b840a483fb05c205a40b38cc10072071c03691f302a6048c9f2942507023894076946d1c3a4a54230438185c205a40b38cc1284a4f940e3806d09d2425c06f838128da03ac878546d85c205a40b38cc10072054c3af807d0022042439f87431aee1f5c407819906de0dcc2808cfd0c6e43643de43818d361a7470e83bf07022f32a12ccc10762387a9f2c2e102d2059c6608039038e01b48f9815302461a6c34c869d095238749f28461074a13c41dc838f18fe3894232838088c33874a128e2501da01f43a287ff08be10ac22f8461086210b41f794f51c59509670e84e9212e0efc06f838129254f960b48e1d038e01b4274869b0d3213ac94a8e25212e0efc06f8fd50703082c1c05295828a05a40b38cc102a603b42d1807d1c5a1cf49108e1f1bf238849f294f8a3e7077c17050f18cd637ea6c3c05d1b0e0e526a3c20b040e2b5a534d1f300f9122633c867f09c50b861708a6909ea13ec0ad92951a8e43c407c808719c61a64244831719fa0f3471288b11c3d43c634d869d041630fa6a3c0f9010e43c46a3529585c2056c71fc699062e3302534c15b02ae29a471f4d47a45a) (ReplayFast.packedGroup 6 0xf349f58f5524e203bc3fe845b08be0fbc0a185a32abe3d620b6c0f902ce05b47178f5482db3d6c07c8167038e339c67289131e92336c00b816d01be26120b6c06b27264eac7a2816d1e8d244e7ad843d01f2059c44a8f4f06a21e641cd92710ffa071c077845f0b3e078a427c17d1e951e8e8ac8f4a8f330ebc1d683a71cfa3d5c65d8f4e865f244c7a281ed01de213c938881f087a01a419785f3264e4c5c7a382ad26323d340df8f3f046e192e1798f4a865f0ebc21e83a0858b1894145808f1c9a09743cc928310a21e8c96a864b065e0b123b3c29727a90d7e14f82cb0d2a09bc6ce8f451e861a44343825906be037422484471eb63d443028f591c2e17dc1a08f4d0df21fecb268309047e1d9c73e435f86be124c9d04c17888e501a5e5c2ef1e952d6611e8f431227090473e87811e9521d620691e08fdb10bc43a884f0fda49c43fc839d2b4e0d3c1f7955e90eb0a44077842f0c9a1bd443a839d24e21ff422f859f135a3d040dd81b91e9a3cfc15682fb122521d60db834f22ca15147a081bb03723d3479f82ad273d218e0db877702d2045c7a081bb1e9a483495d4073887a17dc047829b00ce0e7412087dd0fc649c47a491fb10c60b6c039927502d221d2039c0731d1e04143bb4875a2863d040dd8f4d01fe574c46e416d82da0e9473a8f4f079a3d447c685f706a221d45ac416d81f605b40434b5990c60b6c363416d82da3d2a580c71501c2382c2e18e1695372a6c79183af220d2a6e1d383ab1e692906aa28bcb2a9213f427b8a40950f27c44f7c63b146d26de31b89e890d713d427d8c3e90af2e6c2768b84900f0cac5d447fb96020c9c5ac478d96a60c9c5d5475786560ccc57f474f86562c0238fc71f14e60ccc54d471f86560c9c54345f98b560c9c50f45abaa1628322c9cc17100d12262c9819088c310c46f844218842098412e8f6088433d7412f8ff487cf2a3454884ed15310e064f790ca860b15cc214421fa05e49aa0c8c5670321076638a93b482eb15cc210414382863f841fc8f54828710041f88f52817f02fc81e828f208102fe1458295208d00ee01d80bf1c7e554401d8cc1017f1a6405f817d062d02fe05f8d231c5102fe24480bf0d3a05cc88a4139891238a2095c6050c3503661708e288077050c34c831702ea0c3c095827301b200ec69281991a320c6469782ef047e348201dc1430d320c5c0b48181061e0b6c0a9812b04e6036401d806305c237cc6b1808f03d2041c72081390ed21c8c1a7869b0d3a02ac05783971c960d4472c4143825609cc06c82c9058e069c0ec952f1bca0c146a7814303c606640e4821f1aed050e335859f02aa00ec71280ed028638a46f8842f1c3d0c166f2809300da1d5c0e39627033252dc2308d7683b3054c09581a704e6024c16482c71bca34ac0cc81d91aee0b84714816b043e353c6bb8de50cf21a0419d834105b60c1437a8ce900de4e4c3b78e0b0856385c40f8e31088e192c71041438b3e16d4716843107021cf43fc8fdf02850e0671681c1247e3baa0a1c69b0d3a4a147c083a5071e3872095c12b19fa0f9c0c0814319ca0b8468641438d32347a095c12b0ff6050c076812b0dde036401d869904b6054c18b83e7013a1d2c938823f1b7e198ca938e310be6387c21983a082871a640a18153062e19ac71241438256096c0a14145887e20aa0a1c7bd0e3d04ae34c866b025639541d88e711d463892095c3b9075e1a6472c8ea31c3d036606c812b0286113c0a283b50b5505160a180ed01b204ac13793350d364cc4163814507ce054c1c085f91a023e043a287ff08b610ac218842f1a223a5497b45f981b204ac1379335028605141f3838102a603b434d805d043607b467886631a2a10cc22d8d030ffa17dc938874127da215a1c0c69b0d3a0fbc1c0805d072d0e060a980ed1a023e0439e8663244234542198dbd1a0505160a180d9025609bc99a869b266202fc16482c704b621ac0a2840107021a642fc414581da1a6434e878d10a6054c3a7831725620512435c0ed0d361a6434e805d072e0fbc3c6885302a61d3c18b9639028b54bc3ff815508b6353c215875682870364095826f266a02fc34d869d04b605140a1952900ba0e941cb83ef08de34243f7c0e50f19050e3f781428ff7096c3de47ef8256036433595530b55050e06c871f017e04ac0a2825b01ca050c3c641458d321a740a98317256254bc712815b02aa38a40a28d4e828703640a1871f8cd634221f3c699062e33f20a1c3ef01b204ac13793350d32096c0a183e707f21ef40a985f9862e38721f3c3810d320c5c71041438d3250cc3de8153062e3892095c0d904b633b409581428703054c3de418f8d324d6a095c2b507020ebc6d240d98cc61fbc13c8da5075e10bc38f82731b260b1c6da80d9031e36a4312835702560fbc3fd845a82571a6c34e838f02560f0c3078199034e36bc11a8d6b1a3a056c6c78039021201f4747873e831f015c34d869d0bf1036613c82731b2636d414b87ef1b4a0ebc217844f0e3e023c04982c71b4600f41a8886b1b52063c01280d90e0a0f9a0c7c18f088e4bda435c3f1060618943fdc7fb275a0f620c7c6790dce1c2c6d8818f2422367a0c7c0630d32070c415873d031d1fbe13c82b507011c7e13c82b501da0e022d5c3a52a3e16ac724414382861ef22fcc3592a01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17dc013814325ee1e6473e844723ee3ce411f8f530fc63d0c40f826f0ed6192208bc11b02072d647a2400f82363d147a881171e7e1de4081811d1eb617dc0078f4d05460e82081c0df02363d140048f591ea2045c79f8105016a214468a8f551e92040c152829f02823d6c7a3876f0bee342208ec11b1e8a045c79f8779020a0ac41558f4d1e8e06fc16e8dea8237046c08c8f41023e0474681411b82360a847a48d15022e3cfc1568f4d037e0a9c7a3808f1a3d046e08c8f41023e00bc00c8021004e00b46738ce5046608d42ff90e0801300b40048f4502360ab43c180091e8a046c15681171e7e07043bc810506761e940478d9d1e8d0cee016841e823700247a2802d02360cec68a8f490542107e21b85f304690cee7a6833b1ea2041408b8f3f023624a43b892f524a200247a281c102323d0408e80650ef200b43d287a3001a3d1c1d182a70be649ac11d433b9ea2041408b8f3f023624a43b892f524a200247a281c100ca1de419d87a50f461e4219dc1191e82047c6738ce51a2a3d2415092790be610da08dc0091e8a0b6c08b857502323d0408f802d1a6608da004cb591e923d4408d8f5b0bee1d6c08b8f3f03821de4051833b0166002400782db11ad0cee5ac8f491ea2046c7ad85f70eb6045c79f80a3083e0cec21b475b822e3cfc082829f05463d1c7a682dd1a9e24a220fcb591e92045c79f81c10ef204140518ce719ca47fc0a9898482372d647a481171e7e07043bc810501460a94692811b0f4a0cee16d8cda823700b40478d208233046420f8f5b0042009c05182a51a4a4c5420f8f5b022e3cfc0dc808d1ea201943bc842b089211143ad8f531eaa4bd41ab87990735046608b8f3f02363d1443182dd1e9a0b6c08c80a30675218e08c8f510042009c05188631e9234546af4863885610bc69741198232107e08d8f450742107c7a8811b1e8a17dc08b8f3f053e33a47a3441f9ea2046c7a285f7022e3cfc0518863083e10dc66dc2dd11af0cec7a6441f822e3cfc08d8f4511ae0b747a68f51087a06e43bc808d00ca4b6c40f88630bee028c20f48d79ac63d42431cf51087a046c7a285f7022e3cfc0dc808d0ef2041416d87a5086f3d4408b8f3f020a008401380a301c621440708f55088611047ac84371ea5046e0168cdb0236345446b8f488237061c66d811b005a218c6af411b9ea2045c016843d1eb60abc08d823a99b700b466d82ad179608ca66dccdb1e9a18046788f511eb6358e21e8d5f822e3cfc04681b9020a1de43d24cf185b645bc6784d5784823d22081c1171e7e008401380a31b8a040c7a6939305ba3d126a7d2051d65347e3bc8105005a1e94431c2db046d046e16790ce82333d6c15882ab19e23d3208bc1171e82218c08c8f4905463d3414f8cf082332d647a28f4b0232046c01682f31a0608da431cd1f1e9a218c7a28b591e96377c7a44d45888e3d4a66dc8511eaa050c66d8e7c9a5f4ad40704d258042009c05180e310a203842228f549a4309647a34d1f822e3d04016825919e1218e32588629a07339467386bb2425218e01682328ef3218c144802d0466218c3bc8f5b053a340a68ec14122e637e23bcc863051200b43bc48639e8a0a241498f47005a0962230c5a308c11dae3128f4682d33d340e18f5901fe3d340df8f3f03763d0408b80a302d2078c2c191d285f70bec7a2866b07432d647a442fb807a0d4421e83a90be60e7497a874524e201a4274866b1e9203ac121807d1e864afc6a182f31e9a45bc43187a31e8d062e0b592a082db0ebc21e816d038607047a68f3f0546062c2f982fa83170a8c1d7843d03160bee42880a319ce33944c2816b1eae168c1d0418b8bee3d1417d8cee82db0ebc428843d00d20a5c047876b0eb645c497a818b1a3a17dc7a28cef05b605b479f950d125134760478297087a01a44288dc8831701a4428875b25ea062a688c3a724e5094614b82509a1347ec759485181da3442051cf5101463422427c3a71b790e869c483a08147213c7aa842f10a23d140a181c5039239f47a08f4d01da028a427cd11109e19847ad4cdb81d6336a68cc1fd04b134560758d11828639f2428c1c702862142681cbcb1e9921466818f5b1e7e214473e4d039a0607d47a381c503923d0418c8f4c9a13071c79f4d0381b61de2680c1d32d0d213e68081c7038a072479f8f411e9a21447a2884f0145340621e8f5090a30194428884f81d603b44278f4890a307247a6829d03963d6437c843f038a3d0404681b70eb6214432685f3264e33c618c8f468f2300347a383a30be64c9a3c1c2db04651e0607f8f48831717cc0c5416d85424c8c11c87811e85050e7a881431eb605b43318f48801f06fc03282dd001249d43d28791001e08a2004c00900161e0a674c28905420a8c7a28f4d03d60b74114920510c9336e3358f48909f19ac7aa47a3811e0a5493a4781847e3d2c1798f448537342c890428d85120a2c14682911e8e3d149148f5a832b03e41218e7c82db05b47a28f4b0f0208f47a1416d82863d6c1578601046a006c3d141438c7a05b479f81951e92213c0a14195909e39d47a7843d1a463d5c9f587e323f603e40ca8087245a3d0c00d829b0542183c11a429b99ce33947a2829b0bee079c11482dd1e9a244e15181c91309050e07c922d01f222547a7843d003a348c0438f57074a) (q (ReplayFast.packedGroup 6 0x1644a37464d8f12091a325c20b10fd19263e5834888b710bc22d462580860dbc8c9809e8c07083c97145f989f646a22d7c63f2b9116ae18585478a2a4ca226bc60121d512e632c870a84df111c137445180b64edc1ca4437813610847f982671ffd10ae04d825f1eed107e69e870e880f0c9c1998b6e87ef0fc41fb8884874304243af439d8e32335a1c4c6370c66325a1afc6b72b490cee2bb8822851b082c14682d8865f13b48a6430382f253e217dc04f01090bd638e912485d71c7445d42c58c6e18c4609429b86da224a142c3891d25094614982850d46317c66982930d46317c162829b0d4a0a4c59b828506720cdc4c4893504a21a7c31c86371596303438a94a5243a462c58042c585261a8c62f93f30537181c62e4293850a094467d42858d461a843388c6518e60a4c636820b05a61eb441985e5050a183c5ef428da6ae1792142c36b051a0a12149c6a10d46181c639428d891630f2128c2510d421a8c6398c770c0e1a84a128c6c850b0d941b58c3d0a06101a128c64f04a109c6214842504df0d649d042518d46317c3518589131e264c34f8474845b1104208926683eb51eca4541eb8132111c977419583a2474a0c4cb4b03123e540ad8eae831305640ab8e9683032a6c1da8f2c82db122c9e04169849e42d20a1c365291904fe0199119023b0ddc3f2411b8d261a1418041198862070c415410385624be2051c06b078a592a03fc41529d101ce2d583330bf1003e02b8b7e8013002400780ff051a3d22004c0091ea2003c21792b48013002403f8f451796003c0a18e7d23a204747a14009801e1e0400481431cfa090c12080731e8607b47a24073801e032c0a18e7d048208cc7a240099e9a01fc7a2807302063d3c004808f1e8e07d40488f53001e031c84f8f4301463d240ca800e8207003c3c08073011a3d040488f53011e3d1c00792b50206488408d93268207050c73e83b5001e03346738ce50ff24c9c7a585ff0d7a0bac34b95a70a8e0fbc07a407380e63cfc0df800f01c6032c0a18e7d00c649d493881190146040c7a48f4f04863d0c98b811b9ea217cc08f4119a56a003a081c00f018e03140048ce719ca028c7a48f4b05d60bd408181951e85040e0f6829a814703fc007407f828639f400780ff1aad01ce00780ff1e92040c00480a300e6192c0a8407382923d2400780cb028639f477a8072801f003c03f8102822f1c24753407f801e34540a18e7d00c601fc14482af054e0ab47ad8f471e9a023c08b8f5508663d441d782431e8607b419781190be6193432486f90c4a3d647a9917f0fda34447a74119828639f40078d1500fe0a241578f5b054e3d1c08b8f551ea2090c7a182b50866023c0518f4b0236060409f866e822f01fc1578f5b001e050c73e811704863d0c7a583c9077e3d447ab8f4f05f6046208bcf51022e05a443a8f5282d301fc1538f47055e3d6c08b843d055a3d340078d15028639f40318169058a3d0a0b4c1ed22fd045e0a18e7d022e01fc1578f5b01be003c1218f431e96046436a85bf030212e423f411780fe0abc7ad82a71e8e023c1568f4d0512003c2ff822d02d23d4c43a8f4f06a2045a0b4cf5b1e8e023c1ab81178be610f468a81431cfa018c00480a319ce33941218f431e9645fc7a783ab05f60e747ab9271022e49d40df8f3e80ff01bc0078d15028639f403180a300fe3d5492a8f5301223d4421a8357048619847a18f4b1eb64c5c6a18ef505e60a442f98f4d1e7e06fc228407f801e050c73e80a319ce33947a8842f00fe17cc30086030bfe3d6c14882431e863d2c1978d431dea0bcc3268f4d05d63cfc37c8697037e3d640c48f53088e1504728407f801e050c73e931700e7090c7a1400f9e9219ac0078f510676050c73e80a31eaa21441d7842f00e63d4c9b792710ffa01fc7a3809727263d1422d92c31b0a08fc7a1407f80e63d4c7a881431cfa3d541d7800f014605a47a282a1279201fc9c9860f12823d6a0b4c33b028639f49b787dd250607ac14981890cc63d2c7ad816904a20a8c9814073801e028c04c93931e8a3d440a18e7d0cc63d6c7aa823f1e8619a46738ce504de3d1c0b68f5900e61bcc13b821723be17bc214955e80e7050c73e823f1e8609bc7a3816d1eb23d2c21783af10a20cec05184131e9e0d4485b807302a64afc2d781e284df0a7ca02400f9ea20cec0a18e7d19ce339421582710de247dc331866b1eb63d541378f4511f2549c14286030c1e181c1818f53088e3d640b68f4706be003c34b4303828639f41d7885126de49c43fe830308b63d3c1f78571071d09be12d842b028639f411f8f4304de3d1c0b681eb07410a168b7878b050909c67a891f704b60cec21581431cfa339c67286630cd63d6c7aa86690de609c413b8f471e8607a40b683a18ece3d643128d448677198c7ad833b1e8a17dc7a8433b8be6028c15093c923ee0c8ca9342a583f208d208fc42f074e34ea08ec2430f01046621e82911a2a04647a3808f0206046e7ab83b11a863aec7a682f31e7e4afc0df951482334c9c081411782e2054426884d7219901fe15786012791003e1758f4a801300bc7a881191e820024215843b086a3d647a98545274100260078f5b02363d140048f590042009c0a18d291aae39f2007c00f00123d6401081191e82045c7a4807f1eaa046c7a287791ea2) (ReplayFast.packedGroup 6 0x1f448e382fe869701bc036868724d9052e1a583650a424f6c050891901aa031c0a5952503c6149477c88f1069a13a47f14525814224bc27a8525069a23c2292c06f00da0bfc19293d28297246429093db00de01b40358525125e24cc17f8687064a3d2c49a814b0ab616e4a2d81849e973d44499c52127b6028448c88f11e960d3427489329e9714849ed85251232052c1a6d11b10e61f44a38834d04020ad47a945258142357c47885250a123d2277cc06d1ea90d2e1a5806d01aa031c77c81e31e963d5635f946c9e9703541a580c71df2078ca92806d00de1a1c0358f4b031216d49364f4ba81a3be648c8521069601b403782ff064a1a1c0358ef91e96061409195809e9724642dcc4e9125e077c49a95410aea0d242dc942c9df3357c1a54deb898258e21a5c34b014223c448c80d5018e01b40358deb2a4a078c0c481231df20b548dc87cb069235cc19689469df301b40359525281a06226f5c0a111e201b40358525030924ce96585750b1237aa292c1230a4237cc9ed434b8a4a142429093db014223c435284e90d8621a4402892f0f9e24cc29093db014223c4352891909d21b0c43987d101ae0354037806b207e0d0c4a3832d1e1241dc120834a8a4b14849ed80a111e21a9448c84e90d8621cc3e88869100a149449787cf126640fcacf89468a4b0354063850303c51486292900d1a0a14442908525201a1c4c2d595248a4301bc0508521002a008c30686131276086c49c8f530416198c7a549739df24152290c525201a34142908f1c8a4b246406b80d50c3214941a18f550c1a25cc19693de92e70284037897312753d5630c94509ea701bc0358efc8a4b341438986ad01aa3d4c29286770aea107a7a9c6192a4a3c7438986ad1a0a03542da841e9ea301b4037868724ee16248064f4ba0aa40cc77cc5f720b5248ea3385c92ab524762b48ef892334f5c307891d1e96248c30a8919093d3d3e1218ef092a301bc4a892ec9e9b148c18b4f4b8c324f5a79ec05b1e793d26035806d03093d1e36e8fbe8a3f1acc28f4ceb99d60b9a7a2c33903b13d0e1fa88529e833ec4204c4091f993cfe02680829e730c8c13f4f35812a3f723d0c7a10c553cae75190a29e4709747b64f2186460a1a2a0c08b01223d9a07ac541088e03d221cc6bf09c63edc34686950871229628b85690999126e2af836d28b10f6e9d783da887310e445243738952011c1b944998db61a5c24d849900653c7e219845e9e07072c2e244458e2e111277bc05504353bd631b91669ddf025c7814eb98b923abe10585e49d4f4d2c3614dcd8d3a3732751c4f109da2a8a74cc051072d3a5e24984e09d2b1c34694870e9d1f45cc6984e7d811e0a2c93a4e639ad64ebc6fc4e5fa3f2092272ec1d1088e475401793a29ca7394c611863b15c9394e31c863715713946ad68ae50c6a3252726c20b28fd39062ba91329c630cdc7774e2f830e4b7a3b3c767069138b639084289c43141c0b642718de209c270bc32723462d720aec4f902b9381e07c83e891e7005c92745a7904a1f2c1a488f30b4d37ce97282d49bd702844788549128d379674c81591f2d0d061a082a32815087e360830e81a3034481786bf245e087a222c70f088a38ea6efd3412391373e88f93049b9330fc3188c429b8b2e1c31f8b888533160c66d429585320a5483648ed868a50723c6c8ed1d191d5e3ab878c9b6b0d14a074db1879a19ba68cc6890d021a3c34a8d1891f318dc47c4445820211126d7c55b294118ae31a862a9b0b072c7034d778866569a0fbc02d03ed35ae21a9410909f10bc42742938b3e0a4a05bd225016d359e07291e69ac7059c7294d5f8a124c6a6abc15721210f2e0378e5c86070f2c1814d4f8d6e52926a2c08b23b1350e24592c49a7b024ca324d3b839a47c2699c6312bf114e62ac85389a5f1c6495b4877889621da0fbc01903ed349631a95849a4318e48a94d1f8ae24ff20bdc4e902f5345e2b28d169a2b1b6c9374d118b3e56623fac5570fe9342616694d29a07085c10d81ef25c133c602c91a690db097c4364ce980ae0d6420a8392953715148b242ab8556455a343c6871d711d660e186f90eb106060c08a9b07620eb41d48f208303060467483b707663caa674d10107723c7a0c0c1812205339ea1790da99cb04cc0968e4299b71c74a354c5f855a08e232fc55d06da13b494643f789da120c43d865f10320fdc29b4c13a5fe0a1a0bac5a50a6e113c1e98174981b141c1ae8cd6979706a4ace49958d62164474d93e7132a4ec25acc7b705c5147e28f958c96971aac8c64b378b2a385a4c7c5711e1d047e97a811e93130c8c40d49518c7a27224a0cec3293a4a921ccc323073124a611781fe91f3157ca4848d78d764f32222c445020522ee70181c9296d221635b847490c71c74a4c42eb8d3a0baa0c0c181221d16ee2dd836528ce21a44d8886690a305f404348238c6218e454b481f8bae0962140d2bd05011fb630a80028fc715bc26247a38b7e220a21bc05b1ded108621b84211ebd1e6607f81e28f23138c0878de68f171b6ca0147838c622aa23c0c6b30616145438c86d68ef3048c3098aa504160b643d688330eea2aa23b7c2ad04750d76245925f098a016c1c9802f06ba0d6426e84e303aa058c2bd815112a200d479d476b86ca53da3b3d19d05c51d6e35292ce8cb3))) (q (ReplayFast.packedGroup 6 0xaec2ba88330c7a1c2c34f88028587533c5f942bb87aa3d02140c559179a2fbc2418bed0c6644cc2ba8f2917d61a8c9c5422586da0f5468d95711e8108561b6855f294d06ae47c9240831f0cbc67d8bbc830b111467d414baafa2a8a0a0c56306c1035e2c893e681ab1ab43898191083d031e2c884e0818346ac2d640a186ee1f8a037c015015e0e6416382c90ae606d479a84652ca20f7c1b1802d080901b61a8836e80d7048c4744061824e4da2012c23d19690086112833105c50056010802525a60052011c56324f9005600a8023004a437c06b80d500d6018471f8ee1069a2614782406180c2009486f80d701aa090411f8215031e2612030c023004a437c06b80d500de375c81d8985069a41d2011c0c1004a437c06b80d5002a008c7f4898500c2085412082431fe1018606b802521be035400a80231fd22614037806d00d601847568eab047a3aa2030c0d7004a437c06a801500463fa44c281a7032e0a04060891900de01ac03080a11dca3bb475f8e811fe20b0c15d808d037215f43a3882b085e052c2db90388143035c01290df01aa00540118fe9130a031c0cb802100d6061411e8ec101420b6c16e92bb1dfd028608681b900d63c0405081411a3a1da476e9227031a14a4986418581ae009486f80d5002a008c7f489850042065c14081ab123201ac76d8ed31d7a0b0c15d808d0372043430c831505b61e9421d842f1dc616dc76f40238182009486f80d701aa01b40358f93030a38fc4c28023047a3a420c2c15b02b208fc7c8402380da01aca104015804606ac00a818504350a0601293fa8357009406a80c703c606ac012802121be463c18b4215818201bc10a8159209e08fc83a421580de01b47fa823f1ff106ae06395ed01ae0b2c060806d00d6008c6b481ab035a094c73f8f7102b210820d5c56d0042009486f881b062d030606080250c3254920c2c617018105ee0c38b5c829701bc0358ef308763bb2060c025062e0082012c0250a260302012c17b0502030401080250616246410a89bf20e6357c0a5818506462504471414b804a008418582150d7e01bc03680c102961a5418483251abe25ec24989970aae41cc14089bf1232437c0d587150c96107431b88e3226e257210ac17b0046005401282810436030448c80d700de01b4a3386a310e61f4410a86bf02961a5418483252a6a46dc46982b50646096413f421582f61a8c1a5417b850208540608021004a0c2c4dc89cd200a05ea1a6c06f00d6090c11e8ef0869700940608021061601ac2e4820b06963ae42f183650c6e0f44237901112b90d2e41b83458f6250e2140c615018105ee03686c9239e274c7638d5f0b1205ec4b8421f8c664b3a10ac60f018105ee276893481830284060820b1272181c012802106164f6c05080c1123201bc035893b0d4605ec1748215236e090c11e8ee8842b0084050802502f60ba418593db123224eca33886f107e1a8c06082071192080406b806b00460cac4a3871527c218f43318281278e09642e6827f0bf6068c11e823f269e0c64760417b804a028448c806f00da05ec19283090d720cac4a3417b8042009418593db0142246449d89cb28cd0306010802506164f6c05080c10c0e24e494a941b127d030605093db093e24ea012c0a11232035c06380150046030447880252bda08541658207057a087a012c0a1018223c40bd80251285087e037806d1fea35fc16e9030804b008436886cd0daa2464050806d004a005479b83231f6e4b2c27185750cee162489389472b2e080410594551271061686f82f5030906ae1a2806d0a26503c76341a1816a01f20c2c52308f206120c4c6370cbd061630a95fa81830304010417b843e00820bac6370b9230820a5c06d0a260682010c14b0a4206240108175117e22ac0bd85690a2e1ee47f18fb50a9a22a41b28fd1117105ee0c4802102ea22ac0a5850511d905d60ef817502f600840a5806f00da144c7a48123068a138c3438df311e905ee010852112f605d60a5851d02623d22010c18902960e94290891900da01ac010812303562edc1a2893500de01b445f817b069615d40ba86a10d4a1a8c461889d11720bfc815870925d905d62ad95550d8621a44338871100a204c88f8829030a230c81f88af09061f3c8a6836507fe05d4454434b8ab601b41a584e7248e227424084930d4a51c488d88af040221a439b884910b60d942ee88a08357048c28581aa830b01bc036888710ba0c940c241ab80de01b47a488bf259616242ba88c3241e0c94196818585fe2272010c521029606241a690df00da01ac83992cb004222fc0c281ab0352077c2e08db480434b2c2ba806d1f6e127426989350b12077c0378021002a04d44618fc71f52254445c85f713910d3627485130a1622fc25789348313052c036806b004200540a9834d093a06221a6c153029601b40358021002a0d340c4c1350312142c78e434d869a052c282943e869b052c290891900da01ac1a6897b13be14140c48525824626ea1a6c919069a054c0a580d701aa031c037806d03c6145c29282db068616e447f900a8b73035c06a852505b60d0c035891900de4cac0ac8f0905ba3b9a292c0d5018e054c036806b0296078c28b81890246246480689bb12090d360a9806f00da01ac0108015026a26040c486a109d21b0c9e7887311ea) (q (ReplayFast.packedGroup 6 0x24e40ef8b09080e01844fe4939a362525a248c333223e4a8c8d2857509220c72499c7d1117d24be2bb94189143152470b85750923061c4804405880a02bc248449f81aa2ff43548bef17a6120c2ab91310b962fe2203cb0909ea27f21a5c57306950a06140840715e90a06193832b162d035624f871501aa24fc28f82810ac626541ce4281893e228449c89330c1a0d341408e4d16d10a061a68281127655ac2aa892e927f035424f839d09163f0c186428195462f8c1408be492775094554493992662d9c8218aa4925f50945ed48bb841251e224fc8bb17de127c517871501aa1b6445089390c7218dc555892f178924e65f388ff113a04c443f855517ba12343f295b517f124d6669861a8b77172435185ba91ff1b6438a9190917722ec47f49338e2a035436c919091ff127c38a80d50db228a447f89e727e618dc510892f8646373247fce571451230e35b915c893f228424f80d511fe1b6438a919111862db4555889d05a61eb49758843064a23d49f08bf90c7a24661278fbc91871c5436c919111861b7486c48c38d6e2a24551855511862a8247fc15301aa228424f871516ce2f8447f855517b224bc58786b91187164487288c30e1d14c6298914a893f22840a9871501aa1b648c8849f123224cc47f8639155613ec5514933925e18e45448ffd155524be5b38ffd17dd246624f86d901aa1c548c88153123223fc3ad892e92331b6406a87152322246436f88490f6221a488d9463155524669608bee893f1b6406a8715232224641a6849f1549246606a8571123213a4ae0925e925f56ec555491981aa246436c871523221adc49995bb125d24ceadd8a88925f234c55149198e2a2d9c5878be10d72234a482c48b10dd1116222870a91ff2fbc9fa8be091f3093c8a5428582420a1401948f596da0c9c58a48f18b320382248c571252e131c2488700919314cc73144cd899a23241fa83f11f05232686884011f0913367c390e307f2434a25cc6b70b3212e2202c571252e131c2668491091e101446448eda17e4ed48e948e385a6080445f48d39092169a464cf3d072504fe91b813e9187061c19292de917f52ac1cc48bba32e035245cc323260d22be0e984e6915707cc85e48a9a286453a450cd7301a922761078aaa829715b40a54897a6ae3ae200ac0151ddd10e600a84388933005424c4445802a1112449c01519e1221e00a8e9481a300540684885802a33920f5c01503d521f600a8e4290df0054ade485d802a4952007c015001d040e00a8102827f005409f4835802a2c02408c01521c1200e00a923281a700540694467802a119a3f1c01523b91e9600a90a88f430054a5b4783802a382a39bc0151a511cc600a93128da300545bf46cd802a1cc2343c0152c95118e00a84628cef00548174673802a347a32fc015251d17ee00a93aa8bc7005497b45dd802a3c1a2dcc0152439161600a91468afb00548f5453d802a36ca070c01501c100ce00a80328a73005488c4537864a0d7a0c2c0150d5a162428681848a2f0db4510414b802a1c5caf240d58db2145c0a5856701aa55840cd8e9a81ab1b6435686990e2a124c2c88d39213a4f9c06a93d105fa4ec2291c41d1549145e0a584d30e2a124c35b85910322145a290c63929c5147631b86311785145e894841e895f12bca264475802a1ae423a44d3802a4d0c2c28884895f061c74d4331868e092c15a939a8313157c1b681890ce219cc41a889285bb23e491c41ab89ea06aa0c7c20b0b9251dc43e414b8296063c16e8bcd0c1a2f3c34c87150db244dc2108a9e85bb052c34c818f0e2a1b6489b84af09a60b7419884830e2a2a24551860d0e0e2a9c4f385170b5629d228bc5c9064e51dc8d044d397b22a942ab8207093e21fa257c50d08e61b6438a869919b6494c1ee4421a8724d5c7614331841e18e42ab887e8297052c5e68bd30842395c54f414b88420cc40a58bd905bb2a845eb863905b9052e21083310aae052c79595bb09573f545f0414b89560d342ab814b2afa2aaa0a5c5572b52052a255c55717de2a947d7849f8c6a2fb2210c18f07ef1c5436c91370cf200ec1cc939b03de0aa612c92bd05521c321a5c323015e11540da83d30a790cc60c7834b07ee0d341988bdd15420a4c5ed820f095621fa198c56b08e60cc41a680150aae120c9a38473112e0d948e088ba87ef2f645f785572ab20f7e0ef8a28869b18e43c1434b831e11cc38a86d9226e02bcb28803b287a403a198c4e91c750b76107958910fd08961128774831f063c5dd8bb9177e2f0c31885570c950a067618209057a08963d08836831f063c1128bc9179a2f441408b6107aa18dc2ac886110f246f4689884310220c6429c42818c1a2f3a112c18f0502089410a8bda844b0db431b855f044a533c3068bf285032f6424182811e5215d48998bec85032f64241855f17d62fb42e682811c8251a2140c3d50c664f2a0c7c281177200545dd8557177e24b45e2861b0c9e3ca4669832503ae2f0c31888792546063c352831b263a2c1c1258a9d066e353c191921d2bfa0382161d14505050a061408bd91792482c2af94a717b50a062ac82810c6e0b0c5e88bd307aa21ec40c94b5179e3ca42ba85370ce64b3a161c2c31e5215d431b8d1b1e5215d42ac8bf907ee57645f242c38e2a120c1b686370ab20b0c2e58d1b1f62) (ReplayFast.packedGroup 6 0x8fc11e8f130a7e42c21f1d08107c6089c335908f16d13afe1918ead8ae238ae30a8aa8982715a41758ebf182638aa74bc24121552f86169820117c1304e6ca899e97c30c8ca1346219ffa18823acc3cf133d14be35286c310d220bc3ba8fb1108a18c443387b300ee46e48a68e970a5d188635286c310d220bc8dc8ec10d820c543108759170a304c5bb863317c1304e24583230f7202bc91b8085133e46443348c1297c31b0418a86210d4a1b0c434882f23723b041918ead17c22e6a76ecfad1c5625aa310c6a50b9618c43104ec19d823b1ea758a929d83082c3ba4ebf85d61a344cf84cb1b1a4ef226fc4890b0634dc26f4ebd824e50da756c2eb0a0638aa603cc070aba310a755c635151718cc5454ea98d6e07dc244859102a2251a751d14d065e54aa74bc6312236219c35284a122991d6635286c310d246e49bc8a168e5f211403b8a8d0eb2093c9ba914b0aa60c841e98b008d1315b4344472ba6ca27c2297c04922aa172c35282d5040a3f24876835502161cac397852f16b923c62cd88f09d0318c47404e9581aa2f52748c6350c6629da740d12b0b964f9473fc20106ca115273cc55d0eb533962e69476827b039409e46898d6e339217cc68905f1111635b8444831313b40c4406f864601ba721c0ef1e3d21b6072886c822b12ec08a4d85820236120fbc02f03ed2fc606a8bf093731c5c4dc4541811a150208ec48f023939063728362809b006437286e30db6012c02687009c7f156c9b04e3b8ab648aa4b3c02f12cd30363588c0c8677155419d432f8ab60cba051c051014510ae15a842a8743056c1d044678a16119a4d3d33d134d1d7e0ad875e9c6b382c8514e17969e395c5414455917257a422a4e0ba3863a8c27b8abe9be737cc27a84f1141d37ce50884fd16c131866308fb129ba46026ebc8091f5d28ce1b583691465292e4a78fae900313c427e8a4a8943172c96884a11001322e645855b18b136d6627855b190136ce01a826f09cd35fe596855b168514c656b855b15810c869b2824f064214c45c04b299652156cae34d69ab1630fa1a5c36506953576598944d14f12cae3fd8a05290e2caa69cc56913f534a662c8b8d26ca2b2268fc6eb04fd273e13c89ce99cb142c22247598eb22e323fdcce509da13ec50041218d221a4c342812103aa074c387474f8e9e1fea68ec715276a1e0c1af4d1ba952300c2ac8c349a232e6c2ad8b8499e312242c8841e99cb281427a8b2a928712ac4a18c18990f315427a8a6a984f31542768c86932b2d142768b2e90d721ac4ca4c218ae2465c4fdc6bb0a0a122c3c895b082d305a44fd4ba397462c742af8b2a97d32d1c2ad8b30974715742ad8b1893cb2e8c2ad8b8c8eb32fa4546443f887e1d620b4ca1b02d227925f6cbed14fe18c45414bed8c6a18e45a74be982d22e225f2c82329022e9a5f1d345158218d46254bc197c615745e04bc39ae6000a554cfb300052a565d6863515292a765e18a9d0c662aa25e1c6350c762f0a5ecc55917b12f862ae92c0979f0c8c17540f781ee0a0a482c69d12092f362b7952297932bfc5a18b531f3e281a5dbcab50aba2b5a5bfc4fd09e2290a5b7cd5d06112d9668894b90aae2b2a553d327154d2c262b8854c960f0cdc32b95a29603164473c4115822a58e2553c235054209fa4efc1d70b39051e0a382fe92571afc49549d38cee3cea4e6c50902d9272e3608002937f11dc23280e093731ae419c858d0e1d26ae31983d528c1265e31b8631184d265652c84ed148526061ba868692f71584379497188f2524a4aec031003a08624a8c8270549251e24584e69287157c61f448989261222264c48b0991235e28288d68993141426449418d3a1a5c37184c6927f1a7436d848d0d2d24ee66580b688d311a423e80e087130e2461242f98d2a0be4273486f99c636e228ec86f0a3a2fb249cc5710d222214263492f84fe3bdc14148a18076481a44ed3bd133d21be28e8633177d1e362b88e34827f04c409f4439829a10e2222c58908891cee2c19472888b1c5c22245f9825a00ca255c55d0ab6300a24fc47307325944382805d2a35124624a886e82f702ac1c9406180c212445f380d517fa2db458a8bef02f62f4c25588a117b905ee2ad849f02f512ae2bb854882f70ccc354892f10f24a1c5ee92a30aea159c0bd92228923018438e80d517fa2db419e8b1517de0ccc24f84911a2617e45e981df0622386c8c884aa8bf3129c4dd449180c203545fe8bef162a0ccc19e849f0922077c18885032191127e3188bf88923018406a8bfd16da0cf458a833317de127c5ee86db092238644b584ab913a4baa248c1df06210f7e2818fe28503160c74b40618f1a01841ef828109562d948cb8a0f09f617e44d588670aee12445b144aba92e13a42b8852524bd0a063c680d5050201841ef86a509164a2428181232a7a0b542ba873b0f4d0f7e06a8b6f07be2fa47fe84fb29f90f7e94481231be501863c6893900c251245e68b670956525a030c0d5067a0a043c689390d4a0f7c49d8b6100c2077c507493b83be0c4470c8e1b12d6525caf886030c910f7e3528bcd00c20f7a49cc0d517aa2dbc49c95431ff924e6352806103be28c2030c4f500c11e3606a8b1715ea24e43c68b0d1f3e465c4fe478d962e24e457a848b2512140c091953d0aea1e3249cc6a115ea)))) (q (q (ReplayFast.packedGroup 6 0x465c10f86c510d201dc25384ab098a4d9455944aba6ca2afa253c6a50d8a21a403b84ed094e4d9455743118042465c0098153062212ac2f084f1098a18545de45e18d4a1b1496e86c1180218cc7bd810b186512ae01081530026465c18884f709da129c30a8bb8894f18cc73c43118d4a1b1443491b90956511c3ad831105aa129c61f44ab89da52ec3ad83110955087e0098021232e1a94362821f10d213b4b3085e080273ff40094645864a4792310c22718cd004e010919700263aac35286c3043e178443440138042465c19180130d4a1b043618869043e18542f086331552159c3038b7328462de22f0c849065e157c5ba421f97062dc4319855d259d08164b285b926d60382085c3231dc9004e2c786a50026344410f8b7680271a943618869105e1dd42e586310bc20124422915510ce1ecc8a694cb0a521e5c1028fc921da128408580128b1f465c01042e58c620b94968454d9ad2562c2ab8c5c8a571bc47eb44dfa67a253a262c6330abe1d6a252c55f1565101e076807c85cb129496741699b561d72039c0af1c7d01ae246858f12010086010807300d6282427e84f509f62c4c5988b470f7215a41ef8d39164615341b28b5528622d3a035c07300421a940b48a1b0d8a21cc3e8806b148e13b452e82e5272e29ba172ce03064a388a0b4c02109f613d427e807300d62e245e8897918861a2462c832d1c4501ce010807302d20b942038a07140213c44fe87fb113e1a2450684c51fb2280427889fd0ff61b0431a863313c61cac4ff44c58aae157c50189ff058211b40cc923a880f05a4039802105ca280427889fd0ff6227c3448d3314190b960398169004213a4172816d13fe18cc274816d13fe122c2b8925f0a9a048c4fe916909ee156450284df14050b960398169004213a4503848b0ae2497c31084c482d3008427d84f509fa01cc360816905ca1fec20386450a5618d43198a7916321cae23c8ef68a5723dc3448b351fb214ac3058b2e8a57473c433911f10d2211431f945f292a448c1e9852b1cca50a2322c07300421fec47b8689166a2cb43188fd9252a2cb2172c02109d201cc27e84fb0ae20b94322854d24be35cc58b812323ad19162a68b0c85cb0084274857100e613f427d82e524be048c1ef83651ae64ee48eb8b528c43048c1b293b885cb2d0c586863113f63c3caed8b4482d323bc57a8af915fa1a24610898f2a420d941c192d115fd01ce172806b00e61a9401081690d8a21a44338077223e188432293652be2226c34489f926a618fc30589f28c8b0084039806b05ca05a431086a50d8a21a403b882f0c8a228c31a875b094a3ec439548a3abe2226c4f886891a6627e2322c02100d60b941888a428c431a94362886900ee1b049b2838082d30b9403580211be60f8c4518689143e01cc8e7886900ee05a2172c2e5004213d403580730d4a2a34243d6630d890f8e50884ed14290c4635286c510d246e416a926310ce1ecc876831086ab1a9436288730fa221a403b91b917c10c4602286c510d221142e5915525a2081442d810b06aa121c6b6407380e60b961938e2280e71b04188802105ca228c1f18a111be613b450a8689067a01cc70c8e1b12d50f8e36083110d4a0f8c34e88ff12d60cf40398e1a87c715c450a84f7141e15344c794ad142d0b96352802109ea13ec0358df3121e2e0c3448b8d11d21b141998157265d01ae01085710d4a13a4035925e84471a6c4b5402187c60084581822317922a0a111c3e300422824364886923721b04a1c8ebd169e3afc598402187c61a9436188692372188401094eb13e900861f186211436096c35286c310ce1ecc4348077064e2d744d4911700420b948cf82230c8918867fe862094ff0c9c5e14a77867a386a310c6a50d8621a48dc83e30c4229cea758a968eb30de468b462187c61a94361886923721b043108ba71d7e4de45c446218d4a401436145ad849642d21f1c3e30b5a1884aae89e28c430f8c2d686c1062a0c8c7718a070eb23afc7778faf0c6627fc2b98c128b5b16b41f18a7f14e61b2443491b90c4218d43198a77165615cc1c38607235e09ec5404bc9a8ea1b22310ca730c422cae36488730fa24a9475e8a788c4329fc3108faf0d9221a48dc886705a6081c3038a8114fa1a8c2e6855d13620e1c53b4a73aaba29ca53fcb2b0d9221a4439882f0fa24a4c3ba92a514fd2cae7718afe8b5b2f24364887110520f8c36083150eb23afc7778ef30c662cac2d6844f1dee556458c4ef7864615cc9bd8aa89de71b041f18bc9062a1d6475f8faf1ddf0c8c2a98ba318272aa4237937a97930f8c5e48ee31d7a2cb25e4c6c1062a0f8c19188ff18263b8c5e44ee58ace38aa771c5cb0c62082cadc4bc38d4a0b4c8db823d2a7d18863608bc287c71b0431083e30c2a000c6a78cfb1c06195c996857c978718545e14edd99de43ac33747598ada1a6c1918edd12d61d645544ec1826604b440143e39ffa0f8a29bc2b50cc614dc1a343e38d4a1b0c43491b9283e188436083150c0e0f8c30a80030a4e416476090811d5308e487582ad06bd0f8e1f186210d8218540018ea90dfe496c099812d12a6200a754ceab1f5e3aa4a6543e39ffa1b043108ebf062a3b8c772852705f6181c75d85ef07c53b9630a86209dc70c8c34d861500061b6438a83f71dbf224492983629d83) (q (ReplayFast.packedGroup 6 0xb2c2b6895b14190b2e0098a0d0d82077c35c858b160e15b436c87171d3a26e41888017018a02049e482cb062e3bf2539c2b51d6920f641e8a8b152d29be2c893b293df354c4f78eda94971a4476087e4948f34ec5b7492b891624ac512c38d06f60892511c571003204cc3804a1fa67a292a494c2cd1251095e8f4825694232ffc8e94a0d8d821fb2504c5710be23b047eb40fb81f60a1a503d0c3218e0ebc78446f18de20a1a500c1d101c127fe35f869709c60bc401a489f8e3a227a400c80117aa13d451848038bd63cea3f4c7e920a107d60fa8fae89332b6c3188ad683ff200c0ff849893fb200c24c41f5a96a07d24fdc029005617624fccce30c360f1c71649ef9aa63bb411e8f008b831b642e049e3984631ac1ea8c948f3b09a43ce953493a715742ad8aae939f093c4e6d31d270a47124d4c055139d2656a21909a92f71b640fe82a892f30824a0b417586da05d2231c46322b525964038c9891d30ab468e476f91d232523aac4490e1508ee26a841e825308ec3b781288e1f1d548fa870c8b2f072438741918b2e0642287c5890a1d256e23c91f28a1f143c94f494f986e155c2af8c109243143c22248f7a886426228bca230a2e28a2477d14309aa2402474c24f15c9223635486fd16b22232290c521177e18ec55248e391c623a462648cb92b63cbc46548e986ce0dac61148e386d20dac60448a38c7227ba44fc6db12f5226e7e694d90c4d1fee04c8093099a24b23cbcc3f06ce30623adc36906d6300223ac6e30db600d496b84748e5f1aec43e8604892328945188577144d095e12b849100651caeaf88ac709e627da37fc02f07291b0e2b88573071d1a262e985f086ab0d5434445e18bc23b9a352c05d0725109e2b7842682b342040ac8ffa8d1343747d28f128bc341ec1d7907e8b5b16b4a158ee10482413a2d6d0751e9e40ea2c7cee120ce0ebc8324583871e06022a7c5ef030114be82a83af20ad08762f7821c892740cc7b9826120d911d62149266881310243ba4009807200dc00443e389d20edc1d890070486417a1eecca916760e9c637432f99ce0cbc78c8f1086ab0d5478883ad1e190d561d88dec865f50541d38f0a8653037c94c43218f120922140c6bf0a1e052414043118b1211d216ec6db0ace2642112c80313a5083623983dd19b501ae246806b06b2153a02fce6910fa2042010c3e309f613d45c140138622004c02f8b4700421b048cb8b3117d213b41068b2305ba089400183f72aba2a0a16ec61500be004c1068b23168e00848cb8be9044b004c02f8021232e2cc470b944b07ee048ca7394ef00dd0836009805f168e00848cb8b3109da1b040c48b4f041a2c4c00183670e2a181c5aa91bf10d220143e784a71679083601091970026017c5a38b31031218545a741438b06124c9784129855e1c3202fc02103be0c8400980210d8204a48cb861500bd04a6364886923720b4c0a1801305ba0c84112802106522ca429486c910d201dc8dc81530252156c1038a7c825329e457c8d5d041a0b54127831b021204a2194c6c11ddd0896364886923720084098941f0dfd05a610482bd044904a6094832902d10c860a186dd002600848cb93f31afd050e197858f05ba004c3608143064229f431a8faf259e017c351860b1329050e2c7832f00261b041aa81431f5e4b3c02f84ed0c16551a0a1c2dd00261b0431a8a790286185437580030c0e129c540942314f50d56191832f05ba1b040a1432f8b1e004c1aa832f098b18c4325435585ba004c364886910e646e442487d10c622fb44718afe85bb004c01084c505ba004c2c7852f06aa18cc00992cf0d46181c4ca452f80260b742c786c11f5e18cc7488b190646185455486070ace2c84a118b1a85bb004c01082dd098b465c5d144abaa2253c21aacb1909da2c72197d48316590b7600982dd0d82163c42f92dd0d8a3ebc351805f0c1e265216ec6310c662c7a009c01305ba1a9436288692372219c3d98a7f14e50b96603855f0ab6306a063c4930d6e031a16ec3550042077c0098021232e2e2449086a5173e13b4361886900ee0b745bd80af07ee38ec5da8483172a12249ec85b90b5a4e6a16ec6a500261b04010919717122e7c27686c310d2201419182dd174e18545b58aa906ce159c3e78b9480e747243e781230695004e262802100260b944e686a500e61b1443480770d82077c0a186150dd6000c253832f259e18d47058ffc865f4d945b243218d820e62172c02103be465c03984c505ca18c431a8be315ae13b47fe42e5804201cc26281df0d4a1b1443480770eb60c8419782e526ca2b5a172c6a505ca14ba190c02103be465c03984c50d4a1b14434884500ee12aca6385551a521c542538abd064230d2262c01300e61a9436288730fa221a48dc88e28943172c9688e7f0ee901ce01080130942273403986c10c2a077c0a180032a621bac30384a70d4a13147518635152a508c54744c5951a2e0c5c086350aaa1d6a253c6b719e112860398be50d4a00848cb81df0d8a4b3c43488671a22128439740738d8201cc00983998646050e2b98e2a80e7004c01086a5232e077c1cc86c510d2050c5cd8b91170a120c0394143908a20bc3608e811f62050ca98439986464d7c352848927b216e4a7783988027004c188c1df0041087e3198b7680270c4400986a50042) (ReplayFast.packedGroup 6 0x1b6401780310dca01843068237133a21d45878b13162e2c44318863f0d4e32cc331931f15ee475411e87a9127a102429a8b0a90eb007423a8031046e26741138beb284a2fca23ac6d91e4e020c06680fd23c611d2372c6e50dc6184c55448718e3639aa430cda105a920e619695809053122c28386b10f225732408c22719d653aa3b1c22729d60af4a2046f78ab6049c27781650b4d06162b681848d9b18d441c46bd857a081c315c62b0ec653aa004c3af0011163e2c7906307720eb476d468d9da641241d8904e8d0f184c3f644bb8d8a473c25d465197fa0cac5b644bb8d462fda247c213042200ca232c30d0d660c5a004c00900f90f863668150878f18541e385f1228239d433743c7997e330c3374301a3ca1644ab4422f80d2024421a92748433082c1038a9283a70f1c59941838d5a1c4c26a81d327cd04fe1038ac08147004c35e9197014504c602e805706c5028e09880a30d820c5c09f83230d3a25ac44f868d133e288c4a58084827f028c098821903060d9447f813f045e1b6c09880130d820c5c19185710d3a176c379848b1a121d44334892f0602367434992ec845f1b24434882f1f6221c44149295125218dc1628c1b2b9630ba0c1c0a3030508662b895b28263176c09f8ab727e5028e0d4822f09761a7400981310d82176c09f83170432342405184c10ae2183c6b083550a3a4fca051c131026648b404280c5014508be8dd92448433183c44e413f8d3a04fc36d848d267a48dc009821910220f84ae24219827e4cf4009848d246e21f4442819383262c8209fc13f0d22171c10c8939110a3a4c1b284e90dee3aba10cd3470e9a0c8c4d5413f8bb617cc245813f043208bcae28465012e4cc445c89aa88cb48dc34e8811002508be245813f10ea4ffc8dd87e4843311bc91b8477010611941f786610cd632cc57b821910ea47f49d0929d18de2cec3ed834f087a010c89783a2843300d449d80af042e400a09fc48b246e15c42ed8bb5002608bc343848f027e183cb2887350432332c801448f8ae22ed424592370bb6004c117868709d21a744088861023904fe91b85f30dc204fc1188d9d0c1e18043379197010a268c654899f1966023c177879f091e1c148c1448f98de01a4137807f195e1f6c074843e827f176c1178571176a181430792c70ca2198c9d0939b005e04744ae813f277a082c410422f8d3a00c4684822f091e4e845dcc6510c09123e01a965123ea085c2474bb58126026421249aba9624fca430c123286d115631894a7283621841b2820110861152490c5591355225e2b689208cbb225ca1c42d7867a00d211dc20f0b96061c32e944d05ae1efa0e9c1d30475116e1d3845a974748fc910843b2a1a23f25d0c1c903964f9a3cec2bd0f392dee6f2815b02ae3ac2595cb2b03691bfe00c86fe96f34f741f24b7199c603ec0434b6f819637525aecc5f21d63c923bfc0e525561dfa5acd48513ed2cf683d843b21052cde07c922c91674c8c14140ad815a59bc79240d1829a22cc06882348ba7174c10885f0966b15dc8cd91c8965707143cc48b38d7e22ca594cbd30abe2f12591c6990db21c4c89b4b21859e442258ec50309164e9258cc5eb14950e2e4df842886f30de41c586769607315c2ad8c8885671c14b28836507a60aca57ac32321a92546359869912a20bfa459c2cf1165209e0a781cb104e49b2559d3dd07d51e9628287a5070b04cc1c287e4952b32342ad8c5a951732142ae8c28950f13cc9fb41758abe05d24e9cb8b0ab62e82252c9d3094a2afa541cadf0ab62b224dbd52d136d2a065c4855b173d29fea82806c94fb03f42144a29867226fa511c0ab14450c068148d9d0601287e1b5836916e1283600b802b072a2c9a0a3c339028d26062af8b828f4b26043d249cb80a20e524dbcb810aaa2e0a238c47123811a1e050868692f312342cac5951bb9256e9f791d28eab07ac3aa491d8d0641c2452c6c11cae0e023fdc7fb1cb111b6018908a801f35d48e6800e884718e44bc437d88da0df448e8d8d114a305c0d3842289670db425949438be6186a494d2cf0ce24cca489c3690bd123de51b8a4306ce28a228bca330a2d16962ed85a49147176c47b406b8ac601aa2ebd21912250b7638e82dc891f175c49440a1891e0282142c11d050910161918404887f0a7421f483d8d6e40da051c3750145200e2458eca8ff70eac72547978d3a54623adc3d519491a569ab94348b4b0db41b48e948ac34a544a1452b8eb61e5a1f9ca87114626da16ec4790ac23b3a165c32305b9046e19787fa8227181c30a89cb0db21a6c38a81130646464476f411385961b040898ead023617c42958a4b0246137c46591688237004c4e5811305961b642d2811b09d20fcc495411b871a0dec4e582cb0026046c33b86d9100516968cb81128237232c50f41138596272c0098b070d82224434a8a410a4e20f408985f1046a0c5c348811b274a15d438485a482271b045208365022520f636082cb0d2a149c75089ca8d2b224416589cb00262c1c4ad86950be208d43498691029255347db926d0e1213a42ba85a590121c543648dd710e221ccaa5883d10521f442d2853723651a564ad82cb1396004c34d836502262c1c35c86d909d23fb46a78695141a38ca089c6c90226375a506c0170e61256e4e580130d722cdc932909c8597))) (q (ReplayFast.packedGroup 6 0x33406480cb018a36fc6e085b50bc603cc77e80e320f20f0c14285ef20fa03542ce85291cc5038e080907f01c6116c3fe9271109d0a161ac83c30b6a01742f7949b086e035425b8393135a1354af5828481e70fbc07f80f31ee6040483f847187ea41f420090ff20f111562f78efc81ff41ec06480cb019a420c2c28f7308e241f422a80fe8a9b0f0c352451b84b6099c12f903320da017473740ff8192032c06685851ee603fc837844d0192032c066810120fe16147b980f91dce10c413680e325f6214a238c10120fe03fc83780c9019603342c28f7301f23b9c13684711d0a3d0a238c0cb089b096c133825f089a40ca22ac10120fe03341f784012a0641e2226d15720d90aae0798f7284db040407c85e084d30aac83641938cc242120b4c7130d5a51a46e8870c825f04bc0c9821302d2064c5408d251a21084e193841c82d304bc16d801304d904be0b4812f03261af45f441698eb604be109812f0fda05a40c98c8b160609a48e7855b10e641745c442698326322c581844d173d05a60c9826913ca05a46da4269832609a422a86a1239e44b4439905d1a21115619589d284d3064c22a824f04d111560c986a1239e44b4439851b1a2109a60c986dd13a611c4104879c825f183430c86130c16064c0978d1129d61eb469288331d861152097c6dd025e36d472685e918aa0dac5fb412f825e064a109c21304d209b6309819313a61af4581426984d209b2172c20f28fd09a636e860b28fe09a2136c19304d209b4692845484db064c692860d160509a60c98d110d7a1532109c21307de064c1038269136e0b4c3d888730d9229bc0104269840e1b7415e947528ce53ac3d691ed0ea6333c124826904da3acc01b877e8427064c10986bd05c9182e0c9825b0416351c2ad813e8b2b1a6c89a45618f1e3b0a2a6cc7d0ab6312a298c24f1b4d1156641855b18a1064e3a881930a62115443445319012318c8e786c9183e12962748ea089374efc0da4455a372318c1698201022615820c9c7510936064c22a89d289371d440c9929507323444238849b073215341918553063a36d425284e90cb221aa252c6c924961714439449b873234441bf8d7e88e331342ad8c7e88ab0c8c2a9831d07ee2a521bfc3270661064e2528751125224cc298889d16ca154c0c9837f0c1611c4593849b08aa004c13d8481032216540ffcb0701c1064e3a8889d002624a435c85530ea22d94252889d126614c471a924b0402181c24d943702461a6c36d8715160e1c3c22a827b09022aec0c882a5137e1d647ed8677032607fa499d295113924a63a8889d1d8a466454149238c16000a44ecac70ab62b723adcaf90ab62bf2109d38113022dd2108c211042627f23a8c6990e321d443ad855313121b6436d9489136e0cac19888088eb71e2c5b247518dba0c8c306861309363934298449b95b2156c561445595b6156c56243078cee0c1a205c01317660c9c5ad43998c260e621e3d2a923a9098e2e5845484470f1c205859f175e0f1c1118b57064e0cc45458c29093612b2111c3c704c6327c1fb82228b8b080449944b386464db2111cc9b185218cc1e3832304c6327c5d78223160e2a2c43f8201095a0c94ad186551e8a0812256c6df0f8a21fc100913906360ad41258f38866312b409182d50f4e46e495187cb06620c6a256c573015e0c8c71781b4878f2bac5d786bd1935098e13182d323720f1a131cbaf0656098c18d8077078f1f2c1e3440b84463212131c20104c60ad4125825d1e722baa131cbaf06560d1c3e88baf06560d1c6c887cb040246e403b82d50636048c125840b0dbe098c57588b91852126e3198c9a8817092c100840b11722bac1278c9a881730a4545855f11390f1eacf8bae863b0cac057959f0f9646e403b82d5261e0c72111c223064a2ebc1958e03193d088e38e822309360f1c337847908e630a4205856d1d3a186a24dc2232396126c38e856d12d63a7464881df0076314ca2b82d50f4e4a8c18d824b1e724e6c1008c291d1218dc256449b84461a7424d91cb12d5126e111871d078e19bc23c847318522f3c205c6db244a47f464d8c711e4e1d6a111c3230ada38ac2b6832304461c7433181df08161d443c5966b0f3e27e4a9b440b862e3862111c71d078e19bc227847908e62fd46148223192218dc1b485e904020c8c143809b0936102c629855925e631c2111c2230e3a0f1c33784790005088e36c871d078e19bc23c82230c350f1e38e8baf007612cc64f832b12460374235834112d611ac38e868b0dc61e7c01a8e1b078e111c30d8f4d0b89248e4e881db0b7112ce01d86d912d512b62af87ad0f5e20cc40585e70cea12cc17084ac913b4a246294851824e3d1c9dd477781f2214224bd3e71a0a125c17884e4892f341435684968b07160c06a449789ba139424b877690fb184c06a48758c260e3a3e9c54521751b963e9809e896f12dc1ca45358d46248a21fc20b04650f76ad58a708467081c57240b7803a00c423a8535046602dc01a8ccb20524e54372846c816f267403386db0db2007401780310da231bc1ee822d0fb619ac330808b15ee02dc659929d0f3e17dc21f913f195d08ce36d86d90dc2367411b925919be08cc4d185f30f3e00d457b943d01b60abc0479537253a32cc3378c6f08e601a42ce843f195d14d600e84750db6) (q (ReplayFast.packedGroup 6 0x2e8c0c6924d2105056e04e815991123b9a04ec041034e056a003c179013a05dc003907901920544773907b02b21cf49108dbd167a072c0f14159808205620bcc09d01920544003939082b737fc7b9415182f23c520a2c0c907de0fe422b8b6f10ba41f2088c931128a13b449b409d807a4cdc8409531000e41e404e8ee7076e044406a85252a850446091803d000e4cdc04e907921023b9c1db8111028a38d431a8b5f17f1051600390792102027477383b7266e096c1918ee700822aa43de81af1ee504460979168800f001c088803d22a21454b1c41418c3619ac22a4007a0f6010484081411dce0ec40a2815120fe10bc076800725ea056a003c3ef20f600f40208df9073641f4003917500fa37d47b941518082106c2068f73022a41f20a2d07b007a01041c8835920fa04540a8414180b603240414111a0f600f4020810f022245dc7fd90171a6245c40a09081060e1d0c02083b11f36359c83f841b1ee5050601e86ff22a236fc6e086b10bd658a204ec0c91e7d00f683d8141007a420404e907f093a01046df83ad09160aac08781450b46420c00281a702be1db426d8ee71ee6229c0368037022a41e4216907d04d20a12155c09d20fe05047fd82ab060f001477342ab80823e6c14ad1711a6205860cb9016828b00f4840809d20fe0eb40a0849d0082289c27f8161101e3e6c7734141874a00f4840809d20fe127402080c91b7e122c3dc907b20d204cc096898f112a0dd47738f9b22e2203c27f85a32106069c0e581971ee6405c08a8d3120fa3fec04c83eb02820f82036c84f0086100453f403d8a0a027483f81450a12027483f84c120f20a5424e804101923c54773803d29921cfc3eb806d20f50a561d3907a828b130483c812307fa0ffc8b4409d8082032404e8145052a0aac23f967121063bec4018303272214246a784908557051414a907d074a41e41a9849d1e1e06cc7b9804307f20dbc3ea92211bf241ea14ac09d0192110423f82950a0a420214ac09d0882051427488d907ca00c400e8672828b0efc04e80c920f6130484084c300b601046df8dc108ae2dbc42e907d1ac24c447b9811501063b9a04ec09d1b8205120adc74502b3359c0a8c1a71ee505160d48dcc822b0ec407fc357086a504c6b3409d8ade1bac07f40418192054c0a88ee7013a05640e381e31b82010483f809d02a23b9c840815b1f5206a46df85bc813b04547b981511dce00dc07280630116010483f81530cc219ac842906f0522055404e8747254236140db81452105055612d825f04ce41b48b6903282a3010483f83cd055504560d681af008241fc07fcdbf1b823582020c04102a603240d38fa901fe3b9c0aa8ffb038e078c02081a71f5203fc773815b210206b40d78dbf1b82354207fc6650083010483c815101fe071480b81cb210603747b9844f20f6178408a907d06b24c2a0a8c04120f2054c0648894822b0fd446440ff81fe010483c8153019204540ac88951dcd04560209079022a03fc7fd81531b7e37046ca8ee702aa3ea4730879881ff3dcc0e38153052a34dc7d4803f022a05440138433003203a422780c920f601a407f907d29fe0e9404085e081ff071c0a98d371f5200fc8a1901702a200b4064830720ee06ec18c906d053e03fa183c1c702a2009c15185dd11ba0ca435b87170ea90a567b9804120f2045422d8fa9007e03a4045844f02a603246df88951dce018c0ad908109a2135483d85e121062cf4a7f907d01320d6423885d720ee0c1c0e1829500ba20ac24992ae88e33dcc7d4803f0d7e071c0a980c91b7e370414f85fb03fa112423888dd19f64842238d077038603fa22dc115008241e47b98153019236fc44a843704d2026483e8ee701d2113c959874b24e241ec2f08df8886f3b9c01b844f06b241f483d85e129fd09a602d85d7060d045602090791ee6054c06488951dce00dc13490810772056c7d48115085b259c83e94ff20f504560648153008241e444a8ee704d242040ad8fa902b21db435f810f07723dcc01b907b29fe41f408a8285813236fc6e0843684d303240a9804120f2225422785e10192054c0209079112a3bf4020907904d241f41ac805d078617bc10b83931f764e6a134cf730192054c0209079112a3b9c01b83f5085a025a071c10f1bd5025e07492fb013d01060a980c900820e941da80871dcd01067b981531b7e010407185d7012d038e219840101d24bec6cc4097a0ee025404b9017063241b2020c2851dce41bc7b980e308021d2c3fe8853008235dc12d825f206609a484240e3a4e2038a142c2851ee50aae0a982aa850b054c0648087079e0a148404433886610c48428737210511662008624889b338c7b942ab8192021a07fc08b04a64af412d9085013a0a7493f40c9819203fa136c40108b23662079d22101c7213c83d40c981e641e4080907f20f6033406480cb0b0a3dcc20080e283e310bc83d40f3819a032c06280f90bc603cc77e81f122fd03ce15580f32102040483f845b20f209b4142c8b120f509b614280c5019a03fc06585e320de03e4773826d089a1fba22dc285018a033407f80cb0bc641bc07c8ee704da116c28d87ee88b7031406680ff0196178c07c8ee701e642046df8dc102b2056c7d4810f09b61364685843791263bf2142c0ff020241fc1f7847081e703e483d80ff04da) (ReplayFast.packedGroup 6 0x3b9c023d391008e36f4025c7e125ea45c43a281a11dd5010e0038fa9020e003c83e84350082012c0cc915f202e42040dc83a91ada04d43ae403d9ff6000483f83ef20f6032401e8f7300863b9c65d83c109ca014e2db96708087003c83e804100860454840404381ca001c7d48107001e41f421a8091008203241de85bf2ce2420c0e0801123fd00f67fd800120fe36fc6e08d6480030fbc0038fa9020e003c83e907b06ae01a4048804101920fd41f88f7320f24c840cc9017037200f407680ef1dce41bc65d827304f242048369033000207a46bd403d8372001c7d4810720f6003c83e803d0ed24944913822f031a0a24299908303961614225908505220a5c837827320d900f60dc80071f52010477540118cd6198402d400f802200f47b9800f088210441e487a2801f41fc007907900220104029873d29923b9c0bf804280a7003c07990788087113401ec011007a010c004403d9dce001c7d4800f20f2011c0088041001216fc9c8803d07920512021c17f1c89003e008800f02063dca008c06d2106420483d80071f52014c80b810900223dcc0208043001e41e203ac66d20dd01b600380111ee601b420a90791f52014c80b810907de01048408d6d0eca1f64486907a80db01b483c80f5088e001c7d48053202e04240088f73210201046df8dc11ada1d7403a81af24ce07dc1b08529031a02d40dc81bb0ebe3fec83b8ee705fa1d22036c011001e3dca029c1050023420404c80071f5201040368ee701ca41ec1d88d670022405c1d0809d0012014c83c401180da3b9c020908120f60ec46b38743101e1cfc3eb873d24420f4c0089083000e3ea42a28009227641e4254835127d60e7c2808373087a14d2036c00700da41e4058800880db41ec84080e3027a3fec0038fa9008212a41a883a900fa01b404d800927d610f40c9413da102001c7d480410192059c040805120f249a4a7a40e3879a002204dc4a9007e1f743f087d7101e0dbc27f855d080616a203ecd5722e6421a008cee701ca420483e80071f523b9c01c80410022118483f4011a102001c7d48ee70072010406484410022026c23f83a500fa1cf491083bf210241e4843907a8137001c7d4803900820fbc208840d1ee641e41db803c80233b9c008859f2102001c7d48039008241e41db84a914d1004600880978cd63bf2008c3bf000e032402e85ef08d611cc008838f11e635d429c87a3098d004620c847f0ad20e3a004d07f01d2001c7d4803f008204f4840800920f20ecc2548d9908b21d2c0088760801304f4840907f01d2001c7d4803f0136010483d83ad085e025c1f783f520fa02641ac80e308261f4c07a9243202e131c29481511dce0274004415186b20144a298e9881c741fc83d842f21020eb402080c92106168c6f8845f1dce1fe45d180e31ff504f683f80071f5200fc09e907b02a232ec83c4151885e10041d38096827b41fc0038fa9007e01047738dff20f2178401e83f5020641f2007c00f000e3a7c003815500ae10541ac8615072d003e064841526420c8c1e19175001e141c25e8aa882070f0c081907f088210343d1410382063b9c0a885091b29040e074813d20f610bc0038fa9007e0d640208f9b00fa1dec39e873f0e8a488494587ff073600440ac8ffb09aa420c0819017037a4f8c04f852907de53a2081c35920f604f40748041000e3ea401f807d0e8a1ffc217873d24420e6c00881591ff6073426a908309a201a40458099019205ac8a1815b089203840818289023241da0add07b085e01040038fa9007e03a403e873d00d2022c842815b20ee0a7408c415b8082001c7d4803f01d201f43a287ff0e8236fc6e085d705fa41bc2f58e431f3203542bc8a3082b301047cd9171085e34c447e901721064dfc3e941559d3e45d20a8d1751ee603a41ac907b085e032402880811976059c02080c91ff613940f582891efe2a6c80b413d889e41ec1d685e119764202082c1991ee502760038fa902121cf439f80752516063406481bd0376420c83b84470cbe177404e40e382ce2252058c35900a20f0445e40538a5244ea021d087240235b2003cdc11b7e001c0218f730192014c05880431ee6001c0d88dbf1b820bd2058c96b01610276836886d20dd010e4448ee7006e010c83c80070082065c160809d20fe10dc2f0803d07de0fd41f5907c813b01042df913b210241f408a907a80b74214148906e8087010c07281588087001c2cf80c90086420402d830302a241fc83d83a5085e09b202dc0411dce37fc2df907e8087032402d8ffb013a13a4021800700820edc01e8dff027a0fbc83f907d088216dc3b686bf274e137204ec13b1dcd016e003809d0fc2016c83d409d80820a5202dcfab210e41fc2db9082807b359c0728df4800f00f400383a50082016c7b983cd0cd63b9c83781550f79016e01e8dbf1b8235e201ec09d20f241fc01e805b1ff607c4071405b80b6043c08240e3a0f6038c0dc816081c7038c840907f000e0e940208001026a1cf444484071dcd04d6910923f07360044956410582be04d204ec16120fe02747fd8041020a41ea04ec0c90276027477340e3800e144c07141059d1e213a071d07f000e0e940ad9079078a41fc77380ed20f601040d381971ee6405c01b8d670e7a1cfc03a928b013e4acc1f7907d1bd6038c0828ffb0372))))) (q (q (q (ReplayFast.packedGroup 6 0x936a3f824b8c622d1a115c5110a2a2c342748a050a0e575c008421d984631ac64a892119310816091910484070b54091941f00dd07fe2b6844483ef353c7a281fe83e31a6c19187150f15028615e82090ac1007e0e6801f0ada1c6c2ed821704161434a2e858f0cd611cc4f48c0d071e0da476c83e320c1007e0f8871b0ad2176c60685190ad21c6c23980a119b603fc2ba9191003e59420f8c71b0d32176c191896b0f1615b40f88473015e1c1437f84510e0107c62ed81cd14660e3ca2e8b3a839b073451641eba27221fc36f82b504021f1416f827e83cb184c08b41cd839a509408b41cd8c2628bc0e681e501aa045c51886311fb10796517860714561a8c96786350c66279c1cc8a20839b073405a8003025e23fc4f386bd141d07365179295022d071e31b855d0c95070627c84f3002106f6195833083770cac68941b98ada3a720d7c63929be518a0d0c2010225001e00c800683271b6c1e3418d86b612da0c5c1c9104d014e080805282f3155c70741778aca25e20b3c4df025d058635d825682b7125427141598732127a0aac323040905461d2872a828b017410e40b7867a1b6c05b87ba827b02d408b41358c62128208bcb67022e2fc4195841d154a0cc428e84ac822f2fc45b3832b022e2fbc35089d725d246dc100824b056a097479c8aa4822f2fc45b3832b0a462fc45b3832b06620c8c5df90d517b10456b018b4880972014409804a821318cc42441078a5e3b52082c48b0f49040e48c9385218903fe9f48087166629f207ac2071cbe53aa079c20b057a180c19040e994aa30ec2798bdc8193330c2a740b58192184c30a85ef016a15ac3f581ad155102d62b680b481cf2fe455580c38b9a1b3205ac0b50cc2184c67d87ec816b184c3f680b50d360c8c3ca40b581921c74061866f0c2a381c2f786130d361a1c32a87950cae49940d681df062e02d4266892d0af9030e07480c90e3a167c2f786151c0e36243318607221626a4061899104ee385430986870e1a4f840738013099a0cbc5e240e981921c742cf85ef0c2a381c6c486630c0e442c4d480c3132209dc8fb926481871b6c061921926922cec654879f13461f6c4ce95690802331c2c0808f01d2019c7ce40ed932622044ab40e783be1192064c6130191038e3539408819318540648cfb000503263f686570caa032408993470af903263f686550cae1b6438e856d0afa3a7447389db0d7a249a05ac5ef062e0cba058c31706a9029674b8f08813f1afc973409d847e25ca04dc60d1db901f6105820715cd01d621f8d9a8013082c0044073960e3d144df406d960e1c543378a2927c1016e11380008097120c03940478ae60c8c057849b1171010e78b8241216501064d28f16802301040088c3e8083082c097941b188500fe17d8b70807332dc677827e8023184c62280131706310c622812f0022311c7ec92e9004f187c87340118022310c5c18c4512d2009c6e4863318022c1c30387152b46310419283390d4646dc4df94b2804f311409792cf0d463104303802680232e0c622812f0c7a439c6238011259e1a8c3278c408023439c62386b91886004455f8dc90d36181c38a8c410d4609ec362848110d221cc4bd91b90fa20c8c29b82d3040209fa013d3f3187d005630a86f50005004612d801129d61eb4419860d0c2652fc6204011988a395c61f860718821a8c243400f8c1a2d72004c20713e1001e013802d0871000683d80010012001c00783cd0279003e0b38e44800f002400081c720f63b9c00383b103164202003c0071f520024007907d20f601046df8dc101fe37e47b992f50e8a08ac0758074801300440048f73035a06bc0cc800120f60e942f0813d24f61cd2008c0091ee641fc000801501da004200ac00f20fa41ec6fc92f50e8a00247b98001000e3ea4020822b00231e4c77340018002001c7d48ffb020e003c83e907b06ae10d4034809100721da49d6928b1ad60f6400890830a66405c0cc8f73007e027c07380a50e4641bc12d81e5049a543c8364011800200e43b4928b002a004201ec44b022d005601e8015202d00f60038fa9012a066439b8f7320de00fc073809e802b072c064801520da0c6483b82b11a7d004683d800f20fa0d5c21a8ffb000200f41d180390ed24eb41ec85cd1ad637e41d28011019242142fa861d07d240cc02183ed202d010e034800f20fa02440038fa9020e0d5c0228723000e3ea4022928b03323dcc10180a48073003c83e907b1ff6000401e8df9074a0d5c21a8011000e3ea40838069012201040648d4b11fa34c4a6a82db2106405c83b83e92066011401c83d90fe21c9c0f48d0f20d900e606480950a7a003c01c403d800e3ea4083800f20fa0d5c21a804101921f743f093ad22e20f646a588fd1a62535416d9083202e41dc04a853d0073343c9c740119ff641ec007907d000e3ea40208ee7007200440258df8802300f40038fa91dce00e40008ffb020e003c83e907b06ae10d4034809100820e942f08661210a004484181c111fa35ec3b4877103ca4eb497a83d907464e3c32191ff01d603948378f7304e6543a008c041019236fc6e08053083610646b080111ee603947bf819b202d00f60038fa91dce3fec007907d20f610d4020804720f100060038fa91ff6003c83e907b086a0104000907f007a41e41fc8f730086) (q (ReplayFast.packedGroup 6 0x17e01e869d026201244c786bf091622aa024c131009215c402f869d0d7e00f424581f30262530c10d405fa32e00f409886bf09161a2c371805f177202049c184ca80bf00f48cb848b0dc604c417d899f00be4e0c17792d70995017e01e919709161b8c015813100be00bc17d80310db61a2c36c86bf0646181433192bd1fde0a0c94484cb19d221dc0b0894680bf122c37194c30d161a7403280812746017c28189ff0235020636d868b0d7e033496c899f17720bbc1798db280cb1b8c34586bf09160f7c265805f27062ee202fc6db0db21afc6f493a313be44444a382fb02c100f68cb813100561afc245869d00be019447f803c80cb00a404989fb1c821a5a01ec05f007a263c1ba848b070a019409680fb0d7e1a740198081264e07e418b886f133d0206245803d0a0a4e9407d802b0d7e579c01e87b9131e43fc245838506ea019409680330a0a03ec01586bf0d3a053c04081fd0d7e4b9c90b8f388103059c01a9673027501962828e9e80bf00f428287b900561afc245935511ae053402f868b0db62504ab4816101f204ea02fc03d09161a7468481050262461201ec03d01f60c8c245805f0dc6132c03282871cea378a032d3e91bc5017e02f802b09161a747348323007a04c40328db904fe0204086c17b0fc9020619186691b990196191933b00be00ac79d85ff09161a746848065120a020414f90290d7e0c240a7898481030c8c055828680cb1afc0a690290611017e098804981f6186a01ec13306464cec35f848b0d3a00f4024805f03f217e202fc05f0d7e00ac01e8f3b1fce0c8c245869d09c612fc36986f2809300ac01e8f3b00be0c8c35f869d02b612fc37980490da63f9a024c323007a00ac79d85d500622a9a01ec05f064602040cc83df05b6208459d881d0092019401e8031069e0d8c0cf8d6f0f52219408687690e46079c0f4899d1b3a268a01ec6db0db21b8424581a1034e459401a89df007a332c2e141a78d7e251a0d0c99f0d7e139c36d868b0d7e459401a82ef1d6e18120ccc6bf0916130427141678db605841ac90a082c3267c2bd803480bf0c8c099808101f60c5c0a68323267604c407d802b09161a744cf805f0c3504c65848571064603ec554411bac4a267a07dc507091653dc01586bf01f61b8434586db19ae046c1bb80af214207ea08dc48b0d3a53a44ff411185aa1eb48b4883318c103ee1918571103502c6ab49267089202c2073c0830d0d0316a6b916880570b3401580c50a0e14242828d43064604c4055836300b21fca062c48b0f1902c616782f90e5d00ae015868f232100ae347832305d60c8c015874d0ced00ae166802b1abe039c349868f06461a7407d80b1034e031406d814f0396072468c82ff02c222ca058c6e91abe039c191848b0162062c0cc80c583c61e6406580c481f71ba41668d5f0646122c07d40e7859e0b34191874d01ce00ca07dc363034e066405840e78dd2357c073959d062d039e166802b0dd20414167868f0d7e039c1bb8a2509820d72073c6e91abe536c18b40c98c6e12b2058c9d52c66544a040d3e901f60202041c08303ee04040768f45160e353c2f781550db21a6c0768715022217acb2e80e7160e185404185ef144a19bc31e8613022607dc6a780f90c0e03243988527016104460418d4f0e2a1ae414b409d813a0102076c613022218547038b07010603b408886b91e8a07dc0738167206e06847f28d4f24ce1cc408d41a19a9e1c5419185b90ba6029c16f41678c26020c088814d1a9e039c0b3861502920bec076811b862e046a0b3c6b90d360c04932926705ee084208dc0830c2a0cbc10080e70c0e1b6484e811b02ce123c54e81a1025e07d20d0c48b0fca04cc11241678ba255b208dc32f29ae21fc4478bc48223020c0768d4f0e2a185435c85f10c261a440888a4b22521c2414b866e82231ae42f886930c262c1c30392e7046a4c5c34440ed810604040fb40e7810607dc0548083160e3d144df81f71a9e1c5436c869b0b2a47042f583791a2a09c2064c0e70445031668c82828107020c4a98615018a03245af924b07ee081c47040c981061544062860712a603244888993122e1b2435186bd10e63a9c2e288d08193020c062860712a603244879423123d032604180c50c0e254c30a809300520324008897512621a8c35e84f71d4e233c100948e8193120c13d86bd07ee236a062c6130db2249c4ed86bd2612239a041c5510c2a059c04186130c0e068407689b5133625844a287f50a7625fc6af88c081071c5404185ab2a2d020e465832326ba0ad406280170c2a020c049802906c6353c23f87150d721b6434d85ed0bde198c386870b064a046c1748697099e03244a289091d6a1e5c08841a193b6068443f40ed82ce044c10092cf0d4603b207bc66b01ed0bf62e4842285cf34ac69686f285bf0aa414142c78d2a518a033c06724050aae35587b328ee0b9c240813709c50a76a2e8cac809f0a1c0278d02809b26740268474852f177444342958b26281a144c0cb0b1615f2142c7170b1a165a13cc78301c21c34151866e84ef3ccc788426d89161e42134c6d50b1233ec330886282d3198c79282a302d1095e38980cb1ede0b1c32b866f0b621864b38424d83a64ef4934424b86d62142115c24b045609345a286af0dae184458685e906ca0dac00894e10619) (ReplayFast.packedGroup 6 0x473c09989dc801b00ac4bb4007801a001c34389bc801b001c01a800d108e4b748e786c5138a1a8c098400d806a001c006826b00fe046c4e2407f806a01563608922801b024404785cd0c5e18b44e286350c6623ac1cc8962801702d40414007821a00d436484a5006a004c36286a30d8202cc00680bd017202ec046808f00aa002c003901b203e0bcc18b83a31fd6054c7c44007806a004c36484e9000d002e01a80130d9213a436286a30016001e04486e7000d002e01a801305b6002c05d808d0122022c0478f632042405403f822d0452407480f9023023e1e1a02ac03500261ae46ce80550162036c19b8a46816334ec6ce82591a3200b485f830880ab367402a80350d8a1a8c13580b104aa207c06f92c725d9037e04680910a82404c80c8273047a4092058c0350d8a1a8c135808d0122037c14f865b0276404c812823d2031015601a80130d8a1a8c13586b900aa02c40f78d9d22da451495e902904ea036c06f8a470a8204ee98092ec81631c5405840079a76001c50840b1806a1b14351826b0db20234048808b011e12e40448d711ec6408413e91df2741022601a80130d9213a435c808880ab00d400986c50d4609ac36484e90d721ba4718914500aa022669d90a711d90156376803500261b14351826b0d721b64044808d0122022c0478f632042015420b80b1156504ce01a86c909d202240ff41318c0e09aa096c9a12292260a08dd1cf021b49744344035806a49243cd4035806a046c472810d124a022c05a93991381046e01a921f0f82210c08d895f073227048aa89d8823700d4086921f254601ac4be855f10f218dc098410d806a26cc08d88e5021a266440b808d01224524743897d11fe2782086c567006a249408d88e5064626cc046808f243e40d403b82010f9622fc4af855d22ce18dc71589c0806b043401a411d824e20e206ec127002100d608e80dd006a0234047812d063e01dcb0a412d811a023c85288ea823b00d4463811b811a023c85240dd806a037408d8d450e261b6434c925282371c4c356870e81bb0374a8e811b0a8a07444ad411baa3a1c4c34c93e7039e256c0cd878a81bb00d438986ad011a024404780dd0e1e408206ec03501ba1c4c36c86990346069437940dd8e261ab4048808b011e1c3c7bc4035806a0374048808b0a82341c191819d1035037608d808b006a023c08e8d4519ee2bd4191956101b9046e08e8af5258e51a4096872902660474a348af5006a0234048808b1ed23dac7b286f901f2046a096caf5255104760e58af5006a04b4ab486b10d320244045808f1a0e3de42a091d3247a150c0168697023a167438982a8823b022c048808f1ef2037c225881f023a09aa096cb230b3a111c2219372823b3e2c11a8f74806b00d46b7811d0ace262208ec12d0e2600d46b780af02764644097808d011e053408e8ef512990536046808f1dea252209dc12d0e2600d46b7808d0122184c4c5921f0f86464440c914912d904b619190d5006a35bc38c9191011a0244096811b9342046c4c1412d8646435401a8d6f0e32464409780af02764924096894d10f218dc309898a82770234048808f122a261c0089187063d034e0eb80d281bb34ec34c86b12436139c5bc80dd1ab100d60d28034821b15b40868035806a2622099d2a9278a474a01ac0910116023c36d8d6f006a33dc0998d06806b35bc73d86db015e04ec8148259006a037c933413b9ade47bc048808f1a9237bc9928e5d1bed0436045808f021a35bc9648370821b57540ef813b021a0234047814d214a23320a6c56d179504ee045808f1132487c3e087531a4202d445b4133a78a064a098c0b5138104b60468091102e3a1a08ec091011a046e40b9148821b049c92b410581462b6207dc32d1a250336a4b85a11d19031634e8527148238a2035c02b0646122c2b89197019a0414944806b0d7622a44ea84e680d723fc24581050fca03342b88323036a02bc0358365251203e401580130446535c07d89950189041608d8323007a15c48cb8005020a048c07c88ff00561a7418a8013021a0cf42c990c91e120ee46b090c6823723fc015833d098200f48cb8005024603e447f802b062a004c2c990c11e1204341d590c2821b2db45fe88391629041607c919711fe00ac18a80130b2629da07cd1970ae200ac24585070d621e44ace40cd819a465c01e802b01f20b2478a830d133e19a48c840f9819a067c1918287026604b404a808100660a0c0158d0f01f21c6401e8571155211b207cd191032600d2066c02b11fe00f40668571232e4a2419180fb01f202bc59587251f824e6a07dc5712b3a00f41918aa881f315c48cb848b0fca4a2401e832307260434a618b2b1e4103362b8959d0026465c18a928909161f94ae6801d023a0decb1387251106071439a8343052a0182062d4cf0439024e28488ef1079020697e8286807b0c8c01e82eb0c3202044c783830a0a00ac24595cd11fe048c0098ba916a220e464c40818c3214143dc848b00ca0204ae6812311460312040c505252e263c3dc819700d50196015801280bf016c4814049861e088c266805b164900f68cb850500561a0c245868f0d1609b44a0402b891600ac07d803d232e01243dc8505131e0dd402f86db07d600d404086bf0e66579c02e86bf00c9020602e86bf26aa01960a68b3702cd))) (q (ReplayFast.packedGroup 6 0x1b2436286a3239e1b0427684f71d2a183c88684c518a1008604186c909d2122c015802109ee13ec06a87b9232e263cae683f306ca048c7508110804300ac04186c500421a8c0828ad718f6334c192841c820b395c082402181061b2436286a3004200ac0ce8b9b1cae2a420cec4fb232e28640518a168043353c0418b070d921b0401088571cae0f9c191935f0e61019e5c586bd18ad001e00380668337001c6bd4119800e04620ccc0071f1d065e003833e8327001c93a4189800e1cb20bdcc2d049e2ae20b3c20b02f6028c0b3417b93ae054c2ed80d517aa200409391b482cf176c06a934b09750596207823480733aec01c415d840e412a046c15d011a1c4c356935123ee0a5a0aec20b02ba06bc046816502ce1b540bd933913d905ee36a86f5011a082c2ed8217025a01ec6918ed482cf1bd404681670416176c10b812d074a341418589ed00f6092c770824d1579059e37a812d09d2341418589ed09f209a456541658dea023410585db042e05742e4812d0c1a2d7453d8ff700b61aac098822710761b542fe83b120750576306808d0dea04b42ed8b93159e083c10b80f3057a01c482286d50d190236591808c81ef1b54197408d81ee09a4046404f9e4e013a07bc0f70db2176c6a7832326be206c12b873102b9058668081d882bb1bd419188ff1a9e05847a2815c82c3176c9af87130d5a09e42dc815582aa029c16140f78dea03dc0964101874a0594080816082cb1ab4134887081ef0e9407b416188fe59c48c440f79a9e056c441408d8dea04b41d287130d5a1a64682808d0cc251a42d9844308fe0c8c267897b01ed023637a812d074a176ca00838f1a0a0e9428a83230119057606f86ad1a5e04bc274871302ba00445c08ff70b4d0576096815d06d604bc06f86ad1a5e13a4abb415d81be1ab46978a030c1a1b54007805b14a1056e2868589092d053e2799576829b082c125412d81be04b40a680d50c32183c63a8c6b044618c4726414d8c2a21f45ee414b8c6a273a096c14b025a03545dd8113016a08045eb855d10fe18cc5ed412d829a053c14980b508f22634607801318d22c1c31992cf025a346a0a7c14d029e08040898c0f18ba53746348633259e1a8c3078c66829f0b4c3d88873029e0944362414f829a004c92584fb09da18545278d5f1869053616293f28297052c06a87b907ee004c0a7812f029a056c2768faf02ba2b3431a8c6882bb395ca27415b957a395c61a414f960e1ae42378573176a26e42c5828901c1053662e8e571595052e30a839916c62a8435e8bda825b14140a5410d96ba016a06fc0df025a31e206fc10d01be395c56a40df81be0436636810d0c2a2f7a06fc20b01be498c61e802b16810436086812d18f21b2443491b9029a50e4636414d825a04ce1d280028263089c7fb820b0c9904b63098c6d0416184c63682d30f5a20cc3ba8c76823f049c08d877302b9046e0938164821b043408f8c7909e2046a08fc10d0c2631b406f811ba32e30f2086c3a514ae52f403d84fd09f230f463c8c65021a02d4636410d9e622e64186802b01e62b5206fc0df041631e494a955914ae077cb048c6481bf18645ef836b28721eb4419860d1d7231ca06bc0d704c2099c6f040d79b26097c6cb40c79eee10ac1309044817b31ec1138b428177341406382f101ad02e62218a00816732642698c7e816302d44ca4091825e21fa044c63710fd01fe50e8a6d012229940448a550166297c2aa80b104c601fa059c0b10646022438e856d123a02cc51e8473015e59447e7858b063a29c2059ca6d012229942e586310162022452a8f7b106201ac14d8a48812302c40488399147902460448a55016a297c2aa80b114da18cc1ea887b10f220641918ead1492120c0bc83dd0c0e020c1118ce51415023601f832e81130234532808914e20244059812305aa1e9c9518a6d21ca23fc0c3944d13ed02ce2698a5f0ac6008c1b28383070e073451e8b0111fe114c2ae83d313ee4f0c31d87f6812302345328091073202c64fb86bd14d902462b3808914e202345328a3d14da02440f889f68123022453884d3025e18cc36f87c5095d02360448a7109a6297c04681c71479023e31b864a811b0224538808d011e56ec048408f811229c4046848d0aca1b740c8808f120229b411d809191fe27da047c0890b2229c2046ca6d011229c4269812f0bb618c436f87b10f8a21fc16a820116b2011e091804681130cac20e89f701120cc451e40898dea022431b868714c90226195841d13ee022c2af80890d3a2922045c32b095902262ae8a5f0646227a025c04b05662094918407f947a2994536807f042a292203fca6514da18c452f8a3d0aba1b7c3d885cb00d62d6416c8d2702460d941b484c9145d00d68008b6c801b18d42d74007821a001c045807f0069001e00380890116256401a80131cae26bc46f81890019022e003803522aa211c96e88310d923ec42748365011a4914045408d806a001c8aa884710623ec41b2801325ba1b2427491cf10962064046809102660f7c39d812c8113001c01a8013011a02440449155108e212c96e88311032473c36286c91f6213a41b28ecd011604cc4c1914909ea0a4c14088c481170244047812f1f71022601a80070112395c46f89af01160434364408b806a004c276800c811300d492e886900ff) (q (ReplayFast.packedGroup 6 0x30601a8613011e019408b80c905fa2ab435380350c96082c2908779020a29d409e80c104c904f61058d911559030631e80350e320ad433792cd089e2a8c19580c11f4e1922060c0350b56073409380c11d162a7a082c6a7044e0cb43b340c980ca2a2406482fd022d03263098034811f21f401a4065806a184c08b86dd1c9900d601a8065019204f2032c065022e023c009803480cb00d4009802125ba059c032885f069a05640094065806a395c2ed8105025e019401a4167806a004c01088690bb61474424812f014616ec5e04159804221a48dc8202820b035401a8aad23322a22064c16703be0732030cd73010500d601a806100662aaa01ac0d500c22aac5b68651006a0cc45e2403581aa19445b6811700c22aac01a8bdd0ab20322047c00b000501865b6806101aa023a030c06116da002c047c6510839018601a8bdd00c223d405a8be70aaa4c745fc4035811e2aac0828117041e0b4c8dc87cb01aa00d45fe4105811e2aac05a80030c0e1c54024822317f21adc0978104811f05645e286db0ace0c8c554819f011e045a0cfcbc5165215741758be682b3067c0308bf9022e18c44a2832327b200ac24480af0b720a1c0ac82010121067e001803301a904560868083189a25bc0c2410d810631340a5810d022a0c34596812f0d6e14543068c49044e1d8c5608b231806312c31985cd055621e2086c083189a04543068b2d010631340868c48822b020c62687130b56052c08a9043158104565218011022a300c0cf80d50a7618cc625419f81061864626411581062c8c62640e78016004a041c013022a039c0414115822a0556191935f01d9050610f8ba681db2c1c19180ec822b039c097802110d204548dc800b10922adc5f28be302421264276943911aa2b8c0a08cd30c9e0c94539806c82832b8413d848314de2b32090d66300410456010886901ce0454005812f10922f8caac81211cae18c44fa412193e218d45314115960e039c191951701db07dc6a78f4505920552073c013004221a40738b070d6e162c05a832326be15f2073c4d306224d1c33388cb1091031e9a384d30b0a3f3c23140ab9eee031c7918f7c814f45f4364405f9a8e0b4a019c687006617bc05a805f01da004a02fc6870e2a0e6430980330bde080430a86070446067416580b5025e029c02f8c2d17f2315c63a82d31fa60d9c99f405f816a04bc05a82d310fe1e9c02f86330f664a9c0768b24814f3224b028c1c80bf2df43198bb280670e6401980b501cd00ce309830f016a181c30a80a70066017ca688f271e41029e99384d7047233bc68f911c80bf00cc08986150c26181c05a8001022a0004111822702822c54592845304ed00ce30a819f0c0e184c08982230ba608dc2f885d1061e017c34280b50646000c0538aa901561c540d281b3006604843c1870b2ce2166413c419f8ba6523a0cec8ff009105b67418246829706745c2861300f301e40098b8a80f3052c03c819d01062e120a5c19f1716052c343816c8297067c5c58b8d15e201e40088b8d029615dc5c086db033e2e2c0ce8b852612044a0a5c19f17162e340a58dc51391067e3098b85033b2e243188079025e052c5c38189a2d650ea09dd34b004101e603c8b8b016a2e140a59027170d01e609d80b5170a052c0ce819f1f422e1c57c822704161aac12d85c91216050c0988ff7171a01e43c487b5107609148c6944505220cd43238188833f067430c945d0a1a2d8405a8b8502962e1c34c820b033e06841d488b4834331bc4b5419f995a25aa0cec0b5170a2a340a58421170d05b65c28a8d0c72052c45d8b868297181c5c2814b0c1a2e2c80280208297004c3068b8a828717243558ff70f6a20ec8c6956f288904ee30c8b6082670c8c01f41118b3622bc9da41058b9a052a078cc890c562b72049cb070d7203848fb883480b302d438a8083094d01260498d4f24ca427405a80830026024c30994fb29ae01249a688e680931adc24580b501060164309804901e2465c3c840f189822822024c48b2b9a02d4041830f0026024c35b86d909161a6c30390950c2a01646a792650a12012439291831df901260788e451666012202cc48b0d6e1b6434d81f31fca01643f187e481271b6438a8dcd070e02d40418d4f07ae05b404991db0362109a02cc0590db253b202ad20900430154010871d0d9213a4362869f0d820414088856b08e6336c14c820d1e060d042c385850ca608c442a866f25ce04ec6658681035a0bd2088c111026601548e78105004202d436484e90286028ca4f819d178e2fec10a8e94833b13c46058c590b4a529a099c055004202d436491cf022e13f40ef8a668223183c082c055004202d438e86c50d4619c436491cf192632743188105074a044416e812d190e0f7c1be836518561564999411183be0082082c6c50d461b248e78bf709e2395c62a802b15d9015601080b50d9213a436286a30ce2134caec89710b1235cc28780d519b62dfc27e894f0a2e265c99940218d82008408281330042041436286a3239e044401080550209044630a8bf6820b041401586c90d8a1a8c8e7811109ee06743078aed1cae324a0cec1171cae2ab2088cc811cae2b7a082c6c90d8a1a8c8e786c12a86183c61340218d921b143518083004204bc082801109e203543078c7b098a320a082c12f0106) (ReplayFast.packedGroup 6 0xf441588d3d08cd001e02b8025007619e437386990cfe001c33783c909c601a401d8cc11bf600a401b4007800e015c376844b00a61c24b394057805200ec3408699013e54cc1878dfb006f09040004029804a0e940038037088611f423c8063199a00a403a805703a202e44d683cb0b3a0abc6688cb90a5233841ed8df880af009401b846f010250cc018860f00ae08da040c029004a00dc23c800708861bb433d81cb0afd01d6376867b012a0264067857e8053015c012803708fa19e4373867f0222183c094802911d211a2031c057004a00dc237847d000e110c1d286790dde1a6433f806309c607541e5860f046e020401c801b005a4a6c6f380d702a61ef41878cfc80c700941e4803680bb004c2c9405780761bbc012860f264e020413f8037079211e433c867f09c6045c1798e2901aa01d201bc025074a001c2ba803b0d361bbc373869d0cde183c3be863d2cde3b74993827f003600c401b8cb11b5a365c6d2904d1b26366c031842f05160bcc1778d411b3e06fc73e819724e20fbc1cb884f1b4500de34d86990d3a10fc041803680a71c2415880d2806f272403e402580ae009401a803707620edc1dc805308e6395202bc025006a00dc1d884e90cf219fc27182e10d3a1a645208d3502c6387a01bc025006e015c65580c905c2329c0b18cc080af04dc84b8024806f009401a8cd5075a3332012c037198200dc66c8ccd006a009466483a702b23352012c08f0d361a741c7803700ae361c01d80070aea1a6c37786e70d321a746588287004a10fc041860100fa4b34350812f22f6351a02bc69b0d3a0e3c01d8cbd0dce106c02b866f072a18042368cb5047a32c201bc035000e15d434d86990d3a00dc1c780c500a60ed41d588e31caa16cc09780a70a55014e01a869b0d3a0e3c0038053031100de01a8037018a01741da83ab1caa056470f405d806a031434e869b0dda2834003803b0d3206247008e470b6611dc07586610a4e393c26a8153052210f46aa8f7f1afa02e412182411b46371c1538080806f00dc72c80bf00763814121805d1b4902fe05f869d1caa458c06040bf8b6a001a01bc69b0d3a1bb45068035000e0ebc01b85b5017e00d41d7803b1c1a1b9c337808f0c02067a05fc477000e1a6434e869b0dda283401a83af006e19f433c8661017e0d7c47882ad025502fe330841b01ca103400384430d321a74293815309aa00d41d7869b0dfe15d406c859d13be065406d81b7023203bc34e812f00761a6c377869900ba0a1c12a80bf087e351ca57807c81df0d5c21a869b0d3203bc1174119807638247368d5b1b060a4421e8f7e81b310341f7803b0a520364704824300ba36a206cc69b0d3210d41ab8d6b01de1fc201bc3ef000e00ec33c867f1ce23844239840d083603ac7338d0d006e0364271913d0a521b946b540d980e63eb2003c6790cfe001c26e40c58ff60edc1d88e4680d30bc41874007818a01a40ac8006818b03640034069800e01a438180c501b319e433f83c909b9031634d86990d3a00d406c80c508e616fc1c781191c51036637686ef0dce057c0b580d905cd04661db8e1c80d31c0c00386990d3a01a40648cd90b7e0f2429340efa4e2250c1d140c9807632f437786990d3a0b84653810f2af24ac465182871962099c1c0815108f200d2034ccc102e2058caa740078192330406481731956059c66c8ccd00d2335466e843101de1a640b880071992213c938831305e20bcc0c98cc4800f059c0648cd902e632ac0b88cd519ba10c4077869b0d321a741e18527071e1bfc2cf83ef0af611743c28cc50ff232d40e180068193059c01d86e70cde1a6c33c86990d3a19fc03190f10e0605240d08199074a0ebc1da8189071e1bfc1f784dd0192396c70285270af610c42cf8e37023211720ccc035007619e433f84dd078606646fd82430482366c3be8000833300ec34c831305e20bcc0cc8e010482371a0ccc03b033238141208dca8333018c01d842f109e49c40cc81931c2609046ed41998076370c1208dfc832700ec0e1819903260a3c6dd41a1807643c434c8e711ce6389472a843b034200d41e183131c920bc41798dbd1c7a374c93881988343389401d8e0d0d361a741d283ab1c921bfc3c2819f8482374a0a4c7030292059c0cf80350a263eb20cfc7030cf219fc26e8171019104663fc828f023106267238e49075e33220b9c1370e0503be01d90f101de32f20b3c4e92a0d00960b38025196209046c74025848600920b3c03b197a365c11f8dba810300ec34d86ef03da020206bc03b01ae33e4676825d19e9056634c869d0b7e4582072c03b01d6039467c4081925e085a02ec05d00761a6c377869d042e11b485c83970836020209ec3cf02e604e203ac69b0d32085c03a403b827a00ec4508699061e1a6c34e82171b3610fc10c92930106577403e832d1c3104f633c86810d3204f415182a125cd04f601d9182822f144c7f640d58d361a74452886a8183030401a40c99c4a03061d78e1e811f1a6c34c861a80cb13bc025403580ca00d40478b68806b019401a861301aa045ca1c91b90f96567c3068bf6809715dc025408f8c1a00d2032c08f018201942f980350646184c08b80c908f6192c28e81058ae60c72064c0350c26045c04786a700ca082c262826516d5023e01a81e5011e2fec03286310311)))) (q (q (ReplayFast.packedGroup 6 0x54309800f172201d401b8063029500de00a800f1722023406f803715f6023c01a8057089e01d40ef8b8f0e320ccc19e84eb0a2a183404d9235211101d60078b91001e284c047803500f600dc57d8015026218345c94057801e2e4403a8a1300ae023c01a807b001e052c1b584f307761f9c4178fb1172901d60478035001e005401b8afb00c6052c1b586b10a2a18345c985c9044e3ae4155882c80c700dc0078afb002a3f0c3068481031e2e4a02bc00f002a15c407c94f72b3a2a3c1b28204808b0cbc01a4037801e023c01a8015008a284c01b8b8f09f2015c031814a80af023c01a800f008a284c01b8b8f09f2244400a857129ee01acace850706ca2ccc5478123195a44144958b90806f001c00a80750a32015c007891129ee122c035928906ca2a3c091910517222c747108b19006e0dec85d89fe80eb0054007808f006a0114509814b09e6018e0a6806280af003c00a80571e622e3a02bc00f008a284c0478035002a13e404c8b91029a0e740a540458f02005201bc37b071a19da007c037002a003c04680df0077082c0534037802a00dc3c0803703be003c105803b163612ac044403b802a003c04680df06560cc420e8a7a801f00dc8cb8099006e005428a803b18ba30d402b800f065a1bd416d8015083a2b3419186190c1a00d4633803909d6089c19e90888077077c01b400f80ae0b6c00a80df0c26003cae88c5c801f037c00a80370c2604b402b800f159a1d8c20e938718cd003e00a8613186a0e9416d8b23181e04041c7800f0c1a0d9c2298621211900de01b84a3010100de0408075011600dc0358045017200ec59c40b9810202de105937c814f0cb497540a389f200d201bc075159a00dc00a80a309d214442838035029a2af2051c08b159601d401b8015159a186401a820b042e13e403d945d1dc1022e03a808b006e0054566856d0c3200d4105821700f61434a2e8ee109e62af4a668ad08117023c01a8037011600ec00a83230ada1434035881b053a13cca128c3881174ae400a407581021bd400a85db007601d438d808b03720e6430b80b6811700dc2ed803b010229ec045811d1579022e414801480eb176c01d8081002a022c53d80752b4220e2045c5db0102015c035804480af00ec02b801481030054309808b002a037c046803b16720204566832723464d92040c01501be023401b898d011604b45918c0f0c6614ec040408b802a037c046809918d100de00a80370116128c4f6408b84b60c8c051808b020a28d2045c9ed07de294c035808a814700dc00a408b946a0054045803781be023401b408b947e157c319808a812b0cac0f54045825e0cb404a80a3147e19248dc884905aa04941698045115a0cb435480150a921d9c1a4857907f61f343db82b90336121442685df0b9e293c3048a5081470cb400a88390692049c3e591b90c2650e461a4095865a004452687ab26f101d653d8abd023a27b201dc0150c2600ec03a8acd012a028c0358d1b18d2028c60786330375028e191856d0639025600a898d030a037a01dc075012a026401d80150e322b3403585ab186a047c527403b8076005204cc61300290256565803318b9023e30c80148103061462e4075802a184c35e8c68802b0054047807501be020c0ce808116720084434884500ee23fc56680950e2a31a412786350b9a0c6c7648628810301d400a80df010623fc0ce8e570101025603a80df002a020c47f80950146395c5674095811e01d406f8015010623fc0ce8b9116722b34633802119a621a44398325237201dc3e88cff068d023e00a82db002501d600a8013002a025403a80a7002a008443491b905a60b54100812300de044c8cc8b9080eb029c0478015004221a4422882f0d4204d404c8153011e00540108869105e3ec41b286310b96219c35089b1233201d204cc08f0c6202e400a86a1004221a4422882f014e04d402a809903be532a05cc0152332284a053c099151d025601086f50fda56dc04a4099a332005204ad0ef1721023e00a919917290206568801500260084434882f159a3ec41b285cb23721bd4041812d27522ac4a7282d480eb0054509814b03562dca00ac01518d6082c03a8c15002a31ac31b887f00ea020403595ce810300546358ad3041e020409682d323721f2c8008b96810300546358ad3041e01d460a8637122500560198b97002a037c005808080eb01d45cb832b011e0cc4569408f80ea128c5cb407580ea037c38a819d11fe023c6358ad30dba083c16987ad0f4e20cc42192a312aa088c35a810318e901d600380df025a0e9436c8c3b00ea01fc07480950e2e44dc56980b52a1231aa03ac075012b04bc047c0df07ee2b4c5cb8081001656ec635408195a6084c59f407581be266c44b406986d600d2031c6131721015e3098b3880a701ec079403b8c3200d201bc613149d00a61049214800f001c014803b00a600dc2748007000a04e201dc03b0dce36c201bc00700ae03f41e68007010e05f401b800680af00a401d86e70cdd00a6014800702fa1a6418b40538eee001a014c029000e19e434e867f079e014c2718139021e4452029c13d000d00a633080291c3d00de0bf8e288053389401a8029074e3872014c0070dda1a6c34e8051071e0e541ac8f27084900961d98034800f00ec373802500ae001c23c850b0cde) (q (ReplayFast.packedGroup 6 0x83c06f405799f6195c35b8d4f050a031a02ac453006900be058806b005e019402a868701f901560328055001e035c01780570ace0c8c085831d020502ce064800e80cb0194058c0b901ae00bc02b832b083a035a032c0d5005e015c06b832b0662036c2af84ac80ab035402a802f00ae155c06b832b1a26035a02ac02f00ae14a405880e901a20354241855701ae015407e8103009601947e9807f08de594438283d304de4e749b38819215a034a058c0d50aae02c405c80b52b76004a058c0d50aae00bc06b8057037600bc02b80d706560cc40584013802602ca078c01301e1019e00980668163004c058410f802605ea03fc01300fd04260098222820b004c21f41038026265207ec0131ca103e600988e281df004c72940eb80262e72074c0132125039e00995ce81cb004c60440e180262c9206fc0131571036e0098c2c81b3004c5be40d780262eca06ac01318ad034e0098b5a81a3004c64440cf80262c12066c013158d02f60098adc8177004c54c40b980262bba057c01315e502a60098b48813f004c61840838026316a030c0131509015e0098ca080ab1a1c017c01313b600bc02a800b016656ec0768aee80ab004c5d9840b00aa00cc02b4055802600bc5d980b32b762bbc1fb8995095900be0098bb3005e01542058057883a2bba02ac01300aa2ecc644802f0aba2d6c1bf8c2c80ab076c0f0801313b61e8201bc6d9013500be0098037191200bc2aa80d4806f004c4ed8310805f004c644802f0026276c01b80ed008f004c0058e50806f004c256887f15de002c10780b2805f154c2aa800f1c5e3a6a013c7b90c35008e1688036804300b400c802f01a1004e01186870026008443480772372008c030804700ae008c009802700aa0e248cc814080ab015c011800f0042219c88f886900ee4b744248f7b00aa2ddc05c8c2480c3015c01088730fa221a48dc806100d9009e02b8023004e1b6c04d806d0026008443987d110d246e4030d59f00c101b664b8ae70d7a2eaa030c0571d8d009e0118057004e32048cc8b9a804f004c05d80130042219c88f88690046015c013806100d9009e00980270646008c36080af11720d8c6ce8907059a027a036c06d174e04245bb406d804221a402b884923320e22030c05700c1009e011806d025e004c0108869004e2122036c013004221a48dc805f10ce447c011806d0f7200d427b8082804f2f94010886900ee46e402b94eb15ce2b8c013963c8107015c0118083175608644eb408380ae525c64b86bd15cd01b602b8ab7109201862ae94c5019a2dda011c0830026008443491b90046039c47f806100bd008e04188ff017a008c5f280cf0026020c3dc802110e61f443608349064a24d2011c083019e004c5838715004221a442292dd0d72015c6ec8849001e269c246819102ee008c91b80e106ee19dc0548bcd127e0f4c2e380d315c6189c31e829700d9034e0908012819f004c01088692372015c55b88490aba53ac55a40bd8092020a05dc201027502e69308e8d030e15d42968901001d015e7fb8056804715c405c848d004606440d8838a80af21a4010801280ab015494a8d1a8053184c389815b038218340148057019e2b5c5cd8a590ec616ac5a140578c2613a4306802902b6004468281c106d6015c185865d14b5015e0ad8ff70f12015c10b8713017a2d741228247056a01c41d889ee805313a4275814b0c260454306815b00ae070409782170e2602ec2d580291586050c53c40298c720af442487890f9600a429b92808177184c08a860d0d5a34bc4f58a4501763b0c31c800f1062376205ec011017a0dac1158227058e034a02bcd4709d6015a069cad909d62b0a02bc20b0229013e28a8d4f074a1c4c36c88ff06464d7c02b85b91646013c0808582819f184c63d40c586ce00d2059cba9019e02cc4b28c9901a6035a059c0cf12ca02cc00780c51a2615642ab8c23189a0cc494481230ede2182062c0cf12ca0314067896501af107457240d5801e0c9438a88c2819f033c37a8d7301ad033e06a80cf00fe02cc0078c7f0e0e0362067d197189a02cc00784830e2a1adc06d8c7f019e308c64a899513c61fd4899947d006a15d4421860f0e1618f444d40db9386225a067cba9192a0fdc06740d5992a2ea4067c6bd15c902ce5d480db01be308c0598c9912ca033c689806b0abe3132059c0df1846036c2448ba90ace270c37a85911d3602cc0c3855d01aa4b7c43f832504021c44259878281bf2ea42b380df0b223a6c0c3864525bd037e5d48c9912ca0cc457284a31751036e7288ba90db60c8c05387151932026c06940d980d6313206bcc99189a167c059800f0aae4dc436c809b15ca4c7464a40cf9752035463f8ae51846394c40380cf01ae31346db91390f8a23ec43f40cf98fe308c2ac855f001e313428180ce81af570494440d59ca6308c2ae823310fd034e0de806b025e26540dd40cf98fe02cc94b8123019e1e9c16a40cfa5460b040c392611751032636d809a818b0cc405840c183020f4401a404785a60b541008046817f13bc0938b34800f001c15240b9800e1702053c0070f15026e003896a8133001c752408f800e4652046c007226d022e00392528103001cb144075800e4fc2031c00703f1015e00386f2806f001c34b401d803600742ec4015800e1afc1768696801f) (ReplayFast.packedGroup 6 0x1e61b28399291a01e203ac095013d01b604d81df006e01fc2ab959a803b018403a806d0016004c00e81df00fe049c16c9587005d0076030812f003901d62ad887f00db002c082406b844e2232019c0330025018601480130c6200ba02ec003025d00f606280530f9d00363548766800701ac0018217001900568608067218500368cb800d002a0c54001800700ba0cf403a9050800700f400a8002807b185400a8007007a041410b8015001a0c3c19e805d20a10056283800d0d620182006c00d0c26003400a80028057434c788806721b5005630a800d8ae200ac6af8091001a235448d95171ae6128c4e3400d80f6023ca6d8d5f00560244091800d0db2085c0e988210c1a029a006c08f001a186438c8dcd18190036245807b011e141c3758cd7002a221404785070056024403d81230d7e122c0038093014e137416c85750f4e447c0369495001a2b82053c09300fa08640068ae105aa0cac31f8dcf0f4d003616a824f0f5a2184421832b001a18340274093992e2b8c2518ba68123024403d8123011e00ac2e485cb29b60d94882860d15d1024604794db06ca01ec091828c811f004c03d8123005e172c01580fd000e4d6405d89bb015d022e10785e880f7567424584cb06ca004c017820b1b0101e60348012802f005c47b407580d6041201ac3a7006901ce1d6803480cf0eac01a4065875e00d202fc07b0069016e279803480b30ea401a405389d600d2007c54b001d011e2b3800e806f1b6c0074029800e1fb2013c115189d006636c82d6802f176c28b400b800e1a1a001c003000f002c00c8b07000e009c3308d8b1e4a51a400b87de804f002c02d8019000e186479380270c261c5455b857301fe10a49b9851f06b2272a003c05b0032009c00586190c2600dc38a8ab70ae6001c0398a0d0a3e545a003c6d90016016c3098027156e558400c82170c3200d43568029006e1c540238d47000e1b5c18580090dee2f8cb13808b03524a5c13840078016186401a801900b22c1c356861300ae1b640298007015a006c0c640538016186401a805b0c2600dc10b80471a8e009c014871500a61ab400486f70a0e2f8a029c00b0daa016c3098027156e15cc5da8019028e077404940278032002c30c80350c2600a402b80370e2a1b6401380650022464428f8d4700be1eb4419805315ae296415e807b01e9014e4aa8ad900a6296a032c0270016184c01b86d900ca262447f85530c960432032c00b0e2a009c01b861300ca043428f85710052186401a86ad0db2019c004820709f2234c5db959d03525582033c00b0e2a009c01b861300ca043428f861900ce2ccc10b8029006a21fc023855d0aaa198400793e1267a0c94039841d1569019e0058027006e184c03294f70219019600580370416192c2f4876b025d011e2c786d5020d009e005861302aa00a401b849d025e002c35686130e2a007401386f70b560022013c037093a0242005c057006e042400c805b0016004c2e48027093a04bc032801900b6011a013c0670032016c005801300ae01d431c8027019901d602d80190016041402b81090032002c01b801300ce1724a0b8027025d019e00c805b0016004c02b810901de019c17280de80cf006402d800b00ae042401b80130b9204144aa9417106e15743d8805e80b700cc191935f01da0062014c02900ae042438a86d900b600cc04688ff002603640ba807880b700640148057021202ec0058421002500a602d88ff0db21c540468619006a00a450f8323014e003c0a584831312154c01b801900ce36bc54385ab1429019e1a2880c8053016c47f814b0e2a0c8c053800f0c32184c36c89890d86023401a8037173600a4275836708a64fe40808707142d016e309805b00ea0c9410c808f0432019a047ca930a622e9a03ac01900b6184c38a93e10c7a01d454980c3174d01d6309821900b6019e5f2947e80b7184c02b804f974a0126a128bac805303643098b7680472f9454b82e5175900766a3887e803301243568715005234bc00c84cf1742107a00cc0490d5a00a4697818309ce007402b8619006a184c36c86d51b0a0cbc042801b0032008a00ec0490c32019c356861300ae1b6404786ff072a006c168801d00e900a602487150a8e05f4024861900ae14540b080350c26013c10b805b16ba00a4033c0490d5a141c030c48b1f8634ba02dc1690091008e00e8022805300a42d6405981ee0302024c0570e2a01248758c5f1ced012602c83f70091016601786b700ae042402c805b00c1016602b81090b9a016435e80ce80b3015c08487150d5653ac3d687a7107e1ecc8c6832526c65112024c05702120124070805900b70c3c02d405980ae3aa2024c0b10066185401a803700ae01240338367017204bc084802f0b9a016405480bd01e21aac0a787c702ba0afc15b88110c823dfa02cc0b10066012430a8067006a00bc3fa8059001d019e03380cc80b3016405840b9816200cc02480570402224411b803300ae0424187820700b60182058c0130416004c31b805728fe0422032c105282d015e306802f0c0e5094009403780ae35cc0ad84d301ce1adc05a801300ca00dc06f802f0b9618c438a810f139901960ad84d3001e00bc1ea815b005e02d4009897119f6019431e840880cb00bc01a85db09a633ec6b9800f0c7a00dc02b80f90576))) (q (q (ReplayFast.packedGroup 6 0x1c0058ae714ce009c5d5807d024e0af416c87ad23da018400e4009800a006c005800715ce2eac3b18b52800b002c002802d00021a9c004929304c90026002801b0046005c19580010d4e038c37e82bd1116046c4f840058016000c00d8219004600b457f8017142e049c16c87af1016028c10b80010052472401b8031002a01843308fa3000a00bc0044031802a41aa016c01b06660004113902d16961ed48dc94eb00162a4a015c32d00d5008e01680030036002c09f401b8006006c0a580230d4e0004015402d8006052c00086a704c900ae10582648047006c011802b000e000c2108ac88047006c00180070046302a015c00307ee509462c401b80c2006a014c06100b500962bb8814801f00dc018400d80ae00340008025191e00045d2832d001e03ec30f87c92c360c6c11e87bf0f6e45e2007c549065a19242a985750d5201dc93090b5030e14b4311800f0902216a012c00d00760004024400d80020034010c057169900360008057284a2d52000c061001618fc0068001169e000c598801b80d21972000c061004218fc000801b005200ac005821700be3b4401240298016006c31f8001004a17241958823152e4d64093802c804b085c0018028803718fc00080171436128c4fa4001804218fc00b809504b600fc000800b14c6004c52e81c71476006c948808c80371e7c0464001801600d4010803f0c7e005402f80251e3600045bd93831dae082c00d8ba6806b00fc02f80350442002c02f863f065605b41058ba6807f005c0994035802a00fc2fb80351de100fe00a8f2d006b000c02d832b0295009602f80150006009471c802b1e36026c040402b802e0054599872100b1009600b80150bee3ba48448b330e420092014c05f002a312c571805b024e081c7d180051dc1008e31b8e4c80431bd431f85f30016008404980b700450086030800b0c7e00540148ba70b92082c16987ad106600842f2402984b6005c37a800b0036298c009816e8037002c9be820b1376048c093840518950036353800d0b92005404f8029065a006c15c81370a920d242ba87cb10b612042704029813e005400685c9005217dc155882d00423ae2014c5c90d4e089c2fe88410e720ccc171402180060184034814a801b18fc113800d00162e9a00dc7b70f9a0d22006c32d001900061798000802f02b4000401599e60002004c00119e60302000c06d00ae0054014807b0152000417d8020800300540058001005201ec054801b002e002476a905520a6391401a802a802f002c014807b0152000c191803f133e3c2c0228079002e19ac04c86f08037005401480a900820084014807b015204cc014807b1c8a00ac0548003277a01d406e8055010e032c042801b0a7e4fa403982530155010600a800b005201ec0548003008239149f48050808300a405480218082011200ac0150042002c014807b0152000c6ca8deb1b0e53040218725230608d477e40438052000c00580a9071e361c0374001805201ec054800300e2017c020802b00ca002c0228d872982415411f800901060002020c02900f600540c592a08063011c057401580ae0052016c0030295005601480a900da027400a800b005a00a4021846d0a9a00c4022800700da2dbc22b866106860102018c029001615340184043802a002c0218003071d010e036809d002a002c0168efd006319ac022402d847208dc5b78d75008900562b9809d133e025400580af042e005476e8efd000e198c0214015800e0cf40058217013a267c0148097044208dc00d802d0062029c031818d002a019c3a7871f0eae028410c40978016085c04b809d9a4600a2021c33d008501ce0938aae802b0054784404380021fa404e874e80830004052874f0002010c02085f7215d016601290fb21fa00d487b4025804a43e402c90f4804b009403990f2805f11442f5802e803f052c03480c516ed004e00f8012815f262400940ad8616004a054c5110025029e365801281471acc009409f8d62004a04ac7190025018e03181648123004c01b86131582011c4c4408f80c2014a045c0610145020e1918aa68057004c30c802a80f71454009402b80264ce40154051860a014437f94c10da24dca015c013266e01eca2e802a80f7004c0018e270d9e01ec046887480f7004c03d814520ae184c004408180b6028c008407b80f63c4403fc06100bd01ee713815300f601b4009945d0e4a444c6b181c90c22254203dc15311121b1ca2e8fcb2012055c1e790e880f3206c0094075966639147e28fcb006a3f1a036cf310025019e82a905300ce3b52030c619002500ce093811b235900be040963880534cdc009401d80be0922009c003005200bc009801d00da033200ec0070026020c01780eb0839004e017801d00c200cc3d687b1237220cc3e586df0aae00dc04d959f016a004c0039435015d00ce16a812703be01fa017c14b003a018401480b5002600bc2ab80370136022c05d402f8052018436f87b1016a00ba014c061025e1b7c3d88029005f50e4009401d803a00bc05d814b00f200cc06c402f803a052c1b2806129d61eb43d888431b6e1b7c06c812f176202d41e9801311f200ba00ec007003a020c195806d083a0332036c00701060cac03081bd095a03940978559016500760038061003a0c8c036812f00f201d4019c36d0065) (ReplayFast.packedGroup 4 0x16c09380090002324c00284a315c10036000800d1926509464e400d802e00140068023002253ccaca823d2059008e00b8005041600ec01181df00b9008e000941b16a9000e0018c048043000c522401f8006314200ec003165d006e0018ac28033000c624401580063152008c0010041001602b804f0003000c04a801b000a00040a5800b0022005c0038a171756049c3538015011a2ddc2af800f01362e6c05f806100a90056001814b006e2e9c24182d50b9a3532008c5f300360014000800b15fe089c030809500060c8c0a58007001e2eac01c8557009a026c0468b9b16ee007c029805500490006005800103be0042000c011002e001400d80150d4e00040158003012a003c5968b430aee1bec4458805102605e41e98019011a2c7c030803c802b006c00a800719010056001801b004e023c001801b004e004400b8005000e003c5a98ddf0246000c3558027090604bc64b85cd271a21649bb838910320d2a008c003000a006c003800b003a00540088027190213bc03f80328023000c12d86a70002008c008808b06760242011c0010236222c1959304802b007400580050036000c007809b00c2005414e8029004e312c0de8921180500760058007000a006c5338a63001e24840de8a368013377c00740058006006c0028009002e)) (q (ReplayFast.packedGroup 2 0x540018021002e00ec00e4003800a00040048007002a006402f80f30036000c262801e8007003c0008559037a000a004c007000200340048069002229ac10582c7002627cc02e8a5b001e0224029804b14710046004806900b6049c16a84b50f5a1ebc36e8833101612c433a820b0bcd0026006800114c2) (ReplayFast.packedGroup 0 0x1840058057000a00040048019000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42231 : (runProg 6 (evenMask 217) (s42231,get4 s42231 0) p42231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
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
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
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
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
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
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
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
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h96 h99 h107 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have good : Claims4 f s42231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,Z7234,(R u1 Z3 1)⟩,⟨Z864,Z4803,Z864,Z864⟩,⟨Z1937,Z5710,Z1937,Z1937⟩,⟨(R u116 Z2646 116),Z6502,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z189,Z3877,(R Z7593 u28 28),Z189⟩,⟨(R Z1125 u118 118),Z5217,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2083,Z5842,Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z6718,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4362,(R Z7798 u99 99),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1389,(R Z5438 u96 96),Z1389,Z1389⟩,⟨(R Z2266 u43 43),Z6070,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6832 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z591 80),Z4586,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1751,(R Z5609 u96 96),Z1751,Z1751⟩,⟨(R Z2427 u43 43),(R Z6268 u99 99),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3501,(R Z6992 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,Z7337,(R u65 Z25 65)⟩,⟨Z917,Z4838,Z917,Z917⟩,⟨(R Z1971 u118 118),(R Z5739 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2731,(R Z6546 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z270,(R Z3998 u96 96),(R Z7649 u28 28),Z270⟩,⟨(R u71 Z1161 71),Z5250,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2141,(R Z5871 u117 117),Z2141,Z2141⟩,⟨(R u57 Z3019 57),Z6743,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,(R (R Z4456 u96 96) u117 117),Z436,Z436⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5459,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2285,Z6118,Z2285,Z2285⟩,⟨Z3318,Z6858,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z684 78),Z4647,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1790 u43 43),(R Z5636 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2455,Z6368,Z2455,Z2455⟩,⟨Z3534,Z7090,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3792,Z7503,(R u1 Z41 1)⟩,⟨(R u20 Z976 20),Z4861,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2007 71),Z5769,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2837,Z6586,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z315 7),Z4044,(R Z7733 u28 28),(R u7 Z315 7)⟩,⟨Z1196,Z5271,Z1196,Z1196⟩,⟨Z2177,(R Z5990 u28 28),Z2177,Z2177⟩,⟨Z3071,Z6768,Z3071,Z3071⟩⟩,⟨⟨(R Z519 u43 43),(R Z4500 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1603 u93 93) u96 96),Z5487,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2332,Z6178,Z2332,Z2332⟩,⟨Z3353,Z6885,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),Z4687,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1857,Z5658,Z1857,Z1857⟩,⟨(R u80 Z2499 80),(R Z6412 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3594,Z7124,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3840,Z7542,Z88⟩,⟨Z1082,Z4889,Z1082,Z1082⟩,⟨(R Z2056 u56 56),(R Z5819 u117 117),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6652 u99 99),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4240 u117 117),(R (R Z7753 u28 28) u99 99),(R u71 Z333 71)⟩,⟨Z1361,Z5298,Z1361,Z1361⟩,⟨(R u107 Z2238 107),Z6026,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3195 126),Z6802,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z574,Z4548,Z574,Z574⟩,⟨(R u65 Z1704 65),(R Z5588 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2377 126),Z6216,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,Z6906,Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z4731,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1902,Z5687,Z1902,Z1902⟩,⟨(R (R Z2581 u52 52) u58 58),Z6450,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3647,Z7158,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R Z7252 u28 28),(R u1 Z12 1)⟩,⟨(R u20 Z877 20),(R Z4809 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1948,Z5715,Z1948,Z1948⟩,⟨(R u116 Z2694 116),Z6510,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z194,Z3881,Z7601,Z194⟩,⟨Z1129,(R Z5235 u96 96),Z1129,Z1129⟩,⟨(R Z2105 u43 43),(R Z5848 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2957 121),(R Z6724 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4424 u96 96),Z7809,(R u1 Z392 1)⟩,⟨Z1393,Z5444,Z1393,Z1393⟩,⟨(R u107 Z2272 107),Z6082,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3257,(R Z6839 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u29 Z615 29),Z4624,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1756,(R (R Z5613 u96 96) u117 117),Z1756,Z1756⟩,⟨(R u107 Z2433 107),Z6280,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3509,(R Z6997 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R Z7358 u28 28),(R u65 Z29 65)⟩,⟨Z943,Z4843,Z943,Z943⟩,⟨(R Z1976 u118 118),Z5745,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2741 u61 61),(R Z6554 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u78 Z288 78),Z4006,Z7678,(R u78 Z288 78)⟩,⟨(R u71 Z1169 71),(R Z5254 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,Z5960,Z2151,Z2151⟩,⟨(R u57 Z3031 57),Z6750,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4466 u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u29 Z1556 29),Z5465,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2295,Z6128,Z2295,Z2295⟩,⟨Z3322,(R Z6863 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4654,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1820,(R Z5641 u96 96),Z1820,Z1820⟩,⟨(R (R Z2478 u16 16) u64 64),Z6378,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3564,(R Z7097 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R Z7515 u99 99),(R u1 Z45 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z4866,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z5774,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2848 u56 56),Z6610,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4206,(R Z7737 u28 28),(R u71 Z320 71)⟩,⟨(R u120 Z1224 120),Z5276,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2186,Z5998,Z2186,Z2186⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6775,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4515,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5492,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2342,Z6188,Z2342,Z2342⟩,⟨Z3373,Z6890,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4694 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u116 Z1861 116),Z5664,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u57 Z2509 57),Z6420,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R Z7131 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,Z7561,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),Z4896,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 Z2062 120),(R Z5824 u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6660,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4250,(R Z7759 u28 28),(R u7 Z338 7)⟩,⟨Z1368,(R Z5303 u117 117),Z1368,Z1368⟩,⟨Z2242,Z6036,Z2242,Z2242⟩,⟨(R u126 Z3202 126),Z6809,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 Z578 80),Z4564,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1724,(R Z5593 u96 96),Z1724,Z1724⟩,⟨(R u126 Z2386 126),Z6232,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,Z6929,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z817 1),Z4773,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u117 117),Z5692,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6460,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3654,Z7167,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,Z7283,(R u1 Z16 1)⟩,⟨Z897,(R Z4828 u96 96),Z897,Z897⟩,⟨Z1954,Z5727,Z1954,Z1954⟩,⟨(R u116 Z2700 116),Z6518,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R Z7613 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5240 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5855,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),Z6734,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4440 u96 96),(R Z7824 u99 99),(R u65 Z418 65)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5449,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u107 Z2276 107),Z6090,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3263,(R Z6843 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z629 78),Z4631,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1760,(R Z5626 u96 96),Z1760,Z1760⟩,⟨(R u107 Z2439 107),Z6352,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3519,Z7039,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,Z7490,(R u65 Z33 65)⟩,⟨Z961,Z4848,Z961,Z961⟩,⟨(R u7 Z1986 7),Z5752,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2777 62),(R Z6566 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z296,Z4022,(R Z7693 u28 28),Z296⟩,⟨(R u71 Z1175 71),Z5260,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2160 u58 58),Z5974,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6755,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4476,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u29 Z1564 29),(R Z5469 u117 117),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2304,Z6136,Z2304,Z2304⟩,⟨Z3328,Z6870,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z695 78),Z4666,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1827,(R Z5646 u96 96),Z1827,Z1827⟩,⟨Z2482,Z6390,Z2482,Z2482⟩,⟨Z3570,Z7101,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R Z7522 u28 28),(R u65 Z65 65)⟩,⟨Z1046,Z4878,Z1046,Z1046⟩,⟨Z2035,(R Z5779 u117 117),Z2035,Z2035⟩,⟨(R u120 Z2857 120),Z6628,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4224,(R Z7742 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5288 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2219 107),Z6006,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u116 Z3115 116),Z6794,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z540,Z4526,Z540,Z540⟩,⟨(R u1 Z1663 1),Z5497,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2347,(R Z6196 u28 28),Z2347,Z2347⟩,⟨Z3382,(R Z6894 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),Z4704,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1866 u99 99),(R Z5668 u117 117),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u121 Z2541 121),Z6428,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7138 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3863,(R Z7581 u99 99),Z141⟩,⟨Z1104,Z4903,Z1104,Z1104⟩,⟨Z2069,Z5830,Z2069,Z2069⟩,⟨(R u57 Z2939 57),Z6674,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4322,(R Z7765 u28 28),(R u71 Z361 71)⟩,⟨Z1373,(R Z5309 u117 117),Z1373,Z1373⟩,⟨Z2256,Z6050,Z2256,Z2256⟩,⟨(R u126 Z3209 126),Z6814,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z582,Z4570,Z582,Z582⟩,⟨Z1735,(R Z5598 u96 96),Z1735,Z1735⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6246,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3430,Z6955,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z845 65),Z4778,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,Z5697,Z1925,Z1925⟩,⟨(R Z2611 u118 118),Z6476,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3665,Z7202,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z7326,(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R Z4833 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1961,Z5732,Z1961,Z1961⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6534 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3983,(R Z7633 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5245 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z5862,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6739,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4446 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1461 29),Z5454,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2280,Z6106,Z2280,Z2280⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6848,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4643,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1764,(R Z5631 u96 96),Z1764,Z1764⟩,⟨(R u107 Z2444 107),Z6360,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3525,(R Z7046 u99 99),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,Z7496,(R u1 Z37 1)⟩,⟨(R Z968 u84 84),Z4854,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5764 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2790 62),(R Z6576 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4030,Z7708,(R u7 Z308 7)⟩,⟨Z1184,Z5266,Z1184,Z1184⟩,⟨Z2166,Z5982,Z2166,Z2166⟩,⟨(R u121 Z3057 121),Z6760,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z514,Z4490,Z514,Z514⟩,⟨Z1598,Z5482,Z1598,Z1598⟩,⟨(R Z2318 u61 61),Z6148,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3339,Z6878,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z716 7),Z4674,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1836,Z5653,Z1836,Z1836⟩,⟨(R u80 Z2490 80),Z6404,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3579,(R Z7118 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R Z7527 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4883,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2052,(R Z5785 u117 117),Z2052,Z2052⟩,⟨Z2868,(R Z6638 u99 99),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z329 71),Z4235,(R Z7747 u28 28),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5293,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2228 107),Z6014,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6798,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z555,(R Z4539 u117 117),Z555,Z555⟩,⟨(R u65 Z1692 65),Z5502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2356 62),(R Z6208 u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,Z6898,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z4715 u117 117),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1894,Z5681,Z1894,Z1894⟩,⟨(R Z2556 u117 117),Z6436,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3641,(R Z7153 u99 99),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3873,(R Z7589 u28 28),(R u20 Z160 20)⟩,⟨Z1114,Z5212,Z1114,Z1114⟩,⟨(R u120 Z2073 120),Z5837,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2949 121),Z6700,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4342,(R Z7777 u99 99),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1381,(R Z5433 u96 96),Z1381,Z1381⟩,⟨Z2260,Z6058,Z2260,Z2260⟩,⟨Z3231,(R Z6819 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z587,(R Z4576 u117 117),Z587,Z587⟩,⟨Z1744,(R Z5603 u96 96),Z1744,Z1744⟩,⟨Z2411,(R Z6256 u28 28),Z2411,Z2411⟩,⟨Z3443,Z6976,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z853 65),Z4783,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z5703 u117 117),Z1931,Z1931⟩,⟨(R Z2634 u52 52),Z6492,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3689,Z7216,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3706,Z7244,(R u1 Z4 1)⟩,⟨(R u26 Z869 26),Z4805,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1943,Z5711,Z1943,Z1943⟩,⟨(R u116 Z2648 116),Z6504,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3878,(R Z7594 u28 28),(R Z190 u84 84)⟩,⟨(R Z1126 u118 118),(R Z5218 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2089 57),(R Z5843 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z6719,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4364,(R Z7799 u99 99),(R u71 Z370 71)⟩,⟨Z1390,(R (R Z5439 u96 96) u117 117),Z1390,Z1390⟩,⟨(R u107 Z2269 107),(R Z6074 u99 99),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3247,Z6833,Z3247,Z3247⟩⟩,⟨⟨Z592,Z4587,Z592,Z592⟩,⟨Z1752,(R Z5610 u96 96),Z1752,Z1752⟩,⟨(R u107 Z2428 107),Z6270,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3503,(R Z6993 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,Z7338,(R u65 Z26 65)⟩,⟨(R u20 Z919 20),Z4839,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1973 u118 118),Z5741,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2732,(R Z6548 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R Z271 u14 14),(R Z4000 u96 96),(R Z7651 u28 28),(R Z271 u14 14)⟩,⟨(R u71 Z1163 71),Z5251,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2143,Z5954,Z2143,Z2143⟩,⟨(R u57 Z3020 57),Z6744,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4462 u96 96),Z440,Z440⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5460 u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2286,Z6120,Z2286,Z2286⟩,⟨Z3319,Z6859,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z686 78),Z4648,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1791 u43 43),(R Z5637 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2459,Z6370,Z2459,Z2459⟩,⟨Z3546,Z7091,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,Z7508,(R u1 Z42 1)⟩,⟨(R u20 Z982 20),Z4862,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2012 71),(R Z5770 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2838,Z6592,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z317 7),Z4046,(R (R Z7734 u28 28) u99 99),(R u7 Z317 7)⟩,⟨(R u20 Z1199 20),Z5272,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2180,(R Z5992 u28 28),Z2180,Z2180⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6769 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z522,Z4506,Z522,Z522⟩,⟨(R Z1604 u96 96),Z5488,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2334,Z6180,Z2334,Z2334⟩,⟨Z3355,Z6887,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),Z4688,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 Z1858 116),(R Z5659 u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u80 Z2500 80),Z6414,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3595,(R Z7128 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R Z7547 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1083,(R Z4890 u117 117),Z1083,Z1083⟩,⟨Z2058,Z5821,Z2058,Z2058⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6654,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z334,Z4246,(R Z7754 u28 28),Z334⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5299 u117 117),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6028,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3198 126),Z6803,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z575,Z4551,Z575,Z575⟩,⟨(R Z1706 u99 99),(R Z5590 u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2380 126),Z6218,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3417,Z6920,Z3417,Z3417⟩⟩,⟨⟨(R (R u80 Z809 80) u96 96),Z4769,(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨Z1908,Z5688,Z1908,Z1908⟩,⟨(R (R Z2582 u52 52) u58 58),Z6452,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3649,Z7163,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R Z7253 u28 28),(R u1 Z13 1)⟩,⟨(R u26 (R u20 Z879 20) 26),Z4811,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1950,Z5716,Z1950,Z1950⟩,⟨(R u116 Z2695 116),Z6512,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R Z7605 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5236 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5849 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2958 121),Z6727,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4429 u96 96),Z7812,(R u1 Z396 1)⟩,⟨Z1430,Z5446,Z1430,Z1430⟩,⟨(R u107 Z2273 107),Z6084,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3258,(R Z6840 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u29 Z618 29),Z4627,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1757,(R Z5615 u96 96),Z1757,Z1757⟩,⟨Z2435,Z6284,Z2435,Z2435⟩,⟨Z3510,(R Z7016 u99 99),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7359 u28 28),(R u65 Z30 65)⟩,⟨Z954,Z4844,Z954,Z954⟩,⟨Z1977,Z5746,Z1977,Z1977⟩,⟨(R Z2743 u61 61),(R Z6556 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u78 Z290 78),Z4010,(R Z7688 u28 28),(R u78 Z290 78)⟩,⟨(R u71 Z1171 71),Z5256,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2154,Z5962,Z2154,Z2154⟩,⟨(R u57 Z3033 57),Z6751,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4470,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u29 Z1557 29),Z5466,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2297,(R Z6130 u28 28),Z2297,Z2297⟩,⟨Z3323,(R Z6864 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4655,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1822,(R Z5642 u96 96),Z1822,Z1822⟩,⟨(R (R Z2479 u16 16) u64 64),Z6380,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3566,Z7098,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,Z7516,(R u65 Z62 65)⟩,⟨Z1023,Z4867,Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z5775 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2849 u56 56),Z6614,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4212,(R Z7738 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5285,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2187,Z6000,Z2187,Z2187⟩,⟨(R u116 Z3105 116),Z6776,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u107 Z532 107),Z4516,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5493,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2344,Z6190,Z2344,Z2344⟩,⟨Z3375,(R Z6891 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4695 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1862,Z5665,Z1862,Z1862⟩,⟨(R u57 Z2512 57),(R Z6422 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R Z7132 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,Z7563,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u30 30),Z4897,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2064 120),Z5826,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6664,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4251,(R Z7760 u28 28),(R u7 Z340 7)⟩,⟨Z1369,Z5305,Z1369,Z1369⟩,⟨Z2253,Z6040,Z2253,Z2253⟩,⟨(R u126 Z3203 126),Z6810,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 Z579 80),Z4566,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1726,(R (R Z5594 u96 96) u117 117),Z1726,Z1726⟩,⟨(R u126 Z2388 126),Z6238,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,Z6931,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z823 1),Z4774,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u117 117),Z5693,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 Z2589 116),Z6464,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3656,Z7176,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7314,(R u1 Z18 1)⟩,⟨Z909,(R Z4830 u96 96),Z909,Z909⟩,⟨Z1955,(R Z5728 u117 117),Z1955,Z1955⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6522,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3895,(R Z7614 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5241 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5856,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2962 121),Z6735,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4442 u96 96),(R Z7827 u99 99),(R u65 Z421 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5450 u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2277 107),Z6092,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3291 126),(R Z6844 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4632,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1761,(R Z5627 u96 96),Z1761,Z1761⟩,⟨(R u107 Z2440 107),Z6354,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3521,Z7040,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R Z7491 u28 28),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),Z4849,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),Z5761,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2780 62),(R Z6568 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4024,(R Z7696 u28 28),(R u7 Z302 7)⟩,⟨Z1177,Z5261,Z1177,Z1177⟩,⟨(R Z2161 u58 58),Z5976,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3048 121),Z6756,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4482,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u29 Z1566 29),Z5471,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2310,Z6138,Z2310,Z2310⟩,⟨Z3333,Z6871,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z696 78),Z4667,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1829,(R (R Z5648 u96 96) u117 117),Z1829,Z1829⟩,⟨Z2485,Z6392,Z2485,Z2485⟩,⟨Z3572,Z7102,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R Z7523 u28 28),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),(R Z4879 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2041,Z5781,Z2041,Z2041⟩,⟨(R u120 Z2858 120),(R Z6632 u99 99),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4230,(R Z7743 u28 28),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5290,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2221 107),Z6008,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3116,Z6795,Z3116,Z3116⟩⟩,⟨⟨Z546,Z4528,Z546,Z546⟩,⟨(R u1 Z1666 1),Z5498,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2348,Z6200,Z2348,Z2348⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),Z4706,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨(R u121 Z2542 121),Z6430,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7145 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3864,Z7583,(R u20 Z153 20)⟩,⟨Z1105,(R Z5209 u96 96),Z1105,Z1105⟩,⟨(R u120 Z2070 120),Z5831,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2940 57),Z6678,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4326,(R Z7769 u99 99),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1375,Z5312,Z1375,Z1375⟩,⟨Z2257,Z6052,Z2257,Z2257⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6815,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u80 Z583 80),Z4571,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1736,(R Z5600 u96 96),Z1736,Z1736⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6248,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3433,(R Z6961 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z847 65),Z4779,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1927,(R Z5698 u117 117),Z1927,Z1927⟩,⟨Z2613,Z6478,Z2613,Z2613⟩,⟨Z3668,Z7203,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R Z7333 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4834 u96 96) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1963,(R Z5734 u117 117),Z1963,Z1963⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6536 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z247,Z3984,Z7639,Z247⟩,⟨(R u7 Z1148 7),(R Z5246 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z5864 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6740,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4448 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5456,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2281,Z6108,Z2281,Z2281⟩,⟨(R u126 Z3302 126),Z6852,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4644,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R Z1787 u43 43),(R Z5632 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u107 Z2446 107),(R Z6362 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3527,Z7048,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,Z7497,(R u1 Z38 1)⟩,⟨Z969,(R Z4855 u117 117),Z969,Z969⟩,⟨(R u7 Z1995 7),Z5766,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2792 62),Z6580,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4031,(R Z7714 u99 99),(R u7 Z309 7)⟩,⟨(R u20 Z1187 20),Z5267,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2171,Z5984,Z2171,Z2171⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6761,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4494,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5483,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2319 u61 61),Z6152,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3341,Z6880,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),Z4675,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1844 u52 52),Z5655,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u80 Z2493 80),Z6406,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3589,Z7120,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R Z7530 u28 28),(R u65 Z70 65)⟩,⟨Z1076,Z4884,Z1076,Z1076⟩,⟨(R Z2053 u56 56),Z5788,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2869,(R Z6642 u99 99),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z330 71),Z4236,(R (R Z7749 u28 28) u99 99),(R u71 Z330 71)⟩,⟨Z1341,(R Z5294 u117 117),Z1341,Z1341⟩,⟨(R u107 Z2234 107),Z6016,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6799 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z561,(R Z4540 u117 117),Z561,Z561⟩,⟨(R u65 Z1694 65),(R Z5504 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2360 62),Z6210,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3390,Z6900,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z4716 u117 117),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1897,(R Z5683 u117 117),Z1897,Z1897⟩,⟨Z2560,Z6438,Z2560,Z2560⟩,⟨Z3642,(R Z7154 u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3874,(R (R Z7590 u28 28) u99 99),(R u20 Z161 20)⟩,⟨Z1116,Z5214,Z1116,Z1116⟩,⟨Z2074,Z5838,Z2074,Z2074⟩,⟨(R u121 Z2950 121),Z6708,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4344,(R Z7778 u99 99),(R u71 Z366 71)⟩,⟨Z1384,(R Z5435 u96 96),Z1384,Z1384⟩,⟨Z2261,Z6060,Z2261,Z2261⟩,⟨(R (R Z3232 u61 61) u64 64),Z6825,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z588,Z4582,Z588,Z588⟩,⟨Z1746,(R (R Z5604 u96 96) u117 117),Z1746,Z1746⟩,⟨Z2417,Z6260,Z2417,Z2417⟩,⟨Z3446,Z6978,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z854 65),(R Z4800 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1934,(R Z5704 u117 117),Z1934,Z1934⟩,⟨(R Z2635 u52 52),(R Z6494 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3690,(R Z7217 u28 28),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R Z7248 u28 28),(R u1 Z5 1)⟩,⟨(R u26 Z873 26),Z4806,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1945,Z5712,Z1945,Z1945⟩,⟨(R Z2665 u99 99),(R Z6506 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R Z191 u84 84),Z3879,(R Z7596 u28 28),(R Z191 u84 84)⟩,⟨(R Z1127 u118 118),Z5220,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2091 57),Z5845,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2955 121),Z6720,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,Z4366,(R Z7800 u99 99),Z387⟩,⟨Z1391,(R Z5441 u96 96),Z1391,Z1391⟩,⟨(R u107 Z2270 107),(R Z6076 u99 99),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3254,Z6835,Z3254,Z3254⟩⟩,⟨⟨Z596,Z4622,Z596,Z596⟩,⟨Z1753,(R Z5611 u96 96),Z1753,Z1753⟩,⟨Z2430,Z6272,Z2430,Z2430⟩,⟨Z3505,(R Z6995 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,Z7347,(R u65 Z27 65)⟩,⟨(R u20 Z922 20),Z4841,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1974 u118 118),Z5742,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2735,(R Z6550 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R Z272 u14 14),Z4002,Z7656,(R Z272 u14 14)⟩,⟨(R u71 Z1165 71),Z5252,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2147,Z5956,Z2147,Z2147⟩,⟨(R u57 Z3022 57),Z6745,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4463 u96 96),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨Z2287,Z6122,Z2287,Z2287⟩,⟨Z3320,Z6860,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z687 78),Z4650,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1818,(R Z5638 u96 96),Z1818,Z1818⟩,⟨(R Z2475 u64 64),(R Z6374 u99 99),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3550,Z7095,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,(R Z7512 u28 28),(R u1 Z43 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4863,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u71 Z2013 71),Z5772,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2839,Z6600,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z318 71),Z4047,(R Z7735 u28 28),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R Z5273 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2183,Z5994,Z2183,Z2183⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6771,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),Z4508,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1605 u93 93),Z5489,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2336,Z6182,Z2336,Z2336⟩,⟨Z3359,Z6888,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4691,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1859,Z5661,Z1859,Z1859⟩,⟨Z2501,Z6416,Z2501,Z2501⟩,⟨Z3596,(R Z7129 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R Z7548 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1086,Z4892,Z1086,Z1086⟩,⟨(R u120 Z2059 120),Z5822,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2914 120),Z6656,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4247,(R Z7755 u28 28),(R u7 Z335 7)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5301,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6030,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 Z3199 126),Z6807,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z576,Z4560,Z576,Z576⟩,⟨Z1712,(R Z5591 u96 96),Z1712,Z1712⟩,⟨(R u126 Z2382 126),Z6224,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3420,Z6923,Z3420,Z3420⟩⟩,⟨⟨Z811,(R Z4771 u96 96),Z811,Z811⟩,⟨Z1919,(R Z5689 u117 117),Z1919,Z1919⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6454 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3651,Z7164,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3715,(R Z7256 u28 28),(R u1 Z14 1)⟩,⟨(R u26 Z881 26),Z4812,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1951,Z5725,Z1951,Z1951⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6514,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,Z7607,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5237 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z5852,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2959 121),Z6730,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4430 u96 96),Z7814,(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5447,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2274 107),Z6086,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3259,(R (R Z6841 u28 28) u99 99),Z3259,Z3259⟩⟩,⟨⟨(R Z621 u14 14),Z4628,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1758,(R Z5616 u96 96),Z1758,Z1758⟩,⟨Z2437,Z6292,Z2437,Z2437⟩,⟨Z3512,(R Z7017 u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R Z7361 u28 28),(R u65 Z31 65)⟩,⟨Z956,(R Z4845 u117 117),Z956,Z956⟩,⟨(R u7 Z1981 7),(R Z5748 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2744 u61 61),(R Z6558 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u78 Z291 78),Z4017,(R Z7689 u28 28),(R u78 Z291 78)⟩,⟨(R u71 Z1172 71),Z5257,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2157 u58 58),Z5964,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3045 121),Z6753,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4472,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1560,Z5467,Z1560,Z1560⟩,⟨Z2299,(R Z6132 u28 28),Z2299,Z2299⟩,⟨Z3326,(R Z6865 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z4658 u117 117),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1823,(R (R Z5643 u96 96) u117 117),Z1823,Z1823⟩,⟨(R (R Z2480 u16 16) u64 64),Z6382,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3568,Z7099,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,Z7517,(R u65 Z63 65)⟩,⟨Z1030,Z4876,Z1030,Z1030⟩,⟨(R Z2024 u99 99),Z5777,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z2850 u56 56),Z6616,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4215,(R Z7740 u28 28),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z5286,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2188,(R Z6002 u99 99),Z2188,Z2188⟩,⟨(R u116 Z3106 116),Z6778,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u107 Z535 107),Z4523,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5494,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2345,Z6192,Z2345,Z2345⟩,⟨Z3378,Z6892,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),Z4702,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1863 116),Z5666,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2518 57),(R Z6424 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7133 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R Z7568 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u30 30),(R Z4899 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2067,Z5827,Z2067,Z2067⟩,⟨(R u120 Z2924 120),Z6670,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4318 u96 96),(R Z7762 u28 28),(R u7 Z341 7)⟩,⟨Z1370,Z5306,Z1370,Z1370⟩,⟨Z2254,Z6046,Z2254,Z2254⟩,⟨(R u126 Z3205 126),(R Z6811 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z580,Z4567,Z580,Z580⟩,⟨Z1729,(R Z5596 u96 96),Z1729,Z1729⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6240,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3427,(R Z6949 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),Z4776,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u117 117),(R Z5694 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 Z2590 116),(R Z6468 u99 99),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3661,Z7179,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,Z7320,(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4831 u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1957,Z5730,Z1957,Z1957⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6524,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3931,Z7623,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5242 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5858 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2963 121),Z6737,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4443 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5452,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u107 Z2278 107),Z6098,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6845 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4636 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1762,(R (R Z5628 u96 96) u117 117),Z1762,Z1762⟩,⟨Z2441,Z6356,Z2441,Z2441⟩,⟨Z3522,(R Z7043 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z35,Z3782,Z7493,Z35⟩,⟨(R Z966 u84 84),Z4851,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z5762,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2781 62),Z6572,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4026,Z7701,(R u7 Z304 7)⟩,⟨Z1182,Z5262,Z1182,Z1182⟩,⟨(R Z2162 u58 58),Z5978,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z3055 121),(R Z6757 u99 99),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4486,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1572,Z5472,Z1572,Z1572⟩,⟨Z2313,(R Z6142 u99 99),Z2313,Z2313⟩,⟨Z3335,Z6874,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z703 78),Z4668,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1831,(R (R Z5649 u96 96) u117 117),Z1831,Z1831⟩,⟨(R u80 Z2487 80),Z6398,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3574,Z7106,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R (R Z7524 u28 28) u99 99),(R u65 Z67 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4881,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2043,Z5782,Z2043,Z2043⟩,⟨(R u120 Z2859 120),(R Z6634 u99 99),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4232,(R Z7744 u28 28),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5291,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2222 107),Z6010,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u116 Z3117 116),(R Z6796 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z548,Z4535,Z548,Z548⟩,⟨(R u1 Z1668 1),(R Z5499 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2351 62),Z6202,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z6896,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),Z4707,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,Z5671,Z1879,Z1879⟩,⟨(R u121 Z2547 121),Z6432,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,Z7147,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3866,Z7584,(R u20 Z155 20)⟩,⟨Z1108,Z5210,Z1108,Z1108⟩,⟨Z2071,(R Z5833 u117 117),Z2071,Z2071⟩,⟨(R u57 Z2945 57),Z6680,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4330,Z7771,(R u71 Z363 71)⟩,⟨Z1376,(R Z5431 u96 96),Z1376,Z1376⟩,⟨Z2258,Z6054,Z2258,Z2258⟩,⟨Z3211,Z6817,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z584 80),Z4572,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1740,(R Z5601 u96 96),Z1740,Z1740⟩,⟨Z2401,Z6252,Z2401,Z2401⟩,⟨Z3434,Z6965,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z849 65),(R Z4780 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z5700,Z1928,Z1928⟩,⟨Z2630,Z6480,Z2630,Z2630⟩,⟨Z3675,Z7204,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,Z7335,(R u65 Z23 65)⟩,⟨(R Z915 u90 90),(R Z4836 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1965,Z5736,Z1965,Z1965⟩,⟨Z2722,(R Z6538 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R Z268 u14 14),Z3990,(R Z7643 u28 28),(R Z268 u14 14)⟩,⟨(R u7 Z1149 7),Z5247,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z5865 u117 117),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6741 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4450 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5457,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2283,Z6114,Z2283,Z2283⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6853,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4645,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1788,(R Z5633 u96 96),Z1788,Z1788⟩,⟨Z2451,(R Z6364 u28 28),Z2451,Z2451⟩,⟨Z3528,(R Z7061 u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,Z7501,(R u1 Z39 1)⟩,⟨(R u20 Z971 20),Z4857,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1996 7),Z5767,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,Z6582,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),(R Z4034 u117 117),Z7723,(R u7 Z310 7)⟩,⟨(R u20 Z1193 20),Z5269,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2173,Z5986,Z2173,Z2173⟩,⟨(R u121 Z3059 121),Z6765,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4495,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5484 u117 117),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R Z2320 u61 61),Z6168,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3351,Z6882,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R Z4679 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1855,Z5656,Z1855,Z1855⟩,⟨(R u80 Z2495 80),Z6408,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3591,(R Z7121 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,Z7535,(R u65 Z71 65)⟩,⟨Z1077,(R Z4885 u117 117),Z1077,Z1077⟩,⟨(R Z2054 u56 56),Z5817,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z2877 u117 117),(R Z6644 u99 99),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4238 u117 117),(R (R Z7750 u28 28) u99 99),(R u71 Z331 71)⟩,⟨Z1358,Z5296,Z1358,Z1358⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6018,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u62 Z3191 62),Z6800,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4546,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1695 65),(R Z5505 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2362 62),Z6212,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3412,Z6903,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z4719 u117 117),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1898,Z5685,Z1898,Z1898⟩,⟨Z2566,Z6440,Z2566,Z2566⟩,⟨Z3644,(R Z7155 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z163,Z3875,(R Z7591 u28 28),Z163⟩,⟨Z1119,Z5215,Z1119,Z1119⟩,⟨(R u120 Z2075 120),(R Z5839 u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2951 121),Z6713,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4346,Z7787,(R u71 Z367 71)⟩,⟨Z1386,(R Z5436 u96 96),Z1386,Z1386⟩,⟨Z2262,(R Z6062 u28 28),Z2262,Z2262⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6829 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z589 80),Z4583,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1749,(R Z5606 u96 96),Z1749,Z1749⟩,⟨(R Z2423 u43 43),Z6262,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3449,(R Z6982 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z856 65),Z4801,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1935,Z5707,Z1935,Z1935⟩,⟨(R Z2637 u52 52),Z6498,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3691,Z7223,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R Z7251 u28 28),(R u1 Z7 1)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4807,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1946,(R Z5713 u117 117),Z1946,Z1946⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6508 u99 99),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R Z192 u84 84),Z3880,Z7597,(R Z192 u84 84)⟩,⟨(R Z1128 u118 118),Z5221,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2093 57),Z5846,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),(R Z6721 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4422 u96 96),Z7808,(R u1 Z389 1)⟩,⟨Z1392,Z5443,Z1392,Z1392⟩,⟨(R u107 Z2271 107),Z6080,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3256,Z6838,Z3256,Z3256⟩⟩,⟨⟨Z599,Z4623,Z599,Z599⟩,⟨Z1755,(R Z5612 u96 96),Z1755,Z1755⟩,⟨(R u107 Z2432 107),Z6276,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3506,(R Z6996 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7353 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z926 20),Z4842,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1975 u118 118),(R Z5743 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2740 u61 61),(R Z6552 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u78 Z287 78),Z4004,Z7674,(R u78 Z287 78)⟩,⟨(R u71 Z1167 71),Z5253,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2149,Z5958,Z2149,Z2149⟩,⟨(R u57 Z3029 57),Z6747,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4464 u96 96),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u29 Z1554 29),Z5463,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2294,Z6124,Z2294,Z2294⟩,⟨Z3321,Z6862,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4652,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1819,(R (R Z5639 u96 96) u117 117),Z1819,Z1819⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6376 u99 99),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3563,Z7096,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,Z7513,(R u1 Z44 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z4864 u117 117),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z5773,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2842,(R Z6602 u99 99),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z319 71),(R Z4203 u96 96),(R Z7736 u28 28),(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),Z5275,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2185,Z5996,Z2185,Z2185⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6772 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z525,Z4510,Z525,Z525⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5490 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2339,Z6184,Z2339,Z2339⟩,⟨Z3372,Z6889,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4692,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u116 Z1860 116),Z5662,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2507,Z6418,Z2507,Z2507⟩,⟨Z3613,(R (R Z7130 u28 28) u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,Z7557,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z4893,Z1088,Z1088⟩,⟨Z2061,Z5823,Z2061,Z2061⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6658,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4248,(R Z7758 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5302,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6032,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 Z3200 126),(R Z6808 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 Z577 80),Z4562,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1723,(R Z5592 u96 96),Z1723,Z1723⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6230,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3422,Z6926,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),Z4772,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u117 117),Z5691,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2585 u58 58),(R Z6456 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3653,Z7166,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,Z7262,(R u1 Z15 1)⟩,⟨(R u26 Z882 26),(R Z4826 u96 96),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1952,Z5726,Z1952,Z1952⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6516,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,Z7608,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5239 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R Z5853 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2960 121),Z6731,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4432 u96 96),(R Z7823 u99 99),(R u65 Z415 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5448,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2275 107),Z6088,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3260,(R Z6842 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z626 78),Z4630,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1759,(R Z5625 u96 96),Z1759,Z1759⟩,⟨(R u107 Z2438 107),Z6350,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3515,Z7026,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,Z7367,(R u65 Z32 65)⟩,⟨Z958,Z4847,Z958,Z958⟩,⟨(R u7 Z1984 7),(R Z5749 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2745 u61 61),(R Z6560 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u78 Z293 78),Z4018,(R (R Z7690 u28 28) u99 99),(R u78 Z293 78)⟩,⟨(R u71 Z1174 71),Z5258,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2159 u58 58),Z5968,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3046 121),(R Z6754 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z477 78),Z4474,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1563,Z5468,Z1563,Z1563⟩,⟨Z2302,Z6134,Z2302,Z2302⟩,⟨Z3327,(R Z6866 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4659 u117 117),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1825,(R Z5645 u96 96),Z1825,Z1825⟩,⟨Z2481,Z6386,Z2481,Z2481⟩,⟨Z3569,(R Z7100 u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,Z7518,(R u65 Z64 65)⟩,⟨(R u29 Z1032 29),Z4877,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2030,Z5778,Z2030,Z2030⟩,⟨(R u120 Z2856 120),Z6626,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4216,(R (R Z7741 u28 28) u99 99),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5287,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2216 107),(R Z6004 u99 99),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u116 Z3114 116),Z6793,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u107 Z538 107),Z4524,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1659,(R Z5495 u117 117),Z1659,Z1659⟩,⟨Z2346,(R Z6194 u28 28),Z2346,Z2346⟩,⟨Z3380,Z6893,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z745 71),Z4703,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 Z1864 116),Z5667,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z2521 57),Z6426,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3618,(R Z7136 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R Z7578 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z4900 u117 117),Z1103,Z1103⟩,⟨(R u120 Z2068 120),(R Z5828 u117 117),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6672,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4320 u96 96),(R Z7763 u28 28),(R u7 Z344 7)⟩,⟨Z1372,(R Z5308 u117 117),Z1372,Z1372⟩,⟨Z2255,Z6048,Z2255,Z2255⟩,⟨(R u126 Z3206 126),Z6813,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z581,Z4568,Z581,Z581⟩,⟨Z1734,(R Z5597 u96 96),Z1734,Z1734⟩,⟨(R u126 Z2391 126),Z6244,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3428,Z6950,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z843 65),Z4777,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,Z5696,Z1924,Z1924⟩,⟨(R u116 Z2602 116),Z6472,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3663,Z7185,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R Z7322 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4832 u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1959,Z5731,Z1959,Z1959⟩,⟨(R u116 Z2706 116),Z6532,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3955,Z7627,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5243 u96 96) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5859 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2964 121),(R Z6738 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4444 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5453,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2279,Z6100,Z2279,Z2279⟩,⟨(R u126 Z3293 126),(R Z6847 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4642,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1763,(R Z5630 u96 96),Z1763,Z1763⟩,⟨Z2443,Z6358,Z2443,Z2443⟩,⟨Z3524,Z7044,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,(R Z7494 u99 99),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z4853,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z5763,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2789 62),(R Z6574 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4027,(R Z7705 u99 99),(R u7 Z306 7)⟩,⟨(R u20 Z1183 20),(R Z5264 u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2164,Z5980,Z2164,Z2164⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6759,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z493,Z4488,Z493,Z493⟩,⟨Z1597,Z5481,Z1597,Z1597⟩,⟨(R Z2316 u61 61),(R Z6144 u99 99),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3337,Z6875,Z3337,Z3337⟩⟩,⟨⟨Z705,Z4670,Z705,Z705⟩,⟨Z1833,(R Z5652 u96 96),Z1833,Z1833⟩,⟨(R u80 Z2489 80),Z6400,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3575,(R Z7108 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R Z7526 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4882,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2048,(R Z5784 u117 117),Z2048,Z2048⟩,⟨(R u120 Z2860 120),(R Z6636 u99 99),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4234,(R Z7745 u28 28),(R u71 Z328 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5292,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u107 Z2225 107),Z6012,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3120,Z6797,Z3120,Z3120⟩⟩,⟨⟨Z550,Z4536,Z550,Z550⟩,⟨(R u1 Z1672 1),Z5501,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2354 62),(R Z6206 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z6897,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),(R Z4714 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,Z5680,Z1893,Z1893⟩,⟨(R u121 Z2548 121),Z6434,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R Z7152 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3868,(R Z7588 u28 28),(R u20 Z158 20)⟩,⟨Z1113,Z5211,Z1113,Z1113⟩,⟨(R u120 Z2072 120),(R Z5834 u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6688,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4332,Z7772,(R u71 Z364 71)⟩,⟨Z1379,(R Z5432 u96 96),Z1379,Z1379⟩,⟨Z2259,Z6056,Z2259,Z2259⟩,⟨Z3229,Z6818,Z3229,Z3229⟩⟩,⟨⟨(R u80 Z585 80),(R Z4575 u117 117),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1743,(R Z5602 u96 96),Z1743,Z1743⟩,⟨Z2404,(R Z6254 u28 28),Z2404,Z2404⟩,⟨Z3441,(R Z6972 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z851 65),Z4782,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1930,Z5701,Z1930,Z1930⟩,⟨Z2632,Z6484,Z2632,Z2632⟩,⟨Z3677,Z7211,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7336 u99 99),(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4837 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1968,Z5737,Z1968,Z1968⟩,⟨Z2723,(R (R Z6542 u28 28) u99 99),Z2723,Z2723⟩⟩,⟨⟨(R Z269 u14 14),Z3992,(R Z7648 u28 28),(R Z269 u14 14)⟩,⟨(R u71 Z1158 71),Z5248,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,Z5868,Z2140,Z2140⟩,⟨Z3018,Z6742,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R Z4452 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5458,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2284,Z6116,Z2284,Z2284⟩,⟨Z3317,(R Z6856 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z683 78),Z4646,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1789 u43 43),(R (R Z5634 u96 96) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2454,Z6366,Z2454,Z2454⟩,⟨Z3531,(R Z7088 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R Z7502 u28 28),(R u1 Z40 1)⟩,⟨(R u20 Z973 20),Z4860,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1997 7),Z5768,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2836,Z6584,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z314 7),Z4042,Z7727,(R u7 Z314 7)⟩,⟨(R u20 Z1194 20),Z5270,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2175,Z5988,Z2175,Z2175⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6766,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4498 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1602 u93 93) u96 96),Z5486,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2323,Z6172,Z2323,Z2323⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),Z4686,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1856 116),Z5657,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u80 Z2498 80),(R Z6410 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3593,Z7123,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z87,Z3839,(R Z7539 u99 99),Z87⟩,⟨Z1079,Z4887,Z1079,Z1079⟩,⟨(R Z2055 u56 56),Z5818,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6650 u99 99),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4239 u117 117),(R (R Z7751 u28 28) u99 99),(R u71 Z332 71)⟩,⟨Z1359,Z5297,Z1359,Z1359⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6020,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6801,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z573 80),Z4547,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u65 Z1703 65),Z5508,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2365 62),Z6214,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,Z6905,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4730,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1899,Z5686,Z1899,Z1899⟩,⟨Z2567,Z6448,Z2567,Z2567⟩,⟨Z3645,(R Z7157 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3876,(R Z7592 u28 28),(R Z188 u84 84)⟩,⟨(R Z1124 u118 118),Z5216,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2078,Z5841,Z2078,Z2078⟩,⟨(R u121 Z2952 121),Z6717,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4350,Z7790,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1388,(R Z5437 u96 96),Z1388,Z1388⟩,⟨(R Z2264 u43 43),Z6068,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6830,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z590 80),Z4584,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1750,(R Z5607 u96 96),Z1750,Z1750⟩,⟨Z2425,Z6264,Z2425,Z2425⟩,⟨Z3500,Z6988,Z3500,Z3500⟩⟩,⟨⟨Z859,Z4802,Z859,Z859⟩,⟨Z1936,Z5709,Z1936,Z1936⟩,⟨(R u116 Z2643 116),Z6500,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3696,Z7227,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42231 ok42231)
