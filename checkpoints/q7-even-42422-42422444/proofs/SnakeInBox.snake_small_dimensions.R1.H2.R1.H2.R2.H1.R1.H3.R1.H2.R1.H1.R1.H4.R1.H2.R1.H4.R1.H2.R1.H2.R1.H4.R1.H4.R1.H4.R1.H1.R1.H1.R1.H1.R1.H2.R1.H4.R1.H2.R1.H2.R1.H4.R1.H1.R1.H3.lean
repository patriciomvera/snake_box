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
private def s39661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 1071978769453793374) (lf 57349)) (node (lf 12013854883) (lf 774702703086764056) (lf 12013854883) (lf 12013854883)) (node (lf 14698520779) (lf 7822338331533634011208) (lf 14698520779) (lf 14698520779)) (node (lf 56631493189671) (lf 855758700689211400) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 981879282806915112) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448521) (lf 9371972930014716657754) (lf 14027448521) (lf 14027448521)) (node (lf 811091) (lf 101164465569804) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 900814492802809900) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 7822239236948668891180) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 1103486373316771876) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153061708850118878) (lf 7969741119849947774998) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12416393365) (lf 981896874993221643) (lf 12416393365) (lf 12416393365)) (node (lf 46734412161093) (lf 9371846809433940754486) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825498701855) (lf 6493920521460625080328) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211559) (lf 7674638259462424887334) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335429) (lf 3391835) (lf 999913472794427462) (lf 1335429)) (node (lf 125355869642914) (lf 918817891968090136) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928551661581) (lf 9371927884122838220872) (lf 59928551661581) (lf 59928551661581)) (node (lf 2040037) (lf 8191327221019652587528) (lf 2040037) (lf 2040037))) (node (node (lf 1663115) (lf 83571943735320) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 109955995140136) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 1103464381204840456) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 675621312663830548) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 954863185621057590) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475160) (lf 7527172396562072010796) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711884953) (lf 134702523826218) (lf 16711884953) (lf 16711884953)) (node (lf 3293443) (lf 7969930271034297679894) (lf 3293443) (lf 3293443))) (node (node (lf 1269909) (lf 1144030862645379156) (lf 1269909) (lf 1269909)) (node (lf 125908377247941) (lf 9150566945342316298294) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690051161) (lf 7969669054559328321544) (lf 53332690051161) (lf 53332690051161)) (node (lf 3457325) (lf 972868784883286054) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 8043699234030272217112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990906280989769868) (lf 8412697194487219961932) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315497005) (lf 8191020978444014092300) (lf 7315497005) (lf 7315497005))) (node (node (lf 385041) (lf 1026904284635267083) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 1144024264971190312) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 134702523580428) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023607) (lf 7674638249566820237332) (lf 2023607) (lf 2023607))) (node (node (lf 1237015) (lf 116553870213131) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 8486457131592242069548) (lf 8523341879) (lf 8523341879)) (node (lf 12765561280206010400794) (lf 134705074077790) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195149) (lf 747687702794911780) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 1035951068658057312) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 1026930672914726976) (lf 1646665) (lf 1646665)) (node (lf 17248821465) (lf 738665110377365512) (lf 17248821465) (lf 17248821465)) (node (lf 3359035) (lf 972878686393663536) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7231862348606289805445) (lf 3424627) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452195) (lf 9371927857734559154200) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 8412724220483030745172) (lf 16040730831) (lf 16040730831)) (node (lf 17114718439) (lf 6493992581253686394892) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433759) (lf 123154362794024) (lf 1433759) (lf 1433759)) (node (lf 2523172) (lf 1035947767908483112) (lf 2523172) (lf 2523172)) (node (lf 16577716441) (lf 1103473178237517846) (lf 16577716441) (lf 16577716441)) (node (lf 2105533) (lf 999880487445512212) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346069) (lf 139646432968715) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033730115) (lf 9371981911925203976236) (lf 5033730115) (lf 5033730115)) (node (lf 6510321749) (lf 1103500669518282826) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 936849888569327652) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 1117019160754192486) (lf 14966841503) (lf 14966841503)) (node (lf 114912455598217) (lf 1144030862041055296) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859747) (lf 828759097586614280) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 909834889216999492) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548869) (lf 3211601) (lf 936853181466984510) (lf 548869)) (node (lf 1351717) (lf 8043555118842196099096) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 9150503904843137646664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13208400242012121219110) (lf 882780298453483528) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7379382255801213173892) (lf 3539325) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511117) (lf 1116987273641295912) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101206733) (lf 8486529217773582450784) (lf 15101206733) (lf 15101206733)) (node (lf 2007251) (lf 855760899712466956) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 1008900880973791243) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 8486322023603420708908) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426767385) (lf 1103496268921569316) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067257) (lf 7969786155846221561878) (lf 17249067257) (lf 17249067257))) (node (node (lf 12416393353) (lf 1117004865827602443) (lf 12416393353) (lf 12416393353)) (node (lf 97926090784102505085681668) (lf 8412634131997808754742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140202833862875) (lf 7453151213295266594824) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326247) (lf 101166210400294) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 125355869642884) (lf 1026904284635594776) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939107644646129676) (lf 9150611991234194735176) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136354878750920) (lf 5682263784414951669772) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 81000834017446539126980612) (lf 819738704125280280) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 123151745286184) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 134702523547656) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 738671707447132180) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 1008906381418037302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228210715) (lf 8412616112101741101100) (lf 4228210715) (lf 4228210715)) (node (lf 119311307448473) (lf 1103489672657010736) (lf 119311307448473) (lf 119311307448473)) (node (lf 3416479) (lf 7453250302382673575962) (lf 3416479) (lf 3416479))) (node (node (lf 10403094669) (lf 1026940570868416602) (lf 10403094669) (lf 10403094669)) (node (lf 8412670172896167502018) (lf 9150593966940080570422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348688) (lf 6493947543058389352456) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 828759099868315690) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3408231) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 9150503878454858579992) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 9150593979034708475980) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291503) (lf 6493929530858903093260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81605370723245044590002182) (lf 1143997877296545816) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055115281) (lf 1026932871938015272) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307530389) (lf 1103496267310956556) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307161176) (lf 909828289731313684) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256524826167014998022) (lf 123151745286155) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015575691422) (lf 8412697176895033917484) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245066907) (lf 1103496270666399806) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 828755800930730020) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 1117015860944044043) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852103) (lf 954875276826345536) (lf 48933703852103) (lf 48933703852103)) (node (lf 6913040483) (lf 8191093033839028895752) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 7969876242132420296752) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 9371954879332323426328) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8486529211176512684116) (lf 1712209) (lf 1712209)) (node (lf 2105583) (lf 828753600296828940) (lf 2105583) (lf 2105583))) (node (node (lf 1187857) (lf 125353654517800) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1035951066443415592) (lf 1499191) (lf 1499191)) (node (lf 135254830153938) (lf 134700241305622) (lf 135254830153938) (lf 135254830153938)) (node (lf 140753864720572) (lf 8191291198819703324692) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1261056275853246472) (lf 954873077803057163) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 6644359235) (lf 954863182198341686) (lf 6644359235) (lf 6644359235)) (node (lf 14832853205) (lf 1103512765488545886) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 855774093852000292) (lf 3326231) (lf 3326231))) (node (node (lf 1843353) (lf 1144050653250650123) (lf 1843353) (lf 1843353)) (node (lf 14564335817) (lf 1117012562409111616) (lf 14564335817) (lf 14564335817)) (node (lf 59930162274341) (lf 7453277314084833198088) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260743) (lf 1071964475802632260) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 972885277557702724) (lf 548875)) (node (lf 2751766533) (lf 9150359763266782461976) (lf 2751766533) (lf 2751766533)) (node (lf 44535388921869) (lf 8412670170690432434248) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781927) (lf 8781532959386884407304) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 846771849111306380) (lf 918834384642424872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027399313) (lf 9371981940512506298464) (lf 14027399313) (lf 14027399313)) (node (lf 2023603) (lf 909804095509413900) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 1116987274648551468) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 918828887084367916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 134702523793446) (lf 14564368585) (lf 14564368585)) (node (lf 17249018081) (lf 936849887629803542) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 1026937272333533268) (lf 1269787) (lf 1269787)) (node (lf 117111478853827) (lf 8043735279319965663286) (lf 117111478853827) (lf 117111478853827)) (node (lf 140202833862815) (lf 8781316786604770230280) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162411) (lf 999900283486847014) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 7822320290746845429784) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 9372062992111659581512) (lf 114912724082829) (lf 114912724082829)) (node (lf 15235375275) (lf 6493920523659648335884) (lf 15235375275) (lf 15235375275))) (node (node (lf 112711552868493) (lf 900803497686532120) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 139646432968744) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1103492968507588616) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 7010510426915794632724) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704425477) (lf 1116992772206690358) (lf 5704425477) (lf 5704425477)) (node (lf 21072527386) (lf 7822338316140471222316) (lf 21072527386) (lf 21072527386)) (node (lf 136904298930329) (lf 1103500667773452336) (lf 136904298930329) (lf 136904298930329)) (node (lf 3383707) (lf 936849887898239002) (lf 3383707) (lf 3383707))) (node (node (lf 1220749) (lf 1035947767908483083) (lf 1220749) (lf 1220749)) (node (lf 8412670172895966150788) (lf 9371972910223507357750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025212113) (lf 7969687068957837836296) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424565) (lf 936849888971980842) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 1333091880732508196) (lf 8412670144302153367576) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5302214727) (lf 9150621000632472748108) (lf 5302214727) (lf 5302214727)) (node (lf 1958119) (lf 6272586616372495335436) (lf 1958119) (lf 1958119))) (node (node (lf 1433745) (lf 9060220968) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 981901273039798312) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 1103472078591655956) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018073) (lf 855765297758978068) (lf 17249018073) (lf 17249018073))) (node (node (lf 100615582834835) (lf 125351036977163) (lf 100615582834835) (lf 100615582834835)) (node (lf 1144019320927797406) (lf 8412724198492798189612) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 999920078253867162) (lf 1103500669115629636) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 7010555471708161441828) (lf 3293455) (lf 3293455))) (node (node (lf 1302679) (lf 1117018060974129252) (lf 1302679) (lf 1302679)) (node (lf 44535120437257) (lf 1035940071326974016) (lf 44535120437257) (lf 44535120437257)) (node (lf 6913024035) (lf 7231871349203642138632) (lf 6913024035) (lf 6913024035)) (node (lf 3408193) (lf 7969930285327948841008) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 9150620972045170425880) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 9371981933915436531796) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248936113) (lf 7453250294686092181516) (lf 17248936113) (lf 17248936113))) (node (node (lf 3288473609) (lf 136348502523944) (lf 3288473609) (lf 3288473609)) (node (lf 1396180759832092710) (lf 1117018059967332392) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 135254830153878) (lf 1103512760656707606) (lf 135254830153878) (lf 135254830153878)) (node (lf 1720444884563640382) (lf 6272631657866327261206) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119307280507029) (lf 1026930675263766600) (lf 119307280507029) (lf 119307280507029)) (node (lf 15235326147) (lf 1035927976698970166) (lf 15235326147) (lf 15235326147)) (node (lf 15101305037) (lf 6272523563778688778248) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 936838887815823396) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 918817891967893528) (lf 2617548835) (lf 2617548835)) (node (lf 972891882211803272) (lf 1117015860944044096) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13134568224772871192612) (lf 882806691161735176) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3424585) (lf 122058139484230) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 8191291225207982391364) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 8264961083723387158552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162629) (lf 8265123239698251857992) (lf 59928820162629) (lf 59928820162629)) (node (lf 15504023753) (lf 999873890375745544) (lf 15504023753) (lf 15504023753))) (node (node (lf 614411) (lf 9060024331) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 1026920777309929512) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 9372063007504822370404) (lf 6107603027) (lf 6107603027)) (node (lf 1108019663920054450) (lf 6051207677487115059220) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403094675) (lf 1144008872681259052) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1026915279751872556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 1103492970520854566) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 882787995034877974) (lf 3195139) (lf 3195139))) (node (node (lf 10671579283) (lf 1035944469373550603) (lf 10671579283) (lf 10671579283)) (node (lf 125907840344261) (lf 9150539923744552026166) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587343) (lf 828744803935240200) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 882796791127900198) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 8486403077401597247512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 8486457149184428113996) (lf 114912724033677) (lf 114912724033677)) (node (lf 15168258218) (lf 666609715362562060) (lf 15168258218) (lf 15168258218))) (node (node (lf 7527046280383705464964) (lf 981868290710913048) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 1008916274136809512) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 1103512759717183496) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 7231889370199221420052) (lf 2089207) (lf 2089207))) (node (node (lf 10268876933) (lf 109960223064128) (lf 10268876933) (lf 10268876933)) (node (lf 8523358271) (lf 9371864818334892130348) (lf 8523358271) (lf 8523358271)) (node (lf 52232909905947) (lf 16443179078) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 972862187813519386) (lf 3260681) (lf 3260681))) (node (node (lf 1810573) (lf 1117012563684425818) (lf 1810573) (lf 1810573)) (node (lf 98531217785703672605851654) (lf 918844280247222336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248821471) (lf 6493992579054663139336) (lf 17248821471) (lf 17248821471)) (node (lf 3359031) (lf 855785096081817648) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8265123213309972791320) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 8412697198885266473044) (lf 7449731143) (lf 7449731143)) (node (lf 17114718439) (lf 693631313126834188) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695883) (lf 112159246352424) (lf 1695883) (lf 1695883)) (node (lf 97318457409680) (lf 1117009263874179112) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002017000365523092) (lf 1103486372243030036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 893021) (lf 8781532965983954173972) (lf 893021) (lf 893021))) (node (node (lf 12282224791) (lf 136348502523968) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028272) (lf 8486529189186280128556) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810525) (lf 134704670638150) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 7969786163542802956324) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 1144039658134208523) (lf 12819095707) (lf 12819095707)) (node (lf 12101460469257547055112) (lf 1008922871206674496) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15369789603) (lf 8191102041038283653128) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 936853188446388286) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (node (lf 11068532859376786243596) (lf 94562295316520) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502259728) (lf 9150593986731289870426) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248690353) (lf 7674638245168773726220) (lf 17248690353) (lf 17248690353))) (node (node (lf 1187981) (lf 94562295316491) (lf 1187981) (lf 1187981)) (node (lf 101717107957927) (lf 1144050653250650152) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 1103473179177041956) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310388959) (lf 6494001593950499291158) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101715094462601) (lf 1117002668079775816) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 7822320307239519846454) (lf 1613893) (lf 1613893)) (node (lf 1810637) (lf 7969624018563054534664) (lf 1810637) (lf 1810637)) (node (lf 3195173) (lf 828755801064947750) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 1026904284635398168) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500754599946) (lf 1144039658134208576) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1099004218327990436) (lf 972878683709308936) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195211) (lf 999913478834339920) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 882809985267433534) (lf 90117)) (node (lf 15235080355) (lf 7379472332187444281368) (lf 15235080355) (lf 15235080355)) (node (lf 13893198019) (lf 8043699260418551283784) (lf 13893198019) (lf 13893198019)) (node (lf 65428391780423) (lf 7674701293364533772296) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 1008900880973791272) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206735) (lf 9150621008329054142554) (lf 15101206735) (lf 15101206735)) (node (lf 203417570787410) (lf 936849886958714892) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 14026940553) (lf 954857684640038923) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669479) (lf 8043600165833586163756) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769417) (lf 1103489671851704356) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153061708850118846) (lf 6494019608349008805910) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14563877013) (lf 1008918475777507404) (lf 14563877013) (lf 14563877013)) (node (lf 55530505183301) (lf 7822338321638029361206) (lf 55530505183301) (lf 55530505183301)) (node (lf 12913153249393756454942) (lf 828743704423596040) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 7969786164642314584102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597573) (lf 3440987) (lf 999917870841004102) (lf 1597573)) (node (lf 1026915284114751620) (lf 954846689523925016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 8412724213885960978504) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1876169) (lf 8781623031379431981064) (lf 1876169) (lf 1876169))) (node (node (lf 1155085) (lf 83572212170776) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 112155286831144) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 1103472077786349576) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 7674521155976508391444) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 954863185889493046) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475160) (lf 7822320301741961707564) (lf 136351858475160) (lf 136351858475160)) (node (lf 123709622493385) (lf 1103500667370799146) (lf 123709622493385) (lf 123709622493385)) (node (lf 3318163) (lf 8191327228716233981974) (lf 3318163) (lf 3318163))) (node (node (lf 1269901) (lf 1144030862041055243) (lf 1269901) (lf 1269901)) (node (lf 117111747289221) (lf 9371927874227233570870) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690018385) (lf 8191029983444245594120) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 999890383050162214) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 8265060162915189489688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990904631520952460) (lf 8486484170782192386124) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1639370194458083372) (lf 8781316788803793485836) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 253963) (lf 1035911486239457304) (lf 253963) (lf 253963)) (node (lf 35737416622125) (lf 954875276826345512) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544200348022960848916) (lf 1103489670241091596) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2039929) (lf 855785094202769428) (lf 2039929) (lf 2039929))) (node (node (lf 30238247673875) (lf 116557561364544) (lf 30238247673875) (lf 30238247673875)) (node (lf 8523341855) (lf 9150539918246993887276) (lf 8523341855) (lf 8523341855)) (node (lf 122610379350219) (lf 134706147819630) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 7674593222366639472676) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 1035951066443415563) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 1035937872303685696) (lf 44535120453701) (lf 44535120453701)) (node (lf 17248821457) (lf 7453223270889304653832) (lf 17248821457) (lf 17248821457)) (node (lf 3391803) (lf 1071957878195994672) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3473779) (lf 1105927) (lf 1105927)) (node (lf 783720904639398026) (lf 8412724187497681911832) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 8486511196778003169364) (lf 14966972619) (lf 14966972619)) (node (lf 16040911055) (lf 828752500785184780) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 125351036780551) (lf 1695903) (lf 1695903)) (node (lf 2523156) (lf 1117012562409111592) (lf 2523156) (lf 2523156)) (node (lf 14967054487) (lf 1103478675795738646) (lf 14967054487) (lf 14967054487)) (node (lf 2007261) (lf 1071938082557181972) (lf 2007261) (lf 2007261))) (node (node (lf 48929945346057) (lf 918844280247222279) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570601027) (lf 9372062976718496792620) (lf 5570601027) (lf 5570601027)) (node (lf 6510321741) (lf 1103512764146368586) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 972878685588357156) (lf 3227927) (lf 3227927))) (node (node (lf 1302681) (lf 1144040758250029158) (lf 1302681) (lf 1302681)) (node (lf 14564270277) (lf 1008926169741606976) (lf 14564270277) (lf 14564270277)) (node (lf 1876069) (lf 7010555456314998652936) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 936856486981271620) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286727) (lf 3244369) (lf 972881979022819390) (lf 286727)) (node (lf 2751766563) (lf 8264916047727113371672) (lf 2751766563) (lf 2751766563)) (node (lf 1679437) (lf 9371864833728054919240) (lf 1679437) (lf 1679437)) (node (lf 13208400238163494748198) (lf 7674728314962298044424) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 900799099506311300) (lf 3359103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846773498580123812) (lf 1144008871808172072) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027432081) (lf 9150612004428334268512) (lf 14027432081) (lf 14027432081)) (node (lf 2007219) (lf 7453340366678639755276) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 1026915282369413164) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 9150404810258172526636) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210304249880) (lf 1103500666968145956) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2105599) (lf 855785094336987158) (lf 2105599) (lf 2105599))) (node (node (lf 14563877001) (lf 1117004867103031372) (lf 14563877001) (lf 14563877001)) (node (lf 97926681079912863791333380) (lf 8486421108292781178934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321423) (lf 7674512142180183867400) (lf 15101321423) (lf 15101321423)) (node (lf 3408169) (lf 909828290939273254) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1204363) (lf 3277151) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1035911484024553496) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 9371972920119112007752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040878283) (lf 6051198665889813790732) (lf 16040878283) (lf 16040878283))) (node (node (lf 9887797121270128132100) (lf 83571943931928) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879702699) (lf 125351036977192) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 1103486371437723656) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 7674584206371291693076) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 1026920779659116598) (lf 1220629) (lf 1220629)) (node (lf 21072691242) (lf 8486403088396713525292) (lf 21072691242) (lf 21072691242)) (node (lf 136903762026649) (lf 134701986136112) (lf 136903762026649) (lf 136903762026649)) (node (lf 3449251) (lf 855785094605422618) (lf 3449251) (lf 3449251))) (node (node (lf 12684845205) (lf 1026940568519524363) (lf 12684845205) (lf 12684845205)) (node (lf 7822338331541218279556) (lf 9371954895824997842998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457315920) (lf 828747002958528520) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 7969786166841337839658) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 9371864807339775852568) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 9371954907919625748556) (lf 5436465223) (lf 5436465223)) (node (lf 1648378493358686254) (lf 675616914617319436) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187979) (lf 100064618266664) (lf 1187979) (lf 1187979)) (node (lf 35737416605713) (lf 1035940071326973992) (lf 35737416605713) (lf 35737416605713)) (node (lf 117112149942421) (lf 1103500665357533196) (lf 117112149942421) (lf 117112149942421)) (node (lf 25233924184) (lf 936849887495585812) (lf 25233924184) (lf 25233924184))) (node (node (lf 10256632912558071889926) (lf 123154631229504) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 139650796011694) (lf 8486484153190006341676) (lf 139650796011694) (lf 139650796011694)) (node (lf 122610245001371) (lf 1103500668712976446) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 7010528450110397169700) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 1144037459715145824) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 981896874993221696) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778806339) (lf 6494001586253917896712) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 936845484885590064) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 8486529178191163850776) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 9150611997831264501844) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958097) (lf 747674508655378444) (lf 1958097) (lf 1958097))) (node (node (lf 1140957193) (lf 126450682626055) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 1117015860944044072) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060287918230) (lf 1103492969447112726) (lf 122060287918230) (lf 122060287918230)) (node (lf 2089087) (lf 8781587009179482718228) (lf 2089087) (lf 2089087))) (node (node (lf 10268893333) (lf 981894678989979720) (lf 10268893333) (lf 10268893333)) (node (lf 97322144410151951708749891) (lf 981884780365217846) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832853197) (lf 5460866824533992112136) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 7969849213937586257956) (lf 3408153) (lf 3408153))) (node (node (lf 1843345) (lf 774702701744554008) (lf 1843345) (lf 1843345)) (node (lf 119311039013001) (lf 1144034160575987776) (lf 119311039013001) (lf 119311039013001)) (node (lf 1603340847750594628) (lf 7969786148149640167432) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3293511) (lf 111063023042630) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 999906875724578884) (lf 286739)) (node (lf 6778331173) (lf 9371720692151699734552) (lf 6778331173) (lf 6778331173)) (node (lf 42336231399437) (lf 8486457146985404858440) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365720846502) (lf 909801896486158344) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 3506559) (lf 106507) (lf 106507)) (node (lf 846773498580074636) (lf 954863182198259752) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101206673) (lf 9372063005305799114848) (lf 15101206673) (lf 15101206673)) (node (lf 1859795) (lf 936825693676290060) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 954857684640202796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 1103486373450989606) (lf 16711885013) (lf 16711885013)) (node (lf 2105569) (lf 972878684648833046) (lf 2105569) (lf 2105569))) (node (node (lf 6107160603) (lf 1026937269984591883) (lf 6107160603) (lf 6107160603)) (node (lf 117111747289283) (lf 8265096208204882935862) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967070927) (lf 6051207670890045292552) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 1071957877524906022) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 8043681219631762702360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849541) (lf 8043735291414593568844) (lf 121509793849541) (lf 121509793849541)) (node (lf 15973761226) (lf 828743704692031500) (lf 15973761226) (lf 15973761226))) (node (node (lf 11610988677) (lf 918817895927611416) (lf 11610988677) (lf 11610988677)) (node (lf 11745452199) (lf 918844280247222312) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369429) (lf 1103496267042521096) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040055) (lf 7231871355800711905300) (lf 2040055) (lf 2040055))) (node (node (lf 10182981044251920580612) (lf 1116992772475125814) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548461) (lf 8043699245025388494892) (lf 1548461) (lf 1548461)) (node (lf 9150593986187708924056) (lf 1103503966308384816) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3178761) (lf 972878684917268506) (lf 3178761) (lf 3178761))) (node (node (lf 1548437) (lf 1035947770391609434) (lf 1548437) (lf 1548437)) (node (lf 8412670172896167501956) (lf 9150620988537844842550) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025179345) (lf 8191047997842755108872) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473717) (lf 972878685991010346) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (node (lf 1333088032240467976) (lf 8486457120597125791768) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6375989323) (lf 9371981929517390020684) (lf 6375989323) (lf 6375989323)) (node (lf 2089199) (lf 828747003226963980) (lf 2089199) (lf 2089199))) (node (node (lf 1695889) (lf 4295294987) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 1008922871206674472) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406084) (lf 1103473178103300116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249018041) (lf 882786895523250196) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893331) (lf 125353654517824) (lf 10268893331) (lf 10268893331)) (node (lf 1144019320927797406) (lf 8486511174787770613804) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 999920078253801626) (lf 1103503967650562116) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 792723699068698660) (lf 3326223) (lf 3326223))) (node (node (lf 1564831) (lf 1117018059967332363) (lf 1564831) (lf 1564831)) (node (lf 48933166948361) (lf 1117004865827602496) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504023779) (lf 747672309632122888) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 882809992917844030) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 9371981900930087698456) (lf 59926672416805) (lf 59926672416805)) (node (lf 101553310987325458780586000) (lf 9372062998708729348180) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105553) (lf 7969759128750899150860) (lf 2105553) (lf 2105553))) (node (node (lf 5435957257) (lf 136347495235595) (lf 5435957257) (lf 5435957257)) (node (lf 1396180759832092694) (lf 1144039658134208552) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 135254830104726) (lf 134702523695130) (lf 135254830104726) (lf 135254830104726)) (node (lf 1720444884563509310) (lf 6493992586751244533782) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10268893321) (lf 1035937874518523976) (lf 10268893321) (lf 10268893321)) (node (lf 14161633475) (lf 1116992771199598646) (lf 14161633475) (lf 14161633475)) (node (lf 1843421) (lf 6493884492663606050824) (lf 1843421) (lf 1843421)) (node (lf 3195163) (lf 972867685371658276) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 954846689523728408) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1144037459110920256) (lf 1663051) (lf 1663051)) (node (lf 1603340847750348836) (lf 101164197134344) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3457353) (lf 130854232637510) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 8191327254005001420868) (lf 1106053)) (node (lf 125905692565667) (lf 8412535036313332006936) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 8412697192288196706376) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040039) (lf 7969903241739952013320) (lf 2040039) (lf 2040039))) (node (node (lf 1155211) (lf 100064618266635) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 1035927976698888232) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 9372063008604333998182) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 6124994653782087483412) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 100064618348598) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 1035922479140831276) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272217) (lf 1103496269055787046) (lf 15101272217) (lf 15101272217)) (node (lf 3227907) (lf 7969876227838769135638) (lf 3227907) (lf 3227907))) (node (node (lf 14698143899) (lf 1035944471856726100) (lf 14698143899) (lf 14698143899)) (node (lf 112713432342661) (lf 9371900852629469298742) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587295) (lf 7231799291609604079624) (lf 17114587295) (lf 17114587295)) (node (lf 3326251) (lf 7674728331454972461094) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 9150485864056349065240) (lf 100617059360931) (lf 100617059360931)) (node (lf 121510062301325) (lf 9150539935839179931724) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857051963562) (lf 7453151215494289850380) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 139275) (lf 1008889888475185176) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 1026930672914726952) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1103463281961631756) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783927) (lf 828759098391920660) (lf 17114783927) (lf 17114783927))) (node (node (lf 14295441557) (lf 112155286831115) (lf 14295441557) (lf 14295441557)) (node (lf 69823350956087) (lf 8043735273822407524396) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909840411) (lf 134703731900490) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 6494001601647080685604) (lf 3293449) (lf 3293449))) (node (node (lf 12684796045) (lf 1144034160575987723) (lf 12684796045) (lf 12684796045)) (node (lf 12027736542807803314182) (lf 954873077803057216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101305049) (lf 828752500516749320) (lf 15101305049) (lf 15101305049)) (node (lf 3408183) (lf 882806693846089776) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 8412697165899917639704) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 8486484175180238897236) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 7453178237092054122508) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302663) (lf 116557292929064) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 1144030862041055272) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834291348) (lf 1103489670777962516) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25502253148) (lf 909808493555925012) (lf 25502253148) (lf 25502253148))) (node (node (lf 6715326495144419672198) (lf 136347495432203) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 21475369008) (lf 9150611975841031946284) (lf 21475369008) (lf 21475369008)) (node (lf 6510321755) (lf 134705073340486) (lf 6510321755) (lf 6510321755)) (node (lf 3277077) (lf 855785095276511268) (lf 3277077) (lf 3277077))) (node (node (lf 14966579355) (lf 1144039659006836836) (lf 14966579355) (lf 14966579355)) (node (lf 12101460473106039078920) (lf 1026937269984591936) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1892579) (lf 6494019600652427411464) (lf 1892579) (lf 1892579)) (node (lf 3457347) (lf 972881985465417790) (lf 3457347) (lf 3457347)))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292645) (lf 900814488306286632) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632368042000) (lf 9371954915616207143002) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140753461969072) (lf 7969786150348663422988) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 11879456909) (lf 900814488306286599) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 819749694476828716) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 1103475378200330276) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310388927) (lf 828753600967917590) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 119307280507017) (lf 1144024265575612488) (lf 119307280507017) (lf 119307280507017)) (node (lf 46734143692867) (lf 8265042165009354391606) (lf 46734143692867) (lf 46734143692867)) (node (lf 1826911) (lf 5534689829625983565832) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 7969759143044550311974) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 1035911484024356888) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 1117019159478976576) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892455) (lf 999900281473581064) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 1071971072872398928) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 7674728344649111994430) (lf 155653)) (node (lf 12013887651) (lf 7527046284777389129752) (lf 12013887651) (lf 12013887651)) (node (lf 14698537163) (lf 8265060189303468556360) (lf 14698537163) (lf 14698537163)) (node (lf 61029808136231) (lf 7969849198544423469064) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 79791760605869320014209030) (lf 3473789) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103915728511141) (lf 1026915279751708712) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556937) (lf 9371981937213971415130) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023669) (lf 972878683977744396) (lf 2023669) (lf 2023669))) (node (node (lf 1450129) (lf 954857688331354156) (lf 1450129) (lf 1450129)) (node (lf 105015642841255) (lf 8264961094718503436332) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287234073) (lf 134701180829732) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153061708849987774) (lf 828759098526138390) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 119307280490633) (lf 1035940071326973963) (lf 119307280490633) (lf 119307280490633)) (node (lf 55531042054213) (lf 8043699250522946633782) (lf 55531042054213) (lf 55531042054213)) (node (lf 12913288357382577569822) (lf 7231790284410349322248) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260711) (lf 855785095410728998) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3473755) (lf 8781623070961850581072) (lf 1204359)) (node (lf 125355399856260) (lf 981868287690801176) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344237589254090412032012) (lf 9150593976835685220424) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16711983305) (lf 8781650052977196253192) (lf 16711983305) (lf 16711983305))) (node (node (lf 9887652990688889487364) (lf 774702707851493400) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243495) (lf 116553870213160) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 1103473177297993736) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 693635711173345300) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 1008906381149601846) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475160) (lf 8043681230626878980140) (lf 136351858475160) (lf 136351858475160)) (node (lf 136904298930389) (lf 134702523875376) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326211) (lf 8781623039076013375510) (lf 3326211) (lf 3326211))) (node (node (lf 1548443) (lf 1008926172358901850) (lf 1548443) (lf 1548443)) (node (lf 125907840311429) (lf 8412724203990356328502) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517712) (lf 6051225685288554807304) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 7969930279830390702118) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652230) (lf 8412634115505134338072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 990906280989720716) (lf 9150566957436944203852) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 1035911484024225803) (lf 385055) (lf 385055)) (node (lf 35737416622121) (lf 981896874993221672) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544200349672429617172) (lf 134699570216972) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 206716307161176) (lf 882806691967041556) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 30238650343447) (lf 119856096297024) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200551833775) (lf 9371900847131911159852) (lf 140200551833775) (lf 140200551833775)) (node (lf 121510733439179) (lf 1103489673596534846) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293453) (lf 7969741127546529169444) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 1035951068926492768) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 1117002666804314176) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746397716005191888) (lf 7674584199774221926408) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440955) (lf 7969849220534656024624) (lf 3440955) (lf 3440955)))) (node (node (node (lf 73735) (lf 3506547) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 8486511163792654336024) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 738667309400621068) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 125353386082344) (lf 1695919) (lf 1695919)) (node (lf 20669825044) (lf 1144034160575987752) (lf 20669825044) (lf 20669825044)) (node (lf 14967005335) (lf 134702523662358) (lf 14967005335) (lf 14967005335)) (node (lf 2007229) (lf 7674755343157132083220) (lf 2007229) (lf 2007229))) (node (node (lf 48929945329673) (lf 918844284475113544) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033746499) (lf 900819985864589366) (lf 5033746499) (lf 5033746499)) (node (lf 6241820749) (lf 1103500669920936016) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 999900283352629284) (lf 3277079) (lf 3277079))) (node (node (lf 1843359) (lf 1144040757645852683) (lf 1843359) (lf 1843359)) (node (lf 119310502109321) (lf 1026940568519524416) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930162520133) (lf 7231916385199915925512) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211591) (lf 972885284000301124) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3293521) (lf 7969930293024530235454) (lf 155659)) (node (lf 3020234789) (lf 8412490000317058220056) (lf 3020234789) (lf 3020234789)) (node (lf 44535388921925) (lf 8043735289215570313288) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504007335) (lf 7969876220142187741192) (lf 15504007335) (lf 15504007335))) (node (node (lf 900803497552822404) (lf 3383707) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 792728653582860428) (lf 100059853537320) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206729) (lf 9371972933313251541088) (lf 15101206729) (lf 15101206729)) (node (lf 2023651) (lf 882782497476739084) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1035922479140667403) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 9371765739143089799212) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900403601361141784) (lf 1103503965503078436) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17249067233) (lf 882806692101259286) (lf 17249067233) (lf 17249067233))) (node (node (lf 14564139161) (lf 1008922873824018516) (lf 14564139161) (lf 14564139161)) (node (lf 97926681115941660810297348) (lf 9150503894947532996662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114603743) (lf 7969660047360073564168) (lf 17114603743) (lf 17114603743)) (node (lf 3457321) (lf 936849888703545382) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 1116976278525181976) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082885) (lf 9150620998433449492552) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040878251) (lf 6124985642184786214924) (lf 16040878251) (lf 16040878251))) (node (node (lf 11611021453) (lf 83567178874891) (lf 11611021453) (lf 11611021453)) (node (lf 11879702695) (lf 126450682822696) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 1103489669972656136) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7969732111551181389844) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704425491) (lf 1026920777309929483) (lf 5704425491) (lf 5704425491)) (node (lf 21072691226) (lf 9150485875051465343020) (lf 21072691226) (lf 21072691226)) (node (lf 136904298930377) (lf 1103492971191943216) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 101165405093914) (lf 3514795) (lf 3514795))) (node (node (lf 12684845197) (lf 1026940571136852058) (lf 12684845197) (lf 12684845197)) (node (lf 8412634141899923931268) (lf 8486529194683838267446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401323098192) (lf 7231817306008113594376) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375413) (lf 855785095679164458) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3539303) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 8043735262827291246616) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 9150611993433217990732) (lf 6376005711) (lf 6376005711)) (node (lf 1648386740299874350) (lf 7969669056758351577100) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1187975) (lf 100059182333963) (lf 1187975) (lf 1187975)) (node (lf 35737416572945) (lf 1117004865827602472) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510599237829) (lf 1103464382010146836) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130777) (lf 972878684514615316) (lf 16712130777) (lf 16712130777))) (node (node (lf 10256632915856673923078) (lf 125351036977159) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 139650796011678) (lf 9150566939844758159404) (lf 139650796011678) (lf 139650796011678)) (node (lf 120410684874907) (lf 134703328313412) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 7969759141945038684196) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 1035953267681312868) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 1008918473160097856) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778806307) (lf 828753600028393480) (lf 6778806307) (lf 6778806307)) (node (lf 3350935) (lf 972874282441424944) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 3408249) (lf 1122439) (lf 1122439)) (node (lf 59926403964965) (lf 9150611964845915668504) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 9371972926716181774420) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958065) (lf 7453232280287582666764) (lf 1958065) (lf 1958065))) (node (node (lf 3288473613) (lf 126452897726504) (lf 3288473613) (lf 3288473613)) (node (lf 65425170161703) (lf 1144037459110920232) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568621060246) (lf 1103496267982045206) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 69826438225983) (lf 8191327227616722354196) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84122774184073) (lf 1008916276754251848) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624713411) (lf 1008906378532094006) (lf 13624713411) (lf 13624713411)) (node (lf 1810651) (lf 6051162634893771505672) (lf 1810651) (lf 1810651)) (node (lf 3424537) (lf 882795691616272420) (lf 3424537) (lf 3424537))) (node (node (lf 123155906756752) (lf 83567179005976) (lf 123155906756752) (lf 123155906756752)) (node (lf 14027399305) (lf 1026943867054456896) (lf 14027399305) (lf 14027399305)) (node (lf 1603340847750594596) (lf 8781442887394336833544) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3342663) (lf 114361557975110) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 7969903274725300846660) (lf 548883)) (node (lf 6778363941) (lf 7379517368183718068248) (lf 6778363941) (lf 6778363941)) (node (lf 59928551710733) (lf 9150539933640156676168) (lf 59928551710733) (lf 59928551710733)) (node (lf 1892581) (lf 936823494653034504) (lf 1892581) (lf 1892581))) (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 981884780365135912) (lf 1433647) (lf 1433647)) (node (lf 8265082710607389065360) (lf 9150621013826612281444) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 972854491232124940) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 1116987274916986924) (lf 5570224147) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 981879282807078956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368537) (lf 1103489671985922086) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 1071957876451164182) (lf 3162371) (lf 3162371))) (node (node (lf 6107127827) (lf 1026937272601968724) (lf 6107127827) (lf 6107127827)) (node (lf 125908377182403) (lf 8412670160794827784246) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114587355) (lf 6124994647185017716744) (lf 17114587355) (lf 17114587355)) (node (lf 3244331) (lf 7231979452087373643814) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 8265042148516679974936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 8265096220299510841420) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973761194) (lf 7010429357724455305228) (lf 15973761194) (lf 15973761194))) (node (node (lf 13758472325) (lf 954846692946640920) (lf 13758472325) (lf 13758472325)) (node (lf 12819226795) (lf 954873077803057192) (lf 12819226795) (lf 12819226795)) (node (lf 51132995625029) (lf 1103500665089097736) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 747678906701889556) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876947) (lf 1144014369970962486) (lf 10268876947) (lf 10268876947)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 134702926594110) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 882790194058133530) (lf 3211529) (lf 3211529))) (node (node (lf 1810581) (lf 1117012563415990362) (lf 1810581) (lf 1810581)) (node (lf 56630151028807) (lf 9371981917422762115126) (lf 56630151028807) (lf 56630151028807)) (node (lf 15101321433) (lf 6125057697579801018376) (lf 15101321433) (lf 15101321433)) (node (lf 3506485) (lf 7969849217236121141290) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732508168) (lf 9150539907251877609496) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7449731147) (lf 9372062994310682837068) (lf 7449731147) (lf 7449731147)) (node (lf 1958095) (lf 7010456379322219577356) (lf 1958095) (lf 1958095))) (node (node (lf 1302667) (lf 109960223064104) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 1026937269984591912) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 1103475377126588436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16711884985) (lf 7453367392674450538516) (lf 16711884985) (lf 16711884985))) (node (node (lf 12282175639) (lf 126452897726528) (lf 12282175639) (lf 12282175639)) (node (lf 175926223028272) (lf 9150593961442522431532) (lf 175926223028272) (lf 175926223028272)) (node (lf 990912328639266970) (lf 1103512763743715396) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178773) (lf 7453277329477995986980) (lf 3178773) (lf 3178773))) (node (node (lf 1826975) (lf 1117018061242564708) (lf 1826975) (lf 1826975)) (node (lf 48933703852041) (lf 1144026463994478656) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876195) (lf 7674593206973476683784) (lf 1876195) (lf 1876195)) (node (lf 3506497) (lf 104465953243198) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541129293829) (lf 3506553) (lf 22541129293829) (lf 22541129293829)) (node (lf 11068532859376786292772) (lf 9372062965723380514840) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396576851988690042896) (lf 8412724223781565628506) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105521) (lf 828759097855049740) (lf 2105521) (lf 2105521))) (node (node (lf 5436219409) (lf 136348770959400) (lf 5436219409) (lf 5436219409)) (node (lf 1396180759362191382) (lf 1117019159478976552) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1777753) (lf 1103489671180615706) (lf 1777753) (lf 1777753)) (node (lf 1720444884026638398) (lf 738672806958759958) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12416393367) (lf 1035937872303685643) (lf 12416393367) (lf 12416393367)) (node (lf 15235375299) (lf 1144014369366474806) (lf 15235375299) (lf 15235375299)) (node (lf 14832804045) (lf 828739306377019400) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 7969930278730879074340) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 981868287690604568) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 1035953265466703936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15369789637) (lf 909828288926007304) (lf 15369789637) (lf 15369789637)) (node (lf 3490121) (lf 936859785516154954) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 8781623064364780814404) (lf 1138821)) (node (lf 125905692565637) (lf 9150404799263056248856) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132727140365) (lf 8486484168583169130568) (lf 51132727140365) (lf 51132727140365)) (node (lf 1892553) (lf 7969930263337716285448) (lf 1892553) (lf 1892553))) (node (node (lf 1269899) (lf 112159246352395) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 1116992771199516712) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 1103458883646619656) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 828744804740546580) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 900819990092513334) (lf 14161191059) (lf 14161191059)) (node (lf 12416630936) (lf 1116987273641459756) (lf 12416630936) (lf 12416630936)) (node (lf 16711885001) (lf 1103500667102363686) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 936831191234428950) (lf 3252619) (lf 3252619))) (node (node (lf 14698111123) (lf 1117009264881107028) (lf 14698111123) (lf 14698111123)) (node (lf 125908377215173) (lf 8265123229802647207990) (lf 125908377215173) (lf 125908377215173)) (node (lf 9371954918371161129118) (lf 675614715594063880) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375405) (lf 7969876236634862157862) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409359877) (lf 3375461) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 9371846792941266337816) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793800333) (lf 9371900864724097204300) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 7674512144379207122956) (lf 7315693645) (lf 7315693645))) (node (node (lf 139271) (lf 1008889888743620632) (lf 139271) (lf 139271)) (node (lf 16040583343) (lf 1035937872303685672) (lf 16040583343) (lf 16040583343)) (node (lf 12544200349672429731908) (lf 1103472078054785036) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023655) (lf 7231916391796985692180) (lf 2023655) (lf 2023655))) (node (node (lf 14295408773) (lf 112159514787904) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956079) (lf 8265096202707324796972) (lf 69823350956079) (lf 69823350956079)) (node (lf 12765570287955625001034) (lf 134704134553680) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326217) (lf 828753601907441700) (lf 3326217) (lf 3326217))) (node (node (lf 14832279693) (lf 1026943869403299936) (lf 14832279693) (lf 14832279693)) (node (lf 12027736546106405347334) (lf 981894675969933376) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15101305041) (lf 7010501413119470108680) (lf 15101305041) (lf 15101305041)) (node (lf 3424567) (lf 101166881488944) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 8486484142194890063896) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 9150566961834990714964) (lf 14027448523) (lf 14027448523)) (node (lf 17114718415) (lf 8191048000041778364428) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433735) (lf 116553870016523) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 1008926169741606952) (lf 12282388627) (lf 12282388627)) (node (lf 14967054547) (lf 134700107087892) (lf 14967054547) (lf 14967054547)) (node (lf 2105589) (lf 936830091722801172) (lf 2105589) (lf 2105589))) (node (node (lf 1253401) (lf 136348770959424) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 9371972904725949218860) (lf 1597507) (lf 1597507)) (node (lf 6241869909) (lf 134706147213382) (lf 6241869909) (lf 6241869909)) (node (lf 3326229) (lf 882806693040783396) (lf 3326229) (lf 3326229))) (node (node (lf 12819095703) (lf 1117019160485757030) (lf 12819095703) (lf 12819095703)) (node (lf 119311039013061) (lf 1035944469373550656) (lf 119311039013061) (lf 119311039013061)) (node (lf 15504007331) (lf 828755799051681800) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 999903583229689918) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915728511147) (lf 918828887084204072) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448525) (lf 8486529214475047567450) (lf 14027448525) (lf 14027448525)) (node (lf 974947) (lf 855785093665898508) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 900814492534374444) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 7379517379178834346028) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 1103478676735262756) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310257855) (lf 7010510428015306260502) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 119309428007063) (lf 1144024264971190283) (lf 119309428007063) (lf 119309428007063)) (node (lf 55530236715075) (lf 8412616117599299239990) (lf 55530236715075) (lf 55530236715075)) (node (lf 69825498701915) (lf 6051198663690790535176) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 828759099599880230) (lf 3309861) (lf 3309861))) (node (node (lf 15235063971) (lf 1116976278524985368) (lf 15235063971) (lf 15235063971)) (node (lf 13893214411) (lf 1144040757645852736) (lf 13893214411) (lf 13893214411)) (node (lf 61029808365639) (lf 1071957875511640072) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293515) (lf 999917876880851032) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 7969876249829001691198) (lf 286725)) (node (lf 15235113123) (lf 7822194189957278826520) (lf 15235113123) (lf 15235113123)) (node (lf 14698504387) (lf 8412634141893413404744) (lf 14698504387) (lf 14698504387)) (node (lf 65427854647335) (lf 8191210127429340741640) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 684626317392527492) (lf 3506557) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390243469) (lf 1035922479140667432) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432137) (lf 9372063002007264231514) (lf 14027432137) (lf 14027432137)) (node (lf 2007267) (lf 1071957875780075532) (lf 2007267) (lf 2007267))) (node (node (lf 1712273) (lf 981879286095626284) (lf 1712273) (lf 1712273)) (node (lf 105015642841239) (lf 8412535047308448284716) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769369) (lf 1103492970386636836) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153061708313116862) (lf 792716002487304214) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 119309428007061) (lf 1117004866834595916) (lf 119309428007061) (lf 119309428007061)) (node (lf 55531042086981) (lf 8265060179407863906358) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321435) (lf 666607516339306504) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 882806693175001126) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 1008889885857677336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 9371954905720602493000) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2040009) (lf 5534689831825006821388) (lf 2040009) (lf 2040009))) (node (node (lf 9887797105876965343236) (lf 774702701744422923) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449468967) (lf 119852807749672) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 1103478674856214536) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 828752501322055700) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1008906378532012043) (lf 14161240211) (lf 14161240211)) (node (lf 16644513944) (lf 8265042159511796252716) (lf 16644513944) (lf 16644513944)) (node (lf 123709622493337) (lf 1103486374122078256) (lf 123709622493337) (lf 123709622493337)) (node (lf 3350935) (lf 828753601236353050) (lf 3350935) (lf 3350935))) (node (node (lf 1810587) (lf 1008926169741606923) (lf 1810587) (lf 1810587)) (node (lf 125908377182341) (lf 8486511180285328752694) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348696) (lf 6125012661583527231496) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 8781623047872106397734) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 8486421091800106762264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 8412724216084984234060) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 6272568601973985820684) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647199) (lf 1116976279532273688) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 1008918473160097832) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530437) (lf 1103492968776024076) (lf 119311307530437) (lf 119311307530437)) (node (lf 25233924214) (lf 101165002440724) (lf 25233924214) (lf 25233924214))) (node (node (lf 84022336846697872777953286) (lf 123154362794048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551833759) (lf 8265123224305089069100) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245066955) (lf 134702925660222) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 6494019616045590200356) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 1117015861950873696) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 1144024264971190336) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859683) (lf 7969732104954111623176) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 882802288686039088) (lf 3473723) (lf 3473723)))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 9150593950447406153752) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 9371954912317672259668) (lf 16040845519) (lf 16040845519)) (node (lf 17114718415) (lf 7969732107153134878732) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842271574581133446) (lf 125351036780555) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 20669825044) (lf 1026943867054456872) (lf 20669825044) (lf 20669825044)) (node (lf 16577716375) (lf 1103489670912180246) (lf 16577716375) (lf 16577716375)) (node (lf 1810621) (lf 7969930269934786052116) (lf 1810621) (lf 1810621))) (node (node (lf 1261056275853262868) (lf 954873081225707592) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 5570617411) (lf 918834384642506806) (lf 5570617411) (lf 5570617411)) (node (lf 15101305051) (lf 1103503968455868496) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 1071957877390688292) (lf 3293463) (lf 3293463))) (node (node (lf 1253521) (lf 1144050653854679160) (lf 1253521) (lf 1253521)) (node (lf 13490495625) (lf 1035947767908483136) (lf 13490495625) (lf 13490495625)) (node (lf 59930162520101) (lf 792708305905909768) (lf 59930162520101) (lf 59930162520101)) (node (lf 3227975) (lf 999906881764573252) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 936856480001867844) (lf 286731)) (node (lf 55528357437477) (lf 8486276976612030644248) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928820162635) (lf 8265096218100487585864) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911015) (lf 8191237149027105013768) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803498022609030) (lf 3408255) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 846773498580123788) (lf 900819985864507432) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123709085524113) (lf 9150621011627589025888) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023635) (lf 7969876222341210996748) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1116987273641295879) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 900814488306450476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 1103478676869480486) (lf 15101272277) (lf 15101272277)) (node (lf 2105593) (lf 101165136658454) (lf 2105593) (lf 2105593))) (node (node (lf 7969822186296669536392) (lf 1008922874092453972) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 112713432342723) (lf 9371864823832450269238) (lf 112713432342723) (lf 112713432342723)) (node (lf 140202833862863) (lf 8191020976244990836744) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522857) (lf 972878685722574886) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597579) (lf 3342687) (lf 1597579) (lf 1597579)) (node (lf 56628540137507) (lf 7527172385566955733016) (lf 56628540137507) (lf 56628540137507)) (node (lf 121510062301387) (lf 9371981927318366765128) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040681643) (lf 6272559594774731063308) (lf 16040681643) (lf 16040681643))) (node (node (lf 13758505101) (lf 900803497418096664) (lf 13758505101) (lf 13758505101)) (node (lf 12819243183) (lf 136347495432232) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 134699301781512) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 828753600833699860) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704458261) (lf 1035927978913873974) (lf 5704458261) (lf 5704458261)) (node (lf 172627486654490) (lf 9371846803936382615596) (lf 172627486654490) (lf 172627486654490)) (node (lf 123709622395033) (lf 1103496269726875696) (lf 123709622395033) (lf 123709622395033)) (node (lf 3547567) (lf 909828290133966874) (lf 3547567) (lf 3547567))) (node (node (lf 14832328845) (lf 1035947770123173978) (lf 14832328845) (lf 14832328845)) (node (lf 8412670170696942895236) (lf 9150611981338590085174) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025212121) (lf 693629114103578632) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391797) (lf 101166478835754) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 8265096191712208519192) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 9371972922318135263308) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 6125012663782550487052) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302673) (lf 100064886702120) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 1144026463994478632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307415701) (lf 1103466581033435156) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130745) (lf 1071957876316946452) (lf 16712130745) (lf 16712130745))) (node (node (lf 10256632915856606773254) (lf 125353386082368) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 139650795946142) (lf 9371927868729675431980) (lf 139650795946142) (lf 139650795946142)) (node (lf 999920078253867210) (lf 1103496271069052996) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 828759099465662500) (lf 3260687) (lf 3260687))) (node (node (lf 1302683) (lf 1035953265466703883) (lf 1302683) (lf 1302683)) (node (lf 48933703852101) (lf 1026932871938015296) (lf 48933703852101) (lf 48933703852101)) (node (lf 6913024067) (lf 7010510420318724866056) (lf 6913024067) (lf 6913024067)) (node (lf 3375425) (lf 999895880608301104) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 59926403964941) (lf 9371972893730832941080) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388905489) (lf 9150621005030519259220) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248936145) (lf 828755799320117260) (lf 17248936145) (lf 17248936145))) (node (node (lf 5435957261) (lf 126450682626059) (lf 5435957261) (lf 5435957261)) (node (lf 1396149973036613654) (lf 1035953265466703912) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 135254427451542) (lf 1103500666028621846) (lf 135254427451542) (lf 135254427451542)) (node (lf 1720444884563640414) (lf 6125057705276382412822) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101715094462613) (lf 1008916274136809483) (lf 101715094462613) (lf 101715094462613)) (node (lf 14161584323) (lf 1026920777310011446) (lf 14161584323) (lf 14161584323)) (node (lf 15101305045) (lf 6124949611188743929864) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 7969876235535350530084) (lf 3490073) (lf 3490073))) (node (node (lf 1335331) (lf 900803493189976088) (lf 1335331) (lf 1335331)) (node (lf 14564270217) (lf 1035951066443415616) (lf 14564270217) (lf 14564270217)) (node (lf 1603336999258325028) (lf 855785093397463048) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408201) (lf 118759604551750) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 7969930296323065118788) (lf 548899)) (node (lf 6778298373) (lf 8043600154838469885976) (lf 6778298373) (lf 6778298373)) (node (lf 51132727140421) (lf 9371900862525073948744) (lf 51132727140421) (lf 51132727140421)) (node (lf 16711999717) (lf 972852292208869384) (lf 16711999717) (lf 16711999717))) (node (node (lf 352267) (lf 83571943604235) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 1008906378532012072) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 9371981942711529554020) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 8781559983183671934988) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1144008871808172043) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1008900880973955116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 134701315047462) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 855766397270605846) (lf 3187075) (lf 3187075))) (node (node (lf 10404368998033136959498) (lf 1035944471588290644) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111747322053) (lf 8486457137089800208438) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 6493929528659879837704) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 7969849215037097885734) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 8412616101106624823320) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301381) (lf 8412670172889455689804) (lf 121510062301381) (lf 121510062301381)) (node (lf 15973564586) (lf 7231790286609372577804) (lf 15973564586) (lf 15973564586))) (node (node (lf 13758734477) (lf 981868287690473479) (lf 13758734477) (lf 13758734477)) (node (lf 16040452267) (lf 981894675969933352) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 1103503963624030216) (lf 51132995624981) (lf 51132995624981)) (node (lf 17114783975) (lf 7674593213570546450452) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408787) (lf 1144014369366392843) (lf 14295408787) (lf 14295408787)) (node (lf 4362592311) (lf 9150503889449974857772) (lf 4362592311) (lf 4362592311)) (node (lf 52233044189211) (lf 134703329247300) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227913) (lf 936833390257684506) (lf 3227913) (lf 3227913))) (node (node (lf 1548429) (lf 1117012562409111563) (lf 1548429) (lf 1548429)) (node (lf 12027628456416746422278) (lf 9372062982216054931510) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15101321425) (lf 6272631650169745866760) (lf 15101321425) (lf 15101321425)) (node (lf 3522869) (lf 972870983906541610) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 1333091880732491784) (lf 9371900836136794882072) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6375989319) (lf 8265123246295321624660) (lf 6375989319) (lf 6375989319)) (node (lf 1958063) (lf 7231817308207136849932) (lf 1958063) (lf 1958063))) (node (node (lf 1433739) (lf 109960491499560) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 1035944469373550632) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 134702523645972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445854497302812229816) (lf 7674728321559367811092) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282159251) (lf 126453166161984) (lf 12282159251) (lf 12282159251)) (node (lf 21475369022) (lf 9371954890327439704108) (lf 21475369022) (lf 21475369022)) (node (lf 999919527894007962) (lf 134704133701702) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195157) (lf 7674638258362913259556) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 1144039658134208519) (lf 10671579287) (lf 10671579287)) (node (lf 12101460473106039095364) (lf 981901273039798336) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15369789635) (lf 7969741112153366380552) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 909831590682116158) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541666164741) (lf 3539321) (lf 22541666164741) (lf 22541666164741)) (node (lf 11068532857727317475340) (lf 819749693805658152) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502292496) (lf 8486511200076538052698) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1712305) (lf 792710504929165324) (lf 1712305) (lf 1712305))) (node (node (lf 9731940489) (lf 139646432772107) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091763) (lf 1144040757645852712) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332425) (lf 1103492969715548186) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358756543) (lf 7969732112650693017622) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14563877015) (lf 1117002667811340360) (lf 14563877015) (lf 14563877015)) (node (lf 1017928978064244931) (lf 7527172402059630149686) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1810645) (lf 630578719320277000) (lf 1810645) (lf 1810645)) (node (lf 3178789) (lf 8781623046772594769956) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 1008889885857480728) (lf 11208532131) (lf 11208532131)) (node (lf 12175202411205714526218) (lf 1117018059967332416) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15369543845) (lf 936849886690279432) (lf 15369543845) (lf 15369543845)) (node (lf 3162443) (lf 972891881070067792) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 972891874627551302) (lf 1204357)) (node (lf 94569074278532) (lf 900803493190172696) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928820162573) (lf 9150566955237920948296) (lf 59928820162573) (lf 59928820162573)) (node (lf 16711999689) (lf 8191291192222633558024) (lf 16711999689) (lf 16711999689))) (node (node (lf 1400971) (lf 126452897726475) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 1144014369366392872) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 1103463281693196296) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 7231799298206673846292) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 900819985864507403) (lf 10403111059) (lf 10403111059)) (node (lf 16644513974) (lf 1144008871808335916) (lf 16644513974) (lf 16644513974)) (node (lf 14564270233) (lf 1103503965637296166) (lf 14564270233) (lf 14564270233)) (node (lf 3260675) (lf 972859988790263830) (lf 3260675) (lf 3260675))) (node (node (lf 981871590588432522) (lf 1117009263874179083) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853765) (lf 8412697182392592056374) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843297) (lf 7674521149379438624776) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 936839987327451174) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 7822338305145354944536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990906280989769924) (lf 8265123241897275113548) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7315693613) (lf 7969660049559096819724) (lf 7315693613) (lf 7315693613))) (node (node (lf 253969) (lf 1026904286984699928) (lf 253969) (lf 253969)) (node (lf 8781505959783715651750) (lf 1117002666804314152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544200349672429731860) (lf 1103478675124649996) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16577781943) (lf 792714902975676436) (lf 16577781943) (lf 16577781943))) (node (node (lf 954846693886673028) (lf 116557292929088) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956063) (lf 8412670155297269645356) (lf 69823350956063) (lf 69823350956063)) (node (lf 12765570287955624935450) (lf 134704671424600) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178765) (lf 7231871364596804927524) (lf 3178765) (lf 3178765))) (node (node (lf 990895282450497676) (lf 1026943867054456843) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12027736546106338197510) (lf 1008916274136809536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15101272273) (lf 7231862342004387381256) (lf 15101272273) (lf 15101272273)) (node (lf 3522871) (lf 936849889374634032) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (node (lf 11611234467) (lf 9150566928849641881624) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 9371927890719907987540) (lf 14966989007) (lf 14966989007)) (node (lf 17114718383) (lf 8781343810401557757964) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695879) (lf 119855827861544) (lf 1695879) (lf 1695879)) (node (lf 100067571941522) (lf 1026940568519524392) (lf 100067571941522) (lf 100067571941522)) (node (lf 14564352151) (lf 1103472078725873686) (lf 14564352151) (lf 14564352151)) (node (lf 2105565) (lf 972858889278636052) (lf 2105565) (lf 2105565))) (node (node (lf 13745439023113) (lf 139647037456448) (lf 13745439023113) (lf 13745439023113)) (node (lf 4765294659) (lf 9150620983040286703660) (lf 4765294659) (lf 4765294659)) (node (lf 6241869901) (lf 1103496271471706186) (lf 6241869901) (lf 6241869901)) (node (lf 3162391) (lf 101166076182564) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 1117019159478976523) (lf 14966579351) (lf 14966579351)) (node (lf 14027399365) (lf 1117009263874179136) (lf 14027399365) (lf 14027399365)) (node (lf 1859779) (lf 7969759126551875895304) (lf 1859779) (lf 1859779)) (node (lf 3195205) (lf 107764488126532) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318390292621) (lf 954857684640038952) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 9150612001129799385178) (lf 123709085573321) (lf 123709085573321)) (node (lf 974931) (lf 882806691430170636) (lf 974931) (lf 974931))) (node (node (lf 1187977) (lf 900814488306286603) (lf 1187977) (lf 1187977)) (node (lf 105015777091735) (lf 7527091331768779194412) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972287513) (lf 134702523777060) (lf 48933972287513) (lf 48933972287513)) (node (lf 140203773386943) (lf 747680006213517334) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268876937) (lf 954875276826345483) (lf 10268876937) (lf 10268876937)) (node (lf 55530505150531) (lf 9150485880549023481910) (lf 55530505150531) (lf 55530505150531)) (node (lf 69825498701903) (lf 6124985639985762959368) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 792724798580326438) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 1143997876691861528) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 1144050653250650176) (lf 13758980291) (lf 13758980291)) (node (lf 61029808365607) (lf 7231979435594699227144) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342667) (lf 1071975470918910040) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p39661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a6114823490bf1b5419047879102217c34147458e8a1e1a8d6c065049600fc03f51ab8e6e1ea289cc0b70521441e0329139105a1e1c1198013000e441a89cc0650e761d9c89c51a984ca0b62889c0190192444c38c4799905a1e628d3c221044a46960fc828ea347045c8b147ed8f9a1fb2894d1290191468602b8283233f07e410f474b8e960322892c1f7224946760c08326a337019407580a50102466639b8742a1e301c48785197858e0d6a8cac33906a9464e44787c391021f0a3cbc8550f2d464643687af91021ebc171518f8daa0c9a8c6c80f0f9a1d1a8c5c7990e8b20b43a2518990de1f4a8c3c33922b14616436834ca307015c0df51818d8e45fe36d886d110221fa8bec7b30f1b216c3c6517b85c645e63db87d910ee0d3286cc4990a02157486c472d8e5a2062878c2ad21e120864408820a2ef1a9c36350b18ec61e523e0d0b10f8145c61ab91710fa145d633f86f28d93169c84186c890df21c443751738ea20322409c881102545c644087c3065945be1aa90b5a16a1f028b6c4890cf545ae1a0832c9117223444590cc8eaf1d5c43d8734a2d303fc0b98086a2cf0af41a7516588c2039a8b1c06f03ba0bfc0ad479190f21e428b0c6a7229d41ee028907aa2bf01b408183ed011d45760f080e6a2b707d430282388f0721a43c1473790d21cda8a6c069049a45320a4c067029144b6033912ca2b30b84850832ca2af22343e05155820e454e2df81eca2a3038c1a9514f85c244d686586c68f271e4c89a82d0a0ef013c83b514d807a01fa3a0c87b0e811e963d282d0a1cf439c37947318e62222c37950ff8d0643fc41e513d812e01a40fa913d04b6452e3c0914990f61e4a8a3c0692279451606480a722531d2443c873e8eff03b413882d08e4f013402781be8e471fb406487270ea51c5e3bf87870e2e1c8c39987eb2251450e3a680c88e3b03243a4874d0e2e1c7439987e7225344a4041514190d21f9a89fc787105a1faa89ec1f5046944ee1b283bea27301fc0028146a0a3014482842cf814a0b3c89bc741226b21ec3d35133814211740735131a2620322897d12f01911d8e4348762a2631d8c434874ca25f1d3c8388146a25b03243a6871d0ec6053a895c0c90ea20b4c3d5c7230f5544a600483b88ebf21e43af510d80ce4432893c15d010d43de03f80c921ee1cca892c2b900e20bf411f512390aa1dd2881d1030efd44860e18146a23f0ae418a511d90f21dfa88dc06d010d1dce43d8772a23321e43f1511781921d3438e87e7076d44560cb80c90ee6444e43d874aa1fb43f43a85111819e0b62887c1d3069d4436089910b81921d3438e87630291442608b815a8ecb1d9442a8784a20f051c03f91058ebe440e43c8732a20321ec3ab50ff911a217287ec23321f71c8c3c342298f0e03243918750844308840108228833f02740cf50f983ea08ca0cfc11f033d1e9606487a521ef21e43a450f581b603741a950f380e20ae4878c1f7047d43be03690ee811b01b404650ef83160232876c6a3218e1bc2875c035043d4136029904ca1d31bc4873c88b0e6221f643e86daa1cb02740cf50358d4640d21a6c6a30d8d0d2e1a680e10695438e071834ea1c3157484e50df8e16196438147bf8d3e0e5c2ba84d28e5f1cbc3df50a1a1421f0286ec69f0a261b5a86dc20104061a6286cc4bf21af2064364872d8e5a21d2863c88b0e62431a86ac1550629434e05784448e531b6c394887ea1a30de422250cf8d4a1b12866c6a30de5423e84787c0a19721b4864c8810f5d1cae437872b0fa60d52863c86b0d8943161608354a187055427750c185b600da853c6db0b52429c43f50bf82560b8a394c7291066169a85ec76b02d142ee41b872d0faa0d5a85cc6a30d9142de8338036a16b1cc43e750b38d561bca858c731215f1f3c1ab50ad86ae0bcc855c7cf0f7322343dc50a98b4a204c853c8811065429634f849f0a2a15dc09d84d48f631ec41ab872b0fa5428e44590a1911a1eb284fc5770dd141a617186db20d21ec284ec499097d426e2b586e8a13308b4178486190c21a0a84bc48b0cf520564388814a12b1abc381476f8e5a1dba849c82710721f22848c811103f223440f508f911a21aa846c10505b1422e43887b0a1130ad413150878ad6100421f50858b4a420e437887110694206355833b05e141fe00f803307550a060fc828104c541f60368101010d41ee03683ef011941e63bf88790f4941be83784eea0ef01b407f817f011141d600480050002112c1e483b7029241ce3f4907190aa1d92837c1d50d721672836c5f320d71b6c420906990e2220a833c1fb03fa1a62832c6d520c70634299506180da041c0c583eb0111417e23380e6a0bb15c4220505b8afa16a282cc0ff00da0624043505781fe01b40c583e5011141560c18532a0a715c4222505180da0fb4045504f8d361abc36b45c380da0f9c04544f189e21a3c27545bd8b8616f4374504781420db4823504d80da040c1f0808aa09707542db904988be1672823c42d08ba1022822c6db06aa21fc44087d0a08715e4820c3330dd140fe2bc86e8a07b07fc131503b8d8e17b481cc86d107f220441f50378d12123e2b886e888ff11fc24780e6a06b1b1c378903390d640c6446888aa05f140c365502d8d4e1b22815c4a3094a00da814c3370655409e0ff82b3048d) (ReplayFast.packedGroup 6 0x4a4e2ad885c8e9f01bc3a752918816029a947c5c90be14a360728494a51707841a452898aea1ba233cc6790dd14a1e15781e123d9417e0f0905ea38b07cc12d91c504314a162ed86388f7f144424f87bea5070d7c1db52818caa039a93fc333052149f690e83aea4f7159436d5279861a0c1c34c505f857a417a93bc5d50c7149d63b88196a44f09ac913527385c249c6850832aa4df106c053526d87ca02328c5c269231549ae01a8224a4d30b8486487d106a9499e0a4871fa0e21c7a932c1bd0376493a931c6210441498601a83aca4bf20e43a987330fda020c92ec009076d496e25d8132a4b31bdc3745257905a193292ad1e10ea948e691c8348a4a7009c10f5251836e06e4927c6730dd149360dc86e8a4974474119924985d20d22923d24103d949168338226a4871cdc04152418b821ba28f4c0f107aa47a291fc7250f5948f6028911aa4771bfc1a75239857a1c0291bc35f077148d635c8700a467045c0ad52318386044c0a4522f8fae1b6a0fec21f03fa18e2916c6ff057a0d42915c1c3029148a62fb83ae8d070bc43978682a44f01140f9918b814a462c12d52258ec60522911d10500fd1e4e14b81f30f26096a910c6db243f1f5c1ab521d86e20dbc34c521b838e20e290cc07f220a44828fdc6e90da60c7a8f4c44f08e9413e384904ea3cb1c3435c858d0e0147863af8148a3bb0bc48e6c7b90f5947163bd8794a38703fc0bf804f22350b3e14c824901da011413882cea367041c24a51b1900a219a8cdc85d22b7422c170513f8e8202923c2c78520e2053a89ec7ad05c144ee3608318862f1b04188430f861e1a4418b488da27e0ee2444c03b0149221e089814e859f024c1674885812647a2114c0690451220e07a91e4910311448f0471780d61c5a43fc09923b921ee22d91b290f30a948e6487180d6456a434c45322752196049919a90c3112c8e1485b8126471242cc29f2279020e032808280ff019403f408180ca0202042c065010908ce03482328153024c05440ab812602aa12dc09704b5065e04a8196877701ac1dd43b980d60ee2052c09301490fde04c83f6876f01ac1db43bf80d60efa1dec06b077908e60348238846b01a411a423780d208da0a7c067029d052e033814a829b019c0a6414780ce051a1fac09907e9029e04980a687f302641fc408780de021a42bc17523f5214643888608fe321c43f847bd90e21ef23b6c8710ed9210643888409097220443248019102200238dc8690e351dee434877a8eb321a43ac483990f246c238ac8790e291fde43c88508fb321e43fb47d78fb21f5a3e5c7d90f951ede3ec87b68f471f643d1478f8fb21e3a41bc839106d209e41c8826903320e440c4805907220123fac8390fe90dae42d836a9087216c425480390b6200a3f9c85b0fe51f3642d88428e4b223439246438f9a190a42ac7cd10b120be3e6882e901f1f3440747e18f9a1f82416c82d10ad1df6416877c90572154415481d90aa207238cc87b0e311f7e43d87de8ef321ec3bc46db91121b6a433c8870db5219643f86da90c7221436d485d91061b6a341c8670d05213e43286828fb7218c341472590ba1a0a321c84f0c850dae3ed836a80331c9400c47218e42006238fc71f00311c6e38d80188e331c6400c47158e2a006287cc06921f1448608980672241485e07b804d223545a60369168a1bb1acc86e5089813e4222140c09f0501102605084088173026c05c423f80e208fa123c071048d090e0388242848301c4120424580e20912131c09f04c540f604f903c89ab1a7c26a415b80de056a044c06d0111023e036808e8bf31a742fc44db8d3e136a26bc69f09ad134e34f84d289b31a7c26c408b80da022a36bc69b0dad468e0b791a2a0a3040c828505780a6415a813c071204d4856037804d22d1484e03781d102ea056a884c1d100de05ac88452118bbe00da3d0c85b0f414536078914ca41f19a4374520d80de07440b9815aa3cf01bc0e8817323cd482e12482d0a24f013407b806d224d48262ce9207894e1552902c6530f2f1c2c38347758f2e1dd23ffc7cd0ffd41f6028907c810f013c043477190f21dc2901c09301da09c402280a4a40302740ed91eca3ff084c81d51fd8c4e0c7a8fdc07103a20c040ad51f983ee0aec8fbc0710c1e09023a7c1d101cd160e0fb8224819303243a788551056160a8fac06d00a2022a8f9c45f0cf547c63a780c8a3df014482c51ed821247ae22f80e6a3d344a405451e782b6007c8b4408782da021a3adc8550eb547961e58474a3c7118c27947e7812e44b23a6c0c90e9a21a43f391b8a37744643994749819246ec3a451e180ca026439191c0a3bf044c0e1912ca2f345e417051dd86ca0fe287cc29f21f1476e3f287f990f61fe28ecc09f0556039a8ebc2d701cd475606487490e9a21e443487330fce020400483b68fc71f8c43c880708f1474e03882ad01cd47360e280952399474607c80e6a39f041407351cd8226472e175912ca3930ad41a747518c0a1d428e3c40b08e9471601d80a88ea303243a8882d10ae193a8e0c44900ca0d948e051c380ca47061e583b8a37f0b5c8dec0ad052546d68da80c8a37721e44038474a37301941e583bca1fb43f406451b781fa0a4a8dac74d0e6e020a3a9c753019146ce37685848e3b019438e51b18e9203228d7c26505a1)) (q (ReplayFast.packedGroup 6 0x4ede4288890a76b20a425e53b38ca619ea9d8c2b303fe09029d7c2ad27414eb602c80b8a7572b54561838315694ea643e93a7a2ae0caa9d2c205040e1a629d1c097052e45ca9d0c1f704814bfe19992fea73f11441b283bf23b60fe238ac06903e21c529cec45506ca18141df539b8c0a0ef29ccc56b26294e5e15281cd22853d5e07880f31ead4e5635486f0a72704149c8c1d301cd4e3e082938d83aa039a9c5cfe507a23fda9c4c2ab04f64e1e0fc8262a56b3ef495a8fd4a47b03fc91e538586ae4e0e3e89381a1920b82445c88b10d540e681c86c6a6ff01bc278537d8822103471b5377a6ee0c929bdd17f20594dde35981d326ed4b9697283b6a6f338fc0b18e26a6ef07b428c871126e14dd60af81651e114dce38886b30a324dc618e86d6a6df041c07c8e3ca377112c1e591bb07794db601d8411014d4dae02d813ea6d31cfc0525367855e0b629b2c741014d4a46075803b0b6e4a4424a536381e646b292dc04b24b54d8604f82b501cd1d663ac8132a6bf06e4968475787a612ec3ab8080a6bb0abc1a447578eae04ca9adc12521c94d660688348a27f44fc39a510b80ce442a9abc05f269f17dc112533780be00da991c70d0e014c7e14b81f304ce096a898d131029940ce0ec89df856a0d224e7c561263e16924e1c50f0a2e0eaa07dc0fb017126c684587d293330d0481690330de5261681886ee92eb08b47c2490d8b9217b2449c837112523162b786e8904b15bc2694425904a10949a7862713bd209641289b1269e277c4ba89c3121a13d42ad934f13be4c8c290812f118925d69a789df104a26c427a85310a4a23144cc855d025e4c8a486c5131331227e25084d2904b20942b69356904b4d3c4ef80950126025c199890d06621f1c3d0889f04ee08544e74427856e0a02212d33708490ece05b829287530ea401183b2884b25d42138999104a0ccc2129356904b25d42138999104a270c4c2890ca6af4d3c4ef93558d364c2e38786e8a5ff03f405c49e580b210d41b683aa930b4d3c4ef889f139e025c049856110c61e8497f489fa69e277c31f89ce904b4d3c4ef8975084e266404c809510064bec41289b09053206443348258d66129c2c384e8900720a43e59312884b10942b989c2884b156498585590132024c4128803113e26c42b5898508da0e04212489f9046205427b8559269e277c24c84bd070a273a213d34f13be227c4f280950132024c9a889b1267a15642ba856f130a270c236853f104a200c213863d139f18844e753538afa156c2d353518ad2128426a534fa67621b444f834d13c94d36409883f0bd61a0425e534b893e143c26a534989421362197c339065d4d1e0aa93458d8213ca9a1c6c10625135e24f84d6a68315ec377533f86760bca99ec49f09a94cee3e19312a6730e842fc52d788024b5a99bc12b266b4c4c999c7c521160b8a998c7130dd14cbe8ab9312a65b06ac374532b8baa18ca994c56b0802153a993c8330b494c962bb84d28a7f15f429f5323812a026497d84991046205425f532190da1b1298fc833106a204c43784bf0cfe1b1244fc70b113d4c7609e84d8a63717642eb8036a63311a42d2531789f212f41bc844508d216b298ac4a70aa14c4e04a80970661475e16a91d6a6234c4438052fb8aba4bea988c65f0cba4c1a987c65f01cd4c3636288efa3120d5a44fc8ef1386163435c87010cba197c44f8091260f07ac0f280e691df23bc36c9307261a1f24413930b812a02642bb856d26154c3635c8095012e194c3818335065d4c2e4d892fb13314c2619a8356a60f23bc36c86b9012a02640498097260e273c31e863f130a24343298333016e1c0438186e9198e15ec19a8401065e26c43e488270a7d4c1e983899911de1b6404a8099012e1a743748333121a190419889850f92175432988270c664bec20089b0a60f23bc35c869f0dd20ccc48686410c7e26144e783a10baa194c2fc87030c6a4c1615a828091df02540498097260a15642b089990d3e1ba4199890d06621f1c3d08277041a23ba982c095012e4c0e43e915706614c063298702a5ff09dc10788eea5fb45fc362449388be124c07352fb8932150297cc0690fd6450487d9143001e08d297bc09908aa20e28e8c09b23a14bd600f821ea5e715ac2aa52f180b60892977c7410fc939e607980eb01e239e2976c3b9237746ec04151eb83aa041c8f5486980ce21a4839814ea5d71a7411252e98bb618ca973c041078e0ee4972d1bb01014b8e74b8fcd07a63f1a74bc3c7079a3f22748ce970c0a3a42906c11f24194b862c992df894e153a96ec1010b87014c2e152db82de056a96cc1c905d6051a96bc4a70ace161c2a7479384ce1e4a96ac1b525a706cc92052d1836e1ba2967c1d103d94b361f5808ea423178490852cb837206dc92052c9849643e2144c2890dd14b1e35d8700a58b1c4437452c38b1a1712960c7ed076d4afe0dc81b70cf14af61f6808ea577127c26952b9855e423295bc4990a794ad615781d30691440e0f891ad220608ca959c06f03ba039a958c69d04414abe2db81eca55b1ae4386858d0e094aae01d83d108364aa604092a7a332029a952c3d501021cf44078478a54706cc37452a1836e4a7294fc1df02b54a7633a86e8a53719c43745299a1560d52333c6670e014a5e0ee82af05fe0d2294ac6530c6d) (q (ReplayFast.packedGroup 6 0x1884112946107920f546f98e191b821b3c36994810492379c33683492129518648e822d0c3625ca79fc23100e200a400d94610962521c79f8f89063a189c0c08eb509763e6491fc621075d3cfe313844b01e612c4341806f123a522c35984ef092e188403880290036009c1128971075e48fc1098f3f25cf0d7c973548784621a0c038806d0036009c3138621044a25c41098db4929f084c4a754618c4e5182a42c07100da374ca34cf41049e3dfaa30c2310d06523c4b3468380e201b41e483d51ba508c6038806d28d25214a4386b328ca0c6c118948928c21884a4b949b0d0637547cf83cd0c4e52344b346838d665204384861b092e19ac84a8335291a24844cb89910d5a1724341549b8d663e0603784ee9e8701c40368dd51e86093c7c054978d6601bc27786b329125184310861b29362494a4b89c0a9371acca4486270c36518431084f7123a25cca4bc4970036009c1128627096201c4014801b075e48fc27b89bd04260e1479f523f8d5a25c410985c9247e0b82a44c6b311c25224a4ac62711a9522627b948d11b55186a0e94610c36522427b948d132d51862fd822d291213dca468920a83b186c31394609257084c495822d139908c6a42946506360574a4394690c4e08c2916c249049637aa7d3d3d105c108c6038806d0036009c31082250462375c7d28f450cee19ac01f941d1f063e9c12780f1053a46ac03f42318036009c3598621044a186c0368231245a092ca4b522d80da371c7ba824d292908c646588ed046248b4335949f0cee526ca4e8fcca93f01b471186051c2d527600d8027044a03c4a4d8f73283a46b48d5d1ab05a1526e46a802900360f1c302901d291a0eba916c0db00de3c8480f82eb0c0a40349169024a9335264a46948aa93322ec457948d09ee22d2a40c0df01b601bca40859ca92f3874038806d1bae006c01386770c4237ac11282491b8d525600d80270cee18841128f58a9270cd418c4d7d9afa05846c954919b2e05846c0548f8d66523274dc07100de01b4a478d9502ca3a6aa47c07100da058c0b08d7e9ddf01c4037806d1b6a058c777548d80de127c277548ba91613fc27d896ca91726342828966a913249411689c0a90f51a49bf5485a8d24dfca41c0df01b601bc9dc87090b3a1acca40c4a709dd1e163c28238a8ff009400d813ea8fb057c788547b82ba5192703c4950af2493a4c2c06f00da368c1758e06906326144185479867642cca3bc35528eb1f5c44a54738aee51c62bc83aaa8df09ec16c546d8ada1ba2a35c70921b951a62909464a8cf01c40368dcd1efa093c79e546581b603340f65463849a092c7a75461923a08b44b9545f802e0efaa2ec24d1141516e0368df304963d7aa2cc06d1be6515e1268fbca8ab006c0138224a8a70fbc04754518e721fa41e583b700120202a27c29925f1513614c82288e2f1c5c11a544b86be0f141db544983e2511e1538234a88b4c9409f524388e6490c4055443809a03dc044526d80a649b2a20c5db0c7550fe3858666a87b10d4a1dc36d081150e60878196a86f1aec3815435853a03b48a145498a9243923fec3f70c9620b43fe48878386221aa19c067039645caa18c4a906ea1a62a17c29f047150b60e4814ea85715ac1fd92e0a85303dc045542784b61e6ca12c8550c95508e47786ca88ff145c2e2937f08fd50862c6850f093e13a2a0fc1910659507610a820d11c900b60388241005a039aa0dc86d107e17aaa0cc6590d6e1c02a0bc6410845505624f94138d821a62a03c63d280d5046027808ca81f0e14a0684c10d0217c49e882e2a81b206c3db82e4a81705543609408897f19fc25f5409894e13caa03c3830bd550160e9936089731a0425c85f0884f175493b84270c65500e2008442a803201442253ff8baa097431a53fd8d8213a29fdc6df07fa11029fcc55b0afa14f29fbc333016e0a3a9fac63f041e0b1c13c53f386760d5a9f8c52726a14a16050809f25094fbe7f48dfd078e3fca9f6cdcd1f0e0f1c7c4478f908e1e3c12853eb866a437e35b90dea7d309c473753e7841e17ca9f2c29f10714f8e28c93b8a78f15c49e353db8142027c93b809b005e00749ed484f909e4f8640c84bca7bf15e422053dd8c8a1bc29e2c56727894f6e2218441090a0eba9ecc2e30f6e21dc36253d78136007404f802d044a0a429eac09b013e0a3a9e9c52309a54f463e687b2a79f1af4277534b8ade4d2a9e6c34120694f2e9c0886ca793083410a88e8a78f028404d848908814f16050809d0b12154a84ec4fb21394efe050809d0ad24efa25fc4bf27870b8c9e0c7b710354efe2508554a77b026c04f8290a77700ec03f522f8a4242b638793b89faf218c3e685ea9f5b007401682249317028404f929492971a9c4a5495d92660bca4a5c2f30d8a24ce39788769253028404e9206924700ec040919910b507f601580d502b605040bb817503fa248c06a80d70691248e49990a5124610544a184f903d2252a491d0a5124613e40f489289267027c04e8f331f660ca47ed44158d4e0cdc85641fd805603540ad817502ee035c20a86e106660d24050809b003a027c9dc893312ba245419b8fad1cfa09ac0fe8f5a882b00ac06a815b02ee035c050809b013a44249098349037e1b7c2ac85792772262c499895d066e39f47eb8357082a48ba9dcc6b30dad) (ReplayFast.packedGroup 6 0x273c27a850309ee267475cc5752679273e0388eb51dba19dc75f824d1d7123666d683c1078e0f3466d87fd1dae273c46c8ebd28aa3aaa75ec0711d6e092c1188eb991e23ace3658875106e16aa46cc0711d6e08c41d085f71d56092c47888d90d96158c84249cf879a0f041e38cdb0ffa3b5c0388eb7046248a4755824b139d336e014801b0d3e1a741d78cda8ffb037c06684950cd63b3c0388eb31db21814153845908163ae476a83650ff93ae60388eb30cee3af412680f11db20a9c20580dd004e10bc218924f1c6e0ccc1318eb904d2451c3a2885a9d9f10b421b924f0666037401382630c6d3b266d683c101be033403894bb1d963b1c7578495078e102c762842d0cd63b24767845106ca0a9c30287fca97752eca5ec18328c952ee6d683c101be0334a5d8d3f1fde3fdc1e384951fca19cc21b92a2a9775194118850309ee04ec4ce54b99fda52de1e38fe2a8cf09347dd52298052006c9145459a8c6519a4e7c8f1139e236aa27d44f00220efa915c0711f1219dca2c4dad878208c4036846b1b5a37cc1ea948b1fde48ac76384cf20a948ae6d6846b00da37cca45806f1e1e11b4238815f021a52dc39987350ebe1d04a5c8e81034648ac79654b980da37cc01e80a6a96f01b46f9806f1e1e057c0388f89235a3d7ca5ac5f728a952962fb828704454cb637481b72659389634e86e89b5b51ec6d183d107aa11ac2368471078200a400d8dad1c4a41bca5283af296941be06f806f0a2a127c79f935120dd5296a5283d107aa52d60c69010a94b0f542fb818d294952ce2b59130a95f226441c54a580e201bc78f8fa11dbe3dcc01e810d235a1ccc39a875f0e8205240e18f3903464cb60538e949c4b0f441ea846d0462231c45986cb10da21d441f88371c4a169a88ac6a30ddd43d612588a09c4b1b642ac85610ab622d445c849f09b20e8445f85eb0b8e172446186511c2310043194dad9b460f54118812b030252ac4634da388da08c46d184f50a0613dc2828987133a231c2ba81812679368e235806d1c2e24be0c69464919702dc22247238e460efa3a8c187099e14ca235c47108da11ac1e483cb0ea219a41e0870b1196368c708892f1b59384606d80cd00e201b46eb8dcd130b06340f6492f894e14d4036892f0a9643d47118e111c3524be06e80db00de01b471284f30c0a1b0435e8351130a24ba87ac2310052006ca328515075e185403694b30c0a06346fe4e1186ca4e748ed83f49b670ce48664dad87860f2c1e480db019a01b47068df1294a52ba6d1c3c108e211ac1e483cb07861d4436f870b0cd2232c29a80df01b601c4037806d262a482487a8da31ba2366c7088dad054e36ca87ac0db01ba01c4037806d1b42375ca408db10d8221e41a88e049b47036c06694a51b4536ce03180950226070c88a4da38052006c20083aa9197037c06d807100de01b4031859d1bb2368c71282a70c0a44c46d98095038650943a9475187860f2c235847101be036c0368025119637c470794af265a167487a86eb00da01bc6cd80711ba2018c04a81c310f237fc37f8e11054e1d42996c06d1c1e01bc6cd80711ba2037406d84a10ad213642ca932d1b5a21e41a78dfea65b01b4656932ca95f01b41e183cb079238341e09064a90f0d941fa50f5a1ca36b2465c3cb08d611b423883c1046201c4037806d295e232c299815d21ea521c6e68dfb1b322274a0e8595226236ac886c1c32219521ea5783c120ca232a898c0db004a439287ec3190d2e13ca87ac23101ba036c1a7853302ba4194038806f00da018c6e68d99113a37bca0e81c905d644c2465c02900360f04a5783af0bee18541e583c908d611c4118807100de01b479f8da11bae371c87e94810d8243d470282eb125e232ca4f82490cda37aa87ec06d00e2375ca4390fd0dfe527ca59c99713ba1b2c43a8837294143f6038806d1bae07c40378da100c6381438181c905d60a943368deb0492226487e54af87960f2403694a71e7e37e4a5894aea90f01c40368dd700de368435d86f90d6e1bf4a4f94871c0952c635c948ca95f08c406f80db29021674360935102760c82a56c21305c152ae8c886caa953085431f85f2a94f036c06694a58a2a07b244ec06d0126026444e8d75086a37d244bd10b0a2a225aa4cc06d00de36640e181a51b55507615382991bfa19b46f042318462507436a949d0a260f04036802900365294a4c8df2a94b0f04036802900360f2c1e1923f1be1528ea458df2a93b5074a3d949ca94315842d352ed802e001c976549d8a42507428e88ae87170104040838b0fbe1cd29f3c63f27cd526e1e88f18a9330f2c1e88621075e3f7aa4bc06d1be136166c283cb07a23b4a6c2c06d1b0e0f0c6c254958ab6439a0a1c1450286444aa45c3cb07a23f7aa44c73322320eda977d2ef014d521e175892ea90704bc262541d9256519279fc06d1c420f2c811492b9e7e08c49bf86b3291a520c18d892b11b61884472949500da00a400d83c1070a0ebc70683cb202124ae038801b004e507449583cb1f42188412582251ee524ae038806d0036009c6eb8621044a371c30d892aa83b1884038801b004e0894a0e8f450c4e084c4b854618ac212f279fd4891e7e1ad4a3086272931518635a80dd01b601c4037831b0dae0c3c384834e9e7f189c79f823101ba036c036801b004e)))) (q (q (ReplayFast.packedGroup 6 0x3a9275fc0711d6a0a641538ebf0cda3b8a76dc0df0126026471c943d1db53b8646f8ee129951cb639686ca9d7701bc349868d09e5149e46f94cb07823aec014801b09120eac2938525064d3aee46f892f2995237e1e08e1f0c0e00a400d947128aa529c1d5842d1d763b1c46f81ab249d237e9158feb0af63cb42a9853b11bd3aee03694cb29a63aeca2a83c10052006ca5383af06f2532c27a922929a2188433b945911b623c447086cb0ac23b9aa68c51b28fd3aeea2a83c10052006ca5383ab0872102c303807100de018c74e8eaf1c66072c01d80eb24523a9c12583b51d75529ea2a94cb0b7e529a75dc6771d755156a6594d128aa3b2aa68d4d100da532c1e594d3a8aa360aa68d4cb28aa3b1aa38c3c10052006ca6584cd28e1533e34b869109e553361e683c51be1532e30394c98af64dfaa60c0dd01b61c341a8400581e2093414c883922161ccc002807ea93f527c951d2a3079a519e1e58ff6a5473fbc80dc3d51fd9383e6ac83d31a9920d66ab875187a23532303c3c1106a181c3a894671c1e0f2c1e383cd2546530480d85b1202d4a8e41a86070ea2519c70781b32545531e0fa8228a98718fc10a82e725e34f442f952a387820f1c1e6933121eb387c6a84e0f906a181c3a894670e2601bc0138e0f0d064a8c1e983d5201e3fb478e92f102c63dc40c090f4a5470f0480f8d5907a24044a6092a2a28f0a7c8a34e0f8c0e20d43a894670b6e383a7a0c24b220539ae81080f100e23d04735803f04e2216c8cc807ea0430b0412694849c1f0f048118d5b07a60f5480990211c1e06cc92754678ea2181c41a83c100da519ca618e171c2a0f3c704871300da530465792a2a98701b41e094c3196a38741e18e0d29821c4c95154c380da0f041e483c51c161c4ca6154c591160d32a61d4c100da32cc95154c18052006c26894bf8ae20eaaa4fc06d1be637e41e48df6a8cf181c3a8944d8b6e4dfa1dac29903e209c444280a9076a1d0c3c18234a0df0924a264ee9893e209270fc02900361a7c34e83ae9c1f00a400d843709a20eaa3a8c607106a01b43a88e0f0b6637ec0a1c6d50285383e3a8883500da3ba4a338e1f1bf60f0c0c3906f1c1d519e2da8606a8b7009400d869f027d3ba63a88607106a01b46f9818720311d4630388351dd2143c1e383d106f2516c2d987511fe1516e012801b134a52e2774c607106a16d477450198a1e51fa774cee907964064a2ac18320df133ca3f50198b7e4062774d0131fe23b8626787509c43133c4d2c187027d1d460c3947e8c0f181c11889c70ea227044d284f50d4a4f623a8c9a5106a0f04014801b1dc2181c41a8751134a3884038806d1dd237346f883c31bee19dc30a8de111c20924a2a8dba9dd326941188143106938861e0802900363884770c4cf0c2a0eba76fc24b1ec138861e383cb00e2238403e88bb030e52e47c3867728cd269677087510c0e08c44e3807100da263427e8edf1bae269470683c3070a387483789bc934b01c43038231138e263427e806d1dbe375c0378da11c420de4365886d10d6204c81884c50982157424b867f134a165427789cb0d823ba4379506f8cd61854a4f89c09dbf181c11889c7131a13f43a883c107963b7c9148eec9b1f363c7ba4eed80e2530276fc3c7079601c480b8f9d0cee52ec74b47518c0e08c44e3883500e201b43a88edf131a13f47768e171f4240441e8901f0cee52ec7e64eed84620f0482a4edf9dbe3b8430385151dd93b7e41a8ee1046201b40a18df28ea3181c41a94bf20de11a411889c700da009c4c684fd0ea23b7c3414751878201c43a88f892452516c47054bf8c0e08c44e38835078252fc4c684fd20aa01b470b8071004e4bc4a60ced911c152fe41a906f899e3b863038231138e52c48bd89ca9dbf385c9788d8f1b191a0e0388fa10d063e7a6c6cf7307aa3dc241acedf106a01b46c386071dda181c41a806d1b0e363476e83d51dbe41bc0368d871b0a01c475a83c12452363c7544edf906a01b46c38d8d1dba0f5476f85b51dc13b9e43688130989363641a8ee10b6e181c41a806d1b0e01c475a867729763afa41ac835078e181c1e08d8d1dce336c3fe54bb849a2382773c3c707963b9c76b4eed917601f44704ee985d62492773cee7296a3aaa773c0711d6e363e12588e09b1b20d41e683cb1b1a3bb42df8ee89b1b16dc2da8ee6906b181c0368d8f297620d46c183c1297e362c1e4906f20ca3632a5fc06d00e235fc037866b1b2218140c689c10d7a184c34984ee906b01b441a54bb80da20d4a324ed580da01c46bf82a7053236443368d8091b31c9443548358b6a16dc6c683c91b15181e036859f11b220d43038d83125e363275ec7e9228241c48a1800d0291181e2cf8606906b167c11880df01b601bc27a850309ee267427894b10b3a181c9a8476d8f661e34129460791b236b41188ebd00da16ac41a886f0eda05a43038181030637e2303d02f118d1806349868d09dd050e0c38326822b0a64031874b22e6513438c90fb0c0e180408a82330e4a050c43586c5118d3b262e485ea91b3236476a8ec8a5e317dc978501da02e19ac80e4ed99db2092c1278fa50cee3e0a76ccf451eea093433b8f589dab0604a324ecf8d7a523275ec50309ee14144ce813b118d273e86482e691b336b41e0823101be033446c8edd092a) (q (ReplayFast.packedGroup 6 0x24bc19085b505d23f3c709c1cb028d383ea5a86d51d6e00f4038806f1dfe04340798d8b00fe1ccc3af806f00e23bfc0c68321125e0ba42da814703963e8a452c0c912563b040c68eb700e23e7ca2e8fca8b7724ac064812b0782383c75f85bb20ca20d62bb81148b7724ac0648e0f1d7e1b540c68ed502be231c27a88351d6e00f42dd85c10dd23aac7098333034a39e482988a506421b2c45982e910da190490c884b1e6e107472c4ed580de526c78e4e0f9d6e00f41e0807100de3b0497180f11c1e3b5c78f8fa102be04348a687330e6a1d7c3a08edb0b7a16dc0d290231daa3ce276dc0df019a125420585790ce64cb276bc0f1007a0f0406f80cd00e201bc0b283d31e323e64086914d0e661cd43af87411dae125420585790ce61ba405381b71d193b5e0378f190b7a16dc0d290131e6a3b560e381489d8316fc4974eb787823adc70f867710693ade0958eb70cda19dc4d28ec09da706341934ec18782037c014801b1d7e0eac1d693510bea10243194ebf9d7e0f541e9900e9d7f40441e8901e9d6f03742bc929d06664232755d2cb125d3a962bc82889d470434750c4b102653a7e09984b12451388626683aa9c3315ac2204e138666037406682d91b02362a6d7d4b3249d364621d924e9b174084a428d8984963d4a6c3c10d2449360600d9252925701b4064892b1be535ee04b81f50e3135de3758350925701b44958cdb9c2e26960c6918e8b7316e49bf492b878226942588029003601b425d8e090756102c27e84f700de36740b0810d025603742bc8d7b1aee010c4958daf037e070c19981490ec21d0405380ed19b524ae27a806d195e069437494c901b603340368e190b7207b449589c69af70f04014801b075615e4038806d1ba601bc6ce8caf13ca10e47098e15013211241448de7053203d488581c31b0d2696036806f1b3a058409589a51af635dc6c08d87834636ba6c0c12b134a01b40378d9d02c204340e181490ec244043b98d7b1aee037c099819700963824a1e8e130a76360470c4d858aee4cf26c0c06d195e037c06d81b9036e1ba42dc870b0b3935ee036806f1b3a04348988daf0386495446f4cdba11a379a4d2c4f500de4d44278857b0b0e08c44c6c98d0a06267246fc04302652216014801b0ade52fa3fed3e50e7d181e34984d88193532c3fe892f0191061e2998575022b127c26c40c9830e0454064860700e201bc03680631952360c6f98dcd1b3237c422b81cb06be19ac33b93ef1bc218141df87ed19b649946ba4187822a032403681871be637c41e18df6830f032408a88df2996061c44247fd822a0324a6589a50b7e15cc3fe92d311bd336e049829901da1d4a4d2c1150192532c0368df31be20f0c2df8df691bf01b46c28d8a8ffb01b4012801b0d3e269464f414385d2053208ad4cb028616fca65892f02290ed62bc84d8822b0454a6594bd1d8d050e1da83d1022a532c7f681431db9149e35e84f2899309c405443b5822a0324a658fdf1da6353496a818728c904561da811502ba0f2c1e380c909920ed42df94ca876b51ec08ac3cb078e181c22b80c9299601c4036806311be072c08a94b91f0e19ac33b93ef1f761814078824d289e001208ac3c1299603241e383cb022a061c28d87fc822b181c1e094cb01920f1c1e583b50af6045424484c98a4e3b5a08ac7fd00de1b5429984c902291ff666d87fd1dad237e0378f0d02863a7a1dac3cb078e0324a6583c101be033446f83b5030e146c24a94b891bf336c76b85bf0ff90ed61e583c70192532c1e083b51fc622164978527a032532a1dac0df019a406424a40c9a9960f04014801b01920eac28a801b078200a406494cb11be1b541d584c70c0e15ec037811589e61b0419140c991be532c012801b1c42149c6bd806d019212246c540c9a996237c36a86070192149c6bd8d81039615c420584570782387c27a8071110a0ed46c38439086a3adc7608ee501320d9408a4d878b7e38f21dac3c11c3e115c20585711b02072c4428489076a3b02442c2890cee38f401d80eb1109360603785bf1d4535ee29386070192115c46f83c11c3e0de4a6584f500e201bc6bd86d50ffa3a8c75b81cb1b0238f421e84351dca0d941448ec10132045614c824d01e2018c002914302ba01e48a08115077e004c117912c8513037406682d90cea0a226c0c3c11c3e0de43fe840b007603ac1da8ec1110b01c475b80dd019a018c16c866d04ca3bac1538884876b03ac01d80711d6e018c00d8027049a0a641da88851d5609946bfc5f7044535ee036845700de362c6bd8d87085a10e40e58d891ad601b40388d7f00c619ac33b8d911b024e748a094348a4f181c064845711be532c1e083cb0a4e0e84750859f20c93a860368d8707423b540378d7b0396102c1e080dd019a018c75280ef01ea35ac6c0843d20ca170416c8e25866638926c3c093013235ac21a8d888a4f237ca6583c10052006c1d7850f125d032646f94cb0c0e036c06685271dc23b74064859f130903260368d871d7e1b540378ea10396113407980711d6a0f0403180290036032476d91430ea61cdc3c1880f28aa0eb4a38c40b08ed51562fb8ea9049607c48d6823302ba3b9e17483209d4b1d4c4078476819314d40368d871d7e01bc75081cb089a03cc0318ea501913b8e0f882329d4b024c04a8e390346) (ReplayFast.packedGroup 6 0x17042da8dfb039611ac205889d0dd201c40368dcd01ba018c01381b7066635d413180ef014e1ff46ee446b8052006c4e1442f81b603348a943f580da031c064815f195205741e080db019a010c0258d751be20fd40db9246826717040f640c78b7603241e0806f00da006c01380c71b320434217949f1bee0f0c2258df108d6072c3be8de10266010c0248d75294a36ea099c133112e01b406383c1019201bc6cc810d085e37dc2dd844b078637c423581cb11361d8488080711b9a018c49292291b7607c438c83651bea10d46ba80ef283a442a492c06d00de3a8c6cc413380da031c1e080c900de3664086842f1bee16ec1e18df111361d84880802900360eac1d684b10bee36ec0248132912f226c3b09101018e01b42dd842f1bee0f0c6f880c900de366408683c1000622742058e6a8efb01b40378d9900e23734014801b053203d48858897113a102c1d5446b818e01b42dd842f1bee527c0388dcd00de37ec2da846b0462271c3be8925061e0cd4a6289cb0dfe1bf46fe83150c0a1a5430989c08efb08c44e3806d1bf601bc6cc80711b9a0bac3be8dee9137031c03685bb085e37dca4f80c900de366408680711b9a4b646f78d7f1bf616d42358231138e1df6a6289cb0dfe1bf46fe8605138210ee2ed8612885f01b406385bb0efa53346fc83c101be03342df84950b7601b43be80c70cd64fbc22c86771bc201c46e6941d019237c40258ca900c6102c21d8d750126226c076842f249e52648a2443b887624ae0db924e913716ec03680c71bea114404c840b0efa37c41af806f1b3201c46e68ca900c6028c45284430dce507433b8daf1bc236ac07681c30e951df6036806f018e366465485bb0efa102c21684371bea11441b288a50ec2226c0e18dab034a493a452c7f907ed226e063806d019201bc6c58d988efb032409583c101be0334014801b1c1d031e06380f101d616ec1e583c707821df47df8fbb125e39d23bec677018e03ac2dd83cb0782527ca5c8d3d1d060fd4950443d8efa08621fac029003610f471040c78b760f2c03880c707ea52e47c691ad296a3d821fac0c9018e16ec1e3807107ea3e1c8a686771f750fd6064803d018e01fc33b94b528b1031e39a892b018e0fd406485bb079601bc788810d078244043a0803d0052006c732840b086a029c74143f5819216ec1e5806f1e2204340388f8d0e6a4404399803d07823fd404c83650e2a3a7c7b040c792561ccc3fb85bb00e201bc0638efb0cd619dc78a889b1e09031e1e08e1f0e661d7c064803d0b76037c066810d114a16fc24a842d086e493c0a4814b0186031c0e183f5034a3cba1fac40b0e661f6488c873500e2018c1b283f5077e1c6429a822f22623c9a452c06d019204ac03788a49b1704340a44d7f83960522495c5bb078e01c47c383cb1fc61ccc3fb806d0cd619dc9f78fbb11371164302829d0c9516ee06483c101be0334038806f125600f42dd8d391f123c3c0af8d7f1136522c7f685bf092a102c33b8fbd01e2453439a87410af2493c05381b71d01226e6bf80c900de16ec787892b02be01c47c4803d0782006c0138d8b1fda03cc44d8733235a4d3c7af489b8b7624ac064806f1e1e057c08683c1007a35fc6c58fed01e636342da8ff10396113444d83350ebe051c17492b500e23e24031824d053252ba6c6c5bb125603240378f0f02be04346c68ff10396052449585bb0782032401e806f1e1e057c6bf8d8b1fda03cc08680711f121d8483891010e7204cc8d684b124523d7a44dc06f1e1e01c47c48063061e3f5415282eb113644ba6c6c5bb078224ac064803d00de3c3c0af8d7f1b163fb427a80711f1215ec1188dad138e363473c833505d60c3c4924e79928e39de1ac91890d95363649580c900de16ec787815f078200f46bf8d8b1fda15ec6d6807129763e226c5c06f1e1e037c06680630b7e24bc24a866b1d0210b491586771fe6024c0758feb00fe3ef414e84550e661cd441c874103964a447f84d7f9256032403785bb00da04ac95188a5831e1a0ea2694648b7724ac064812b0782037c066806f0052006c75b85bb114a1a0c9ba8fcd07aa3f2c707892f1cee03ac0388f7f081635fc39a91ad296a3d4a6bfc0eb007a4d92341c8a5078216ec70f80c9125600f40788d7f02be04346c5892f0d06093414c914d0e6a4404a5a8d8d22060ba4735843d036e47ea735c0290036399675083aa9c9710b482393510755362e6bf815f01e23adc01e83c11b161a0c126914d0e6a1d043bc94b51b1a392c74983d51d29392e0f880290036029c138840b0432178c1d64d8b8256037c06680290036362c707c49526960eaa6c5ce0f296a362a707c40b021a057c078803d01ba036c03f87330e6a1d7c3a094b51cd60a6496c80a71d12399492491029aff03c401e83c100e201bc00d80271dfe3c7c12683d502ca3c7403f87350e761d043d5892f1c96383c20580a904ca09c46bf8ef49c1f01bc0388eff053200a400d83ad0bee0b441388ef4925f387c00d81b9249e10e497f48a58b7603244958eb700de1b54a5a8d8b114a057c03d8f071dea24bc7078e4a925f01bc038815f1dfe063401e81f1053224bc3a187831dce08ca707c3c11c3e3aaa497c2710149229649580c91d6e16eca5a8d8b0daa063401e806f114a03cc03f87330ebe383ca2e8f07021a))) (q (ReplayFast.packedGroup 6 0x14fe2ad853e9e0f03bc9554f0588a221fa43dc1cd10f521c6151887090cb00ec4324f018ab6416a74fc56f27a508061008e9e9c1f017c7074da38316368a6cfc1db1b3d232e2bc88ca9dff15c49ed4ef78d72508277ac33b2165216e075885a9ddb1814212454983b615224c1c60d13053bae289948e9dcf1c449f14ee18e16506276ec04d28513b6e38490949daf0acc81e4ed58c0a1c5a6f4c5112575370e6f48dc3049a3d526f4c249049637a213bc21504ed3b0629185c49d7f07dc11f4eb7a7fa4422759c335286d3aae28f84f09d4b083c31f890c9d470ab41224ea18062007c1124003a3aa000c00892e49d3f0be41214e9783ee090a74ac0f10e2d3a2634b83149cf30d7c1dd4717a5da1c5a735c46703c21bfc2ce4e6583ea50ba726c6b9094e16542744e238b2a4c52710c387070a2aca70fcc6f070e31426d7c03b1b5d15260938548829b1d940a64e1b83e20a941194e0f84f6381e2fb81f90445377e53a807d15f137762b38db18942154244ec6a3113936be075913f00fd36b6093854d21c93626a34824d1b11368e07f94529b430d3c96383489b3f118c2a5859c9b37177c1ff86329b1f04140f682d91b1b15cc19993309af3008c1b694449aef045c17d92da931b07dc12349838d1a1a1c34990db128f0ab4120492f879e106c02380ef08960d7ca2587e522821f7c405838909f611ca46cc0950226070c88948bba2820eda3a2c05307ce02222ddc63d0bd50a2635285c928361b1a06fc5c911b21b1a064c8bb00de13e446384f10af65272063c605288d02ae06f80cd00e201bc1e080c90b7602ac0638289079a00f41e383cb1e023c6c790892f0cee393478480eb049a251c24a866b08163c9430294b51dee13243a29448928f01bc06380ab0b76032414483cd07963c84a6485b71e450a26037806d025636841e483c51b3e366ca2682889257146c19340c7934a031a492c3f50d95236e2bb84d89143157424c84bc87eb21b42ae849907e9227686386ee88d707c483740ab88d602ac8c780c6912f04ac9a54885a1f608d241dc6890d0a13ca3fec21f0bf117062bc84428b571c2c380447185d240ca237cd770c9d11ae055818d018d0fd640984bc81570fd40f483c107ea16ec05583cb079a0f1c2359017110a01c487a80c902be03742378fd1253a228484682851db111be0388fa502be5172235d44d07eb53242dd83f508d60f0405583cd078e43d4064815f0796043403882310b5620ec3eb846f08e23e9480b89590b824a747e8914d0e661d7c96c83568b8300a400d947288e30f041e683c721ea037c0668e0688df25641998911232e23c2235c9c7299208c21fac5bb01560f341e583f50d9621b486482e104123bb21fac3f5019202ac0af85bb07960f1c1e6810d00e219dc2358e971f3a40748a6829908b21814399875f0fee35fc96c94c50c9d11ae2dd80ab079a1b2c43a88370782037c06683f5092a03241e5812b086e4cf403892291db2236c217c5610b590fd606480ab0b760f2c1e383cd02560f04037901709e215ec2178eb307e910be03784f101be036c23543f580e23e949148d8e815716ec064812b00da02ac1e483c507ea382c21782898782037c06d806f0052006c2788289075611ae9a894b10b3910be2dd80ab078a0f2403683f51c1603240b0812b078210bc235802900364d2c91f446b83d2231a217c0ab0192058409584fd269607a445a43f5819202ac095944d0782037c0668495051301bc2788eb90af608c44c684f709fa271a055c46b0b7603241e0806d015638741e1844b1c1a1ff41fa888508de0a24217810d00da018c0a3912f0ec2024c04c8003220235e470d84351cd50a260368cb501de03d46bc82891bd510be1e0806d0b7602ac70e83c31c1a0fd444281c31b620694217446f81b60ba403680ab1c3a16ec06e80711bae0bac702835107ea0f041e18e0d110a530496143f58b7602ac3fe80c9021a11ac0368e1d08961704237910b01b601b4064810d08d616ec0558e1d089611c470280dd112e0ba41a883f5196a072c0e18f3f1b621bdc44dc1a70dd1225e06385bb015601b470e80c9021a11ac225846f08e217041fa87fd196a01c46eb8063225e072c0e18da31b62251c0d3929d11c237ac12493848ffb01c40368dd705320a9c6f5866d1c4511be0368cb508dd11c603685c1196a01c46eb8063054a0bac0e4912f08df11c423780ef01ea260c6bc8ea51bd5170604980951af2068c6d840ab8782037c06680c908d6513424a840b00da043406e85790b8235e402187fd0ec21d0405580a704ca03b416c8dea8ffb01b465a80711bae037406d92d90292052c70281c305d236c41a881a50efb1c2c3744683906e1f522e0c06d196a24aa235c06d0b76036c066815d08d638341e18e1d289a07b2235c15d01b6033423581ec8b731a3c34b831888d70f0444285bb00da05743418e1d07ea10be0368cb50b721ba21fac44b00e201b46eb80dd01b6009c0db81a5066635e46d88263012603bc6ef829f0652477c9248e04818f032403680c707ea10bc0af81611bf110be1fa85bb00de01b46cc83cd1e250fd606480c702ba01b42dd806f07ea36641e5842f28f90fd606480c702be0fd403680c702ba16eca4b83c3085e37da1fac3f500da031c064815f195205742dd83c1085e37dc225947b110a) (q (ReplayFast.packedGroup 6 0x5392ad2cef52b47428c17055a1827614ac26a559f8d52439a3d1c7a3108d567609c80b5037d566e2b0855b18b156662b0855b1819565e27b8385114156561ab89b193620b8aac9c22d0c11549e1cb9526ab2308548cd558f842a503aac6c8450fea0f6aac5c0ff011d54de3579536ab13156ca5d5587962a083c5535247870e228492385f2ab0b015409f5583825e1312ac0c505182955fe0718494aafb1adc381557b8c8a0cd476d557989524e4a1bbc4a906ed55de2548698a20344043f250a9870211b427b8823a152228240ac823102a2282abac059037d3c7e09793c31e3d55ce2b69354a1d7017c87583aaaae315e49aa556f90e6210c30454af8a0252ba62bc57b0e0930fe61f8c56a1af1a9c86b88a0aadb4214362556b81f202e289dc155227555a601080350755315e62b85630ab630ca62bcc350abe315aab3c57d1629558eab1954eaacb13e427e8501146940762bc80b52039558e27d84ff184955866338503182d557e5d484f716fd557635382f0aab7442427555598ac2157463c5553aaa62f62aabcad3041a2cf2aaac2c706a9554e2818bbaaaa315842ae8be2aa9f299c51d84f714a955360ae8f631fee3ffc7e08df91f1e03cc14e8f40aa9702ac45750918aba4242aa4c55b18b9551e35186a70d4a2ed23fec0350046175c3fe55458aee04ec0f393ad037d550e231846528b9550606580d503d954fe04e809b037d54f62b1855b148154ee0df80f903d954e62b1855b170954de3849370aa6b1a743be55338f6e54c62b186daaa5f46c4a0b552d88da505aa8bc5772a2d54ae28385032a53429451e55278aee04ec29484daaa43125ca905477a8ee1bc2a92c5772a1b127ca865523a5560ceca3b5521a17e1362a8fcb9d0abe2e1aa8ec209229d15060c88540aa2f14aca8b551b841a0b82a2ec70928b947568ea86caaa3313d4095933caa2f04ec26d5515a7a22432a89c215169554462b1855b1881543e10a82131505543628984d2aa17542c2af855b1891542e63c8563188954265d08be90676321aa83c6bf0bba1a62a82cc7f0ab6322aa81c21504262a22a80c86f28b105a603e8168a9ff15d405a83a3088953f6a7e8bcd0abe2f8aa7ec55b0ac62f2aa7dcc470abe31d2a7cc215150153de02e83aca9eb2d5c1068aeca9e7083457354f18a2a29b2a77c52909a953b66468563189d53ae2b484a100be016c26c54e986765312a73cc61167a3a945694b919722156c5c954e59676156c59e472b8e561b1aa71c21319fd538684290b8a9bf0cec93454dd85820d6aa6dc7cd1d49536631f884aa9af4f8442254d5842a084c53c50d38af2434aa69c55d0aca3102a68c82d0fd5533611f8612a99718f41c393b4a99313dc1c284bca98321043e954bf80be0ebaa5ec5730b8952ee24c93b4a9730e1c9a654b5890e232a61fc55d0aca158461f54b38aba158463d54af825e12faa53c4f9174951a62b89468a94b3e9c486549f841a2b52262d3c3098952761098a8aa0771724352903aa9371ab43925499866a4312a4bc21314fd523e3eb9196a90b4f2c816547d894e51ce360815509d951a624485c4a8bb1abc38054598d4a1b1aa2ac4690c8a19eaa29c21505c10dd601a802306e9513607280d32899514642e88410b75513e09584bea89b0b64a0a437586ea0db43fe54478bf250d631183aaa85f02ac48e5429a7a20b92a10c2c1051550762368fe2a83713e425fc4bf27b1505622e84650cf5503631e8288905320a42625403a43e22529f2d06b0bd94f8e04980951cbe396430b8095012610949d886051c9d4f6e35e86989d6f3adc27853d3814240ac26984d506da04dc01b50cba1961b2a9cdd3971846142453153978a06141c51b53938d721a6298ec57507464c729c5c33720b54dd63848fa2a69f02ac4bd532d815625da98bc0ab12714bb619d905aa5cb07641a752db8d060d6a96cc19106614b4e0198023027d3f3e33a8fcea59704bc17152c58d364b12963c12f21b14a4627c92910d954ad61938cfea5571aac19d86f0a547078c07352a1825606440df52918af221b443a8813106e4c5a937d1d70cf5495635e84e8a4a71af4309524986720d34847832aa127424c97d524790322112921c6b70c2540f681e8890a47f0554278522ba1461bc2912d3cb0d95486643686caa3f71acc28e84e8a3bf056c27951d5939e21b28ddc49927f146b6357943ea123126484892faa32313d42785091a12212f28c5c4ab02ae4d128c4d34d10d946163498157025145be0ab9153895604a28a6c57d298945164d8835aa27f493c222513181ea1d22897d38b1bf1444e0118224a20703840f65083a1061b2a850c33121420b8287ad16f0655222e44586c4a18f037401b509d80be111284ac39b088941be8c8902ca0b723bc816503d90de0d32810c1cf01cd40761d28444a033212c8c250138f8640a27e8c4f709f230a27e7c5f705253f2ea0684c492cf02ac4b34fa38d5e1c127cfc1f904493dfe35192fc9eab45fc3654f3f863e34fa79cc0f324853cde283942293331aac4cc4f3581da462a797c0f328a13c9604994349e4701a49cb4f2181e646ea434c1cb10d1220e2278882910303cc44048df820a4b3a264c10f11bd011602284c89af701a46bd4f1f8aba427278ec56b28053c6e34f94149e3311649cd4f1581de49ba784c2af2725) (ReplayFast.packedGroup 6 0xce49c256ad8d3a483c99556ab815624e446a56a996f22dec27c8b7ead4f223c448881310de42e4b4353fdacae4ff2b52c60515e92576351895d21715a8e575857d15c55a8655f8aeb08da2b32b4fcaa90afa2a9ab4ec6bf2cee1a62b2ac3392ca95a6ea428b80ad334f2c8175697807a0202558c1b7241d2a7e54f833715615a561a0832aad270834850569186725552b25c34106722a329e6d64b2799518eb23932a927324e46dd94631e795a3e250962aad1b546c554565d841a5972b45d51b154956ce1068250aaaf0ce4aa9546186722f7a81ac6cb10da204c8649035113a5184aab88a106722f8aaabd55705c151862be946106722f5aa59d5b329655a260f084f0ad0f2b8c4508ad8ad0b2b6c4508ae4abfb0344067834eab031b0489d83272b0156268cb835b2bfa2bb457282732b113ece7e08f6304ce3ecab41c2fb09dd5a0626e84e120cd591e31c865704c54b4659384f9164522be45792d1086a591ab3bc2db2ced584603880dd2c2143068c590c11e3559fe19c9034acfb2cb45aa84f71685430e36090c280073ee46f78fd501ea01940015603ac062d8ab3dc4a72c554b46457869d265619a4b23857925a159e65aa857d169958fe81e963eac8f03e49d6563fac7e2c7249cc9392c8d5886b108634acef0b7401b567588be1252b39c0ab11a959c615d8240acdf59bc5188507181d59be28084f9146959b637786f50d520ce45fd400580d20012b35c6a30d8a21ac8188db2acd30754a9d565586822dcaac0c3152caa0c42800c50514e93c867c88ff11e42400286cc32721b23e3c7b1824b1bf1558eab1954f2b023192b2fc19d0aa9595615a81dd069d594e0bb9405061d50f67fd86ed1fb13c863028f20a7ff15842b18c3c915f02dcb2983330d3a4cac9ff961313ca22bc85296329273093c1248dcc915f2794056809b287a59549a7965f01564cb44b68939115e599e19c8f36acbf42944f25655894215dc073819b03aa1542b29c3330d3a3a3c2b6920e9d1f188c74750d995f22b6c57b8ae513fe04bc35290d8939726844f384f91395587e36084ab05ba1a62747c6210d3a0ccc7478577241d582e2bb902b006e04dc26a5561987e587c5f8524d837e078c8724e8f8ca25884317825906661a74334866b0cda1ba42b9924d03720a4c10485f71d1e582c80a4e8f9d1e1914b29956122f23a3ab29d64b0672599444787c30655582eb149552aac3582c5f85015acaa594cab04e8f9d1e597491296629d1f3a3c80b901508225972926c69d066619a437485732c4209743368655013e096492682930412597ab32c6f5272a320c2be8c8eacbf597c299566398620e046395661978e2f541c08be0acbf58b495150d58d824352b2ed22518a9596e0f1859ca49b1a7419986692499593e05b93deac73593cb1c565982aa0c3ab2bd3470a65557eaaf8b98aaa7554c5e28bdf09ee2fc2aa9d55309fa13e45df5655986231cc27b8c92aca713f427c8c26ac9f592cb26888f0f86593c8148b98ac9b4aacb2696518d522ecab27c7c3102622848148ba0ac9b0ce4378564b867243b2b21c7c31026590c45090291735590e8148ba2ac3f58f4b0f5639ac7258f49e6d643217221b440988a1279a2daa1facbff17fa2f845f583f5219d592619c832aac8f3df4a318de0ac8b017409f4f6586822da2790cf651bf63e447f88ff9007e518c7905643a79a2da2b20c159268958fe19c832b23261bd2b1ecbe90afa2fc2b1ccc3f2c7158ee5d08b8d17322dfc8548ba8ac7340f4b0f8bf0ac6f1ef444856358236047434c563381a6038c0f656318116079c04652a383ce4a8ab17c565260558b69a79629262d58ae2b6854eac530b8419c9270ac4f0d047ee55a3ab464aaab12d57126aa15b42045623845a4202b10c3330d3a19a433686e903720a3ab0fcbd317d22f7c8548bc4ac3b4894649560b978a2f4cb058bdeac371b547f1560b88da582ab0cc4f92449585e17087b710ee1b1c1a686a517f95856575822d191d584e2b99330ac2301bc06d834f061d583e2578550ac1b0cdc934560b870213dc80b503da07a4452b04c0ad051d581e53084ff1841581600d802900da0ec41f85603965e1424b00d0a5142557feaff84fd0a02280aaffcb230a12281aafecbe1232e2b6a978d2f105c157ee277929f09d157e605588fcabef297c2af8a4880070f2c00155f5842a2d7aaf9d5470d8957c61578350abdf16347705497842a525aaf2d5e525594f069e088a0abdb224495552c38e1a4b0aaf5c12f281d57a62b99354abcf07a49bb55e59dce07a40f593768f471e8c13c54038676500c95555e3abc615742af8c3aabc731742b28c44abc30e149f353118e1a4c42aefc57b0e6157762bb84d4abb71edc43b9176973b15745ce55d9825641a2aebcfa70bd9575631f959091171a8c44555d38ac22b42ae8c21522f1573e27a933cab9b144499e524580be4912428c6ab10a1572e28386caab93463423955c789f215847aa55c581ea11d2ae1c70b0e0957063ec873eab7f1c2c38155bd8e1650daaddc387070a3012adcc12b2b6152cea598c66ab6f04acadac5772b61527610a949ca9f3084ca7c515b842a456aad9c5610ab6317aac6c07d2b1a4f9aad8c513267956be8528a6eab5b15dca868379295156ae10a82c704e956a60979068906320c42d355a78ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x39ce1068aae85030a04632856318750a062b085651891000e001828117fe2d8c57c838b841a0b1c8a282e0850318542ea80032e061ff434e85e31fd2102c1fa840107fa3ea410485f7088a19dc335924f0916414431a825927620a0498280e10b3a07b47d9838b247e39ca1c5c15d265a4194b298fe727d20ce47dc8fd51bde0b2c1af83c707154fa6b1e962716e53eceb148b1c9f533fa42ea85f92e06000c30a87fd0d3a02841fe842d27fe1b84b85867b0cae18bc7d94f499f524fa47a44fb3a65a58c49518533064e3ecc7f78ff71bf20f2c5965091968642445a653ff88021ba490786750c6a4ec49ff81bf20aa467483b89391ffe3fbcb528f8ea7ff10b46cf81cf2c6236b4872811f09d6419449c96a31e413fa630a85d500065c0c34e8fe902564f34104805b2dee467c31a8645241e069498a857b2cda273c44753cd8baa4f34b6b4fe9ae065b9c2ea8003265a1ff434e93ff041243acb5e80a11fd21b84b7796ff2e3219ac32b81a528e64a8c193923d1fc93fa60df920f032218d412c90a09fcf3f4c7f386ed1fd14ffeb8196e70c2a1754001932d0ffa1a74b6b85f91f560284029802127fe1b84b7796ff2e02195c3179671034a51cc95183271f6624e454454738a66079c98a859701cd4ffe92781bf241e367c0e786351b5a47249d8826301a207b49ff94731ce54ffe8328f2112725a84a1e53cd8bf201747d552d9a7fe319c2b28c4aa1b30284b704fabadb2511a73dc56115b5399e7338fab1cf609ac7ac4ffda62a502c0c88b0d1e9b0cdc1964e7386963ff2733ce6704ce09c47394e679cce09a47a6503586720cb280ecb130ac22c5a742d1a10d950b3e8ce81be80075c0c3fe8003059e0fd6995866b08810b3e00186cb10ee1f5c4368813219218542ea8401059e0fd41bc97130bf10fd61fa82e12b122d144508b4e859f0b3c370861500061004b8697030ffa4074322866b113a11142bd8e84a03b1b2c43b87d70baa19ec21685f904125ac4b0b4e8586f24f3481a849727f90b3e30a800308020ffc05086cb10da204c2ea970d2e061ff434e920f249e18d4222901d04b24ec48cf8379151a0b3c1fa964305d259dc74281bf2c6241548ce954d21b13a166cf9714859f1b2c8cf93b110ee1f5c96c81bf20aa46747b18f8f1d0a3f04b5882cea5b30964365886d0f864b62b8ad18b2dc65602546c967015622844b54003800600d40118375043e5b5a001d7030d3a000c995920f084e5b5a001c6cb10ea20dc43687c321925c540018a8d2e2708241704a8dad9a1754b8187fd0d3a17e4a23805d151a069498a857b2e2653d6a7a82e0951b483c0df86350663064412c833080075c54b6685d52e1a5c0c00186e12e2e2a34b8cd70103f218d2b8bc6e12d9a1754a2380212e022a36322889d0af6069498a4003ae2a5b343658875106e21b43e185d52e1a5c0c3fe869d241e18d412c8a8d041243ac8cf805103f2016c0df8191039e367c844826301a20a540f6832f02ba502c18f8003290a2db2001c0031d0f15842b18bc88007169c2d6857f0b02000cb6893ef1fd23a1c20d8bb8951b185412c97030d9621b43e1970d0ffa17e4a23802100a601740df8191039e367c13180d103da0cbc9d8886d0f86502c18f893922d62a32b8ac0e50caa175431a9387288e00841315713a7fe169a89dc0cb01ae0b62188c31122760c9ab88d6772e1d583e0ce960eae1f129ca095209a412154ab79c0e52de55c362ea970ba11a5c2615582b10c695b9e2ea96e72dae0dd433694470c6a0084b83c2ab04c55c161168be6ae0715e42bb856d0dbe5be6b7c96ffade25bfab18c0532c615c0633d8635092a0344131557f819e55fab7fd6ef2d9a5b5ab7ece8504e23f02b7dcfb91cfa09c47ad4f95983e320c5718c5d188a2e841c0822d1f2944460709110adf35b9cb7a5367abfa4d9ab7bd19f2d9d5bd62ea85f90cda4cac31a836d05561024b79c0d305b13c560238f14ade35af4b6696ef8caa50549954fe59d0a3fdc7f2912f08363022b76ce851fee3f94897841b18155bae0eb811f02b55ba606880e5092a19eab73d3890baa5b963368634adc7076487252f580624bd2b70c36d006d5b7e1b696dda82a1022b6dc40908c613c2b6cc36d0bf15b5e99585d52c8e5b560108035288d5b4e0728262ada31bb42d356cf8baa18d431c86552d9b0dd42045663acc63152b65cc6518920e0461256c996aa083457553c1a7820b82b1dc373081155862ea9620aa13558461f950906762ea42be963aaca31bcc8599650ad8f191431a56c58f861e1c29c832cad6f0d3443b87d72ad70d541339248a1ab055486a93431e670ae412048af83ee1b04273968106960c7c7898ff71fb63fbc7998df91f823e3c22580f110f11ff63fe96b7115e17542fc80572d7a1004ab556c3a07a558a0ccc19903a204a2b5fc8ef0699557e3d687b70f7221dc1a6955f267f1aac99f5567866e2eda558d69f041a559c58b47fd8ffa5adc457869d0baa17e402b96bd2d7e15e455856c1869a468643b87d72d612ac68d08ab10c694e0e9c19554ad7f02e40698408ad7b1754995863903f2591a3fed6b7115e1ff2b5dc40726555986b3083f4ad6f1754b5b4ffd863e3f6c7fe86ed1ffd473617091cd267d5ae60cd8550ad6f22bc2fc82832c415ad686496b38fa25ac619c8356ad5f) (q (ReplayFast.packedGroup 6 0x367c31a919127fa09649d8908902820c7c790955f287a0b8492485a32d91084610885d5156217e2108c0032e06084437084f52d9e2ac412c93b12dea5624b7f932b074e1914a97933d207a04ec193808d127259fcb4f4211ae061a742ea96cf15621ba4334932b2a5a5b34b6a96d280331a7489f40038c2a000c3fe8211003212241d090528033084400c80032e060454321832704de0e9c214808d16c62be46188ddf041a17dc6dd426f89421a7413796128c8704ec9f844298422000c365886d21920b2e44b82e28423006400187fd04221224829905d06f210041658c7316c62be4643820d27810b2e16586cb10da432440982e1041a5a12165cb45124a2d3a108c01900061754b8196e704220de4aa6966284231c4cb7f82cb21d608445ff8b6315f20b1c7dd892b1f910b2e1088bff16c62be4163820d1e9e24ac7ac421184221b2c43690c92cba19047aa85652a362b6a108cb45163e2d8435290cf27b221b409787c31426161c7fe401980065c0c3fe8019042212241d0844484df06cc26c421180321ff4b818003022a1a742ea821105965af4a75837504de5af41ba94eb041212842ea869d0dea10a2165c5d50d3a17e41ca83a704de4cb425084290dea0ce41068af50d52190c1aa87d10f9e1f0c81882cb2069190e9df82c12a8910a699693bf17f639cc354842906825c445b9442985c21eb4818915905971bcc0c8857b1bb909be99693bf1fd22c72108c0190006225c8bd41158baa1c4cb678ab1013e17e4b7a95892dde4caca318657004e4c1a00cc5d500061ff400c85f9022a06562449052822b08242ea9703156204548bc819504220ce413782c3159909be32082e105861edc93d8ad884232f7c5e2838117a506565a18b3707022cb208ad179022a1fcc25386f4822b2d0c59b8b1d0aca0b8437a87b5092e4f8200cc0030baa1ff42f18379022a102c244905d07e610041378019032a0ce41618af52d4e5a1c9ca88110c8a455cb26419597be39cc9e08be880332d0c5af8b4d1512243c48990910d521574a5d849911420654321884f103617442e787b700320844170426f891241741fe84011dfe1c4c35186c510da204c54682cb04de19ea165c657260d09be244905d07fa3bfc2ea9709260d06ae4508b14822b0de400185d50ffa5b9c87593cd2dae3eac02983f3022a06ac3f9833904de0b0c56c856515990b0e106938284df0ce41618acd058e08348228e6104de58a2161c64110ba1b6c433904521161f2c40282c305960b84195922708511fce5ef8bd31ce619042b2919a83572d0c5448b2d03d20c9c508807d025e360a08ad0b910da21dc86487d7022a06ac19c956b05c1109e1338354835742e443690c9084e5a2c2b281aa884f42e443690c91efe19040d5d51b1545045608a924906720964b6390ec822b2c4c8bd812f03d22802001c0032e061ff42ea87f30bf251cc001889d269e17543f985f925ea5c0c34e81150dc2109cb2980a106ea1284a75803709b2467c833813b035618d404685510cda19ac45741158baa04543f9c89d00060de41d087f32c0254ce6498af918aa0834a9956018fe61b2c43690c92cba53d432085631ea91fce5b18b3916ae2a2c59786cb08da21cc3f983db00fa5802b2ed65d159d58fe1ca84a309b1227630a889caaab194431a554d8bf20824912553185c2461e133832aa0f742e443690c906725adc170489d80065c0c3fe85d52a9a227499685d500065c0c34e91870bf24bd4b5e8ab101420dd425094eb006e1364269919f20ce04ec31a907b0cda19ac90781a5115e15428c3c89d265a175400197030ffa1a741ca83a72c2e461c93b932b2d7a096404f86450cda54bcaaa8fe8aa5f585cb1f95312a5d58feb649628aa630ce4b14966528ea54c2a97d6792c7d461e9969617074e0e541bc85d50d3a0fcc050952d09423fa48c396c90de9461e37a820d157e2b34236952e8deb0ce4b14918705c209640c887ad0c6a154481886450af61bd2a97c6410ac654baaaad32d06725512a98d55506aa0cac56682730f9654c2aa2d0a52e220c9c1a596fa9fd32a24b888fe8aa5b0e9ca9686e12a89585e58e8bf117a639cca99c2e10c8254ca44ec5d500065c0c3fe889d2a9b0e8499c9473888a19ac31a919f093e4c7244ec5d500065c0c34e889d0bf22ac425094eb09a6467c10f8635241e0694b40931495635af4b6796cd03f25b4a08ac5f900065c0c34e8114913b2ac444e932b0c8a59fa44ed70300062ac41d394730dc2551425085d52c2e18d4322889d0af606942a85545adee5622a39c7fd2e06000c55894730d3a1ba485c85d50bee483c33a863504b25514aa684cf02760c9cb7e5545aa8a133c09d83271ec5551612c954d217154b6aa296ce95630de40019473217221b4864952d07e64cac322889d0af65a3c55882e0aa5b4324b46880121920b841068aa31542158ca965545ad9a0394071826300624394aa29632a8e742e42ea94730bf208249e55653ad9e4e24b7841158dd219a431a919f027a0452a39d0b910e61fcc1bc947310da1f0c2ea833921da1914b26c6352c4f0964195561784b24922ac4d6f52dbd553643687c3037e0644197547396222c3c53c8b1708da0f6c03e90a514014ffe0e995fd03d93fa65af8b0b2c461eec39787c3112a40a4b268fb384b25b1a7d4c3392705) (ReplayFast.packedGroup 6 0x170605b85c09fd315dcad0404581da01127cac7091f290fd62b383f49fcf15b4b07489f8ad2227a6bcc3731af13af60338ebc9fcb181444680c69fbb0f4402080809f9f02548864faba28a0b8a449c5a511261bca7d1c55f10b93e563578701057a3e8a795c04f01113c8629886d6875701741d54eff820e4592766c8ef0d8d197632e930e9d1f163ca1f4e7385624e3a4d8c9b12d61398628f818e9bbf3b346fc815f1e2524ae2be90b2915f014c04648678c6a3b5c30947fd81360284221464382ae13ba2ebc1570629136e34b934281ef03dc05c40198ada0062167c0d7218d087636084ee843707841a74019ac56155497081db01cd000e00187fd059e086c19983a10aee006210dc61500060ccc34e96130ffa000c19982cf0c86136c402821b043a08242bb869d10ce175cb08902b09b2134c09d86e90cea19cc334828f04b24ec4457890f83a64722457d41109ea04ac18784e3115e243c8ea8c30921f5874a0893cb0d9631546ef846d1bed22be45791d512551dbe3b7816689b715dc193813b031a136a2ebc0030c86201410485d72c5a175412c96208baf000c3fe83330c86201410d82cf10ce087410485770d3a40ac26c84d3025604dc27a803705be175c37486990cea13841478259121e068498a492bac522f12487c34b063e243c730892b2d3539865db8bff066e4e12495d5f32d3221b45d5901317e5243e8ea962927d122be4578ff9291637ea457d43d27de522c3768dee8c87000c19982cf0ffa15dc32148678aee54fc09d95408c871a747e786e8859f185400183330ffa0b3c2bc864310cd1bd60689102859f000c3fe8333059e1bd434e86e90cea0a3c9d887fd00060ccc4338209064e0a3c12c962d0d3a087404696132c6646ccaa085330dd2086c33485f7265624acb5d80372c1e06742bd81d5037e472408d9581121e22bc73096ec921f14cc4874e618a660c9c45794c52cd644bc1a08b64925710240198929a6d624960df8815839e439237ac2cf000615b42b989250dbe1754b1088150dea3a3c2019389236619ea492c8052c6650ec37a490faac63f92167c7fd00060b3c49586438af20ccc2fb801889d70b7487242cf8d3a1ff400183331cc213ac147809f0c864cb412e86e9059e19a449442cf9cc21a7400183330dd21ff4275828f04ba07a414981f92762027c321932d0dea3a3c16786730bee2494739890f18aa324c6189663283939ce9fe869721a9243e1a5890e9cc31ff4001833309d60a3c04f8643265a1b7c12e96ef2545243e18f95091fce3e547ee857d2d9513ae48784ea96e70ce493444eb900a17dc00183330ffa219c2b9856d00061ff419982912762190c13292dd0dea0db420480e308c647240ae84eb2cb22dcca848dddaace2ffa5b9cf5b1cfa37bc6d78ab19f0a092c6f7492b8af20ccc43346438c862ac4495490f921e000a558c003041215e419987fd0d3a1754b10825d0dd2096404f962d25462a3623e93fa925715e400183330ffa219a321c0030ffa0ccc32188670412243c0f48333051e0964457922492534cac20292a2924b118c95142cf863e0b3c360815525ca367c87e490f84f65582433c2930d3a4a72321c6430ae6219a44ec6a32a39190e2b680030dea000c3fe833305224ec412c88050c8615cc2b6855906da102407191c92cb22274457d5532492405244ed5470d8e21b41bc829305820a4412c889d2c86598244ed5470d8e21dc3eb8875106e21b43e1963906b60cac1a096d116d9190e2b98643100a219e1049179202a489240ac56d0dbe588437a93892db920162ea85f88fe71b04abb46438ae615b4001864306da1bd6747932a8c873a3c995840908c613ae832817509e110a640a91ba80071854001426f867248ac170421192ce02ac27c896c80071a7410887130ffa000c24493c720a641741d09631289a07a40f581e5064e09bc2fa811484df00b46c780e724525aaa08ac6572e1219ea001c211000613d434e826f2c2604540d99350822b0454108426f84225c0c137869d2c2606941fac587262909be10887132df1084600184f52e0608441fa9015074209bc26d8c93186204ec80043f58422000c27a97030ffa10a499683f50742110c22284db09a6028409e869320564ce40fc866b0c690fd63fe970300060844aa985d507ea100427584450bf219ac104863504b258a2275c2110ffa5c0c00184292aa6555cb3e84eb2ac613d41fa83fd0c86596c91f464386960c7c8238fd507923f62275c2c3157d10a627a842907424aea108c00304224054b01953304df54ac64894f50d4a44d2108c00309ea5c0c108826f113e554c25385d50bf2082437a4429ad82554a137c211000613d41379351036609bc1d38211000613d49a8813b011a0c9c1ca84a1277e1754b81869d2d5a1014275932d2c2e10a42a891b303aa07b4b8880d101d20414afe9109048a0ce47958fb91faa37bc7c28fd91e160254225816305324432214c4a1277e13d421444eb842209bc1d397032d5a000c27a935102760234193839509424efc2ea869d08524c542bd859703da033406881052e2209142fb94c51272592a214cd9f26fe13ac86096ea84df175410880032e061ff434e96e721d64f34b6b96d5125210147d5801b00a609bc37097010c8a195c0d293150af64a8cb61426faaa6129c0df924f241e))) (q (ReplayFast.packedGroup 6 0x553e90b923d197a0fb4684892f1a09538e34d832719ca4b3c65452f58d3a1a6c34f88bf064e12ec6548ad918d648f4a7148bf8d360c9c69b8ca903d61d120f2c8bf0d3613d4b3d869f14aa12ec0f2954f0d3a29b44fe82130c3a29c42e492c59f4e17ba0f2c69b0d3a29b44fe8213118e079437186e52d6e4b1477fc69d0d3e34dc67f82211d42017c112803507624bd41d748bf89ea22fcb428f810d3e27cc1098eff14a6453e352914e9dff13d4b3d869f13e618745188503149e3bfcb328a56ad0b13f445f967b2d0a5b3cb3289eead0b22fcb6984b301be1874b4256d389ea12ecb3d8f811dfe12cc45f869d0d0e1a6c23f96d313fe084c1938d3719fe017c06f82252aee29cab69c4f52cf63e0423f82952da213f425988bf01be15ec34d85b7064e40f469e8d39089650f41de48bfacf613d434e869f117e294427c8a631dfe29bcb68857b298a0ce451456d18d0a1a2427456cf89ea3e0434f966f1dfe28f2b45c63f2cb911feb4581eb08fd3bfe37192ad23ca4b0c15e968b1dfd037e35280dea1ff43fc2f5447f8dc61b7423f80e6ad9b44643ee56cb886a0ec2b63c463086a5b1a977c0ef23761044977524d8dca1b8c0df854b24995b2669d96c78dc61a74372869f06da50ec1d8854b2ae95b0e0e48d8aad7703cc7ee5679805e59e2b5bc6e30dba162c24185c4ad5b1a1c31a56a78cba4792b51c6a71d995a862cc943ea53b3e04342868925395a7e6358fd119155a3627e968cad371a7434d869f2d33308c7e88c10ad1b140c630568b8d0a1a240ea81d109d911fe2c5847ead0f0854536568589f21404532567b82561b8c372953e9f031a143448f80acf31b8c34e869f003a028422083b0acdb1a6c0978a70a2f7012c8bd566b8bb618d2b32c21322f1564e3569592acc745f4ad956618bb6198431a5421866e40a41aa82592841427e34f8333213d432e09582e309ea432ab2ec21527f5586eb0d9016a69b4d3499056598d32184c86d9658acb737141e68f70a4c30084930565985720c1411f5621ac424cf245ec61514c627dc30d8a67117a425e10993fa917b185453188bd11c218fc31e8a0b1486176c330961d21461c2c77090df07fa07849b091d7212d594e2ba83a109a539ce2338e72ac9b1ae42cd8704ac870d04353909912660d32b1cc46708c64ba2b18c4a72c754b169628326ac5b127c86151158afa44529c1c577270503de02680f6a1af13e486b562ba69615bc287962180ba134aaaac5db2aa91ea63d482d0ac3b19449745617854a08da5fecbfd06822dc276ac4591da9584e356822d1381583e109820d160d580e4ea8215122954be01f952eac0300fc04055a1848a090418190daab1300bc1d655818226065aabbc66504c218d2ab5d3a504c5559e29a955f88c650eaaabc1ff23ed55361b883acaa8b4e9484455338c1a1a62a97c24f00fd54aea958738aa5b0a9441c552b903a142aa8ec03b010153d600f94f4aa13025c04a8e509d27113c22c8e92a9eb00cc1d654ef9f120bac7ea54e98fc21d1a966c1032599534619995e8a59f03fc967504983be4122a5dc1ff056608faa3ac04f027d51ce07f81eca8c7322463484f9192951360088017045150f6a68864aa7df019c03482f48e3f0bd49f780670e3d507620092f2a8370aec12254158ad2388a9fdd14f0cfa575a8d5c0f12356020a9f8c44908e9089e02f82269d8315bc24687131d814fbe17882f5039205229dbd3b70de54fa635c87010b2a4f062318408940f4f0450584f9140d4f365a18b5509f628429e0c5070a022cf29c4c57508894e0e81584d2a61f505432a8632a2bb122c8ae530d880e153a97ac48723ae4fdc46580b706660e6c14981f9006d4aee02f90d8a5531654b3d51cd8d56473274ac2991d294a768f584e8a36b01948da523f8396362a915c457289548a6225944aa44f027c15980e6a37711441b283b6a33f0f4c20992a8840f098c10386328eaf00f43ab51918396053a8bdc35f078a12ec1c4516587d6040c2d99674a26b175431a50a38ca618d26d8c5691b61315e7c782eb1fb5272e19a8c56927f03c404149318bf222fa48dc561283522ae35988e1123624c428384f911561ae44e548ab927e429445549cb91c2246c498850709f213d4360937f0af6272ca748921214a22a24e5c9cb214a2322758d0a305c524c689a86b913ce3ac42bd86c11262451677a94752d61246e48d9135228a08c406e80db1d62138436086b91262279c1a8833b063e3f6a8a2c91b0af61acc758c6c10d7a1ae49bf932d13ba144475851358d66256248dd135123651ec455491ba26a246c2bd806f1d564c5a89fc5631095257e07a835a92371b0435c9135123626644af51358d821ae4350930d066e0ce449a512f87e618ca886c577027653ba881d40d117d43f60c8916a9da3158427c86c89d632674012801b265a147c463813f025e24c44f380dd01b601c41a982e306821eb47588ed1206218149ca50eb8d7201bc86ac4a70b2a13ca867d2ab2c6e42027fec07100de1a543468314938f4324392884b0ab254824decdcd0c0a37ca4b6c3e309b1238647089bd138e02ac313896c93830cdc17849bd815625b431189bd1ffa2704863c6a521831b1c848c86d20bb4324a5650138412096414550018ca64caa7fec0ab0c3a25b2338c6e10ce20a4a797c44b1e5d) (q (ReplayFast.packedGroup 6 0x54407581b119810546012802b02a2475c062814b0d3a3a8467f803f05ae0994019801f026a111c34e869f036207b4660859f0906029469e8747101e11e41e083d1075e34da0a8c14b0d3a3a8467f803f018a045c6728025005600c4342868b05aa09940718f0903620c4c69a8cc1047e03ac0528d110e86092c17587831c350316012802b0d161a2416b82d5018a066407340c58ef223740a5869b02a20c9c34e8ea119fe5bec33b8d3d01e6042c019801f00621a7c16a80c48ef3047c0e8802500561a6c0a8832719e65bec69f86e30d0a1b9416b82d50ef207b246ec14b0d36054419396f52df634fc012802b0dc61a1437282d705aa057c672811f0e9e074467996330ef316d498881bf04fe34843a8c34f06ff0ca469a415182a21a2c344819882a3054c085869d1d42052c0a882d5004a00ac8eb8d0b1e82111c0ae8033003e1a7c1bf8d0919a2337c01e875107820204399873d0ebe203c6bf84751a1a102c23183b11a0e10346814751888e1a74342869f0d120ebc68183d11fba1cf44078475081a478c683437f82161a740a5815105aa009401591d71a163d040ae96fb0066007c018869f23da03161bf83af088e1a7434d82c10cda18a43bc80c50e6658047ee83cb1a99031634d869d0c52111c3af87f711ba17ec3438685299a0ba40a380c503960724327888b19c20f2c3a84ce18d3a1a6c6148213157d23762fd8d5525ce35723bcc5fb19c50dfe0a5803f088e042c019801f00621a7434f82d5058209941e080810e661cd439e875f223a203c23a840b076219b430e824106fe33c46748ce10c0a338a1bfc37f1a2a35fc2068d1f08c634621bfc779007e019434f824b03e208646b48d4d070e0dfc46e87189ad335fc0638d551ad210342318d62a3db052c01f810b02a20b54012802b23ae342c7a0815d0066007c0188ced23da1ccc3af97011aae35fc6b384630c3a357c120809906ca1c5468d5701888e1a7434d869f075e353c31485fb25ce355a8f6c14b0066007c34e869f2c020f041d78d4f078e355a7a0c0f3031a34f2685c02500561a1434491ed02a613ca0a8c15d2df6052c039869d1d42042c685803f1e7e0ba40a8818f19de352c0a390710e723d0404080f30cee35927a0c14b0066007c34e869f07820ebc33b8d5107a235926a5c2e9018a02fc0e48f411a960bf468e4f3f8d363cfab7dc6850d1213d40f296f502a613bab7ac69b064e335a952c0f3254922fe0f28cd68297007c16b96f50296022c1f78153117d5be61098aeaadef079466e414b829619dc659414b85ae007cb7a96f702a200cc018869d0d0a1a2c34f82d502960ebc30e83e3048232d418a81812df5052eb7c82d705aa32b400f96f52dee054401886850d1619b465c844f0296187412083152dff06340c096fd996a5bee0f28c9e8297007cb7a96f702a23284174815d02161a7434d86290bf632bc1af83b90fd241c40a556f9803e00cc34e869f07820ebc65683c3195d5bde34d831f19515bd688d94e2ade3463423a56efa7624ebc14856ed864e4d0ab73c2a30c995b868858ebd2dbf00541db41ab8c7e0e140d5558f825e18fcac756dd8b3a035407356d982063caab6bc4bb078a28c2b6acb9b066e2f82b69d4d515555b3e31e8b20a5b74b6c2d356c982025b1e029808aad6f040404745438866150caaf4227875e00d4113569b804200d41d753db893e4f6ab42c561097d423e816908f2051573e2ba95cea88315d41d087fca413026c04f927ea2fb0e746f440d581b20354050809d24113b0e050809f288135ce0af8ec29adb45f4170476d8eda5a146b682671ae55a16134826b1b7159ee050809f0c71553e24f850f09dd36de2fd83be9ae3133c1d7476d9ae236dc1388dda85cb1db417242df806a00cc16f46078aea0e843039338aa571b6484b5277813e028493b550f8b2a48d2a79d3b1130618d2882d19910b501fe03f810d220a052a671cce319d2339c07992e6a53b18f49fd524d81e603c469741e583ca3bfe27a88be9a7704340a54ce399da19dc671447b83e20b820fecd090cee33f20f2c1e502aa07f40f2817502e632a401e81d100de543c0ae812b249a54ac77f8d3d01e6553c69b8d3b08f53bfe0f2817502e632a4a95924d03a201bc27a929d01ca3bfcaa780f129e5553e0f2817502e632a401e815d0eae020400a810f0e6a1ce467987df103a068c1c4838d0a1a330431e965d10c93bfe34e869f1a6e0f7c6088eff156954ae65483cd1a7149360f2817502e632a401e81d100de543c0ae812b0d3a1a6c34f84bb1a6e493423d83c109fa0f541d48c8b15d634f423e8efe88f734dca958d3d01e6020439e880f08f2111c23c847b089a112420596c91a8154ae69b84f5253a0f7c0728ab91dfe5a6a926c1751a6e074403784f50d3a1a6c27b84f91a7634f494e83df01ca3f4455f8eff84263bfa69dc15302ea05cc654815d01e6168c0408d410e66446469c91bb1a765b1c926550f83d20792a79c6771a4949ae02f926b075d5006a8794f316a110ae31e842b280217ca97ad52b010122fe342868909dd07960f292f50a02141c0b296852a9e59ec07f808f242e1a6c45f832719820fb469e892f1a7159ee34e869f18c2084c569554f81fe023caa7967aad0b07940b294e38d360c9c65452f582ca058497a94e2acf7446c91e80531a05) (ReplayFast.packedGroup 6 0x3d4127803f01061ccc88c90591c5a3d0488d5059a0a238c407a824f007e020c39d87ab0e66446482c85fb20fa446e7218465237638ea83ece31049e03d414e93b105a2099c7175059a38238ec232879b1c85387607f936f1ad64144127803f233d23664468e2d053203fc0358da30b8638fc71b835f1c6606248f79059011e38ac01c83ed03e2092471e844b01ea48a446c87eb21f608cc1758e1c911b1c6472182bb0c1e090401091208e3319144468e2720fa38c48ce8718a0fb467496e8e3708b2368c71f944b0fd643ec07f907d011e446c715802123c60ab430e8240a3c732ec71682a70c0a07c411c82eb1c6a45a615781d31b1d1c6607f911b01fe1d1471b845900da014471591691c5a368c0478e3f07820fb4a258e3d0fca450407a9149101611d423c87190b4639040ea8463244e4c7c71751698492391430287eb21f65122446c0ff02e6223495e8e3c911b390c07f817303a232ec8f18e3122d2007444680e51b1d223603691d323b238b44468e2ea3c7390c22c80ff02e61d1471b835f20a20edc8a0880b03a203d423c859f03d9467e0798082a33b06247195121a0b238ca828c3cb07920f0c6b58e3f20ae38da80bc2672415214e7a58e2d03ee03d44299141105a1164035879b0bf64ec49d08e2f05724e8c71a81c91c4e090c3d3c3011c651e6e1e5845907790b4e14b8097263e099c3cd914910aa1e9c3a596e7067e0b4a309cebf1c550dce1519426818318bc7218e4108b60aac16c827b04fa03047158e2d03e2184c15383730c96214c3c1823905d238ccb12831e8c2738b472182a70d261a3c071844708c638e43098e41287e18141a7864b1c6a214c3768783176a0ba411c40c18cee030471e454585fa38ca060c2ab27621944721844f0bf60b6413e8373197638e433a86e90a8a405c0718409081610cc71b835f07860ee43f59141105a202c32580c108e9405e9d8868f1c7201ac328861b1c86113c2fd8071202e36b471a8e29055202540e2864b10aa38cc3a9832701e606246b55017a3b24724b1c943e9fcb025ca634fdd849209347158d6b1ea33d2c8288e3c9e973d046b591ef1c653d1e302845922821e0c1dc8017018d3d0607a82a7049a3b961e58ed490b3092413388589da710b471b4e9383823a4c71a81c5039238a4713854b033d3a4e0e0923a9c9321c47194d7b9c6605e60bc817d1ad60f3471f48718382484c0ba811f1c52071471a935926ed01d622c860503ea025c15380691fca0ee412687e50fd6450471890fb10e20ba403a914302ea392203ac0751af6042c9094e49add638a40e28e35020a579c46f488d9c920f0496e8e3707da38e4749860506be22347694e49820239240474ed390e20ba48f34e4982f238ca722c60506be11641df4e1da6660cb270dc3332111383638580e70cba47cca1f4ddd9bba38341e590169bbb0f0c1e38e1c949f558cb3795650a12140c5274d698c7e18f459c4d5d8a02141c6304d4b97da13e45ed4d4186722b6a691c33917ed2ff619c8bda976b2ff419b8bb49a432ec419b8bf89a330ce41a08b6e9a1b0ce45fe4d0b9a162bec1a08b1e9a170ce419b8b0c99e759546ee4cefa05a2ec2674c34116d933965b18b5709f22d1266cc5971979335622692a499a7334c13582671c91334e72282691de533465898b1709f22c72503ca072799333e2bc8444999b59dc9a14cc18d8213b265ec56d2d7122fe385964c8ea315e421f47198e323b942098e3c8e33106c2068e3a828f051c7a3829b1e95051e14b82a11ea103160a380c529c65bfc0a38ca9018b1a6c0628189064d03160628da31a7d031645f80c50d3e05fca3a4583917e34fa1bfc69d0b0507f6309862882a3079469f414786fe1a6c193817503020c7c174815d03fa09fc0a8814719aa33340d18ccf22421d9c19490fb19b20bf49648cd2828f0dfc34d832702ea063418f82e902ba07f413f8151007e01940f28d2319de025c0f9810d1a96051c3b0871906ba1a7434f80b3016e0ec46a8835f1ab10dfe0fe827f02a20b5c16a81b119825bd4690875119ca32f40f681a303a60dfc6794cbd8cee167c0af803f1a7a03cc65e8d3f254a112c69c47519a42026c037874f03a258cc0d196a70ea233ca660c15d03fa06c413f809b05ae0b546908cd70346078c67981e51a7e05dc1bf8ce519e63484342868b06920d3c17483150dd6448403891d30ece1974223882d2dce350a65ec59f0b6a35042268cc10e66201ca388cbc998335040e5875f1b1532f634e869f2c023f741e083a91a6d07f665e8cc103fa06346688cbb03ca332a668c69b233932f66748cd1197a03cc67486e502a200fc34d826502ba0c9c0fe80a50e86450439b80830496344433696ef1a8617ec69c844f077932f634d8cbd02ba0c9c33b8d3c997b33a41328cbc99e3116c41c4cbd90ca32f2674c69b0cee33a46ab83cd1aca3b4c69e4ce987aa0f2c34d8d591da634e2671c05f0761248e075892299a309944324cbd8cee33220fec69b064e33020a8c15104f61a1cb72415199a2099465e81fd02a1338634d92b483fb0b040fe83cb1a0933463368cd091bb237423a477980b21a7434f877899a309fcb5648dd914a20220a8c15110c91de61b696ca82a31a6c0a84747881a4fc20a8c15d2569052e020919e818b1a6c062814b026a0c9a0a5c0c50296)))) (q (q (ReplayFast.packedGroup 6 0x531c0738e3d08be117472088691c75054e018887102a6558c4a38e3082a70644438815300620bb466a41539c72031c01884591c860aec0a9824690e300c443882b90a8a08fa438c8711c6a183c43f8e391c863d1e22c8cd5818e389c04a81c3021624fc896487f85d252ec9f8487b86ca0efa415c2af056a38c47179563049a3f92084c0c71c4e0094015864f250e042471a91d305d638b23ffc15d22a9114e22980828df709343f18453800e08ca1b4c7651cc90d9e49f810b006244b4176c2e90485054e16e9152818f047c7148153018e048e72182bd056e4fc471a40c7823e38a40a980c71c620abc71a82ab27e1031e0638e2d1c6604840918031060247dc12140c7818e3f7471c40c7aac60bb4720845b018d0d4eab1860508d63d4471540c786a601a408f8e29012a24fc8a1914122e643ec71c860528be031a176d4272ac653341a98069023e38a404a893f228638e41768f4686a7054c07280d1023e38a449f8025005602fc0e381c51c8238d482f85c31e120ae47218d6b1c6238b41268e391daa0bb61e6919c82a738e40a98e4305da00ac012864f06d2039c66a8e2d127e03a42e1936f20a23b546b541538c9e054c71a836702ae0d4a1b3c02b004a193c1b480e701d2054c71a8cd51c5a01a408f8e29012a048c090893f19761bac37d86ff0d3239040e3862b1c76114c29d91f110561612176ce3902a638d466a8e2d05da21ec72142ed823e048409183690056009432780e71976335471682ed01d2054c71a80691c52025449f887f0d324a5c37f8e41038e1d4c3ff83670c5638ea94bc64f06a60bfc719487f8df60c341a9487b9fba38cc94b8e3086d30da4438d4c71c7a170c95e8d6a86d3054c71a83691c660bfc4384369823e38a404a893f088e335471680690ea61ffc1b48e43088e025449f806922e620b471c86050c950da6223846708ca38e47208e3b06cf14ec43f415382a60d9c08f8e290242048c65d84e70d3218b49f8436782a608a408f8e29012a24fc0e28cd51c5a01a4090812305da1d4c3ff8e4106ce38ec29d83f906ca38e21b3ce290c5e4fc2176c2ed1c82115c71c42ed997638e417684511c750bb631584e70d3108e69b780e684530094015864f01d2531c07384611c79054e08f8e2919aa38b4012802b0c9e390c0a980e9298e039c71e845f08ba38e47208e3b0a764e74a1f887a82a7390c08f8e29038a33547168069012a24fc9d7942722e6450c87d914102a638e43028e451e320efc71b83c1002e0da41b3822904720bb44578e330e4a35ac43583cd00fa1b1471f86d514e14ebe35e8123024232ec2ed869899ab1e9c66a51f799761af4a994cd5806208fa49fc93f052a00c411f893f19aa390c1549470a373053c83991ba99ab24fc14a803123ed24fe716864f052a0a9471a829f1c5e0a9c7218cbb0c5a587c1a448d98b4633522c3ce35039a39040828e350392389c0e28e29023e193c0ba81ed0b0e43923f1c24d127d0ee61dc8e2d0cee3f7471843b980820d7c22c83c50bf60ee43f6873d228201ac27a86771c6203c412780811c564de489283011c6a52ec43891f31c5d1d360bb915486130f2c22c874d039a072c71a8e27055e0c242fd87e286130abc1e5845906121f8ea63864f1976363c0bb8e3f0b461f8a184c6051c5a0c24751474d8796531c22c806b0546025c8f888390ea641c439987ed23721d343028e2d275e3a8c71582e9007e020c46c8e272dbe46423a6c0970546116403594c70e9946e603594c70ea61fb48dc5625a762090471781ef2c2f0a8c12d5601a76238b275ecebd076d0536175814d2c2d579e87d8e64a98f03cca66464f9c72193ca6352b587864a0a3f1c7e30779193e95a8e3d0896193c71685c3039e074c6b58e291c6a03cc43c52b5a99a4ad4ab2c66b1c854af607892bcaac703c4a66555781e254baa66c5c31ad5193e0e885c30c9d51c62a28e348c9f51c47218e270c9e35aaa38d47103fe38bc0e781d31c520ca471a54c783a2389aa38c0e123ed51260ee9688a87f20ac3f452b5a84e07440e781d31c4e38a471a864f1c5a4ad443c542788b238e2327c0670c9e4ad607880f3256a38c2327c1d31c6a0aa40ea8e410dda116c0e78e29012a07043a988550c9e17ec9d893f1865238ba9e6c0111c5e0efc2fd93b0a74752ec04b8e2ea47b0ba411f51ef820a38c28dcc5fb2371236615693af048a47bc715471988920d841fb45c39c721c6472193a30e32390c6d18e3f0b86112c446c66b1c79170e07f85c31c6e223471687191c864484a2588d90fd6389c87d91e702e60ba491e8e2b03e208cc12493a38cda38c283cc1c900ce0bac3c29143225a1e0c00982388f0b00340078784a02f03d414a82b9056a38b47178f4b1fba38ac8a39079202d221e14a82ad055e38b471a81f505d608e43b28886851b0a34133824f14f54d6671383091c694cde14b826705a14cce2258e38a593056c713520d8396071c7138e29241a416682c8d6aa57b19dc71852b58cee38f2905c3cb079a38f42d98e3ea3e7025c1509142a3df092c71983011c5947b690e9336a3c7072471983011c4d46762718e3ea2430a5414b8299053a38bc71695571c85446e12481f1053203d423384651c8238ec04c844b00d641448dd87eb228243ec8a182330396071c1748e27241a38a282cd0511c62) (q (ReplayFast.packedGroup 6 0x38cc22583cb298e1e1432785431c6e0d7c973807502ba4de42d781ec818f0aaca3740c19c721e142e18d6b1976111c3fc86e72de619b433b8e431c7a21c471689832dde20ac308861d0c2a1d1c71d84631c820c2471780c1018e1a623a3c5c31ad60f2ca6391c12282202c3a384751c6e102c2bb83a890e3099422385c31ad60a9c434824b1c5609ec71781f506e521a62e18d6b298e3b92415d4bb21e20a423fcd6f304ca1e142238cbb0cda390c33a86e904fa0a147178e2b03e60dca3f3c3cb233d1e163368e430f0a38b43028e388f0b17ec32782ad005a5bcc19996ee8ecf436c120445388960f0c91b42ed9c7238b41768e2b0ece390c7a094cc85db0a6403594c7088e3d2c721846508ce38ec720809906ca414488b80bb0c9e072c71385c31ad646ec3f587ed21f61cf4042845302ba0bb23b3c2c122364162293c2c11c86119471d84671c8241441b2809900d6531c22381f703fe38ac7178297222e48340a1c1cb039a4d62091c0bb0246215c71341238e66149c71a875f0392050c07480d102464ccc9b7452781a2193c17e834888ab00fc074808306cf093c8f74353849a0a64ab180bb0c9e1cdc3c180850df605749bc82ed85d2056a123c4591c7e0a74ab183cd048e38bc04b82b11c5a3f7476a42b19c7e0f348928e971c6a0c04713937903925b82123c29d2ac6091c9d88fdd1c59091e1e68ed52c0108a604c8e3a824f0aec307802c82470194813898d1c5e38ac04b82a1007e43da084c1231c5e042471c412388aa4ec488c85fb10f638e2084c2b906ca44643c8845502124c7c7158db72741042622a8365223238c46db82b90f225894132908c818f0be471940bb997638e40918e29024a049c05d845908ae11442258e431c8238ec71e854b0c561a6437c904a81770094015864f0176390408482b11c86119c073936f05da04241588e43105602ec7208229048e38b471c80c71c4e019c49f80250056170c73990511ad638c492f83530fd61fb487d873d0df6051404243539c7241441588e430176390417685c31ad6031c713893f00ce0424114882b24be46ec7498e3a85db0ac472182471c5a02ec72080250056170c7398d6b049a38c2158c1090176390401281231c520ac471892011c7a091c716893f1c721814828943d1e310ac671c82471c5a02ec7208109004a00ac2e191eb1ad63d0471e4109848e38b471c80c71c4e24fc176810906a6390c30290791c6a0abc15a8e311c5e3f7480b91471c7a1e243f6939d1c8a38ec8238e36821303941238e2d0176390471c80c71c4e042c05f94c72ac638f4718810905620aac0a78e431c5e1d9c30295e686a7091c71680c71c4e24fc08582bd056e38d471781c905d61f9a176c2471c5a02ec72081231c52031c713893f0216152c71d809905da0d4c72182bd1c6a07248e54353824638a405d8e410a9638ec29a82471c5a38e4302939e85db039405d8e41018e389c08580bf298e558c71e8e310212053c3b087f905d9091e12381231c52049c09291f685db048c7148e390a6a152c7828e3a848f091c1568e312ac6031c71382b91c6a07241598e2f012e0d9a123c1231c52049c019801f004a00ac0188cbb047e0904306969c84530094015864f01d2531c073845f1c7902ee01880bb1c5a08a415c923d017638b411482b9018e389c0e58e39024638a40938125127e042c0188cbb23221da43f682ed225a025c04c80111c5e38ec1df85fb048e18c4185869885db00c41764229817638b4018822906a6558c71882ad05db0bb41b4c5fb04810d4e71a83531c72042c0638e27045246443b487ed0ec602ec71681cb024638a40928067127e00c489691f3002238bc1df82b30bf64d0c12343539c72042c0638e27045246443b487ed0ec602ec71681cb00ce24fc1a9912d23e64f321a9c1231c52049c65d95631c620ab4ad085fb05d908a605d8e2d05d2031c2bd81231c52049c0188527048502ee1a98e311c7208a4721860506d2031c71381cb127e193c43480bb0f0a41e4174887e90d30d4c7188e390452390c3028369018e389c327887110d20bb21b4c0c71c4e042c15582af1c5e38d41758369232121c61a98e31018e389c0e5893f0216193c65d910b02ba363a114c3531c62031c71381cb127e042c32782b1045220ac896886985d2251a1a9c3532999217e3028fdd02a50d4eab180c71c4e072c71c893f049a054c3028e4306a620ae04b80991c5e18bc71d4353818e389c49f81cb1c66042c885912d02ba4de411cc2e910bd054e97c944d077d048e09183531c860094015864f056208a48e783531c86031c71381c3012a38e4033893f088e119423087531c7638f43f6836520a20eda091c0c71c4e054c716823905d638d4174812308df193c1a44239824638e4012802b0c9e08e4718956319a908e6223844b0471048e091835382a638b40638e270386025471c893f0c0a116423788691c62558c1a988711ad60bac4158e3490d311bc71c81531c5a18140638e270556221c717446f9c72054c7168605018e389c327886908de0bb44a3c2eb10ff0d2471a446f818e389c0a98e2d10e20bac71a8e3908b2070c49f809500ce45cc41688690c0a193c23748719e8e38e2434ce3908b2054c7168605018e389c0e18095127e042c174912d05db38e40638e2702160094015864f01d2) (ReplayFast.packedGroup 6 0x26471d8039019a4aec715800d05d201d471381091c62049c399875f2859049e0938038828700e48f78133012a38a404c8e3b012e38bc01c936f028644640bc93b08287170c6b583d10072034c65d8807276238cc30686bf05f21a64ae2854d081658ea099c0751c4e072401c80e901a2170c6b580651072450c3999141028604240998e311c6e03041278e2b274205e671c85fb08a5050e9b78038826701d471381c90b8635ac032803901d220e439980cd019602ec65d81091c6238cc17c8303024638ac093ce1d1c71048e0fb91ec8213041401c4083807201d4713822b1c6a072407480bb0c9e1b0443c83191c521a5c87285c31ad600e40828e31049a4dbc03a80e91c724d141e580c70a9608a203ac039020a38e471881231c5a0a642e18d6b049a01d43999119223a020c0848143046a005c1dd410980ea1ccc88c80831c62048c71682990b8635ac126911d017638f422583b7002e08cc17492131c65020e03a8733024638b42e18d6b07960f3471e8e3f0286138c0848e4080eb170c6b58e31024638b4126803901d202ec327807502b605746bd808480eb170c6b58e31024638b4126803901d2033406580bb19760ba436081271c8213942718e3f079a115404180851c56010403a906723da38da093c2990b8635ac126803908ae4dbc82887e70df600249608788824702ec32781230f4e056a091ce3902aa0574718803901d203442e18d6b02461ccca978612824705540ae8e31007203a406885c31ad6446471981791d7e38ac127952f024617ec1de84590c1e390a084c457223200e42e18d6b077a0f2c9b74039807238e2060c04107a2467a03ac0bb0c9e05740ad82fb1c6500e609980391c5a030471e814300ea0a642e18d6b049a558c05d864f0e2e0f3471f818705d2042409385c31ad601d401c8e2d049a0a640608e3d0286558c38b83cd1c7e193c0e58e411c66482c4c2414585d202ec327815d028a4b220c3c0c11c7a170c6b58075007238b414c824d028619ac7218237284a1e220a1c6052ac904ce22884571c7639040608e3d08be170c6b5813307820f1c9058ed3092904ce0608e3d00ea00e471682990b8635ac12695631daa5592093c075007238b414c9563024e390c22c885e824f2234060c075007238b414c85c31ad60934ab1864f1e820bb41e5844b1c860304717809f056e039c0378e270266226406340c1807238b42e18d6b00ea093422583cb1e82390c17680c11c6a0af409381331c4e4acc04e80a11c5238ec0e383651c82138c1a987fb03260fe2099ccbb038638a433481a51135049e01c8e2d012e112c2e18d6b079601d414c824d2ac6031e032925e818300e471681f5012e112c2e18d6b079601d414c824d2ac6019492f844b0b8635ac1e58075007238b414c824d018208cc3c4911d0e661f8c00492c081830724093403980ea558c2e18d6b00720a5415d82b31c8638bc0608e3d089e38e41e580c71c56214c09985fb0c9504ce2e18d6b00ea558c01c82950576390c1598e2f018238f471c83cb018e38ac160844f012e193c71982b1031a04cc33d40c180720acc71782bb1c8601d4ab185c31ad603041e080c71c56050c71983e907be38e471f8e370772091a0a1c2950576390c1598e2f057238d41e095630b8635ac05d864f0286061c399808502ba38cc8aa885726f1061e04b95630b8635ac03287f710720d0c32641438576509c72140c7807e093c041873b0f564cda060ce3900720acc71782bb1c86030422c82b91c6a01d4ab185c31ad6019406382d31c55031e0fb93568183170c6b58e37078e030401c82b31c5e01d416080c71d2e0a3471540c78b8635ac71b83c70082030401c82bb1c8611641598e2f012e0ae471a829501ca01d4063824f1c5638cc12386d50b7e06340c38494818f558c2e18d6b23c646d2060c0390566555201cc07100ea558c2e18d6b00ca193c01c8e3d226638ec04c8e39018211441b2824f0cd638ac7198e432742449475f8301053a17ec71a8e2703921c8a060c0391c7a01c432783f30182390422f92270cd618da060c0391c7a01d42e18d6b0176193c06083cd0cd638fc72180c70286072c084ce2702ee056a063c29d06ca114404c95630b8635ac032914322820efc14e95630b8635ac03292f70e66193c2fd93a11c561ffca9740c188a2026401c8e3d00ea558c2e18d6b0cd6390c14e80c10e3a46d42fd803f274238aa060c5c31ad602ec3278143039a072c71a8e270212056c399815d010900e603a85c31ad638e422580c10bf6183c721829d018e00e41278e2b10a6192a01cd5630b8635ac3f380390012010401f88611c6e38ac3f585f703ee1eac8d78222818f170c6b5873322321e6a060ce3900ea0b042e18d6b0c9e4e84715803f049e1f9c39d87ab20fa0904293802c80eb38c433b80c11c721e142e18d6b0c9e38f4a6383cb089601d471d91c12282202c0638e2f013e474c716866d08ea390c9be82a710d2383c1258e2a824f0ba47248e26818f096403a8e3b1c7238f4060864f018e38b44c181270c75031e3c285c31ad647043f2914903ea0a7c440866d1c66390c2c39617055e46a203ac0c10c9e02848e98e2d1c72170c6b5866d1c8638f41538869049638ac33a8cbb018e01d43748285226a088203ac5c31ad60a9c434824b1c56031c71783091c82))) (q (ReplayFast.packedGroup 6 0xf4c1e78e14911b403c1ea8e088247048c8084887a9463fb2440c71328d121fe15c824490f7158c1c384f9269921e642e92fd108219f4a0348718b4a14f423483f30ea121a68c486ca83bf144c0ef90dc90c306ccad8485f8f7a0bc2429c6ad2131210e2bb8de890630ccc9aa482b89424432412c64520791ffe23488928ff33a94a60919687670ccc1d947eb89f652823f1c56529711e9e2e4959288c3118400947a38d724c423cdc5c90c7a41aca0347898b92501a3c2c713297908e634f82388247048c80f478380be089a3bac28906f2516443689c710d51dbe0c4808e8eaf00642028cd901cd1d1e33092e88e47188c00144d38aea134a304c4cf08a916a62df91b288a701746b842e588a6334c7234251820a07b20cac4ef022e57ea0b8ca7b02e22bf409588fb11fe42fc3d987ad0f1a210c3dc86210c362ca459582130b9208b435682e504a2564c30582f505e20a6c078864508b2072419a912b1db6588c5974171961e065459781710c42186c53d8b291656084c35496291f6609ba19fc6b50636148438786d6832b04ac53d87090d6a1884594821305ce43243e8930126122c3a0b8c5c70d6a04ac47d88ff120223f43878a7b02e21b5c30d8b2b0c422c3c5948213046a0b9c1bc87b30f5a1ed486487cd108640c441b87d10bda1b6431e85df0bc22c8430491a3022e4c0401b8b2f00aa1aa478e8b25067e0654593433f86ae15f42d4835b067a0cfc377863b889e44c2304c5e10fa22cac53d86950b8e18ec1ab82c1066a4c0418c8b2f045659c435486090cf61bb423484890b522c9a0b8c6950d261ad434d8723063605c430d83708e471b5453d8a0309ea1a5434986b50d36188430d8b2906e20504109812b0e3b0b9c3b787b486e30c4c18a82b90ecd08ce2e4823283bf127c99e84d300ba0eb4019837109d213bc0ef816f02b635dc78d47178af64b6a37dd0ab05e11a8635391808c9f1654a3e463b8f161f4412883550456524a309c78b04a51846109919a8c1b16542e1c4a7265116be3e8835688eb112c23a4587808e0e24a7480a68a9b08549c045458b8e19f49ee8634817702ec349941c8a4f141c85c448f8ac256a2242c31b08e314849dc446fa42218e21fcc60f28350ef61de83f91591115602e92d3075d114e0518cd31de209c47814447814609a47a443f9a7560ef41c08aba877b38849d543bb80b249f21dcd2390e090ed619b8341178d0da622e840886cf043c3ab43538fce112ca44430b80b6460a184c70f21b90c1632983038d7256fa17cc57d10610bb6320863d16910b4e01a8263056e366a11ac213046a0b9a15dc6b70d5e18a2158c40125290a360c296d8844700c400f822280a3014404642858f4617b2123c1e121bd08fe389848e84731c4c46242378cae4a02119c3870b7507fe1d183b4832707fc0c991e483ff1a94351867d18f632141198c8115ca084c17087b30f9a17bc0ff861d184108d69e885ee8453084c57241ff870a08a40ff42338d461a9430a8c848453127c62f419383261a8c3528651190907fe1bc838518be143c41241938cb21a9463b86a50b1a26bc4d986a12621061e0508463271905e62429052828b3c44765815f1bed050e0ed90e48267377c0998e9d02ca3662099c16302c2360a093d6710c69048e6ee83d11c2d0426995954d0c65030e24f965281835a548b5825b0eea065a05dc4010c71021601b902b01070e4c46d4075aab255246324039889a073441c4013857a4e42007c05921b100361fe92e8800f001c01c8105224238c2003c0071c7200e4225936e800f00340038e2d001e151401c85c31ad643cc1b38e2a801f001c716800d001e057471982fd0639003e042873b0f561ccc88c800d000e38b40848e31001e0c141858e39002638ac03a8e2f03fe422470d829280eb00e40749336802700e49b780d1019a032c05d8cbb03ee048c71b836908a5003e01c800d01a211ba003c64f000e38ac0f8803901a20034009800f24961cca007c0071c56170c6b5803f002600e4060936e800f004c0078733000e1e243f685c31ad600e49b78e39079649743f34007802600e403a85c31ad6020c9b7800f0e66001c719937902ba08e411940078b8635ac00380c18fce38e2007c00d0b8635ac03a8e270106004c01c80e900ca32ec88e800f107205140e181cb21f238a47208e2f260a069c92c95fc801f025c04a800f1c5e38a42388232810704247188013001a01d4713803901a2170c6b5864f010603040e58e4126de38e47a0923b1c85021601c936f01d2170c6b5808520a238e2060c1091c6201d471385c3000a35aa041c0751c4e00e407485c31ad6025c04a80c31c5e38a42389106802700e42e18d6b049a47ba006c03923de00342e18d6b0026093c12681331c5607dc7164013807203a42e18d6b00ca01d47138e350392020c8a187830ec6030471682eb0286004ca1640c1801a01d47138e350392170c6b58065007203a404188390e66034475f81271c55020e0068e3500ea389c01c80d1019a02ec04b8099001e38bc71d80831c5607e495d8e3702660304399911d02863afc716414385d608ca099c03901a2170c6b5824d047e38b2060c0390b8635ac060936e8107003403a8e271c6a170c6b5824f010638b417588cc81074e8c006ce35010638b409981431c6e02ec04b8e2f03fe) (q (ReplayFast.packedGroup 6 0x1bc85b88c726fe16342bd88c9298a0cd419d818f861e22a2012c52d042204cc20a806f00da3e049bf8025118e063c0da81b303d21df470e4025a6fe15ec03786010962246c470858d03d201c4012801b027e23247638eaf104a230c302903c882b13d428f8517118e5a144704133842201bc03680250036057420a84b1026510560ae821100de01b4012801b082a04ce09f81330a2e51ea20ac41504221444a584415842214b4468806f00da10544ce89e70a2204cc298c12b13611056468853102ba084406e80db019a01c403781ed0a461a0c1748351082a315c789441581ba036c34182e906a201b44688071082a058c6f782eb1b991a0e06d80cd02ba01bc036821103da148c099812b11a258444d889348a630574038806f00da009400d813f134204cc35184f50d8a4bb443b89210fae4c24187435980e201bc446934484230d641bc852d265a02ac46880db019a0844aa581ed0a6238d448e8f1709ea3ba2298c0ab12ce14042988f17123914c6038806f061e0cd4a11421191a214b4996807100de01b4298896712d60c3c44683351e82238410885610d06513c0c74f419ece25ae296932d0156234448e8f411e2e13d44b54f418a5a4cb429888d104223c5e81688770fae52141ad8209058243c2298c0ab19a624742988515216d38d60378f4086b30d6403780db019a38d40f68f171e831b04aa74f1781b60d640668e3503da552c0378071111a01b478b81330b6a4d1278bd47f1c6b2344296835900de01c41878335111a01b471a8f17031e04acaca4f1791a21a0e27a896703d22384b2b857b06ae1a0ca504e3599a60d624bac4cf2c890d661ac80ab123a234406d80cd00de01b44ba954b03da04cc0958e3505c643243e883571dee0cec4bd4e3580de01b4aa5947f026525d6055891d00de01b4298818e92d74dfc2bd858d1c6914c6095852d1c6e4cb21acc5310a2a14c4296932d0156247435384f50d8a21b44098967114225ac296932d0156247435388d109ea1b1443b87d710ea20dc06e80db00e201b428d90eb11c20d444bd8561067643b42d68f171bde3e147a083588a6314b499680ab123a1a9c46884f50d8a21dc3eb886d102614c44b388a112d643acb58897a8a63036c066850f03d914b62989611209e147429685312c221c24242954a8a5b01c4055852d11aa006c013861b0c4225cc112897121e2084c336895892ab25547af452d8a625844827852d28f514c646880dd01b6189c2988351220e186c4ba833b269d25d6055807112e625d446a4f1780e201bc78b51078c4e50ba878c07100da5aaa298d04f0e121abc06d90f10a6208c42bd83b8a1e3189caa5947b0e121abc82780db0b6a0ee278bd4ef1e2d3d9e0378071111a4d1c2c6961092b33d7c79e89558c0a3d9a4a7d4590b9255ba468d3170c3a255487889590c4623444a7914ea1ef38443499328a1e7093c6eb482580e2209492950f18c4e4c5a866c05d2ae942de036806f031d0ade3198639056e55aa7e5c6d91f9542ae1a388be92670cdc84c893328b1013e027808aa1530ccc1455021813a408283ecc7f0afa322a731c2671cc53af6199829280235b840088ebc9cb7024c04c8e5a8a8f151c231963a815311242088473231a02a283cd02b09b10e3625d804b071912b625784ad006d41ae27884a70b3941662278478a0a707542e244618e1a1182828c0570449412e31e930283eb07d414f825aa02f178412f86349ae735cc6f75011812a486a807c03f04963ce27f2c5c9042617ba7eed3cb0d893ece34f92889ea313f427c8b269e97014c1d84f47894e13b279ac7031ce61c12782d07324613c0e04b829722853bc66cc91db23750a1631f82c7041e0a12772cee5189a19045ad4ee58c7e18f459b4ed584265454a564ed388ca50ea75fc40125d13a760c891709d271aa42be86f28df71bec1ab4e89a2be1112724c3372532584a723c3f32c39391619b87c11e9905a628281689c87011489b877e9c8303fc8fa4e3facee00dc2f08f1a90f318f443c4e3d803a56224e5c8330fa2272c1ab472d8e5a382a4e5c9cb0b4d0e661cc88049c7715ec8a24e3988ca102271bd5db05c538d6055891d228a25ea719c63d0c2138c612e86369c5f1a548c24ccd8d860c7a06bc0d72cee1b0488f8ccc9c5b03ac9dd44618e0a11849614e2ba78643820a6c1c9029938a634a83709487290c60284fb145d290e27b84ff1485389e5fe8c6c854b18c434c42a1854a0a847bc4e2191565232690ceb11b650dce22d83729a3334646904e1d9156520270dc3ed0cf53856329950e8ecb0cb419592310eca451a707c34121651f8e31e87e288c3041c2304e0b8ac253226efc69f27b537760ea92ae9b6f113cae24d9988a2521a6c1c40d0e3135ee22592b48327167c0c94d778e164c026b8c1d10e9917762ee95769ad703aca8e4cd582e64b3a669c5152c5932ee0b0923e87d701c4913428d87d60a324d9c6b92d4126be0499508931b127cb154985813659e20cfc1d7033d0066253801893074334b2849478e1e4dc249fc63d248d09de31f82769203158485448fd8aee4f4a064c4f5019123ee14b8f34919b15e4ace48c58b3e569a44dc2db2a0d016e02d90b6911309a4444489980ce07248b9489380b20db421a83ac911b1a3c7444123824637741e683c9078a382a091c123111a) (ReplayFast.packedGroup 6 0x176c433476d8ca647923b4c2152b32466a341c485146d17963c385e51141199e33386831802006c5dc8c030aba2594357869b0e16194c6bb945d066a078410e82b506921b3c2498c05136612148eb8a430cf611a406e449380361c2c747849324dd1b3e15a82070c4a5512341c6670d063034608855f0c7a194ca2e821d04b21abc6bb833527511a0e33386830d5e194c1bf8d7728ba0cd410e82590d9e0e1c31e8ec90be6084c55e46cfa74e20f2341c6af0e16194c6bb945d066a07842bd821d04b20ad41a4832b0f9212148f28837146e1fac611421da52a087485146678c520dfe00d8ee121be078432c86b70e16176cb0e95552c72189420493612486219cb2c802305ae0dfc37291b70cf51896347963b0a8e199a294c46123c914963858e1489a7006c256930d006d0c2eac88b2685d70b6434c42e5a77e0b62166c6af0ad2149416642d980364842166c01b0b124f14230858926450b160a08f46843f0e1c5dd421d8bbe4f020a7c6af0e1232f41dc40dda17616b206dc3350655033640a830a81930e4c26940ab803602dc1d982d505ae15e40df902108fa0ff4b2740719ba21814704406f86be0e22036c12f27b1018e1248ca4805315f47684025a106169a00dc0250052463c00d40278ad24d2200dc01b004e032401480dd01b601b403194e31b8e1a0c6c78dea80c7018c064802901ba036c126824b05ca33846c74063804e032401480dd01b601c468e8f451b1e1a0c7c14027843a032401480dd01b6006c013945b1b1e018c172824d049e3bba031c0dd0052032406d801b004e516c6c7807100de01b40318d971b2a09246c9406381ba00a406480db0036009ca2d8d8f03620684312821d11a201c403680630156372c6e98da71ade3bbc16682c5012a070c901873f1072112c10f85b71e8502ae06e80290192036c00d802728b6363c06681b10342009403682d9049236a405582e905d64ddc6f140ab8226070c0368de7019202ac0a791b90ec21da46e191490fda3c646f6862f0eda07d46ed42d981ba00a406480db0036009ca2d8d8f004a068431282d911a201b46e08db91b4a0b3416280950386044c313832505d244b422b844b1b9216dc6e24027843a032401480dd01b601bc0368e9b0a52538c6c78027049235f2294c16502c6092c74c402780de01b4a48401b804e0b6400d852904491896014946485b300a406d80cd05b207b2297c0c51b190b6616c8029004a534419342e5843a032403882e502c63d641258f8285cb01c40378ef304963be216cc0cd2bf2037416c821d00de01b40138d810a5e06dc131876d1cce058c172452f8ae600940149355064d087610e80290c4e552a294c625043910ee0c88f4c884f112c1db42318a6a102210fc07100da376422b8dd2843b00a419380248193032447886272ce5063e19b84272051032601286c3064e00a6014851f031d00a621d8231031e0094014831b043a23c447288ed28b21a942e4886b0e4a125c064421d843e10ec0c7802500520c6c468852f13a23e046698529043a0ccc3fc89108a5300a4012831b0a5e1b04038806f031e032434b8319066a334c4ce84a7136a15747c0843b13a22344294870b0c220b0c31e89112086261a297c21f005210ec0c7807100de516443688210a5e3aac66986c10192129c300857b1322125c34b89a90632157429e83f303d239ac319452f843e1a94297421f887608c40c7802500520c6c4e689dd2122087a341c07100da093c1248dd68a5f00a40c78025063601b42e482130a5e3f942f683790c7a0fc424390c1130d14be42387b7295910ee311818e843f01bc365834d13c63aac669858d043e265a118c61d031d087e27c88e0831f02ac46a818f042625c430a8029004a0c6c99680ab11aa063c468807100da25cc352821f05ee08c4395824f0492373a118c025015600a410f82f70d22234419c8d7712f5087e01480ab11a201c4037821f066a0c6435d833912f5087e012802906364cb405588d112e623bca2c418f804a00a418d8071031e1afc108c6510875063e055932d229e25ca014c0ab11a20374066801b004e084448e88d5005257e410f82d9041a0b1c11840298156084448e818f12ee02ac01488d4846301c40378ef324d20bac79d4029804a1b4c36786d511a202ac037802900363bac199860126fe13bc2bd82310b1a40dc4bd95a50412084ca238970843b08fc10e452d8d0217ba294c8ab00de147ca408eaa8a4702fc04044158e1a55f210ec52f091a08721acc63d10f508763119604842347f4012418f999a0092099c63d0b925142064c06f0a3e0872012c2110a5a04cc01280c9118e22d40c7856f0a461efc7748ecf22fa22cc1bc91031185063e0998025019222d410885111c4103260f480c9031e0094108807100de147c85b812b115613bc4468e371241063e012852d133a03261088529027642da012c13304220f0429688d100de01b4012812b082a398445588e100e201bc46380c906b215ec0c786a30d4e1a9446488a911860c3c7fe86ff24a5063e2b0956d0d8a21b44358875102620848188837031e232487588b90932228497e8379083221c445943598ac201bc1ac84f31d7622a424b84a70d4e521481688b9041221b486b884b0f0e0de42f28930882b04ac28b8414831f01c4037888b1dea0cd40c7441580e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x129c66c4b65840e18da563c5610aca2b1a595c347068a1206240849101cd28be1a280e694070a2c828828e877710fc1dd844093cf031488848b98d46156c2be956c90f7263428783ad1dd111862c6870d08c11fe62b18561186d10ee31f919a8643149c1908c25029e30c45e28b7f185210ec60a87f9145e307a21dc561087618f460487f9183e1004b0e8c2d1172125c71d93288ff315f48a2443b86821aac595887d21ce307c8ab857b0ada10ec98a43218a4e053c6188bc506962dfc1a08c29064234d46c689e727090c860f483208e63143c77445e5893217922a0d0b12461149e2a087f910f61cc45b28bbf214a287c2838527133221ac2be8a0317792d9674284f50aee14c499e47318a82053c0ff87f910f61a9c24f934b0a1e04acaad82e30af61cc43d6487b829e2f1c43d8c272716141ca94487ba69604ac71b47f98a821a9c0a781ff16ca1fe443d8ccd2aa62efc4cc86c50af615f44368bbd0f8615b4a0f9314999b333460794c50af615f47228c0d032215b498a4ccd9d0a13e4b328ab890f730445e0887b1d091fe60a7834b03fe15045b286a70ff233345dd806d03d2287a666c1e9064234d46c68e852bfe2de62a685ae8ff31a9c608806d0ff12d960a78c17178e2d9480a938a96cb1a9c03681e9147901b6280806c8a83053c5c08b650a822de45bd9667214a28525bccb810a822d9424f934b0a1e04acaad857b1a4115063518b65199a07a45bc854100da2852666d6a91d09280e1a0903122ae42cc2bd8a030659315e3eb8cbc965715f4a4a4a2fa28a39142bd8a03832236c22a0cb790a0228521dac5790a8107fe0ff83b516c907fe19b83391701053e0ff814f14061abc34f83090a26127c6bb82f705fe18049c94a03829e07fc184849f1fd20c72367c70b0ca61b3c6bb48b5856a08723bac20f207507fe0ff8c290e16053c59587750c7e18f45968ccd18111dd661286a113ce22d48cd47178b921a943ba46a18e16427a0ffcc5703fe1c2c0a78a370d42280c38b863d145e33361998fb28e2f425c4f746a1ad1628da0ffcb2b0d42053c0ff870b213e1c5c61288b58ab6158c60f82b118111c5e385909f0e2e1b64b2e47178d722c3c593855b0e2e2c920ffc15d029e2cac350870b1782308c0ff855b183622d45be86bb0e2f1654a0a8ccd0e091a86595815d0e16053c84f87170d4235bc0ff863f165a141c5934d6f916a18fc587938b165922d65e0938b18511a8638b814f0e16427c0ae88b503fe1a846c048b5829e1c2c84f88b50db6212c3db886d205a514c59648b5a6f630a238bc14f0e16427c0ae8d6f0e2e07fc31f8305161e2cb445a8b268e2f1c2c38b863f161e2bf45968b270ca650dc45ac3351e6d1c5e3858bc118522df46118b290d76272c86482e1116a09cc38b4d6f829e15dc6b784f52bb24cf26c0d5d5165935be0a78d810e16427c35c8d8f2baa35ba6c7d5d5161d35be6b78b269b031c2c5e08b7d18461aec6b746cf8d9e0872230c4610e0107fe6149397184504a609481ff006d16662cc80e6894b15dc9a884d5094a24926bec53b1de135be42589ca9a3b0de4a614ce1842a29ea3a3c4010e8d33360c8833522e132f6a6e83b298af42940a74c13866644e2601c1dd09e52cae77b814e93cf0854596401b803641e24f1c01b204112b600d84ac88c3006c23049dd803638fa02dc01b00b5274600d8f3481af006c06b475780361d5a237c01b08dd061e00d8186846f006c11b49cd803644ca007c01b001d26d600d91ec9353006c95d40138036004a042c01b0109268600d8e0c933b006cb4e499780364c6a4c8c01b2db911fe00d847e930f006c9c1465d803619724bdc01b1ce525de00d92a28033006c00c4973803643624b8c01b2e2125ae00d960a92cf006cb3b48fd803623f24b2c01b280924d600d91d89263006c9c7492180364d8248ec01b1e11246e00d91d69223006c8e848f180364c1a476c01b23d5239600d905e91c3006c90040e78036039a01bc01b006d235600d902a91a30cd418148c98ae214a600d86af0b1a146429448a98bbe55e2185c387145d053e454830b0d5e1a6c38584a70b2a543c9549375029e18ac93c940891530c2c2c4870b094e1ae42ca8cbd11510ac6329840105623844103868d118f0ad46bb48c38c7e5b3a45ac6530e16481438083350d76416c5be48a9a7fa0ee23d1c01b0d764c422c4c01b278a16243d1486786aa096416093f68cff4ed433f92fc86b315941c383590cfa19fca6b85ba8ed31f8c990466784261724a4d913c86170c2c33387691822186c609869b0e16410c591888d15691da6185869b0cce1c2c82188a9116a1da443384990e162c3c593861b1e3e2cac50188b9090a2bf245cc5c9066e526c85748b58d5e2f045948abb11670b0c455c3351aed22a628c801b03d21abc74793c7128e4c1c1a28d76911b52b49e88ea490cf085431f855d23350c2e1858c11182a219cb458b228617219c3b6830b18361da65928c190c7e1da2185c8670eda0c2a43dcfd118450c2e43d8499061618fc59686530d72037c3f58b2a86171574185959116590c2e2ae95c7061521ee5e08b29060a0cd41618aba90cf199c412c01b06661c2c82180c527aa4fdc34386850ca635dc987825d0cf645743804541866602dc2e081bf07e6150240ad61d0c511fe60f48a368fd7) (ReplayFast.packedGroup 6 0x47163738292853f0a7c8e251eb83b6039a2b3c7130acd295e52b8c170a0228f26a0cd4115493f066fc8f630496093c7c78fc10cda53ca8f1c66b208e4caa8efc4fd1141476e31e863f15fd476631e863f14f92a16542864115912ac65588f5aa3a731c463691d315b5475e89a932b04c60394a1d51d39d4a2d128e8ca830ac229fa744d2170c520f9c7444da18bbe194c6d09294a1f343e48a5d14b03e9473e6c48dd30492379a37ec6fd0dfe124a8e5c5630ac22cc207dc05701f522d6329870b0d7222d418251c195562a8c5548359154922d63f388b50e0146f610793e482670e1c099519d8ca64a54319868d118d37b635e8dec882b1c34330966b2832105412e919c918f231c3f3421b857a086a8dccd2319311f9e38586530fce35da8dbc4650e0146be34985df075a13628d4c4e3077146762c883488e0f5b8c87281db0e0d465e15a91918c6a18dc2ef8408943b0cdc50e47e7a5161c0201fc03f0fcd463e11b8634a2a735a48a942d385b20b4c01b421ba5ca086c2a84da18e164f04204879701c636828c6c51b08c146267a6915d2051461612c80baa3070fa41f190868d9f1c2c32986b90a4a1b3a89cc70b0ca61b3e367870099b30cdc4a54c7799b231dc2ae8c6299d344e419c8ce8a2fb172442586db0fa21f2c0c793e4a2cf18f431f8b34a2bb09640c880baa2a7313c3208b5c9b87370c615515185da31028a3c63d0c7e2c421cbc487072e4e2289fc57b0c8a43da807c565299528c6227900e861728c41858a3690c734641c28f6490530d0419c8b668973218c41493b50f9a12e289bc5df05a70b4c89b513997e60cdc5d548918bbe44e242fc6ab0de2217c4484c37ad325a34b4f4c07986e18f431f8b309187230c6038641165144f689e913f18d530de59f8641186d3d96b6a83391ec944fe1c08385189944f61c18385187544e6b23863298071a4434b81e1180544de1ff8638a26710149704f0baa8e1b1a6b9cd731e1544c66308381188d44b61c18385186928ce5198a3d0afa28d2895c4350c620a3a892c5db1bbd4486aff8b4309fe284288fc033075d447688e89fd0a0627da88ec5090a0a2baa88dc5770af20ea280dc6510fd517662ec85f89fdf406c7f75117a9760fe489a50eba1d63732883c15f1e1d440e02f83aca1e73e3c0b18efaa1e3555489a86289fdf3fbca338df8a1d73e241e58f8ca1cf18d431b80a105b14386870922d1b8e09347ac50e19f0643cc7a250d99b8e3dd41e58f72a1af01741d742278bee089a85dcf3d1cd209ac7bc4007807a00ec0034f3389ea0f4c1e692e3049e3db2443c8871e6652dc6fb501ba03637dc1e48df2a0370f3480d50b78206023a799d48b078637c2690c0e522a10c5679983148f171e2c12b45eb90c61f341c285eb0d024ed23d1c58d0f45265e4cb8d20977f51041d08bbea1631aecae150af979a0e1c5ec4a239446141c2808bd88a5b0de4104852ca12354e4a8f5083a94e2e522f2c8130bc941e627e8768876b4384450812b0769417e19985791e75087e1c1821ea0b30cd49025051845a31f281bcbc911422f2a815d209123646f40734e679cce566c2ae8c74a043159459a4ffd81e60202777c0b71ddd3f4619d96a29447288c27c8a269f030964b4a4f67a91e21da7a8cea3283619ea7a1c13d026e265a468c2c10cda23441aa4f41848a506c15c83029e77188c6ec4f35849a3ee278cc8cb12e6593a78bc3332841166ea8d8b188b33166c2cc4f138c821594784c3810cfd3be6b458b009de7053c60b414b81d6052a230c6b908c10d6627c835881570ccc055493381ea4162444c6a51265132e0758888823b132c08e4ddd820e3772615c14f18551c1638687049cb7025472d40838946020a438c55b10e13bbe2b092909af300cc6bc41df8d66077a17cc55b05f118ee14e863a8eaf129c3ab435387960d4a223c2c1088d0d9e0b2836688ff145c23f4e95849a3a52775cebb2cf93ba631f95aa9d9f4f8c4d745278d86149a75dd2d11ea2140c59e4e9baa2253ea51fc385070628fa74ccd190c7e342a52bc4fd0a12295a030c0b500c139ce6368561191939ae5ca856117492e765a88561167d22f6281850911792e465c885611739399eacd8c60876b0de41da4e618ac22b9a563cac715a6158c5614e458dc20a2a71fc19d07e903ee14380fa9c7729bc50d833b145138de2cd92349a1b1a9c3528bac976b34345da4e35a9a630dc2af8c589b272fb42b08bda977f1a4c6c989968ff31fe45df8c469c4331c42808a729abb31c427c8c90999b35746664e1d8aee429435e8511093e0654ae64e15971e15945cd4e0d9c1a2e1c2b28b929c1b158c2b08b829c132fcc2b08be09bdb2ef42538fe723bd378e5d584f91735376e27c8f7e9bb354d40014dcb866608e26e2c6a700d9370e1c08c4e89d7142427e8a50863313ac18c48c5918a53942ae8b469b2b4ec46ca4db1816211026d4c57722f9369e25586429b4b0d1432f95bc9b2f165496f411d823a59126cac241055a0a2a574cae90ac22b5a6c9c13711b5363e34e85d52c3d36060f0859c824f4ec409346438d82190a6b7c1d922cd34864b38f1a88fb122c23e80e68e0b1aec1a385910e0933662ad856118b5333653184f914a125ae1c8896a985b18f489f45678ace1ba2613d3b127420a2a5e3c4db0ecd2efe2b28c60977b)) (q (ReplayFast.packedGroup 6 0x1e02829c6e10dbe06fc0e7947280c304f40305021ad0e28424b6c96d09a9175e7c484571f210dde254837709e6118c2ce40d782ae175c06b82409fff208429e45d78d82175a60acc150aca30227f3c69b0e12410a7e0c2dd22dd3d8e9c3918e90e30de44384ec3a4b2277274cc5d51c213a262fa8f429cf730ac2be8c1a9bf3232cb27837907e610a23f5c6610fd5378e6f18ad30aba2b726f1c55b2ba5324e199957299072a942b08aa8978f085410991d0861f1ad434d8bc7061d2e064f8838713e5177e10a821313d5175e16e85d689b705640ea84db26890e7e288839f0bbd2c062bb813d219a236a1cfc13d073e236a57dc55d19052a0e649856118e50e6e1cd80b51e3929fe647856318a129a627f9482946315940994a0b82ae27724cccbdf0ac22fc24c3c63f130d02c619980b12475261e10a93e48747472c8108b3c80c30e8c030496b9cf62bb2494cb570ac22d12463d5511fcd205633c84408ff35b3403744d384be134a35ec0b323e51a3e3fc8ac68cab0e141c18bc8805f007401783af0ff917a63858653276635dc38081e108f917962b28bd88bbf25ac4c341ab83561b0c2f185df090e02dc19985790cd619dc3398629202e3b0c1d9909f24763a841128925027224a22efc1ab0bc60b4e0f580b706660ecc15dd09d234d07ae0628675208506ae0f5848b090e06ac04786c3064a12242f182bb0a4e2e04435903110da19ac33b90f129760884505893923b2153454141ab83d6121c2f186c309120aec852913103d619ac2f186c3090e18a42ed8e1103560aee32982bb118e43c20d5c1eb090e178c2938489170221b4409912f0bbe179458094d91332477c0d5938b1605081634786931bc507ae3618205278e1c4c0f58fc10bb6587408a83fd11e107ae102876d225e4f1c389857905a613d482986c703d621b443b82370fae19ec160835b0a9a2bea169c2050bc61b0c0f4861d04420c7c9e385791d120b4c32b865511e10b4e30e83c10b3e102c10185171fee3d8c7c78fff146237e2102c6c314fe0c945348b8110da15e42f185e9102a421c94285db2aaa3a6434f94ff093e449435e82052ad60b4c0708115026e0494370953a9d33178c2938a0b06961b0c2998b011d323f6a843c6c31f83178c31445e98bc608843618a7f064a29a430e90871f8217a2843c7bf247d17a61a58b8110da492c7ad8fdb0f7e0f8c58085e91fa529fe2f18a7f0a4e29a41a586c3063e088440a90870a0650046748f5a902b100440a508794d244bc2f182210d860c7c1a58b8110d640c443690a50bca2c04b458e991506084c7ad45e5a966179253fd52714d21b0c2f1861d210e29fc31f8e9919ca5afc66850878d860c7c534834b2496147c7ed4fc1a10e178c110834b23060f9c7ed8f631f82592ca4e4a698e164ecc888935d0609282e284850314d25744505525987260ffc3a8524bad16342a84ec579016a427284ac579016a4252923c25d27ed490e1ff803692530ccc4944fe797ae156c5ec44a18d3e1284200931d283a4ca40ce82d91c221be415b4b019096177eb4588c489a715b47f384d2871f0ffc1c785df06ed2a0e5418a77068238c44958a8093332cf45808999068215f47188b3aa36f061c8db4b81869a1b2c36386a7170140e6889805a94ff178caa3903914fd48fe361968b140d35466a88d58a22700d48895239a4c253d400751318d8644c480a5207a472314a6f1c8c721452e065d58de30a061efc5c051bd8c7e46f289fc01312ca18d2718d0ed227e222a101c2432762080a6c3cd870f2902c6200856b01aa129ca1592072652076c91f84410162264411b8e30a47f19bc718847c84fb122438986512aaa19ec062827d047d48f62e4949a95f72beca6a9160a25f1a8c353912e8bcb1b1c43686c3230253645a28ce50bca2d3a91dc56b0802426c34486870a9e4bcc70881db0cae08dc23e8db0a25f5a2c5865115a22a44bc9fc523999220d6463851df870a477a517c70b2765163e38687050d76197438094370b1e28ba261c3870985124e38986bb0e0a194c4c58492a46f053c605499d8bb62672249cda509261c027ebc63d070e3f5a91ac5fb0c5148b612c96489b43368485148b58a4a22d27ebd1810cfa3f5a43cc50310f1311e623864116a1489e1c192f0947f29145288381146d0c2e51f830a89471a4c31a40c989460322094c0830251154ea9f897689a7154c269472d89f21cb275bc49f1d6d35461e38d50a43714941bf52118c7a425a906c5650c7a212a45cd11528aa22e244bc89705cd482e9e894a8a4130e1c2f951d995165a2c57951d396b2590c5834a7fa3b2500410984f923a6574453f51d98be624346ae834d10da57444e784bb168144c636195d11dd5080e10186348ff354ac3fc512da25a44c2542d1d91509154e04e80a10aa548161098215150d3c262b284fd1e1102a607780a8a25f191489752018baa18e47699134a3fb1654a0551f78d7635da312c6990c4a18ca871c0e521c5473e6c491cf1b813d0e3498f4311b50c660cf83189c531a4c7144997a67a04dc4cb4a698a0629a2321c49f0c86265a534c50914d1265e1d38395132d47ce2bb801f027a24928f8d0110e7d3d5683495191ea947be36185d5100a1c8c38586530c660db49f4410182020a4a882c653226938b68828e2ca3db3f547ec83cb1bdd) (q (ReplayFast.packedGroup 6 0x3b549788c71070a30ba4dacfa907451d1e03a85e5a966231c1d18de304f308347d4407584f21794310807505020e8c13282b08bcb1d1c2f248ab842a52923a3c6d911c2529414083a304ca0ac473345e585020e8c36c85e5042a1d1c63b80bb0d361c24170878fa5e21ecc1bc87a10f03426c78e80a3035a461413b47478746085417087b30f420a043a39661118e378c12c8ee88bcb0a0473387470f1d09e613c8de30bca2ba42ca8ee08bcb1a94363886d0f8643241d182791bc6320c1709271066a165485842798502102c1d1820d04f2231c17087b710ee1b2c8fe8a2284f3083436c82c71ece5164a8d87b30f1a1e84ad9825704ea09e4732803b0f010a0614083a3158e08341d185e5158e0b1c4da8e0d0d6a2dcc16188ab25b126d61d185e5158e0b1cb06499990da47bc864971291c30e8c1328bc7280215841ff478f99121584634468f8f1e3a92327ce6115a90fee05b8f1d095e100470890170c6e1a4c34a86870d1a0974a0e88e1136a0a4a1d1cb5f07460a0614083fb10d90a0661f8281069a1b2c96c84f51c990cc619881be87f7432414082e1041247bc34743a396be0fec1d18a8313310fee5af83a30c9e02dc26183330ab24f5c6378209076603141fd86d918a10fee40a83fb177a246a637c6d927f5315e16090f498a3425c6f1464f8986364c6288c570986399c19985591b9639cc53f84f50c9e333253fc6cb244a29fc43b4c578986364c4948e6a98a331ac2b08c8a95070ccc2ac8dcb104a2a0a5d9c3b305823eaa494c33710cd12b6256965f006d23166d280e6874724a446282b1074524a65af8bb3203a5b044944bfb8c32000a5d9cb430ac22d525d5c6d51f9912be0ce84af28392db65b4856116d92a5e5498561152d2e765cd85611755179674385e51799134e1998293051602cc2694b5f8d361c3c5af8b9d0ab220c25ced46d11892d7e36c83330c3618848e88b5f1daa2e725afcb530ac22d0257ac6ab06821bc444787c32d2a45748b5431792ce0c5a470c5792c9e23842a744c38c42417a05dcbfb0176326c57a84c317660cdc43388b494ff082462b4a71866646fa4f0c6db0f96466c104904506560b0412c90a8898702ec64d86bb15ea2fec4f08b5f066a0d141a3833314e2130c4128a7f2336411410482c12056034c4d0486798a204ac17187ad2192455c3e88867065531462bc80b706663a740df4a718176326c5af83450d762bd405d8c9b17f62784261870b0ca61a844128c8f0e0231bc6288f590c7a29c464a932b08c625da5afc0bb23ee326a57dc7d121892bd657a80bb19362bec64a95f505c21ecc3d087cd16be18fc5fd8ee904b2428c2e385ec95f72d7c05d8c9b17f62bd4a8d87ad0ca644148ab8259065640a419a95bd176502ee05d82e121922bea05dcbfb067202ec19587c315f71f4494c40bb841202ec160825904ce42a45af40bb97f60ce41aa87d717f60ce41aa8b730fa2082486487c305c60cac196812b04b2064405d86db04da2d7c6098c510c7a387a05dc2590412330460995f5192a181c05d8afb18dd33066288a7f0aca330294cd6b117f5387eab08c949b970ce405b96b10fa243243e182e325420cb2261c4c3066a2fec19c92ad1935130e6e587130ae636347128c9503d20314637966d05c61eb48ab832b04b242a49fb820918a2387c31e85650f661ed43e688190be21a0426181e5097933069a58c6e9417127c5058cc09f9704bc7e5940ea42733cc0d58d188edf03fc3b744aba6ea413c25582ff09e112ae82786af09d213c42559212a52f18840a752918d5a1aa45db528f8c420ea2946c54b27814a26ae080a6898f131c1d7494f8d4a253a943d50325032bc41068b5a9e431c447905271a30e1caa8c6c3a5100915c62b8918ca4df49c417152698aee077a931c6ab05e258dc859525f8676565292ec2c7041a537a0cac49f0a261acc0ca95dca1b308b4a8d82c72cc53d662b0812f09f61ebc4e545298ae614a2003c3cb000d3d4e86c965b07aa0f246e04db99b723d4c1e68f58a4b31884391523f8d8e0d3491f524b98620ce45e2523f8d4a30ba91dc6910d2e221c17d84f29c2704347094007800e0202865c341161525c64b8815a9ff73f744fe41258d32419c09289a89bf72abc19c8af89beb3d846fb8f8d1fda3fec12596a493c701ac04c84512285226ea6a96d3041a2c621f3c3e7115d1af628e808f011a033c00f815a83bb1abc38484e303ba4dd21ffd49f167d026e04d80a10881006e6fa85db2cf658742bb85e307fe00d4011836d11fa432c00d43ff8c3a0ffc35f85db2cf65874aaa85770d3e127c44d8699133a0b7409e84d9247226a46fd825d06661af41498b01080a0b5c4f14dfb8d7e406a1ffc5db2cf658741ff849f0d3e4c744ce4df58ca25554a5d85db24a536ae6fa8dfb0a7636aa74ac6051d29459e110862303f307e4844926304420c140014c47a2ce311a916d22d0a89427684e8224a3b315cc8c651cb842a4a3a280d1cb0a0e140456951cb93e613e44fb51a981a2033c1a441dd83ba46a288ac86d10d62084818911481db03b47814475878611d28c1c75f2232115cb6f8d7ea2df074c0ea9374852309741484a9fac962a7a898d6332365447e00f911ea25f50c42044101a42e0404047511181a24a3243fc87f28363b6a843c45b08b23fc23c0c0eb26ca) (ReplayFast.packedGroup 6 0x3df40908f3d1272480c8cc919e824301147c381211f160db402f83e30bee08841d68f9f27ed0486734801702ba01147c387451b9a00ec20884490235047e08b8974823703bcb7880a6808b057400b804507820f440478dcc808b39a40ae8d11008a047c8b4811a823f03fc20d80ef2de23c5208dcf85013a027c79383291ef1011608d8dcd1efa39a4022841b0e861fec405885b1b6e09a47c98f790c5e1c647c54045a282011208dc11b1cd103a60ae80e88237057400b808f07de04a47c740ff889e11347c9897b1f2103e620d858681db485c73440e9802e023a01fc09304c618bc1328f93014a0aa48944017807e005a067c41b2b923c52065d119008b35ec7c4403f807e3e1c0838f8d1f12034c06780d1122239a420d8044807f041c7c6803f00b7112c7c4403f80b6041c7c680cf007e032c7c784e31f123bec07480ff1b9a3cbc83885b524623c9c9ad81e70b2a4ffa074c15d24da057402d8dcd02be3abc08d8974819700fc02d84f501fe373406590f302ca0c1c8848eae819700fc6e6805b08de034c06780d1122239a46b587330ebe032c77d92311e4e4d6c2ca92e48197016c183812103ce4a7a01fc05b0d2a1a4434b846f020e3e3406980d1019634447c280f91cd203fc4988dcd1efa0a6c0768f8f01d207147938f89023e35ac3999119084e46ec1ae8f8b251a0494205803e823f05940d08eae81d3373401d809300b611bc07491b5127207ec9ab40ed9f0a032c06980d112623df414d80f91cd203fc6e6803b00ca024c02d846f01d2138c7c48efb039200443a991b502be1fb449c8eaf237607ec08d89a91f15016e25680ed1f1e041c7c6805b1f0e047c094c92f1f11047e02d8f87023e032c069801701a224c47be80ff1b9a03b47c7846f020e3e346b589230e661cf413487d9101e3de48f48f930c5e360c7c5405b823e032c069801701a224c47be80ff1b9a11bc02d81ef1245016e08f80cb01a6005c068893101fe37340768f8f020e3e3468890f302ca3abc08b84e709ca487402d803f1f11047e06580d3002e03444988f7d01fe373404980650af611bc0838f8d01d2102c208841d083e106c7c58f8706da557c9468f27023e3e4c227829d025235ac39987f71072193432581c52b3d04a607f8dcd01da3e3c0658d1102ba43cc0b28eaf00ba04a408b82d8823f102c00b81071f1a10447c5841b1f0e0db49468f272abe151c2a18d110c5e18ac7bc86990df2047a094c0cf0196017408b8970823f0ca410d8f8481db03fc07c8e69020e3e347c4801708de034c06780d1019634442da893101da00fc0228f8707c6047c2fb8f8b029e167429a8ef0808b041c7c680e908ea202c8a08d7a807f3df479e803f2332011208fc36d07c616d402f85f7297e114c0a784c7075a367c2719681025103b606580d3002e03447c480f9126239a40838f8d0816104420d8f8b1f0e0db4076873708e600fa076c40b002e03e473481071f1a10447c5841b1f0e0db49468f270a8e032c06980d11f1224c47be844b00d6344427084e30d323bec31581c31e4a3e4a054c5f71271005e0548f89019e034406981071f1a3e444888e6901fe373401d81051efa168c7c7846f01da3e2c08f840b0836005c7c38f9306da0a7418691ab127211ce2fb83a387c6440a186cf8d08363e1c7be81ef84ca09c41348f3d1ef2017c703411f81da3e2c06780d101a6041c7c689111cd2024c07f8dcd00ca04147be844d08de047c1348f790c5e3e4c14e863b1106160492b880c823f033c06880d3020e3e344888e6901fe3734226846f01d25bc442d40ed820e3e3406780d101a62444734844d06ca041c7c6841108de03a446e40a99f223e2407c8e6901fe041407680a91f1503b607f8dcd020a3df418681071f1a113423780e9002e11cc404874110b609a41d14017820a3df407f8dcd012601ac0838f8d089a11bc07480d3019e032c688840b083618bc3158f871ef20db4a1d8297002e1e548a487990e6e1d2ca198d6b007e071c77d815d00be3c9c08f8970802f09a414b806b04b64c7c0f780171e7a26a445d80ed038e072c793811f1df50c367c984af012601ac0838f8d089a11bc07480d3019e3444160829d1266202c40488070e6e1d0441c8039202203fc01f81cb1f0a3c9c6e680a91df600ec6b58f8b023e029c0ae840b0836056c7c3830d2c62419c4d4403f9b9a24e401f8f3c8153373401d8f7d020e3e34226846f01a210440548f3904ca09a449c93871ef112be0828f7c895b03e4734446f820e03fc87543a38c5e3de21cdc66b1f250a0638486af28ba4a2c38140d5894e495428f8dec80eb0a0403a860d01a901d603a83a3118e0cdc23740d5850201d406a85e507364964739446f8586378a06ac07507460354463833716f1035603a828107461004b0e839b1c1203548c487c510823a944b5439b88020d0457a864521ee18dc2bd82592166464cb4a407580ea0a041d1826517220ac403a83a3173a0e6c19c82c3152d0e6e03a8b6c81ab32442b08c7080eb01d406a874684c30854aeb40d58c9e1c8c2ac80d505020e8c1329137080212bcb0e8629090e0e6c70c846f095a02bc13080188c9f1a6c387861b0c4e1884470878f0c9e2ba44b586a90502320c19c86d9121a129c41e95df26511e3e14083a30db226d46c9878f2a3526d636c89b51ce6)))) (q (q (ReplayFast.packedGroup 6 0xfc39f873326da029c6b58f8b08160f541b689c31f1d013e7c9829d1ef9011e02380eb0231011e004859f002e011c7c7804f051a02a47c68f890782112c067404f807e373478385bf1f19011e00b804f1df6016c27a8047001200fc1e980451e0e052c2058f8d1f1611742db91090d8258c4274405b810e3732027c00900b61fa40278f8880b700fc186404fa45248ac7c685b71f2101166b580eb254d00260228009078200fc0278e6907da19dc6e68f7d02422192027c0451a224992022c04f1f0e3e34022811d1df6016c085411d80ba045c08e410b9f12042c0e182e48217042c7c78f8d00120f0401f9075023e1ccc8e18ffd1b99047e88c875f076e00540a4411d82d604fa027c2e51f1a013c77d803f023a3e22027c017010e013c6e6410b8012147c085411d9e0a35ea085cf8d00120f0408e8f8707ca3e346e680f31f1200fc0d881a11cd23c9c01d8d6b0e661cd43b88741014e4db42058f8b12ea047c0858efb0386460c0cb95671f2104760278119a3863732027c03f03620462004c11d009e060c0048f87002e02a46e68f8902521ccc88c92830bae07540f64129807e086a08ec04f002e02a400493ec82333c1c73440a9830a3caa037c0170816104cabf9111139a3e2a027c045215a3e3caa980091f0e013c6e683d300de053c298901480df0024856806f00062014329916721e101be0048f871f1e013c6e683d3215a09941998dcd007e376443281b91cd10026004806f008a41542909644811718a433b80a880133e2401f8f8f011637341e68119023a3e3422580f300121fb4134400988163e24022803f23760edc7c5800913ca02049538e68823b00fc21c842d1cd203a47c541199f12011401f83ab06da3e2c074811c8117017400b808a80df3e24022803f022e046483f8efb1e4e48c4838806f1f1e0d7439c803f079a3cbc6b58f8d087239a2037c045223e415468886b30bea58d2027c017009d01167c481bd00de3e3c0228f8d096200fc1e4849f062e045c0b685a31f2241dc0d8816b2212139c6e68e6911620aac01d80e9027a3e1c0f78f8b12ce04a218bc0451f1a06f477d831706bb41dc6e64317807e3cbc186d07124620b960d08f2682db01bc7c780451f1a0f240de84b1007e28d4285816d103a3cbc6e641bd878201bc7c780451f1a12c401f80171a22127c3df8f89221a04f409b88430e8a0e446e68f2f20e2207428585a31f2206c40ea81a11cd23c9c07492311f163bec05081bd05ca25c2155cd7b008e106c3fc41bd88124f0407189dd246613c2037c511008a3e340de8515008a3e342678f87055612c401f80171e56373402096bb0e6a1f7c0378f8885570f0c7c441bd899e3e1c0958417083241a2022c03f002e0114155830d037a1254b3a8f912d1e3adc14693ed0a2a26cc51941bd85560c347c583c11f0e0d842588de9037a39a4023841307121f7488c91bb1f110c36022801708ba125418685111f1d0c36022845d055613d444f8409006a008c47e42ab87be011400b8f89099e3e3c268805d007e3444abf9111139a3e2c92792ff1cd203a40458dcc81ff09c47164045808a03fa134c73d043735ac08ec1b11cd103fe0d98fb281d30f34052c36508a252246b540458aea1b8407f403f802e05740748dcd008a43cc0e881ed007e3e3402280e91b9a3e3c0b28eaf036634442de4045808a047473480e91b9a00ec0758065012600fc7c6815d0cd619dc7c98f7d053a086c052873f22aa37740e08cf11f21086e132826904e23de40fc8f3c8243099413482711ef2459c79e40e9807e3e341f680e8823b06dc0dc803f1f1a03fe688924e808b00fc1f48f8c807f00fc0ae801703623abc0228dcd02be3bec0e881ed007e06c475780451b9a05947c781b7037234449204045a24e00fe0228f87007e04846e690f31df6057c75784cf02c603fc0e78f2703a63e140ea8f911cd211a47c490eb023a3e2c1b683e321ae0eac2fa939906523de43178f930f2e494c3768c2f1842305c30185fd0a6e14e44274121808a3e1c0ae80170e8904762088d7c81ff00fc0228f8702ba005c07f90f30e8a373207fc0451f0e047401f8efb02ba34449368dcd02be3abc96a8250807f39a40e8815d024248cc7578043023a056c01580ff003e03bc23480171f1201ac01f8f8b25de0f0404490ea807f07440ae92331d5e010cb758f2702b600c400b821b1f0a07141948f79055600fa10dc1d102b600ac157891d11be348435c870d236d048673480451f0e04740908eaf008603bc049846902ba005c68887451b9a01940b28f8f09be138c7c490eb1f22175c9778f8b01420db410d91691f0a0c5c0e682a100be20e485d9368843739a475780430d8207440ae80171a220aac49a93a508ca086c46f91e5221d086e7c281cd007d048608e80451f0e39a40ae80171a221d140fd812101423e2c6e680ef08d24db43a191411f1243ac8dd41fb9b9a00ec234836d1f163e2487592ee824301748b48316823b01147c38e6902ba005c3a28dcd007604847c783d502ca3abc08e81ef9af23e2c9778f88823b005c0ae80451f0e1d146e681211f1e059475790f322121b0402e811707aa39a401d8f8925de3e2c0508967023a04a6050805d1a220baa092cfad2071048600b815d008a3e1c3a2846921d639a400b815d008a3e1c3a28dcd0076) (q (ReplayFast.packedGroup 6 0x3bec7c480111f160024757803f1b9a00f4009804d2375004e02280091d5e37340218efb021a00447c58f8906ca114401f83c121d6004c7c88d7f008f22943b04013807e005c688804f087210dc92780131cd203ac7e781a51e4d01160048eaf1b9a3bec0088f8b1f12114401f804b1f0d010e0048eaf1df600447c58f8908a200fc0218f8d008a3e1c2098e69008e3734025d3ed00964a0c026c7e90fda41c439e85231b15011e0048eaf021a00447c58451007e01340d190611e4e3e3c0e183c524b6047c3aa40459df6010c7c6840b1f12005c0228e69008e373482b83e109e2013e2db9674808f00447c5803f008e03a47c7404781d60024757810d00223e2c2288099007e005c1ee85bf2cea3e440e580132215011677d80431f1a3444928404388160024757810d00223e2c7c4836500d6026401f8017082210347348f87275a068c79381c3008603cc07a8dcd1efa415c13f82871f1e3de479e907503e6499a021c1c300123abc0868f8900223e2c02187610ec61dcc4f18197052a14ec7c881d51222119c7c9829d05463df413f8f788087070c0048eaf007e362a009c6770cd6013a008c043002639a4008845d08620fa42d440119f1a00447c38043007e011c39996bb1b9a062c02240478022032c7c3404581da004e02180450026001a022cdcd00123abc0088f870096010c01f80070b7e4fb402283e900dd004e0c592cc8023010c00980111cd1010e02d8f911f1e3e240048eaf00aa3c9c08780431cd200fc02380131f0d020695f8f7c80b700240218e6900b610d47c38eaf00aa3c9c087840b007e3e3c92d875d0fc245ec7c4405b88c6002475780551e4e043c0218e691f1e00fc00b805b1f0e020405c80f70046373492d836708121d5405f853524e902060048eaf00b63e1c02580551e4e043c04a80431cd2005c1328081009a015c6e68f3d00ca061c14a825d1ef207cc12d87950e360d7c7c4408180aa010c73481b906663c9c0508009002e3444374818704ba3de41948f8511ca1bdc31a90e71c5e0d2a02dc043002639a202ac0cf00873e3c05080091d5e00fc0218dcd01d63e241e68d6b01023c9c1b3805b000e01547c340818086373401f8f8f1f120f346b58739103a1cd43ef873322320fcc0408f9100123abc2a58007208e3e1c25d835f289639e4286838d08b2253a021c00900863e1c043800680873e247c780ef01123bec0048eaf007e12ec1af83c501520aac0218007289611641cd40899f1e0024757803f002e05cc04480531f0e135cb6b40ef87da001a021c4bb00861f943f487df103a0e2428585630842429a054ccbb20e648aa040cdcd01d63e3c7c580091d5e373401e803f010223647c640819f1e00247578dcd007a00fc00b845d015203bc24a83c101021ccc88c83df1f1e3e1c9158f8881df0024757803d007e102c218842d1cd23e1c1e9804481533734054859f1f1e0024757803d007e3e1c1e984bb25e902a66e680a91e7a00fc00b8677091219ac7be89391f2603c414e95570e761eac3bf82d11cd209949d640a987be002400b805f0bee120c2448015075238f493088d50b52135200ac437092a15bc1d440079f1a03bc0048eaf008600fc0858f8f000e3e1c1e784bb1e2a03e43a180150eb1001e0858f8f1f1a03bc0048eaf0086028c01f8f890792112c08d840b08223e2c050836d0152150c94685472abe3c9c26a85350226373402d800682270db402994351e9502a67c68f8908963e3c1e4803f002e3e442d192a508f23734403918301523bea085cf8d00123abc021810b1f12044c82b8f868227112c20d83c30235042e7c680091d5e010c01f8dcd1e0e3e1c8758045082200447c54013802600246c280090226016421a836d0c460ec2009c017086a4eb419983e313ca48e428984cd1bb100461f180111f1a117421685a88023004c6e680110a2a49b2009c0ef02163e2422580091d5e010c1b6803f1e5e02043ad91230e661cd439e91190e82203c1db801502323bec2718f9100263c9c0e384c92872029c43284b10a6a102c132956907523b4c8eb401386da3e2408580ef007e0024757804301021cf4407844b0e6644641db801502323bec0eb84e31f22137c03580930142005c0bb96eb023a11940738013052a00e47c2411d9f12112c01f80091d5e010c07780810e6601ac0498f93023a3e141548038823b00fc0048eaf008603bc040873d101e1cdc688916924f23df42fa89331e4a053c2c08a3c823300fc7979071089648c46bf8f271f22471c94641139b0a2792008c9e51cd203bc0858f890896005c029808920ae05cc7c480a1007e005c77d84f10c02118c0c382950022072489f8f84821711a47c483c921d6415c7c740cf834639a202dc0091d5e043c39987350ee21d040cb8017038e07147c88f8508c6259448e805a815305cc3a2408786da014c1f08e4a80ab14d48234047a456440492d40099a2200240238e69002e015404380471cd200240dd8d11047d021e6c680b880b73de42658f7c808f470c6e6803b008e3e1c02e8009007e07a40d08f2700b63bec08b910907ea021c7c681fb21d60114205841113863e2c050955f141604fa043c03f0b7e411c7c78f8b01d23e2202dc03f0386016c2db8f9124621d843b995810a6a14ec8238f8a80b7044c0e1803f23c23e346e6803b01d6) (ReplayFast.packedGroup 6 0x1c3c313926906ea27c41b089f9072e189c10d863d0bd627ca1cbc9fd06ea0d844fc89f10c7a3dfc4ff919b00221c2c84f89f3170219fa1bac36113f227b41ba89fd2d1627ac53f89ed06ea27f41b089f92d1627ac05b8333072e0e642804397872e08e488e821a87330d844fc81ab2d1627ac24996c113fd0e3619c886686eb0dd434d836113f215e41c6863f13d60ccc985438d93fe27b41c4c33924410dd61b089f91fce27ac008843a86df13f443443678ae638921b0c1010c420d841b3911d1b52086a1b3c9fd06c21b2c43690c906ce27f47fd93d9041204ac30391ee86cf1a944fd85d32e26047a1b0c9fd06c247bc10485010c2a27ec3528fdc86c31c8c4fe85010d7227b4451861513f61a9436288770fae4414182835d856a0682064c8a30612144c24f835d13e215d40648eb92c4204dc4ee831c86bb18844fc861b13f6189c10d870f081618f43c481df108215a47d189f4866316244fa4315a8520c52194c63f2a2a514a0bdc17b0d790c5e1b784c6862b18fc8e5430d83a6136a14ac68d05290b96b3d918e809f041c02742df8aba4ada006c663001905360a68764855713f478942a98b221bf2151c5d5235d0a563438e28851b0ccc815428787824482113c05f044d086e10d828d13dd086e5508287043607e4290831b209e0a52146caa1043607e446b828d0a520a52146caa104362ae4146829586722b02146caa1050e07e435988d70e12053c7ac8ab50aee54342898996850f2a84547833704370a34547821b03f20a1c4f78aa1214a01d455a86210c36016c55e8a311566219c53d863f22f90a360fc8287067e27ba143c1f9051a2ad42bb8513093e13540958286851b04bc143d5951541086e550821b03d227ba10dc21b03f2235c2948ac103664d2c55a827f825e26c210dd5e903f307e455f821b041247bc02d8ce103f22acc55f821b041247bc02d863d029e2b04550834d10d621dc43790310fae36cc8ca8fa30af60b042698ab684d30ce4916421b957e07e4559929d00b60b848bc87ad158207ee8ab80da83f307e455c81fb158204040a741fb83f6130c0fc8ab904fa18a20fdc1f915722afc53d81012ba2016a0fcc59f157e07ec2ba821b0c2a0e8455e86a50d8e21b443590c92a4207e210dcab900b606ac10d850719a627ba10dc21b154107ee55f8aa115722ad427c86cb10da21dc86487c30fae07ec10dc05b2d1629fc53d41fb957e2a8400184c30e16185453d8abd0d4a0b84938818f0ca60cd4a1b8a8e83f30b8439282090b8e047a02dcbc103f6016c5be8abb0e1e30ac19c82c316520cccab98c1b29a2427c6118c111e3e1a0a02dcbc118565ad40fd81f900b628dc17192cb025656d460841f99856223c44a90c90f861f5c1709029232a08240c781f880b730ac77a857b03d2308c73d852100b507ee5e08c2b18521a8c36388770fae21b43e1917904120ce4924919524e207e612c82c121522ca20f7cba719220cec5f741edac2a2ea20ebc4cd0751071e409882100a9071634e870b0baa194c31241bd868e246a0d0cd77293217a20cbc62303f244120c3c0752031061624f839e81a71754b5e83750812039406980e31ec5036e882825901b60c120c1c2df115105ce36a8de082db084c163854d0f15056e387904282970c9c18a4149942204bc5a1413f8ac65752094c21315c5048610989fc823f4ce48f7411d985a21b208dc56f03bd046652f8c5d09fe307a089cfdb1faa0f346f7410f8d5251da085d6f3261d0406310876d0e4503e679a8dee81ef2d8c19c8b1c81df1b0418840ed84962552074c61b1ea1033eb078a77042a2a62065d49d15e608345ae40118bbe004205fc0a3085502e688f815a8153257c21740a5873247ba044c3391c61021e24c911481033694855847c80df08b4003405b894e1acc274405589320ed2023c579066602dc1988c12808b37f41268fc2808726f46fe4017802e011c6304017808a010c607861b18c61c3c00b8b3d0d3601d43cd90431869013602881008097409c751828a808f188402140458c4e010e569804318c2319401f81ab242230d2021cc65008647bc104803f22c22e4a01fcc6517b200fc322967f0ca6319a01fcc6517b25b04633803f18c2011412c966118c61a948608ad2808b31945ec96c118ce00fc63086bb131e011431e8c351b4a56f42f4833518ad01166328bd92d82319c01f8c61212e2b4a01fd13504b200fc021c01709862cf201fd1ef04120b843d695bd22ae036a01ec6230dd6000a00bc265002e2b4ca8d87b30f9a186c31094e718c5005e632968b18c2185463186a50d8e21b4864951b15a5004e30d887e8023283410689f880131a9494840079f12004c003800900220fb4044401182e64b32004c007002607447c48dcd00120f343a68f8e80130024757800700223e2c7c4803f1a2202948dd8e690fda1cf4b4b80f10101001e00b80071cd206dc0dc81a300263e241e090eb01121c9c8774017800e39a47c68013007a03cc00b403d80223e2c7c491bb0fda1cf40038e6900260024757803f2d2e005e90a8dcc8027010c0088f8b1f120d94228804700223e2c7c48efb008600f48dd83c106ca114400980091d5e04340358099007e005c69d92312d860ba47938f8523ea3cf402483f70ff61c6c0f990331ef100f60088f8b06ca114445287e48027))) (q (ReplayFast.packedGroup 6 0x1d406a863d070e0a246ed861d17dd035608481ab2d16178c0928bd5179a2c445b38185179213e485c886b206220a4707892b0af62f2c06a8bd12c864702092c10903565a2c09280230aee2ce457f95cd0256497a092c125021206ac30e81a918a6516443690c9054752b456741a983560a8c61c8b8328b20cec43694c50f8615ec2be81a918650a8e27c8e84839f2ce457f8b31069a0cec27c886d11161f0c2bd857d166606a62b690fd2629049608481ab0227312c0d58fd1170d04260d588b4816b3a142d08db2813b15e43a88445016a0a0a03cc69f0a66293c69f407780f201dc10d4023804615dc199809d037e02dc0c2849f1602236c34f86e90546042444986690c65027624f809d264a0ccc0c28577214a008c5809077026e089435080191bb2427c192833327ae0b64190834b024a044ca7b412586da18cc3378fee813b1a8400c834b099e13d419981850aee429483b812b044a1a8400c869f064a1ba46ec8321013a52ac679409d9fa637bc1e886731fb1008e0118675213d008e01181a906660a4c09e8137013a0a4401b81250e1e06142bb8dd9222504962bb869f0dd104262bb95b1030a0ccc6ec40238aee56c424f88db0d420614199869f0dd21c8c0e7812500460db43348108824b127c46d8185024a0eb20e7c6a10aee56c49a5869f06661ba439190a500320c9424f95dd030a02dc82986f5039e45541a8921323da0c820a5c3331366052a148d1a505250616421839d06664f5c3df869f0aee061412f90170cae055c94d96090ead055e01a85e104be055a112c3330aee4d520d8c1c524b1021600d862880331b04199849f0d3e021434a82db05ba00640958225052210dc0508973006e1cc4203840319a651140c2857709ea06c4104907723660bec27981d50efa0dda17dc14105f6221c38e83968363089404282dd00320b6c21b897319a6549439883270666113c0d88292889f0c341284437810a1a54319857706661a7c90743938c7a2782148c2830c72027c01b83930b810a0e0509242844b04f400cc125003106669e083692475055e31a8e390c71052e48d8292824b007419980b323e653ac53882910ead00669a5808505ba0b6c34a8333093e04949de883512e618e4669825d0aee29c400c814b2cd25904a9d414b85ba050cb2090e4824b021416e82db0d2a0494199849f0aee236c0df8973050618e2092c08505b60b7404e80370aee58fc11240858aee052c0ab8511214a049478d85e1093e136402f82a3093e13649a58333016e5504042819922aa094489584408297055c28990a5224a1b04199849f0d3e4ef421b814b05d510de0928f1b093e236c19993bd00b20a4493f8631066629c400c91f282af3614092c6c11e3604dc2ea8333093e1a7c09293bd027a0baa0a5c15705ba00c4360814b2dd907160698437038903b60768042838b26cc292943b2001034e93b844f08c21aec21b81c521aa17548518a2f04f6034a0e2c4370d760c1429283070389118693b844f13661c2c31186bb0bf2188434984611e864ff437f84170cf5118635d85f90d2a18846d28615062209049d085d888a74aa4b71444fa4ee041c1cf4437a4ee3694855847d104a0c1495c8a2e886b13e462d44318b9246f2217ccd70dd110ae9059452884f4f447644421875e0164149441f80d254b220ec4a72db50bd635687b929360bd424b814109dd106e80f90250c0a3e9220bc91d13a1044e19092130225104e0688e8f11e1104632e80e70e060abc33d40ff849e03fa206cedf1bed0a0676d91970501102636a858d23ca19ac3c243f78cda3b6c157828087cf1c240688f9505aa197c33d85b10c4e59d21f2d5a5067651e4124926287c30f9ca0884d687bf0e147e5415b82b60f7c1f08ba70d621b5c30f8b7b25e20de41c280172a2e0c721f0d4a502b71a6c31e863f170e056c58243df8a3a14845bd84f51432144caf5801687bb477417143b78b92261a1dac12b29850eae171812b2e2602aa1cfc9b3215623121cdc69d06661c2ca36420f858e083c34741df872e53442b987110bc6032411085df0a32562c7a98677091228140ef83a9070636fc7998f6e872f0e7c1cb839b00b60ed440288af07550ed61cb839b00b601441d5c003072e0c9c51d80c9143e0e6c02d8653220a1854ade93b114720cd400380430d4a0934395439f81920e5c1cd805b142a0c8c30a911700de28e21cbc3970737287c16685e3029e5abc51e4399a08a466c36d82c104121f2cb13828a872f188402d42cd84260322099c63d0ac61842064c13306ea03244ff8331072e27c42b1855f13ee0b344fa4397819227fc1ba88a3119203244ff833106ea04cc45189f70ab627d47f384a081930dd4064836186c20dd409980750e2227cc2b289f10d3615744fa9043002227ac4fc86d905c21ecc3d687cd0f4240c48ab878113da0de419c922d0be10dd64fe81330db20d844fc839713f617243529459051221b4435837907320dd44f9439982661b644e34331826627cc03a855d06610e5e1ba89f313fa0d8400d89f886eb04cc25885650aba01d44f892d713e904ce1b089f911460dd44f8863d072e13d41cc813313fa14042b98461203227fa099c37506c227e41cc89f313e2186c09989fa87330d844fc837513e218f406489fd203227fc350801125390e5e1b08375072e) (q (ReplayFast.packedGroup 6 0x1a9421286cb069a00644d184fd0c3a25f204ac091267621b436386a5084a1b2c1a68095012e04940ed80c323de082485041db81224cec43686c70d4a109430c8091267621b405286c70d4a10940ed86cb003257bc4b484f912dd076e048933b10da1b1c35284250cc247940ecc091014a4cec43686cb0a0613f436386a5084a1b0c45e90a5007d0496048933b10da1b1c3528425069a245caf78619121240bc47f40a5824a4cec436809122ee4cec4368091012a025c49b90a104121b1c36586a5084a57bc49381130a0624b4052891e824b4cec4368124839f194c74c40c389ea024430c80c312fa13f44d141af8d862fea0d4c1010389049604886a30d8e0242071c0e3020225440d4812511f106a604980970511049604880e30202254409281ab127618f43898095012e427cb178940824b0244092896103520d32092c0e30202254404a80970926049447c40e39292038c0d4d33b10d9038e04880e30d9622b427c90a51281069e1fd84010cde4f7a071d5cb0121026685a919481230244997879c8123038c0488913034e256c049810113a64fd4479409181c60ccc0d3895b0122026404993130f92209c0d489b70b1227a419c81af131202dc20083fb1d1635bc72d41af81c6069c98991570046267c2b2887d0c7a0dba0d4c0e3012a026497d8023133d069e07189c9034e244c0d489b71006025404c92fb0a7e267c35089e8835315b4071895b034e244c19989c9012a025c98990a10f8608243e88cbd1312158c981863d1e76274a0d3c0e3012a025c850820d11e5038e0d480e2833f04bc92f4183825e005a071c1a70306038c04a8097033e0cbc3e196b2833f025404b819f122d069e07188f9012a025c850820d11a5067eb4988f68307060c329945c8307060c071819f034e26bc384869b26bd069eaa186af0d3602540498ed70c6218bc76d81e12a8a24842a380af1c9e397c9298eed1cb1067e0c186af01c61a6c0cf862f28ba3b6c2a49544833f060c0d395430e121abc34d819f0a96076c9ad912f0af20694374419f8d5e1a6c049809726ea51747ca81d9069236b473782f70c561a620c1c70901c61a6c0c1819f035a038c04a8099012e3ca415a865316c906b63578d76834f1c2434d819f835a06bc37441838d5e1a6c04c8093012e39c472d818326ea3b6c2a4862d056d060e0498099012e39c472d90890062114a071c21f01c6396c19981a726a9038e0c18c9303fe0394071954308ca0d3c0e783fd033d07fe0ff821f030626bc64983332ae2067a0ffc6b30306324c317945d0d3607fc8e481cf26b636b415241cf83065174649821f012a02640498e5d1cbe39543768225039d07fe31781ff05030cccab841ff8306324c34d963b287644bc0cf818328ba087c04a80931d9e395c04a8093044a300cb2091fb1caa07be43181fe8307075464986b3043e1a6c04a8093012e0eb40f784632782167401994310306050c7288e530c5e0bdc76d41ef8d661a6c04c8093012e39c472d90e526b61524018869906ee1674350870903de17543168281137e25444c984851eb223021bbc0930132039423385db06ee10921d6cfe70b3a118c22f93de86ef3a441208e6c843f324c10f8709016e0ddc84f81ef80ea025404b83ad03de412c4c043ad812a025c825897e86ef087c3848095013218844d593130f92427c41392fb1325087e19995730e1e427c04a8099043e073e4dd81cf1345087e19995730e1e427c03a80b706ee4cbc10f898110fa18f431089aa86ef025404c80971292269c00b9093065d09de0f08990833f067c34d86b3299e13cc89780e31b5906a6a6895e903d209dc0d48095012e0eb41bb8902875b15cc4304377a1420854106810111cd09de0498097114e4c4c3e387a104ee0404460436f8202274a144c27722b61e7a10fc0950132200c29f41ef813202540e7c80325f506a60979334824b085485041138212008c089863d2d16042406a8125164e0e0c144818780362d4a092c11301aa178c293856310f1044eb4580d50356044c5908aff166a1a9c363886d10d61f0c3dc85030d4e2c4484789c11e9a0cdc66c81f51e6e1502089c023021306ac0848125030e22d408941878356049400b80d52b7601d42f1863d06de149a092c12506b203542f18527024a0e14396868109f21b2c436883f0bde082408488770fae1f0c24c81ab2d16061c1999421116a3a145c74187966614940e7412581aa06ac0928c011706140c816886d20ba2b0a092c12501aa178c293412580ea21e2084c07501aa06acb4586c32aa604940848bc916d22eec31e821f0d4e11b414486c517ba21b44008e47084504260d58359162224f45b38bb906661a9c39686550d8a1a0424c886d1796042441f87c30ada2ef48998bd50bde246c1048f810515049606a86c32aa601d40d58bcd215e005c31e886881ab042406a81250352061c30e81ee830f18f4b459459281a40ec4368877070e08243e187d7030e2d1478b8b9a83df06a409280d5021206ac90380750c7a0ddc0f7922086ef0ddc1ac8b9686ef18f417dc33b244106a609280d50c7a0424b4580230aee210c70e95cd06f204ac1448b6124be2c22092c0d50c7a5a2c0928023108638741bc82891635049606a8109024a2fcc1ac8be0824b049435180d50c7a18745ee85c90356178c8ff91c0824b) (ReplayFast.packedGroup 6 0x71436384090d4a061c5a88c8921be0cd41618ae6830f5a2c0c34409838a1b2c36386a5081200642098bed2d162c5a209c507214a28ac00d8a28881326cc0e28da50d961b0c5118d4b2d16334419993d712ed0246048841e880f024493343fd81222262063c091018d00e6048803887f7024438f43e7812246d21f0c09108d500160488004875b0244a1943a181221c521cec0911e450e6e048874886ff02443a94377812220e21b8c09122850dbe048917286630244390432f81221c6a194c0910f490c26184821304350c26194801b06110ca68bc815d0bc6053c60b8a57025e4752184c5e3029e4f2c91f42cf820218a2142c2cf0481091e490863523221a1c821404b9d2e012a07ec24701fa1c24357913b2de6105a123c0fd29f2091c19480fd050a0c2436a832f245e2822197c6d50dd603f454094f90bc6088406d807d1b4636ea184c6eb01fa0c2454094f90bc6088406d83c1209e0c6c504807d07be371c1f08b3a86131bac06d84f5209e0c6c504850508122d1a142c6eb01fa2a04a7c85e30442091c2e480db0c3621fc581905d00de1ab410f822d10921b5430583cd1e89091e30d80fd0dd6036c2f18be7169608541108ae102da0b1c0398f4f0daa36e20ccc2471dc103f67f38199081203f20ccc1990bc626cc19993d726aa0f9c4bb828485ef512445f42858dd60ccc35089b3050a42ac14442858bc64f5c48d8a2e83331bac0cc80da820f0f0417b810705090bde35784091e4106661e08198850b1254b3a91ac833326cc14291b281fb1bac06d83c10d5e178c34d861b209e0bdc33b866b28ba16cc8b2845f092a1484184833309c6137407e83a905120a4c14a83712226066431942f78dd6036c1e085e328d60ea482783c10a420ccc04b4289839e1abc4a3807509ea1c24144801717ae272c86482a5a95a2b42144c0db05120e1403a81cf0d5e251c27a95828513073c3578947142e186c36a801314ba01bc19842858a3216342554229a9f20f7a0cbc4ff07bd064e18e90dc824b01f41ed905d0fdd036e0e780db0326053c4c5861d0c4e31fc0cb848d145e04142c78124832f189c63c898b0c3a2b8c1098be9024a1aec6d282e10266432462287d1034104967a081248327188c94b8c1e824b02ec571831f00de2e8206dc19701b604940a740db84520a2406d848d0202064c385837f0ca628bc63e82c115be39243958eb3173d036e114828901b608248f78c4118ea54441bf8c7d0d4a194c4d6870b0d8e4604436887705da1f0c3eb86a1066650845cf86bb286e2cac14240db85c21edc43b87ad22ae08a41bf80db28b231f2144cbe5024b47bc104812505c108a61448bcb0c7a08a4a7e861d23021a945f342898452044c35d8da5131635dc6d083351656096462b8a2e8453064c363886d21920b842468a2f0a5e53e20cbc197029e1efc1148be50c3a2f9c8a78213154d08a6412861d045206ac5cf8c7d11122b7a114c4870c3a1aec11481fb050b35dc517833505821cac73b86a5086908a66d286bb090e15e404d87051d1e104c07341fb98ea5a2c5a341978c46130c0808b251832185460e86a5032e303427c86c510da4324a8d821a832f065c0fd41ff808e42d465e41d9882a044a0e7c1cf190e07643138c20839f07fc0e7968b169d073e0e781ff990207643118c20839f08a40e7916118be00645d141d983b22b940ff8c870d9621b48648285295a3202142c1ff04d70f0400141ff8c3607fa10fc22d20ba084c30941ff8c423204572821303fe2d3c3108c8115ca321417087b30f9a3f941c2822518bd07fe3108c8115ca2234642417382e637aa0b4c12f03b61dac0b441fba3de047e8c68bbf023d076e09787ae83b307640fd8c8709fa076a0fdc1d90c4232040e781dba14a317a0eccae507822984b03807d0a12141462f8c8718f607640808c8083b33b9c5f58ae5063a00640b68b4e839f2b940e78213190e54aca578a6103d2586463d41cf8c4e30841c28ae5295a1ecc3e6861b1fca32120e3cf49088e09ac7a7412188be47aa071cc990b12322a061c63d2335009e0138a2c812f01344434027804e025cafb8a490186038c53640c3804e025c0618209100a2924080861524b2188c90091e314ce0c9c9d888af0ca60e5c2368df481870b843d6915701b65abc53a4097812e188c0618002812f025c53a80c38ca6030c4128a11058627f2061c3352b7a287204bc33910ce40849c24027818629b404b8a750242009c09582e3024b07ec3d640278b12299c2b4802706f20e741d083971492365c350846d0ac60fcc50894170c8246c2090c0c314da025c53a81cf1492025c53a858900ea030c53681211422190436d87cb01b5048604b8a7501860e6c53640c3812e29d42c48a67018629242b180e38c7a04848cd40c3812e183453a40a58256011a04bc9fd06720b0c508809710ce292204bc6eb012e18f492c8a6c812f0ce41618a11014a159404b869f14a9029619c89e0812f158c53383330acd02560e38df910664c62049d69117890246048933b10da1b1c35284250c2a0254048933b10da038c363867d069a024c06189d9050a23da04ac091267621b405286c70d4a1094365834d012a025c48b95ef121213e4283890319a6229a04bc0970187024499d886d0d8e1a9421295ef03b218740a7409781224cec43680a50d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x130c2b9833327ae1c4c99882d50d0e031498788f080b702a402d81671785016e05480890c42053c02d821b295a43243e896b10c3630ba04ac57d012907e609581fe82e315f412341678c36022206ec5791b9502a610d80a9056a08e402d80dd01121a6c76a863d0e1e410c60540a98436022438780dd0d36410c044862100b602a40fc8e33177102a6044870f01ba1a6c10d834901121c3c06e869b20860224310805b03f2184431e80dd0e1e258c602832102e200642428c01072e290c0ed812f0ed61f44419816706ae02a4a5085ad03920cf42bf839a848f12649db417181121a6c308863d20862dda06ec0890c420ad40fc805b048e086c2188b2f0d5202243088213118605c41908afd06de0374137436f84262dcc59740dd8c8a022438782c10cf645b42348b27067203744e785ae81bb02242428397025e0374ae78b2286431aa4116833b0df50b7e87d836e848f07e4587823900b610c410d42398c4202220fcc0890c42016c10d86d91da9024e2b295a88113000c1908093000608e412381f905be02241c9c00d10da0c2686483aa8113024c0068875106e21b44108813029e2cbc5918ebb164e2c3c0448b25093215f443888a08113022404942df80320b7a16ac2d5248d0b7e0a78093165e5b0458741f98126000c1238239001a21b402d81f900322c846168b2683f3024c0018247001a21bc02d807510ba18f491b80932cca07e2123c05b061207a41cb4239ad16016a058c6a10211024e058809301162cb2058c14f01262cb45e2924b0162219c60440b1829e492c5e2805b01262cb40588c1f0abe0e4a058c0b1165a024e001805b042a0b8486487d1029e30c404981f8800706bc00140b1816230242b683331bb208e402d863d048e466a11ccc09182a158c11c8c24816302c415ac1af029d02c64bc92d70161091e10981f883f706f40848c6b132a14a20dec10918d607640de8b9515aa186c63490d9167e3f9c45a41bd821231ac384848503b22b540de838b167d06f60848c6b037a07ec898916f04a228ba0fdc1090c4e31aa0dec1091fce31aa084c76d07f2042403a86b90e16194c6bb870103c215ec0d787e723524d7407282b5145e555494a84691a1a0fcc363886d10ea208441b8525048e087424381bd0b4a005c16f81fa87f30fe435c870b0ca61c046bb83471b4a003443690c90812117cb89828c8813194c4c589b302950fe63b68075030e1db40d786b90e16194c380898b1b4a003443b87d710ea20dc4368821107e01d41fc81d90342301a1fcc65316ca0fcc0d7857b05be14942bd86eb03f6036c27c85a508d228bc4688aa7162a57845f2411589fa04521d2c5d10b9e10f4198429f9382063c14f908e869315cc82041c79e92071c7318e74860b421436541eda8020b820dec6c323ca30da0dcd4bf0841034eb19874e8117130c04585f70c46040492c9105060a09ec12e8a2f2afe034c1a441b1801a3c2a045c4c30115052e3859437037a19ea045c08b020206c2045c621063e040430a86230296201404596c91dba3af20a5d3b107f209147518e452dd1022e40291ef0c46188430a81010372001c0f6808b11ea0ccc00182930e1619b471b814a8117001c05d822d01162dfc5c6846d081906e63118621066606e46ec4345a2963992140c33b243d094e6b6825283b32a941408bdb0c4207160e28b69154a0a045ed81d917ba0c7c88b806e838b0e941a28aa5050207145ed43a588122f7c1d2925905510e962048bdf17c222741a2801717c20e942be8bd70af6250c269856d177a44cc48d43a588122f7c5f081d917ba2a94a2c903d298a21b432290c9202e3d941708209074a084c5ed43a5900a4cac6c791ef074a25ca204caa50c422f6c140c21303b22f741a2828116d2044c5ef840905c21eb43dc8aa50d5a3d9484c440983b22f742048aa4850307645ee8aa505022234589428183b22f742e48281179218f4aeb428188260a045ef4413a79600321a2caa5068a2f7c0808bdb03b2431c5ee4345a9a204045ed8b1303b22f744468aa485532f6c589863f03b22f743ba8aa483b3186c5ef841302022f6c4a18aa5082a2c4c0ec966517c1076686f8ee105520d140ec44158c362f7c209810117b65744af78be0882718545ed84150c362f7c006886d2192104c17044158c2a2f6c089861b17bd104e1098aa488131724356905d0f76212484c957b2b250d36199804c84d7369435d80e72de626820d7c653220a1c2c0808305038a38dc4ef4187a2fe003208ac503002d00360d781870d8e1b2c1a6800d022a4d2c0d98238822b1a940f48e20801b06bc0c387130d9613d41a6861d2c3a176c328928504d6295c0aa839f218610742448881001a45b408a8930873f12a4861426b8d3e127c9a5898d133a334c6bc41af8eda061e3618187073e09ac0c3839f0d8e1a941a68409030e06bc1cf44098c4630ba1cfc39f00321b2c36386a5069a102428184130c3a2d84b458c968827016cb458b2e88133234b458b56873f1b2c36386a5069a1b0c80a861d1ab9061e36586c70d4a36940e290ab030e102400b84fd029e187464489c52d160e7c2408b5305ae28ba204d0ab136607146d286cb0d8e1a941a684f90a063bcc30e899b0812246c2408a2e88131b0ca31968b1681061e0e286cb0d3e00640c38503029e1efc36741878032) (q (ReplayFast.packedGroup 6 0xbc345869b01de00ea031c063060619ac0634063800a1b94062869d0d3e0244246851707e202bc01780630d1600bc34d80ef153d0246342802f0d161a6c18880910009039e0ba84ee818f031451740af80be444c1108247234d02a622c8e9481473564b7b91a31a7100be002802f092200e422f868701460fac17240a383aa00e2048c69d0d3633cc06a8d18805f00141e080390af6031434e86e50dba1a7c33d861d23f21914b388f5127620a2c0108035005e328c6848cfd1a0a3d5c67d8cff00ca112c14b830105fa337c68081c91e060e6c8a0840b076235ec681402f8d3a1a6c34f9287021200ba03cc6ff057a09da01dc31f1a6900be81e80ca800b01e4002805b00760f341e983d5005e12246ab4079800a016c01d83cd09ea1a1434484ef03ca1a7c34d8a4f19ba05bc69c403b800a00ec03c8ca10122079464f816f195101e60a08eff000900ee002805b19660f246574005800a32a40028cb5195e016c01d8cad078608e4659403b81521a7434f83a9000a01e401d926b018a00e42bd869d0dca1b7434d869f19460a4c03192870212183c065916d0d4601d4364940080f317ec34e869f0752031465380390dba10e402c87790cf632cc1d78cb108ce196c30782910892444c6528ca307c20704488403b8d3e1a741d4840b000a49ac64e80c5194e328c721829d0ca232e2002c05b007215ec34e869b0d3e00141d48079005e0f441e3913d1aae16cc03a8305225900be02d869d0d3e0ea401c804f055d001602d800500f200bc1e883c71aae08e469c402f80b601e434f869d0dc600bc01c80c50d360abc6948d4d0b66122c078866b0a663554271815d053a11646738fcf19ea048401d824f049a340c68a82b303ed00ee0628d290cd6355414e840b0076340c72181a3198500ee335815d007200ec66180b7256100ee20586e30d3a1b740518e2d088609946cf854b04461c1a002c40b0072031434e869b0d3e00146ac8d2b007616cc21c8533198a05740578e2d04ca09c43c18d04815f0314695824f03fe341201dc03b0d3e355c832814e807716d401c40058d3a1a7c371802f00b600e41e581510b6a1a7c34e86e3005e016c1e58151081600e4062869b0a66138c0ae803b1a5e33b40028d5f06da1de4a5f8cc901fe3422002c05b0796031469786dd0cf6057434e869f0dc600bc1f98451088202a430780af1a36070400240af8072119c32d80af01cd00ee24580390d361a7c34e86e3005e016c1e581510d0e1a14335803b0606166415c81fc807719ac21c80eb085a00e422f869b0d3e14cc0ae84e300b60f2c34e911f0af600ec2ce8d81028603840e08153018e1a7c03a80c50d3a1b9434d81ff0526081c0a392872802538406540c786ca114434e869b018e278a0a9c0c51a5a358c6758cf7053a11647e7403b887203ac216869b0d3e14cc0ae840b018a14d40a98d2d198e00ec05387430e6e555c0ff8d0682a71a7434d845106ca366406387fa82a3102c01c80c50d0a1a246b28d31091210b421c80f11ac2332c01d815109de412429a92891b3105460408f3e80731a14344803909d101e66a883d3079a3532020c2ff063d00e603c8041047200e203cc1510071010601c8041107601e40a8c6850d120fa427440798d3a1a6c34f805b02a201e424485bf0752054c69f41518dc61b9436e816b02ee0544217415387a634da020c83b00721a6c34f8041012232d42df83e90a65031e8a09235077d02460628ca70dca1a6c34f81e5193e045cac2936b193a0a4c6518271140e0a1c246805a808332a40be816f2df900e601c8ca900720ab4650821b196a32bc0358cb3196e1134148869b02fa01046568d7b22820c8c17f8301067a32aa020c21b007232d41568ca102fa32cc65b844d05221a7434d869f07c614cc1d4911f0b3e102c8b1847710ae32ac4038ca5039a024201cc21b018a1b7433d869d0d0a1a6c34f868900ca493441d82b502a601041e083cb07a20abc1d4911f081613a40b38d5b1a5614cc8b1844d0b3e351c01c84768083016c06286850d1213a41f180c71a7234dc692835f00820d4c127824d19fe47e400340c7818a1a6c19182ff06020dbc6a68d291aa6351468a844b0536073412680c686df0314020836f1ab634ac6a38d17089a073414d824d07cd0dbe0208065018a112c6bd835f22820d4c1b7833d1a66093468f436f818a344c1268d26867b03140e6839d06e20a6c6874153818a493434d8d651ace34f46ab845702a6016c1f183231a9e0bfc18092831a92346c8a0839c82a7359c22b8d3d018a34bc926869d0d361a7c1e083c71a9e447c42b91631a3635241268299039a48d40a942b59076055410d82b500b6147c79f42b590761a1434484e902fa059a01cc807053600e2157cd4d1a9e0f2c65642ad828220ea148c0c5249a03d46534247816e338a10dc4f52da1018e10d80631946093467c4063849e018a10dc0c5194e33f41258d0e83ef031434e86e503ee086a11cc69b0d3e16fc83140eb818a03c40758cbe8437280c11041ff80be031434e86e50d3e088488992eb076210e4148417f87de05fc2c140c583fe03144f3869b063e1a7434f822119fe4a1c44d80cf021257c4065833b1a6907fe342868b0d3607fc15782ad062107fe062908c829f053c02d41679a7a053e1e58d3881531a7434d86288113) (ReplayFast.packedGroup 6 0x20c42bc861b18850186418803a807b00ec01e833f007a07a40098a95042601845c290910185018601d801301fa073c54a833910ce0b0c5814013807a4294081803d007614840308c7518b2051c009833b0dd60ba401d8adf05862d2419986270c36016c63e804b09ee08b41a58f9680c307a401e4013828e0ba401d81cf0c42004caf28c748027073c01d803d0c422b7c06d814700262d2486c82c327d631f2009c03b0c42316456f83c105d23f9c62081070752004c30d838108da41447cd403d80760374031859f00c200f4048814f015d0246030803d007602bc2bb80dd007656e492f406180c2037410a96ae80c700ec07f803d015e024407f80dd00c603ac165406380c600ea048c0ff007a00ec31080af18b202440cf80dc81ff03fc01d861b0122018410a803b02863e9c0b48197015105a662d8ea515a1050e03082150286211c3db8896828756b401d40ff80c2037419c82c315b9018606e80ff00c2050c011814f02d200f45cf41698286008c0b480dd04265aba0b4c09101ba09fc568416786764e120a9c50500b5050e07f8b49012200ec0a184f50a3a144c02d82291675050e0308b4701fe024401d8b490c4e016ca7c82211502141403e958b1b8d018601d937301fe050c048803b120e2d24388862700b653e41108a8100fa14646d3958b1b8e13fc59d926900c2122476140ff807603fc38883670122178c01e80dd1606054c0cf8b3a82a7065401d40ff8bc600f406e803b02a62c0c07f95b724bd054e2f180dd028e008c0a74147807a02bc01d40dd800a00ec0e787090d5e03f404880dd02062d241a4909f037a3d6463a40dd8076073c07e803d0e1203740c9803b039e03f44d6803d028d037601d81cf01fa00f4a9b927701ba051e294814681bb144c01d40918076024406e8a0906720b0c06440dd84ca0ccc0b3815301ba29020a9ca090046102c01d94d114b254f40b3814f142e054c01e4167807602460e780fd0121054e061821306c1054619c8398829f01d419d814f02a229342d790c910960b8c09682e1009222dc19d86ab0076451437d83570b0211ec3e987bd267e101c24d88510bce173c52d861714b9054619d803b24be0d5c09787d1219218841528c58829f0cec00b8a590f624b2a0a3c03b0512018c01d8289012200ec0e787090d5e3d641c58ad081ff2c0c59d819f141100f601d862101fe00f45a48143a9a200ea07fc03d01fe040c0a1803b15be1c3c5a48023090a31640b48a5a828702a401d41038c4200ea07fcb47011631d2020c627007500f601d862115be0834163803d16e6073a01ec03b0c422b7c35a88b2807700ec01e81cf021206bc35080ff02062e7c006886f0286010442e8ef71d35050e01d80ff007a073c0d78103173e003443b87d70d7636945f289ad0341040e01e803b01fe073c08486a102062c545b5854d10da0032081c103007a036c01d86a50d8e21b441f878910ee1f5c07f81cf02121a84b45890716062ccc094cda50d760682081c03d039e00ec08486a10206006cb458b4a820703fc01e81cf0076042435081af17ca2e7c5a48c7d001a437c4368877066a43243e187d72a620d5207fc0ff020600f40e7803b02121a8400d951322c1040e002803d039e00ec08482e90ca61a842fd80ff0356044c89c81e90d1a0c948518259204e459c003895502061f14814803d039e00ec08486a12b0d040ea80803a81ff00f40e7803b0d4e06bc5f283371d9900f601d803d0dd61c8c07f403d800a00ec01e81131b1a040a090c0eb28a503feb608be4807b03fc01e803b0207040cae88b1482075b0401d40ff8dd61c8c01d800d23422f9201ec023011600ecb608005066600ec006886d107e2f940ec8d8d17c60d645e58579016e07ac777924f088a14b41d9403b807a31fc094803b188a00f463f863d233600ec07f80232bc503fe01e8c7f169a085407f80db05c243243e88ae32d222fa207fc03d18fe2d3410a803b188a18f4913403d81162fa401e81cf0352048201dc03b17d20ce407f8867169903fe01d8be90672040a01dc0ff039e06bc350814318fe2d3436c821517d20b843d990c90f9a1f44486803b017504660fc8bb281ff00140e780db0782317407f80270232051c3869043169a0404ac78c7e81ff03fc0a3c0750287073c4128b4d17d204840d495d518fd04865a68ba1066e040e1618ae281ff073c4dc91d881d70cec3d840c7870a016a062c62117c902be3108b9e8153189c02d40a384260f7a048c62114b5018e3108c7480834544176863f166500eeb3086b7250a0d7486f403990aa20b41bf83ad00d20bba002c0050072018c020803a80f3062485b403b807613d400290770b05018e06286dd1c3500ee002806302060fb4002808f031200ec00240638072031436e867a807300e400281890d360c9a020c76f000900e601c80050d0a1a7c34483ef008213bc2c1811728e901060bf8004807319ac01c8d388077062c69f40399a7a016c01c83c31a6d00e600286e30d3a1a7c02983a9075e0db476e8440805f0f3c02d4005818a1b74002803b005e123428b867b07e20af44c2847e805f00ec00280c50d0a1b7434d8689007219ec1f484ef008203146548d250d0a1a2400280c50dba19ec1f484ef007600bc1e080a31a8602a40034039807200ec371846700f21bfcafe403b80c6))) (q (ReplayFast.packedGroup 6 0x388c07181910ac608e48b8919b066a08243cb8a710cb909fe5fb856d04fe1654711819120b245c213fcbf7193246e44338b5b17ee0ce413bc2c315e10266253827f1dca183413b941d2372064404c427f97ee0ccc0f5870b19320794112427781c608e41588c9884e307ac19982b11dc9091e0118c6a847f1db464c422397ee08e46458b5b189a3b946918223047e31ac93d90450f96461c8cd4223991631342af8565002631ac2878222847f57649a542399dca31342b19281233508a6722825d051908961c68c4d004601d4635833919165ac41c487d10faa208441b8225002641f424c853d081e3c02112c7c3066627542b68bbd2266246c9c29013065502665fb809910ce45641398b5a8447322c07193510256088c3d682e28447455c1fa8191206a2fda0c6c59f093e008c772818d0b4e20cc864928705c106362bd932920fa326435c80a2824b29b478f8c6b0aee41a409586b9267a04942bd80a2824b13d4394411b866607aa04cc099206902fe05b811904120b8485090c904b21f44a6e828e80f3084c02d8383024a3d7403c805b04260e0c234811b066619dc0a782930ab202fa092c40b0bc641341d480230237046c109863d00b60e0c2f987cd10e6178c110861b0cee04947ae8dbf04463ccc03e86cb031a009a092c5e300b6102c08d861b08d20ea424f8125009e4952092c2130c7a0e0c2f987cd10e613d428a81250d96009a08dc21300b60e0c20585e30442046c6df8dbb075218a43699268823718a402d8225079a1c3c08d90dd07523d7208dc70f08d2016c36a8ed904460ea4930811b22220902112c6b31eda3d7c1d486d30cee127c08d91cf22220832111cdbf1eda0f347b7412382460fc402d4147828e53da054c3830151087e10a8314814b0b84171820901490016002924484370014820420d800a1d9a103c005102907fe00282ea83fb00141dd41f9800a44e20fbc0050d9d07ae002946c83cb00146c641d5800a0ada0e7c005047d07260028d90837b001499841a3800a4a6a0cfc0052a89065e002956a832b00148214193800a4d7a0c5c00524f905fe002961e82fb00143f94177800a5c3a0b7c0052c6905ae00290da82d3001433c414f800a493a0a3c0052439050e0029066822f00143744103800a1a6207fd0e70c6a045c193829481fb525c1ff40eb89f207b2074c0050d825a0c34c40db8ad6004a057c06d0d86000a048cedd110d01b604880af00b6010403680c1800a3634089406d80da3be40d584fd23b63c24060921880db042435386c7035621b44358877107e1f0c3dc87d700da036c1c1940d0be641e47b2835505e2216481440db8d4e1b1c43b886d021215341408b3880db04246b4806d180d03062a68afe815f010408980c101b606ac05740dd910a0cc2057c023131a38fc05740db80b601040ec838509fa044c0608589018a1b0c0d583a90ed22f5406d85890a360d2c414900681b71624192834b10523f4a062c6a30d4e2dd2060c05b0082004c048810903b213f48ef881910ea42e48168b74812301040898091027a04dc0d58023015f1cc443d926112e62242048c0412696044a031d4531621010602d804100c62dbc0488bed0a06008c44d94848123018c020805b1dee1b0c1a58d19214a143c1928a290a123f6a031c04100c63bdc020805b00c602443508ba50a06033c91240918082024419b90a52736416a051c6530b5502460318ef70081018e020805b00c602440518b5d015e1424ad740af8d4e00f4a42906f10da21ac43b8049041a1f0c3dc87d7053d028e04880a3015e4e6c97640afa14a0102051c09100c6016c0f480a306760b0c064850925d9028e50685092715024602d804100c62ec4583907b0a12429450d40638046010602d804102ba042403181d9129a2dbc5fc84fd007a41bc436886b025a04c486487c310261ee468c955d111643b44ae82a708f615ec0e58645012222841bd84068123004c06090f705562f3a036c33b09fa416a031c06303d20452031c1091a3223bc01e404180b613ac084804100c6286c71d905b1451018e3518109007a21dc3eb806d03b24fcc5ca404182122ec45378dc518d900f685c8cee80772ec40659160802700ec310801317ca028c01e81d901222a9a01ec03b00262f9407e81cf007a2dac020805b00c611a405181e917c61c3c1a0834b09ee148430d80e9154e5c147cb40a380262f940098aa700262894020805b00fa00f45b5803b043e186c5f3406380262f9401d870f154e028c5128063000a010402d807d002607641c284ff2b1a0f6c58a87ef0666204c3f1903f206d028e020805b00262a9c01d803d16d602440ec83850d66148430d8be70b9208b47f282f51079024601e801316d600ec7f4861b092e199c5f34063802600ec2bb82252a4a56c458a837907690186443805a807b004c020805b00762a9c0308a25007a2f8c282809100c60762048c013128a00ec2bb9525004656c42898379162a04aca61864317c900f6002803b0122004c4a29525093e008c9a58379162a04aca618be51d1200f4a0940918076004c553804100b6018451281d909fe018e05180c480c30cfc01d403d872a0e9c4b3401380c200f401d801301fa073ca7c816680c3018c2ac806080c7004c01d80fd039e00f417d80630c7a01842bc83211589018e009863d0076) (q (ReplayFast.packedGroup 6 0x45b206bc00d10da43240f640978bb6004c084800d10da432430a911501960b82014c5db02ee377c35f8103092e035c04b86150212004c00685db0052311c88a9152812f176c0bb8ddf02fa0ccc30a961d0c3a0da41d4802500b61b0c193809681af07942ed81770d7e040c2ed961d0e26042cb1d40338bb6199411e9252803f00c400f803301ad02be3df80ae81cb546c5ae40dfad82036600d859a816b5b045f6406d8036158ca7680b5179d00fe06a801b00da0424579803f15aa13e485c91a1155501b600d80d5007e15dc06c8af300da2b242b18f550d422a12036c0d5003603645798aab11d21efc036800d10ee1f5c09440d98036035401f86c3214a0dd4b338aaa81ab1b0c062c1af0e4503062bd80858b86004a01fc03f003602140608aab003623a400691a10f462bca060c101010b00fc006886d2192006c5738aa9010a0b84104811f02124684576408580362b9c01f8999001900fe01f8063835e496201fc01b0d8601045738a9903d20dd46e280d515a9006e01f8023003500fe00d80c1003607940848075007e018c80c909715b63f5c5674063807e003443690c90212018c31e82a280c7003401f85e32cca46848e040478af20ccc60980ab02d2097c09a81391e3100fe00d8393035500b62a7801280370214016968b008e00fc031800d00360362042c1f7008f5a2c062804713162462023c0c52d16178c3618047163e04243df8084808f018c062800d10ee1f5c06c81292d16011a062c5e300c6003406c90c9018900b6031800d01b243242f1802d018b0b848d0889a805b00b403193c70f465a2c06c8047a19252b4545402d80c6003406c80c50a9a011c00dc5e32342454c016871700362d82062c5890d7607e2016d153005a212a023c0d9008e2c42031c0d92192178c03681130c3a06ac062854d1a1606c443b87d706ae011c03140d98bc621b4447800d00da044c0f4848d0c3a15cc38981ab018a551c06a80d909ea1714a2c857b1c422ed437940d9801a57ca06ac5730e26045c0d995cc818b04242c4919d040a3b04231943b1d3d011e8a385e32d164834154801b0e2e2c6a01fc1132d162c5c006811d162100f631e9208805b2ce42b28b448053004c006886f1f46061c71a855d2a562b0a012c02500da07a406a851f214a042401e868d0bb6551c68c8029005a07645f68b6f1a963b444a5857b058900a6012806d03d203548528028807b00f4361802500da07a406a90a50212079c0f1834b1a3259ec172897704ba459c18f802d11363d6a01ec02503d2429406c81e701ca1d5c03680d50053004c01481091a3200b2014c10903b203145f6802917f100b603680d502120d5c3e9886f007a5a8c841402583d24294084800d02aa21dc3eb80eb007e009427a811509f2016c0ec835706b60cd471382c12d16011c86185b9005a03947559639184d011e0ec8109044500b60f181e9214a055401f802501be13e40ec8109001a21dc3eb81e701d60d6c16083571c4e0cd427a86c109de16e49d8802d031a08ec501403f808e07a4852803f022a187402d40df821213d483593ce808f07a48528017001a21b43e190c905c20b8c01f811909660634109920d01be0294565403f83d2429400b800d10da1f0c8648109007e5a2c3f181bf014a2f34b608c4a807f07a401290a502120492012c1e303d2079c852803f001a21dc3eb8875106e21b440987c3219221bc08480750b5a0094226813b0302275c5fc84bf06b60d5c09580f5053607341bf882f0b0a4a4c45082e1083208241398c4f008e2d720c0c1e9214a003443a883700ea00942bd93532816004a09dd0a503d201d4012857b02aa1b04361813b1e8e129c28f9656827742940f48075001a21b4012857b1026055400995971d56016a01fc6c303b200fc09d8181001a21b40848e8514fe30b461e418183b204246368bfd2d7d04ee00688770fae042409d80750d8600fc012857b001a21d441b81092d1624145a28f7f26a6301c009823721ed03ae006886f03d2429408480750dce0ccc0db81a501d65a2c42e818d037e06045898223ad822d120dfcb571d0a2c5a0c0c00d10ea20dc436881303010636b4581090d863394b608cd081d7003443b87d710da4324437810900ea217409d80eb001a21d441b886d102604940c0c5ad004a11a42bd9315002615f445090d122a504ee0ec8e2706ad04965f68e851919046636194630d4a352c0848ecd1c4e13e4b608c8c81c70e0402d40bfadf249ca04cd193065901565fb8055017e46e464c8225013102fe2b980bf066606f205fc0552372026613b8b5a80ab0154375823e80ab02640098055004e322ca828f1f18d602fc11c87bf00b614140c68055191602640099505024902fe02a80270132004c6458f1f048d015685280bf1916015411c809900261ae463580bf191601546268bf713aa35dc051833503c215ec10e890104b2097402d832b09021f0c57d8a2e817f27548ec405593aa15c404c950500262fdc4ea857901c60ccc08c892910ce02dc1048baf066a0b8435d87ad0f6a207c40c813b18d602fc02a8191186e23340df8155071e259c0c08312827702dc199815d027653c425240e396b62fdc35c8d77066a09da04ccbf7013209fc62680e3193246e411192210046159463540e384fe313404c8bbd17ee15b44ea86eb0b2a) (ReplayFast.packedGroup 6 0x4a09dc597002504ce2b680128237129c0094047808e0eca069c6f501a5042e0fd8c6c820f178c18540a3873e35e2040c57b0b86042a036c70f22be0624238404f8c0a3d12012c06d004a3694027908d145d013e0128da5009e1abc051898b11d901b602786210c4e016c199870b032a01b408393d70d5e26cc29082f703ce1042036c04f0c420ccc03689b327ae0094329814a80db013c38581950c4e1db4898404f809e1db405d8025023606a402a85c900da12c403a81690eda01b425880750102009408d81a90266369435d870b0276194c4c581a10146004c5b287d10af612641f98ffe80db04cc012811b0352015402781550c7e01b406a4155823600940d48129009e02ec01281a90eda015409985c927ca01b403a4133804a046c0d48055009e02ec08e8133115603ba099c025023606a402780bb0eda01542e48129121a4f9442385630f6e07b208dc76d0e16022c0ca86a100aa046c00b813301fd046e385811b032a022c02a80250d76013c05d8a311aee028c10e833504b20cac3e2908b295a021a040c081009e02ec385815501160654350805501ca28c40e24155804a020402780bb016a06a402a80a98b9218fc130408181021a8438581950c4e016c0548655066607ac00981d9093220c42ac804f0eda00940aa8e0b14d212145134155902e206c3e687b705c2084c5568233154502a604086a103b21c2c19981eb0026189c31088312236065402d876d17da055427b838108da586c0838f1f145102063578621009e08840128da5113602040d683350ca60b843d691570656096485184a3041a256417f86d50c01020601286af0c42013c44d895717ea2c6c31f92f11aee0de4054834717a209ac04090d282ab03943108bce826704cc00d40e79daa021a037d4012335009601286af0e16039c4a3806f09ba45bc1dc406f804a1abc073894703ba13cc0378ddd145d039e01286af0e161484238820501cd042624f8fe9128d01be1fb80258d7206bc012804f014635dc0f08629090e4d745174025809e02ec012808701ea042418f806e8213013c7a04025835e015431e8155025204241098025007e0cdc4f0415580aa18f402794a5017504263b6870b213e01d2027c70b0212013c32c867a809f05dc30e804f1dc1042630e86590e16543c4d9898b0c2a186c02a81770eda042486f805b05820cd40cc891b023a04a4836838302a905de38581950d6e1faa0b4c12927c9055e236805a82ab4114072414f842600fa0a4c08b0c7a015205fc19d0025003600680be80ab003402a413b801a09c2013c00d004d04e6006814881ef003407b4135801a432a05dc00d017504a60069286824b00346fd411f801a540a08ec00d1dc904660068cf2822b0034b014113801a5182085c00d2c790426006950a820700345f840ff801a30ea07ac00d171903be0068b3681cb00345e940e1801a312206fc00d173103660068aea81af003457c40d5801a2d0a066c00d16a902d60068b1c816700345b140b1801a2452057c00d175102b60068bfe814b003462a409d801a2eda04bc00d18e502460068b0a810f00345664041801a2a2201fc00d155d00960068a9c80372b64006c0d5001a0ccc00d8579016e4f5c01282d302d20a4c8d38ea1019900a605b81950af20ccc338866f03460aea012c0b7032a0ccc0d3401b801a0ccc01f8013004a025c048801b02ae010401486c30362453419a8d19013a45e41048d95004603bc0ec8695010d027619c914c812f07940064091803602d2012c00d007e004c00d80410052325c352802318da4b1c0128a6e807f006c020800d066600a49eb8091192e516443690c905c2082419981eb0ada00fa048c00d066615b49eb81eb22f2082401fd133177a00ee48d8228801b03540068041003600ec04880d5005200fc00d8097013a0d041618bf4813b025cb21803e812f035400680cf22f1024606a800d008200a401f801b23a62d72006c0410d861c8c006886d2192010401f801b01b25b04072406d8f7e18a2020c0290d860424058804100da1aec2bb81af0ca63694051862916ca1efc0fc8547105625b40cb80fe80db010405881090aee00a43618021027a06bc3298da50c5225b413184a28083042405780b103ed00a601486150036187402040298d7e406c0f28028806709f4aaa86510e265c1c8b64029801a21b486487c30066029401986511d7e004c01482dd05b6587414195550d2e0034435903110da432435f8615007e07b40cf8ed72e0e098c30e95bd01c2016c18c8503012222e436f86e100d9024600d80e480db0b7416d814f219a0272019c0290d2e003443690c90d7e185401f803300da5554328819f2b7a212c06f915280db1854aaa83332c3a194400688730f1a1afc01f8091012e045c108822b0c3a016c2b680ad00da446c160867704aa01cc44340ada22609ec1b4867a812f0244006886d219219d4b89806c81231854361809680db0cccb0e928500520b7416d8293015a02cc00789670806187424a809100b500ce006886b206221b43e186150066006c03a95550d420964a76806d2c922fb2019c615001a21ac818886d219207b490d806c805300a401983330bb605dc0bf800d10da43242bc80b7217e249204bc025064d00ce01485db0c2a377c0bb86bf0206125c04b80d7006603ae3288713211a)))) (q (q (ReplayFast.packedGroup 6 0x3b2c0d78ec680db186c00140559dce000a025c06d000501067af8f5d035636ea01fc57d023500ee00186b30af613ca019c627000500ae09781db217900a60b79644804f009c0148e01033e402a014c19903563812013d0071bfe069c801401ba15a000a006c07d04ad000e00c8002801305dc22040038006003403a800900550036004800d000601d4012833323360e64092808b0399000e0068003003600cc06a401b804a000c04b800d0226006a001c00d0006009c3d990c90f9a1f440f296b10202015401294a90165009e171812f03d2009a006c00300120034080805503ca03bc05a400d801201d436d87b7018a01540a782e0800700a400180b503b200ec00680e4800700a40ec83790012000c01f87b724f61b6c072855d090e021a01fd51b007d00a60128029012e0ce4019801b01a900ce0128097067200244f081e500e9006e161801a8007031c00180548053009400480290666079403a803b006600361c3800c80770de426194b503c500ce0a880a480530de400480330052018c02a8221018e0e1c01d81e9004e0c9c0978ea703ee06f430e81bb017605e4073403b801201d403740338ac200ae8cd802980c604a200ec22d10bd0026004801d00c6047200ec02900120074019814901c90076199809f003a00ac9ea90e70266068a019c029006604cc01d821a806700cc19980290012052408d8209004a029407a86c1028658a45b9825905825584501403b823601040a5813b00750106099802d002605a40aa803a80670cdc1998009004a00a4045805527ae18f405281330436046c8a2857b005a004c0b4819102aa456448d8209045100a60048025005205240524029805200240a480fe8053002401481f903ca0382014c08b00aa18f4072833903f602ecb0e861d07e6031c0c48428801b022c02a4009808200cc0128009018a015436c800d012e405406384c5066604ac0978579032a02dc16a8027151a154a006c033018a015436c8029009602ecaaa961d04b20fcc0bb800d065615f43e487cb104e22548ba853c805300240208033018a044c19c80290205012e35480410066012c3798309111d012e1c68080808300cc0128009018a015431f86d901aa02cc77580cd018e0104b0e80bb0b921aa402580db109e125c04281810af6064404486c103aa1a540fe80f70ffd022609a80991305012e35486d90932213a020c3f3085205da019c00901120b3c01985dd01d500a62bc81eb032a02dc199817701d2081c221866f1b3606e2004c029004a187405d80090232010404e80d7015a08b437d404180820ccc0e78029004a0d2c08c861d01760024243804b015e036c042813b013602440a5891b0cae097415f40af8176031402a85c9017e02c4057817101bd02fe06c8171003502460bb80851b62079a020c0250052031402a861d017600242e4863f016604d40488041016308b442992630f7615ecb62808480531b040628055071e18fc01284870c3a02ec2e480290162035405a80f701661aa42bc909512ce04e40668171023605dc0c080bf03fd04e601280b303d204e44d84029818a04fc0bf84870052593c84a88cb202e25ca09fc4870bc2593c84e8631182504f600c8074826f038c0c488a0823f06a48838ec6822b07746d581a91fe23cb429d8fea821304246f881a91fbd04260d781a11be503a606d8440810f036c0bb843e80471aac37d40198046021c110801880bb3f4c0d58fd48033429400c805d064a021c0128119069607147ad40a39e223fdc0b190771bed021e043805d0005021e311805d004a0614094822100ba006418f834b02323d6a02ec51300321acc08440198032188400c805d0005020e7f18df703563fb202ec623003315dc00c8cd30146017448589532a823bdc4ed88e927923ea202ec083010e0174a8640a38146021c289849f0b8e045407490dc822b1c3c04340a3810e54341bc8083025600640128235298629e44d88a8a80bb04dc02e85130d82006424f89dd05b2028c0ea408780aa020c0958137027a021c00c913713ba1ff468e80b0810f020c09e813700320474043884307220de408a89dc810f429401380830d82006424f812904420c9ca0880251b76021c03e87310a1e04940a384ef060e3d6a043c02700aa04a4110941103c20104043813f01b1045602a811525e1020ead88083093e13641bc842b00a903be10a92f0810756c49a5805500320334041811d01de158c08f40838106127c98e95b10032009405889dd1f8202d407b8e9c823f047c8cd41f7818a07da0fdc6a90b9205c20fcc63d018a01520fbc5730af204cc02a802503ee18f404380e101ca02940e694ad2c520ce43d682592062555474980ba83ef156402a8025233604a4109812513c200fa0f6c12f043d07ae2ad81890129079e09d814b132107760ee8ff483c7031c02a4107820e28fa0f0c07d1b7507767fc853b1e6107361098054838b008c09441bf88ba08c20dbcd89034e438202dc3d900b506c61eb805a835f0f0c02d41ad8792016a0d5c3c700b506a61e5805a834f0f3402d41a187a2016a03dc07b00b5067e1e9805a80fb01f402d419d86fa016a0cdc4ff00b506661e2805a831b0f5402d418989ee016a0c3c53521c9004e2a8801283031554009417d8aae004a0bbc401002505a6202801282ab066c009414b8b26) (q (ReplayFast.packedGroup 6 0x4cfc2ff822f0c0a05048a2857b03960d5c3e887d321921e1c3f882e305c2125c0888049043213b43bb84f5017e1d7c1bb83a11b1601ec1b1805a80df1ef43e9835680470cec0114061953240a4555405f80be3e7a002c76f0009000e001800480bb336c002405581be0012029c201000901461808004808b05d40024043818a0012020c2fd000900fe4d2800480630bfc002402d81b22e9200fc31d0009006e00289a50245001601280550009001e0638dc2800b01b400f801b010602fc00280510059001600f8063000e006c04180bf006200fc0088dbb1ebe3d7496681af000900fe031801b010602fc00c8333009a37c40308097020e19dc0e491c48063007c00d80bf006200b400d8083017e0d3400d8083259a001405f8019282201bc0c18157011e034404680212d6e510c0768263038d00c600f80630036020c05f801900624b34a2180528063006c05f802d805a018200fc031003e018c05980070036020c05f801924da25d41d4926b2d36102c6dd803f0dea064c887908d0482098c6ba8de1127237bc1508e42807f006c00c8063017e0ea493580aa801f02ac00840078036020c05f801900e6003c03e802d000a06a4031806124d65a6c7af824b00220244003400f8036020c05f800f00ee0322007c01b017e003c0d4802d0009003e00d800f09c600b40188f0f00e6006c04180bf05d2001403080f301163b1c08f807e801f018c0208ff3001e00b600d808300620c348aa400f8062421c8c58ff100ca01cc00d8083017e00640028061005a03cc05886092d360ea40508043001e00fc20581171d02026c0d28fbd014e3cb414e91f0808300c48c58ff100e6006c04180bf003219ac0028061005a1824b4d80a1001e26a401f8e811ebe18bc7d7809b03e623ec7de402d8062462c7f880730036020c05f8019000a018430483a9007e137c0ac802c807f00c476380f305d23c3c08f92231c2500b601f81870af200b2018c01b017e006c041801b006235c4018801b01aa001403180410211010e21981d68083074400c80b8807f04540be403b8266034a018c06d006100d600c81d88063006c05f80f500aa00c401280630082021c01a8043150a011400c8075077a212c7ae888f2802033c44d8ef5007e00ea022c063004a006c1d480af099e03241a58a9f1ae5010e03180b304ca427c06983a9077a06d47868df11d8a057c6d781931cfd00d6020805501ea00c40318035000e02cc00d822122263a84132909f01a60e8c1de81331be23c3402180fb1cfe36bc0ae815f26d63b12021cdf1004a3eec14c80f105a21eac03091112afe06fc1a8805d1fbe3f8422883fc8083015407a803100c600d400d804522260e8c0208061004a0154888957f0cd60d4402140418036018c1d18040808b00c40318045015b00641d4404580aa03d40188063006a24e4020c67700c100d612282432222498403040318af2102c07a80250166018c0698221069600c40028f5101ee00d454f80ee806b00943368044806300941a58063044203d400d80f90456090c0108031006a02ec056831700ba010454f8bb51a163464107889a81f300940318221016603d433b80f7800e0d2c49c8a9f1f723d6c14c8e43032639f207acda3003501161a5804481df3f540d48dee81db04bc598405d80ba37ba075c0db2d8e00ba022c007156203b45da4043800e03e45da8007008a010c302945681b703ac06d818d035a3802075ce032012069c80640db9c0a06a4805400981b60022017c02f201640340d79006805f00bc8048199200900be01781ad2005000e07580ef000606ac06f40ef8332067c6f340eb9bca3f1c0d38fc881d33dd40d38f7081cf0064014c4550bea00a2072c025010d03860ec80c701c62f3a001c1730005037e5d5800281b3056c00140d783be000a06ac17b0005034e4188002819b586c00140c58636000a05fc51d000502ee3668002816f1ad400140b58d66000a059c70f000502c63688002815f14ac00140ad82d60a12052c0030c422cfc0998830814700cc0c4409d8066054a04dc10501a5026625881e900e902461998d94800b000c3138004810714840014005800648bc0024053999e014c88f969b12e64f7a002c003215a0014ac58082800b000c00c86d1000a06549474005800600141138f610c420042045c9750c12000c36685f502dd0016001808b000a05140d98033014606d43688116800b000c01980191dce00147fb819b02a6005a002c00303a2057477386f52c66244474182511f7e0064359808b1bee00cc03b807b09be020c36880630752102c0ca80a7000a065c39f8f611f621e4498f408b82ba022c02a80032b161bd4a398cd503a6187c187408b82ba470c8f3958b1d963c440b083ef1fed02260d48f72810f0224001808b010e2bb42b086210c4e2bcc0c480c7012212e441880ca812f4d54001408b8006021c576857902662b3c24c80330312403c045409382ae208a045c62115e5021e0318af30126021c56d90a501160322043c09700c62bcc0498087159d024e001862115e6024c04bc1e90191024e2bc809101262bb400c848f15b5024e0018711032a527417087b30f9a006456d92f1121a031c30f8af68123000c31f88311515022e56780870113006456d40878c7a024a042c0030c422b52040c01901f901be45792cd1d8a) (ReplayFast.packedGroup 6 0x4600080030dd6002c0078b1b11362ed435594ad0f5a1ee417882a705e640c43d987a10f9a18fc00090b308b6072c2f6864b0a8a00e412c82c904e9003e109816680172ab40908a8680132bbc5fa925d16b1000e0008003000b01b45d6400380021914375834b00da2a6c5b88bb5042652b416196290f661eb412c87cd206200fc01983450a8a080c7cb8253033e17ba000c03300c60064000800b000a007c0ae803f0dd619140018a93119e2a640638a311522366c004801114ee033c1db800f091201d2008c047152100262fd864524d60884750801104ca405c01b86051c5a015c7464003801600142fd8073007e1bac004926b0022006c12686770005002632285fb00160004002820300e600fc37581b70cee006c00783a9019e002416b8d19069603aa008c0731d2e0d2c01381ef1f32069c7ce400f81d2063404440098c8a366c005800500e600fc375834b001e006c06d8379075e49ac7b2805904263f9400480e9108a157424c818d27c1003e00586eb069617ec0028073007e11a433b848900ea003c01386ed1eca33a482e8189264d003e039969b24d6004a002c0630c8a1bac000800b000a00cc0078011069617ec32280cf153e405c700824300d10046059803f009619ec96e834b153e00ba007c033000a002c059803f0c8a003c031804b0cf64b74375834b005e084c68c400f80c6001400580010bf61bac322800f16de033c80b824306960ce403b400f842600160028033001639043758063044217ec74b803f0c8a405c9ab834b004e01c400c81ee800b002c01980b5007e001403185fb1b8e019c6e0824300a606640108dbf0032062a005c03f0bf61914021800b002a00cc031800f044200d40648011008200c40334041844200fc0cf818d034e3db40748677239e4ec431b842d015900d60058033002a018c11080430336020401a8165033e069c7548f6d0032115201ac00b002a00cc031819b010219142fd8221001e010c0598067008253cc6de867b0dda37746e440158066002c021803f002a018c00882211ee600fc2fd86450c0a3d14018d3b100a2180431a40158016018c1108645001e00fc37580150672226c7b98dc7035601f401a8a7903da2aaa00ac645001e00fc018807d002900c602e8e050c0a01046eb401580c60884322800f007e01ec00a804126ce00c40278f728063243c018860500aa1e4c7db40319f061e4c7bd4015807e17ec06d900b1ed619dc3028fc51f2e1e4c9d88fb480171914007800b0066405c059803f0d5217ec00a807d0062385c30280651bad00c60cd80350672066c01a96b10fa21f3c3e1903104d21bcc10d96c5026500563228001001e002c019806304ca17ec375806b009a066c02f80150c0a43e4937816502c238040188d9c802b010c05980b5002a05940cf81a71d6a039c7cc40159ba6373c0cc81ad1ba200546ea405f8dd600646a0404d8c8a17ec324864700d60134302805e80d7405c01f806580a21804093405f80d6003c005803300c60994059803f0dd6375c03d81ab03523e7420d86771f060ca41a18f97002b57f487180150435013632286490c8e0004007800b0066099401f85fb0dd60174032807b00be3e8402690e320161bb419c90230b16052c00c8aa91e3e350202fc03f008253cc805805506860ca2026c00f04ca02cc01f86eb21f23edc04f825d009a19dc02a832903820d0c1a7900a809b018c00d867b00be246c7b981c105be3b8a007c033008602cc8af96b70cf5002e0219017001618d431b86930142018c05a803f066618042748a0302b2118c48d400b806602cc2fd93b104b20324031800b067258a4b24926f04121f0c09587d100320ccc10d9195001e0134124824f2236041c6e8400b80c6002c51440779c0201a63028dce80cf36d43028dc0808b038c0cd9582804718f476a400b8b92084c17087b30f9a008c2f740018d5200042e4803f016a002c19d806f267e05048a283570af61f443c3849709d9002e35480010b9201143c387bb27de199c01988510f8a48f43d687db00160ba432486452c960bc4179969505c20b8c1178605021a096412d82170c6e1e541f9832f033a0daa022c035016a00fc00580010b92011430282f5107a1eb401180618466016c2e485e31fca17bc03084b305c501162e486a9008a182c426872f06820bc2022c05b0b9208b41178033018e01a424d849d0bc64b1410b83a1065e1ccc3ca80450b7607d403084b305c61eb48ab969480c313140958209113602ac5514045908a211c3fa87b705c64b2c259804480b71b6425b84b5084e0b8a022c1b126c6016a011c0190066031c0ec400b8152000637580010016018c13282e911362aac17087ad0f7234644294013848606da005c06305d21bac1a5833b000209943548221001642042ff86050046004c7b4402386761f02009c33b05860ba48b5818f00c206443e8826704da1e1ca3c9045092e14e42bd85590025002e3dd87bd21921f0c3e9818f05c100063248645000208b4011806305d2007c0ae822d0d5217ec3758b19202e090c68c885307ba1eec86487c305c2002cb4a832d0416096c0e18d8680170ba400f86eb069634640228efc800300040318aaa80031924354833b00ee019c000800b017a4fbc8e687bd04321f4c3bd87a906a901de05a833b0c8e1924354806f2102))) (q (ReplayFast.packedGroup 5 0x40ed888f06724e52011c1e50019006e0318025001a004453781e500660064531807514a2062401d81eb0afa29140838092802b0034008802301ca018c00d8a990086032400a812f004338ac01d401b80c6238c555800104ca4aacad1888f21920b8c024812d00760e9424c8026801b0064008801b01ca0084021802500c62d74537810b17f2032c09782c705ce1ecc3c680330019008600d80e50022018c0128b5d17f243645d8401b80221aa400080210036018c555802928062a62014c043019204bc0148eb10de100a603183391555006e031801b005e000435480292c1e09ba014c01b00220084021833900021aa408786f1058e223c0ed8a0c8037018c00c8011113600840178b6f008628a409780b70442000400a8031007e00cc3358ead20ee00a400d4031807e3dda017c0110682000411690cf10a61eec864951b00c62c6200ec33b0039008e00c80110109008601880190022018c1ff4011803200440ec80210d5200040118019005e004401080010d521bac561863d0062525c01d855f1a8243a2018c01903b20004354826e805f006401080010d5200440ec838d292e09ba011c21304dd008600880230042007c0128019111a2d12010c0110042008a016c03300f9008e00c802515b5008600c8025004630f200fc0b3032900460598021005e0094008812f0086007c4468a1314620654525401f803e00043548011008600bc097802104260b8413787b329b6280200fc0b3032a00043548011008600bc097802104260b8413787b314421f341194011816600940108011003e00b42bc8ed50c7e086c586402d80320094008801f0042084c5c78e150185007e05980010d52007c01082130022178c01f80b520ba223c377857b09d207a408d857d005900be01080330b92031c11a4021805e0324097801500621b6401980c71d92211440c8020806300bc0648033025e031c0cd84c4805f02cc008804314622a4404c95d5032a29da008c033018e00bc0008031016610ac35685c9002220fc86487870466018424c803b228a030453e4011800200c421586ad0b92223c9558a79006a43fc31e8010806b02d401f8497268213a2018d05d10921e9a017c0c70b92009404382132589009e00088512bd9008606384c100b6131200ac0330335004e2be882280230654551400983e20372001c06d00060004008800901a62bbc5fa83e5026615f40f28c888023007c0ae800300020044556833b00de4cfc84083570fa21f0c0a640118022000400180b3002618f400a819517a1005600780028027099400086eb295a084c3d987ad0f9a40c48ab85ed176a173485983732d29) (q (ReplayFast.packedGroup 4 0x260218003000e0024109800f001607a409e400b800210ec0618b09003e2e2a004c04300022a6c475925f0d56548c95595a3219e002c098812d0532223c01d80090932172c3c34019803230e200dc01914a5005e00c8b96802b00645a04013803231a2008c01915ad003600c8c70800b0004002400780da00640598001000e0044109800d03b215e417087b30f9a00cc06393e704362c6a008c06d00022ab2006c033001a00440f4806d003207642b28001008a28aa008c00100210036000800d0026055c008c06d17a10036000800d0021004e000801180da2fba006c01903b2062400c83a9000e0764063800100da03345568bd1042601e449f803b0441001e000806d17e90006008800d0002018c01980b300320764012803b17f215740f2819517da2f3c070818902ae004a000c063000207a400b4001802e010c00a800d0022001c3548001003a0064059803b172a2e942be86ef111e204c0ca8b89006604da003c011000e009464640078032004408580a3003202cc008810b00ea005c021815d002a0034012803b176238ac098812d032a001c11686ad093212f442788110b9e17443dc83fa800f00cc0034017803200540068011004a018c00d8023002e042c64684fb005a00aa00bc01904ca1aa40008027002e027417c80a4804f) (ReplayFast.packedGroup 3 0xcc031806d000e00040018013004a0034002801b008600440078016800b001c0008003004a00340098011042601f40b68015000a466c31e801f0031001601d80010abe0e3400c4003804a00040018005018e002453982cd0856035c507813d14ca00ec0618189012a291a004c005018e00040cd812f001200ec17184c50f661ed436c87cd1032130434092050be10026097819b1c550016001800114d6066c097802100022bbc64b800704f22d62001c0010006325c07280c7295a084c3d9842b0f9a2d8401e801f18a5000e02180070002000c0048aef000a548cad18249219d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39661 : (runProg 6 (evenMask 217) (s39661,get4 s39661 0) p39661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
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
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h96 h99 h107 h116 h117 h118 h120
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
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R Z7767 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z4771 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1905 117),Z5653,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2629,(R Z6849 u99 99),Z2629,Z2629⟩⟩,⟨⟨Z163,Z3875,Z163,Z163⟩,⟨Z1107,(R Z5065 u84 84),Z1107,Z1107⟩,⟨(R u120 Z2062 120),Z5827,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2945 57),(R (R Z6994 u28 28) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4208,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,Z5212,Z1375,Z1375⟩,⟨Z2258,Z6366,Z2258,Z2258⟩,⟨(R Z3258 u125 125),Z7223,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u80 Z584 80),Z4523,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1723,Z5453,Z1723,Z1723⟩,⟨Z2411,Z6737,Z2411,Z2411⟩,⟨Z3500,Z7583,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3735,(R Z7824 u99 99),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4827 u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1943,Z5686,Z1943,Z1943⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6878,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3978 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5115 u84 84) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z5962,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R Z7046 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4330,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5247,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u107 Z2278 107),(R Z6454 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3325,Z7283,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4586,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1755,Z5486,Z1755,Z1755⟩,⟨Z2455,Z6760,Z2455,Z2455⟩,⟨Z3531,(R Z7614 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),Z4851,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1974 u118 118),Z5726,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u62 Z2792 62),Z6898,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4027,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R Z5137 u84 84),Z1182,Z1182⟩,⟨(R Z2160 u58 58),(R Z6062 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7123,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z493,(R Z4431 u96 96),Z493,Z493⟩,⟨(R u29 Z1566 29),Z5272,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2320 u61 61),(R Z6558 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3373,(R Z7494 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z705,Z4654,Z705,Z705⟩,⟨Z1818,(R Z5592 u96 96),Z1818,Z1818⟩,⟨(R u80 Z2499 80),(R Z6799 u99 99),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3589,(R Z7693 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z87,Z3837,Z87,Z87⟩,⟨(R u117 Z1062 117),Z4882,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2013 71),Z5768,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2862 117),Z6948,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4162 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5167 u84 84),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2221 107),Z6182,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3203 126),(R Z7155 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z550,(R Z4467 u96 96),Z550,Z550⟩,⟨(R u1 Z1666 1),Z5306,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2360 62),Z6658,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,(R Z7526 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),Z4704,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1857,(R Z5616 u96 96),Z1857,Z1857⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6829 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,(R Z7742 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R Z7777 u99 99),(R u1 Z7 1)⟩,⟨Z864,Z4776,Z864,Z864⟩,⟨Z1919,Z5661,Z1919,Z1919⟩,⟨(R Z2635 u52 52),(R Z6856 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z189,Z3879,Z189,Z189⟩,⟨Z1116,(R Z5071 u84 84),Z1116,Z1116⟩,⟨(R u120 Z2070 120),Z5838,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2952 121),(R Z7002 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4227,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,Z5217,Z1384,Z1384⟩,⟨Z2262,Z6382,Z2262,Z2262⟩,⟨(R u126 Z3291 126),Z7244,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 Z589 80),Z4547,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1734,Z5458,Z1734,Z1734⟩,⟨Z2430,Z6742,Z2430,Z2430⟩,⟨Z3506,(R (R Z7590 u28 28) u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4832 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1949,Z5696,Z1949,Z1949⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6885,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z270,Z3990,Z270,Z270⟩,⟨(R u7 Z1149 7),(R (R Z5120 u84 84) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5990 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),(R Z7088 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,Z4344,Z436,Z436⟩,⟨(R u29 Z1461 29),Z5252,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2283,Z6502,Z2283,Z2283⟩,⟨Z3331,Z7337,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z683 78),Z4626,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1759,Z5492,Z1759,Z1759⟩,⟨(R (R Z2478 u16 16) u64 64),Z6768,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3547,(R Z7633 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,Z4857,Z971,Z971⟩,⟨(R u7 Z1981 7),Z5736,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2843,Z6906,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z317 7),Z4046,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1194,(R Z5142 u84 84),Z1194,Z1194⟩,⟨Z2166,Z6082,Z2166,Z2166⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7131 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4443 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5286,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2334,Z6582,Z2334,Z2334⟩,⟨Z3382,(R Z7502 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),Z4667,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1823,(R Z5598 u96 96),Z1823,Z1823⟩,⟨(R u57 Z2509 57),Z6803,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,Z7708,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z4888,Z1079,Z1079⟩,⟨Z2030,Z5774,Z2030,Z2030⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6961 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z334,(R Z4168 u84 84),Z334,Z334⟩,⟨Z1341,(R Z5173 u84 84),Z1341,Z1341⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6206 u99 99),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7164,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4475,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u1 Z1675 1),(R Z5433 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2380 126),Z6706,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R Z7532 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4731,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u116 Z1861 116),(R Z5630 u96 96),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2579,Z6833,Z2579,Z2579⟩,⟨Z3647,(R Z7747 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R Z7799 u99 99),(R u1 Z14 1)⟩,⟨(R u26 Z878 26),Z4782,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1928,Z5666,Z1928,Z1928⟩,⟨(R u116 Z2648 116),Z6862,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z194,Z3883,Z194,Z194⟩,⟨(R Z1127 u118 118),(R Z5091 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2075 120),Z5846,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2957 121),(R Z7016 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4246,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1389,(R Z5236 u96 96),Z1389,Z1389⟩,⟨(R u107 Z2270 107),(R Z6410 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3302 126),(R Z7252 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z599,Z4566,Z599,Z599⟩,⟨Z1740,Z5465,Z1740,Z1740⟩,⟨Z2437,Z6747,Z2437,Z2437⟩,⟨Z3517,(R Z7594 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z4839,Z935,Z935⟩,⟨Z1954,Z5707,Z1954,Z1954⟩,⟨(R u117 Z2764 117),Z6890,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z289,Z4004,Z289,Z289⟩,⟨(R u71 Z1165 71),(R (R Z5126 u84 84) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6006,Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z7098,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u26 Z460 26),Z4362,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5258,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2287,Z6518,Z2287,Z2287⟩,⟨Z3341,(R Z7357 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4631,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1763,Z5498,Z1763,Z1763⟩,⟨Z2482,Z6775,Z2482,Z2482⟩,⟨Z3566,(R Z7647 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4862,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z5745,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6920,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4138 u84 84) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u56 56),(R Z5149 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2180,Z6114,Z2180,Z2180⟩,⟨(R u116 Z3114 116),(R Z7138 u99 99),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z522,(R Z4447 u96 96),Z522,Z522⟩,⟨(R Z1604 u96 96),Z5292,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2344 u125 125),Z6614,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,Z7513,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4686,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1831,(R Z5603 u96 96),Z1831,Z1831⟩,⟨(R u57 Z2522 57),Z6810,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3615,Z7723,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,Z4896,Z1088,Z1088⟩,⟨Z2048,Z5782,Z2048,Z2048⟩,⟨(R u120 Z2913 120),Z6976,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4182 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5181 u84 84),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6230,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7203,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z576,Z4490,Z576,Z576⟩,⟨(R u65 Z1695 65),(R Z5438 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2388 126),Z6719,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,(R Z7547 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),(R Z4757 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1866 u99 99),(R Z5636 u96 96),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R Z2585 u58 58),(R Z6840 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3654,(R (R Z7751 u28 28) u99 99),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z7809,(R u1 Z18 1)⟩,⟨Z887,Z4806,Z887,Z887⟩,⟨Z1936,Z5680,Z1936,Z1936⟩,⟨(R u116 Z2695 116),(R Z6866 u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5096 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5862,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7039,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4252,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R Z5241 u96 96),Z1393,Z1393⟩,⟨(R u107 Z2274 107),Z6426,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3319,(R Z7265 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z626 78),Z4571,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1750,Z5471,Z1750,Z1750⟩,⟨(R u107 Z2444 107),(R Z6754 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3524,(R Z7605 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z943,Z4844,Z943,Z943⟩,⟨Z1963,Z5712,Z1963,Z1963⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6894 u99 99),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z296,Z4018,Z296,Z296⟩,⟨(R u71 Z1172 71),(R Z5131 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,Z6026,Z2145,Z2145⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7110,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4422 u96 96),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u29 Z1557 29),Z5267,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2308,(R (R Z6542 u28 28) u99 99),Z2308,Z2308⟩,⟨Z3355,(R Z7379 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4644,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1788,(R Z5587 u96 96),Z1788,Z1788⟩,⟨(R u80 Z2490 80),Z6795,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3572,(R Z7688 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z4876,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5762,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2856 120),(R Z6925 u99 99),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4146 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5155 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2187,Z6134,Z2187,Z2187⟩,⟨(R u62 Z3191 62),Z7151,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4462 u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5298,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2348,(R Z6638 u99 99),Z2348,Z2348⟩,⟨Z3415,Z7518,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),Z4691,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1842 u52 52),(R Z5610 u96 96),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2542 121),Z6815,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7736 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z156,Z3866,Z156,Z156⟩,⟨(R Z1102 u30 30),(R (R Z5060 u84 84) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2055 u56 56),Z5821,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 Z2924 120),Z6987,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4203 u96 96),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1369,(R Z5192 u84 84),Z1369,Z1369⟩,⟨Z2254,Z6350,Z2254,Z2254⟩,⟨Z3254,Z7216,Z3254,Z3254⟩⟩,⟨⟨Z580,Z4508,Z580,Z580⟩,⟨Z1712,Z5444,Z1712,Z1712⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6727,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3489,(R Z7568 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R Z4762 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1897 u53 53),(R Z5642 u96 96),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2611 u118 118),(R Z6844 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3663,(R Z7760 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R Z7769 u99 99),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z4772,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1909 117),Z5655,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2630,Z6851,Z2630,Z2630⟩⟩,⟨⟨Z164,Z3876,Z164,Z164⟩,⟨Z1108,(R Z5066 u84 84),Z1108,Z1108⟩,⟨(R u120 Z2064 120),Z5830,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6996 u28 28),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4215,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1376,Z5214,Z1376,Z1376⟩,⟨Z2259,Z6370,Z2259,Z2259⟩,⟨(R Z3259 u125 125),Z7227,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u80 Z585 80),Z4526,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1724,Z5454,Z1724,Z1724⟩,⟨(R Z2423 u43 43),(R Z6738 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3501,Z7584,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3737,(R Z7827 u99 99),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R Z4828 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1945,Z5687,Z1945,Z1945⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6880,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z247,(R Z3980 u84 84),Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R Z5116 u84 84) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z5974,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z7048,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4332,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5248,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2279,Z6478,Z2279,Z2279⟩,⟨Z3326,Z7287,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4587,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1756,Z5487,Z1756,Z1756⟩,⟨Z2459,Z6761,Z2459,Z2459⟩,⟨Z3534,(R Z7615 u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),Z4852,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1975 u118 118),Z5727,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2795 u53 53) u56 56),Z6900,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4030,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1184,(R Z5138 u84 84),Z1184,Z1184⟩,⟨(R Z2161 u58 58),Z6070,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3071,(R Z7128 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z496,(R Z4432 u96 96),Z496,Z496⟩,⟨(R u29 Z1569 29),Z5275,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2323,(R Z6566 u28 28),Z2323,Z2323⟩,⟨Z3375,Z7496,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4655,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,(R Z5593 u96 96),Z1819,Z1819⟩,⟨(R u80 Z2500 80),Z6800,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3591,(R Z7696 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3839,Z88,Z88⟩,⟨(R Z1070 u93 93),Z4883,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2018 71),Z5769,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2863 117),(R Z6949 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4165 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5170 u84 84),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2222 107),Z6190,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3205 126),(R Z7157 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z555,Z4469,Z555,Z555⟩,⟨(R u1 Z1668 1),Z5312,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2362 62),Z6670,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,(R Z7527 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4706,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u116 Z1858 116),(R Z5625 u96 96),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2560,Z6830,Z2560,Z2560⟩,⟨Z3642,(R Z7743 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R Z7778 u99 99),(R u1 Z10 1)⟩,⟨(R u26 Z866 26),Z4777,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1924,Z5662,Z1924,Z1924⟩,⟨(R Z2637 u52 52),Z6858,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z190 u84 84),Z3880,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1124 u118 118),(R Z5072 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 Z2072 120),Z5841,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2953 121),Z7003,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,Z4232,Z387,Z387⟩,⟨Z1385,Z5220,Z1385,Z1385⟩,⟨(R Z2264 u43 43),Z6386,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7248 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u80 Z590 80),Z4548,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1735,Z5459,Z1735,Z1735⟩,⟨(R u107 Z2432 107),Z6743,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3509,(R Z7591 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z4833 u96 96),Z917,Z917⟩,⟨Z1950,Z5697,Z1950,Z1950⟩,⟨(R u117 Z2757 117),Z6887,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z272 u14 14),(R Z3998 u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u71 Z1158 71),(R (R Z5121 u84 84) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5994,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),Z7090,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z440,Z4346,Z440,Z440⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5253,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2284,(R Z6506 u99 99),Z2284,Z2284⟩,⟨Z3333,(R Z7353 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z684 78),Z4627,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1760,Z5493,Z1760,Z1760⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6769 u28 28),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3550,Z7639,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,Z4858,Z973,Z973⟩,⟨(R u7 Z1984 7),Z5737,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6910 u99 99),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4130 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1196,(R Z5143 u84 84),Z1196,Z1196⟩,⟨Z2171,Z6086,Z2171,Z2171⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7132 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4444 u96 96),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1601 u93 93) u96 96),Z5287,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2336,Z6586,Z2336,Z2336⟩,⟨Z3384,Z7503,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),Z4670,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,(R Z5600 u96 96),Z1825,Z1825⟩,⟨(R u57 Z2515 57),Z6807,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,(R Z7713 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z4889,Z1082,Z1082⟩,⟨Z2035,Z5777,Z2035,Z2035⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6964 u99 99),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4169 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R Z5176 u84 84),Z1358,Z1358⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6210,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3211,Z7166,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z573 80),Z4482,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1680,(R Z5435 u96 96),Z1680,Z1680⟩,⟨(R u126 Z2382 126),Z6713,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3433,Z7535,Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4751 u84 84),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1862,(R Z5631 u96 96),Z1862,Z1862⟩,⟨(R (R Z2581 u52 52) u58 58),Z6835,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3649,(R (R Z7748 u28 28) u99 99),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R Z7800 u99 99),(R u1 Z15 1)⟩,⟨(R u26 Z879 26),Z4783,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1931,Z5667,Z1931,Z1931⟩,⟨(R Z2665 u99 99),(R Z6863 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3885,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u118 118),(R Z5092 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2076 120),Z5852,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2961 121),(R Z7017 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4247,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R Z5237 u96 96),Z1390,Z1390⟩,⟨(R u107 Z2271 107),Z6414,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7253 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u29 Z615 29),Z4567,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1743,Z5466,Z1743,Z1743⟩,⟨(R u107 Z2438 107),Z6750,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3519,(R Z7596 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,Z4841,Z938,Z938⟩,⟨Z1955,Z5709,Z1955,Z1955⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6891 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z290 78),Z4006,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1167 71),(R Z5127 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2140,Z6010,Z2140,Z2140⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7099,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4364,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5260,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2294,Z6522,Z2294,Z2294⟩,⟨Z3351,(R Z7358 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4632,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1764,Z5501,Z1764,Z1764⟩,⟨Z2485,Z6776,Z2485,Z2485⟩,⟨Z3568,(R Z7648 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4863,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z5746,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6922 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4139 u84 84) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),(R Z5150 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2183,Z6118,Z2183,Z2183⟩,⟨(R u116 Z3115 116),(R Z7145 u99 99),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4448 u96 96),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1605 u93 93),Z5293,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2345 u125 125),Z6618,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,(R Z7515 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4687,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1833,(R Z5606 u96 96),Z1833,Z1833⟩,⟨(R u121 Z2535 121),(R Z6811 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z7733 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨Z1089,Z4897,Z1089,Z1089⟩,⟨Z2052,Z5788,Z2052,Z2052⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6978,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4183 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5182 u84 84),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6254 u28 28),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7204,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z577 80),Z4494,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u65 Z1703 65),(R Z5441 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6720,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3443,(R Z7548 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),(R Z4758 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z5637 u96 96),Z1871,Z1871⟩,⟨(R (R Z2586 u52 52) u58 58),(R (R Z6841 u28 28) u99 99),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3656,(R (R Z7753 u28 28) u99 99),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,Z7812,(R u65 Z19 65)⟩,⟨Z897,Z4807,Z897,Z897⟩,⟨Z1937,Z5681,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6870,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3915,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5097 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),Z5868,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7040,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4318 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1430,(R Z5242 u96 96),Z1430,Z1430⟩,⟨(R u107 Z2275 107),Z6430,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3321,Z7268,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z629 78),Z4572,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1751,Z5472,Z1751,Z1751⟩,⟨(R u107 Z2446 107),Z6756,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3525,Z7607,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,Z4847,Z954,Z954⟩,⟨Z1965,Z5715,Z1965,Z1965⟩,⟨(R (R u117 Z2771 117) u125 125),Z6895,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4022,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R Z5132 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨(R u121 Z3057 121),(R Z7118 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4427 u96 96),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1560,Z5269,Z1560,Z1560⟩,⟨Z2310,(R Z6546 u28 28),Z2310,Z2310⟩,⟨Z3357,Z7490,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z695 78),Z4647,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1789 u43 43),(R Z5588 u96 96),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u80 Z2493 80),(R Z6796 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3574,(R Z7689 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1046 u53 53),Z4877,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),Z5763,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2858 120),Z6926,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4150 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R Z5156 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2188,Z6138,Z2188,Z2188⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z7152 u99 99),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z540,(R Z4463 u96 96),Z540,Z540⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5301,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2351 62),(R Z6642 u99 99),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3417,(R Z7522 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z746 71),Z4692,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1844 u52 52),(R Z5611 u96 96),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6818,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3627,(R Z7737 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨Z159,Z3868,Z159,Z159⟩,⟨Z1103,(R Z5061 u84 84),Z1103,Z1103⟩,⟨(R Z2056 u56 56),Z5822,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6988,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4205,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,(R Z5209 u96 96),Z1370,Z1370⟩,⟨Z2255,Z6354,Z2255,Z2255⟩,⟨Z3255,(R Z7217 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z581,Z4510,Z581,Z581⟩,⟨Z1714,Z5447,Z1714,Z1714⟩,⟨Z2401,Z6731,Z2401,Z2401⟩,⟨Z3491,Z7574,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),(R Z4763 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,(R Z5645 u96 96),Z1899,Z1899⟩,⟨Z2613,(R Z6845 u28 28),Z2613,Z2613⟩,⟨Z3665,(R Z7762 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z7771,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4773,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1911 117),Z5656,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2632,Z6852,Z2632,Z2632⟩⟩,⟨⟨Z166,Z3877,Z166,Z166⟩,⟨Z1113,(R Z5067 u84 84),Z1113,Z1113⟩,⟨Z2067,Z5831,Z2067,Z2067⟩,⟨(R u121 Z2949 121),(R Z6997 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4216,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1378,Z5215,Z1378,Z1378⟩,⟨Z2260,(R Z6374 u99 99),Z2260,Z2260⟩,⟨(R Z3260 u125 125),(R Z7238 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z587,Z4535,Z587,Z587⟩,⟨Z1726,Z5456,Z1726,Z1726⟩,⟨(R Z2427 u43 43),Z6740,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3503,(R Z7588 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,Z7845,(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4830 u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1946,Z5691,Z1946,Z1946⟩,⟨(R u116 Z2706 116),Z6882,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R Z268 u14 14),Z3982,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1146 7),(R (R Z5117 u84 84) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z5978,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),(R Z7061 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4342,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5250,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2280,(R Z6494 u28 28),Z2280,Z2280⟩,⟨Z3327,Z7289,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4622,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1757,Z5488,Z1757,Z1757⟩,⟨(R Z2475 u64 64),Z6765,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3545,Z7623,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z968 u84 84),Z4853,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1976 u118 118),Z5730,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2825,Z6903,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),Z4031,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1187,(R Z5140 u84 84),Z1187,Z1187⟩,⟨(R Z2162 u58 58),(R Z6074 u99 99),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7129 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z499,(R Z4440 u96 96),Z499,Z499⟩,⟨Z1597,Z5276,Z1597,Z1597⟩,⟨Z2326,Z6570,Z2326,Z2326⟩,⟨Z3378,Z7497,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),Z4656,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,(R Z5596 u96 96),Z1820,Z1820⟩,⟨Z2501,Z6801,Z2501,Z2501⟩,⟨Z3593,Z7701,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z4884,Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2864 117),(R Z6952 u99 99),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4166 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5171 u84 84),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u107 Z2228 107),(R Z6194 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3206 126),Z7158,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z561,Z4472,Z561,Z561⟩,⟨(R u1 Z1672 1),(R Z5431 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2365 62),Z6674,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,(R Z7528 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4707,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1859,(R Z5626 u96 96),Z1859,Z1859⟩,⟨Z2566,Z6831,Z2566,Z2566⟩,⟨Z3644,(R Z7744 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,Z7787,(R u1 Z12 1)⟩,⟨(R u26 Z875 26),Z4778,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1925,Z5664,Z1925,Z1925⟩,⟨(R u116 Z2643 116),Z6859,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R Z191 u84 84),Z3881,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1125 u118 118),(R (R Z5089 u84 84) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 Z2073 120),Z5842,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2955 121),(R Z7009 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4235,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,Z5221,Z1386,Z1386⟩,⟨(R Z2266 u43 43),Z6390,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3293 126),(R Z7249 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u80 Z591 80),Z4562,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1736,Z5462,Z1736,Z1736⟩,⟨(R u107 Z2433 107),Z6744,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3512,(R Z7592 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z4836 u96 96),Z926,Z926⟩,⟨Z1951,Z5700,Z1951,Z1951⟩,⟨(R u117 Z2758 117),Z6888,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u78 Z287 78),(R Z3999 u96 96),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1161 71),(R (R Z5122 u84 84) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z5998,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z7091,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 Z450 26),Z4347,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5256,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2285,Z6510,Z2285,Z2285⟩,⟨Z3337,(R (R Z7355 u28 28) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z686 78),Z4628,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1761,Z5494,Z1761,Z1761⟩,⟨(R (R Z2480 u16 16) u64 64),Z6771,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3563,(R Z7643 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,Z4860,Z976,Z976⟩,⟨(R u7 Z1986 7),Z5741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6913,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4131 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1199,(R Z5146 u84 84),Z1199,Z1199⟩,⟨Z2173,Z6102,Z2173,Z2173⟩,⟨(R u116 Z3105 116),(R Z7133 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4445 u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1602 u93 93) u96 96),Z5290,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2339,(R Z6602 u99 99),Z2339,Z2339⟩,⟨Z3385,Z7508,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),Z4674,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,(R Z5601 u96 96),Z1827,Z1827⟩,⟨(R u57 Z2516 57),(R Z6808 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3613,(R Z7714 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1083,Z4892,Z1083,Z1083⟩,⟨Z2041,Z5778,Z2041,Z2041⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6965,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4170 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1359,(R Z5177 u84 84),Z1359,Z1359⟩,⟨(R u107 Z2238 107),Z6214,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3231,Z7167,Z3231,Z3231⟩⟩,⟨⟨Z574,Z4486,Z574,Z574⟩,⟨(R u65 Z1692 65),(R Z5436 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6717,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3434,(R Z7539 u99 99),Z3434,Z3434⟩⟩,⟨⟨(R (R u80 Z809 80) u96 96),(R (R Z4755 u84 84) u96 96),(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨(R u116 Z1863 116),(R Z5632 u96 96),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6838,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3651,(R (R Z7749 u28 28) u99 99),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,Z7804,(R u1 Z16 1)⟩,⟨(R u26 Z882 26),Z4801,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1934,Z5670,Z1934,Z1934⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6864 u99 99),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3886,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5094 u84 84),Z1129,Z1129⟩,⟨Z2078,Z5855,Z2078,Z2078⟩,⟨(R u121 Z2962 121),(R Z7018 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4248,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1391,(R Z5239 u96 96),Z1391,Z1391⟩,⟨(R u107 Z2272 107),Z6418,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3317,(R Z7256 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u29 Z618 29),Z4568,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1746,Z5467,Z1746,Z1746⟩,⟨(R u107 Z2439 107),Z6751,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3521,Z7597,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,Z4842,Z940,Z940⟩,⟨Z1957,Z5710,Z1957,Z1957⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6892,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z291 78),Z4010,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1169 71),(R Z5128 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2141,Z6014,Z2141,Z2141⟩,⟨(R u121 Z3048 121),(R Z7100 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4366,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1553,Z5261,Z1553,Z1553⟩,⟨Z2295,(R Z6534 u28 28),Z2295,Z2295⟩,⟨Z3352,(R Z7370 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4642,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1771,Z5502,Z1771,Z1771⟩,⟨(R u80 Z2487 80),Z6793,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3569,Z7656,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z4866,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z5752,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6923,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4142 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),(R Z5151 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2185,Z6122,Z2185,Z2185⟩,⟨(R u116 Z3117 116),Z7146,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4450 u96 96),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5296,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2346 u125 125),Z6626,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3412,Z7516,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4688,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1836,(R Z5607 u96 96),Z1836,Z1836⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6813,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3618,(R (R Z7734 u28 28) u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z153,Z3863,Z153,Z153⟩,⟨(R Z1098 u30 30),Z4903,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2053 u56 56),Z5817,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6982 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4184 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5185 u84 84),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2242,Z6262,Z2242,Z2242⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7208 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z578 80),Z4495,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u65 Z1704 65),(R Z5442 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2391 126),(R Z6721 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z7557,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R Z4760 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z5638 u96 96),Z1893,Z1893⟩,⟨(R u116 Z2589 116),(R Z6842 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3658,(R Z7754 u28 28),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,Z7814,(R u65 Z20 65)⟩,⟨Z909,Z4811,Z909,Z909⟩,⟨Z1939,Z5682,Z1939,Z1939⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6874,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3931,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5100 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),Z5954,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4322,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5245 u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2276 107),Z6434,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3322,(R Z7273 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z632 78),Z4582,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1752,Z5481,Z1752,Z1752⟩,⟨Z2451,(R Z6757 u99 99),Z2451,Z2451⟩,⟨Z3527,Z7608,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,Z4848,Z961,Z961⟩,⟨Z1968,Z5716,Z1968,Z1968⟩,⟨(R u62 Z2789 62),Z6896,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z303 7),Z4024,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1175 71),(R Z5133 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2157 u58 58),Z6046,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7120,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4428 u96 96),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1562,Z5270,Z1562,Z1562⟩,⟨(R Z2316 u61 61),(R Z6550 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3359,(R Z7491 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z696 78),Z4650,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1790 u43 43),(R Z5590 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u80 Z2495 80),Z6797,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3575,(R (R Z7690 u28 28) u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),Z4878,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2007 71),Z5766,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2859 120),Z6929,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4151 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R Z5165 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2216 107),(R Z6142 u99 99),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3200 126),(R Z7153 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z546,(R Z4464 u96 96),Z546,Z546⟩,⟨Z1659,Z5302,Z1659,Z1659⟩,⟨(R u62 Z2354 62),(R Z6650 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3420,(R Z7523 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z748 71),Z4702,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1855,(R Z5612 u96 96),Z1855,Z1855⟩,⟨(R u121 Z2548 121),(R Z6819 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,(R Z7738 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z161,Z3873,Z161,Z161⟩,⟨Z1104,(R Z5062 u84 84),Z1104,Z1104⟩,⟨(R u120 Z2059 120),Z5823,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2939 57),(R Z6992 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4206,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,Z5210,Z1372,Z1372⟩,⟨Z2256,Z6358,Z2256,Z2256⟩,⟨Z3256,Z7218,Z3256,Z3256⟩⟩,⟨⟨Z582,Z4511,Z582,Z582⟩,⟨Z1715,Z5448,Z1715,Z1715⟩,⟨Z2404,Z6734,Z2404,Z2404⟩,⟨Z3495,(R Z7578 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z847 65),(R Z4766 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1900 117),(R Z5646 u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2625,(R Z6847 u28 28),Z2625,Z2625⟩,⟨Z3668,(R Z7763 u28 28),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z7772,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4774,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1914 117),Z5657,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2633,Z6853,Z2633,Z2633⟩⟩,⟨⟨(R Z188 u84 84),Z3878,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1114,(R Z5068 u84 84),Z1114,Z1114⟩,⟨(R u120 Z2068 120),Z5837,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2951 121),(R Z7000 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4224,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1379,Z5216,Z1379,Z1379⟩,⟨Z2261,Z6378,Z2261,Z2261⟩,⟨(R Z3261 u125 125),(R Z7241 u99 99),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z588,Z4546,Z588,Z588⟩,⟨Z1729,Z5457,Z1729,Z1729⟩,⟨(R u107 Z2428 107),(R Z6741 u99 99),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3505,(R Z7589 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R Z4831 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1948,Z5692,Z1948,Z1948⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6884,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R Z269 u14 14),Z3983,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1148 7),(R (R Z5119 u84 84) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5986,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),(R Z7085 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4343,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5251,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2281,Z6498,Z2281,Z2281⟩,⟨Z3328,(R Z7322 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4623,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1758,Z5489,Z1758,Z1758⟩,⟨(R (R Z2477 u16 16) u64 64),Z6766,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3546,Z7629,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,Z4854,Z969,Z969⟩,⟨Z1977,Z5732,Z1977,Z1977⟩,⟨Z2842,Z6905,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z315 7),Z4042,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R Z5141 u84 84),Z1193,Z1193⟩,⟨Z2164,Z6078,Z2164,Z2164⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7130 u28 28) u99 99),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z514,(R Z4442 u96 96),Z514,Z514⟩,⟨Z1598,Z5285,Z1598,Z1598⟩,⟨Z2332,(R Z6574 u99 99),Z2332,Z2332⟩,⟨Z3380,Z7501,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),Z4666,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,(R Z5597 u96 96),Z1822,Z1822⟩,⟨Z2507,Z6802,Z2507,Z2507⟩,⟨Z3594,(R Z7705 u99 99),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3841,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z4887,Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z5773,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2865 117),Z6955,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4167 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5172 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2234 107),Z6202,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3209 126),Z7163,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4474,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u1 Z1674 1),(R Z5432 u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2377 126),Z6678,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,(R Z7530 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4730,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u116 Z1860 116),(R Z5627 u96 96),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2567,(R Z6832 u99 99),Z2567,Z2567⟩,⟨Z3645,(R Z7745 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R Z7798 u99 99),(R u1 Z13 1)⟩,⟨Z877,Z4779,Z877,Z877⟩,⟨Z1927,Z5665,Z1927,Z1927⟩,⟨(R u116 Z2646 116),Z6860,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z192 u84 84),Z3882,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1126 u118 118),(R Z5090 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2074,Z5845,Z2074,Z2074⟩,⟨(R u121 Z2956 121),Z7012,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4245,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R Z5235 u96 96),Z1388,Z1388⟩,⟨(R u107 Z2269 107),Z6406,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7250 u28 28) u99 99),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z596,Z4564,Z596,Z596⟩,⟨Z1739,Z5463,Z1739,Z1739⟩,⟨Z2435,Z6745,Z2435,Z2435⟩,⟨Z3515,(R Z7593 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,Z4838,Z932,Z932⟩,⟨Z1952,Z5701,Z1952,Z1952⟩,⟨(R u117 Z2761 117),Z6889,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u78 Z288 78),Z4002,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1163 71),(R (R Z5125 u84 84) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R Z6002 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),(R Z7097 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4350,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5257,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2286,Z6514,Z2286,Z2286⟩,⟨Z3339,(R Z7356 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z687 78),Z4630,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1762,Z5497,Z1762,Z1762⟩,⟨Z2481,(R Z6772 u99 99),Z2481,Z2481⟩,⟨Z3564,(R (R Z7645 u28 28) u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,Z4861,Z982,Z982⟩,⟨(R u7 Z1987 7),Z5742,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2850 u56 56),Z6919,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4132 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R Z5147 u84 84),Z1203,Z1203⟩,⟨Z2177,Z6106,Z2177,Z2177⟩,⟨(R u116 Z3106 116),(R Z7136 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4446 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1603 u93 93) u96 96),Z5291,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R Z2342 u125 125),Z6610,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,(R Z7512 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4675,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1829,(R Z5602 u96 96),Z1829,Z1829⟩,⟨(R u57 Z2521 57),Z6809,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3614,(R Z7715 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1086,Z4893,Z1086,Z1086⟩,⟨Z2043,Z5781,Z2043,Z2043⟩,⟨(R u120 Z2912 120),(R Z6972 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4171 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5178 u84 84),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6218,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7202,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z575,Z4487,Z575,Z575⟩,⟨(R u65 Z1694 65),(R Z5437 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2386 126),Z6718,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,Z7542,Z3437,Z3437⟩⟩,⟨⟨Z811,(R Z4756 u84 84),Z811,Z811⟩,⟨(R u116 Z1864 116),(R Z5633 u96 96),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6839 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3653,(R (R Z7750 u28 28) u99 99),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,Z7808,(R u1 Z17 1)⟩,⟨(R u26 Z884 26),Z4805,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1935,Z5671,Z1935,Z1935⟩,⟨(R u116 Z2694 116),(R Z6865 u99 99),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3895,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5095 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z7026,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4251,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,(R Z5240 u96 96),Z1392,Z1392⟩,⟨(R u107 Z2273 107),(R Z6422 u99 99),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3318,(R Z7258 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R Z621 u14 14),Z4570,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1749,Z5468,Z1749,Z1749⟩,⟨(R u107 Z2440 107),Z6753,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3522,Z7601,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,Z4843,Z942,Z942⟩,⟨Z1961,Z5711,Z1961,Z1961⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6893,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z293 78),Z4017,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1171 71),(R Z5130 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2143,Z6018,Z2143,Z2143⟩,⟨(R u121 Z3055 121),Z7102,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4367,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u29 Z1554 29),Z5266,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2299,(R Z6538 u28 28),Z2299,Z2299⟩,⟨Z3353,(R Z7378 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4643,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R Z1787 u43 43),Z5508,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u80 Z2489 80),Z6794,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3570,(R Z7669 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4867,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z5761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6924,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4144 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R Z5152 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2186,(R Z6130 u28 28),Z2186,Z2186⟩,⟨Z3120,Z7147,Z3120,Z3120⟩⟩,⟨⟨(R u107 Z535 107),(R Z4452 u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5297,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2347 u125 125),(R Z6634 u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3413,Z7517,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),Z4689,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1839 u52 52),(R Z5609 u96 96),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2541 121),Z6814,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7735 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z155,Z3864,Z155,Z155⟩,⟨(R Z1101 u30 30),(R Z5058 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2054 u56 56),Z5818,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6985 u99 99),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4187 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1368,(R Z5186 u84 84),Z1368,Z1368⟩,⟨Z2253,Z6270,Z2253,Z2253⟩,⟨Z3247,Z7211,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z579 80),Z4506,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R Z1706 u99 99),Z5443,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6724 u99 99),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3488,Z7563,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z840 65),(R Z4761 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1894 u53 53),(R Z5641 u96 96),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2602 116),(R Z6843 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3661,(R Z7759 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z7823 u99 99),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4826 u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1940,Z5685,Z1940,Z1940⟩,⟨(R u116 Z2700 116),Z6875,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3955,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5101 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5958,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7045,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4323,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5246 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2277 107),Z6438,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3323,(R Z7274 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R Z651 u93 93),Z4583,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1753,Z5482,Z1753,Z1753⟩,⟨Z2454,Z6759,Z2454,Z2454⟩,⟨Z3530,(R Z7613 u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),Z4849,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1971 u118 118),Z5725,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 Z2790 62),Z6897,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4026,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1177,(R Z5136 u84 84),Z1177,Z1177⟩,⟨(R Z2159 u58 58),Z6058,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3059 121),(R Z7121 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4430 u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1563,Z5271,Z1563,Z1563⟩,⟨(R Z2319 u61 61),(R Z6554 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3372,Z7493,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z703 78),Z4651,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1791 u43 43),(R Z5591 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u80 Z2498 80),Z6798,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3579,(R Z7692 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1056 117),Z4881,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),Z5767,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2860 120),Z6931,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4158 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5166 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2219 107),Z6178,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3202 126),(R Z7154 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z548,(R Z4466 u96 96),Z548,Z548⟩,⟨(R u1 Z1663 1),Z5305,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2356 62),Z6654,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3422,(R (R Z7524 u28 28) u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),Z4703,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 Z1856 116),(R Z5615 u96 96),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6825,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3633,(R (R Z7741 u28 28) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z162,Z3874,Z162,Z162⟩,⟨Z1105,(R Z5063 u84 84),Z1105,Z1105⟩,⟨Z2061,Z5826,Z2061,Z2061⟩,⟨(R u57 Z2940 57),(R Z6993 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4207,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1373,Z5211,Z1373,Z1373⟩,⟨Z2257,(R Z6362 u28 28),Z2257,Z2257⟩,⟨Z3257,(R Z7220 u99 99),Z3257,Z3257⟩⟩,⟨⟨(R u80 Z583 80),Z4515,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1718,Z5452,Z1718,Z1718⟩,⟨Z2409,Z6735,Z2409,Z2409⟩,⟨Z3498,(R Z7581 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),(R Z4767 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),(R Z5652 u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2626,Z6848,Z2626,Z2626⟩,⟨Z3670,(R Z7765 u28 28),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39661 ok39661)
