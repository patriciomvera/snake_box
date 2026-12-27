import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s38022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 2214846493) (lf 918844280247222312) (lf 2214846493) (lf 2214846493)) (node (lf 56630151028807) (lf 7674593206973476683784) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134604257418382426148) (lf 7969876235535350530084) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 79174032212100) (lf 3187075) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082665643) (lf 117659287601196) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 828753600296828940) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 891820490707484740) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 954865381221548043) (lf 5436088337) (lf 5436088337)) (node (lf 3288719401) (lf 136351925076026) (lf 3288719401) (lf 3288719401)) (node (lf 1745107) (lf 936849887495585812) (lf 1745107) (lf 1745107)) (lf 8121147447)) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 101166210785318) (lf 516155) (lf 516155)) (node (lf 66526426882121) (lf 999900282681540634) (lf 66526426882121) (lf 66526426882121)) (lf 3244303))) (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 1117009263874179112) (lf 15235063971) (lf 15235063971)) (node (lf 8486466154191170060422) (lf 1071957875511640072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13208400238163494748198) (lf 972878685722574886) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 80999653353768227677749252) (lf 1105931) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 7896044233139708969014) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 972878683977744396) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 7969876249829001691198) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812127763) (lf 13690830855) (lf 1812127763) (lf 1812127763)) (node (lf 1343636) (lf 126457259802696) (lf 1343636) (lf 1343636)) (node (lf 121510599237843) (lf 6493974572352735019030) (lf 121510599237843) (lf 121510599237843)) (lf 206716307161204)) (node (node (lf 1286173) (lf 8412616103305648078876) (lf 1286173) (lf 1286173)) (node (lf 175925887369248) (lf 7010429355525432049672) (lf 175925887369248) (lf 175925887369248)) (node (lf 136354006204616) (lf 7231871362397781671968) (lf 136354006204616) (lf 136354006204616)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 7822239236948668891180) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 8191327221019652587528) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 7010555475006696325162) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 117656804573224) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 8633995060882726027318) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 8781559983183671934988) (lf 6375989323) (lf 6375989323)) (node (lf 2105583) (lf 8781587036667273412678) (lf 2105583) (lf 2105583))) (node (node (lf 10537312389) (lf 15704580202) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 128656551526476) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775720983) (lf 8191102048734865047574) (lf 52232775720983) (lf 52232775720983)) (lf 1941725)) (node (node (lf 121506572230797) (lf 8412679153700431380508) (lf 121506572230797) (lf 121506572230797)) (node (lf 8338874188302428700867) (lf 7305586267904576503816) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241755165) (lf 936849888300892192) (lf 6241755165) (lf 6241755165)) (lf 3195179))) (node (node (node (lf 1105927) (lf 3539307) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 7896107278036934131756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270217) (lf 8191020978444014092300) (lf 14564270217) (lf 14564270217)) (node (lf 61030076604459) (lf 7969849220534656024624) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 11543085067) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 7896107285733515526202) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 7305631310497920057364) (lf 1712209) (lf 1712209)) (lf 974899)) (node (node (lf 963870385950048390) (lf 1053928081825529884) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11584834534455804051482) (lf 8634112170965712289876) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122609976631447) (lf 7674728322658879438870) (lf 122609976631447) (lf 122609976631447)) (lf 3514795)) (node (node (lf 4228112411) (lf 1116987273641295912) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 7674566185375712411656) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 8191327234213792120864) (lf 7181492323) (lf 7181492323)) (lf 3391803)))) (node (node (node (node (lf 548871) (lf 3260743) (lf 548871) (lf 548871)) (node (lf 270353) (lf 1026930672914726952) (lf 270353) (lf 270353)) (node (lf 98531217785703672605851654) (lf 828759097586614280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789637) (lf 8191327236412815376420) (lf 15369789637) (lf 15369789637))) (node (node (lf 109960827576454) (lf 3416479) (lf 109960827576454) (lf 109960827576454)) (node (lf 129205167038635) (lf 126455380754476) (lf 129205167038635) (lf 129205167038635)) (node (lf 42336231399437) (lf 828755799320117260) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 1071964475802632260) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 1026922976333217803) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 112163608428616) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 7674701299961603538964) (lf 14430134467) (lf 14430134467)) (lf 7986798679)) (node (node (lf 10404224882845061103626) (lf 7527109337371195686940) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911309471) (lf 5903588682303826657288) (lf 105015911309471) (lf 105015911309471)) (node (lf 5973385289) (lf 7969930273233320935450) (lf 5973385289) (lf 5973385289)) (lf 3277077))) (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 1017906985415508131) (lf 1117010363385823272) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 44535120453701) (lf 7969849198544423469064) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007335) (lf 7305766428382346068006) (lf 15504007335) (lf 15504007335))) (node (node (lf 112709673787525) (lf 837755301926486044) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 8633913996089433210934) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 7453340366678639755276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 7674755366246876266558) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 963886877550231636) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 8634103157169387765832) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 7305631311597431685142) (lf 117112149942421) (lf 117112149942421)) (lf 16712130745)) (node (node (lf 18143888187405) (lf 7822338307344378200092) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 7674512142180183867400) (lf 5033746499) (lf 5033746499)) (node (lf 14967005387) (lf 8781397864592202580000) (lf 14967005387) (lf 14967005387)) (lf 3260709))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (node (lf 30239321546787) (lf 9150404810258172526636) (lf 30239321546787) (lf 30239321546787)) (node (lf 119311039013063) (lf 5903624713299868942348) (lf 119311039013063) (lf 119311039013063)) (node (lf 16711999717) (lf 1071957877793341482) (lf 16711999717) (lf 16711999717))) (node (node (lf 385055) (lf 125351036780551) (lf 385055) (lf 385055)) (node (lf 1062946280693907596) (lf 117659958689846) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 6493929535256949604372) (lf 7449862223) (lf 7449862223)) (node (lf 17248936113) (lf 8781623067663315697738) (lf 17248936113) (lf 17248936113))) (node (node (lf 954848892909928580) (lf 16643981323) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855785096552431766) (lf 9150611993433217990732) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 52232641372183) (lf 7969786155846221561878) (lf 52232641372183) (lf 52232641372183)) (lf 210014640652350)) (node (node (lf 121506572181645) (lf 128653330300956) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530505183301) (lf 5903651732698609958920) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832804045) (lf 7231979448788838760480) (lf 14832804045) (lf 14832804045)) (lf 3391789))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 8633977040986658373676) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 6493929530858903093260) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355929156955920744490) (lf 7674737344151785357360) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1695903) (lf 1053936880133685292) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 9150485882748046737466) (lf 12819243183) (lf 12819243183)) (node (lf 1513254010252492816) (lf 7674584206371291693076) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 13651122103079349665842)) (node (node (lf 1543675913) (lf 7379472334386467536924) (lf 1543675913) (lf 1543675913)) (node (lf 12752216234) (lf 8634103164865969160278) (lf 12752216234) (lf 12752216234)) (node (lf 135804653068439) (lf 7969930271034297679894) (lf 135804653068439) (lf 135804653068439)) (lf 3211529)) (node (node (lf 6375858207) (lf 12214255656) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 6125057697579801018376) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772459235) (lf 7969741127546529169444) (lf 15772459235) (lf 15772459235)) (lf 3522875)))) (node (node (node (node (lf 286739) (lf 3457353) (lf 286739) (lf 286739)) (node (lf 10805821584) (lf 13690830888) (lf 10805821584) (lf 10805821584)) (node (lf 118210990497987) (lf 7969786148149640167432) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906676901) (lf 7305703377987562766374) (lf 15906676901) (lf 15906676901))) (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 8634103141776224976940) (lf 129205167022243) (lf 129205167022243)) (node (lf 51132458639373) (lf 7969759128750899150860) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726117) (lf 1071965575314260038) (lf 15906726117) (lf 15906726117))) (node (node (lf 14026940553) (lf 954873077803057163) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 9150503904843137646664) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 7969876226739257507860) (lf 1744981) (lf 1744981)) (lf 16712130775)) (node (node (lf 102814874558611) (lf 8412553052910864777244) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844126878) (lf 828739306377019400) (lf 105015844126878) (lf 105015844126878)) (node (lf 136903762043093) (lf 6493992592248802672672) (lf 136903762043093) (lf 136903762043093)) (lf 3326231))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 10773096719422698307588) (lf 16643981352) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120453641) (lf 8781532959386884407304) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 7674728331454972461094) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 10470121500) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 7896107283534492270646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 8781505939988143390732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943823) (lf 8781623061066245931070) (lf 16040943823) (lf 16040943823))) (node (node (lf 945840594210685075) (lf 14362402902) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11437512784544503578646) (lf 116561923440716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 6272631657866327261206) (lf 121510330671253) (lf 121510330671253)) (lf 16711884985)) (node (node (lf 85837127663781805736280084) (lf 8486421093999130017820) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624713411) (lf 5682272789415183171592) (lf 13624713411) (lf 13624713411)) (node (lf 122060556353738) (lf 828759099197227040) (lf 122060556353738) (lf 122060556353738)) (lf 3260711))) (node (node (node (lf 13221568645) (lf 3408231) (lf 13221568645) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 7896044227642150830124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 6493920523659648335884) (lf 13490512009) (lf 13490512009)) (node (lf 16711999689) (lf 855785096081817648) (lf 16711999689) (lf 16711999689))) (node (node (lf 1187979) (lf 819749699509993516) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 125356540198966) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 7674521155976508391444) (lf 16040730831) (lf 16040730831)) (lf 2105553)) (node (node (lf 5838725143) (lf 774704900767809564) (lf 5838725143) (lf 5838725143)) (node (lf 1107989974220062870) (lf 8412679184486756958292) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441748119) (lf 936849887629803542) (lf 119311441748119) (lf 119311441748119)) (lf 3187075)) (node (node (lf 990878240020267148) (lf 8634112140179386712092) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926090784102505085681668) (lf 6125039683181291503624) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054815) (lf 7305793446681575456800) (lf 6376054815) (lf 6376054815)) (lf 3244337))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 1333088032240467976) (lf 8486421102795223040044) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 129206509478091) (lf 828747003226963980) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 8781623053369664536624) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1140957193) (lf 900819990360948790) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 8412670162993851039802) (lf 16040452267) (lf 16040452267)) (node (lf 14027432137) (lf 7674593213570546450452) (lf 14027432137) (lf 14027432137)) (lf 16510632146)) (node (node (lf 5972877321) (lf 94568469331996) (lf 5972877321) (lf 5972877321)) (node (lf 104466155389082) (lf 136354743648356) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076798002144061571222) (lf 828752501724708890) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178765)) (node (node (lf 14966595743) (lf 1116992771199516712) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167502018) (lf 7231862342004387381256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007363) (lf 7305703376888051138596) (lf 15504007363) (lf 15504007363)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 14227767336) (lf 2885984291) (lf 2885984291)) (node (lf 118211393151171) (lf 891813890416492552) (lf 118211393151171) (lf 118211393151171)) (node (lf 56631493189671) (lf 882806693175001126) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1269899) (lf 3473791) (lf 1269899) (lf 1269899)) (node (lf 8633913990596238000266) (lf 9150638997438796218412) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871749) (lf 855785093665898508) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941709) (lf 999917876880851032) (lf 1941709) (lf 1941709))) (node (node (lf 7674638256168252833928) (lf 1035937874518523976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416491669) (lf 9150539933640156676168) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726248130400632852) (lf 8781541973183208931348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577650871)) (node (node (lf 10671579283) (lf 7527172387765978988572) (lf 10671579283) (lf 10671579283)) (node (lf 175926021685296) (lf 6051198663690790535176) (lf 175926021685296) (lf 175926021685296)) (node (lf 119311374647496) (lf 7969732118148251156512) (lf 119311374647496) (lf 119311374647496)) (lf 3244315))) (node (node (node (lf 872488965) (lf 3244383) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 1117021358502264872) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 7674755336560062316552) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526567) (lf 7969930279830390702118) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6346382602072256233604) (lf 102258474024971) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 9150485880549023481910) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 7969885229540465754124) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994799) (lf 8191327254005001420868) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10182981046450943836164) (lf 15436144742) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505339063) (lf 117661435084876) (lf 135802505339063) (lf 135802505339063)) (node (lf 990909030104334484) (lf 828753600967917590) (lf 990909030104334484) (lf 990909030104334484)) (lf 761917)) (node (node (lf 88521223397525) (lf 8412670146501176623132) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 6493929528659879837704) (lf 14161600707) (lf 14161600707)) (node (lf 122059885199514) (lf 855785095008075808) (lf 122059885199514) (lf 122059885199514)) (lf 3408169))) (node (node (node (lf 11074183301) (lf 3359083) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360931) (lf 8633913990591875072044) (lf 100617059360931) (lf 100617059360931)) (node (lf 13490495625) (lf 7305577262904345001996) (lf 13490495625) (lf 13490495625)) (node (lf 136354878750920) (lf 1071957878195994672) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1695889) (lf 918828887084204043) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 8634103147273783115830) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 6125039689778361270292) (lf 14966972615) (lf 14966972615)) (lf 1153052362329948336)) (node (node (lf 118209782145171) (lf 954848888546983964) (lf 118209782145171) (lf 118209782145171)) (node (lf 33539064422427) (lf 136353669906516) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804250415303) (lf 7305766419586253045782) (lf 135804250415303) (lf 135804250415303)) (lf 3252619)) (node (node (lf 2214846487) (lf 954857684640038952) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 7010483398720960593928) (lf 117111747289283) (lf 117111747289283)) (node (lf 122609909481630) (lf 7969885240535582031904) (lf 122609909481630) (lf 122609909481630)) (lf 3424567))) (node (node (node (lf 2751602697) (lf 3449251) (lf 2751602697) (lf 2751602697)) (node (lf 58827831877675) (lf 116559775957036) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198019) (lf 7969714092754625363980) (lf 13893198019) (lf 13893198019)) (node (lf 1071986469458690218) (lf 936853188446388286) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 2214731785) (lf 1035927978913873974) (lf 2214731785) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 117660227125306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 7305703368091958116372) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 5972959241) (lf 9150359765465805717532) (lf 5972959241) (lf 5972959241)) (node (lf 499741) (lf 9150639028225121796196) (lf 499741) (lf 499741)) (node (lf 1777753) (lf 8781415875692177211418) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 12819095703) (lf 1026922976333217832) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 828753600028393480) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8634112179769926238370) (lf 7231979450987862016036) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 270367) (lf 954873077803057192) (lf 270367) (lf 270367)) (node (lf 56630687899719) (lf 7969741112153366380552) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604253569890156580) (lf 7674737337554715590692) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 900799099506311300) (lf 3219847) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361732267) (lf 8486466138791496826924) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 7010510422517748121612) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742821) (lf 909834889216999492) (lf 7315742821) (lf 7315742821))) (node (node (lf 5436219409) (lf 963872580610506763) (lf 5436219409) (lf 5436219409)) (node (lf 3288703017) (lf 8634103149472806371386) (lf 3288703017) (lf 3288703017)) (node (lf 14295916739) (lf 7231979442191768993812) (lf 14295916739) (lf 14295916739)) (lf 974951)) (node (node (lf 85231410240267290920763402) (lf 8412535038512355262492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516151) (lf 855777395541000234) (lf 516151) (lf 516151)) (node (lf 5973401673) (lf 7305766421785276301338) (lf 5973401673) (lf 5973401673)) (lf 3260687))) (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 14362001448) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 7231979435594699227144) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13208400242012120989734) (lf 999900283486847014) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 81000833945388945089052676) (lf 85764591550475) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416811) (lf 102266795671606) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301325) (lf 1071957875780075532) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 8781532989073698357310) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 13691314252) (lf 3422773267) (lf 3422773267)) (node (lf 12349374612) (lf 128656283091016) (lf 12349374612) (lf 12349374612)) (node (lf 119311307530437) (lf 828750302432985110) (lf 119311307530437) (lf 119311307530437)) (lf 1693419988264583256)) (node (node (lf 18143888236565) (lf 8486403079600620503068) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 7231790284410349322248) (lf 1597507) (lf 1597507)) (node (lf 14967087307) (lf 7305658338692754096160) (lf 14967087307) (lf 14967087307)) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3375461) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 100067101294636) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125765) (lf 8781623031379431981064) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805189808295) (lf 7969786166841337839658) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 327687) (lf 385035) (lf 385035)) (node (lf 130303739076749) (lf 116560447045686) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 7969930265536739541004) (lf 7449731147) (lf 7449731147)) (node (lf 1958097) (lf 8191327255104513048646) (lf 1958097) (lf 1958097))) (node (node (lf 117108525670533) (lf 15704342539) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 136353133035596) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 6494019608349008805910) (lf 48934106488855) (lf 48934106488855)) (lf 17181802716)) (node (node (lf 88521223348365) (lf 8486466129995403804700) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 7674521149379438624776) (lf 1613893) (lf 1613893)) (node (lf 1810645) (lf 972878685319921696) (lf 1810645) (lf 1810645)) (lf 3260715))) (node (node (node (lf 73735) (lf 3162479) (lf 73735) (lf 73735)) (node (lf 1035927981531652230) (lf 109962706092076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7969930299079227113608) (lf 8781316788803793485836) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13355938164705535475786) (lf 7305793455477668479024) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433735) (lf 1026915279751708683) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 109963645616186) (lf 7449600047) (lf 7449600047)) (node (lf 12396576851988690042896) (lf 7674566191972782178324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 811091)) (node (node (lf 963870386419851398) (lf 1116978477548240924) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11584834534455803985946) (lf 125358687682646) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 118211661586583) (lf 7969876227838769135638) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 6375596059) (lf 837769590141796392) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 7969714090555602108424) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913024067) (lf 8781623044573571514400) (lf 6913024067) (lf 6913024067)) (lf 3440955)))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 88521290514576) (lf 1117002666804314152) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821732469624815622) (lf 7231916385199915925512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369789605) (lf 8781623046772594769956) (lf 15369789605) (lf 15369789605))) (node (node (lf 109960827576452) (lf 3441021) (lf 109960827576452) (lf 109960827576452)) (node (lf 102816082649251) (lf 128654404042796) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388872717) (lf 7010528436916257636364) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 936857586492899398) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 1035930177937129530) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 8412634141893413404744) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 7969849205141493235732) (lf 14430134419) (lf 14430134419)) (lf 7986798647)) (node (node (lf 87421711769747) (lf 7822257242551085383708) (lf 87421711769747) (lf 87421711769747)) (node (lf 860289795624386718) (lf 6051162634893771505672) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8120901717) (lf 8781623041275036631066) (lf 8120901717) (lf 8120901717)) (lf 3211543))) (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 15301640232) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 7305793433487435923464) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 7674701309857208188966) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 954848888546885643) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416805) (lf 9150422830154240180278) (lf 59926672416805) (lf 59926672416805)) (node (lf 8117504253868195217548) (lf 7674701295563557027852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 7969903271426765963326) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 9150611991234194735176) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237829) (lf 7674566193072293806102) (lf 121510599237829) (lf 121510599237829)) (lf 17249018073)) (node (node (lf 33537319477261) (lf 7896125283639350624284) (lf 33537319477261) (lf 33537319477261)) (node (lf 5570617411) (lf 7969660047360073564168) (lf 5570617411) (lf 5570617411)) (node (lf 14967005339) (lf 7010528447911373914144) (lf 14967005339) (lf 14967005339)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3506533) (lf 9463472261) (lf 9463472261)) (node (lf 56627600613411) (lf 7379535393577343860780) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027399367) (lf 6051198665889813790732) (lf 14027399367) (lf 14027399367)) (node (lf 15504023753) (lf 7969849217236121141290) (lf 15504023753) (lf 15504023753))) (node (node (lf 647199) (lf 126453166161960) (lf 647199) (lf 647199)) (node (lf 1062944631225090188) (lf 8412679167994082541622) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448523) (lf 828744804740546580) (lf 14027448523) (lf 14027448523)) (node (lf 1941713) (lf 8191327260602071187536) (lf 1941713) (lf 1941713))) (node (node (lf 1237015) (lf 16644137080) (lf 1237015) (lf 1237015)) (node (lf 1107989974287311014) (lf 8634112166567665778764) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511432038939215151126) (lf 855785094336987158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 210014640521278)) (node (node (lf 720662262378037388) (lf 136349911810076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042054213) (lf 7674539163777948139528) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832803997) (lf 7453340377673756033056) (lf 14832803997) (lf 14832803997)) (lf 3457325))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 9150485875051465343020) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328513094859710474) (lf 7010438364923710062604) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 13355938164155175485482) (lf 7969885249331675054128) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695919) (lf 1116987274916986924) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 112162668904506) (lf 16040468655) (lf 16040468655)) (node (lf 1513254010118275088) (lf 828753600833699860) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 2023651)) (node (node (lf 5972877333) (lf 7527046286976412385308) (lf 5972877333) (lf 5972877333)) (node (lf 12752216218) (lf 8634112172065223917654) (lf 12752216218) (lf 12752216218)) (node (lf 135804116066455) (lf 8191327228716233981974) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 10805829787) (lf 1026920777309929512) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 6272631650169745866760) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 828755800930730020) (lf 15369789635) (lf 15369789635)) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 10805805200) (lf 1026932871938015272) (lf 10805805200) (lf 10805805200)) (node (lf 118211393167559) (lf 8781442887394336833544) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369543845) (lf 7969786164642314584102) (lf 15369543845) (lf 15369543845))) (node (node (lf 352267) (lf 3383707) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 9150611975841031946284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939107644646129676) (lf 8191120057635816423436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726093) (lf 972888582535184458) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879587985) (lf 13422362631) (lf 11879587985) (lf 11879587985)) (node (lf 3691405347) (lf 116561655005256) (lf 3691405347) (lf 3691405347)) (node (lf 51132995625029) (lf 7453376399873705295892) (lf 51132995625029) (lf 51132995625029)) (lf 16712130743)) (node (node (lf 10537361555) (lf 8486340029205837201436) (lf 10537361555) (lf 10537361555)) (node (lf 105015575691422) (lf 7969624018563054534664) (lf 105015575691422) (lf 105015575691422)) (node (lf 136903762043081) (lf 828752502127362080) (lf 136903762043081) (lf 136903762043081)) (lf 3490073))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1035953265466703912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 7674737322161552801800) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 7969876236634862157862) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 1026906483658555403) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 109963377180726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 7969876222341210996748) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 7674737355146901635140) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503480342) (lf 8412670172889455689804) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 990910679573217476) (lf 6493992586751244533782) (lf 990910679573217476) (lf 990910679573217476)) (lf 1153058410315055288)) (node (node (lf 85837127663781805736280076) (lf 8633995046589074866204) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161584323) (lf 5903633718300100444168) (lf 14161584323) (lf 14161584323)) (node (lf 122060556353690) (lf 7231916398394055458848) (lf 122060556353690) (lf 122060556353690)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3424615) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 102266124582956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311039013061) (lf 828743704692031500) (lf 119311039013061) (lf 119311039013061)) (node (lf 2040037) (lf 882806693846089776) (lf 2040037) (lf 2040037))) (node (node (lf 1187975) (lf 837764092583575563) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 126456051843126) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 7969669061156398088212) (lf 13893198023) (lf 13893198023)) (lf 2105521)) (node (node (lf 5838921751) (lf 837755296490520604) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 125358553464916) (lf 16711622839) (lf 16711622839)) (node (lf 122610110881991) (lf 972878684648833046) (lf 122610110881991) (lf 122610110881991)) (lf 3195139)) (node (node (lf 990879889489035404) (lf 837764092583575592) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 97926681079912863791333380) (lf 6272613635771236352008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1576312102153994270) (lf 7674728328156437577760) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3309873))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 1333091880732508168) (lf 8633995055385167888428) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 13758980291) (lf 7010456379322219577356) (lf 13758980291) (lf 13758980291)) (node (lf 131407411765419) (lf 882809992917844030) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731789) (lf 12214255623) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 8486457139288823463994) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 8781397857995132813332) (lf 114912724066449) (lf 114912724066449)) (lf 991349)) (node (node (lf 2214764553) (lf 8412490002516081475612) (lf 2214764553) (lf 2214764553)) (node (lf 499771) (lf 136354877866086) (lf 499771) (lf 499771)) (node (lf 9076770979996205891734) (lf 828753601236353050) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 10671579287) (lf 918836583665713192) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 7305649318299359805448) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 7969786163542802956324) (lf 15504007331) (lf 15504007331)) (lf 3473729)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 1026937269984591912) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 909828288926007304) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808136231) (lf 891813892429758502) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 3539327) (lf 1400971) (lf 1400971)) (node (lf 8633913991695749628042) (lf 7379535399074901999670) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 882806691430170636) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941677) (lf 1071975470918910040) (lf 1941677) (lf 1941677))) (node (node (lf 1204243) (lf 1053952273028038728) (lf 1204243) (lf 1204243)) (node (lf 1507492) (lf 117661166649416) (lf 1507492) (lf 1507492)) (node (lf 102762974708232082422267924) (lf 7674755343157132083220) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1117028512710705334)) (node (node (lf 12550660251) (lf 7822320292945868685340) (lf 12550660251) (lf 12550660251)) (node (lf 175926021685280) (lf 6124985639985762959368) (lf 175926021685280) (lf 175926021685280)) (node (lf 136354006221012) (lf 6272640670563140157472) (lf 136354006221012) (lf 136354006221012)) (lf 3277083))) (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 6863008545114027376684) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852041) (lf 7969930263337716285448) (lf 48933703852041) (lf 48933703852041)) (node (lf 127008828350631) (lf 8191327237512327004198) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7526974222789667537028) (lf 109960223064104) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 7896125297933001785398) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 8191246158425383026700) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 8781623064364780814404) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10537312403) (lf 15435874315) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 8412679180088710447180) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573102740) (lf 7010510428015306260502) (lf 990910679573102740) (lf 990910679573102740)) (lf 1711431637323710524)) (node (node (lf 88521223397517) (lf 8486457122796149047324) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 828744803935240200) (lf 15235342531) (lf 15235342531)) (node (lf 1810525) (lf 882806692772347936) (lf 1810525) (lf 1810525)) (lf 3424553))) (node (node (node (lf 13221666949) (lf 3391851) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 9150422824656682041388) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564335817) (lf 7453151215494289850380) (lf 14564335817) (lf 14564335817)) (node (lf 1925227) (lf 7231979457584931782704) (lf 1925227) (lf 1925227))) (node (node (lf 1302667) (lf 954857684640038923) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 9150620988537844842550) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 6493974571253223391252) (lf 16040714439) (lf 16040714439)) (lf 958515)) (node (node (lf 118209782210711) (lf 10469310492) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 8486529211176512684116) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441649815) (lf 7674701301061115166742) (lf 119311441649815) (lf 119311441649815)) (lf 3318163)) (node (node (lf 4228128799) (lf 963864884028997672) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 7231844327605877866504) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 7674755349754201849888) (lf 1859683) (lf 1859683)) (lf 3473719))) (node (node (node (lf 4899086345) (lf 3473785) (lf 4899086345) (lf 4899086345)) (node (lf 90067113590792198824411146) (lf 8412670155297269645356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772278987) (lf 7010501415318493364236) (lf 15772278987) (lf 15772278987)) (node (lf 1071986469458493610) (lf 972881985465417790) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473609) (lf 900822189384204346) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 125356808634426) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 7674638249566820237332) (lf 5839167571) (lf 5839167571)) (lf 991351)) (node (node (lf 1261056276323024916) (lf 6863008536317934354460) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 4094009373) (lf 666607519493423112) (lf 4094009373) (lf 4094009373)) (node (lf 48934106603593) (lf 828759098794573850) (lf 48934106603593) (lf 48934106603593)) (lf 3326221)) (node (node (lf 14966579351) (lf 1035930175722176552) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167501956) (lf 7010510420318724866056) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876069) (lf 7305766427282834440228) (lf 1876069) (lf 1876069)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 270365) (lf 963880277192015912) (lf 270365) (lf 270365)) (node (lf 56630687883331) (lf 8191102041038283653128) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678076771388835266596) (lf 7969885242734605287460) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 900799099506311300) (lf 3375485) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102815948431523) (lf 9150548925446248644652) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 7453232280287582666764) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742797) (lf 936856486981271620) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731940489) (lf 12483354682) (lf 9731940489) (lf 9731940489)) (node (lf 3288702993) (lf 9150620990736868098106) (lf 3288702993) (lf 3288702993)) (node (lf 14295916691) (lf 7305766418486741418004) (lf 14295916691) (lf 14295916691)) (lf 974935)) (node (node (lf 10404098780955983101962) (lf 9150404801462079504412) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4228341815) (lf 5460866824533992112136) (lf 4228341815) (lf 4228341815)) (node (lf 8120901719) (lf 7453340374375221149722) (lf 8120901719) (lf 8120901719)) (lf 3293455))) (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 1035945568885194792) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 7305766411889671651336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911075) (lf 1071957877524906022) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000834017446539126980612) (lf 774704900767711243) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 8412553067204515938358) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 7231979437793722482700) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960551) (lf 7674737351848366751806) (lf 7449960551) (lf 7449960551))) (node (node (lf 10134659219) (lf 13690830859) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 136352864600136) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 7010483406417541988374) (lf 119311307530389) (lf 119311307530389)) (lf 206716307144792)) (node (node (lf 18143888236557) (lf 8633977032190565351452) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 7305577260705321746440) (lf 4765294659) (lf 4765294659)) (node (lf 14967087259) (lf 7453232291282698944544) (lf 14967087259) (lf 14967087259)) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 1026915284114751620) (lf 8412535047308448284716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 5534689831825006821388) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 855785095679164458) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647179) (lf 1105960) (lf 647179) (lf 647179)) (node (lf 792728653582860428) (lf 8412670160794827784246) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 8781650055176219508748) (lf 6375989319) (lf 6375989319)) (node (lf 1958065) (lf 8781623065464292442182) (lf 1958065) (lf 1958065))) (node (node (lf 14295474325) (lf 15704612970) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322647) (lf 8486529206778466173004) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641470535) (lf 7010528442413815775254) (lf 52232641470535) (lf 52232641470535)) (lf 7449862207)) (node (node (lf 121506840682645) (lf 125354795368476) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042021443) (lf 7969669054559328321544) (lf 55531042021443) (lf 55531042021443)) (node (lf 1810637) (lf 999900283084193824) (lf 1810637) (lf 1810637)) (lf 3309867))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 8412616112101741101100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 6051207673089068548108) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475754) (lf 7674728336952530599984) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695879) (lf 1026915282369413164) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 8486403096093294919738) (lf 11879702699) (lf 11879702699)) (node (lf 12396576851988690042896) (lf 7969714097152671875092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 811059)) (node (node (lf 7896026205551422750854) (lf 6715389547731715719196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834533905444192282) (lf 128657222615126) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 135804653068487) (lf 7674737329858134196246) (lf 135804653068487) (lf 135804653068487)) (lf 3383707)) (node (node (lf 4228112407) (lf 900819985864507432) (lf 4228112407) (lf 4228112407)) (node (lf 125908377215173) (lf 8191075019440519381000) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024035) (lf 828753601907441700) (lf 6913024035) (lf 6913024035)) (lf 3473723)))) (node (node (node (node (lf 286731) (lf 3342663) (lf 286731) (lf 286731)) (node (lf 88521290514576) (lf 954875276826345512) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768226848774) (lf 7305703361494888349704) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909316706469) (lf 828755801064947750) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 129204361715875) (lf 136350985551916) (lf 129204361715875) (lf 129204361715875)) (node (lf 51132727140365) (lf 7305676342096147333132) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 972886383511928902) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715081) (lf 1116994971498381370) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 8486421118188385828936) (lf 11879686289) (lf 11879686289)) (node (lf 1728707) (lf 7305793440084505690132) (lf 1728707) (lf 1728707)) (lf 7986667575)) (node (node (lf 102815008792731) (lf 7896044218846057807900) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015844192430) (lf 6272523563778688778248) (lf 105015844192430) (lf 105015844192430)) (node (lf 8120901705) (lf 8781650062872800903194) (lf 8120901705) (lf 8120901705)) (lf 3227927))) (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 55528357404707) (lf 15435874344) (lf 55528357404707) (lf 55528357404707)) (node (lf 40136939708425) (lf 7674728314962298044424) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 7969849215037097885734) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479126669) (lf 10470088732) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926403915789) (lf 7527172402059630149686) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 7969849200743446724620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503516619794991923246) (lf 7969930293024530235454) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 14228217940) (lf 14161207443) (lf 14161207443)) (node (lf 11437260579116744491030) (lf 9150620998433449492552) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510599237781) (lf 7969714098252183502870) (lf 121510599237781) (lf 121510599237781)) (lf 17249018041)) (node (node (lf 51129505521677) (lf 112160655638556) (lf 51129505521677) (lf 51129505521677)) (node (lf 6644359235) (lf 8191020976244990836744) (lf 6644359235) (lf 6644359235)) (node (lf 14966939803) (lf 7674611234566125731872) (lf 14966939803) (lf 14966939803)) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3539301) (lf 10000343173) (lf 10000343173)) (node (lf 56628540153895) (lf 7527109346167288709164) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270279) (lf 6124985642184786214924) (lf 14564270279) (lf 14564270279)) (node (lf 2040039) (lf 7969876238833885413418) (lf 2040039) (lf 2040039))) (node (node (lf 647215) (lf 128652189450280) (lf 647215) (lf 647215)) (node (lf 1062946280693858444) (lf 8634040096878999814198) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 7010438369321756573716) (lf 14027448519) (lf 14027448519)) (node (lf 1941681) (lf 8781623070961850581072) (lf 1941681) (lf 1941681))) (node (node (lf 3691175955) (lf 1053968765702455398) (lf 3691175955) (lf 3691175955)) (node (lf 1107989974287310998) (lf 9150639015030982262860) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122610110882003) (lf 882806692101259286) (lf 122610110882003) (lf 122610110882003)) (lf 2105593)) (node (node (lf 990879889489084564) (lf 8486529180390187106332) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042086981) (lf 7969687068957837836296) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832738461) (lf 7674701306558673305632) (lf 14832738461) (lf 14832738461)) (lf 3522861))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 112161729380396) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328513094792527882) (lf 7969669056758351577100) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 130307900137643) (lf 7969930285327948841008) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7600842271574581133446) (lf 837769590141796363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 9150503897146556252218) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 7010510426915794632724) (lf 114912858317001) (lf 114912858317001)) (lf 2023635)) (node (node (lf 2214780937) (lf 7822194192156302082076) (lf 2214780937) (lf 2214780937)) (node (lf 104466155389082) (lf 126459138850916) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076798002144061571270) (lf 8781623039076013375510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293449)) (node (node (lf 10805829783) (lf 1035927976698888232) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311429) (lf 6493992579054663139336) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 7969759141945038684196) (lf 15369789603) (lf 15369789603)) (lf 3375425)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 1035940071326973992) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 855785093397463048) (lf 127007486189767) (lf 127007486189767)) (node (lf 1062975421309026468) (lf 8781442903887011250214) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 614411) (lf 3408255) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 8634112148975479734316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 7010555458514021908492) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726061) (lf 972891881070067792) (lf 15906726061) (lf 15906726061))) (node (node (lf 14027071633) (lf 13422878792) (lf 14027071633) (lf 14027071633)) (node (lf 3959840803) (lf 8486457146985404858440) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 7674737328758622568468) (lf 48933972254741) (lf 48933972254741)) (lf 16577781975)) (node (node (lf 12550643867) (lf 8633913981795782049820) (lf 12550643867) (lf 12550643867)) (node (lf 860289795624386718) (lf 5534689829625983565832) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 136903762026697) (lf 7231862355198526914592) (lf 136903762026697) (lf 136903762026697)) (lf 3522841))) (node (node (node (lf 7158066364012550996100) (lf 3162463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 1053967664244621352) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933703852101) (lf 7969885227341442498568) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 7674737338654227218470) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 94567328481320) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238057828838834188) (lf 8486403093894271664182) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 7453376395475658784780) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 7969885260326791331908) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704425491) (lf 15301640203) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091751) (lf 8486457149184428113996) (lf 105015777091751) (lf 105015777091751)) (node (lf 990910679573217428) (lf 7010501420816051503126) (lf 990910679573217428) (lf 990910679573217428)) (lf 893021)) (node (node (lf 85837127663780156267462668) (lf 7896161312436369653788) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235326147) (lf 6051207670890045292552) (lf 15235326147) (lf 15235326147)) (node (lf 122060556288154) (lf 7674638256163890004000) (lf 122060556288154) (lf 122060556288154)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 8412553061706957799468) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270277) (lf 7010429357724455305228) (lf 14564270277) (lf 14564270277)) (node (lf 1876169) (lf 891813893100847152) (lf 1876169) (lf 1876169))) (node (node (lf 1302673) (lf 900814492534374444) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 128655075131446) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 7010456383720266088468) (lf 14966972619) (lf 14966972619)) (lf 1712305)) (node (node (lf 84023517546408279781031942) (lf 900805692213231644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 126458065109076) (lf 16644513974) (lf 16644513974)) (node (lf 135804653084887) (lf 1071957876451164182) (lf 135804653084887) (lf 135804653084887)) (lf 3219847)) (node (node (lf 1302559) (lf 900814488306286632) (lf 1302559) (lf 1302559)) (node (lf 112713432342723) (lf 6493974564656153624584) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967038159) (lf 7969876233336327274528) (lf 14967038159) (lf 14967038159)) (lf 3359031))) (node (node (node (lf 2751537157) (lf 3408249) (lf 2751537157) (lf 2751537157)) (node (lf 1333091880732491784) (lf 9150503889449974857772) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129206375243971) (lf 828750301761896460) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 891817192172601406) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 12214919222) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 8634031091878768312378) (lf 16040452263) (lf 16040452263)) (node (lf 14027432081) (lf 7010528441314304147476) (lf 14027432081) (lf 14027432081)) (lf 958565)) (node (node (lf 5972959253) (lf 8486276978811053899804) (lf 5972959253) (lf 5972959253)) (node (lf 4094124077) (lf 136355146301546) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 7010510430214329516058) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244301)) (node (node (lf 12819095707) (lf 954865381221548072) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 7674584199774221926408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442819) (lf 855785095276511268) (lf 15772442819) (lf 15772442819)) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 1035944469373550632) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 936849886690279432) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 65427854647335) (lf 909828290939273254) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1663115) (lf 9060024331) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 7527109351664846848054) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 891813890684928012) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 7305793463174249873470) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 1053952273296474184) (lf 1543675923) (lf 1543675923)) (node (lf 1507476) (lf 8486466154184659615816) (lf 1507476) (lf 1507476)) (node (lf 102762974726246480931749908) (lf 7969930269934786052116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2039929)) (node (node (lf 12550627475) (lf 7896107269240841109532) (lf 12550627475) (lf 12550627475)) (node (lf 1441185969645944864) (lf 6493920521460625080328) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1117012018962530504) (lf 6494001599448057430048) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3293467))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 7379517379178834346028) (lf 11611185285) (lf 11611185285)) (node (lf 12101460469257547055112) (lf 8191291192222633558024) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 135805726941383) (lf 8781623047872106397734) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046280383705464964) (lf 109955994943499) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 112162400469046) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 8781541968785162420236) (lf 7449747535) (lf 7449747535)) (node (lf 1958125) (lf 7674755370644922777670) (lf 1958125) (lf 1958125))) (node (node (lf 117108525670547) (lf 15436177510) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 125358016593996) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 7674593214670058078230) (lf 1761367) (lf 1761367)) (lf 2105581)) (node (node (lf 86322065875085) (lf 8634031075386093895708) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 7010438362724686807048) (lf 14161633475) (lf 14161633475)) (node (lf 6241820749) (lf 891813892027105312) (lf 6241820749) (lf 6241820749)) (lf 3457321))) (node (node (node (lf 13221798021) (lf 3441003) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 7527172396562072010796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013001) (lf 7674512144379207122956) (lf 119311039013001) (lf 119311039013001)) (node (lf 61030211084331) (lf 7305766433879904206896) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1433739) (lf 11543085063) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 9150639002936354357302) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 828750302298767380) (lf 16040845519) (lf 16040845519)) (lf 974947)) (node (node (lf 819742003734659206) (lf 1026906483658653724) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 32439015923739) (lf 8634103163766457532500) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804250415255) (lf 7969849206241004863510) (lf 135804250415255) (lf 135804250415255)) (lf 3350935)) (node (node (lf 6375612447) (lf 11543085096) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 7305631303900850290696) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 7969930276531855818784) (lf 6913040483) (lf 6913040483)) (lf 3522871))) (node (node (node (lf 4899282953) (lf 3506553) (lf 4899282953) (lf 4899282953)) (node (lf 90068884478223274941366282) (lf 8486457131592242069548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772246211) (lf 7969732107153134878732) (lf 15772246211) (lf 15772246211)) (node (lf 1062978719843958954) (lf 999903583229689918) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5435957257) (lf 918836583665713163) (lf 5435957257) (lf 5435957257)) (node (lf 26941189365801) (lf 126456320278586) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933395) (lf 855785094202769428) (lf 5704933395) (lf 5704933395)) (lf 8121147495)) (node (node (lf 1261056275651919880) (lf 7379517370382741323804) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564735) (lf 666609718516678668) (lf 1564735) (lf 1564735)) (node (lf 66526426882133) (lf 855785094605422618) (lf 66526426882133) (lf 66526426882133)) (lf 3162383)) (node (node (lf 14966841503) (lf 1053944574500093992) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 7231871349203642138632) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 7674701308757696561188) (lf 59930162274341) (lf 59930162274341)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 2214830097) (lf 13422362664) (lf 2214830097) (lf 2214830097)) (node (lf 98530627489893313900199942) (lf 6494019600652427411464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134604257418382180388) (lf 7969930278730879074340) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 109960357789828) (lf 3391869) (lf 109960357789828) (lf 109960357789828)) (node (lf 129204227498147) (lf 125355869110316) (lf 129204227498147) (lf 129204227498147)) (node (lf 51132458688581) (lf 8191102043237306908684) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742765) (lf 972885284000301124) (lf 7315742765) (lf 7315742765))) (node (node (lf 10805715085) (lf 12483387450) (lf 10805715085) (lf 10805715085)) (node (lf 3288670225) (lf 9150639005135377612858) (lf 3288670225) (lf 3288670225)) (node (lf 1761491) (lf 7453340371076686266388) (lf 1761491) (lf 1761491)) (lf 974903)) (node (node (lf 10404224882845128286218) (lf 7379535384781250838556) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 105015911309487) (lf 5534653800828964536328) (lf 105015911309487) (lf 105015911309487)) (node (lf 66526426865737) (lf 8191246166121964421146) (lf 66526426865737) (lf 66526426865737)) (lf 3326223))) (node (node (node (lf 1597575) (lf 3260753) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 1053959967663112232) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 7674701293364533772296) (lf 1646665) (lf 1646665)) (node (lf 15504007367) (lf 7231979452087373643814) (lf 15504007367) (lf 15504007367))) (node (node (lf 81000834017453136398098442) (lf 837755296490422283) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 33538124898317) (lf 8486340043499488362550) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886822541) (lf 7305766414088694906892) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 7969885257028256448574) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403094675) (lf 1026932871938015243) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 8486529204579442917448) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 7231844335302459260950) (lf 121510330785989) (lf 121510330785989)) (lf 16712130777)) (node (node (lf 15944730714125) (lf 9150485866255372320796) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 7453151213295266594824) (lf 5033730115) (lf 5033730115)) (node (lf 14832787611) (lf 7969741125347505913888) (lf 14832787611) (lf 14832787611)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3424613) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 8633895976193365557292) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 5682263784414951669772) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892581) (lf 972878685991010346) (lf 1892581) (lf 1892581))) (node (node (lf 385031) (lf 327691) (lf 385031) (lf 385031)) (node (lf 1062946280693907620) (lf 8634031089679745056822) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731143) (lf 5903633724897170210836) (lf 7449731143) (lf 7449731143)) (node (lf 17248936145) (lf 8191327257303536304202) (lf 17248936145) (lf 17248936145))) (node (node (lf 14295408773) (lf 16644104312) (lf 14295408773) (lf 14295408773)) (node (lf 135801968320663) (lf 8634103159368411021388) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 7010555464011580047382) (lf 47834326425623) (lf 47834326425623)) (lf 210014640652382)) (node (node (lf 121506840682637) (lf 126454307012636) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412161093) (lf 8191029983444245594120) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810589) (lf 1071957877122252832) (lf 1810589) (lf 1810589)) (lf 3326251))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 8486403088396713525292) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175202411205714526218) (lf 6272568601973985820684) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13355938164705535279146) (lf 7969876242132420296752) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1433759) (lf 1035922481355735084) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 8633977048683239768122) (lf 11879702695) (lf 11879702695)) (node (lf 1513254010252525584) (lf 7010501419716539875348) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 679987)) (node (node (lf 2214780949) (lf 6862963500321660567580) (lf 2214780949) (lf 2214780949)) (node (lf 105015911211163) (lf 136353804124246) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976533143) (lf 7969885235038023893014) (lf 122609976533143) (lf 122609976533143)) (lf 3178761)) (node (node (lf 6375596055) (lf 954863182198259752) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 8781370829800298774536) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 7305658340891777351716) (lf 15504023779) (lf 15504023779)) (lf 3506491)))) (node (node (node (node (lf 548875) (lf 3408201) (lf 548875) (lf 548875)) (node (lf 10805821596) (lf 963882476215304232) (lf 10805821596) (lf 10805821596)) (node (lf 98531217821735768159698950) (lf 7674638242969750470664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 828759099599880230) (lf 15906676933) (lf 15906676933))) (node (node (lf 106507) (lf 3539325) (lf 106507) (lf 106507)) (node (lf 129205167055019) (lf 8486529189186280128556) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928820162573) (lf 7453250294686092181516) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941739) (lf 999907981276201030) (lf 1941739) (lf 1941739))) (node (node (lf 11879456905) (lf 954873077803057159) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 8633995070778330677320) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728659) (lf 7674728321559367811092) (lf 1728659) (lf 1728659)) (lf 16712130791)) (node (node (lf 10671595675) (lf 102265050841116) (lf 10671595675) (lf 10671595675)) (node (lf 105015844192414) (lf 6493884492663606050824) (lf 105015844192414) (lf 105015844192414)) (node (lf 119311441764553) (lf 6125057710773940551712) (lf 119311441764553) (lf 119311441764553)) (lf 3277079))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 15704342568) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852103) (lf 7969876220142187741192) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 7305793449980110340134) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 10469212171) (lf 112711552868493) (lf 112711552868493)) (node (lf 90671650296583557193433100) (lf 7822320307239519846454) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 8191210129628363997196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943847) (lf 8191327250706466537534) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161240211) (lf 1026937269984591883) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 9150639012831959007304) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 8191075027137100775446) (lf 119311307415701) (lf 119311307415701)) (lf 141303956054201)) (node (node (lf 85835946946058649289785356) (lf 8412634117704157593628) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13356277955) (lf 8781316786604770230280) (lf 13356277955) (lf 13356277955)) (node (lf 14161633435) (lf 7969759139746015428640) (lf 14161633435) (lf 14161633435)) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 56628540137507) (lf 7822257251347178405932) (lf 56628540137507) (lf 56628540137507)) (node (lf 119310502125705) (lf 6272559594774731063308) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892553) (lf 7674737340853250474026) (lf 1892553) (lf 1892553))) (node (node (lf 81605370723245044590002182) (lf 136348770959400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 9150548930943806783542) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 7305586274501646270484) (lf 14966989007) (lf 14966989007)) (node (lf 15906513073) (lf 8781650096957661364312) (lf 15906513073) (lf 15906513073))) (node (node (lf 3691241495) (lf 1117021359777448042) (lf 3691241495) (lf 3691241495)) (node (lf 1107986675685179542) (lf 117661971955796) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311441748167) (lf 891813891356016662) (lf 119311441748167) (lf 119311441748167)) (lf 3162371)) (node (node (lf 990879889489084556) (lf 8634103132980131954716) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042021381) (lf 6051252706886319079432) (lf 55531042021381) (lf 55531042021381)) (node (lf 1826911) (lf 7969849211738563002400) (lf 1826911) (lf 1826911)) (lf 3178801))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 1333091880732508196) (lf 8412634126500250615852) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13893214411) (lf 8781325796003048243212) (lf 13893214411) (lf 13893214411)) (node (lf 131407411962059) (lf 8191327243009885143088) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 900819990092513334) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 7305658332095684329492) (lf 14027448525) (lf 14027448525)) (lf 1859795)) (node (node (lf 5972959255) (lf 7895981168451274506268) (lf 5972959255) (lf 5972959255)) (node (lf 12550750362) (lf 128658162139236) (lf 12550750362) (lf 12550750362)) (node (lf 8191327264458147414166) (lf 7010483408616565243930) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326217)) (node (node (lf 12819112095) (lf 1053942375476805672) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 828752500516749320) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 828759099465662500) (lf 15772475619) (lf 15772475619)) (lf 3408193)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1053954470104891432) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 882806691161735176) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 855785095410728998) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3441023) (lf 1155211) (lf 1155211)) (node (lf 8633913991695816810634) (lf 9150620983040286703660) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724082829) (lf 7969786150348663422988) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941733) (lf 999913478834339920) (lf 1941733) (lf 1941733))) (node (node (lf 14027202705) (lf 13422911560) (lf 14027202705) (lf 14027202705)) (node (lf 3959840787) (lf 8634031099575349706824) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632900) (lf 7969885233938512265236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577781943)) (node (node (lf 102815008776339) (lf 9150422815860589019164) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228259873) (lf 5903624711100845686792) (lf 4228259873) (lf 4228259873)) (node (lf 1117012018962530504) (lf 7305649331493499338784) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3195163))) (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 1117018059967332392) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 8191246156226359771144) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 7969885243834116915238) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552966797) (lf 100059182333963) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307602444) (lf 8633977046484216512566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465227) (lf 7674737324360576057356) (lf 5436465227) (lf 5436465227)) (node (lf 131407411994831) (lf 7969930296323065118788) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5704491029) (lf 15301959780) (lf 5704491029) (lf 5704491029)) (node (lf 105015777091735) (lf 9150539935839179931724) (lf 105015777091735) (lf 105015777091735)) (node (lf 972894631594852500) (lf 7969732112650693017622) (lf 972894631594852500) (lf 972894631594852500)) (lf 892989)) (node (node (lf 85837127663781805736230924) (lf 116558702215196) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13624729795) (lf 6124994647185017716744) (lf 13624729795) (lf 13624729795)) (node (lf 120960373571738) (lf 7969786161343779700768) (lf 120960373571738) (lf 120960373571738)) (lf 3375401))) (node (node (node (lf 13221601413) (lf 3539303) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 8486340038001930223660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 7231790286609372577804) (lf 119310502109321) (lf 119310502109321)) (node (lf 2040009) (lf 972878686393663536) (lf 2040009) (lf 2040009))) (node (node (lf 1433745) (lf 900814492802809900) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 136351656640566) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 7305604288900155785236) (lf 16040714443) (lf 16040714443)) (lf 17248690353)) (node (node (lf 100615985488019) (lf 918820090991149084) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 128657088397396) (lf 1531963) (lf 1531963)) (node (lf 122610110881943) (lf 7231979443291280621590) (lf 122610110881943) (lf 122610110881943)) (lf 3227907)) (node (node (lf 2214846491) (lf 918828887084204072) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853827) (lf 828750301493461000) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967038111) (lf 7674737335355692335136) (lf 14967038111) (lf 14967038111)) (lf 3408183))) (node (node (node (lf 4899020805) (lf 3424633) (lf 4899020805) (lf 4899020805)) (node (lf 1400875) (lf 7896161321232462676012) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 7010483400919983849484) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469458690250) (lf 909831590682116158) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5435957261) (lf 12214255627) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 9150539925943575281722) (lf 16040583343) (lf 16040583343)) (node (lf 941365585509941392) (lf 7010555462912068419604) (lf 941365585509941392) (lf 941365585509941392)) (lf 958549)) (node (node (lf 5972860937) (lf 8633850931400998748188) (lf 5972860937) (lf 5972860937)) (node (lf 499757) (lf 8634112179761805312100) (lf 499757) (lf 499757)) (node (lf 9076798001593970114710) (lf 8191102050933888303130) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260685)) (node (node (lf 14966579355) (lf 12482723880) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 7969732104954111623176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442787) (lf 972878685588357156) (lf 15772442787) (lf 15772442787)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 1053958868151468072) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 972878683709308936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208400242012121219110) (lf 936849888703545382) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155085) (lf 117656804573195) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 7822257256844736544822) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 909828289194442764) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 7674728344649111994430) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 1117002667811340360) (lf 1812111379) (lf 1812111379)) (node (lf 12349374612) (lf 125357748158536) (lf 12349374612) (lf 12349374612)) (node (lf 102762974726248130400518164) (lf 8781587009179482718228) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1693419988264583256)) (node (node (lf 6862900449933387776138) (lf 109961632350236) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926021586976) (lf 828743704423596040) (lf 175926021586976) (lf 175926021586976)) (node (lf 136354006221000) (lf 828753601639006240) (lf 136354006221000) (lf 136354006221000)) (lf 3326235))) (node (node (node (lf 1409392645) (lf 3342687) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 7527091331768779194412) (lf 15369347237) (lf 15369347237)) (node (lf 12101460473106039078920) (lf 8781587002582412951560) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 135805726941351) (lf 828759099868315690) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046286980775231620) (lf 112155286634507) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 8412634131997808754742) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 7969903243938975268876) (lf 5302214727) (lf 5302214727)) (node (lf 16040960177) (lf 7969930297422576746566) (lf 16040960177) (lf 16040960177))) (node (node (lf 14295408787) (lf 15704342535) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669463) (lf 126457528238156) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775721031) (lf 7969741119849947774998) (lf 52232775721031) (lf 52232775721031)) (lf 2105565)) (node (node (lf 121506572230805) (lf 117658213859356) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235375299) (lf 7231799291609604079624) (lf 15235375299) (lf 15235375299)) (node (lf 6241820701) (lf 909828290536620064) (lf 6241820701) (lf 6241820701)) (lf 3522857))) (node (node (node (lf 7231862348606289805445) (lf 3457387) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 7822320301741961707564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399305) (lf 7969660049559096819724) (lf 14027399305) (lf 14027399305)) (node (lf 59930564976683) (lf 7674701315354766327856) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695883) (lf 11543830572) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 7822320309438543102010) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092566125297862) (lf 7010483405318030360596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974931)) (node (node (lf 963857191810515078) (lf 1035913683047612444) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11584834534455804051498) (lf 9150611997831264501844) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122609976631495) (lf 7305793441184017317910) (lf 122609976631495) (lf 122609976631495)) (lf 3449251)) (node (node (lf 2080595991) (lf 1026915279751708712) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 7453205256490795139080) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 8781587015776552484896) (lf 7181475939) (lf 7181475939)) (lf 3359035))) (node (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 8634031084182186917932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 6272640659568023879692) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071985919098699946) (lf 1071961177267748926) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288604689) (lf 918836587893719098) (lf 3288604689) (lf 3288604689)) (node (lf 3288719405) (lf 128655343566906) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 891813891221798932) (lf 14430150867) (lf 14430150867)) (lf 8121147479)) (node (node (lf 1261056276323008520) (lf 7896026204447548293148) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 4228341815) (lf 101165808132128) (lf 4228341815) (lf 4228341815)) (node (lf 5973401685) (lf 909828290133966874) (lf 5973401685) (lf 5973401685)) (lf 3211535)) (node (node (lf 1318945) (lf 1116994970222805032) (lf 1318945) (lf 1318945)) (node (lf 56629748359235) (lf 7305658325498614562824) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134604257418382426180) (lf 7969849213937586257956) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p38022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac02780848f07012c3278084819f1e0c0674081809601ac0405041809e3bfa81fc04f1e3d40f62288084a077045c26680eca073045c81bc4cf01d91eae3d580a4a06b0e0c4bd4ee19dc20572819c06d02be3b8600e8ee081170144045478990ca1e22818c38113a540be317825ea01f200c3b3477d819e403c3be502d80c602543ad9010a057068410550298752401a1c7c6f3071d3e867d080ce9eef0b647bb4eed8b823bb2813c11720454096402881591062052811c09b05ca03b2810c063019e1df4440876700fe00147ff501f861a03b280ec06f05ce03b280dc43709c540660f080910242405e1948fa2a02b00e40525011896e018c1d49010a027018c808c43108111e063c080cea01f2204806c82109c9402e3d580a09f0b3e1406747818f021dac03f47878f0e033a804c52f0b41401e330846ca00b1dac412475980c61d62801c77d019d400614e83089fff3df41294ffd828a14e2437c88910de1ba24f1c38113c52a861c18aa08fa31dac3e84fa19f4209527fdc29d061d3e2e00b80cf1f161d4a7fcc83d0f893e4604d8f909f1b01b40fd855702bd1ffe43887fe901b1fac40647ab8f56033a3bfc77f019d060e1ad80cf1f1a060a7fbc4bb0aeb033c27485750ef93fd67ec83a09fe704241874f9b843a3e6a7f8c76b0ee909ee1ad827a9ee301bc7b84fef85d20e427b1c6f31ec53fb61bb830307413fae1b98fe987020e627f3c8950fc322243f04fe590ca1f0a7f1c1f51fc30bcc1c84fdf80d601347704fcf80d63f3a7eec8290fd61dea7edc10905820c3a7dbc09702120b047db4fd990ee1fc27ebc22b06413f563908fd38e7621d444488868f7b21ac3de4fd181aa03847d347618ec220ba7b8c2e71ee13d8e37d87208fbf3f2c3ef88931ec521de43c88768f0b1e14067482b911220aa7e7c10f1f4d3f361cc8f579eae1f7a1cac1f507293f2e188838506c13e760838f9c9f931344076475d820a1d727bac0d501b63dd27bfc06d03f23dfa7e3c27d0f83033c7c587c09f8b013c78e4fc380d6044422f80889f83086c30d82568f5f21c43d7476b90e21daa78dc06b009a3c6a040c10501013e8e03280cf1f4605527dfc8930fbd3ef608a82108ee7220c3b947cf8f9e0c22776c6e90e763bb44364fbb91221d2a7dcc6f31ebe224639d8eed11213ede02a80b89f5b220c3e04fa19f421eba7cfc0671f591ece0eb81a5019e028c3d5c77d11021dc23aec097009602e23adc80d019e1d743c347518f561ecc3a8875b0ece202c7cf48078f02033a3acc0cf0efa1e043a887590ece201c7cfcf9f00fd3ed61d28fb3819e10243c08fb190e2201a7d7c7b3107a202a7d6c21b04a53eae1d48549081d3ea60278efa9f4f01340404fa5813a132c076478d90e21e327d1c78d1f4321c43c047d38eb61f4a7cfc00708113e7604b81c31ee91d5603287549f370bcc037833504b93e66432879a9f2f11041fa4f879f0e1eaa7cac2f3069d3e4e44087aa8f2f220c3cb4f91843e0a6a401c88110053e3e0678f8d8f2e3e2e441877e9f0b3e143c24f8981aa0c3a3aac121019e1dfc3aa879703091ec6092815c8f1f1e3c43287b09f0f22043b34f7b81363dea7c2c2511f071d6c3d94f81912a216e444885a9eff0cdc0ae4f7d8f66033c3ad87849ef70bbc14b4f7988ae021a7bbc21b04a11f3e06787cf11021df27bac05301713dce03782f31ee3087412e408780d6021a7b7c06f05e6087412f4f6d8df61d2476f871e9dc30434040438f8df63b821c6c38f01ce0e327b5c0e907213da61ef87dd8b9214ca3b1c7630fb93d9e2c887329ecb089437847618ec221f27b1c7ed07353d8637e871e8ecb21cc3b288911ebf1bec3a54f3b9e761f7a3afc8770ebe1fc41cc4f5d85f60e627a4c1fd1e920e427adc71306a61cca7accf0900693d5e3b287ec9eab1fb43b288911ea13d4e10f805504893d3627f85911e993d46383874a9e9f13fc2e58f4d828a14d27a5c7ed0fab224c3ea4f4981d617627a3c5c50e853d160a983309e8717347a0c6990e853cfe1a9831c905b21e441647938ec21e4a79ec05904893cee44988729e731d7c3ec83309067224c4194f379e661bc279ac6bd0e853cce01780310bf13cc617782929e5f0bb414a4f2d8d263cae2e2847709513ca63838383065d3c9e00e803107e53c9610f836e9e470dac1b7809b043e0bbc14a4f218ace157c0984f1f80d6043c0404f1d80d63c6e23080869e33001400082d304a60c243d588810f9d3c5e06c80e904193c56038841f0e2a1072404c8091e2721943c74f11883e3c3e31386310de13c3606f80e500693c2e39d884710f2222a784c2210de13c1e03884d308393c1639885a09e0713740764f018dd61bbc2b84eff821a3bf60358080810704340358457010520d64408834842704940a4420f842603541074efb80d6117c0424ef980d611640424575910220822b7c5750dda15ba77bc4cd00e211041d7841e9deb1cec1cc888711121fba779c243047600d2778cc6b02de32b2777c5cd0e853bb644988849dd70bc414b4ee984460a4a773c6f30e421804772c875108b22244224ee38de61bec32286a31dc31c843a48edf90e63b7644988908e471bcc37f85850e453b6e37987010e453b66281850500693b5e188837f1dab0dcc1af4ed384460bb41324ed1849a09ba38fc6f30e3d) (ReplayFast.packedGroup 6 0x1c7a896c28906d144ae10f8294a25302540499124a24f21dc42e51258bbe19a21cac2ef06ce0e52891c06710163ec47c18807001a094a890c5c50b6d447e1d78443083940de3b98804a01f1024807807e910307c408a9036901301942a488811012055288ec1a90141446e2f78676a23303d424480430149398e6608e6b0872398a660c42d0866399a65accc10c3632d288bc04b01754456095902aa227175428385b0a22307cc095819ea21f1a84258510d821e3be60288ef8a21707cc0ae51098c260fd41fc84550b8614d2883c12703d606e40cf5105875e159c84f510381ee010c24580a4a203067c09785b0a1ff013c2308084a1fb1afc3a150fb821e437a7c2c09100ce0b7c0f08f84a1f307b410850f788ba022287ac1fd0bb1419e2fb9066a1e714f42e950f18c6e18f437850ef8bf21bc2876c09703a143ae2e58742a1d30eec1dc86f0a1cf070c10750e581260b6c3e08787002a438e40684068307024c16d81828f83024c16d835b0f813e1e7c38252a1c3133420f50df88be022286ec7af04a1436e7c38250a1b3136421250d7888a107a86ac4bb1081434e03681f901d943460fd815ca19f1b4c3a150cd8d2619f2865cf4b0731429634790a4a1933dfc863c01d1df90e2e0fc82e9066e0e2a83cc2d90436024c03388070f0a1ebc7fc9078a09701b482546d781ce082a367c6d70d9e1d0a862c0eb09ed430e0088188a1830dbc1c850bf8d360b2a85ec2e903fa40e285dc1fd1e0542e62f7867ca16f163c27f8f68a16b0e9420350b38d6203b2858c53d02bd42be35687eb0f693f260fc806d1f9142b60af8031083942ae80a83f6a15316f439d50a7868a1bc2781c2f71e0542962f4867ca1471a3c33e50a1a116423a84fc4d90839427630586f0a137122c0514efb82223bea84cc459010d425e2e48534a12b1cc41aa5093899a1072848c4cd09ed423e36886cb0e85423606b80d50721422e08581c9094602ea844c3af07e5421e01983f4a10721043c38767101a420a842cf090489420e03f9081800e101a83fc54902a941f62ab8162a0f70ebc212507984a209fc192835707151de607d82d101260a8401c8778a0ef1dac03f507589b641ce1d7841ea0e32104830506f874a1022836c695058d41ae3fb873aa07b0bdc1c8503b875e11141fb502d9e161812814c61307ed406e08584a10179406639d87f7073540561da83b30de1404e0f18840a00f0bdc1c95003809a3bf27ffc11509ed3f060af871906953eae7d784088eab078c3aa47ab811e1eaa7d3c0671ffd3e860338fa08f6703cc3d94f1180e23c42449c4bf20591d46034875084f7024c13d488f81fa406a446c4bb09d1222e04a900691130254814488785be4062441c0691f8122062608faa90f31734107478380d61e0a438c071207921ae038903a90d312e48094867811e405203fc06300fd180e37a86028c0b1bd4302425180ce0942052c08f014909f6049827c830b02440c2418981220622205c0690815102603484088143023c0504469812a11a2203c069080d103e034840e881b01a420641878122061a12bc06704ad094e033825284ab019c12a415580ca0552233c09508cd11ae04a846a8147023c05140a7811e029a28dc6f70a35147e37b851e8a3b1bdc28e45198dee146213fc09304fd11b604a846c8e431bcc39047258de61c9228bc6f70a2d181e37a86068bff1bd42ff46018dea1802432c06d1f4d214e43c88528fb321e43ec47bb90f21eea423c879108d218e4448886903b222440e47c991121f223d0c8890f41005e438801690832204801474f91021d3a409c88110c51fe644088128fef1fe43fb47e98ff21fa23e6c7f90f991efe3fc87be8f4b1fe43d247958ff21e52417c841105d1e8e42087a290bf21ac42f485590d6215240fc86b103d20464358810909321ac42446e991261ba242cc89310b1213e449884e8fd71fac434483f8fd620fa414c7eb105120063f58800907b20f4433483b90ca20ea3a9c8830ea51ff644187fc8f4f220c3d3473b911e1cea443c8870e752216442873a90db223439d475791161cea374c86d0dd1005e3ab80168ea71d4c00b474f8e9e005a7bbc0671eed3d362e58f4c9ecf1c447b34f2f81363cba798c09b1e6102fe04b80be817b025c05e425d80de097223fc09d08fd0996037826484c301bc130425f80de097a131c06f04c50a6e04d829a8527026c149429581360a5214bc09b052d3ba604d8ee88533026c14c441f80e2107a0aec06d02b9058e036816282cb01b40b2408980d6022205dc097017502e604b80b882c301b40b0415f80da057a042c06b0109067e04c819e884301c4210442380e2108a20ec07108393c1e1db8f069f5304447d4408380a2020a769c06f1da53f2617b8fc8a0d307b43d8c06d0f61419e2fa80348f9721ac3e550658d821d0a815c06d03da05723e2c6a1058d1de613e87c5107a1de481580a09dc301b40f68ee0a0c71a8425450619042139a82dc09120b5417e14f8230a0bb07c4106442580e2109282dc1890f3609fa82cc5d920af141c2db4fe58d2a0b223cdcfe50f35206e3f5881aa0ab13c42545053811e03d415480410141414601883f8a09f02640fb9038a09b087417a902f80de40ba825c1ed01d9412610e8244a08f105c2b947c18f8209fa775c09b1dd5411617886baa087)) (q (ReplayFast.packedGroup 6 0x24ac2c489149a8323d41268938986f039407087110bb12f1e6a88c3700da35ac6a08bc701c2034c10892bf82da378261bcd511a8230dc5e3806d01c2034c10881791a5d4af647a8939049a231261bcd411aa205c45e3c07100da01ac6208bc70a8630da6a0c06d1aa201c42b78930980b30140b88d40a5770394070807100da176438892b98a0e15ca66ec0e101a6084466e806d00d63a5e60f816f1775354674b8d50a56b332c95a8b9f00da01ac95bc16717754ad60368ccb19bb01ac5eb4ccb99ba05b40b98cca99bb33740b48d22a567095c3c781549aa34ab43988d50a563039406984f7254e3d1a6a8c0e501a6354427b92af8b8a423a956c0e12557034c10852a98d2211fa953c0e501a61a6427b487981a6039427b8879211d3a5e07280e10b261764398845b1d2d4a961c18f5125470e64950c7f711354a7e2e3819503994a7615c830ea537171c3a14d4f80e201b40358d4f183205b46de4def84d609a46f75299847e0c6a6a8c06d00d6354460e816d1b814a5e609861b18194a562308088a5270b4c7d347518ea2094a948c6ef04514a3e1b5829aa51b07cc945c55b02bd4a261d2842b080d4a1e10b928585c2094a932c4e320ef41dc412404b809649927bcc0511ef14a0e25b848308ce0f443ff8816a5033c3420f527f89b6107a93ec5ef0cfd49ee31a91eca4f303a406c8210a4ef036406b86baa4eb0b5c07a8806903311a4356883d103149ce77780bca4e301940f38784a4df14241df86f0a4db0b6412b526b837a464a934c1e502a9499e2e2846f2225499608280848f8f09f43e387eb0d59489691286aca4c744d4392482d905a1fc2930c4d70cde0efc23f525f80de097c01580eca4bb21d442285fea4b713fc92cc7190de149463449250a4af013404352558796494e2ef85fea4a30f242ff524f88ee12c2926c5e9050619e2925c7190ad9492609f8320a48f1a8405b82c8a0a3007482852458d160ddc1178303056d490e1c191c8a483015c05f50b9813a026c85c4e919d1230842168e90a47f2fe470c842d1c3548f6352861e9f0f3e1c03f523b8b7e04dc90d52398b8a12ba91bc2a9191148d61178606a3eb1bdc8fa4d7190ea1c82638cc71054a35c2919c68f013a026c04c867d0dde16da918c82f0a2d48be2e684aea45b173c2da522b8d461d22472c09d01362392914c5c711d3027404c85b491cb1a2434288e5214a23a2900c09701361a7c9005227812e02642e5814503a1411e38a9046a44b20f43c2522381be036c04e8099241217642da52218bbe180290fc75710ee1c9290ec09d0132170c90b4f458e1a3d1290dc4fb0afe146290cc0290036052290bc5010b6d485631286f0a4271a6c164521190be1f92907c86d109217fa906c85f0cc9480611f82ca98e70cc49058720912322443a441a7834e31ca63bc7012419069e9008cdf034e31da79cc7e10fad35be79c889698e731cc6b7520d86621c7c905c76310fd482604e809920ad481e3b08518a40b1c4439952038052036c0ae5143a2861d5a66ac6f31fa531ce66a81a918e548060d181a518a947fe176822304bd47f617391eca3f7015c05e51f9943628341e48a02a3ef136478851f58d0e1a94431889523b147ce11386f0a3e31bc4113836ea3df024c1688784a3db087412f51eb897e0ea4207902508d947a603382170e9d435e1d790d6a3cf130c1d4861b081d479630d840ca32b11fc2e29194a3c702542608840a3c303d407f8b88a3bf158c1dc8424a3bb120c2458ca8a3b707d41b3819ea3b31c0c3a451d7822607bc07651d5822607c407651d39d0e10dc74a51d189b6108a8e7c2e50572473610f8292a3973b9439051c986ee0e6a2b2c5090aca0eec37846e180da1b828e3c5072289471602e90aaa38712142418c56a31f463c1c681ef22ee082a8e0cc5f02e23112370c0710add0cce08a810718b90cb619686e1066533ce16982d719e546fe21d84371ac546f63208264a377035c10847779f321ddc05151b985d20c3a8dbc09b05de03b28dac11d0242311a8d9c05d006946c62f891af8e2e1bc28d6c0af059146ae1688219053e09f28d4c0eb01b2097c00f8084a34f154c8d2c4d90845461e2699186a34719941be91a184ee0da28cfc10901793b7e1c28edb1dbe1d2a8cec5cd016e074a8cdcedd0e8d262e1bc898aa33317743005197909e210a8cac5070b65464e093819ea32314047b4518f83de46361778392a2970dcc8a5518b8e9a46263478742a30f0edc20f51858d361d0a1fdc5010a650fc61f8802107f5460e3a68742a303042c05e517f80ae126c1d883f2a2fb170c2808534a2f721d47b151298d0644a28bcc28922ef06541b75175905621142ff86e30a2d45ce2de83cd092545c634b8742a2df140429c516d847e0c828b5c6c30ced45a62e280b722cf06540e8515d8b8a1bec2f484770b62457433b516587d214e28b1c7190aed458638c834ca2bf13fc29b515d8d46173c3a3515b90da217c334515989fe14d28abc8750e4945561f48614a2a708140d7515185120dba8a7c5cf0b6545362f48676a2970e041b151498b8a11dc2d851478b8e45160ca85b2a28720b428c514185de0e4289fc7fd104544f643a871ea27717b489cc5eb006944de28085b0a03f0c2c80f51359fb20e6a899c145064144c61be839aa25f0a2433c4fd39fa6) (q (ReplayFast.packedGroup 6 0xaa43d580a508021dd43d78252975b099c9494b998a5e4c142978cdc8eb706541b545478632380a195c16d1bad05f66e884311ba503165cc8bc7128e1d6c49c85470af21bf438f887d0f264b54450832b084e01bc0358cc10b4214b40be817f175a10a4062908f18010316214840107fe01ac30d930f0092304c36180c51879304e10b81d900d630fc36a8c1301fe099c5e540c580d61b0c36280c5181d2eb65e3894712721bf438f88731dba109c5d6930a99832f1c4a3875b1272151c2bc86fd0e3e21cc76e92d500de01ac5fc8bad8c361d1a3adc547178e0cac213900906564b542a38b9900d61d6c60b8429183a191c49983cb25fa24aa3adc32b0a8e2e642bc8bc7084e1684296875b261601ac3238933118a0c645f8822f04ce237c605869b219d1d6e2a38bc706564b545cc8429084e1684296806b255a051484788ad040a2f822a3d2d50656039407085470eb610c42198bad198224e497a85d900de4c5c74c4cc1884e0394069806f080633044988e39258613dc95384950d861bac33b8e3d0d4a25023adc54725aa0394070806f00d61d6c6208c03198224e497a85d899832f1c4a3861d0c362dee38f919b10e5151e96a8bc7128e01bc035892b0b0e33046018547185e10a41e58c3b205224ca2a3c06f178e251c495858700d63304601806d178a4b5403883c30e4a21d4439882b1dba146c27c86df0a8e24c42b9871916f61d2a814c6c30c8e4b0449c4cc1978e251c495858725aa109c2188bad205201bc98a4bad885a10c40378eb71c661b545d68cc0a5ab2f1c4a3807100de01ac97793191256161c96a8c351c6e3ad421b8ebf0daa2eb4735531997320cac989c07100d64ab45ee8205028a22b2977c32b00e201ac97784e1263214bc966875b26254c662708bc7128e01c4035892b0b0e4c6498992cca633109c804531786324c5697b88c4a5df0cac5e38947262a4bbc98b475b978e1d6a98bc42700e201bc0358e8b1c6a30cc80483aca62b109c07280d3004e006427b83f30a5e4b3498a858112624b0c38c871525794c5621380e501a613dc013801907e614bc966807100d64c4e61a8e8d075b0c641d69312a59b01c40378e37259a38d2989ce050876380a195c32b00e201ac5cc8ba4a62305b4670432b97320caa5d6c26b11892e6603e88c496f70ca447a43ad84d22312195cbc7075a01ac5d6832b0eb716344a3432b8a7a01ac5d5854d0aaa01ac5d5806f173601b45ca8b7b084e018445089470eb62ea45d184b9262a4c4c1958baf2622185c3628b9d00d601bc5cd88c50cb2099c3098b98a62322849888938a6270384069806b02024c4a98ac06d00d62e5407080d303b24c4e1088b96a62301ac0378b9b00da2e545bd8061065648545d743ad80d6109c5e392c50b3e2eaa195c61b05c2201c7d8840f00260eb41d58fa306560c9c38f86e910e533ce5d5842f17511d6e21380e501a613dc035806f173601b45ca8071174a01842d0859f0b9214f427f92ad0a722e5c24a84a103b22e9c5c28095097e03cc36a86c3173a2ebc679875b23cd4c3e213806b261e30ec3618c42a61f2f1c03585a10a5a423c18c8bf4a61b177c3418600a61701bc0358c0320122ff2984c5c926094c1e37786eb0ae54c1601180191dde052279ac6c11e6930e636690ce818b01b40358bc303b201bc600821704ce03fc0628bcb85a601843c28f8325760942062c06f00d63004169806d178601840628401097e094c61c87ad0ea604842d68bca8f6702443d95303a55a374a980d2ad1bad4bfe2d092fd8a5a423a97dc8150f594be62ee85fea5ef4bdc134826d1c721b5470952f79bd2381c13586d51be54bd638a92c2a5e717248ac52f18b76423a958c6d125614bbe24f908ea5db13dc953849f0da21d0a975c16d1b754ba60b68dc2a5cf3a2c742c42d1d0940a6013801920514b96038806d1a5205a4670516589fe17248b252e38df61d1a970c4770ced4b7e1088bdca5bb1a8405b84b2a5ab109c96a52db87023d7a96cc5cb1ff92f96072802717c94b5e1d48466a5ab2f1c2d052cf8b861d0a95ac02700321a6430783f49ad70384069821125692f9634c868f08fd2f1e07080d300d62f1c5f2873125a235ac10892cf086210a460b852f25694b3e3988d4e9ad7109c038806b004e00646b592cf183135ae213806b004e006421884291ad6305a969ce1118314b4632b8914a01f0054002900ea46b1a2c91a52cf886210dc32983f71d012e8e0388ba3086210dc6864ba380e201ac5d2842917454ad6036806b25694afe1e28f8aa577053c0a68f8a9c2310c421b8e809ad7194c1fb4d418ece200c2034d2fa06e028a66ec0270032183c1fb4be5a5760384069821119ba2f9403692bf1ad533765f2806b2576310261bc16d1bb1301627d851697cb23145f2817902e20384069821100da30dc6974be5980a2f1c038806d00d633741a98be5178210bc48a86511a812f9607080d3042201ac0b78c3717c930166028c37986e195c6a84c0580de01b40358c049bcf379c1368e10a59b01c4037806b085e10ec5ff52cb922a15ec49852c984ce09a460852c180e201ac621861b18691f463e883089aa34b1496192c0978f2f1c61b8d5101ca0384038806d25721762963cd3717ee05b46cc4d3f9a7e05b46d352c59262160c48a52c380e201b427f8572a583) (ReplayFast.packedGroup 6 0x74c61c8bd505a6100484a8245064a1c641648fa306a2077c8ed8bc8880301ac5ea806f17a201842008bce99df109c24c8bc7049e2f044a6852b08624ab4674c019084e009c1fa809f00d6184c61c8bcf059a2f5415488de89330394013801909324aa41fa4401842e0b4c1338ba508021dd40a790dc8ebf1d7c3924ccf864a0e52609c08f012a32125e3c0c502d22f1a495cd1d084e009c00c892b18252f1e062816b199d24ae038806d0ade4bcc2e78bc71256161c4a34cd18d3a3bba667c06b018a059c9568be2978303140998d6a894b009c00c84a51781093e956824e987f0aa40504c31864a4252609d17d07e52f963778678849f03141278be502664b925f2c0c502e6093a5e5c5cb07e52f0629583f297770e0461e4baf8ee602825d3c0e501a6109c27b8b9b8946423a5ccc2691be121e60d480f301450eb63778538849f0314035807100da2f0407080d302ce4b7a062c3ad049e21e4062842701ca034c27b873117320cae2d0859f0b9213fc29c40c590f20cac12780c500e201bc036806b00c200645cf8c1917f22eec60b84c503ce15241d286c30daa3a44604861b081e20345cd90a1172121e6195824f00e201ac43c8c19182e10a460e4879849e0cac43c83ad084e1cc42d09313049e0cac43c83ad0e62109c5d380c50b9e01c4036859f0b4214942bb8715175e01bc0358be508522ff45e58c3097cb01bc0358c01187e2f2e30d8938975f039407186bb0d1e41925d4c07100d62e8e5ed8be108522f725cdc08f05a603d43c3477985a61de2485c06d00d62efc2148bc290f301ac5d18ba88ef30b64603432b875a109c038806f12162e6c21b832b1c3633bc5cc8e3486571de4195890b075a109c5d7887900e22f2c5cc8ce09797039406986d109ee0384777820c90f3242c213807110f236f25d7c779084e242c1d681ff1a9e01c40368b9902da333a3bccb9b086e242c3bc4ba78a5a16823bcc06d00e235940b693008a8f1c542bb432b973610dc48580710ef22e9c19582170d96151a5d3c0710d9634523bccb9b086e093c03886cb25cd0cae5cd8437121601c436686cb1cd21de4038806d065635925d2c2a901491de607180e101a601c400c80250d961a3c34c869b0d7a2f9414a80bd1d7a3b047278779196d2e6e485824f17362e923bcc6610ef12e96038806d1abe4ab40b6817c973701c4127890b1d020eb468684271731242e218842d049e0eb4213806d1736242c5d2816d173235825d2cb9926052e6e213807100da4b9c6a6887925d52e6639892fe92174ac468748f989f21bc2127c3ad084e009c00c824f07e614bc1fa88c18c260c82127c42711820eb45cc824e906b01b403581dd03ce2eca3d5c16d1891093e41a88f9084e0314036824f0a924ac4668424f906a031447c84c5084e01bc036890b2562334467881e70f563174252849b094e346c1d490cf19f60254169826b01f6018440380771f622f2c2078011049e3e8a3d5c4272562120401c80f1173633ec0378cf101c6034c030830f0d8a0a7468f82e10f552e6e078803900de33c40308019004a09ac16984010f5633a414e86130489242e03584c500da2ea45ca890b092a12840f38ba7170a01ac0378b9b00c21b0c36a8baf173a479c7d89274929b109c782490b811e02545c2849b174d20d647c843100d603140368b950a921204262806b00da2e540f392ad172e04042738821106a174a47cc8c1075a03140388c1311f23454038806b174a01b4667931100e201ac5d2890b0e6201b466781e7097603f42138061129a1e1c41f85d30a7a167a66bc21704a1253606980710032023c04a809118b2344c66b81bb093602ea485c06f00e233bc16982e119f21b1468c48f991820eb42138027003214bc5cc83f291cf239c485894d11f2337613c8ed6986f1d843924c13884e23041d680c50b9e039406984f7093e125460985230b61304e07280d309ee127c95a87430e5e16825ccd0090e5e2e62460c8c1211e0eb4038806b182614bc5cf8cff08623402609c42711820eb466e89298e861cac2d048c1884e009c00c83ad0a5617141f9489f913e306421c8e80913f10cc2158c1687ff1bfc38f43ad875a0ffc06285cf0dc2109c07280d309ee127c44f92c500e201ac5d58d17085a344244fc3ff0e82109c1d680e501a613dc39f9308875b0ffc0628071182633cc44f8f9f075a4b3244fc5cf0dc2109c035889f259610cc217853f085624a42988c2c913f173c370806f00da40a42188e391ad20c642a48e0704d223021ffc0c50b9e1b84037806d00d630e48478c1319e60ffc7cf84c5186e304461d8bc51806040c1698549113e0c649388bf71f06085c1338251064a0ca48cd8c28986f173c3708d1c87ff173c370807100da0ffc9668c370876359473485411d2930de038806d1ace4ab461b43ff9826173c370806f00da131421984311c7235a4736831903ce152407d826b1c0e227c03b821725260ffc5e5519b81c603841c94e9584d6230268ec427258933ce0388cf31a3a345c21d8d149a3b10cc2188d1c99e701c40358cf31749304e0388c13233610cc2188e94a3373a3421d8e8aa053173c370806d00d62f142a489309f3f173c370807100da01ac61a8bc10a8224c26e8c21b1f4d330616c8f9e987b1d947b14c1380e201ac60c8c1f085e3072200c2d3042e)))) (q (q (ReplayFast.packedGroup 6 0x193432b8b2694df1a0c53746638bc21a94331533b822e0c3a5a3cb470d161a245394b4795221a345a34a6f8d0e1a1453753398c2a19541f95337a66e26dc2e08b30a66f16f42df89aca66b015405d533387060e6a998c2fb058d4cbe342868316794cb6342868316914cae08580baa653093c993cee50e4920be417851ea64b45d48ab5323877e17e2990c50f033a16ca98fc09f05994c7634480e4a2b71a148ad531b878e147a98cc3bd08fd4c5e7568ea708523a8298ac38906d14c4e2ef868326233c2c300530f85ee1b62985c7150c894c2604e8ed90a6614d41d8813d00694c160748392a607081497f530190ba211c929491f8032247a97fc3832509246e00c891aa5fb0bbc97ac1f507214bbe0888084a5db0f8488b44f389e603b2975c50900693fd67fa871ea24b1a0c89252e78e0e0e0c3a452e5905e212a941d283112d4b7e37786eb0ad94b7637d8de710b9456e2f0915aa5ab099c30f52cd806a4b2e28586f0a58b142c0ac9162a587423c25952c182061df295ad1d3183d4ac607382108ecb1d9438f466b8bc21a9433552ad843e1852328c6450ca21072954c0e300694a9e02e84b2a51b217c44c8748a50b44d476d528390ee3d8a93ac1eb01d949b6431917a9ec3449c7b052658df63b9a926c6f52499497611182ed053549563528afca49f3f9c3a4524d8d06177c8ad51e981fa499240cc4c310313b7e3838edea2130174884515d8d2645720c1c1e103051f060f087c0893303fc24c51e5821a02228f0c3a72505475e04792749013079c404489381fa224a688c0971a21253634a894ca38f044c87c4d518af235425d2c041174946f60f18188a3371a0c92a51658b8a493a8a6c4c723c9426e07b909aa28b0ba48eb513f83e2176288ec03f223909ee16d827aa2730404446488b8986222a444c4bf1111220e16e88829d2b171c74a4d6b8b8635aa67fc05d19fd30fe25b8c3e90f300fc43c51178b9a4b72885c695249943760f6815ea19304ac94650a181f64782845c2f5237941861c18f50a053171c8e3500f8256442a7cfc10f21911e0e08287829f17043c438486781e2219a797c691229924ae314892a91cb1a344724f0580a6422a774c2ed1dd13b067408ec101793c0e23f8033077a451414c4ec1803e008414a80eb08fd3af630d87509d2b06542da4e8181ae036414a803308fd39a626e8e4f85e203b26f8c4d90aa6447a6f3c8770e4135ae0ca8cf89acf087412e4d658b1e14ca6b0c22f0d1646626afc2e704c5353e42287b89a9b08741304d2b9082003c2034d2781f61d4680787509a3f086c936498b86e6262a68ec7190e2e108268cc099068a04ac89c86f09a2b0dbc15c8f229a270f341e58a009a2301ac0828f029a1f085c16f82509a1b041488b4d01809a084a67fc2b90c2633ee10f824499f314042d94cf383ee464a678c6f1202a33be2f9803496f71bec5bd4ce9875e424a61fc3a70906119a5e3c62d24fd2f0e1118f2e9733379c1358b989783043494a4bbf82563dfa5d6c6930bea11d433b4ba98d360c3a5d3c11304212e2604e806d068e3d9437883bf0069253614482c692571bac3778f6505ce097a11ac21704a208d43d387ac9217015c05c4835886a122c07b84b9074a20d49448fb1104a138a41ac4350916010c07b857f07a244fc27147a9812204840ef8f8a8f1315fc2c28b588e5f043c94a44a78112021c06c840180421072127c6890bfd039637e85dd24ba1c82062c6891dcd009630d928480330394069806d084e0314127802500321004219842d0862358c9768d68894b05cc696440180da01ac0998bc5085624ac5df401980da01ac012824f003210049568bb2880301b421380e501a610c425284f7080112962168431094a0384069806d0b9a129c1068d2a894f01b4956849f1a4d1296847843100da10069568d2a803303140b981ff004a093c0628133084e0394069806d00d6009c00c84a5170e06a425384f708020fcc456852b03a5129e062802500da01ac2528b87035207fc09988ad0b9a074a252c06b004a01b40378bb71782093c2138ba708022f0c25284b90e6230e44a38bb905a6129c035806d00de2edc213802700320fd43098bb504ce2312253c481114204040ff806120e220d40ed8c3c893306a461f440180da242c21684311ac108ce2e48538804b03140b48025178e03145e081670e62109c2cf8133084e039407080d30e62168427f85390b96172410684f7175104e627f85c30a71009606281670049047632383f6804b4ab45e38bc1004a0314398842700d605a45f085a10a56423a012c0c502ce0092022c2171759009612784b90862109c5e380c5023a2f04099806f00d600640128401255a2f445c48731094a30e42cf85a117aa144416981390902126c253916517be02541d48045179e091432c8743057a185c3608bd317ce198440c4045849e10c4035806f17a2040c25c80c5023a01148f49060827301ac0378bd101a6009c00c83f5017a02ec2fd8613053a06845e78045042e099c11987a90f1204e2200c24f178e2f044a68401255a14ac2188427004e006424c83f50c1e33a224cc09f09c2109c95a84ae88032f1c062824f17822534295803f084e0474099849919de12041f480f7013e023c25c8431084e01bc036806b0046006401287430e5e167c29e92ad17a2) (ReplayFast.packedGroup 6 0x161453b50d18ae643442b648d580322352a18c277285550be0ca85b6a85b10c43a8542b88ca19a2a14c0d701aa0e4aa13c3af084150960a291c8a8471bec9fd542187860392396c3cd0e59139e7ee84e6a82b19348f647cd8f9a0ada950c7050e0e2b3a82ad2a10e9140a640a88228e5b0f2c588449da82a41540c3872d032a0dbc5e19383044e0dac1be849d16e21bec5b78a870d0e1c7c43a887310b63b748d1874b16da173c8a38e9520521bb4771864f1e0d507e2e58534a45b16145b15055830e1cb424e8b711ebf162c5a94d8986ee0c0c9b04cef8e2a1bc4279c5f119dd125e34c83df20a9061ea0a818685ff4e1401a4187a45a2a2c3458b5709e61bd42c58a8b06ee2d5c4a1893f0df612740d083570e3e487c439887f0b7616f49e38edd0fee0654791836b06360df4a10839b07323d7c3a4859b03fe077410482ff0b9e13240e790710efe3a543cb8497030e3622916c4f30df648b4a0f858b14f1507ea0c941ea8430654283941706d64e0c1b7833923e5507e2c58a18a45b13cc37d81950b8e0dac1b7837d04ee48b2a0ec3d90a71506e02e83f5006609129fdc683045e4feaa0cc5df0d064d423b2c6fb0ec94c9e9938600a45b1c7c43a887310b63b748928f5f08ca48b2a0bc1952052175c8c65415828a0c840ca8f22a78b0ddc9e254138d064feaa08c58f22b1503e02e908489e713cc24e872d16e1503634c84b289e712745468377280a06541b5836f06fa09dc518822f060613cc1cc540b8f921fbaa04c5090be24dcaa03c5092361501634586831531500e7ee84e2a8031fe43b85221845648829ffc22b27ed481e9038724a6034c048f85221a4421c929fec10305ae1f3a53fc68b0d0629fa9fdc71f24433b9491053f9908a20ac9108fd70a3147261aa831ca0d70ddc83591c8a7ef0d5418d53f5879a0f2c58453f386a64f8a9f8c38307314fbe067883b0ba54fb61178a18a7cb08bc9f253eb860628629f4c0170986205c23353e78b2245629f2c30305614f8e0a2831c9faf04cc7eb53e18b9a4ed29e1c1ef06d54a3694691f0a76b1a648c151f18bbe1992740d1f12705127624e8e80a767171c0ca91470b6e4e2c9cb4e81832a0dbc7918e8106364e2c1a9918ca7633c2c92947cd8f9a213224ec195093a3c8c989c353063512763a685c70e86171c0ca836b231a4e2c0f785b5093a073a972c10d03a5483643685df2419485e126861e89e71fbc3e482b089db13b42794f038a3a4b949294d6b8b96065490b4b47832a4e9a537ca6f168d2d46562815316a123e637a93128e5b35ac0ca88f906d63c8c1be831b1e0633443968b590c8e4eca47cc195276a0dac7918f030d3a18541f088f927624ab247cc1951e460c6c7818cd127061cb419093b50d3a18541f0900906d600cc9d886470d8210841aa93ab067223e49e152ad8b1215fc58d4f039ad606549564ec181b21762740c5c70b6a3c0c7608e8101d24e7a9e1c3210c2a04cc9e153df81d213da9eec3031da14ab634b865525594f6e2848ef2a7b304b40b044118a1210441e053d78a121bc29eac07d18854f4e42d93d19dba468a9e7c141279b090c19053cba77a015c0e853c9866a0da28c6c36f231a0daa9e3cb570b7a2d02182c30505fe033a9e2c30325494f0e1e1851aa783135423f52ad86de0dac17792aca77f087c9cd474f8e9e1fec1e94ac195821a343428a4695832b043438a3ea77b07340e8810701794ab695682952777007c01983f2a773179c8d753b7a76e1a143438a6ca76f2d043468a8a986f1624592451b986e146a9dac5ed27054ece1c78b550d4a2d5a9d8d0290a0e175c3788719231a0dba9d7c30307314eb6561858715654eae5928b7516ce2dcc20186a51d894ea6267846f09514e5e26a85d88b0316049d493968b032d3c5ac858116254ea62be858716354e5e592857b16cd35ae7fe85cb0a0235ac0ca85b709aa4e5a9d2c59f0a653ff67fe85cb271d3ff62e593a509fe3ff29d3d39d06d607bc0e653a58caa172c2cf81450a750db604c809b06d94e8e2c2858d16354e860698034a1db0264876539f8422073a9cec1cd03a2041c108539b85ca0a529ccc6ff0e022b229cbc3e9272b0ec423f53938bda1bc28d1c5e10d4a468c8ec5391a7221a143438a74a7232a643468b4ca71f1a5c8c152a3a5461d229c6c4ff0b2214ca9c5c1fd06d54e260728a94a70f273c3458976a70b1c5c2f986f0a7031bbc3769380a7070dbc1b582ef05294e0612d8644a6ff0f0c8e5537d9dca1c7a9bdc3b126f3016c1fa5377a5ba198a9bac6f3243d4dce38a86f0a6e31a0c3438972a6df0e1c1b4536d939617045a1536b81fe01127aacf5507354da62e0895aa6cf2cf42e089c4a6cb170c280936380ba016429c536187063bd29afc3031de93e0635286631f024762956d2ad05294d7635182fb0db1472e34191cb24a53d863418f610cc54ca61e49328a4631a2c431484b8796466c918884aa6b7097432252ad8bda4ab29acc8470fe14d5e02e83f6a6ab1a943818746a6a70f348ba5351845e3b9a9a7c4f1222d49be38c926ea69b0114626482f905e212a9a5c5bd10d944c60ff9130a693177437e8ee69ebb0df47ae53478e2e0d3a36bc1130dae0c3a9a2c09f036d1e56418879502fd4d0e1be8368a683161c76d533f840a3fb299ec6fd0e412a5e3318a96964f)) (q (ReplayFast.packedGroup 6 0x27c115805504762aac779813b23f6064c287818b039a02b4108527385ee1aea7e0c5c724e53a8e26c841e9cdf3fa411a86970bd2185402a8ac108ee02f406b85e90b8e1a5c11d874305261b0433c418b831639bc0e64aab91aa006445d8303155539be0f681309c771854583c5ed279e4b8a582c37307020e6a56ec5a11d5e39bc3a28e70958317a434b8f2f0cfa087c7c242a39fd208d432386970bd618542e3908f0e861b0436989fd0aca1434151858124b230dc2e38f631d9621d42e787e1289a16cc232818115820e3c9d68b0715b70dcc7e542a3804202f484682a2952f0dd47e5456588e612a2151c50d0b8e0084115804b013e02f406a80d9020e4ba40c081bd1f820a8c9c894570aca51342328adb152e2c145768ea2952f0dcc7e587e50f96217c5ba8e3b152d2b6e56e8f8115b5159628685d90b5a15941e042a38df63d8c5bd887510fe173c3f087f7289a1194560838f05461ce45838fcb06c62b5413c8a4295830e0c1c08ac115524ddc5534fc1863a16843788719067e17647378eaf07021d147388b009d5f30a46e7816d1ab938ee13c82b493fb11f479748199f820d2232ec68726ed0a8e379865d06ee206490f93af0d0e0a8c1b189fc8cbb1bcc71d83731f960d8c90f865d148d39be6f08eaf072e39ba974c1cd06321684a2f5273a11e12a27f4cfe90162025c93985ed047e4b8e190813b288a00d28fdc5c723f549ce34b823525c53a6673d8e990e8a3a6a8fdc50f032647ec9e085b6a3f7171ca2685b308fe064c7864fe9846a1a5c2f592e29ce3378c7388397071d37be1c68d4d0e360be407685d715cf063c2d9423595ce0f741f485cb046a025c7f491fb01a605148998def1de53fa6573823f226537be0c893a695cf45fc11a8ae7093a37bc7974df79aa64ba460f4def8d2e184ca30906495cf015c05b83f3046a184c18d8321202a06f41b5833906a908d6323823495572aac3928b2495570ddc43a887f0f921fdc15b86871fd22b9a4ffc381153520661bb881928ae0e643f787ed0f921f8476e82b715561a1c5828fcb15b920661bb871f10ea21fc3e487f7056e0e649f8868707022aa21d9c661103108d611a829d00ae1a5c1d981090da649ca1d9c613226637bc11a945b186e08d46f7945b123e45fc85286130c12015c02580970d2e0c842d0813b039206f46fb906506aa0ecc01a8229066a4c241c08b0515d24f544ff43b3a2fe0ecaa2dd17f0c26516c2c08321039206f482b5281875e4a02a2dd17f0c26182402b83c3012e0c842d09445026604ec0e481bd1bee0d541d9803504520cf419a8f65261213e41c0851b15dd0ece1d985b69bdf45fc3098609046a0a7402b86971bde00cc1f983210b9a06f48328f2f052e039c07590590b69278e1c189e29bdf1a5c14c8f851e5d2fbea2d8bef1bde3792a34c303055d4c267308dff053e392a925c34f221704b43784df79cae37dc14f8e46a03715342aa8f08846b442c02b8235021202f434b86d31ddd3e1633e86b305252f2e09d8034846b184c98482351796184c304910b0d2e44cc7c283db27ee235402b83c3012e0c6c1909465026604ec01a8229067a3d9427c8a8d0a3629e27c2cecd00ae47ec06a80d924ee1b6439f924a9d9b015c80d4e3d81d2107a71dca570d4a29626c5c55d0aa21bc211acbcb0c26182488580570d2e0a5c06b80bd22aa015c14b80d7017a12842e682ef01d6435c17882cf01ce0a6410a8bc30c26012c2fd831b064206f4804905906aa0c94a328e3b1b161d146ff8e2d18523984133803b0469362e7058e7118863ac47648e3d1d9a362c081826d09823e125e5c60922161a5c797867d0d821acc7778bcaa8cb50d461b4bcb852600cc02b8bcaa8b75194a2d5467899e13da885c23f221522ee00c88baa8870bd412f542d8b162c4a885d10b261344cc8bf50cf8d2e433a885d13322161a5ca3090cf28c2015c05b83f300660b1c14d80e701d6015c05b924b87e60ecc1d78f2724961764a26524b8b420c840de9059249605742b74c37986e2d627f3c1930b6d3b3e1c083730e963f9c1b14b7b96f630f41c08b069d973d8c61e887307020e0c76e8aa926aa2a9a583d25515fd2c1658386a5160938ee7678e091cde3b1c7618e3b18823b2c261861b04ce03eca16510b80ae02dca2186970bd23cbc33c910b22fe0ec4143930924923c32a32c26d04ce2fe2a27c37f06e64a12984d17f0156015c04b9309288b006448a53098a02172c0769309031e14bca2785b2a8871a5ca22946528852f2e5e58742a8cb1a5c178829b00660fcc36090eaa8c71c649655445a88a1a5436086c50e86518c57b52838b9e4a0aa31c2bd28c307241904af7847e0b32576caf715da0f1c574522f816e48ba927c38106e6493c1b14aa187022a82555d2e715561c0c56d4aaba5ce2aac3a4545f9cf6395c1cb8dc2a8bb0e0476a545b9c1e37bc604545980b640541f9545787062aae1c08aaaa8ab1f6444b545382521bc2950c6fb254151460f78390a89f07c40e6510f8b9a443aa26c5c70b61512e2e39182a8930c44a23c24d1e51511634a823f28871b1416347c184361f02a20ca31049a2dcaa1fc50f0b6550f61c0838ea5c708fc30a5283a5064b8aa1dc3831ed950e637d91caa86f0e0c1c754358b16163452f54338b16163458b4a618b0a16345304a778b16) (q (ReplayFast.packedGroup 6 0x604a32858b28662bbc4fec279229511e67b1887f0fee21cc76e85810bd2141c9049259275a4ebc1c190610d4639bc2e789fd228e11e41904c978d6651b436c4b9f84f20ac2576c69725852b766658bd7256e2e7a21ec07d08792b0613b818106c5009e013891f8b8e08d40a281d103a607ac95585c7046a051447790ed22663f4c77948ef87ba140c29c48e78d5e19e2013c647004d197638a92ca804f171c11a86970cba4b0c01346db813200d2013c235004e247c5468b7b2722197424e85c70d2e2b049bb85a10e861b4c473831906ee07440e9818103fe23bc5768381160a41ac3f786db0fc20d82477c8ef1c992b0624e86970c2a17b4560465d923e009c56e85c7046a1a5c30990650c1219748c385a106360d54a3793aa95bb1a5c11a85c7004e247c546849d0c2618245838ac185321d0c36985a118f9247e013891f0b8e08d434b85e90e86325c56e86150d822b0404e89fc95bb325c2e38235194211dc56e4ca1a79e0fcc1d88ac11ce1325e65982350b8e4f3c6f686970e8617a46488c9707b63282659c09901360dba650c3f307621b047974c978c2a1b044fe4c91a79e17a434b80350522419433c4b7b96b216f45a14b078d2e334a579ceb91d412b7634b9472923738fc91b8dea88f317a423c8e7091df399c1508cb291cf391c72b82a1194111e634b861500b6325a013c6970b8e08d401384790c2612c4721849d26ee41942d088e70632495c7498e871c8e328474d8c1f211e122433091d3161d239e11a85c70d2e009c23c8613096208ec30582430c8e390c87681d103a607ac473944524f224642ec88ee91cf08ec121872510ea1f8424e8ecb0b9e239c477c8ef006247ea477cef30a1a5132473c91b11de1a944734479804e171c11a869708f2197684784ae88f31a5c32385c7004e390c11a93cf064211e430a85eb160e026428dc0d101b64e7a23cc49d28b21bb4a2685cf16f5009e2e382350d2e009c23c8613258511e601386471c86433c2e382350d2e0c8418d813b24ae0d543a1908f0d8212cc1e1860908de51bc23c85ad192111e624e813308ca1c9443f87f708f207fc0dc85b309f2146c5828af515e619745274479839e16bc0c786f102be0ce456e4027846a171c7218fc1048608ec99c83bd004e182c04e8647093a1a5c23c87430d8234642e785ad1d96073c48c913e9a33168411d8243093a16cc75d831924ae06e474c8df71a320e3275dc1d303fe1274392887f0fee2c1452983771fda51dc75d533988fe3f4c7864fc1813a3f042f593cf160d460604e91809c87171c34b87430d823cbc23b85e90d2e171c3a186c10cf2026c79782351c863f0411d829301c627f67e989fd1de53f069e78c969c8717a434b85c70e861b0433c809b0e4a21fc3fb823505224f3c6f689fd032a00d41b5837d1cdd37b60c8813b03a1325e34b8fc1267131f663e8e43192e0a946f94c918d2e12cc304946f227e073a63ecc7d053e0aa46484c7d98fa0a846f6547984ee452a764c383070228ea763cec91d8d0d861c083609c131d14704547793e616f44fa5475899e1762764cec90e8a3aaaa39cf2f0d8612baa38c0d101ba0c3a7e9c13b0326074275dc6fb0de63f4c3438afe9d733ae43a28ebaa87f064ca1f546f8a0e49629cbc0eb272d51b617282eb0cf1433e2e390cea8d70b94149546984f20d7aa30c051010d4f7e06a93dea8b70df41c7543783e6057a9edce5119320aa46fa53d586720daa9d7d43727594e9e181827491df247c00c838f070623ba7c4c0e71f112c1e34b8b07267146e684691b8a74305b46a9539781b20c3a84dc04321354dde10f8298a5d31a5c2f486c50cf146061d880349fb72b8c2c38aee9f830ec430a4e719e5e1a5c2f48f8519a7007c0199338894b12946728bab02da334a6a8ca19049a2d52252ccd1094a2f12668c16702d22f8a46ac2ef05350a8e330827c846b08d415185cb028a14e429d84ff0b3d22ee1a7834b03f2057a151c2a30d2e334411a93cf012e235445d823f0c2a0c8437585eb0bda04ec6a8803499a3070c0e381bb274d22ee46a8c370d2e08d4151849d0bd2185446a8581279e025c7b188750f9222ec05e80d301aa24648c681bd239124669749258917708ec1158697093a17a49e78097013e33443608679175a09dc45d8ef303223f0246ac2a3279e1a5c11a8647012e23548bc823f0c2a37bc19085eb0bda0aec140813b038600d478685a11236006448f89190d761a9473848d5854606547ed48bb91aa22ec7f4c37728d13f6e1518fdb0386071c9d34fdb8d2e08d4151849d0bd218541b7836b05de3f6c0259181123e3fa4360929aa5d3518c9ed51818d2e08d4151849d0bd218541b7836b05de3f6c1be804b0e4a21fc3fb8e6f1fd21a8c1c74fe9847617a49e78697012e3cbc7e080bd230250a436c873f0b42073409d83191de637dc1de90a69f8317345d68bcb039939be46a88bb1c770ddc9d74def858e0dbc36981c10e852aae179825e8dc34e5c2db42a385463fa411a80970d2e39bc55585790b0238ec02a823b053237bc2e386970e86141c11a86470c161b0436992590dc137be04b91fb274202f2370c38d1a9a0be404b80ad1f82499c8c386e10b9e175c765891f01d91b8628385c70ada1b846f752e3a30e4f042b64aab9cde0a8c7f48235012e1a5c71d85c7012e) (ReplayFast.packedGroup 6 0x421e00f9086817f014c05f549b86ee0e62733c4371ccd52662e483e90a65525ea3180349d33137474c549588ee3a52905c3850e0209bc9058f62a9270f1c2de86892649524626e84d522354e2e0fb938a84df0934137548f81f6523a70ac2dd05b20b4470a548f81fe040c5f0548d83be075c5d94db581fa03e46da519ba336161c9be548b80b614caa44c38506220d7a473c5ef11cd521e3d687a70461521609381290b65520e2e585389acb13fc6b254818d5e446aa3fc6ed06953af62638ebca8fb03c403f547b83b604043c3547985e20a6aa3bc4cd08453f3676b837f1f9914ee2e4853aa7431bdc2df8862a3a700840424e9798ae313462c84c7042e0e9421591d29a93198448e4bb99d2e05e49d04bb5976a05e40b68d48976b51dc5dc48df976a05e446f547782de30425dacbf702de2ed2a39c02d07e944060fa8367220151660ed8764a89b088c81754458c521bc2a1fc44119d14e562659394a86f11942d8542f803a50baa19c031003a1a4c34883f49bef07dc0cf4b9d83f6058a48ac9151bee2e7265bc4bd098e32daa17c03107e94f5e25e82a927f92006400877aa1ef044487b53cf9302256c12689c6a75f3edc15d8228a75b088c176825ca757035c77e4b47968e098c09680e702b94e7e0959436a723134c1db8424a6a3003c00a8fa6a67310bc271533387624f02482c69112094bc639e82c6a5a311dc89052cb824a058295ec2f504c51f460fc816281c3162c070476181f61f4403f43ff8ec20ffa95bc4b709c9481e27d857d240d1d1e37e86a50e8d1e563ca851ea5570de499952a98ba606143cb8836a52f1724259525390aa226290fc47d0b6148362858572a1cb13c434c901f248e445c05b83e3059a087c01a507f8de617041bc921e9e1701748c04def8dea48326b7c57d25521c9269ec06d06d604ac01a4d2785a6349a69bc7071ade3d425a6cb790d122d3267cc28f05021272664c10309c91e0603187808d7f0dac36486bf05e219cc26b829b00663d1c23f4b479eca098245ac09b012e0b1445a49478c6a435a4a0c4b90a864a2249cc09b05da03b2499c4bf0752101a498c2970526089c33b492383ce41fa28ac3a5085614541e8491582e605b466449058bd219e247ac5c319f1237e0b68d36918b03ec03f48ad8bde44ba450ce7f0c3639d22e8c5c7168d0c4e339847e84df0c4419740e39e16093a070c5bf19a901865fc861b183100664628061128e00649684061a4a624e446f806105f61bf4390887f0fee21d442d869b0032245432a89330bba038447a86a50732250439b837906e63b9c456890504560a246f782ca81c30e3c1be8381120a0da413b828923e22502030c019122a1954499925312721bf43908875108a177495b806101c24c3430180c512820f0c49184f11e590386038806b04ce09a494b40618626006448a86551266237c92989390dfa1c844398edd10f621543de85dd114201bc03680610c3e188426388f501c21aac352874b1282173c4a692ab045624c477380c504de17442a48737060e43948388d3c81c3494c49c88df0032245432a89330dfa1c8443d88550bba187c47a887f0fee038c070806f00da01ac482837307360e445fd816d1a75439600c89150caa24cc92989390dfa1c8443b86f309e2248c34492f10ead23d61be88f50702241247ac3690d4a0a244a0431391ea0e0c92989390dfa1c7439088730faa23d495e887b10aa006448a865512661774310861f098e21d43de8845114201bc035832f065a0c4c872822b06aa2fba872c60304e209bc1d2803d06020c1c87252bb86220dfc19752b78032245432a893311be494c49c86fd0e4221d4351869b256225041c7837d070244b448252b18d06211442d919923e208ac13b82c691bf494c49c8019122a195449985dd0dfa237c3459350a55701b4038850722c54aa643a882b1809494e00c864f122944be34a912e8c831a6c36482cc89331904a21403f807e12627e9c5c71fa5239e34788e6a21f02dc88752378b8e50ba8f8c68323e1125e2e48496a4631a0c92951558d3a4552688c1fd1a212e9607a8ba4a2cb1a4c8b2511d81e644728f3c5c7287d0fee2e183faa1bb049486e50e580ca4aea3aac1e121c912b60488754895712b43a084aa9f5f186c8f38faf04a9474e30d8fab004944d60278f58a1db1bd491850cf8dea218a832c22b24913f0602d8f2702913b2e026808487e7016c1f94ebb8456181a74dd1350e413a6617591d49d2719e477486448a37026404b851a9ce3025c04e84b09cdf026404e85b69caf0564726c5731d4615c2723c159069d390e26092d69c170ce437843b387520eca6f5c5c71bd5382606e92a89bef05cc0b38bb88c7f18fc3784deba89a16dc88981f701d934669d68ad6846b37fc7048e0a804f009c11a8697047e0b34369929a99a71b3c2574ccb81ae4ac2650ce1704d23052583c5ed160d324601a819106d50f0628483c095db1c649eb491f85960b34185829a8db70dac0f7918c88f3074c0e7813b0db5009e48f8027186e11e401385c7046a3d8c43a887f0fc21fdc65094451ec621fc3fb88750fc21a5c2f48aed07b632447ed8381160a0e3c0ff86a3039e19e40c09478992337b46598c9088f3009c61b80270b8e08d47b1887510fe1f843fb84791943127465081ff160a3f6a650c49d039e))))) (q (q (q (ReplayFast.packedGroup 6 0x559626885d8aac70cccab0c4b9096e12f462c8c5b18c618b49c8555f84d25576629833b189946ce80a91b2aab70794629833b1889554eaa89552aaaf07540ec81d7188a311c2ab812b02bd554e0808069096e0254aab8c51289a554c412880703ba07640eb8c61188a311c09595171f1a317aaabd55718c244348e18c57021e040425b872f1dfa317c00e9339104a3ec449989410a7a3114aacc1fb02bd555e88691c3020212dc27188251f6224cc29f872f18bd554e7d889330a7a554c0ec81d7188a4e7c6235553a89a01a404a84b702021dfc40a88411042554c0809555aa2e317aaa9cf79187e315a9a6d1a70c2e18d49a6544d859e0b4416982d7189e3134a268c62aaa310a462b8051084e021a819c267042e0b4c25c80690206036426e84d718c2316c04a90331892077442088212aa210a477c8c56aaa312e42718ef9238540ce04a84b900d25504819880b1f623e0c403825103ce078c1928c45222a311aaa6d54118a2040c136803b00fe1dbc414954caa9f3144136810305ae47fc184829f189d553625a9542a0bf04341998b852a8209b401d95449dff059462247a9843a0c821cad0df189a0b4c086806917823be462f8c57074a410477f8089189600dc22f821704ce317425c810312821ea4402880b188e1e9c7c18251064a0ca462a905f072a313a86fd05d18c60bd4317825f003e3bfa82ec6a321be3114aa6905d18a155368868c57098e020c5e08c5f2512202c7c1810d207e022477e8c4b003e5534173864f04bd553662682e10c36085c12b832918aa55260f78ba6a0bb043477c8c570106131c5e0808918be109c22f928920ba317286fc10d2a92437c62e554983da55245d38c50aa9701ac80e9023189a220c627554998c6131c041810d1df2315c1d29541080e41767d888252a8540ce49980838a7a020c62281ed2065020e29e810d0a86152462f8c610106118482e85992a8f172c8b7554581fa01faaa1c10309d15506218842f08522e1462f808318ad204e08188131042131c21884e8aa7f0cec62947c785ba1f1aa9ec2e5061e54ee15c8320aa730cd4629408b87520e9c62c8c57088e022a6e8c0931ba13eae133826b18962e147d4c5751f5231722bac61b098e040ca9a8b851f8a410462f8c492a2e10bc4128fb1081210341d485750a7e316c7d58c60aa6f186c2638fb10f5e102400a8024aa6b040c170826b2a6710c475e5395892a4e52a98c49518ad54be32d86acaa5b2efc6294f87800600347c34fab83ae16b46234f9f83aa16b462381e103be315462282f306820e4a2bac00f05ae040c25c80690ae932de41484e897d72fac624902b0256311c0f08c552852463a5f5c1d7201e311a441d4ed084e443462b845108be316465b861b074a3eac8868c57021e024c17080670c36220c26383a5064a3b846248c531f3e3154044842708be10245f58c5caa57159ca94c74518c1485630d83a5098e103a82fc21920bd18ae3159214aa4f11145e34eb7aa4e30bc2188eb6aa4f10a42168c3a986f30dca16c58d2859549618d831d2a4701640a45521870227d2552c38307022a92553c38307022a9a699c5590a9e1bc2663cdc317ae05c46914c698bba1882632c17102ee05e466342a598ca0a9414f8c6898cb31941508d32aa3f15ac378551d8e3215c2573c5c715cd546e2e684a89a37546c68d848918b9546e245848318b541de07e90772a1554663228658aa2f12e421784e8aa2b008420f551389922102a88c4832a161984a87c823102a11a2a86c3251105542e24192b6aa1347fc8fe82caaa0f004c20355059abe4eb447355039b3e34e40b68bf8aa030dbc0fa8368a9ff1a3443154fd87020e0c55154fb840a256aa7cc70320a953de91180eca9eb097c1a849b582223b2a4ced4f5136a16244ce54f58b0615fc4cd49ff870627fa15ac68d056953ce1bc8373130d06b60d69244a9e31a2452e54ef86ee0de44b454ed821e0222a75c5bf0b822cd2a74c4ff26e5539e27d857d0a31539634e94e49e773b6c79d8ed6916322c42df892ca9cb17241f48e70a9c70f946b250bf812e026c85f54e18e761fdc58254df812e026c7f254dd812e026c39e82caa9b71a84777527d813a026c93e52139b7205b46a54bed812e02640e580db01a208425c7c0dd01b6536a5c6c0970136484a5c5cb8d17da2e2c14f8b8e97db0a841528beca9b732cc1c854d9813a026c85154d78a5e0fda603cfb108112fae406947a971b2e345f582a9180d53568c390e1095d460e34d9182875b17241f483ad22a9534e34285c110c553464c785bf15dd533e018850d224253366fb85b0a6fb4df491854cba9920a141b454c9806a06741b554c78b82263aa62c289298706741b754c18136027485254bf85122534a5ec2cb021202ea82ac38120aa2c12a5dc31b063a0164a5454b9879a48c2772cee50c0552de2e79148a96b1884196876310ad52ce16982528ff7200c3fd4d2f81ee24cc2428d2ea963177490754af843e3c2a9d8c683276114563808e9a808f011c28a54ad8e2e0d42a55c6950bde19e2a54c2890522091290bc70b242d529e1638f5d06d14cc61b9837f1dae0e6413b9330a94b02ac16654a3845e4c32a50c5531e0d527e1a5834f03f2492c92d815ea93b08ac18d4cf3a24233cc2d84b9f86ea2e7a701c28506dd2fd65fa84331c05) (ReplayFast.packedGroup 6 0xb742638ee100d203f43c28f830f0e203421884010eb2566c2068c450a7a4174626950d02c53b8603480fd0f0a3e0c3c3880d0862100430b88692b36103400a8c450a7a058c19282572ab924e62148fb485470b74151477d81063124aa98c5b09aa0274200877d18a2043c80e86c5189a186c631477d8c2e1df47e28c4b04ce3134044808701ae3b823bec0831892555c3be944d0c2e020c624955318b612e407e806900d624e49a68c4f24ee318c30d91ff189949de33992769273135404e84b900d210040768939189a186c63190bb27fb0e5c62a4939880224e417a8c4f18c6024c14f93fca69b024c14f87cea3a70444044504389c6208c40a8c3e910f020c62480ff2aae4d343becfc5189510063be8b850802109cada477d880256cc62e888718b203a421b8c5721ae18b4ace8c62880356cc62e8401097631840fd81f1188a3124ac295b318ba100425b8c5b097631844438c590efa317c22794a08efb56cc62e8401097631840fd8c4503e212660b78c48880356cc62e80fd0efa474c6249597170a100462a81f9188a56acad98c5d01fa221c62c8499189a075406a816f18be113c82194ed189601146284401ab66317407e877d2b2e2e14ad591d318921264626806703aa0b7c2008c4503f63fdc630440189323134ad98c5d01fa0b7c4438c59256614f42009590ab5756cc62e80fd110e316424c8c4d01d2025404880c318b6311c1db81f303ea07dc6228c5518c24acc29e8541083a113c62f5597a3a63124acb8091188e07ccad1559789323134ace8c632b560b4cacb55abab3a318cad98c5d01fa1df424c8c4d03aa40841359596ab43156c62251d3ab66317407e877d093231340ea808303d607bc5c28c4718aa024416f902104d6567462887a98d8a318a07ec0fd02021ea23bec617110e31643be8b8508a2221c62c80e901aa474c20f477d8c2e221c62c95b318ba1264626806703aa03a4ad595a1083e461c1d78c5b012a470c3be55ab8932313416f95aaab4356dcad055bba1ae315aadbc887089a3162443d5b318ba1264626806703aa221c62281f903e607ec0f68c55188e318462482df01220404adb8b8508623fdaadbd5b72b6956e621490b4ab6f56cc62e8887188a07cc623809103aa1264626806703da312408081f918aa0b7c0fd8c61084e3fda443c887189205b45c295b718be035494a4887ab66317425c8499189a020c0f581f103de2e146238c6118aa03f42a48886ab6f56cc62e84b9093231342a1816f1892020c0f581ef170a311c62a80fd110d56cead98b8508be56d606a8088ab5756ac62a55b3ab3a56c63618c62ab5f03ecad6c6d518a156ae0f781f92b4631227e6c3731f9956a68f9829aab4f03fc07d87a99892020c5c24499893254fc3d444998932569c6225539aa723152ad2c63504bd126624c8c632b3a2e1224cd5a501aa007c77e8499170a568e0b68c44893308741118c4f093231240f581ef188e0dc462a835b0d8a46d66278c4b18a20b1414f89d2880303a406a844f0802021224cc499188a035407391b5170a3bf400f953f04b946d624c8c4501ce56746318c532b460cec6b3449981ce56a419295a7170a56740b6807d18c63124ad181eb03e208748f691b518c2126430b8c59124615242628791101a1032ad4c0d501ce097400f821d1dfa2e14ace95a318c5569e0418c4901aa05bc044846118bd5696073902eab47312c1369596ab43317c8e0817903da3122aced59d02da31140fc8c5503f654a2acfc4c7099212f42618c5918c2317462d84492941567662481ef18aa07c4a94559b8a9210323d4c0e70f520972accc6d518b956269d68093189d557e192825ca3cb3bf45c250df89b610927b8c92b09720b9c07e843123ca437c01d8f70a3cb01a43b3876b1006102430b91ff04c6313c1a083470de23154ab381e903c231842d58c46a1bf10c407e84b900d20b9caa2939f188e024482e86170c5e10246318fb121be0d0462a82e303c2201a86fc25d005e058282ec2e723fa098caaf8c4a9ee3312c629833b1ee1412e089904aa08312dc1d384689d2f020c624810107fa109c230845918be315c74b9517043301241d28101097201a441288291f6225049448409188a14f429f861718c247fc0fd8c4f0126086416e80170f0e046cac481649dc3007c12f4bc1aa52318a1cac74518c5020e8f28c5920ba318cacb905d18c62f0462f808309721b0c62e4083821a3be462b90df189a4174631944d01064a241ca880b188a3e0c77083252081479622891e4a083410410b825104ce565e3628c50a0834104625559585ea318c07580e70e8a17646305593989256460b78c5eab1f0d6c0c4558d98c6105c3a28c610aa65632959c1e500ca0ca400588071f461ebc00882568017002c00692b2a527024c10d80452526312c1359043170956368be8c5f0c9a30daac5c085170956260ec81db2b0f31141a08c5486130b4414f8308ab0b05b45c25583821e2e14ac0c1130f5555fe0b6957d82ba3112abdc53d0a923bfa88ac1e703c607746228c47222a3122abcc56718c155de2258c5caaeb16b462d55738cb60a6aab8c04f1896099ca768c50aadf1144044556d88a218d48d4841eaad7006c04e80d118b6021422f8c5d08a2554c62c556980d6043c076556781260b6c403502785a60b646289027189d)) (q (ReplayFast.packedGroup 6 0x314c19b8bea88d712d40648c4d00ce04ac6238091018600740678785100e1e1c7cc8f83107a3ec440d863f18c611ac26984cb18b2317430d86bb002a00947d58c512a5e00bca9d82948d7712d406c840910d21aea235c12b188e024406184b50192313403380cf1f321e1c40d863f18c6201c7d880d9023600740178c5b08d60a6c1ab91bd18c213642678c5918ba186c1d4901108121aee5c28427010911ae62d84b50122030c03387871036196c79784b500620074236846b07520e9c2408c5918ae11141fa463f896a046c01784db09ba135c62c8c6118b646f41d4863e8ad7032462680670256311c04880c3023600bc1be81e10f86134481c8f990ad612d426d84dd09ae1e1c62c8c6118b6206c8de83a906b640bc236456b8f8604b431580290046100407690391f321f0c268812b188e07841be80c9189a04b408d8031005e43642b58c5b0f824a3cac78c4e8ad700c43e1856b21263164268812b188e024406181e101923134033812d0052008c20080ed21b21e1c40d83a90d76196c236456b8f8613440958c470122030c0f080c9189a019c018812d0052008c20080ed21b21e1c40d90391f320df408d802f18c2511462d91bd06b6313c94786710cb61bc423683a918b215ac86f5445988e1f0490ac47f0b8a16ca3e0c0670cb619cc3e08c4ea1b3436463084c50982316462d90f1a1be555ca8f50d98802424c62c84b918ba436425f8c5aa1b313d493086f10ad21762849c56721bd40e63e184d10256311c0f080c9189a019c048812d018600c4067909318c240e425c84b718b2316c2b390f1272140e6018812d0f8604ac62381e10122030c0648c4d00ce134406780290046100425a80ed2126318462e8333207231241cb8c50a12712ec2628c5921e255dc93f44d1804600a420080ef01fa03b42688c5c8f87008c014840118c61f0c07780fd01da31742679528a05f196c9478c4e8f87318c0958c4703c2032462680670122030c3e19027100e3ec4817853d2a56316430d9215229a103c62b8427002a3e9ca30807d170940bea9490270062436462c8c53173a0324626861b00ce04ac6238091018607843c28f8306fa04b400e802f064a0cfc68f82571f421bc462782171f564a3c6258c510bd252a48e750278256132426384c318c2316462d8f2127211f0e20087c30e2a1c5c0b147c398c604ac62381e106fa03246268067012204b4061811b005e1bc42f7928f189e086c1ad87c304fe198462d902f204e033a817c12b0062008c0148401096a132425e84c708fe318462e8c5909da3c8484947c382361f0c813cf9903110326a9f80c88c8718ec32186f08c7f11b41ab95728c7310040b1871528890326017825c8187030c167802f04ba030c0648c6305c654e2066c4312aa22e12064c0c3059e00bc81740c78c7218fa061c2cf004600a40178401189a0b4c16c8c51189e030c063901f0529031e62682d9189e0b7c62a80c706ce00c40148023003a030c1708c63005e19c40648c6121ea142c96685690261032662682d9189e0b84631867318b6196c16f8c55018e0d9c623835705a631442008029059e030cab48b8500464514624902718ba0334064811b237a1e7c40d883f08da11ac2e983a9238614f462c911f0f3305e462f40c7989a100416f8c5505b2450462740c3989a0b7c62a82cf08020e441708c6309ae316c26d8c59075213746308023204e317416c8c4f05a6314416f8c55019a031c061811b06ae0d9c62391bd0f321e7c40d846d187e196c62b8d151896085c00b803b221a2e12813c2e118c610042689026aabb19c4378555789ae19bc8ca552d83d22fac19b8c54a00b4014aa1550f83ce078c0f48c45188e54b462a550d8802057a82ec0630af212ec07e84011082208482e91c1076e134c9f7853d084a54340b186270a1e46baa86c06301fa10049f785412a0f057c6225381a70208946998c5f044600cc00f9507083e11445c285071eca15ac8e04d1b897a138462d8d1b20ba19841d3950eaa0f318c62780d909a6104c62d867f0cc2562ca3dc43b16454e0601984252722437c21084b518b6318c9c08c4d0446313c3308451088a2e1462b91c3074e543c4475381896a4e027fbc1dd1fed4e062138451088a2e1462b91c3074e00f444791e9104609a440a8c4b08d2087c95bc661189d49de22590929ee34e049c24ee1989a18bc8ff4c07897a0b8c4034b8998aa076c624811318aa076c62484010421231613588c4843331642138b890c2e186c626846123fa317c625821922712e2662c83a50972109c2048fb1104a44e202fcc5718b20e9425c8069013a109c07e840109aa1b146318ee11892017c035810f2ad2407481182e9189a313c62a861b03b6301cab3405f813a13543628c631dc2312462c8c57084e13842008b8508c63dc430b861b189a47f4173901d00be357c12f802f2b0616a45c48c449ee30e9425c8069081205b44068c53188a155c7b88b9d273e313419b8c4705c23154048947aa0bb03f42708c5b1a364ada7dac4db08020bacab4801b1f151df607e806708c23de462b877d0852318445e8ff69e270bdc20083928eb31d640ee8c491dc310045d34759886203f4263806905ba024c06788410f0e3c4c3b3880d1dc21d6430d8c4d23fa357c6258325007601fc82e8c450a92541c49147598126) (q (ReplayFast.packedGroup 6 0x313c62a83290116248a268c65f18a20bac26886bb83c2311c0178093012a313c35d8c5a89a3197c62882eb09a2009462281e7019e31642a480c302363e8c19283291e26315232fc025188a007432f8b85010631243e0c16f1e3a317a3cec67328f11e3e30d8fab0c85197ead38025188a079c0678c590a92078462380c3005e09ac321861b18c6197c0498095189e316c17886bb8ce6067414d465f804a311406181e718a6033c62c854902363e8c61891c08c87448c9a8840e8c7f3f145c2463d98ba044403cc33300f109d603e82748c6f033c62c8025188a046c0118029080203bc07e80ed18ba133c2658c611012316a0f0c181004a04b62878130819f07840128c45029e009462281e10c7a31341948c550c6e2e14067812d0c2e0c94061840107260ba41778c51189e569c1358dd08c7b18d4096463788a2007404340cf804a311400e8637170a033c0434637896a04b40f08325004a3114018801d004600a40178401238205b4acf8c4918c6422c31e8637189a0ca462a82f701da4b34ab1446b897a18b4631441598aa46dc6274163804a31140118029080242f408b8c55203a0ca4626412d8062058c20f8025188a04b40678b84825b00c40b1812d083d058e0f08325004a311400e802f01d603641328c4d065231540b18085231e01e20f0c025188a0194061811b0062078425a84d909a613346308c5b18ba079c04a80fd0f0e3e8c414853d0a82317c20a8421084e110ca858c56882b078426c8c61004a311425a81e7099a317407e811b0186134c62d80951f46150462f853d082a314c398859e83c300740f0846b18ba18fc9778b848c7f11ac62e8025188a100431cc16d0c3b3ef4624446b8062078420e8025188a1874630855318be12642358b848933020c24c461d81fa00c40f0841f0c2e1074285853d004a3114061811b03ce12ec7d1800b0c863132096c025025915ae2b5807e8c3309ac462856b800a0942235c0250717154c8e041e1804a058e62280cf170a04b622691c0819f020c227959281171e3c68f40798f562e12022c4d909b62f02012c0c3023600c4095812d188e024404581e1004a318c17582f705e20bd46288c55189e3134ad3835b00ce011403c8c59212631848788c5b237a13047c740798116009463182f5189a01e41788c4f003a035c1758c5106b23ddc1928401019e058a0c4c2111891033e045802518c60bd462682f1189e086c061801d01ae0bac628835900ce04ac62382f718aa0d6cad3837103c20244096811b005e46d40c4879d1f323fe4067827b098a0a7463082450ad242721acc26b23c901e6045802518c604ac62382f718aa0bc4627835b03c2046c1ac87ac808b0094631812d0c5500960f0808b0256311c048812d0186011462882e70716009403c8f0f18b101e66268067098e1dfc07e9598804b0e2c3d6808b008a31441738c4d00ce04ac62382e5189e086c0f080910186409c3bf846b18b200944418079170911ae045804518a204ac1748c5501d600c42128f212a510e2e0958c470116011462882e918aa0b94627835b03c2046c1acc797031101160228c4d18a604b4017833b0c720982022c08b01ae0074022826b1f562e144388c58808b569c0f0808b01d604ac6238091018600c41ac8c6109920e2c5c2804518b211ac30b8451083d11ae0418c492b4e374462782ef27f90116ad3861b008a3ea4625438b83c2019c0958c470122030c4038fb10f0a3e0c200838b18b2186c0128fa1002a0c94207853d02c50e2e0f0812b188e0244061808b01d604b4018835d084e3c421aed0210f02185c01e95ba86b300c41ac84bd098e317462c856724ed0d6603395a703c2022c0958c47012204b406180310f0a3e0c1ac8c5506ba2e14041839718910d760f080670256311c04880c3100e022c075803108020d7462c861b2a6e3e84219832520fa317a1aec567084a107430b842720410d6607582ef189e086c012835918b1078604580eb01ae04ac623812d018600c401180290182078c0eb81e118c2312462a90bb010645141798c63170a3144626826b06b2316475e9535084e10b462e8c5728ce125489043598ace3c3c21240c9aa823af45c2408b8052008c200808b01da15ac62a8c53066e50a2045c56b18aa032462680670256311c04880c3023600740148b7d01b212d431f846b189e1f040458c590716318c7e484dd09ae31746308c5b03c603341d480cf100e1e1c7cc8fb1103646f40c286bb126611b4233835906ba186430e865e87173eac6288c5306de0e2a045c7c10192313431f846b189e086c25a80d90ad63154033812b188e0244061811b09b2134c26d8c6118b6318c0f186610f0e416c40d83571116022c5c2826b18a60e2c62847c1825604b43e08c5909b2134c2dc47c18f8231740648c4d0c7e11ac627821b096a019c0958c470122030c08d8b7d205e318c26e84d718c2316c0f180cd0752033c40387871f4e3e647d8881b0c3218748de8185126611b4233835906ba197e2a2865f1dd940be10d84b50256311c061801d004a186c3da8dd1101a078c35d8c6107521f0e26a8c5a8f8318fc2358c4f096a03642b58c55019231340958c47018600a42668fc9099e31646318c610c36078c6e8463f81fa317431f95af170918fe07e8c5d0106312407f90fb18a111ae2b58c5508d6) (ReplayFast.packedGroup 6 0x20246318c6109aa552a3c5c0831892316caa9878b18b120262b58c51221a315c0418c492ad61e4420087c118c62024228855b1f160edc62f956d086a281cab88c4c901315ac628910d18ae043c0418c49043202223e0c4d705d655a23c8c0232a191e2e2b58c51021e55ba2bac051213115ae62980831892008c7bf93fc8a7f12e4214906e819b31640668c4d0aea0c82132c4b901123de404380d718ae007c21483a504be185c20440cd810631241cb8c5518a60cd484a408b98b20364626808b18961e2c6319535170a3a5c044408b85a601a407e84b501b2008c200857518c6135c26e8c5b18c202541d480cd01161e1442088071f061d9c7d884072af614fc1928c5f0ad643fc5c2408b804610040ee81e718923114041808b170a24cc405880d1f061dbc132856a8f170b4c17d84d718b6137463080cd012a03f425a9033170a00ecaa687810ea70774624463f98c61374630806901fa12d410e82231896313c168934d222a079c0f495868a8f151c26d8637a70256922a3c5470802497a212c63709b218fc21286bb8ace470232fc0fd05e60bb417a8c55189e318c0f28093180d18fe31b8c5f087603f401983a3075e0edc62b8c5b096e47fca218c4f2a22318a31bc44d234d151e6af846b82263124202cc530676568a1cac03b01de05e403f8c4904da044c628435985a6008c200876b0f5e18648e08265864a057212bd5a709d1092e13582d32b4e018c30b8f8708d621020f0cc5f05ae569c21981e1189a3eac75e41e19a9a0cec8e041638896461c87083bb0d9619da0aac4330872316477b8c56819f17a430a40c99b16057a061c2f50c5e497a060c3af2a4d022e0118401216101d634a82cc804b07748f14023819e31640f08c470046131425f957518c1008e0128c45004600a4200808b18c203040648c6309ba03b431e807502aa312203ac1630182032463186bb0116318413280750a8e31340678c59004a311403280c3004600a40418e992a822e1462890830496202c4068f830ede053c30c424b819e3164aa0808b18c201d40f08c47126655d20b1c0c918c6151c626808b18c2008c01481551892020c74c8b8504d631420aac025188a00740b687c1170903260128c45003a055462880c9189205b478f8b8481930324060808b18c2008c0f08c4702aa31448278c5d00ea151c62680c3019e316430d802901064754aa08b8509aa4e5c8a6826918b6202c625883d05724adc35640c98182022c630802303c2311c0aa8c51209e31740678c590a8e313430d826500ea009462280c30c8607646248083019105560678c590a8e313430d808b18c203041328075004a3114061802300523eac32181d91892020c4408b852a6a3172060c0750a8e31340458c6103c2311c0128c450186046c2d68c5b012a03040aa8c6305ee31540f2901682ab03040f08c47011631842d68c5b00ea151c62680cf18b2009462280c30c364acc8f58c550cc20bbc62740c181d601d40458c61004a311408d80c101fa569c62e8c5102c60bac172815518c6313c3c588150c6d01d62a38c4d011631840678c5900ea03f4ad3826518ba3144075816305d60b946318c4f0c36347c97d863680eb033c62c8025188a14f42a38c4d01163184011802900ea07646248083072a2e14631824b11023174a9a8c5124f24752125c0eb227d01d60128c4502a6092c62a80cf18b20094622854318be14f42a38c4d0116318403280c3004600a420083590cbe318c35d9565072a42ec3bf825718ba1b14202811900ea1df2125c0cf18b20094622854318be151c626806501860ca41ac865f18c61aec403877f0ed61ebc12b8403080a01d4687856b0c7e312a03ac547189a0094622806502360074125875300ea3c745c24257804a31140618065100e1ebc7d88547189a033c62c8fa104ae005410b8409189601f431f465f86b2151c626808b18c2078462380cf18b2009462280650186008c30d865f100e3e847d887af1f56095c6288015042e413c2048c4b18ba10c481f8b848cbf022c63081e10cbe311a1acc08b18c2078462383590cbf0254aba43598cbe314406b8547189a009462280650186007440387af0f22318c1788c4f06b23dda3c8c0cf18b2030c30d8fab04a9197e2a38c4d019e31640128c4500ca030c17582e518c6313c30d80931efa347a2a3c08b18c2151c1768c4f05ea318c04980c305ce3144ad38025188a01941798c5503ca1e1c40d863783c2311c0678c590b5a222462d454783c2311c097802f04ba097c268c629235d0e5626e913e84cb008c014840101de03f407684cf18b9022e017808b189a0e54179955f011631341ca82f3004a31140f380cf18b215240f08c47025e030c08d802f12461e4440684d11f46024c04a800f189e316c20783670c2e4974132867506861bc2268c02f0a8d0e560458c4d005e315426883952b4e314417385478c6e185c12f439598aa033c62c811b004a311426889230f1a022c62681e70a9201940618fa32ace313c17686bb072913460458c4d064a009406785cf03c2311c097802f04c209742a3959481170094622808b0652202462a408b8cbe31440678c5909a2318c30d808b004a31140f385490186046c31b800b1f45202632f8c51019e31642688c630c36022c20083250725022e0678c59004a311408d82e505d2)))) (q (q (ReplayFast.packedGroup 6 0xbb462782f518c603ac06195a700162e144a3863518ae461c24c8c5a8193033417a8c630186187462e82ed189e024c1798c55059e569c0058b85084e0c2462580c903c2086462c41e1884e12f4ad3800b170a0bac30b8d4d0a56002c5c2803d18ae11540f0831c85d70bac25a40c980162e1406195a7019a0b3c1768c4f084e0c24625821d0c3a317404980dd00de008c10c8c590192151c31991b28433002c5c286350432109463040c998ae002c5c280c318a6569c06682f518c60bb462784270612312c30e8c5d097a03ac03183fd074a118c0648d4d080a0cec6248c450cbe3ec4203853d0a9244fc63040c980162e1403180230802185c314886901923ec432f8c448c3b033406182f318aa10041cb861c8ad7112c62c4309807609b403f876d0fa60c222a3c06f00162e14011826d1896314c10e8d4d067a46ca295d55b0f0103f64739394819b033462e800b170a008c2008fbd18921014abf40cd8186002c5c280cd18b203f430b862f0c6618a463182d705d612d41368c4b18a63e6c6b3833b18aa31143a286f103ca318444985a918b512d6ad3800b170a099401b8007007a00ec4348c571896202c309821d0fa6400412242eb8972002c5c284312b4e32dc3b740fd819a316406182fb00162e1420091ed189600ec13682650eda1f4caa7825f0c7e497a066c6350c6e18d420084db24bd030e0058b8518a2030cad68c5d019a313417386350a8d0336ad68c5d18a2030c0388401096a033425e84b718c6316c175809d01d9033662887a918a203342958c4f05b256b462e80fd00162e1403186bb0126201c3d78d1f064a12d40618071004610042b58c5b013a03b4174878b98aa1d66194957c8ad73144066852b189e0b64ad68c5d01fa002c5c280630ad61aee25a852b189e086c62880c300e2033420080cb17120ba407686c5061e0274631829d18b619843e344b58a56313c16c800b170a314cad68c5d01fa314406180cd00c612d426c84d309b6318462d8c630ad654b40f38c448ad7198404992248a57002c5c2852b04d2312c1728c508a5756b462e80fd18a2030c03880cd0802314c2b590230a5612d426c84d309b6312c6308c5b18c6085c04a928705c23e0c3ac8fa68ad7314cad68c5d01fa31440618071019a002c5c280630802313c04982d919821ebc7c186bb0ad603b425a84d90f0a31843acd52d24e231122b5cc4f013a232c2b58c5a8d77313c04980fd00162e1403182eb05d2318c62a8b89180d15ae313862d0cfe318c33088cc8a5756b462e8c51018601c40058b850802408c67f84d318ae316c261c03d086e41da061c6d509863164066800b170a100462e80fd086212e42958c5b20223ec441280c3189e026c80e8c4d0d8a139463191c305c215ac67f826918950a8e1928beb1889030e13b852b18b631640058b8518ba10c426184010546313449582e724be030c80e867f0c9e352463142a3819a002c5c29011100a3eb410d82d911261b146318b8905460ba47fd45a3864a0ca477f452b8986100404e901d189a31643628c6318ba1b34369874300162e14170856b04d2312c1728c4f0eb2168c63042e585ca4a72261cc59019a002c5c284b518721d049cb86c50daa318c62e84c3189a542432786470a56316c26a8c610eb254f4627452b80162e1421880fd20223ec4412950b09ca315c24083f10a565552261c29d096a002c5c282e10ad609a462582b9189e1d6410d84c28ad7002c5c280fd2a65130e3e38c610cc21f0a132c4312a890336acc86c518c60334626861b18b2185c132918718b6130c04a807105c2002c5c280630046100407e856b05ca408c18784d9057231846258269042e1aec40387af04a22e9c192877daafe312235dc1dd24f231222b5c0fd0d8a318c0668c4d0c36316430b8265230e316c261809505c2002c5c28c4f0436198424c8c57075e435c2108ea301d64e5c6308ba9053a19ec151947b1ff2317c93895a08933130c21b83a72a21099621380cd189a1b1463182e1080201c4225844d088a317462b8265204612646278c610126086224cc40100e2408c627800b170a185c24c86bb2721126668d8c5c84cb13642698c6118b6025410cc44518ae113462f842700162e14a87905c819b185c20082e724be1b34a849396810b3d9412f4083810a46a4a8a405f85ae201a005c00b18c6017c62c8451178e0084043405f8016318c02f8c51289a3f0c62e80fd010631242b58c4503b2019425c816f18be1184a308fc518ae312c21480cd100e3ec4132853f189a099c3be40cd812622f462782671dc1002e02f8c51010631242b58c45001656447e180cd18b9002e7e18c5d097a1a8c02f8c51289a03f40418c490ad631140ec84510432313424c8093012a02446278c5b188e3c1c8c3853d0c2e002c9598ccf18a912662288fc318ba12f402f8c510ad631143c58c610932221c62f478b9f86317407e84bd0ad63114032805f18a251340418c4903b21e1c41f845120e21e2c62d90f31e0d1e2e7e18c5d28c2470a10cc4511f86317431a956d23524e041dd842315da098202fc083189255ac10c805f18c508667e18c5d010631242008fb50f823164aa98c5a80bf53b48868c571f8631740418c4908a2316410c955318c2017c62d456b8ad63f0c62e456b81063124200856b18a2043cab5878b0f82) (q (ReplayFast.packedGroup 6 0x31642b38c610ab6002c5c28c510192313402280ef06b22094061888d18b9030e3c8807118b2156c62f800b170a011408a8179189101c662880c9189a0b4c0058b8504d61e4429e80c30ece200c7c9807101960a8c12980150815032e3c8853d01861d9c401807118a2032462682d300162e14022826b1f26008c62e81190972101c00a8251064a40aa038c0c30ece31440648c4d05a61e4429e800b170a10c42198c5d18be0a8c2ab807118c1030e011840102ba002c5c28c510192313413587910a7a011407780d301a2008c1928719018631842b0855718be10cc1ca807f189600f478491b318ad030e169800b170a09ac02284c50186077462483332a82099430c800721c61ed2061c04501de002c5c280630c860a8c62e84310185032601184012a7e0572061d08300060992038c4c510060114077800b170a018c206840f0862003c199875310810116022840100e20624622407180e21e42045c3af083901c6022808b18b2002c5c28071188a079c1c58c6080e3033462e80cb011631640648c4d0186002c5c2855b18be10ec1ac882504ad01160668c5d0196022c62c80710186032462682d300162e1413595a7004610041258c4f008a315c01e843701fa1e043b38095001a3e4c62d825109a60c948db878a808b092c627809b0196022c62c80710186032462682d300162e1413595a700c610041d78045100e025462d84d3236e03b462a82f102aa185cac68f87084e3c1a0aac08b18b2025462d84d321ad01161258c4f0136022c62c807108020554022841f236e03b420e8c5505e25632022c7af00162e1403180c32b4e032c0648c4d05a6022c62c84d318b602543bf879704d603ac1258c4f0802011462a839322820c941ab836704a2430c62340458116011462c424b819a3174065808b18b2030c0648c4d05a6002c5c2826b2b4e018c2008093043637448f788070c2e3fe43b580fd18ae0ebc0aa918724fe107c62d8c6301d6198413f838120f231520aac00b170a030c0648c4d04d6033462e876b01fa315c0458c59084e110c1ac40fd807a10dcaa240cd8d86022c62c84cd00e2002c5c280c301923134135840102aa092c8db8c4f019a205c3d782551eed033607e808b18b213341768617083e0e8c0668c5b18c610040388155049646dc6278661019611a4240909085db033462d8c6301163164266840100e2055412591b7189e19840648c4d0196030c169800b170a09ac8578cc082ab033462d80950116316426680cb00e2030c0648c4d05a6002c5c2826b2b4e10040aa8dd105da10520aac0c30192313416995a7019a316c04a800b170a032c0458c59099a09ac1ae80fd0802185ca3b815518be156c31c8c4485db032c06180c9189a0b4c0058b8504d6569c01184011f420c943ac424b98aa133420081e503d2311463085670bb103f6045856a819b022c62c80cd0116316430b844b01fa31540458c591e0e032c06195a701923134169853d256631142b183b7099a3c4207ec08b18b20edc26680cb00e2002c5c280c30192313413595a7080246dc627844b24ee461c30b80fd19824a4c62b8f93007a1d9c462843918be156ca508c4503ce3182066c44b230d032e0058b85019a47040458c5900e21004acf8c630196318425d84c118ba316c2248fa50d6a461a065d59f18c6022c62c8df10aa6315c0658c5d0892086631691d08197002c5c2803d0196022c62c80c30192313413584b7086e551462d876704964e42066c08b18b2008c200815f0ace318425d84c92b623172045c0230802022c06580cc8117008c200808b064a55f410c8401031307640c44255864a008c200814f2af9022e10c808b18ba002c5c280c32b4e032462682d304d60a8c3618c630ea210b462b82550f6a1fac1758faf18b654bc9ca42eb8046100429e81512a0d08660118401019b033485882188547186cad84219854612fc2628c5b04323182151c08b18ba030c0648c4d05a6569c3c795b08433022c62e84cf00162e1410c8427085a54c427b42198116317406180c9189a0b4c0058b8504d6569c75e95b0819b022c62e95b1018603246268c450116317416995a70802131c3c7853d0a9251d4630408b87fa030c0648c4d05a6002c5c2826b2b4e1004a9a808b086212e463180cd189e026c17880ed00da311410c889d03c3018c403878121061ebc002815304a103360648c4d00162e14061826b05a612e4ad384310ea2185ca9a8c6307fa022c01180cd18aa0bdc0f08219188a434c04c809d188e316c0f183a918c23e3493983590cb6205c236421983be079c6238c610d821af42d2874283c30324626821b012612e40058b850862030c169826b2b4e018c0118401100e420c3d7853d04a2054ca8340cd8192313410d80930972002c5c2843101860b4c13595a700c6008c20080cd100e420c3d7853d0b460942066c4b900162e1421880c301923134169826b004610040f28c45019a09443da8f930ece2314003815f0a7a438a066c1e50545032606195a700162e14031802300de033406e82cf05ea0bb41798c63189e3154049861d18ba12f40648c5908620c24625821d1026078430b86330d5a1d143308c6118b646cc7cf893918ad07860058b850186569c06682ed189e187462e80c918b210c41848c4b0802353420281888193032430e8c5d019a) (ReplayFast.packedGroup 6 0x35c411680cd04ba08b40668715030e0bd43f08715045a0e1418881a10df2162c3928c770eca3db4439814f029a13242e987d5255220dc19783651f5a086c16c827d2336193c58d40cd8e2a08b40c382f510561bb41b8827f054629b40668a52854713ec2e392230e2a162c3928873106608b400c86f90dda4ecc57580b70546054c57f854b2336173c7e98ae30b622b9c237847321c90dc69d98af886bb1a0c9fc42f5969e1bb49d98aef04bb0e1418881530b0a31da0c3c7e1045a1c5437682f5030e2cc415193b316ae3374577418785ea1f8411686ed030e15f41bb90ed0b760d7412e837115d509760c3837721da0d742dd857d0fc208b437c86ed054609741b8ca97070a06048a7876486bb1c5437693b284bb27dc9fd8afe830f0bd414e822d0e2a2ce41ae837515f203360c380cd04b90d7614e87e10e2a0a8c24e8b6515f209e4a4442f58d161c5417a8b4f0b7a0f342c5917485eb3d8c439868b105608b437c827f0b0a4fb477386e30dca0bd2199c3831c750bd641987d50df21bb40a983310a960e142e7914715dd08b638a871715923d8c43a884510560bd4568833314861a2c1ac8ac3045a09fe2be827e86b31bb41abc14529060c841e18eba845b1c5c55e82f515a20ccc7b188750e2a2b2437986f9158613ec1518ad523960f141e78a4310b6211447988f715aa12742ef930d154621bc1168279062e44949f491f086671c5c17a8ad11ec621d4415871515921be41998ac30afa09fc55e835715aa466c8e58ab307864d3a1abc69504b90cce376833307864b62199c7170dda0ccc17a8ad11ec621d43f088450df2472c56a92d90e2e0f7c55e824f0dca1c5c473827705122a8ca7e8ed486671c5c17a8ad11ec621d43f087150e1e1be437683090786472c56a88e704ee0a2455194fd229630f4194c1810b9e23d2184c5cb27490bd638782ea85db167c29a42eb8c96009a151c69304bb1c5437692d12292063c12e427f89f60f342de851684bb52442ec425786ee43b212ac01d02764ef2129c695051219f2128c3390725092e01a81e98bee0a440ed41e1828e4d9419041db88ee43320c4c23d028e0c820aac0b901ae042c796829481a7272c2df8b58819b1a4c350849c81971cfc39e84a90962030e08580b880f31a8491740778dd60d2a038c34906960dc438c939e80bf12ec0f48840808b03fc02f40238e7e074a006c10121a9002e23880058d26446a001c071188a002c5c287ab00060114089944d18a1000e0018155097631840028c5900e2002c5c2838b2ac100160388c45008a002c25c807880070014626800318a63e6c1904005800a312c10b807700461d9c7c9825100060114077800b170a018c12a800d1081008e0028c4b00162e1401d807700e2311402280ef01b201fc8e0816d084e312419980fd04ca315c62c911f075e153c788400580ee01c4622804501a6002c5c2802302da312419980c30ece03f462b80050f6a1ebc7c1880d0196024c04a8c4f295e316a065c00b170a01140388c4502da312419980fd18ae47040778063100e49c41758c611be23164218908104c9001603b804500e231140058b8502da312419980c30ece03f462b805d000a314c8e08c3104a100160058b8501fa315c02280d301a2008c10a8005006a09941d78c588187000c0058b8500e2311403b804501de018c7c9800d108209540ef8f77188e313c1b3908c801b024c048800d189e311c667825080ef01c4622804500162e141358076800701c4622804500162e140018077ab023142001c00300162e1403b826d04d60624625821d189901de02280ef00162e140318071188a31540f280c3100e1ebc3c688410ece000c06c80cd18ae032c62683291f4218640ed81550c2e01dc008826524d2316429e907a8197000c0388c4518aa07940058b8500c6011407780c310821d9c0668c5701ae008c200957f1892359c0658c4a8187000c62a8071188a011406b80d30046024c04a800d189e316c0618c4b043e3c2c62b8189019a1d9c7c981db1ace31320edc32904a1062602280d700162e14135825d18990336022800b170a008c20080fd06661df2061c00300e2311462a800b170a09b40618c4d065222da061d5890007315400180c31899032e02280d90195030e0618091188e025462d8093189e47fc31487170b5e1bc2061c071188a079402280ef01ae002c5c280631082201c3b38fb102aa030c0668c5118ae03f41368c4b24f647b462c86170a7d05560388c450c7a0112066c071188a07940058b8500c6011407788410ece036406980d1004613840618c510232314c19e80c91896032e82f894718b1032610e91b281870114005846b1709000e1928071188a31540f2804501de03640058b85238205b462483330226314413580c30192315c88f8c5908620784001800d21b62312064c03d01fa10dc3c08767001a3e4c12840c380e2091c38c835080e30114077800b170a018c01184010f2214f403881170226317462480c310060324abf8179080a314c62f8c4d066e156c62a8c5903b60b7c2188d2a81930114038811718ba1e4425c84bb2af23162061c821008a01c40898c4900162e143cc804500e2044c624811718ba1e440058b850ab6155c62c8c61086244e2038c79100e231642ad8c5f00162e14064843b01863172064c79100e2))) (q (ReplayFast.packedGroup 6 0x143401a43bd877a46c26c7c6ef1b1d288e2be8a229f170e0c1bc9018975f013c7c54805975e20127c7c4bd09d13e2e9d5825e9f0f04947e8815e9f0b094c26b912e9793086c16c827c976352345e481d917613e0e34a85f7050e19e27bfc2891fc93dde3798fd48627135c189408388a255b431a80330106035c12f4f6599ba40dc8814e69813639a278cc0912025009625b8101004a403207dc2d301f63c643b04b35961a2cd41e58b449a4f10c46934f5981e23af26f7cdef1e013d5e2e085bd13353d56280850f02913d4e25e92c09e8b46341c64f4187aa159279cc09305a2201a790c53d1e3f4e8c5924c8d8126023c6464933897e40944994f1d840a4152417c2891209133e1bb868b060608bc267424f8b7a0f34417824e921712bc48584a89e273c4c5a4868d15253c4e345868914e93c0ea028a930d0e2de277fc5dd24a13bb63c586449dc30a1c2fb82289007200c1cd4ed584ee0d8a75fc37f2196512275dcfcb1e72512275bc6f527611f7e1bf87de9d470ebc7514eb5806a17dc92d4eb3803651ca754c3811d152e560b78b949d2f0e44174930e9d170e6c72ccfd91ec5393e141867a9c9305640984df184ee239a6f7cea3260d37ae35c911a9ba30174309903a9b8f0e0c7aa4db5870240d26cec7191f2a45826c8c62721ad363e09884f29ae30e04a684d679dba47626aac58b166135265a9868316ad251e4a387249a8708144c742df99fa36e40b38d4a85b70b7c16d8e0c9a8308144e44d3187021d92695d4cd0b6d347e1c28f509a3717247a04b7d8d122df244ec7031139344e262959a9a1f0404a8b4cff88e6533a5cfc687173d33a60f88210999312f46644c59805e316225fc4bf25ad3396241904099bb12e4adc4cd18d423d1a667c2bd1ea5331e2e4941c998303ec6da4cb7807251f2651c5c3226d18e60e18638992f11744da4c638d1e5202035c06b22691d56034875498c3141c6f54c5f8d1e3e1262ec69b123d316e341928c8ca31c3c3284c59803a47ea62bc16b19a10d861b983608acb17142b24c558d1e325a629c683260131462e293a8989f10dc8f04c4d9e0e33a4257467d8cee19f426d8e4e898301647ac40c98982120c61f9029111d01b6036809b043e049402c803505de07e489587b10192057a625c0570762126c1fa4c4983ea46da619c2f10ce644aa151c2a31d6e10cc217842b18590a8e1518c49087210d46194c499d6610ec61542a385463ad2623d2d31d153116375863698830bcc1314c39875e3e5a404c591101130c634d90ea97130dfc5c44c07826e33923a7c7d9065d1c3638684030bba093431045e58bba17943a7426f8e1609ba5f5c44d178d2f462e58d649783009c32c4bb984b608a25d4c6e5065d2e261888f44970b08145824b7d8b7a4d4a5a7c6f324d92b9e3fb93f0952f177490b482d905a2c12509c5bf026e481a4a3cfd9160924e62c3949285470a8c75f492b8a02248e9b2908491e7211441586010e6a486a466ce4919460a8472c48cba426305245bcdc71aaa05b4610404184ce085c1548041290d22b640c815c913b178491e489383ba5162446c5c7032a4ef2445c5ef0be60a6a444c655004d221e23b8cf30a1e052402d805322c9220e9568b130b062d3a440c0931f8d1e3602d94d6854b1e341528c6690e3179c9b9483d8ae604948684837852208a2419c34d069e0bcc042481b8b764ed2409d3ad06d20dbc17981f50725202e1fa87292029202627f91590a66016c1fa8031076a0ebc2b6857303f6496c0ae48039e960cba067c691019d20061c28a5a8fd7141c8a447d390a6485a272c4b909c91f3602183d11002028a3e1c5db0dba48ac33c47c183b61bbc96847ab8dca50aa3d4d06721451e6617b81fd0b8e073c0ca83908f2f05b40b78b928d931b2487e47918a0211dc679853882ab17a40ed869d019e459410f8055057a05523c7c62f25791e061bb837312cd1db63b6878114251e3604f82a51a620aa46a1478ba1d210723c4c01f005e05223c0d1f90eda0f1c504477d828204ec279477780b642aa3b6cd1323f11d6624584891d511d4e26084668ea3099425c8d408e7b073c02981cc8d77016402a81d08d6b0f3478146ad82524baa32fd04524e60da217fd1b105fd192e3a68f668c871a6c967463fa27608fc0a6463d80a64caa31cc1070177014c05d4637a1d210821cec37f1dae3d5c1ce461d8d264b8230cc03305260a641788bac8b4717dc0ed456b8ad6168c5ea82691b39168e136826717a115ae6c88bcf04d6363a2a5c04301e606943bb81848a8f00bc00e82448a57013c04344cf8f9a180225ac69505120b2a24cc5c9276911b63418dee88d7081428a44258d5e22b220ac6b32165093e1e6824e881f0fac119440b847a10160a0832088030c6c8b0823d02b200d21e7c20507361fdc2e0873a878b081493143958dbe16fc8a1438b8e4a05ec3c9887c86eb1e241ba858b169d0dd63c48b6686e31bb41a64365a88619e217ac0e704bd0bb66208c430e8a30a2151ceb7086e30d2064c5f515d901be03780c884ff2ee4663425d8a021bec8be85390af20f0c9be422d89fe52620c3c3df0a75053634f8614819b033438a870f0dda05340a285cb0dda14d422a9482829b172c0a282ec819b1bb438a93b3029a08b412e80cd0c8e2bea0a6c0cd0e2a191c5b140cd8df2) (q (ReplayFast.packedGroup 6 0x29fe2a3952294f729fc53d868716b9283650685bf25dd46d68da8b52a7f3285c2e08960a7534ea450c53ed90b2468a9f4c95f0b8228529dec9cd0b822d1295bc5c1138d23be95b82c68a0b172c0a288ef226614d42828ef2a7634ec452e868514d14ec6343868d161d4eae0859334a75316fc4ad53a593c61d229cacf95033244829c0c37306ee29529bec38d154a39ea79dc2791e754dce0929558a57b183495e42e7a3fe0b9a9a9d45302914d4605784aea69b015402c81d2a657142c72b530f9db214ca983cf950b614c0659f85bd16a94bee33185cf286d283650685c112b14bbe2de895695ef1a7c57b52ad8bd64ab2975c12506a10b9e12f82e7058d288e5118a18a5af179c1f7922ea5a717a4a3152cd8afa2ce21b2d1ff06c9395e38c8e56a58308144e352bd8a461bc295bd33505914ace77985eb12314ab62f691eaa53f31442ec529d8bd637ba949c4f509de03b24b9c37706f225ca946c5bd13614a1e3448683169549ee7999462a26344c43ad5275806600841224b338b822cca939c8f509aa49a2936c5bd16a524c6498867aa4d314042e18d2b024e16da928c5bd14213b0606a8ec0a47b1404378522f9db246ba915c37929a5486e00f823d0642014c62e4387870e486a90fc19b07120daa90dc38901d9485e1bb8a52a4270174907c05b064147ee7918ed0a3f34e7c1b54ae18b0a163457051eb828e47aa849c5d903ee16da594d1f921262ca2054c5c5247216c40548f94a16742cc1b5478186f21e021cac379072947e68498685161547bea458534872b04dc1ca5131a2624a7a8f5c13f006947961818feaa3c70dac9cf8350825b064c09651e18a024e14a4183e707be0f5c01a91af0bde31628eac5cb2821470e16a805ea3833e5417f51bd824a0d3a8dbd24b117546d62df89c4a3670de49d051a98a1233ba8d3c1270291463e1be87c2a30311f4129516f8d46516a8acc40b22a206448585157832a1d6c817914f83fa46328a6c4ad1649451611e8034a107420c58944ad895a27fca79899f040a3a2a76fc5cf25b531de3448b4e895b509455989ff15c60dcc0d08c3706223b6c76f943b128e31dc43a887f09921f843fb948906c23fac16884ac8fbf02dc2e681ce8653371c19487de895b03fc256514386e62b7a35cc6b70d7203b284ed09d223544f68f98298a2771bd49075137a1d23c4289ac05d1db144be2dd9188a247210c42c91f0a22b13fc67750ff9db214d2207c131081e00d287ec99f0b822c2287dc53906421414281823d046e00d2312c62f0c4a527a741ce83090a120c64d4e839d06122c64f50f3976a36da878c37306ee292a876d02706a13bb63778eec9f6b0aa44ea4ed18f120c823dfc22f1ac20c0c42687bf1da1006600c8fb49f3f00647cf4e69803239a27cbc0191f2d3e5600c8f949b1f00646c74aed80322bb275ac0191d69130600c84c08cfb006433e4c49803231223d4c0190f5118fe00c863e8803006420046ad80321ab2279c01909e533be00c8cee8efb00643be42ff80320bfa20ac019082943ae00c91b29e17006478550e58032532a871c0192991437e00c913aa1b70064a7b50d980324b3274cc0191d31324600c8c9098c3006463050d58032460223cc01908f1246600c891889db00642764cf1803233c2869c01923a9432e00c91b6a03f006480f50bb803242ea827c019209d3bce00c8ef281db00640764035803200d276cc0191db1430e1bc90bd840a0e82859d39f06990f3e1bc83cea16340dc89750af879a266284ecf070c89426634594f0a1271a243418b0ea11708ac98650838b7e267a3e8c3370fa13d1e34c8f46a1032df489e50718b1641c283ecc630cb13a4e2f78e92a0f31a8405b82caa0ef1c047bb507196fa455a837c5e90c3a1b0481a424b87d6092a7d7c01925a2066c23b85c50d1e3cb427a8faf082a0a3c33d506b80324b440ce914908ee1a3c1b387a90cf642ec27a9067815248e282fc05300aa0c8282ec4dd20b122360f08501032a05148bc92d11119416e38a859ea077171c00c81952076451c0a08fb49657171423b81db220216d2396cb190e5a2caa82ac0191f2a487c01a503b86420654a4a86bb22a24ef2125c01907ea4b440ce824aa0731bc481bc01920cd40be205902ea06b1a4c7a350338d1e1b62817c01922ee451c1428f94a0570cd49d64bcb803205045e54fa9803202dc7e5830b061a17348ce81d11f5213bc2378078a05304940af5027a216057a615cbfd0c3630aa7acc2e11eb10f461d283d0a04b0514aa350238d2a19e2810c319094940762168dd6a03315fc6024f938b8645ba5dbc73f0db12e2e3fb8e3a918b15ac5da817902de237c1338bb6854b2e2c63e817105491d9e7c987671189405e25c8406a0271a2c8355011976605ac5cb500d84da099c5fd500186e62d3a7e5c0b70d420b321ffc57d07fe16fc7e540e38d1217740714ffb8b36370a7eccedd20c13f56a5483688bcb187437791488bc7178c2f24fcb8afa30127e3c26d18053ed67ca8fb385220dba7d7c4ef09ea53da7d5cea70c3638b27d4c09924e92ebe2838f068ff72ebc295453f8916010c21483a50a7e1fec1e94fa7898e10325d7c21d0c9e2eba7d2c6f50dee2d7a7d1c4b7090a138c7ee80a49f3f3b6429c4f9b874a3e6a576caed292d3e6e03484c71f653e5e3788f958a1e) (ReplayFast.packedGroup 6 0x61c11f83ad12ee2c24915899e830f1c04390887f0fee061c8c9899e830f1c043b08187216e4cbc83b85bb26ce4dfc6b241878e4221fc3fb88750de62be44df8b6329a61a0c2ef8ee7167208ac3508187050a529a3b0c71d0e6e1d841ca4977847e0f9431f48d18e0223424b2c71d27ed234638e88d1127f08fc9fb48d18e3a0c04a12858b1ebe35243b0c5df27fe3b9a374c7010e4221cc3ea837306220dfc198816f0a290c063748ad511a20c043b086e90e021c7c43f87f71a823fb4981897691a31ba4517476186021d8437494a11a824bfa3b0c3010e021ba438e835519660c6c18e823f047a1d840a4812706d60df49be92730b8a453a3b0c6e90e021c7c180871d06aa0c6c18e8f3b10fa1e4c099829d0d363504107817f1b861d846cf43018dd20c044688a2f15b20c0c54548d1893a2962180c8d10dd21c0438f887f0fee21cc3ea8edd145e250c49f906128764fc497f85cf09920c0418382031f1e2e249f748d18dd2532c3a8ccb322ad0f6e34e83db0ac91ba6392887f0fee1ba4a2789e90ea20c0c86189808ea31ba43a8944f0e3a0d5452389e90e4a21f43c9887522aa1bcc4b28205078a534c51f88d126863b22468c8d10b920fa41d6824304763e7c099817f0caa01f451e4a478e4a21fc3fb8a471b26290c18194232186260a3a8c71d06aa4a643a84d93a82e27aa3a8c69b0e4a21fc3fb944f0dd21c741aa820f297e370c3a8897b074252744f48ad12442364aa5fc2051301513e38e8889289d4bb601384f125d9513e374871d06aa513ca4ec68315a1513e56894178bbe52749935243840a490a942c95320fe27ca374d303250a1c741aa86e925321c0438f887f0fee505c380871f10fe1fdca7d924312a14d16126889ca6874d1418d831d26864e0aa0bc33312e14d0e12191a69b27364c17d8267058e4eb46cf52858dd21c7401386550dd13dce1b9837713a51ba6a5f86e91ee625cc380871f10fe1fdca679285289e0e8452a830313f14a16a6789730e3a0d5418d831d00b24a1467d9342a6fb0de41e24f73a97e1ba4380871d0e3e21fc3fb8355041e533c6e1875129222a941cd47518d360a7418d831d047a3f145eb8f3b1b3e1d842cd85a1029214f422a844d08b6049c6dd8dbd1b82345401e83a50ea209ac6d847618a5a14bc3a1908f1b761b4c6e0803d1b6210dc13587609e773dcc9d683688dd352fc374849d1e762bea374d4bf0e3a53949fb8355063a1c7437494170b8e04ec29e823d046e1a6c1aa851b26fa0e3455293fb0b420e8c8d48455089a118422d87431a9a39cc73a8c151cf21b4c70b803d0ea253ae1358e50a82f1c741aa859b26f91ba638e835527ee102c18e823702761ba42e68d53a11e2d4688b90d500f11ba638e83550e021c7c43a882b282e0c7409d81330e3a166c0b08d5316a21ba4a738b62a9cb1c74a1254bf8e3a1c049ff9412a4e749cc4e7533986e60ddc5264f3b9e762a1a4b6c37906ee25b24bdc37906e625ea8aac37906ee25921d6d15529ca4ab41d6530386f24c0a94ed4d7036d18fe92481890c7d48a621083b90a65065e0148196a2b3179c94e503b99664562256c71d09593aee1b98ebaa05f48a481d4f8fa45240ba081c1031f1d459e08093388a0b489c2824fa58b8e459a67fc5c519fd33a608a8ce898b300c462c4cc78de63e92281c503198d20263888808910f171444346b58d121ad27a9c2d71ea54aa60f192a88ea310c43a8439d86e60e723c8c5c50f2100360ee800ca1c70db487154318d2a52fa679c5c519e53af61708ebca67312e499c4d3d86da34f231fd2010c7d43961b690e4a21f41e4a18910ea9af350434194cf840a2712a1ac377286953361bb8373149d532e1b98afe94b30ddc1b98a5892df0ddc1bc858512dd53261bb837912d552be1bb837912ed3bb63768eeca9430de41b98994a9330de41b98988a4e726cc84089bca29f05240188127290a453c8725193840a4aaa59dd26908fe03a48c9927287e71bc480a852907e51ba65a885bd157e054c59d45138de6177c8e585130dd14826904850719dd33c66598cf0a92f41dc5684b8997122bfa565c3c307be2b2c9b493670e02472ca49c9c90b822d02565c6f30eae3ddc42386dd0dfe1c042ff8aca9ed3105c38a84ff107a457a0c3c5c907be3da40c38e710a0647aaa48c37306f226421cac37913890386379839501c1523613b9290a8b7172ca2d534584763b42928d2511431467e160919e9feb1c7c7fa887505f61e849a282cca8b32d542df89c6a51b5164a75928c9383161456549b99372539c4e0548b9a9605c460a54878b1e457a3b0c2d30ec1401e0fa9006a9070da4a808392831b0dac1b4818d19f203b2a40d32f16dd51f60cd938b0b69065e1b4836b0502065c076547ba7164632a3cc37706e6295a599c571088615da573cae7166551ce2c58ac2a8b70514a08526da4da2cf2599cb3313715166a7589baa89b0de41bb8950a8930de41bb8974a88b06749c1543792ae1a144b0542b8e2a105c2c784ff107a5042a0ecabd0b7a2b0aa02c0310a1243429fecbcb06414fee5e5831ca70f07f40fc856e94770ddc1b98a3aa6d326042e08abc9db74da45084ae78b7e16f44d74ad99db62b9c43f4a4795b229143418a4695b31a1c3458ad8a6e3016401a4a7f863629fc18e52efa6e24e1a5aec58515f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x428637a94b0a03b40dc91e4ebd97c636dc6f18da71bb23754850842d1d792ede5db84a895732ae47c589a6974753bc87e8cd482fb2e8c0be84372039542634c84f1252f0f7c94b4e318bd208a4718550786e6218c39d87ef0fd24cc2a7bc5cf0d461792a3dc19528f640ba5ecd00f231a07e41b545a5a71616948c64bbd97b205e40b78bbc97b32f640b88d24a9e336d454f8aa107fe515aa74c3d723d543ce29794a4a19b461c83a86768f2f1e5c96382a921e542be6ea8ddd086e2f8a62fc377219930466088b929263461c498803318bd06660cc81309343266c85789a0a94b42048a7530f828e4c3a98bd4e9262e5292a74ce9d184610cc75042e185c21eca98bc439085630924c4c20513112a761c1838115393a7e98b94e91d3e10bc74e54e9885610d475254bf97ae52fc6dd54e3832a171ca5ec50d08fa16da982c0eb2609522e98086a5278d43361b98a5aa13317d430cc619292d317e2fa8c5e8e9f1c1c3a4874f112d2d7e2ee860296170ddc1bc897894cb4264585868d14c92d26a5e82c6966f2cdc5a48b5e953f0e041c18a9e9c271a4c8668e130ced2d261e383cb16912cde1e483cb166d4da6475827912193aaea458e7a9c970e0c9b446619d56392c3308eb0a9973ab461484311d4d52fe2168dbca0b71c3c82d53118dea4c42498c41f24fe461c0758930997f32fc5eb4c5f8d1e317c33b54a78062170c23e8d2aa94b30a42168ea6a4d311f4934549d99fe171491180348cff136c269867ea92f11d486644d589aa19ea370c6e10b6551ce92b8320858b0b1416686952b514fee8748572a17315441a74e67863608dc9fd46cd8d9a4a6a732cb53078e2cf2719c3c907962cc2661d0b9277d32e63098658980330047194c1d981630041358c1d086a305a608ccb91985302e6088c0b087210ec7324c0b981e10d46054c119cce304296cc4ff25b1513e2e3908ea85708bc5354d3fa58e09a469f54238c4e34caa10d249282f051c88a53ff8bd21a4433e53bf8bde19728d4cc370b42129232ec65d235200d29bfd18724fe3cba500c9d50d1a28028dfc5ef29d144d601883f69cdb14cc3a086148d2f1a5c30a4d698b1a28c25e2cd69237e2f12735d36b07e23acc8438145226644d429a4c6d982239b42188e6a8f2f31b43cb8c78a6d7172c2e683f0a68705141f8486ba7be21aa68dcd1b07e94c0e18c8f92a4ef49dc3224e938d5e3a4a964c6970bda18524eaca0113aa282c4aa85c124e70dec5a74cb9887610c465c52438d1e1abc84e51d19e0e4744797521785fe19623c7d3ad0f1e241235ec6bd2a313f1e7e38bf897632f345e28b93185e485c5d88be30242152a915c05d07e93c7e30d8b0c9cef39dc78f45838b1a160a73bd3a31ced48862e484b0a42f30bc5c9848b187547e671081711a712e2630d8c42913f227c5c44bfd97fe10ac5fe4e31819e43548524c01a3f2300421c8e30a3f310ec21a8bfca323239c4828658a2af33ec6f94fc79c3610c470f453f985e30ec61a853f17251f463e891f89c270bc41494df38cf219ec04e90369bd337a49648bf704d637ca6f4ce131f8e37a2703c05b26a538165fb8e0708623812700d2f704d210dc700514f80b60fda733ce671cd93a3615e836e9c6738cc6014e39893e0fc2719ce33086e38e265fccbf1b8138d671a8c01085e2ffa71ac433087638d272ace8d1805394e6018e37086238e2604ce551ca610b4604510d8b4e1bc2840c031004205227b4c3212706016c8d34f3b8c621e2a731ce6304d63a36719842d1c6d3a1615c93be9cff43a4786878a9b27108c151432380b6017419145838b0628a2623cc471b263a1460e4e778b062d9a722d2570a560c8a708d1eb06392e265c48e869b2738442148c16997f10dc6dd421386360c7402c82129713307c2168e8c96c7437c92d4ad99c8a39dc330862f1cfd2b56241848b197d2b2e9c884a895932d5c2df89c88a3b211441585ff0dc614722bec57d21012aee04d809705952ac61b99216950342fc80f94a501d9291e71d8a86938316f4536498180964434166489391264daa4bfd39108c525be11b83208dd31b5431e82cc860315947794187830e2b5418081870dd123468c989a48dd31c04390887f0fee350495589c886030c042c5818729ca2d5a0c3c187060251cc46883010b1a061c2bc86e912de08b44c08ab326d22af41bc83e50d0a3da47bb86fd15a525be2c685850caa2ac2374c8d1060216342c281870af225bc568898115661ba434183790b763adc7bb83c30dfa3da4569496f8b1a16142bc897f156225bc2e09191157525be1bc89c10d062d3a468c301030e5394a3946e995a22b24559868328563594a108ad2830f23440c383010dd21c04390887f0fee162c53c89b7040a3fb450c46e98602061c468858b0dd2127457748d1830e0c042c688d10dd21c0439088750af21bcc4b7822d276e291c5318ae316120ddc24e94d3133d291e1f294e317a216ec83b837906ee25c24b7c57927460f941fd48d18e3a0c04a1287010e4221fc3fb858d0b0a061c468896f14c6490c4cf496fa16e29bc4b7897326ce525a4b7c7010e4221d48e583c31aca16ec12b907706f225c2468c3010af22a049d1896f0d0e2b2c1fd4187860223440c3858b136e0de43b0c205070614520c3c3010b1a161446887010af21bcc374872110ea) (ReplayFast.packedGroup 6 0xf1614f82ad07160c8432a8fc087170c8434f9201031218fca96828516910ab614f83210716486c15683ad030e05240928ed118ba1a7c32382e7078a0534375835111aa160e3e286d319a10f16094849b19e50e2e15683ad06c7221c19042ad853e0c8434f82ad24360d8c0198b3b0f110d8e14d8c5c855b0a7c19080cf0caa0ab47e0429b969202ec06b829a855b033c02d869f24020eb4a99952c855735041c5429f853e1c74444429f8c8e19541b1871d186e0d8c38e8965053e0c6c19082ad019e495c15583650b421e249c191a700a61f1c34b83c522b237a419b939b06d10f1638e859d0df637a436a8a9927622e8a156c31b06421e241568f6886cb47fc9e4429f8caa0d8ca16871d053e1a5c2f586ef06c625941b283c50b42395c1908149087b014c3e343c58e3a0a7c1b280cf0d2e17ac1b1859d08420c8492b83c505462e6c3e343c58f02420c5a78b230d0e298a1b2c29f019e1e041b19337276d0a7e14f843d12c90a7e1b2871d06c60f141f683210f12469c0a48299025217142d986e11d82039c12f829e878b3f04190436586c6259438e85e906ca51bc2c043658e3a5184155836312ca0c8434885e91b321e2438c83651bea16746f442ab8caa0aaa070c58b01c10aae1b186f30556033c34b86ef0dd60f141908e81026606048d380530f8e3d8c50688750f42160c408943510c51f1e34e87c690231c74392887510561bec50689d519aa25b498d94c88b07033c34085830f8f171496145838e6a1cdca889436878b0d8ca1694fb128e27da155c36305560f1419087891ed10f161b18965055650b49d487810df6335438e872510ea20ac1e183c5087b1824a3743c58e6a25443438a1f180a289a155c96506c617a434890cd05560c6c19082ad80b636648d393d485570f0c21e83ed055a25943c086fb0d2217a41b18087285a0aac9d48cd485571cd438e872510ea20ac155925909f2145ca9083c485571674aa282ab12a10ab624a86c31e5d0aae70282ab055a31b4608946d1fe510f63c083c30e3a0d8c5068b4f18aa2c1c4a885810d1a0f146b78a0e86c70d8c1908147027e1a5c90e90de87bb4fa48d193f886c725941f283ef28c20d8c659831b064254b492485310a5214bc9c98b63067a0f748b886d3147d0f761b1896507de0f741908cb32a5a0c6c2949393067e0cf41f28d1d24922d8c297853128c245c436086d30da2083c9d194fb2a5635b21b1c96506c61c5ca9b436386c60f741d68b3b06410d8e1f289650bd2496c1d68f6310fe1fdc1b1843d14c24794570443d8f02160c9ba8f6310fe1fdc4398edd10f6204443a87e107ca0f0c4a987c71fda08144c68993087a261a2c1c7811ec621fc3fb88731dba21ec40888750fc20f941e1858312a70e0496d838f0b9e1a8c47a8ac11209160e2c18a5114ae10f452545838d1a26247f6436392ca17a492d83e5075a1c741b18a610b0628021b1c3ad06c631541c0928486c73d8c43a87e10f020e3c61e86a30b9e241413b88f503020d8c9be895298ab40c4346838113e528fe9d18de8887b100c21e49678d121a2c51f43858d121a2c4eb4249870a09223e3ca4d0b82259a124cf6310e61f5443a87e1071e30f426486fb0cb6482c1889489065e09dc12488e70f8e1a345a24b07871e30f435185cf120a033c2f48655160e3c9c06b80e701d6141c0cf85b309ee1cfc62a4e938d1e3a4a6fad46b25d132866508df4a98f531c5754e4186063902282d1330a0a24aaaa8d01521dd553e5458683150d553636182a2916b025c6f488b4aa971a546614c7d812e317245acc7d11693af6a7d8ebcaa8f496c2fb91eaa76f4edc9ba429f8b360c3c801829e9b5f05241098129106536662f48e07019d284e34a903701362d224edd4c11de6033a4ecc02b005a17e214fc375041e37a4a7d89511b3236bc14f8db692a327644a889db14262782063c0c7288555165018955140a284c505540b8352502a606d18724fe19ea5ffcb9917fe099c606554197aa0c8284ec5ef2139502e30d89c685630ddc158940b1c7554fe15d84aaa247448c9864959851e03b21e2c95912da0f12877cf0921dd09562e3819304a94cb611b823d1f2d4af6913814521f60f9c1eb919f92de00d2540c055233d04d634d8a80802f04d400b4505a266141495e8ffc969b4cb45a64c738e020c44639553da4920ff4868553b86e60de44a944a38d36035c18582ef11de0b2425186d8a9d348741fd94e922f954e61179310aa6f179c91e55359a9a0c6a98fc6ef0ced038e1e680e29c230c6c11b8e109447288c5184b07a39a2c1c14951578a8e455a5b2c58516c92cde17d931e8e5b2cdc396502d8dea40b2a99c28716912a668408fc108420a8a549ca991d6e2a4aa98cf9322fa11542cf499786f20dcc4cb552f806a1ab409285709a430c848a881bd09692f56a1880530969245648a8cdb17aa05a4690426580760992a96c3dd23d535b66f18c4302da35b2a95cddd1bb2369c6db953517c554a60298148aa4f105433c49af878e0f2c4d74619a06e186401a5523806a11f43d4530f827e051c01a9015261d49a693491eaaa3f487480e46dd8dba4c4230fc5dd0c3d546606184a892ff25fc2544bc988b61154796479b83ae04840c2879b1791545e2de8aeeaa2308140d8550f840a25c2a86c6890d1629b2a85c2051395)) (q (ReplayFast.packedGroup 6 0x21d443988451dba181c1e686df13151d7ea6c92691f251b7e34a912d0512463a2bec23d06fa2e8c54e43a1a9921a2c4b3876112d50806344824904564d24100864f251a512463b42018d1209241159349030e196c7b18875108a181c1e683c91342243c4b689111eae08045574395a332359c4214249846a097459e81b7846a097412481b726ce2d3a0dbc23504ba09240db8739292225cc65983212a821bec09981870e4221d4439882b10b63b741bc89cf1372468c9248189139a3d5417f429b82ce0cc2124c1b70d0a1a3412e82350e6a1a0439b86fb04920c8491694cf0266498c4a38ff506fa273c89689908493097411a8a86836f09240db829b046a09749b3832124922d3ca4883791966273c7b1941710ea21cc9e989cc8537097411a8ae7036e0e545a741b78492097411a87370d021cd43428a6f139e3d8c190887510fe04cc3d087f7040a430c59b81b68493097411a824912ca0a6c92d9367074210f214dc23504ba2b9c14d843d92e62d3a14dc23504ba5504a488b4e8493092427f896524b20a6c1d0c1892492284a14dc4ff24b217d4472954706410926340873704ba08d4124871905360c84a678f5f1da2498c392837d10fe1fdc1d082fb00ea0b1c02982830292330c12f92ea849308d412e87370536550457d8a2b04922b4214dc25d046a2ffa12ec96504ba1cdc39c829b293210f41908cb3026615f41bc89b31356481c7b189a910ea21cc924814710b63b748d1850105fe26c22bec25d053652646598321087a1cdc1bc89b31ec621d4439885b1dba468c4d894210536097439b9499087a0de44d98f6310ea216c4398edd234626c442285df046a26bc32789988537259412e857d24920c840a3829b0dbe32cc1bc87371ec621d4439885b1dba27248d18a73138d1b7e14d825d06420de41bb8bd512e10a6e12e83210afa1e0414d837306f222a43c081470d2a31545a4429b8d360a6c0198b3a8d6b163c1fd457d84ba0de419081330e6e15f43af95410dbe266c35a8f6310ea21cc42d8edd2346193c4dd499ba0e226f236fc6df0bbe1ad44cd858d26511b7e4de893913490a6e14d891e8d6b0f3435a86df23951d7e838896c8afb41c44c543dd8dfe15f212ec9f304ba317462789651ec62d3c43a8873243a524c42d8edd18da531c19091a32492051c59f83dd0d3613cc3af8b4898db3aa410289ac93e7097462e8f63169e21fc76d87f713e655044d6933f14d927ce62e8b4f0b7609744f989ac87bb3d8c4398edd10ea216c42283dd14e71c5c279923c87bb0f746368a73234629c2636d4a31ac22d2a4f9cc4f04ba27cc0c486950e860c845a494dd18a927ce7b1887f0fee27cc1028ea893e727cc99f8a4c98bb09743418b4118ba1a04627950d03120c845a4809b18ab0a1c9344c4fa66e2d3c62a8c4e98bb5504a864c55a66e097459886fb0d02162ca868321026608147fa4c4f84ba26b2243d12d1eba253212ecc4f12ca1a2463b921d0df63d8c280887510b63154a49825d239604fc0a3848705fe198c95b4c5592ca31dc7b18875108a313c28085c11db6487462a954103c249244b882ff1ac24ada62acf6310fe1fdc76d921d298e2e641c08ea923ca0e3ca8786a303123e0c9248034989f1a2499b8b4e982317bc8d74c058b821b7221ed4c92a825262103c27728b908063798f8b07063bd41008207087a3ee416b84c924492ffe59e868d150d2ee61e48b14974708fc7ea48378bee20da5ccc501294d2d8ea6093fe95c300745704b1d80624caa54cc26b15312c1e2f98bb88a0717d4a4b440f8a06103a312c7170c4902a606880a884bb170c12e4af782023fda570c0db27292b5690e91e0958323a482a4a998972349a07dc26b01f5152e0eb854a8d6b16f435a49af8bfe0f244d789a894c30e2c5ea8f9294af4e2c2ec4a5182760c8236ec6dd1eed00662028195003240e251fc3cd0c0d289e1fe856e941f38cc7324a0d8a0246ba500d0d5260d27560ac8832932703dc7d1498d82d234a214dc05305352626a6080cf25a60fba4a9c0eb1ed525465cc8bff17e5204612d83508f8f1bbc41943ef87de2d8a3afc285245d18fe92d859e887b1bcc37d889083f707ec47a43c5821e0b321c5d43100ae12d2156d0fd26e90aae38a90d8853f11542cb42358e3a222419082ad046a0eb4155837d187a173c2e29485053e0522155c36b234e0a7e1f6843c846b0a7c156871d046a19541c58c36846b0a7c156838b06422f54323831b12ca0d94099869f0e3a0f140a6865524ae3d8c43a882b266e168431f94e7046a0df419b838f22b20aac36a8a99163a130e3528b228557495c3af4235853e0ab41c59337064204cc18d8f6310ea20ac31f851f2402259438e83c5029a195490f85a110f6215492b86eb0dde42045ea864706ca0d44872814b0fa2014c15592e315ee1b54362901f0baa08d41768ec709864bdc134843715aa227458644c3841e53ec2618ddc8c7f0a7c156838b078a195438e831b064225942d09257029a2f5432383650d3e1f1c1be83370c7e456417d875f859a37a431e875e8f8f0ab414f92010642259438e831b07160f140a68655243e168492b86eb0dde42045ea864706ca0d4487287d1006e014c9718af705f61b1480f863f0baa3ae41768ec71432313c97b475f9532551231fc38f0ebe0de44dd86a51379) (q (ReplayFast.packedGroup 6 0x51dc5c346e9841e27fc1c68dcf0aff30a40b98d0a817f51cc1aa87310afe45f405f857f0dd214c484746e987f615fa05fc57f017e0d54573917d028e2e2424c880a8aff02fc1aa8ae70afe4f8464d83f10b32513c5c483548b4f1b2c5c4457f8afe0c8229fc69b0a7d15fe05f8ae706aa495ca5290810f121084130857f041e220c2cc8b892a9a364c8478f051bd23af22bfd2570d3616645c4857f0a7f2e6c29f457f8d361ba45c4453f8daa0b3205fc0bf0641054e34d83c4817f0d543a680bf230a171c29f80bf25960d543a6918515ce1ca43988cd11da2098484094a524ae054c2bf837d13fe44b41b585f9221915fe4418de9061a02ec18586d5041e4204a52857f09da17e437885a71a7e2ec22bfc38d177a34fc614453f817e0d543a68642817f2b9c1aa80bf0a7e4f843988e6a8a7f14fc05f8ae706aa15fc64e81610e625184366c20f133915fe29f83550e6245f229fc0bf15ce0d5429f93e1268514fe05f8ae706aa43cca5285310932421c394930e817f0d543988321017e44cc64d835527c22b9c3a692cb14c6054c441853f275a357c620836913fe4c2229fc6cd1bd1054e50189e5140a1db40a9857f1ac502fe190835514c64b2c57387290c6e0fec7688261017e074e2e293b4817f420c441820f24ae02fc532879703a61b5436292c7045e14fa3cbca0912aa2794a7d86f51f15074e2b588df0f2d07460e98d2903a1345e2e590fa9937495c2e38c9a993b007489a42e986d20ba4a4143c581020f140444bb581ae43125c3c38d170d2e2615187290c6d2e1e98b8db5154e2a7c5508403026e162468b4ae78ca60d5246fc17902de237c5da82a9170d14fe151853f1a7e25541028ae68a7f300c61a8b890a7d326e04092e50111303e2178c0e933b1294632899d040a40424cfc205133d2e4664e8b91085a326a60cc06300d23062719c4c9098e3a3a6f7c01d215531c668a8fee92374f6c48d835b18e1253e70d84c51c45086e033821a921b51c404d88cf121a23ac4a783811c81253e9b4894e93ab0c7402c823b13aa24626f5d1411fde0b226c9d3970daa364a6ccc71305eb0bd418e813f11760c6a440c6eb0f8d0b661428b068437086c16c8880955747fc55583689adf342468180031eca34124eac6ef0bd61c644ea80349acf3c245704d2983d62e9a693c7191c8d335658c85bd1621330e2e284771a5531e62f4861c98db134c33e4c5da52650324d7c21d135d31562fa918097ab04fca0b49f38e2e27ca5d1c25b17450bd65ea831d05ea08dc18d4c4f815e0462626ca790b7e25c25eacc4d17aa0c7c2a388bb91763dbc8f6834d01ce057a626c31b063a050409d904911752f563c482f585ea2aac5dcd1bd11750bd61a6834b05ea40a25d6c551214d0dc60ad81f106e2458a059c3e3016645925d1c7130dde46da0fdd39f03f61b82071c6f50b7a038a5a4c1591d69212e84b83f50a6d15ee27d857b10952cf63af90348187015406144b19e0e31342584b3b8bea37ba4e0c9c114f12cde2fd8b35079a2ee2573cbe31bc6369c63c8f591bb11b862e186e095c347cc5a44ac18b9254649104a73a29218740ed92d11d8207dc73446e18a021b82509d2cd166127ce9a38125117527a6238838693af318c7838e92939f1a3ca9349c7850e26424ddc50b1c9126e604d8097059126ce2848034877b1a541de911a935f510c8fe86d888031c6418d8237063a4204109840113573dbc1a74077971e18a403b499ba3da206223ac35f133617340c3871d08ea536c36786c729be2eb44cc447586be266c0c3871d00f211d404e899893531b4ca6d499b93360d7c0c385cd13431b448c4499b8e3a0d7c0c386930bf63bbc9fb89670d82455a4ccc3551ccd259e2e680b3254d14ee23a803486570cac29d496592ce1bbc4b249918b8e479c560498ba04209fa208c47507aa17d4208496b9db240e24b3c477246d25962e684770c3a52540ca947d20b9255e2c58aee92231a2ca9c490f9eda53dc3b248e586aa52ea1afc71d030e08042e284772466318c48784f108d63cb41e183e311ca15f481a875f29e20d7a472c201030e1bec39088731dba1ae44728a42921f061c10084770bf61c7483e48e58df61c8443a884513d23584569435f86be30f437794b68ebf11dc2e292230d26141c9339057229207dc3af84af015e436c20a8e4e8ebf1a4c3638e4f25251ae697394f720c113b614494828497092c7d740058bde1a4c2e287610ebe11dc67f8deb000a076c143803515c21ae42769350915302d416647618b8a488c2be435f83b60d7c1438f948ebf02d41f191648afb11dc129912d0dde41aa235c4770d26140485b83df19464b440fb929e870b14041afc61d22921a8c9414201870a061c34a85fb049208ac10086fb0afa3d8c43a88730fc23b742358ee70dca1f0c36f827729320d7ca6386dc88d71cdc12485fb0402061c1c2857d135a11ac55e43a1a806440a1c2c5fb049208ac100838529920e8436e8e4b1ec621fc5c58a6c874317ec10083a0870b255c76d89d7070a49ca100c2010ec2061c124823704561a2437d8f63018a21d443985db108a3b7430386df07861d7a3b0c24904561a249a48f6310ea21fc42287f70c0e0f243b086dd2892193ca7747618b823b6c7258e3b12e108060c38689049208ac99b86dd04021bec34480c50e42) (ReplayFast.packedGroup 6 0x204540806b252a035406c8461010e0074010800302ce01047e1857501fe28244aa8d591ab600fc2458b8880831184041928b083e27944aa86170081000e04084171502005c3da804f00d611840438021003a4a5406c80d51f8615d407f82fb0006339c6818d090552122c8818b891a0a020c20f8617140a4a2c4f2406b864a237c4b3833b14060b4c1338cd70f5a1dcc5d88cad02ea000a027c7b51502105c0278fc51dfa237c06a833f00d61bbca37902680d702047e1804f1dfa2a0420b87b51f8a237c19f80d1042e15d45ca852b08a2063c29e81590de201ac3059275053a35bc0ba899d1959063e3da8fc50aea14dc040804f1dfa0364540841711be0cfc06a80d7002e0bec4a581ff02be4e7c017803103961bc430582450fa2063c44585ef0c560b24350837508fe19846a0418f882e013c77e80d50f6a3f1446f815f15020cfc0408fc3005e1bc4305824503fe4e7c0d381cb0aea2e5400b82fb1e6e1a6c7f286710cea2edc0c789ac8f6b3f0c2ba84170102495c23084510f6a0c644d047b5a4ae11442308fc30aea005c540832501022b9c169826719ae1eb43da8773101a2ec46568ca71956329477884b9251214f47c34bb1840a414a573c45108c23f0c2ba80171502105c0408bb115ce2ef45f6848b17652fb67158ead067605bc6ad4bbd9d42389c0b7833b1aad2ece07f8ba50ef62e2441491671d412b9e5738ef0976338a4753833b02de35625d0c48b21362e267ee84e4970f405426040178aea2e1c5c48fcf021e40fc0448efd002e117c10bcead02ea342200bcb95082e2a0446f833b1406259c10b8067006e020422880170006341441a8d0a802f13840ba8cad011e122c00b877510f12e5675081751a052e265c38081192a396c730817519ee495c80181111cbe20d42288e5c970f11847bc90f7010253b492b8089010e397c64a8e5b19ee035400e848b02ce21e46a3877502be4a2c7d8853d19ba3972573c33b19052a0620b894b06a9105e04081ff193203cc20b90f71ef239e4739848b1e360b7c67e88790ef620a45408089010e14ac06a810f003a4f6c5d04a81889e139473a4417810239ec0ba816f19fa352c92b8fd10f623e1c432871901ae036408781111cf2105c22c8ae6882f109c20b856723be0214540494b8102252c5ca8111171239ec0ba8cfd170e495a5c4cf1b12963de47398b95022239e40408b89021e4f6c0ff80d519320b7c5d0801d0cae021a5d0c15f251614f47b28e74972b252c77e804d19fa05d494a8e7a9503394464c8e171cfa023c5404b89809e3bf4088852b129602047e28b8788a215d4573ce7b193239e473988351ce92a0603382d315ed28266ab81671a0528160018cf70082339a501ce2d02ea33b2020c2170082099ca59494b8e62252a4f2cced02ce34ea4a5c353129526866fe8dfb18f637e441a8dfe933b3d9475349679bfe05d4673495599ce059c69a40178ffe3a8474f8ea707a20e9400b457f92aa0d4c2bf894b8cae252a4aac9550cae495a4aac64d06a617449658711168e195ca7d895500fa267a4aacbfb040a4f3a2bfc57f02ea05e45d0494b8112021c92b80d5003a057446fc8df02ce05bc68548df999a05d46ae48c58ab6058245ac37726bd1e2e1a9831e85270a4c0c387170c6305142fd832112560514190822b244e08dc68b81891db20f0ca0f85790de2176c318475999660bfa14bc49d052d18c6772872485cb025c04e84ae852753942808c10831f1d648ee8caa817f087c05f8cfb00b201542e38fa50d764d34149818f237502fe32a802385ca02fc01186af1781008e05f80270c620b94347821f19f6016402a8fa50526473c06b80e7176a1b6410880228c630b9434785cd0c6233ec4d089668c6302fc013455f883e18c4788855f0f15223ea868bfe8f871aec67d42e5893a4dda05fc65319f6015402c87c3111e0164010874d043e026c17280bf05264ddc3599032817f3cfc3a6849d063a1a3c32680bf0db21cc4358927f082a4e1c0c647c399f622d402c801d1e7e1d347a1831d0c9a4244a3393df017e05743e148b599f6016402a888f81ae3e948e647c38e6215ba103c6e5040e1f0a248c6f726950ade37a868d108a1f24431923509220ada441c37310d908b627f822d0b9247bc97990b7164a252c518925700fa3d3c09f820f2a162f5c90b835490173acca17908721d503d607a8f388dd304cc18e46cd896e120c44744e58852139231bc383157d12962528c650c6e315c0ba8bb28c6f31945ca8b968ba32ef475745a7918a37a2158cc25085e309a105c303056104d61aa864d017f0d5439880bf04162fb418c922701b6037400d80870056098406f809b026a51c444188b4841702fc1aa801b010e487406880db041600a40b0801b02921cc44ce40bf86aa2b9c3a680bf06321b349f085a71862506c7c945a78b4e02fc36683190ba1169e1aa8731017e0d5436693e115ce0fc4295874d0c6e169c94d463795ce0e344ff80bf06aa1b349f083f10a56353439486371106281c7508c291c5a3a9c1358e6115021b543628cad1d5a3ac42458f1e8d9b0d5439880bf063245f437487d1017e0c6429586cc8f2f37546ec842d17c51ba61aa8731017e0d5457386e90f2e1264a1790870e5243aa3cbd35719fe0fc2374c0bf063245f405f83190a560d5444186e91712)))) (q (q (ReplayFast.packedGroup 6 0x2b6069861911120954175829d12ca048c056820b060902b630c812301a622242dd922304aa0bac14e89650d32426423b896718c619642788bc901663cac91c87a9206e0c541bf8459015a3ba430e828d0d8a31841ba8de8860b0bac1f6895516e9082e175820b060a1bec7b1941910fe2bec3fb91e4860b0e04580420b85d60c14580827904150c161758f63171621fa105c2eb0e6a2dc4117820a8247034c12a82eb053a25940d08739146227dc1c08f631d5230f41c7887510fe173c26481dd0d461f843fb88c7118617947f58a2f060a09e44fe8f9928ba048c0c246198c32095228dd3591ac10956928825516f60bac18180d31ec621fc3fb949b1fd60df440d425585d649442dd8255045e4e3c936425585d64944181829d01a6095424e93c70e8e2e7c3e587f31fd50956175925106060a7406985bb0e6a1ce412a851b0d4e5074458820b04ee45dc3a38ebf11ce4c02353c71306a60c6c18e8059133a40e428388ba8c334f8406943ed81a60bac14e849d15fd0b1605b916512ce11dc350861d1f0619ec37786eb05064b444a590eb05890dfe30c821f0b450bae06983ed05d61a9c5bd837f0a2b1d6c1be8c3d0b9e3e3a1bfc3ed05d61a9c1bf879b10fe1fdc5bd80d30b761d1c28a8c5924460e041c78feb29160bec34d921b24a24704904823704b60dd42cd82cd0f0637a23cdcf6316f514561c0869516f6034c39c8f63187a0e3c43f85cf0d461fdc7c1839913220bec058823d05990dfe35383ed16f60bac06981a10e72061ca0e865b0e021c8443a88730fc21f548bc874706fe31cc76b8adb25761e6c28a46a781a60bac40880b71fa61a9c11b85129023050411e8fa88d4f034c17585bb1aa5063665980b71bda102c0c68b51046e204483c418d89de13d41c3818c8a2726a47e543179ec63aa41c0887510fe07fc3f087f70fbe0e6417d81811daa491a18acf951fce00d2175c3ed151a034c4e0896514a61ce41c086fb1342173c1c786a309923d8c74585e510ea21cc43f81dd151621143fb89dd11c2237453c86a70d4a0e64544830705d62a1c28991cb261a0c5c18a8049257d26861f68a8d01a627044b28bbb14a526761a982ff238248245d149678326143c968496592ca1272458c0d306fa0dfc40dc75b0e8f545c57544af8d2a0b3483680b1138d0fb62dd874d2306034c7a189c081a70fb43a391b506be12bc069474787da4cdc25780d320de061a257c81b266d0fb699b85bb276a034c7b186fb10e63b7425785cf0e9635c499b85bb276a034c37d8f6310e63b7425785cf0e960df443a87c907da313439a873906d209dc3a391b527ca4ea23a3c4af266e16ec9da80d30df63d8c4398edd0b9e1d2c1be836b0b5641bc9dc8ac926aa5162257d3370b764ed406986fb095e2b2445886a528b20fb462693370b764ed406993a928321d1a458c4af266e16ec9da80d3071e35c499b85bb276a034c1c7837d15923d8c4398edd10ea216c39a8369234609dca2c91f10e8f191c8da44afa66e16ec9da80d30d3211dc8a485e50dde1434351874321462cac1c786c71ae212bc254829100ae438a1f6d3370b764ed406988b11ec60fb4439857d1dba53446b892db29ee0e3a1f6c3ed236a2b242ef93370b764ed406986990e6a1bec93291cb04560f0c3a38967016a0b3444ec6cf28191d1e1f691b5266e16ec9da80d30df6472c1e18f6310e63b7443d885510ea216c2ef8735133a516444e86a50e8e091ca468664933b00bc2ef86990b761cd412d8b0704ee0a14892866508ca1a8c2548d2b09e213bc2838eec92cf4cdc45885bb276a034c7b188731dba21d442d86fb1f2a1d1ca2c89670be213cc4ce85cf0e960df48718d70933b16eca4283208e8f16ec39a92fb0e8d259e45887171f2d0fb699b85bb276a034c4588f6310e63b741f68ac912ce191ca2c43ed82aa17a40ed828722ba0fb47ca4967a66e16ec9da80d31ec621d442d87350bc21a941c7866506fa46846b849559cb247924a5c5cd00f2413c2d848df8ca64bb245ec5cb028a43ea416c1911bda3a345284811850a0a4424e480d8a02330a400c28105911ed60ce95228f5f0e0410547ad89da44b417b903a8f3302fc473475389fe2d24a8e462ba8ae11d455242b18c560ac2338c61307e10e9e1d384890ea6500405142f385e60cd4a41838c82631bbc09845238a460fda330c6610ce22f842178be28ce310c42198ddc8cc3375c5ee843b1bb118ae21d84331d4914de71a8e52898b34443cc440da16a1034744861b1c31105e0fe90ca873f3d349f98395826a4f8a1c5c5e922f20a2406781db07150cfe383832f28aa3d4210bc17102f20cb47a5839e839748ec102882c835308fc11a41a78d4a1a0c1ca419986a604d20abce0517ea10ec2178bf281071bb4408406b87022ba2027c801149101060af946f02b900fe0ab8198802f2cb43528b2e8007020420b8a81064a005c07f85751f861ed4027806b08c24a5404380d5003a000c0b3803f18f632ac6528c6b06763e349458c83195e329c03382d304ce063c0ee84c5085222f47be403f8006020420b8a81002e1ed4027806b08c2021c010801d252a036406a8fc30aea03fc19281a90082020c19d815f0a7a00fc6fe8df9174237ea01fc2a9007e1dd43d7818f1c5638a47b28e26831f0b4c1338cd68107105c00b87b5009e) (ReplayFast.packedGroup 6 0xea42428466814b045470f80ef01ae19cc02f8ba51bca087c895879d053a0d9c27380a680bf1204245831307623862012c1dd001e1a8c08a8e1f0976034c0778b81007200943ba88251072138c2408485091a123c2458e1d1c320ec41898e0d05b6174c3828891054e06ac050402580e607fc06981151c3e03540688fb102f2540c0b980b31c4233ac09290290a7a1c642a890170746130418d400f9c4a003c707810f17f2044c6cf806901a6045470f80252272209435580d301aa3ec47d38d130a7a34e40b9837e804b367c04781151c3e034c57b400f811e01a408a8e1f0976034c07780d505f60b5c0818af7104a208c4108d9f0ed61dcc420805f1e32043407e81e71c2e35cc5fc80091a7200e470e812b014a122c0ae939f1c320d142838f091e1500360008e1b00d2388c06981151c3e04240838e0f1b3e003470e8095001e389416b8af6801f38741d481071b3e0424707810517f201a408a8e1f1c4612ec06980ef0d46009470c800f0902138c41188151c85009625d803d0d9a120c8f488251046009413687ff102a0b441e9912319c9003e70e8095020e367c0848e0f00d2045470f80d3001e38341688af6801f042408281151c3e003c07e82bd017e490207ecbf917de09946f2400d801a003e3b78829001d003608a8e1f0976034c077800d09d1003e06981151c3e12ec229400d820e367c0828069022a387c25d80d301de20944108fb101fa003478c800f2a0635cc203853d273d03f60848e0f020a2fe408a8e1f01b20b5c1688e251c1a19cc07e847f00660e8c3ce88690c2e197a07ec1091c1e0b4470682d71c4a04145fc811501fa387a000c1151c3e388c25d8001051a38741db84c7190204140848bf91c1e0b5c16884691c4a383441283130ed603f6057849b186638645f780fc898f388c08a8e1f0976131c3bd882908d1131e7118001051a38741db80d1098e2fe4087810d1c1e367c16b82d11c4a38341898481174a21e42e28de519d6521410f9370898f0a3470e81151c3e12ec2a08e0f0226367c263817319d515061db80d305ae0b442348e251c1a2094189876b090232dc17e886689cf06946b944c79b3e01cc06a84e6851b045470f84bb01aa131c41188150ee60a3470781090226043c6408d9f17f2121443c8ceb09cf05e4a818e210ab640a2146c1151c3e0b5c7128c3f0519131e06981151c3e03bc271848519020424aa18e0e8003045470f8e23097600046408105020e11a45fc80631b3e045470f84bb01de208478c81792a0635cc8648e2088d3034c08a8e1f08a703bc2744001822a387c71184bb01a603bc06c808f000234e403281e710821e1c410883f09c6122c70c85d30a7a150488f8e208003045470f8e230976034c07780d901ae03440008d9f021a412c5fc8e0f00c600e40048e1d076e114c78c8d7308d2401403f446997f203445f7812b201e4e7c38c855b0ac63884260817719d5114e06981151c3e03bc41084e30206122c712828d81823862004cbf90072018c707808f022a387c25d80d301de035c242899309c647a414e82a110422fbc7068f1900be47346b983671c2d000604781151c3e388c25d80d301ae114c29e828d0ff20034031800100122fe40878e0f098e3874242899308d20a7415482a10cb637948958e0c898f018c5fc84511e0d0a3606981151c3e03bc06c882109c6122c2428e191c3a447c7838e21088e0a32229ce2303ba023c08a8e1f097603bc9f780d300c62fe4228891281a7045470f80d9084e034c710843b086a10bc5fc8e191c36043c082810d075e03047078c811b3e1074712853d05ae131c71181dd1e22114c2b180651a71131e08a8e1f01a6388421d8bf9085e386c21a8e19084e04346cf910502de34e222cc40d1c39114e08a8e1f0976023c07793ee81a7114c21381151c3e036422c80c1043218b470c855b0aa6034c8c38d391c46043c082810d1c3a3a0c60980651c1e32046cf844b0ee21fe40068ce505a2196c8228e0c88b3114c06c8e2508b2386486b9423223d116608a8e1f097a03bc21b8bf9021e04147078c810916139c2254453884e045470f8fc71c3610a4a308e1888972e947e28de4881b06942d68d7285d730cc706420ba05234e208ac1150d86389208ac11117f204546cf82eb1c42082c71183edaa0605cc2ab937319d5082e1758e210416045c70786a302222fe4031810b190204546cf80d5099207748eb8fb108b60fb491f8111022a036406a95030ab642b21f6cbf91b3e540c0b98ceb205214f42ad840d1c350c160bc8d9e85d7044408a8d9f051b05e45fc425588963c42052c0a501460a840d091db1c19082e0888bf9022a367c091820b1c36131c08b8e0f05ae04445fc80630216320404781151b3e03bc229828d05d61dfc3b9825506090dfe8148cea84ab017401c861304aa49d414e80a5223a1204675852f0ce10c160478bf900c61dfc3b98e0f17623792175c1151b3e07747608e22851b04546cf828d03ba076471185571a710a361058e1b098e045c70782d702222fe4031810b1902023c08a8d9f01de0354068877f0ee6540c0598bb10aa215740ac8de51e1243aa12ac3f50f1a120443c8cea8417044408a943f0416156ca81420b82222fe408a8d9f024705e471040d397f2387c7e3843721ae3862059cd9f17f2540c0b987b119d5)) (q (ReplayFast.packedGroup 6 0x54ba025c0631a7247e4226804b1ea638945f58219077634ca025c1e702a2388c2a98b1a808333ac0078d9f074a12e420483d119ba0f4c38485110a7a17740a490dd11e606e469c88511ae6077c7a9861e804b33ac0318031023604940938d3923f235cc0ef8f531c4a2fac70d83a5097210241e88cdd07a61c242f1861f11e62142009cc810002022423084511c4220d470d4011897a12ec7128e991c45003e000801117f2003c69c8167200633aa007c01117f2000400780251c3e004c0008ef91c324e7c29e90c908c23f143978e1b009637947078c8105523d92012c0111f862fe2009ce2102ea2194675400f80222fe4000801319d605d471090c71ef238646b98ceb03463e3400a842708ba113c70f894f0202003c0408c80802b0004044401380222fe40008864802307fc039817302f2540c6758e21024a005471180110ab623140af89f301d241ec9c884231c32387422480c91c3d004603981ff02f2388400a8e2302e633aca81894f0082009400882130a5e386401e81f91c2e35cc04881dd01f2018c1b5831b00263edc7c491cf19020a7416d81a5201500460fc80e701b6388c0ee812501f2068418d814500a215442ae8b87002101460b0859b0e260d2a009c3971c1d0046039923f1c32385c6b9894f1c360494031853d0aa215740098c8100a6004481c91f3251d0096020807303fe05e47108015129e388c0ee817319d6540c09280f900c602cc0af87190a7a15446c580511902025c02990df012e386c18d8f09199e421416090eb1c1a383c70c923f004a3ce2028c12502be362c2a887191ae6388c07c81ff00720694028809f063605049f1805f039e00b404e85cd1c3a0e9c30583f91c31017e78484c121d60efc70c83a71c39014647a8212808301cc0ff81791c4200544a78e2303ba05cc6759503024a03e40318001013207cc807939f115a14f40238c81011e01040d0819f23b60e1c70693ef0ba60b7441d8e25104e3f2426b8e1f1f8e387424284e2808f026493581bd070e499c05d4041a73e1544807812500e600e429e87190132386c18d8f0900b24acc87590851c3248fc14e8805216900967d890b48027385c01c808f1c46018c1d390b51c3a3ec4ab388071c1a0b541718e0f0d7e3892008ce1b0122383416d81832ace1e1400980111f623fe413d8407053a3f1c766923e801f122c004d4032135001e2a9856723f100060048e21000e2fe40008c81020e0c12000c00717f200247108001022a387c06a800f1c3247e40bb883519d6386c2b39028801f009406880d90002035c0078d9f21a6001c5fc80091c42045470f80d523f205dc6759029024a15a42b38561202a130407a8e1a804b000408a8e1f090212142458e1d1c324ccc0038bf90012388406891f902ee33ac02d8025024a40da012c0d5024a0102007c00717f2002409140078002034c08a8e1f01de04140868c811b3e001c70c848b001e103470e84b72085003e0828c81022a387c0038e190916034c077909b0ef620a42754007800e386c00080d9075e111c2af4007820a32040868d9f0012388400081151c3e03440078e1900a2001c24084851c3a16a499985ad1ae606940eb8025030a046c09090391a7215a4aac40258f3e20a46874007822a387c25c810d1b3e041464080091c42000406980d522ce20944118fb1102a1dcc43c8ceb004a001c203853d0a86082a012c1051902043402f8d9e801f04346cf81051902034c08a8e1f01de122c0219167104a208c7d887ff0ee625041e88047014634e42888ceb03423402004c001001e386c0128c810012029470c81151c3e122c0878e0f01a6029c7128cc910461dcc22540a7822a387c24583a5097201a406980a71ae616b470e89330a7a3b02053c043022a387c245810d1b3e043c70780d301de06943d9854b0f9a0b5408d811f0a22385c67584c5009a0522052cf790013009464081151c3e003c70d800101a6036406b80d1014a367c869800901ea03f470c80a71c3a44fc29e893281fb367c06c81151c3e03bc27288251f6244fc29e8cdc81eb383c6f280fd1fe22e92053c3b108aa017430993570f1a148c1fa913f0b5a155c80d840e8013034406c800101ae003c70d8025014a367c8698c81022a387c24084850916387470c83b1014e1dac00480fc814f120400080251902045470f84851c3a122c70c85ad1ae64ccc2d480d101b2035c0078e1b014a367c8698e0f097201a489f85550aae1bc469c866f03be475c71240a583fe005202fc0ef014612fc22c40258002041408380159b3e0fb45fc400f800203642a9844d1e764692006c44d0ab2153c89b40098c2611549154001822a387c71184bb01a6000470d800d190200946cf810d02262fe47078039001e3874242800913260bf48f4400f821a2fe401c81131c1e003c08a8e1f0976034c077801509c647a44118bef0ee6219c14e82a105d500560898e0f011e01a408a8e1f0976034c07780d901aa1204245805f24c2386470683b105a211fc32d80151f5a3fe43bf927103c634e46b9812b0081005615082d1076201a413e91ab042a00546f28f0b0a1e029407a81e303ce35cc0958d38814b3ec4203853d0a92442486e8d38804b023c03481151c3e034c57b800f022a387c25d802517f2043c70782d505a2385c7068469104620543b980a51c3a) (q (ReplayFast.packedGroup 6 0x46430690ef06321fec9a3410d820211cc23785ad013a45a43ef81f1203e3f2c7928bca82031714474810d1f1e0402086c5c5264223a474a85b50b621bbc2868109016a439401a9101021a0b049d782f3063504362e285b50b6214344748109016a1a6499081030e8504262e2947d0d3248e46698801252504062e293210d3211bc2398cd10202066c80f8103047a22a2081d0e5006a0d9c11b92f08203171423993210d320dbc2d988f5050a1bb43778035047a02d419082cd1c0e227207ec31b063a3c8c093800881f317a412982390482531423e803481eb0e0448740f1a9822e3c48640ef86fa44b455240d389f24522064d31705da2bcc2168ec30e8a3b12060cd1b26ad02ce91191c0814b1c4c94c869b0e9a19347ad8d99014a2e34a258400814b1a6c18d823d046e4a6415c86c50daa47f41a5834f1a4e2eb40fc8f8d0ab637cc99189d909be407a031c0a500820d4c18d822b016501860308c2080a314ac1e24041814a19345aa80c116a6018c53c805104560102060c653014902ce059864d014902ce059874d014902ce05286570166010450c80a5162614ac03e80c106a60002060c0a523fe47b47b7936f15de0e041a98c1481670104052824706a6029432b80a50e261ccc7e28b5514322c4c2cc807d0ca6029c0308c210d86471462340a78ab6153c3e3925880832b0c6a68d5100c629e411f823d014e28645a98001014a2c4c043807d0e62010460140a78cae02960528b5316b2028c23a8b310d122b0c1c1835f030e018c53c80ad20ee0e3c1b986a320762bba052cb5900c606a453c40a3814a2bbc0318a7901462d6405681a91a922d3c1bc8515136d02960518b5900c629e40568373035235245a740a396b2018c53c80a3014e2bbc0528ea9015a2d3c0318a790d122cc418b8205136d029e052806314f21a5449680ad051244b41be8f63169e0e3c43f86a30fee20bc33d839916a60bec3448f7f166202bc4f440a580c629e41bc8373136e2bbc81d916f2259028e0d48b52814354d4000406380c602843458b530caa2d641bb80271ec626dc43f87f727d642f2050cb5906ee02b45a7406394320ddc05686530c9a2d4c5aa805f8bba2442028c69b0bf6185c381805116b24cf443a887310fe216c76e87f700be2bbc0318d21090e0de44db406396ae35248d1405f815a0dcc7548feb1eee081417d8689136e0b3405b8b3080a31a6c0288379289626da028d3130e9a2d54561870b0d361bd4056838300be4d84448950705f61a940288aee80bf17ec6a48689231217145984051929a2d5a025c37706060e0c9514043a01e2e749ec85b2808315e450c8c37162619343a68b551eb61774561824d0e1609c43dc87b7108a213c301842b18d100e6a2b8db8804b036c0fb81310069008e1b388d4802b1d0c3a68596802719cc7754011803a454405c400f899a0952004c14900b20c6a003c74d24090006000800f1b3e00445fc800721f247e2003c00f1b3e083c00981a1001232040088bf9007203c4031808f000e387c0078d9f0d861b547128e0f05ae005405087711f7a33a40ea95131c45005614e82a1055238340118de48027001c22d8e1e8023001c70f845f002900260078d9f0012071c003908f1c3d00260078d9f000208340408bf9001e367c0f68d3902d2439c6754007801e367c1078007001e367c00081c319d600245fc816921f234e2004c081000f001c70c80131a720094074804b17f247e40b48ceb0a5e00241d78443223e453c78a841f0a9e179c37840099902003c6cf802503d607c47118e1b009613847e380131a7215240218e1d000e38645fc91f902d233ac297805b03de385c00480db002203a407b804100a2071436440519c2e35cc0a4878921020dac09492150f3a196c3aa8e0c8097001c70c80011df1010e242893280831d1471240258012003c5d38d9e8027002400791c71b3d00260038e191902003c6cf80011df22fe401c80130342002471091f9087605dc67590dd20d2009429e926f075e38746978e1a804b003c6cf80130002001c70c8ef917f20024710817719d647e486e90690e3214f4092843b0342320401c8025088a386c6978e1d0a0e027470d805b0ada130481c80f509024cca012c025028a453a004c31d001234e400981a1190200040038e191df22fe401c84e1001e367c86e812500b614f42ae855b0aa20c6c7848e1b1f8e43546978e1c8013004c0d08001000e386477c8bf9001e367c0b48ceb037235cc0ef852f19022fe401c84e108aa010470d8fc7097200941f88481001101065fc80631c1e023c0608dd11c4a37945f793d6804b383c64086130c1e37945f782cd1f69004e007820f1b3d002607b94030145001e0008007084e10dc0448bf8800f320424583c309c2003c6cf8007001255240094009801e367c008848b01ee002414e83a08013003c6cf8011091603dc01281a10011009600786d71b3d004e70b8099013602741b68d731c1a12ac1ad88fe800f004c5fc8c811c1e00943ff801317f2383c64080250086001c04d809d1c1a38741508992804b122c3ba8817104a219c5d28cc9053a0a846f28e251c1a087c61982f1052a387432d9040800f383c5fc80630916010c047800f1b3e3ec43b58cb717de09b43748ceb00b200940208e1b009641a486e8719000e158c2ad8f0921d2) (ReplayFast.packedGroup 6 0x54f46344151a492434209bcafb15c601041178a5315fa211477f8aeb08ea2c044228eff15d604c63a68cd080832a8c57e85dd0262211477f860315d60f2c23a804109322c02098c24d0f7201f4138412b89e23caa091c5df2059048624081b6823f1654a12411ba70a47aa08cca97232e4be208ac6531111043e3529345021b494c9734109826e08143ca410782e62632081c2790f5d005e00b94f915d1040638192a281fb17ac30a40cb8b821a343ab40afa9d6305202bc10300ae02bc7a389650b8a488c07e8101019611dc23980a9006a041c77992c8820f1d340c38b0b0196119405686d1281a02e406b948304ee2dc49268b748203015c7a385c5020103f602b8f470b8a03f4080c10700aa0402083c32100a60406368940c81fb040c02b80af1e8e25942e29223019611dc23980a9006a048c0578f470b8a488c4b28057019611dc0548473006a040c0808ed101fa08848958e0b06d1040e02b80af1e8e25942e292230e9a1a642808f930fba3ebc09985790152042408381e1243e0bfc560820f08ca11cc08f91eb0b6606040808c5d013e1d747f9810304ee2f0c67d810d1a8215ac517410d841e043439288750f42216c8928973299e15ac0d7895c821b083c7818b730bc219a442e8847146215ac54694a3299d040e0808ff30eba027c2bc850106d20df408d810d247a08a437c822b021e040ca098973299e498a087d4af1a82498c5ba410d841e088408694af1a8215ac9318a38821b040c39288750f42216c08687370e6a4a74977410d841e0434931856b2899043633192c082073c0c0814109815e3d1c2e2922300ae14047d780a90d320eb43688300820f3d1c2e2922300ae14047d7874d030e02bc5ba818716e2061c0f093f7045633ec518930d06d22a34426837d1715040e7c08b7280af02bc7a385c524461d341e180570a020fa41ec83eb07be092c054810305fe4fdc0c38cfb06d20df45ba8b71246228c45468b8b1099040e7a3805707d20f7c3a6865882030a2c9b740a9805e511202bc1031e8e1b4434c812b247202bc4b285c512161d7436086d3021a0ff405683c30e9a015c08080a90b6213e437686ef0a0e0da414f8223043e1914083865502122c2c08a8b728213478c0c34107815a16046f481070df61c8443a882b0a2e2862083cb731452100c5054057820602bc7a386d10d3225942e2812b1216036491c8057020e1d74a3e86c10da604341fe80ad07861d342e781210bb241641b490e30a0e06741488223043e47cc90485550ad21c640c38b0b16e6042408a83e1021e37a408c8d6c822b331c781888529623b7442c91a316f1043e1c18d188213061c1e1810f07c20424a328d1905624f1450541099bd2532c08a4103815e3d1c368869912ca1714095890b01b251f405683c324461d341be94290212173c2ec850728de41ac3048cc7187a040a084cf47015e1b4434c89650b8a04ac485942906fa48e4083875d0d8204341fe874d020202a42da85b122023dc427c8507053e04249488365068209fa084c0ad078608ac3098cc702061bec3908875108a20ac08488630c0e25ca084c0ad14f6042453b851682573d1c1e180af12ca1714911874d08ee484c08f9321140204ac791821f0442184c2d7836906fa331c0568103030e382ca92412b8b8a488c9908a0112ca3b42087c0ad198e040a086d2131e8e02b41e180af12ca1714911874d021e4c840808a01021a3b4410f82210c260da4a378cc706fa061c081410d821e04047a380af12ca1d342e29223264228041e18ed10456087c309810c824716bc8fd410f8aea3d1c36886d3015e25942e292230e9a1a6408f947d1216036482c819d024200d40f4810e82433d1c2e280af023e51f4368869912ca242c06c9059033a3b0428380d70d821d3401983db075e0f541da865901661d649ad410f8b8a047ca3e89651216036482c819d1d82141c0569223006a33bc86b810f06d22f0c10f91f312a21c64a26818716e6278451c8a2113e20e0c8fa410f92ca17144859429021e51ba08fc46f0b5a047c28385d708ee16b474087192319047e87a836a821f088476841018b8a3d1c911869908ee04042f2947d05221b1c0548414821b0da41be8cc7015a040c0878109021a288ca269374821f29dc3928875108a2a1c9868a8a821b042405688b482134bbc53d86870d160ffc5b4410396163c0c54988b51461040634c85c508ee48cc3e085a30cf61ed40cd86b3082a4a4c83340b38e2a1c4432c40af99a202bc08685c524460424a3e8101016602d408785ab2126407c3e2819d276a1a64081823f2412423c7a0865881671b4c059411b8686021208ccb730d4a28e208acc3d141502ce080810d0b8a1a6462884ef01d602bc9118109016a043c2d593b50f8a184c0ce810329063d048d88658815f04342e29223021202d4087819d28fa02bc3b093b50d320a1414082bb057a00d494980ed07b615947a0911307b240542c08597015a19644c080b30c6637a40c38a0b146e28e4514857b1441043e8908e031f29043634c85c50e8611bc080809d021a4e2c80f410d821a11cc08085ad013a1a640878f252289043e16692f1016a0a1401a410d821a11dc08085a908e611bc2d6809d0b8a1a64017801d21c64e2c1b790cb203e0a0405784f5059a31747a2820f21ea51bc38c81591376))))) (q (q (q (ReplayFast.packedGroup 6 0x42dc1a3871909fe496c34d834481a3163c85b8347004a1c6427f941101a2521c92d941f0e820f9c1808abb222a0d12011c71902b226ec0118350870b0c8434d925b070a2aec1a3821923d617cc32c4385a4b60d1c10c85f10cb10dfe27f831305fd0dc688b86d51f950d1e8b6925b0d3e08fc55d92ac8433170c9f385910e324c4c90e8218868b17e4877801f15c10cae65f94bf176a21aa194c09d0a7503461eb9486818f42bc21d829e804b1a5438c84ff031249648df85f70bd217d406883210652547c0ac89bb004a16b40638351065619eca54914086570bdc0ce92f4818f47fc063867a81a313fc92c85f50bee46fc0c48695027e47ac78680d101b6037455d8b8f24be0c644569160865313fc92c85f50bd246fc0c486950e320c84194802902b24b143a9858f083e303407494a923fe45041a8432989fe062434a87192072026ca6f86c51be50c0622a831322fa05642859047062626ec194927b003a00bc0148719241a1104180832b166641441909085041e07dc80f869303ee313c076834505060d4416480c7093619ea1a2cc49217616b433d432b888e115c9064329803a00bc014860915d90c4e18981590e320ca4222920c8653115418943238eca542a189c031062604fc8a743138a16056438c83131b3a349c43880848627142c18993b916390c4e1a99008861717ac1e043059b164582180c413241a26cc2b942fd9ebe475491642eba75a357c16342e385c60bf4a17908705d50b8e27f82e321a10bae175928085c7142c018801d05c6457a17ec4ff22be15cc751857085e7184c8e242eb803a008471e815c810f022404380d92a290b8e378860910950b762f78baf0ce6191216dd08f05450b5672a8bfd087210cc71742d18e2e4272160c6590d5e464200bc01716e50aeea40932f0d122d02158c2b1274615e41fd83e5245a15e41fd83c328722d92158c71d06e906e609381b900110aa67e29257063d0a9e27f883c85432f8c6db826b1b4d0a7e8578be10872374a14ac3530cae164409a428d848215342ab883285173024000826b182d09f618d8323202a030213dd227117906b61bb868b0f9206b486742538d1221142de83cd04a509e611b82cc84eb146c71d4271847e4c4a081c6870205099623b9093229102961a980a484bb1bb427f825783321cca12ac84504a714747eb86068497161c99242478c9a09061a98d988473172c2808d6b228e065411c83b1278245449e54239a2d22592114c31b044727542f38918843313fc784930e81f3530407c404b8e0e012a01fc50f007d08360f78370841717bc59d42078b964af2100d4d9139d002e35b800a83e7091c7004019996600620f6c579183907ae28493fa83cf0dcc19441e3870630f20f0c699176d071e347893081c30de407041c386ee34c41c0827913fa173ca3481810f5616d2066c34b069a08740668d3c836f3d341ca41af8d1e512a0d5cffd0c2644ca0d2c381040d063e42f93d0807700ec3b3818e8347460c3a687ad225a13b435984a2830b412485c90848307510456b41538a56054a0bac387225905a64a3804082c335848cb9344826314047c991650f2206f4968412b8616200207cc0f9071504663508fcb2a520b32066caab06820d1ca0390b281970dec0654041819a2bec32a8040819b27dc0668b011ec621fc3fb887d0f2621d44158041025608ac1178a53064204cc08c898f04ba350c861826d02fe255c85b8b5c823301048998063015a255c83881190a3d04ae0668b011ec621d4422930d15fe1a3c37d804102622bf42ee8603018a0f0c0958aea8263193c020411987864d3c57540cd8cae01064fb8131160203347ed811915fa1bf438f887f0fee010411a823f14a6009c6a18fec8233191c02040cd82622c0457189f70232033457e86fd0e3e21ec3de8041035208d4529822b060609d2066c0cd02622c040208907046a090c11d8ed9277103360b08afd13ee04c4066416182622c044fb811915461c0438f887b0f7a01040d4823514a608ac9ee411982322c04098c653008104662c68ae280832b8c57d89f700fa05d40b48aa30262018c1e585890e9a0104575868916fa05843dc880f15fe10fc326868f09c22bf4126811926ba09ca098c64d026105d657189f700fa2bec580858d0e4a21d443e81750f26060c1e183c915d60cac09981451a8605fa0c1cb0115c627dc2c6872510ea211437d8907239648d457f8a5303062bac0c483850bb640dc832860283071a2498e907f15fa0a4c4c7417590561bec57d8063015a0f2c49c919b2032095c5758aff15f22cf4529416993ee2b8c1a9816927c6083c6a1807d17ae14ac0ba416986a62b8c4fb8afb00c60f2c03e858902d204dc60b8fc502eb495c3c5413786a61c4c09b416986a61c4c7438137864642aa098cafd0ca62bec0208aeb1546195c4fb8ae31dfe210c427870d026e2be2020c4751602010432b8ae2808327dc23a8b010262294c117864d008104c623a8131160105864288aa302c22bf4385824d24aa187a0b0c65b030e193458040cd95462c0438080cd15f606a452983331bce1fc2066cb01030e17bca7e8aa30e02241c23a82010e420e3c066887f0d461fdc71d8a530d2a408c33b93ad0c8a0edc4cc4137954627dc38884ff0b22193457e870b049a194c57d865715c604dc02088510456) (ReplayFast.packedGroup 6 0x6a406285db28de04c436f8b6a835b145402b8249047a08dc0d48cb3139a4ef45a28379169e1a1414f418d8b9a0632065cf6310fe1fdc43b8875035a25943ad80cb06fa30f42e7902f043106b615b8f63061221d442286fb045606b45478a83261a1c64283946f152a42142ed805d20be03148b28a70835b3d8c43f87f7035a28cc99f89cc835b3d8c43f87f710ea1bec3458ee70bb651bc51281ad13850c2602b81311ec621fc3fb887710ea032c10c83130b0a0c22189c6890d1629c2184c12d14e20f7483f8a7d111a25d210cca6f0431032e3798a33151e2d1471d80cb06fa1d6c4e64219908a1274a248249169e08ac9f4930d152a06b44e8413180ae3d8c43a86f31966086411b823d0a2a04c44e68b4506f2534c14fcb7703c70a243da915082633d8c10c822b0a7a21d442281310562078a10cc5150491078e943930d0c0e2d2c1e183cd20fe2d8413d89d082633d8c4398edd0df61b7c896837d071e1a8c81d82490456031459f40e58bf604c438e81870626078c1af847501ee14041849087285e0a7c10c86890786039434a939900821c8443a887f108a1f843fb860704560cac9988ad28657078c149835e86270864344812d06be078c0988a63079203941498a88843304b423a8a6d06be078c0988475030e17ec38e80f70a020c24a179087053e08648a6429f8496312c78584b484970a2434a912d22a2401c33d421983c611d42fd871d01ee4e64390887b10aa2ce455e82190e1a284210cc35f03c611d41498b3e83c704c423a80ad00c64fd414f8abd124a2c249a08587049621d4439887f0e6e211441587d50fee145c37186e70432078ca1d92ff27e2180c79486170992224a14fc47500c604c49fa80ad030e04b4344931d0496298c5908425095904c61af94e502621bec39080ad053e04b463b847514da0d7c0c387ad0082284c43f87f7153a0c4a14fc0ad08ea061c1af812d0df61c8443a832b053e018a195c37314da1eb402041318c9e04c214fc689079a0952098c32b053e04c41af80ad0d12061c3d6900100810caea2d835e86270e3c3b28b051fd60b3e35185cf03fe0bec7c182cd8b8e12bc9a68990853f11d40968a6d01b602b4327821988ea2af41c1812d14da2484492871d167e4cf461e838f10fe132435587f704321cdc1cc8e8b01fe07743e7824d06aa028210cc18706be2d3c9a4837304563484020413188ea0d7c0968a6d1512543407283c3079a2f44031412d9ec621d44228219025a1a2c14e83590a09047e0a2811f22f904b634586fb053e0a743c08f77025a256c7b1887f0fee21d442286fb043204b48f29419246a531c4ca83c302610a7e096829d0bf60a7c08b805713590af611582b780ae092214fc219053a17ec38e8cb3093a0a7ca2d814527c64b64190835528360f641f585471d690a7e10c82798a024eca11cc2391f2508661bb86fb015a1a2c7bb412d825a08bc11581a104920deca7d8ea900ae0102096c1a106f61a2c1af86dd26923d8c345887510fe21143fb86010bb604b40d6c1ad1fd904b60568a0d1459045e090822b022e1a24096821906f6301210cc12d024208ac08b895b06ee0c0c7b182b710e904b608b89710d12048411585c106f21b7208bca870d1a1204088d367087903de07b8157041d03de011835501ee055c011812c81ef086414f815701b6008c5bf811701ee2c7c87e82bd06be1a2455c40f781b64dec04e8c7502ae008c14e80f7099613dc088832b0d3652fc13c83b723d503de29e80f71b81045e14f8c750432055c06d80230a7a0a746df81171b82121415e80f781ee36f42178f651b8643cc6dd40f79b8203dc04782cd1b7632fc88184350ee2370c765855b0aa61cbca148d231b8a36c46dc806523850b361d79378822f36fc14f8c750432055c06d8023059e36f484881172852044434d82cd1b722f5c02c8c391b76122431b835f211e2c44296843928bd0b3e6df829f18ea08640ab80db004626d41fe908f0a6236eca5f8489057b2c7c1af8b10853f055c68680db0046086431c80bb0c7a0354a14829f0f620b3c0968cbf229a0da415e831a859f14bc13f429f80460d52134c10b2121086601191c882af051401185cb27ce5092096d50b06be533a063c0c7215e10d414f410782ae14dc13382691bd2303c4a840c7818e2f6a01cc38d0071036e2c780db046e53a206dc31b0046492435a858f09fe1114868871106a903467018034804b50a4477402381a200941a380230d6a1c6427f8f090b1e55448238159243a43aa011c3470046086432c402381a208f418983850046349c18c80d08047496c38c80d109fe3c2406d8385062605641a885c9025a14ac01485db068e086401285391b1e008c0fa819d24ce40f410780290d42120430b822b203e0d146f58391189612841678f0f072a0e5c1d081071bbe36b46ed83b31bad0e865f38bdf17ba2f4c3bc83b2820f041c48a43979b3636946d18da91c2a0eca083ca99020d0e5666c8ce119b62e5c54c8ce2825b056409e812c870b036c35085c9222a0dfe17286cf1371036e18984ff23621c640688347004a0fd42e18539027e1a6c06d4345aa16533ca6b926481b7130418c809901b626e4638834a862718a492d40d1870a516c1c280d10b1e009438c84ff0b8614cc8f783d70626496c1a2837f0be633c463e4345804a)) (q (ReplayFast.packedGroup 6 0x3fa445c41658fc2059207cc16701f206d40e081d3012a1a5404684770afa08dc11e8cd11f2a4b448a481f70ebe3b0453985d9082a0904667867a83a71f8404a808d0122024c11b823d2296078c47e41c181221f8404a801301260704124917903ad070604a808d0afa0d8c2e280950d2a1d0c046857d016e190416241b581f206a400940f9812a06d42f480f90382236463c81db05e2015c8e641c184561f843e4808f01260ddc0ddc2af060607020dac1b50fc21f2404781bb248a07060488093117e015c8a588b8837702443f0809311b2452c02b88d2836b1f8404880930376249a0b3c0130de6059c0da85bd0382074c11a88e306ee53fa0e9c7c9045605ec47041c189021f840e08095002602440498235049245e40e4d14b1211070604887e1012a004c0468093035208dc11e914b03c624220dac7c9002624bc11a822b02f606a446d417b811e024c1bb82b482cf004c40e817b0d1221fc3fb87e1012a02340488093229624040b38b4f0b8222aca71819522620dbc1488bca82cf02541bb837911b645e44554095812a004c0b38942812b250c00992dd0026061c0da893b0e2e1bcc04880950126070432389271ec61a1443a86690fc2176c8a58909247a24bc8d985bd1166218c1bb851511c5070600981b51276191c8bd809101261f840ddd14b00ae24220dac095012619aa0d7cf63002505ee04a808f0d1245ca0b3cf63224e44a207cc235002703e447088c700260de4048808f01260c0c0bd816705661cd40d987a30fea3fb20bdc2050025059e3e587f31fd9004e00988a301f222944a4808f0ca61934459893b0bba133a07cc167002602340bd857d01f2249449a8689115e0de42e086f501220254047886d0e76207c3d28493036a0f0c1e681331f26018a0bdc0410122024c8a587e70f460dcc4a480130122023c3a688af230a231c2dd81b502663cfc47b864d1d7624ea0b3c167128624944a48013012a024c8c185bb0b8622bc03183790dee49348ad89350c9224ea0b3c1d3129105960488093229503462e3819522ee102c41682851f2a034491b926f2765004e4a481e50026127404681df28f5004e0b2835302ca004c0488095011e327c0b38d7e82cb0104009838d0122025404783811b0a32a40de81bb1a0e372c47b80910126452c3f187d907021c1c188829a8027024c04880130b9e05ec02040138122023c04981af0026059464981c10082452c3a691710fca462449a885f2252250a0bdc28b1d9d05960b2827c82cf06f479f4165835e05940de816707063cfc0e44167835e05940de80130376024c79f838d1b5633d480781671a8905960d7801302ca1c4430b808f012605ec645838d0b5e32245df857122c6164c8c3417b870605ec0e4c38111d905ee047809306a632220b2c29f002605943a2809317060bd4352894282cb004c0d78617272205940de8f3f071905960478093191a186c63f81651fc6322a0b2c08f012608642a4939f18cd004e0d781e5011e3ba400992fd044e0a5c07381930b5e44f438887130e1e05949c8893b02f6072412787451906186c653424f996232f46378549154105ee0f281bd02f5089e336944a835f07940d7801303ca06bc774809105520a5c14c80eb0066089c8ca865112764e44184824f1ef63ba404883130c361d146ba43139ef602443a28d82861336346bb861b1b0d0bd60f2874d0ca60c22154c1e50e9a194c49a86f5061106be15481af05e90c26048809315620104470893522961a2c3f4912f0e750bd604980911af2250c352827c85531a8c14fc09101260104927828b8e0609f6326893a849f024404a8093008223844a1914b0d0e48443334241811e02540498c8f01d6137426c888b127632d412f8c8484330e0448141e58d36512a0efc5c71e7e04ec35341d7a29623f20e4cc87198a186c65d417ba6ee0c8207dc0cb0cb20c7402c80cd27c60bd40658b730df603140eb872110fa1e4c07d90490392542405c8f75211a206207dd3e3041e109c09986ed018a24ec14e86430e7e14cc2bc92c102f605fc6dd814b00e61b0436886d3089a22dc6608db11b7a0b5c07d8f9b000207540ef81e50686067c6be41d7a7c6032c5b983d707be072449e8e108393045c59f40cd805200c47088546819736643a68f5b0e26192c18d831d00b204c43778881210a032c10985cd2305032e389874d1eb60c6c09885db063a04cc3258579018a03340654131860a2eb44d540cd86360c7402c874d1eb61c4c32b82a90c9604dc3778881210a04940ad855b04261a6c8c18c4703922ed46f5899a818b24ec65980c516e60d4c9898f3f0e2604cc02c86530e9a195c12080cd1eb609f4154864b1ede15e4000828d069e349c2a88d8b0ab6084c26090852072176c1df93e123060a740e481c5037e34540658c47297e2e4460486c301fe3a447198131035b075c0ee8d80826330241698067064a1dfc7d0877304d60a2c88c8c1a8197195c5938b15049e2c32062c0c50262032c11a821906fa06b210cc0c5019608d4098838f0d46127405f8904835b02fc1b441319ec604c443a80c528921bcc95b88630d1a2a22098c87f0fee031402b8a71142a4cfc4d840c59966145402b8249045608dc11e81ad0df61c8443a8845261a03140f18b4a818b145402b8249045606b437d872110ea211498688731dba) (q (ReplayFast.packedGroup 6 0x1b047b88245014e43fa066c05d0e2e40541798625019a3dc40378034814f008c2cf4083806e029c04186130ca6009c11a950b02390486a0783208183017406040a79182020e32c83530e9a04dc7b38d98808f00dca30804706a6020c0538659046a1824013820f2a1604748d4863f094904761079461201219848478531093e3f0208cd01523d61dda053c0a70106046489987170c8e1dda08cc1190c8e529208cc05b0e2e04fc29484d106a22e3c17f4113aa1602a6a87812d299d029e04183208117382412f4083808e0d4c04187171971020e02383531972017430990ab0c2600dc041805d20920914a0d85f30b923cd43224083808e184c0378319046e020ca1790ea810706bc1a980230b3e425a037c05d00563acc12285c90d420dfa023c0470e2e4d1c1a68b8f0636096c38b806f05e64b5c0664047808e0d343898082808f011c041ccb90635011e389834f1ede4c4a01bc0a7010600dc1d78d1d0116011c5c78120808f00dc1d78d1d008e020c05380a90226074a054c08b075e34749098e7e81170ebc0238d1d0152022c07589532b4a0d42054c047075e3474054811381d6254c20d94f481530ebca31801d0052107c2f38c9d004606ec92440a7806e0ebc68e80a7221602a42b19258814f00dc0538627284d029e01b808302b236441d78d1d01be029c7864083806e0ebc68e801f005600bc04185f321be08842109187083e438485590872266036401185c90d32242a041c02f28c20ebc68e80830152158c37840a9811603a40af4083805e00ac00f83af1a3a020c91e83f71de60c6c1a9946f0b39020e023811d0152083c2e58f4f028a14d4045942712a6020a054c02f0056007c1d78d1d27760fdc7798113015204644b740a9875e00ac017801f07ee3bcc9dd869d0152011c1908ed11f3a071425894d508362c1c7bd81d28227552408983511da2096446f830e823b007c1d78d1d04fe12941a986f1063214a4768802707ed02a600f83af0152107c20e91bf023902a601580d901d2134c5b1867d0d26421a023c047015217dc09782910cfd02a60238cb3075e34740a6801d286602a48669463245e022c0059088815350cc00e83af0bde17a46068c9d29524922023c3af1a3a011c0b280a90299059602383af1a3a04bc06c84d3099a059c378816528de10820b3c02f003e32cc2f990df04424c4c32c4165803e191c85590870a4e1a6424e890a825f007c1d7841f083a4e1427f811c808f0ebc68e804701b2107c20e812f046e0b62097c023029a059c4388dee808f0ebc68e804701d20e2498a8197050a0532023c3af039232cc68e816506de011c190916d12de01748758c9d025e008c2cf884a808f0dbc1b483af1966016c093869b006a08dc16c82cb008e10820e4ccb306a63cfc1388e671c2252920b2ccb3050203b41d78d1d19660a140a681670de205948f58bcb0c1252920b2c01d075e0c848b68ccf02ca554464e83f5083617242584167996606bc094916d1bdd05366598121806a029e875920e806f00dc01883bb004200b40198aed07720bfc21180e902be036404490e90e26196434b859f1cee08444c54037806e029c06c80c6814f00dc05381c9171e0d4c68e8121070e134c26c814d194616720a6c41b0a9e34cc32c860b27260c848f585a0824300dc0e48953018f003420e40378026029c0b38bc703920cdc19a8353064a075c06a80e903aa07bc0fa81fd0712022420f841d1e22031c7808c010c2e13fc2858c37178a129418c8037181637a4169948f02da076c7d04037986e2e3c1be91b9029a00dc768837102da283c617403780ce00d45e5803700a653eca85832303e604841c784c917260b845e641d7814e072419b8d1d03ae077c8fb857083bf141c0eb41db987612f462141d7814e059c0e4833706a63c1c20e909f094e03ac06c83910422031c0eb83191d2a015c124950a83af084425241c99a3a072420e842101d218d431390ec839334740eb855b0a9e0d440e4841f01d602120ebc167014e0d4c0eb81d301be106c32c8b1d004e3c5c0638ef3046a542a0ebc08901b2074e0e0841e8393156c699863b2959070678785630c6a52b20ddc65d0bce09120b3c1bb1a3a43845e381671e1d06ee31a90e0814f34740dd80a70cb2108420f80df0451029e68e874d0c9a3d6c053842083773c3c3138635249651fc9a381f90ac6057a0dacd4d05d506be0c48ed882f701848c38f2e82cf1bbc283927682cb0afc67d40f98e620d5432c860928c60fbc2d040958dee42a2049c37700bd02461bd805e811f4d14428885510b622648d1407988ee01e2046c8492971004e0098875035d004e0d7801301f202440469133056d023604687e10f92023c049822b11c20ddc0bd81ba811b024404a80f900261c74046912d031205949fb831b24920ce480e4165812203e411b809522a206740b2831d012a0a24a808189225a0234858896b05ee09420b2c095011a31548f5409181f21e84009808d0122023c0b381a902ca070411b823d1db206d40998145114e0de48a941b584561f840da8845012a004c0e48475046630441e18b5f127507263f081b5108a23f4344860707863e4a0e0d249064202540098145101a09220b3c1670fc206d43e4808f02ca234c92288b8836b024404981c882cf1f24009808f012608d4115816511a6) (ReplayFast.packedGroup 6 0x1a0c37d8b4f23960f0c05692d9133d00de00b8015005a430c7f588fb130e0c843be946e805b006c1a9801500562c7c2ef86830052281c3f787f1108a216c43b85ff1ec60f0c023802316321cb48d9910f134d00ae32380178052005400d83530cb2009c4cf802b002e08d400a801b06a619643058917123100ae00d83530cb2005465980370c162462014c01b06a600a4016806b0cb201841c5802a80d700b42f7946e805b006c014802d0e2e17bc4738c6300da1bc481585af06d500b6014801b0fa2005458d835306ca19648e880c5004e3c842cf820f133e369c6ec8d2d0c3615246f18de10d62295a014c01500360d4c5038029005a14ac0358b1b00ee196411f823b004e37d4790859f041e267c150407780d600a438b806d8bde490a035c02d0052006c1a9871900c2196416085ef0d5e026c10f8aed0c8a08f479881c080c3090c11d860b29822bb2016c02900360d4c016832100c21c64011806b0cb2033c2f480271c0d01ae38c869506423b842f7954b24b2014c16582dd18c5018601686950052006c1a98015006e1abc168402d80360d4c00a802d006f196411a8b24805b00b438b89d6805b00ac2f7925928121c640148015140e3a4c473841b0ac6031c0e082ef211a46e4a2880890b4d00ae38c801500360d4c32c8027046a033c4c485e90b4230dc030820f1c0e269c6038b188053005400d8353067600a4015802d1dd20b048529191046a033c07889890c5e29aca3080f922fe1b14152402d80360d4c014802b00460c84016862f288619640138788805b006c34a8353005200ac7c182e70c5251ba015d04d043a464404d8ee923fe08f49df402980360d4c014904d00563ba48c8402b803600a4826833d06a608fc32c862924fa4cb2014c0151636006c19e835300521a5455d832100561964317825b077a47ac5e5888704922c92015c321019e17a41f988df075a221a014ca0721e23ba41608235120a29ac03586a30e0a0c0c951401b8636006c02c831c803701b410e904d002a00ac00d865923fa097c8ff8027047e184430580d70cf22c9405c8f6310fe1fdc53180370986233200dc01500da413410e801b0e2e18a47cb401b8136006c014802d013a32cc5c788fb00ee022c1c094ab15b2247203bca070132026c6598b8f11f6235ca38830300ed01b618e806d014a1c641a58b8f1a4e00aca92949f17aa051c86f865880db029438c834b171e0d3c0ad8d27010600ac18d831d028201b495982c10cb242143be856326161af436086c3093a3a5a052c31d014a00ac4f98bc0814b005458d802b1e42167c107899f1b85025e02b949c810700ac18e92990636016432c82370e2e4d1c1a58125171e07e401a84f32812409a015c02b0106008c05240838e260c745dc802b063608dc041864d1555020e3a6831b0106039ca0a40838e26020c7f0834c81071c4c399802b06360c7402c8341024a40a401183050aa20524314808529b6035c07584f70d3626ba015c0150ca600ac389831b063a151c93a80590982412437787130e9a19343998131236d01de6bd8e3f06b63942015c0990056026c00d809719662e3c47d88d728e2091448d406f8b3e008c2d0405d825a298a023d42b165e29ac0818ae8806f005450380c515ca47945334015802a0d4c023803700ba01bc29583190546020c9578076810739dc8af8c3680ef017401b8047002a01bc29582a32a9a2ed436a80832756083c18c807729f6029c32391ed05aa398c5c98c351886502c5d540a780ba011c01b801500de14ac1a98083041e01dca85872510ea211415186cb2a9a1b549ef93ab0456533c32c80a9261a3dc411e8b8d059235049df94a9228251d4064408380ba011c01b806f0a56020a03bc047006e1e5c6ea8dd923a610a46ee406f80ba011c01b806f28e60a8a037c01506a601bc61b805d008e00dc8e980770107171c16d4077841e1e5ca8580610a7e0922037c05d008e0fea02ec01506a6011c01b859f0b424b64011820f00ba0c8492b852d00c2423c0be4061aa1608d4089405da606168200ac047006e3914623889f063a0174a5f8fbd24f2083c7ff820d0d3205140e2801480bb0c6c18e8059008e00dc722889f188e01745c8809700c2030c0a285990446020a030c31b1c8a011c01b8c47113e0c7402e8b9100c24a6405b806e80c30164782810b266a02f40a282c312510176009831d00ee051404f805d01e60c6c02c8047006e391444f8c47183216642d087190ca6020c14e91830c9a06fc36a86c323da0a340658c091d2238cc0d6806105ae01f43e740838e32061203bc09f00ba011c01b8e45188e53ec03792992a1e4cec1818c0880df0c7402380371c8a227c623908f0a5a48642cc85a114fe1934200405d83fe0c6c18e8047006e391444f8c4700ba037402c8bb500de167ca8585a10446008c054406f8e2612643268dae80bb0c7402380371c8a311c02e81bf008e00dc722908f188d01760e785cd1769011e041864701061c5c023803700ba01bc18f805b024a1ddc29486f100ee0bfa037c0370106017438b90150182029c03740c18d324de419040a7806e020c02e80c10da2029a060c037008e020c02e913306760d4c05394610da60c84804811d020e53ea053c3210a621d0a037d14f0641017606683530632017438b901505e6202c060806f0b92)))) (q (q (ReplayFast.packedGroup 6 0x3e4078806f01ba06a4323878f1ec6000443f87f701fe03cc199806a81ff1c7406e802703524554037864701e21e3c00080ad01f22d3c079806b0d1a2af207cc0dd00de08d438e80270c8e32e40aa40f381ba06a438e802b004e3b6ca26858d26ea284434689dc81e31c741aa40dd81ca0372077d3632109037606e809b8136260c10280ee81bb1c74a1280dc81df026c7b1887f0fee1bec4c1837913d6061c74d8fed01de2912070c0ff0035037606e802b0b1a061c38e80f106ee0dcc1bc80e1130503c606e871d005616340c3809b06ee0dcc070c35500563914070807d13be1eb44fc40e18b42307a06ecad100561634392887f0fee03741c18a471455037604d802b0b1a1c9443f87f710e63b740c393f125ce4bfc167906081a7173c06940cda1ea07d42d940cb800636e2064c9e31195031e37a9012818701a431040a5a5f2095405288428183005c09a40bd831a1eb200ac02b002a4fda05dc3cb005502e611793a68163193c06240ab8c4618843a28ba8814f0924447823d19660aec896915106fa0e3c351819d2161028608b94c881370c941af87010e4221fc3fb91931389024e07f81dd0035023634d836f06420b1c165830d037a015c05d408983fa31247a2406d86e65382028c02b002e391403e9457071a3052015c08d1642028400b808910a2281c028934500560de44be405181121fbc00b80a100a2234455b402b80da194c58f8089112a281c428801701361a9447c934523b20df4015408990b6005c0508051012602240368653163e1774053873729e602ac3528665256209dc17440ab86f22692053c06d0ca62c7c37a874d00a2024c04d886319a22ca2052c89527d90286044944b00d901d6344889080a3281c049809b0c2e01b400b80a5163e1774053874d03460e3403a822b00a209340558a9a80a3005c6a680890142014418c909517f633b40bb8e2c80eb005c036809303460e343a69185014e281c30b8089217e02c412680a1064201440cc871100ea0beca828bfb042e1cc4716407580ea0b1c0298f05050e1ab4aae86d88163005c1c68a070bba024c04d806d153600ac055c37326221a246688aac814f005c1be912d13fd024e036865300da281c04d8b1f0126005c51e8383021e29a437a8089014e299452e83cf289625a2053c06d0e9a005c51e80891dde25a410292ab0fda3b7435c40a58ca601b204dc5bb00da1d343a1808980da1d0432993b50d1e2c7c0468047140e0224052809b155a2c3c0b08b0c814b281c0368047011a194c58f86f50d0202240528d89156902960448a0700da194c0498b1e8113281c044806d008e023434d868f0d0228f4533808f14d1026e503809b0d361d0403693b50ca616f42e080a5014e0934055800114be20240cc40ab940e01b432987bf163d029e046806d162a0e7c4d140a580da011c557839f12f9026e0368089008e204a046c64d00d90226044806d0e82460a045c08d09210226347874100da4ed4503808b163e1bd48788681008e27fc1c680a510da026c42480a701120c0c52e94b914d1029e03680470e824ed440481b70332267c1078db8814b01b402390fd036e02b204dc08b163e1bd487886811de9022e3a0938f00d902261818a5e810702ac058912d070e45447c28191206d01be00b818680db01bc592801700d901de4ac820080df2c9450381a9002e3d8c43f87f700de0e0c559406f9c76298a036c0e5163d01ae521824d1511012e329804b15ad01862bb85988073542c01c405d8caa005c329893e808f195c00b40458c9e005a01bc655002d00b629594610c2900ae115802b045e28f41158617005a27fc54d83730e9a1a6c8c182eb045608bc51e832124ae40342dd822b064217ec38188f10dea4a8c77a86a50d1217f455b8aad1dc2536c08c820f133e3722016c22f045628f4190870306d20dac8968277156e1a948f8885d10c2214c3fb861f04ce430c3a69185037e25f2015c71103320c6a009c013008900a600993ee8037004c3e7401780360d4c01580370352196400a8b1f005a005c01482b116361bfc5918683282608ac1908133008e4dd490394f30526450a023c03700360d4c01581a90d36005458f801700520ac458d86ff1646504c1158abb0642054c2cf86590e2e281c2dd80ad0e8618c498786d3133e083c12d856a806f005400b8b1b003600ac391887f0fee0d4c503805d163e009c4cf8fed14c500b600b80290056005401682b1093a53bc02b93b1055900b602b801b06a6005c2cf802b02a61f44659802905620344107898b049100ae00d8353002a2c9200bc01500360d4c5928015002e006c1a9802b0c8e2c7c01685df0d0650246598029140e00dc0238c37264e0184115840505b20aac52884f280c32c7c34185df057a4c9a023d265045e297c24e80e112d100de659871900462f544958320805b005400b801b06a600ac3238b1f00522cbc0168b17004604b4534402da0e2015c587402b80520054591802d045600540158b1f261a21343fb88490bbe1a0c00d83190dea00a41a98a0724ca011c5748023160a220c0ff820519aa46744d3402d802a00a4591801b06a600ac00a8b1f0052281c34185df006e0bec181802d15d2292c932869b0046054c163826704da2b7c92e858b00de300a016c01b06a600545928015005a2c141b9802b163e) (q (ReplayFast.packedGroup 6 0x21603580710d123d8c43a884506ae0014124822b0c0e0f0c9814071800a00647b1887310fe3b743fb808500e20e041c786a31f063fac17d8b0503fe4b6c2e78b85059a26b2038c04100e202167b18875108a01ac0028019168248c498683c3045609ec1244071800a01ac00c8071225a0df41c786a31f0632cc06581e326ca0922038c0190f5a0d7a035c0e500d601c40428f6310ea21141158097000a26b47b1887506f24e847b1887f0fee00142fd80a7170a0102042cf6310ea2114038822b00d6025c9868005168201c400c823d046e3d8c4398edd22f2264476f804080e300640028249217e06847b1887510561f84190840514a204cc056805300d6094ca738d550a3213e437384fd05fe010459f8d3106c250f435492a880d71c7405140498b9239c47cf403f88423c1c631402d8d4232cc212828902ea00b42818c0d08e21ac427784de800b0064350800d000a13c47a0400580323d8c43a8845007e4c34115832110b61a0c2ef92310786443c00680391da2001404286a10092247c05a8035025233cc232912504ee160a024cf6310ea2114986822b24620f0c006885b003213c4046827723e2449435184652a7e078201fc0570032003401c8475000a02140508049015202d401a803f00e2126c190812919e500fe0068475000a021400c8f6310ea02840548039009202d401a84f1015a027c3d088770d421bcc2e2850f095252846a0846f0eae01ac01f80b1242a06040d98ea9132902c62d689bb0bb101ae0568f6310ea1e842fd813300d62722054c0050032003401c8475010a028402486a1123e01c42e286a109e212ca038c019047a08ac0068f6310fe1fdc43a882b108a0f0c03886030c0e0ac437187350a2e26f45c28af48143399c0c6840b0a2602dc2e68237063211e40e88ccb1f22491a042c0191ec621d442286a1157608ac9868944800b00342788f2d00322cf40024071860205248cf4005801a0f541f1801908ea015c2e2847700e2488c18a80050b8a3e54968914914e609948888f490dd603ac042835080e30a1c2d14019815204b4050807122f600642fd86f3015a553c43140a181420a4c038917b108a17ec537812d01620f0c81240b1a4624e22038c0b101ca45ec42280712266141405f86eb018a0d62038c12d0e3a01c2058c0b11ec621cc76e8041287a53dc96d40cd9dba0692062c689016217ec340868b14de19e452686a3287902a605880190bf601040548ea8816304b406280ad016225c42e080a114d902c607280b1018a02b4065c23904f204f40a187192a3d03162fd80c50196015c05340cb818a2594a8640c580322d3a058c5fb003202c45a7805714dd02c624e80ad01423d8c43a88450492422ca4940a180720032040c64f001900667b18875001a028439c873700321e04a6682532672162c040917528f20f0c34c84f12a3611947b08f2d14b102060508019299a162c3c080811ec621d412993390b9a20ac422873901620c8420281330276146427c8e6f05fd02c63c0822b261a1e6452c401980323d8c43a80a112da094c02b94c88033006419080810e6e08ac0069349016101c6051825314d9006604080710eb60ce409d831900321272038c14101021cdc2fd831b04560914110821d19f64d2403880c506fa1c5c9c289f3268e158c7714081830e0d7ca3d80811475028639b85fb001a00e47b18875108a028489983591255025e3448a3e81030c94072407f878e00aa037c057169a3c4caa0828922a208dc11e87b480a703443a8404d802e0d52024c2371da1010e18e81b90db500f665080c880770a8c231802a801b005c0064003808200f401c800300760124037403b8bf62e7401d4003807a3b047a4820f0bf6091c5ce94fd0ba2000c801804d19bd00f60208043007a00e4029806f8146272c0e58b6680a700f4021803900933d8c43f87f710ea20ac1ba80ad0146012427d923b06ba03d44e44049970a26fa021c03d0bf6091a01ec5fb0b8a010c1c6803b041e53f401e80490afe0136692816b1b9d01262fd85c5008600eca7e820f071a00e401e85d10afe337c3c49485009a527201ecd4b1b7205bc73d403b871a0d543158eab1a9639ec065816b1fbe33f201cc65708d6542424b846f07be3e4c01d90b7007a23d402b8145227e00e201ec057037a441c01cc18706aa00e201dc4f100921a8494b808107be42dc2e4805312fe01bc2ca8579016a418c2328e71222e0a742888481084e43ec09f89770266033466880970da6083c10a823725e247fc06e8f6310fa1e4c01d94cf1a823d84960403b864a00ec01e856b02fe330403f87690ffa1e9c1e882311b2d0376107950b0ad628c2066c3291e6a3e0a035c7372539014e02486a10b920f7c7388f930a023d0408d40498092125c23783df1f26542402980570b9242dc32a8145063207ec824806b0691012602b950907be3e4c85b91331eea49ac370403b9b2a2f6c6d9803b1b4100f601e8049179d01be1ef85c9216e1124565406b8a023d2406688f5290a067a016c695196644b4144817521761352006c0dd046a090c03786910bd21c74015806b0f1e184c7fe8647001a00b436186d51df60d541078001181252fca7d92c104d605ea016c02b06aa00b4623400d8c2600ac8e8937f230e1064797800d0d861b148af831924ae4ad40f68d6880d7) (ReplayFast.packedGroup 6 0xa9c92b813f028e3d3427f938d0fba1d0439f8f67063243a4788800f01464e5c01d4105820e193408241078b22457c3298711004613fc06d8445281e0542082c59125e6457c329871100460b8a076c0e90f623932051cabb1ace00d2011c0370e32008c27f8105028e04340028023002e516c27f8719020a051c08680fb0dea13fc0118719020a005ca2d8147027e0434016803901d6221476e88590232028c08382ff01d9028e00b945b09fe008c38c8105028e0434016813f0146496208cccb30eb240e408891a3015103b608886f528b600b43ab884701da35941e192f8820f32cc5c78106814746fc81b81110146017c04f410da10a4c4a082c719004613fc00b8121290d03b62e380ff0b86018c2e280c501c6044206fc0df01ae1a3c24e40df832a32cc2e380d7093a03b406f847b1d2a16dc26e931e81db33e41b740df8b8e035c24e94bd1f66037c0e781cd0e7a324401a836f23ce143c09284171d8207f42db81050cea514c2aa825104fd037e2e380df1d2a07c482c40df81ae12742e394bd1f66037c06a80ed192200d4a1490c123ce143c33a925914ad03b635d840481bf4f0c07640d7832a00441b540cf8bae175486d407781d2036406f8c6c80b7170c2d84031841e0d5413f852f15b9008623b85c51c2616dc2d8802f1bed00760188021003a4f3402d89da806317a42839259298200c406b807708fa50a41b5819d006a0a44a414077806203542f4850724b201dc0ce918c80ef53048528291006a194c08881170bd2141c92c8f2f0d460174381807707fa0224126810d0c450226329804b010901de329830b0c264fda018c0310d6211ec79740318bd2141c92c878f298200c404480cf033601da067c50706de087c147803501da11f49c585b88113141ca6080cf106e38c486a828f01da066c2eb85b8806319542f4850724b2194c018937f0111045e32980a6811306741b5836f1e8a02249c388f50b41040e2138406805710a401540dd885e00aa05ec42d005502d6218802a814b10cc015409d886e00aa03dc07b0055023621c802a80fb01f401540838b1200aa037c42b0055015e21d802a80ab100c015405386e63afa024c01701c900b606e805701ba02b401c8103002e026c07a81e6804b00448964015879200aa008c05700de004402e8005002a0df40128cb30312023411b81af045602a40d3811129861d62012c0150d3632cc02980248023005434d802d19660e240088f7f061a407c20a847b0cf5004600a806f002200b41b78cb30d36020c5308055259e06743608df2805b00540378011285200b48bc933514c100b600a869b0091004634d80390a060294016824b017a0044024c12b290500460f4809d016a126c01a8049024e0042052c69b061a46b2037ccb300a6005402b869b004a023411f8005046e08f41b78cb3015a1ed403794c30152031403191c1079a0294088402585d2009200ac01501f301740024015851202a407c8e8506fa045c00a40f980ae0464144836705de09dc34d801707264c1402e81fd27be23d407c873f0b6a4c642d94119851202a41be805d000a045e08b864f022103e605480050db21a8c32f8c530c9e03e208bc1a70d4a1c0c1158c5b04ee023201dc6d909b600ea002c00516e101be002806e80a300140284113800a060a025c0050095013e002804e822300145b9410b800a08b2083c0051219040e0028b0081ff00144cb40fb800a2c2a07cc0050e5903d6002950a81e7001478140f1800a317a075c0051e250396002945681bb00149b640d1800a2b3a065c00514e903160028b42817f00144b140b7800a272a058c00512f102a60028b74814f001451840a3800a233a050c0051519027e00288ea8137001456b4097800a296a042c005149102060028a8480e300144f04019800a2612006c693092a45aa002c00d035200640408005267a2db200cc8731dba02140068071003201041c092db071e173c351840b1f062642006c019022a01c4020800d000a02147af80f5000a01c49c0800d1ec621d437980ad111e218a006c0190e3a025c00640718e3a00644448019196602148bc80710522171c0ca94e30f864ff2038d177003300641248071046e027c042809b1966078a04dc005003201c40d482490136028418c94cf01463d7c0b440a38e3a008ca9840a180e202140508b99243a3842050c071013602040508213110102860d4809b000a1c74a37922d041e533c7fd4071803201c444780a0803300347b1887f0fee006400280a30caa2a1ca678fec81470214002800d007206a47af94cf126e15f40b4409b80e2001404d40a1800a044204fc40b047a0922042c071000a2dbc042809f000a271402b936705760de45a7409f80820034002943d0d4a0282042c0850a2a027a050c64f16d9027e0068085000a061c5b7804106e60c5ca1e82bb013e1a949ba8b6d015a051456a409f800a15e41588f4f1ebd025e0a2945b2a610216006849d000a3d8c43a87e110b6021404b85cb028a0bf45b78a870386010204bc0851ec621d424e80050de602b49c08862810b3d8c43f87f7093a00640028085000a4794543408596061a1c52a40718caa0032035c5cf0fd5006600680050caa28aa002c06b0a020394038868900d6001400c85fb1ec6008c43a884506ae092411586012332176c04291af01f5))) (q (ReplayFast.packedGroup 6 0x3c943568598802f000c00c8731063a002409d839f002e2f6418d87270e5632cc3788f090982182c79e90e9230a1694030400980060064398831b063a0164393872b002e007401086f1210a068c8c28f330a5a0022010c6ef0a4a4d4a00ec0030e620c6c18e80590e4e1cac308860b0e861bc429093528033005c5ec80030032030439481eb0c9a141c7264019802a09fc001801700860e7c1074015a4ae14ac19040058006195c00a8531000a0c7200ac0030e7e097401d400580061ca400240118ca6000a005c65700050016001800f0e7e095a001c0050016000c32a8037001e0d5473b80228017000c0d580058016001401080050dea00640088015005a011402040158032013400a40198142006406f8041014e0e0400a800504ea007408840198142001437a80fb004e029a00ac0150006006428085c30016003c00b93f7283603bc299905b0e350056005801500960124018401580961a6c02080ff005a002c00280210016001437a886d018a212400a923101520dcc37a873b110a44ec3f480cc801700fc01680030072172400285010016006407d801719664fdc11592750a8e4d8c01a81e911f202a2005c0050dea00fc01680ff001602a4341886d1092177c0018039009214042e4800f002e029c9508911004a3eec91880990b9e02841e18ca321f61f74783802a8017000c01c800b0cb100fe0018039007d01360019227028a25bc0d785cb040e062c0c9939c8097000c01fd3e3001e030200ec0032266047c2a38717003900c601880eb005a001437a88b5017e00b40028205018d00c607580050dea032c1e780b0804b000c28085c90dea23d42db85cf08ee3eec34180a88047000c007859f0045002e00585c9001e140423b909308ee328a00ec003040e1412001c01d0022010400e805d000a018c01886f7003a02b4008869b000600fc02580e506e622147df8ef505f626e406285c5013611dca838adb046e08f4012404b86e600fc01886f7003a02b4001886d1092005c34d80c509e211dc7958c6307864be4088403f806200740568003007e0f0c05d80c50dee13c488b804581ea01b201fc373015202b475b4031803a03e401880a900060f341b98491012a21243f492f90222239c13b80451dae026a018c01d00ba0014001837301150076031801d014e000c07d86f70142009e01688630fde03d47f6401d803a0454663401d81be03c405680df0082000c43187ef014247940534003803a000c34680a08007000c06240218d12031200ec003018a1a2407c400380c6007401380030042001434180a90e6e02ec01f8d190b0200c444d806b1a3d00fe054809b0e6a1cdc01888311136145c0698d1e80630c443b187e91e5252246f88112804f000c00b401d8042001434580a100220102001c021000a1a2c050801d0042001434180a9002213c403c859b0005007601080050d0602a400e802700220e3432784f10d0206d42e287eb0bae0b9401885d5203e1acc14182f8806311dc3f59351019d00760138021000a1a0c054864f02221a2c00e8097009e02140388311049a01ac19f4027804e0084002868b013e13c438c86830152104434085071e561bc4a0783e30bee40dc9fe8300804f00840028683167a02a2010c115004e017400e80310bd20082013c027006302a4343805d0141009e32a85970b0201740138655002e204c3238117022247440188e37049a026a018c655002e17a434080550102012c35192e0804f19542cb858100ba426401f80170c8e03943c78117071a04447168ea7049a015406840218a0e0082012c181297a16dc28780348047083c07a8dc28023035c016805d000a1bd4008802501521a0c00c836906d609dc0c080b700c60de439d846d0f4a1a940888023064204cc07a81b0804702a4341822b0046193c05d401980ba001401280a90d06004437a80d7005a0dac0c08019026603d4013873b0f4a06c405b402781ae0de405b401980220db41b4828506d606740c480350b86140402e8005004a02a42ef868301ae00b429c8321078643541eb822b00b6005c30280230b9e210c7ec83790031007606f8027003a191c32788e7002e239200ec027003a03ec0028111005a00c405f805f016100c60028111014200b404880a6804f00c418d804d0c9e009a018c0a9004e191c00280fb005a08ac47c402781f6003c08880270caa04440548017014e00c4343810f010900c600b80fb004e02a4352808f0111009e054802d198e03cc436818f1109008e09180a8801f003c059815701b6009c051802306aa083c07b80f50b9203f47e2908f17ae03b405a809d1b7a36ec2ad80308167036c01380a309fe02cc49140fd801e042a028cdb9182a232c0b987b119f9009e01388c10272009e06d80a3001e009c028802309fe182c30985331a6600ae1aa820f01ea36ec6de802b017a03b464b8bd681db0d5410780f51b81036e011800f27ed014601184ff0e8214c429680db00a239b407e85ed240647aa028c0db00462f64051800f00a1036e051852d22b214c43a086150a5a172c18c8e45041e09fa028c31900a2029a051c6550c9e003c2c78f4f01b603ec007858f1e9e00b400281110bba00e406d80eb2276163c27f83c30077170c299400f8cae19342c880230e22041415384ff001e0ebc0769072801f16440118711020a) (q (ReplayFast.packedGroup 6 0x4c00c807300fa00d4007802b0012000c01d89e713d6278c05d8043004200b40068c9d0dde434200cc61700161a8c3528001000e004c00c801b80fa27ba00cd187007a00ec3478163003219dc33d86d90dde17d4105801d1e220ae407487b10641004e00586a30c2e00040038013002200ec0128087001200ac00d8a9f006e30a200dc03b010e006c00f802b0176020c6178ea305d9004e003803b0002002c0098015003700d4004802b13c6003c614808313cd004e00580150022002c003803b00021a940098035001200ac0078aa9158e0e0400d40138016001c01d80010026007e01a80090056003c552801b1589004e00580130456001c001803b000208bc00f8035001200ac0078a411d92006a00fc6170d463e0c1308035001e50141908063229e02ec61540138026002c00386171a9a000c01d8015006a0024015800f280a00449ab8c2b00820082009c00700021a940058015000600ec008861717ee004c5f98ed304c2098c02a806f003e089401780e717e242ac100800f15990076347803d0006058c87486d9272e107a00cc423188a01da009cbe90c362fca002c07d010600ec614400180161a940028013007a0ddc01a8009001e00743458019000227d405d80ad2141006601a800f143e02ec07190a1142e16fc34c8eef12c1000618886a3000a00d41c18015064a00ac000800906ee0a7430b81c70032052c69b85cf0076012a00ec383002a0c940158035001e000400486a30d4a0014009801106ee0a7430b89f9146a286c0e3808300322d1c01d8faa80331a3c01e838300320bec36c803b0ade33a42e84019a54a3f342e7827717ca15da009c333049a0c0c3f887bb04e6002c03e400587061a94009801d000a006452c4005864a00c4008800b000a0dcc004802b002a4e047b98781149e01f49b580bb184500760098383064a185c01e869b001606d4004802b002a461400e85c72a750076126807d17f5004e0088012803701f401340138d461aac35486a500261c0c00d824d00760c9430b800b006a002400a800f003a2954578869b010601f40da8c02803b002c0048035049a00ec1c1861700a60c4413782fb067e1f5c2e787e1291209dc00e8a91038e1a3c96f8678803b0c94005802b002a00d4007803d00761a6c8c282c90db238e45cd82690041006e01d800b07060c9401a800900560054007801113f2286c4648311010600fc1978c29066201ec0a7816d0436006c1ce401380760e0c35486ab0e061bd42ee8013009a002c00e80650296012401f804700a2173c3f7886f064e02ac5138034803b002c2ee803d07061c0c027803f06620c4400e839b0fde20ac01a8009001e274c4fa91850176020c2dd8516803b0e0c00e889b0fee0e6410180e0803b002c83081dd003a082401440518706215c42a87f711320e641cd809320c1013e033804e809b17741c18703049a0134032804f80d252d2026c24d0706013419680230bba09341c186a90d561c0c29e804f0c42215c42a87f711320e641cd9061060e0774014404f8296000c01d83fd25710136126800300761c0c3ed876310aa226c634906107fa173c011804b8a0e15b2009c5dd000600ec1c186a90d561c0c27c86e700960934a23833f10061f6c3ec85cf03ba21543f88c6907320ff403483ab0a8a004c2b68fb1020600d2025c6e707061c0c02583310fb600fc42a80670185012e00584f9000600ec032814b0092173c2b88034808f0e6c02383988093371c952804783b2038201fc7630fb2226c3f8874b0736024c1cc4001807e0002001c00300010116003802a80870114021805701ba3092022cc271d4a02947564043985202d4753402f800e03640198017083e03540178001006a000c0ae92b8807300e4021807d185900fe01f80c08087001c004838d00823ab40468c2680832a7c05d8aa480071ca4001403f8e22000a01ec74d000500ee0018731000100e600a8007005600244f18c271d5a05c40bc81771ab637348348d08806f020c031403581820002018d18b000500160018001052a0012016c0090056020c1f889e31d41009e0418c28804b0014007942724510076001853d0039008e000800b018100760cc8000800f011c00140018006011c0018657000619340158023002a3054003801d04c600040128e73013a009a012c0230056005460a802d1cea0094007801d04c6002477b90731cf2015c73d855b1ba249e401e402d803a098c000802b0046005460a8007016a009e73c86d5015e28b2003c01d0046185c1318001001600540158c15000e009401688a0804b509ca3b80251ce5001e0018023001600ac30b801d04c6000401388a1002a305432980070ab600c473c809d1ce60ebc86b878d24f20b7a018c0030046007430b82630002002c01580271142001c2ad874d0ca6003c00a80091dee1b543658e73015e1db40648eef041d009e0118015182a185c01690751ce60274013402d8046005460a8e75016a009e3618e78803b000c00e8026805700241c6402781ce008c005801519960142012c09d1cf1008e001804729fa006600c8002804300840118c25011a3a9a011c06f017a30a2010cea11846029474e401d871a006632b8008802f193400140098006193400180190e620c7418d8cb300120e7c00b801d0006006439591852312127200ec059037e) (ReplayFast.packedGroup 4 0x16005c00e80070012000c0008aa70d32009400689ed13f6257c00287071e39000600e8009000e1a6400789e30e0600049d28025113654ec3fb94fb07350036022800c801f004400a80070032003c01d801e801f1a6400480070176003c03e808300263b240188109004e36d2007c5dd003200043818009000e1d240128895112e25ec422885302024b543014003803a003c0048015000e0044011800313c600d403e8083007630ba001c0110046011400a8007003600a405d8c2300760084750805700061b548708e5b006609ac1308e26805300640118045002a001c55f807d00fe308a00dc011000e00a401d802c801f00240038aa7001e006c4f689fb142a004437b80050e0e0dcc2de80751465003e0038009154e011400a802b002201f40078023005e308a015c00700122a9c02280150022008c015807d184500ae03f802a8007000c01c403580060102018c003015900b6001802c805f000c59b402b80062cd2014c0030ed9009e01e94da804b00f4777402380060fc200ec00300c5006e0018a1c80330004126838325ce1d3c44b86e50fa5004e91a8d4f0171003e0018b5a800b000400b800b006a00240158015001e2a9c516800500c5003600a80048007003c0114001801600443528001000e004c00d8001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38022 : (runProg 6 (evenMask 217) (s38022,get4 s38022 0) p38022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h48 h63 h64 h76 h84 h89 h90 h94 h96 h109 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z761 32),(R Z5127 u84 84),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1771,Z6813,Z1771,Z1771⟩,⟨(R Z2582 u52 52),Z7542,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3866,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1051,(R (R Z5278 u48 48) u112 112),Z1051,Z1051⟩,⟨Z1924,(R Z6961 u28 28),Z1924,Z1924⟩,⟨Z2772,(R Z7741 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z343 7),Z4383,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 Z1187 32),(R (R Z5570 u48 48) u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7132 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u57 Z3022 57)⟩,⟨⟨Z599,(R (R Z4959 u48 48) u112 112),Z599,Z599⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z6409 u28 28),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2250,(R Z7359 u28 28),Z2250,Z2250⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z5155 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1815,(R Z6847 u28 28),Z1815,Z1815⟩,⟨(R Z2637 u52 52),(R Z7593 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z268,(R (R Z3947 u48 48) u112 112),Z268,Z268⟩,⟨Z1079,Z5422,Z1079,Z1079⟩,⟨Z1963,(R Z6997 u28 28),Z1963,Z1963⟩,⟨(R u126 Z2818 126),Z7772,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4525 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z5688 u48 48) u112 112),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2163,Z7191,Z2163,Z2163⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z652,Z4996,Z652,Z652⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z6739,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7415,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,Z5212,Z909,Z909⟩,⟨Z1845,Z6878,Z1845,Z1845⟩,⟨Z2658,Z7634,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),(R Z4154 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,Z5460,Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z7026,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7826,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4658 u48 48) u112 112),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1384,(R (R Z5734 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2196,Z7224,Z2196,Z2196⟩,(R u126 Z3207 126)⟩,⟨⟨Z687,Z5023,Z687,Z687⟩,⟨Z1706,Z6757,Z1706,Z1706⟩,⟨(R u62 Z2368 62),(R Z7448 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3519⟩⟩,⟨⟨⟨Z88,Z3809,Z88,Z88⟩,⟨(R Z967 u84 84),Z5249,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1864 116),Z6898,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2735,Z7701,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4227 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z5523,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z7075,Z2030,Z2030⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z543 u76 76),(R Z4917 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1470 u61 61),Z5779,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2228,Z7267,Z2228,Z2228⟩,Z3337⟩,⟨⟨(R u7 Z719 7),(R Z5071 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,Z6788,Z1750,Z1750⟩,⟨(R u57 Z2518 57),Z7483,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u32 (R u12 Z775 12) 32),(R Z5132 u84 84),(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨Z1788,(R Z6829 u28 28),Z1788,Z1788⟩,⟨(R u116 Z2589 116),Z7561,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3875,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1058,(R (R Z5293 u48 48) u112 112),Z1058,Z1058⟩,⟨Z1931,(R Z6972 u28 28),Z1931,Z1931⟩,⟨(R u62 Z2789 62),(R Z7747 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4399,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),(R (R Z5656 u48 48) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2123 121),Z7140,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z625 u45 45),Z4968,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1591,Z6716,Z1591,Z1591⟩,⟨(R u12 Z2257 12),Z7388,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z859 u89 89),(R Z5163 u84 84),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1819,Z6852,Z1819,Z1819⟩,⟨(R u116 Z2643 116),Z7598,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z286,Z4068,Z286,Z286⟩,⟨Z1088,Z5427,Z1088,Z1088⟩,⟨Z1971,Z7003,Z1971,Z1971⟩,⟨(R u63 Z2842 63),Z7782,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4554,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5694,Z1358,Z1358⟩,⟨Z2171,Z7195,Z2171,Z2171⟩,(R u116 Z3106 116)⟩,⟨⟨Z663,Z5002,Z663,Z663⟩,⟨(R u1 Z1672 1),Z6743,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2332 109),Z7422,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z919,Z5220,Z919,Z919⟩,⟨Z1849,Z6886,Z1849,Z1849⟩,⟨(R u116 Z2694 116),(R Z7651 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4165 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),(R (R Z5474 u48 48) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),Z7042,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2913 120),Z7839,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4667 u48 48) u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1388 u89 89),Z5741,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2207,Z7244,Z2207,Z2207⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z696,(R (R Z5038 u48 48) u112 112),Z696,Z696⟩,⟨Z1724,Z6764,Z1724,Z1724⟩,⟨(R u126 Z2391 126),Z7453,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z5254,Z973,Z973⟩,⟨Z1894,Z6906,Z1894,Z1894⟩,⟨(R Z2744 u61 61),Z7713,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4240,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5530,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2055 u48 48) u56 56),Z7090,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u12 Z548 12),Z4925,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5803,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2234,Z7283,Z2234,Z2234⟩,Z3352⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z6793,Z1755,Z1755⟩,⟨(R u121 Z2538 121),Z7497,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3656,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z5141 u48 48) u84 84) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1793,Z6835,Z1793,Z1793⟩,⟨(R u116 Z2599 116),Z7581,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,Z5299,Z1067,Z1067⟩,⟨Z1942,Z6978,Z1942,Z1942⟩,⟨(R u126 Z2803 126),(R Z7753 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4475,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),Z5661,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z7148,Z2136,Z2136⟩,(R u121 Z3047 121)⟩,⟨⟨Z631,Z4973,Z631,Z631⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6721 u28 28),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2271,Z7400,Z2271,Z2271⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u26 26),(R (R (R Z5176 u48 48) u84 84) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1825,Z6862,Z1825,Z1825⟩,⟨(R u116 Z2647 116),Z7607,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z290,(R (R Z4096 u48 48) u112 112),Z290,Z290⟩,⟨Z1098,Z5445,Z1098,Z1098⟩,⟨Z1975,Z7008,Z1975,Z1975⟩,⟨(R u120 Z2854 120),Z7793,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4594 u48 48) u112 112),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1364 u28 28),(R (R Z5710 u48 48) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2180,Z7203,Z2180,Z2180⟩,(R u116 Z3117 116)⟩,⟨⟨Z675,Z5007,Z675,Z675⟩,⟨(R u65 Z1692 65),Z6748,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7434 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z938,Z5226,Z938,Z938⟩,⟨(R u116 Z1854 116),Z6890,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2700 116),(R Z7688 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4196,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z5488 u48 48) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z7048,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u120 (R u116 Z2921 116) 120)⟩,⟨⟨(R u12 Z500 12),(R Z4904 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1393 u89 89),Z5755,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2219,(R Z7252 u28 28),Z2219,Z2219⟩,Z3318⟩,⟨⟨(R Z703 u94 94),Z5047,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1734,Z6780,Z1734,Z1734⟩,⟨(R u63 Z2420 63),Z7461,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z5263,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1900,(R Z6922 u28 28),Z1900,Z1900⟩,⟨Z2758,Z7729,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z335 7),Z4324,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z5545,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2068 120),Z7102,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u12 Z555 12),(R (R Z4930 u48 48) u112 112),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5841 u48 48) u112 112),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2238,(R Z7310 u28 28),Z2238,Z2238⟩,Z3372⟩,⟨⟨(R u71 Z740 71),(R Z5100 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1759,Z6798,Z1759,Z1759⟩,⟨(R u121 Z2547 121),Z7515,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1802,(R Z6841 u28 28),Z1802,Z1802⟩,⟨Z2629,(R Z7589 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3884,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,Z5308,Z1074,Z1074⟩,⟨Z1956,(R Z6992 u28 28),Z1956,Z1956⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7763 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z386,Z4494,Z386,Z386⟩,⟨(R u90 Z1328 90),Z5670,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2159,Z7157,Z2159,Z2159⟩,(R u121 Z3060 121)⟩,⟨⟨(R u109 Z638 109),Z4991,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z6734,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R (R Z2290 u76 76) u112 112),Z7407,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3753,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R Z5188 u84 84),Z897,Z897⟩,⟨Z1833,Z6869,Z1833,Z1833⟩,⟨Z2652,Z7623,Z2652,Z2652⟩⟩,⟨⟨Z294,(R Z4135 u84 84),Z294,Z294⟩,⟨Z1103,Z5452,Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z7018,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2864,Z7812,Z2864,Z2864⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4654 u48 48) u112 112),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1374,(R (R Z5718 u48 48) u112 112),Z1374,Z1374⟩,⟨(R Z2187 u122 122),(R Z7217 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u62 Z3193 62)⟩,⟨⟨Z679,Z5015,Z679,Z679⟩,⟨(R u65 Z1700 65),Z6753,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7444 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,Z5231,Z954,Z954⟩,⟨(R u116 Z1860 116),Z6894,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7696 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4211,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5495,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z7069,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u120 Z2928 120)⟩,⟨⟨Z535,(R Z4911 u84 84),Z535,Z535⟩,⟨Z1455,(R (R Z5772 u48 48) u112 112),Z1455,Z1455⟩,⟨Z2223,Z7258,Z2223,Z2223⟩,Z3322⟩,⟨⟨(R u7 Z710 7),(R Z5063 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z6784,Z1743,Z1743⟩,⟨(R (R Z2452 u112 112) u127 127),Z7470,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3575⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3861,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1032,(R (R Z5270 u48 48) u112 112),Z1032,Z1032⟩,⟨(R u109 Z1908 109),Z6942,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2767 u125 125),(R Z7736 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4350,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1177,(R (R Z5552 u48 48) u112 112),Z1177,Z1177⟩,⟨Z2083,Z7121,Z2083,Z2083⟩,Z3018⟩,⟨⟨(R u12 Z564 12),Z4935,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5858,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2242,Z7342,Z2242,Z2242⟩,Z3378⟩,⟨⟨(R u71 Z748 71),(R Z5109 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,(R Z6808 u28 28),Z1763,Z1763⟩,⟨Z2556,Z7531,Z2556,Z2556⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 (R u12 Z764 12) 32),(R Z5128 u84 84),(R u32 (R u12 Z764 12) 32),(R u32 (R u12 Z764 12) 32)⟩,⟨Z1773,Z6814,Z1773,Z1773⟩,⟨(R Z2584 u52 52),Z7547,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R Z189 u76 76),Z3868,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1053,Z5280,Z1053,Z1053⟩,⟨Z1925,Z6962,Z1925,Z1925⟩,⟨(R u62 Z2777 62),(R Z7742 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4387,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1193 32),Z5573,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2117 121),Z7137,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z620,Z4960,Z620,Z620⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6457,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u12 Z2251 12),Z7363,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5158 u48 48) u84 84) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,Z6848,Z1816,Z1816⟩,⟨(R Z2638 u52 52),(R Z7594 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z269,(R Z4051 u84 84),Z269,Z269⟩,⟨Z1080,(R (R Z5424 u48 48) u112 112),Z1080,Z1080⟩,⟨Z1965,(R Z7000 u28 28),Z1965,Z1965⟩,⟨Z2825,Z7775,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4526 u48 48) u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5689 u48 48) u112 112),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2164,(R Z7192 u28 28),Z2164,Z2164⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z653,Z4997,Z653,Z653⟩,⟨Z1659,Z6740,Z1659,Z1659⟩,⟨(R u109 Z2323 109),Z7416,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z910 90),(R (R Z5215 u48 48) u112 112),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1846,Z6880,Z1846,Z1846⟩,⟨Z2659,Z7639,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4161 u48 48) u84 84) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1121,(R (R Z5466 u48 48) u112 112),Z1121,Z1121⟩,⟨(R u7 Z1993 7),Z7027,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7827,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z484,(R (R Z4659 u48 48) u112 112),Z484,Z484⟩,⟨Z1385,(R (R Z5736 u48 48) u112 112),Z1385,Z1385⟩,⟨Z2198,Z7227,Z2198,Z2198⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z689,Z5024,Z689,Z689⟩,⟨Z1712,Z6759,Z1712,Z1712⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7449 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5251 u48 48) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1866,Z6900,Z1866,Z1866⟩,⟨(R Z2740 u61 61),Z7705,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4231,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R (R Z5525 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2052 u48 48),Z7077,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z544 u76 76),(R Z4919 u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1471 u61 61),(R (R Z5796 u48 48) u112 112),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2230,Z7268,Z2230,Z2230⟩,Z3339⟩,⟨⟨(R u7 Z720 7),(R Z5088 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,Z6789,Z1751,Z1751⟩,⟨(R u57 Z2521 57),Z7485,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z5136 u84 84),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1789,Z6831,Z1789,Z1789⟩,⟨(R u116 Z2590 116),Z7563,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3876,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1060,(R (R Z5294 u48 48) u112 112),Z1060,Z1060⟩,⟨Z1937,Z6973,Z1937,Z1937⟩,⟨(R u62 Z2790 62),(R Z7749 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4402,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1212 120),Z5657,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2125 121),Z7141,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3033 57)⟩,⟨⟨Z626,Z4969,Z626,Z626⟩,⟨(R Z1600 u96 96),Z6717,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u12 Z2258 12),Z7394,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R (R (R Z5172 u48 48) u84 84) u112 112),Z864,Z864⟩,⟨Z1820,Z6856,Z1820,Z1820⟩,⟨(R u116 Z2644 116),Z7600,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,⟨Z1089,Z5429,Z1089,Z1089⟩,⟨Z1972,Z7004,Z1972,Z1972⟩,⟨(R u63 Z2843 63),Z7783,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4562 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,Z5696,Z1361,Z1361⟩,⟨Z2173,Z7197,Z2173,Z2173⟩,(R u116 Z3114 116)⟩,⟨⟨Z666,Z5003,Z666,Z666⟩,⟨(R u1 Z1674 1),Z6744,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u109 Z2334 109),Z7425,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,Z5223,Z921,Z921⟩,⟨(R u116 Z1850 116),Z6887,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2695 116),Z7656,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4172 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),Z5475,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2007 71),(R Z7043 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7843,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z493,(R (R Z4668 u48 48) u112 112),Z493,Z493⟩,⟨(R Z1389 u89 89),Z5743,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2212,(R Z7248 u28 28),Z2212,Z2212⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z699 u94 94),(R (R Z5040 u48 48) u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1726,Z6774,Z1726,Z1726⟩,⟨(R u126 Z2393 126),Z7455,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z5256,Z976,Z976⟩,⟨(R Z1895 u45 45),Z6908,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2745 u61 61),Z7714,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4248,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R (R Z5535 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z7097 u28 28),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u12 Z550 12),Z4926,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5807,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2235,Z7287,Z2235,Z2235⟩,Z3353⟩,⟨⟨(R u71 Z733 71),(R Z5096 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,Z6794,Z1756,Z1756⟩,⟨(R u121 Z2541 121),(R Z7502 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5142 u84 84),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1796,Z6838,Z1796,Z1796⟩,⟨(R u116 Z2602 116),Z7584,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,Z5301,Z1070,Z1070⟩,⟨Z1949,Z6979,Z1949,Z1949⟩,⟨(R u126 Z2806 126),(R Z7755 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4485 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1250 57),(R (R Z5665 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2141,Z7152,Z2141,Z2141⟩,(R u121 Z3048 121)⟩,⟨⟨(R u109 Z632 109),Z4974,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6727,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2276,(R Z7401 u28 28),Z2276,Z2276⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,(R Z5178 u84 84),Z887,Z887⟩,⟨Z1827,Z6864,Z1827,Z1827⟩,⟨(R u116 Z2648 116),Z7608,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z291,Z4099,Z291,Z291⟩,⟨Z1100,(R (R Z5447 u48 48) u112 112),Z1100,Z1100⟩,⟨Z1976,Z7012,Z1976,Z1976⟩,⟨(R u120 Z2855 120),Z7798,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z440,(R (R Z4650 u48 48) u112 112),Z440,Z440⟩,⟨(R Z1366 u28 28),Z5711,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2183 u122 122),Z7204,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z3120 u122 122)⟩,⟨⟨Z676,Z5008,Z676,Z676⟩,⟨(R u65 Z1694 65),Z6749,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7436,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R (R Z5228 u48 48) u112 112),Z940,Z940⟩,⟨Z1855,(R Z6891 u28 28),Z1855,Z1855⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7689 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4199,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R Z5489 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z7049,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u120 (R u116 Z2922 116) 120)⟩,⟨⟨(R u12 Z503 12),(R Z4907 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u90 Z1424 90),(R (R Z5768 u48 48) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2220,(R Z7253 u28 28),Z2220,Z2220⟩,Z3319⟩,⟨⟨(R Z704 u94 94),(R Z5059 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1735,Z6781,Z1735,Z1735⟩,⟨(R (R Z2423 u45 45) u48 48),Z7463,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3550⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R (R Z995 u28 28) u52 52),Z5264,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u109 Z1902 109),Z6923,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2761,(R Z7733 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4341 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z5546,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,Z7106,Z2069,Z2069⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u12 Z557 12),Z4931,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R Z5845 u48 48) u112 112),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2239,(R Z7322 u28 28),Z2239,Z2239⟩,Z3373⟩,⟨⟨(R u71 Z742 71),(R Z5104 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1760,Z6799,Z1760,Z1760⟩,⟨(R u121 Z2548 121),Z7518,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z5151 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,(R Z6842 u28 28),Z1808,Z1808⟩,⟨Z2632,(R Z7590 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3886,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1075,Z5419,Z1075,Z1075⟩,⟨Z1957,(R Z6993 u28 28),Z1957,Z1957⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7765 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z387,Z4498,Z387,Z387⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5673 u48 48) u112 112),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2160,Z7158,Z2160,Z2160⟩,(R Z3069 u127 127)⟩,⟨⟨(R u109 Z641 109),Z4992,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z6735,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7411,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z899 90),Z5208,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1836,Z6874,Z1836,Z1836⟩,⟨Z2655,Z7627,Z2655,Z2655⟩⟩,⟨⟨Z295,(R Z4142 u84 84),Z295,Z295⟩,⟨Z1105,Z5455,Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z7019,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2877 u127 127),Z7814,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4655 u48 48) u112 112),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1375,Z5719,Z1375,Z1375⟩,⟨(R Z2188 u122 122),Z7218,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z680,Z5016,Z680,Z680⟩,⟨(R u65 Z1701 65),(R Z6754 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2348,(R Z7445 u28 28),Z2348,Z2348⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z5233,Z958,Z958⟩,⟨(R u116 Z1861 116),Z6895,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2719,Z7697,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z324 71),Z4215,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z5501,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z7071,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2937 57)⟩,⟨⟨Z538,(R (R (R Z4914 u48 48) u84 84) u112 112),Z538,Z538⟩,⟨Z1461,Z5774,Z1461,Z1461⟩,⟨Z2224,Z7260,Z2224,Z2224⟩,Z3326⟩,⟨⟨(R u7 Z713 7),(R Z5064 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,Z6785,Z1744,Z1744⟩,⟨Z2507,Z7474,Z2507,Z2507⟩,Z3577⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3862,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1044,Z5271,Z1044,Z1044⟩,⟨(R u109 Z1911 109),Z6950,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z2769 u125 125),(R Z7737 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4376,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R (R Z5566 u48 48) u112 112),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z7123,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4952,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u62 Z1520 62),Z5957,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2244,(R Z7343 u28 28),Z2244,Z2244⟩,Z3380⟩,⟨⟨(R u71 Z749 71),(R Z5110 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1764,Z6809,Z1764,Z1764⟩,⟨Z2560,Z7532,Z2560,Z2560⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 (R u12 Z770 12) 32),(R Z5129 u84 84),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨Z1779,Z6815,Z1779,Z1779⟩,⟨Z2585,Z7548,Z2585,Z2585⟩⟩,⟨⟨(R Z190 u84 84),Z3873,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1054,Z5283,Z1054,Z1054⟩,⟨Z1928,Z6965,Z1928,Z1928⟩,⟨(R u62 Z2780 62),(R Z7743 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4394 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1196 32),Z5579,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2119 121),Z7138,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R Z621 u45 45),Z4964,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u63 Z1566 63),Z6713,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u12 Z2252 12),Z7364,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z5160 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,Z6849,Z1817,Z1817⟩,⟨(R u116 Z2640 116),(R Z7596 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z270,Z4055,Z270,Z270⟩,⟨Z1082,Z5425,Z1082,Z1082⟩,⟨Z1968,Z7001,Z1968,Z1968⟩,⟨(R u63 Z2836 63),Z7777,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4527 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R (R Z5691 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2166,Z7193,Z2166,Z2166⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨Z654,Z4998,Z654,Z654⟩,⟨(R u1 Z1663 1),Z6741,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2325 109),Z7417,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z913 u84 84),Z5216,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1847 116),Z6884,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2665,(R Z7643 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1123 u94 94),Z5467,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),Z7035,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7829,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4660 u48 48) u112 112),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1386,Z5738,Z1386,Z1386⟩,⟨Z2200,Z7229,Z2200,Z2200⟩,(R u63 Z3231 63)⟩,⟨⟨Z691,(R (R Z5036 u48 48) u112 112),Z691,Z691⟩,⟨Z1720,Z6760,Z1720,Z1720⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7450 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5252,Z969,Z969⟩,⟨Z1871,Z6903,Z1871,Z1871⟩,⟨(R Z2741 u61 61),Z7707,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4232,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z5527,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2053 u56 56),Z7078,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2946 57)⟩,⟨⟨Z545,Z4922,Z545,Z545⟩,⟨(R Z1473 u61 61),(R (R Z5798 u48 48) u112 112),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2232,Z7273,Z2232,Z2232⟩,Z3341⟩,⟨⟨(R u7 Z722 7),(R Z5090 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1752,Z6790,Z1752,Z1752⟩,⟨(R u57 Z2522 57),(R Z7491 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z5138 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1790,Z6832,Z1790,Z1790⟩,⟨Z2596,(R Z7568 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z194,Z3877,Z194,Z194⟩,⟨Z1062,(R (R Z5296 u48 48) u112 112),Z1062,Z1062⟩,⟨Z1939,Z6975,Z1939,Z1939⟩,⟨(R u62 Z2792 62),(R Z7750 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4416,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1224 120),Z5658,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7145,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z628,Z4970,Z628,Z628⟩,⟨(R (R Z1601 u96 96) u127 127),Z6719,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u12 Z2262 12),Z7396,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z871,(R (R (R Z5173 u48 48) u84 84) u112 112),Z871,Z871⟩,⟨Z1822,Z6858,Z1822,Z1822⟩,⟨(R u116 Z2645 116),Z7601,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z288,(R (R Z4094 u48 48) u112 112),Z288,Z288⟩,⟨Z1095,Z5443,Z1095,Z1095⟩,⟨Z1973,Z7005,Z1973,Z1973⟩,⟨(R Z2848 u56 56),Z7787,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4564 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1362 u28 28),Z5700,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2175,Z7198,Z2175,Z2175⟩,(R u116 Z3115 116)⟩,⟨⟨Z667,(R (R Z5005 u48 48) u112 112),Z667,Z667⟩,⟨(R u1 Z1675 1),Z6745,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u109 Z2336 109),Z7429,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,Z5224,Z926,Z926⟩,⟨(R u116 Z1852 116),Z6888,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7663,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4176 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),Z5477,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2010 71),Z7044,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7845,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u12 Z496 12),Z4694,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1390 u89 89),Z5748,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2216,(R Z7249 u28 28),Z2216,Z2216⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z701 u94 94),Z5042,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1729,Z6775,Z1729,Z1729⟩,⟨(R u126 Z2394 126),Z7456,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,(R (R Z5261 u48 48) u112 112),Z982,Z982⟩,⟨(R Z1897 u45 45),Z6913,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2755,Z7723,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z333 71),Z4315,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),Z5540,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,Z7098,Z2057,Z2057⟩,(R u121 Z2956 121)⟩,⟨⟨(R u12 Z551 12),Z4927,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5838 u48 48) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2236,Z7289,Z2236,Z2236⟩,Z3357⟩,⟨⟨(R u71 Z736 71),(R Z5097 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1757,Z6795,Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z7508,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R Z5143 u84 84),Z811,Z811⟩,⟨Z1797,(R Z6839 u28 28),Z1797,Z1797⟩,⟨(R Z2611 u122 122),Z7587,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,Z5303,Z1072,Z1072⟩,⟨Z1951,Z6983,Z1951,Z1951⟩,⟨(R u126 Z2807 126),(R Z7759 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4486 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1253 57),Z5667,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,Z7153,Z2151,Z2151⟩,(R u121 Z3058 121)⟩,⟨⟨(R u109 Z635 109),Z4975,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1605 u127 127),Z6731,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2282,Z7403,Z2282,Z2282⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3750,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z888 u26 26),(R Z5179 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1829,Z6865,Z1829,Z1829⟩,⟨(R u116 Z2649 116),Z7613,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z292,(R Z4124 u84 84),Z292,Z292⟩,⟨Z1101,Z5449,Z1101,Z1101⟩,⟨Z1977,Z7016,Z1977,Z1977⟩,⟨(R u120 Z2858 120),Z7799,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u12 Z444 12),(R (R Z4651 u48 48) u112 112),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1372,Z5712,Z1372,Z1372⟩,⟨(R Z2185 u122 122),Z7206,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 Z3191 62)⟩,⟨⟨Z677,Z5012,Z677,Z677⟩,⟨(R u65 Z1695 65),Z6750,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7439,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z942,Z5229,Z942,Z942⟩,⟨(R u116 Z1858 116),Z6892,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7690 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4206,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R (R Z5490 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z7059,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u120 (R u116 Z2923 116) 120)⟩,⟨⟨Z519,(R Z4909 u84 84),Z519,Z519⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5769 u48 48) u112 112),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2221,(R Z7256 u28 28),Z2221,Z2221⟩,Z3320⟩,⟨⟨Z705,(R Z5061 u84 84),Z705,Z705⟩,⟨Z1739,Z6782,Z1739,Z1739⟩,⟨(R u109 Z2438 109),Z7464,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3859,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R Z996 u28 28) u52 52),Z5266,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1903,(R Z6936 u28 28),Z1903,Z1903⟩,⟨Z2764,(R Z7734 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4342 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z5547,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2072 120),Z7109,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u12 Z559 12),Z4932,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u62 Z1509 62),(R (R Z5848 u48 48) u112 112),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2240,Z7323,Z2240,Z2240⟩,Z3375⟩,⟨⟨(R u71 Z745 71),(R Z5105 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1761,Z6801,Z1761,Z1761⟩,⟨(R u121 Z2550 121),(R Z7522 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z5152 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,(R Z6843 u28 28),Z1813,Z1813⟩,⟨Z2633,(R Z7591 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z5420,Z1076,Z1076⟩,⟨Z1960,(R Z6994 u28 28),Z1960,Z1960⟩,⟨(R u126 Z2815 126),Z7769,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4500,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5675,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2161,Z7163,Z2161,Z2161⟩,Z3071⟩,⟨⟨(R u109 Z644 109),Z4993,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6737,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2292 u76 76),Z7412,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z907 90),Z5210,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1842 u52 52),Z6875,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2656,Z7629,Z2656,Z2656⟩⟩,⟨⟨Z296,(R Z4143 u84 84),Z296,Z296⟩,⟨Z1108,(R (R Z5457 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z7021,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7818,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z473,(R (R Z4656 u48 48) u112 112),Z473,Z473⟩,⟨Z1376,(R (R Z5732 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2189,Z7222,Z2189,Z2189⟩,(R u126 Z3201 126)⟩,⟨⟨Z683,Z5017,Z683,Z683⟩,⟨(R u65 Z1703 65),Z6755,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2365 62),(R Z7446 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),Z5247,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1862,Z6896,Z1862,Z1862⟩,⟨Z2723,Z7698,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4225 u48 48) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5504,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z7072 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z540 u76 76),(R Z4915 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1464,Z5775,Z1464,Z1464⟩,⟨Z2225,Z7261,Z2225,Z2225⟩,Z3328⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,Z6786,Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z7479,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3863,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1046,Z5272,Z1046,Z1046⟩,⟨(R u109 Z1914 109),Z6955,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R Z2770 u125 125),(R Z7738 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4379,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1183,(R (R Z5567 u48 48) u112 112),Z1183,Z1183⟩,⟨(R u57 Z2093 57),(R Z7128 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4954,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1553,Z6029,Z1553,Z1553⟩,⟨Z2245,(R Z7353 u28 28),Z2245,Z2245⟩,Z3382⟩,⟨⟨(R u71 Z751 71),(R Z5111 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z6810,Z1765,Z1765⟩,⟨Z2579,Z7534,Z2579,Z2579⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z772 32),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1787,Z6818,Z1787,Z1787⟩,⟨(R Z2586 u52 52),Z7557,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3874,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1056,(R (R Z5292 u48 48) u112 112),Z1056,Z1056⟩,⟨Z1929,Z6968,Z1929,Z1929⟩,⟨(R u62 Z2781 62),(R Z7744 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4396 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1199 32),Z5582,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7139,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R Z623 u45 45),Z4967,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1590,Z6714,Z1590,Z1590⟩,⟨Z2256,Z7380,Z2256,Z2256⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z5161 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z6851,Z1818,Z1818⟩,⟨(R u116 Z2642 116),Z7597,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z271,Z4067,Z271,Z271⟩,⟨Z1084,Z5426,Z1084,Z1084⟩,⟨Z1969,Z7002,Z1969,Z1969⟩,⟨(R u63 Z2840 63),Z7778,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4531,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z5693,Z1355,Z1355⟩,⟨Z2167,Z7194,Z2167,Z2167⟩,(R u116 Z3105 116)⟩,⟨⟨Z657,Z5000,Z657,Z657⟩,⟨(R u1 Z1666 1),Z6742,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2328 109),Z7419,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,Z5218,Z917,Z917⟩,⟨Z1848,Z6885,Z1848,Z1848⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7648 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4163 u48 48) u84 84) u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1124 u94 94),Z5469,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1996 7),Z7038,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2912 120),Z7837,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4666 u48 48) u112 112),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1387,Z5739,Z1387,Z1387⟩,⟨Z2204,Z7239,Z2204,Z2204⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z693,(R (R Z5037 u48 48) u112 112),Z693,Z693⟩,⟨Z1723,Z6761,Z1723,Z1723⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7452 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z5253,Z971,Z971⟩,⟨(R Z1893 u45 45),Z6905,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2743 u61 61),Z7708,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4234,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5528,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2054 u48 48) u56 56),Z7086,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u12 Z547 12),Z4923,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1487,(R (R Z5800 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2233,Z7274,Z2233,Z2233⟩,Z3351⟩,⟨⟨(R u7 Z723 7),(R Z5092 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,Z6792,Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z7494,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3653,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5139 u84 84),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1791,Z6834,Z1791,Z1791⟩,⟨(R u116 Z2598 116),(R Z7578 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3879,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1064,Z5298,Z1064,Z1064⟩,⟨Z1940,Z6976,Z1940,Z1940⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7751 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4473,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5659,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7147,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u109 Z629 109),(R (R Z4972 u48 48) u112 112),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6720,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2270,Z7398,Z2270,Z2270⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z877,(R (R (R Z5174 u48 48) u84 84) u112 112),Z877,Z877⟩,⟨Z1823,Z6859,Z1823,Z1823⟩,⟨(R u116 Z2646 116),Z7605,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z289,(R (R Z4095 u48 48) u112 112),Z289,Z289⟩,⟨Z1097,Z5444,Z1097,Z1097⟩,⟨Z1974,Z7006,Z1974,Z1974⟩,⟨(R u120 Z2852 120),Z7791,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4567,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),Z5703,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2177,Z7199,Z2177,Z2177⟩,Z3116⟩,⟨⟨Z673,Z5006,Z673,Z673⟩,⟨(R u65 Z1689 65),Z6747,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u109 Z2339 109),Z7430,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z5225,Z932,Z932⟩,⟨Z1853,Z6889,Z1853,Z1853⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7668,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4184 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5479,Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z7046,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2920 120),Z7850,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u12 Z499 12),Z4716,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1391 u89 89),(R (R Z5754 u48 48) u112 112),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2217,(R Z7250 u28 28),Z2217,Z2217⟩,Z3317⟩,⟨⟨(R Z702 u94 94),Z5043,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1732,Z6779,Z1732,Z1732⟩,⟨Z2401,Z7457,Z2401,Z2401⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z5262,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u109 Z1899 109),Z6916,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2757,Z7727,Z2757,Z2757⟩⟩,⟨⟨Z334,Z4322,Z334,Z334⟩,⟨(R u71 Z1169 71),(R (R Z5544 u48 48) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2059 120),Z7100,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u12 Z553 12),Z4928,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z5839 u48 48) u112 112),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2237,Z7298,Z2237,Z2237⟩,Z3359⟩,⟨⟨(R u71 Z739 71),(R Z5098 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,(R Z6796 u28 28),Z1758,Z1758⟩,⟨(R u121 Z2544 121),(R Z7512 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z5144 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,(R Z6840 u28 28),Z1799,Z1799⟩,⟨Z2613,(R Z7588 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,Z5305,Z1073,Z1073⟩,⟨Z1954,Z6988,Z1954,Z1954⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7760 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4488 u48 48) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1254 57),Z5668,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2157,Z7154,Z2157,Z2157⟩,(R u121 Z3059 121)⟩,⟨⟨Z637,Z4977,Z637,Z637⟩,⟨(R u32 Z1614 32),Z6733,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2289 u112 112),Z7404,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3443⟩⟩,⟨⟨⟨Z35,Z3752,Z35,Z35⟩,⟨(R u90 Z895 90),(R Z5181 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1831,Z6866,Z1831,Z1831⟩,⟨Z2651,Z7614,Z2651,Z2651⟩⟩,⟨⟨Z293,(R Z4131 u84 84),Z293,Z293⟩,⟨Z1102,Z5450,Z1102,Z1102⟩,⟨(R u7 Z1981 7),Z7017,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2863,Z7808,Z2863,Z2863⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4652 u48 48) u112 112),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1373,Z5715,Z1373,Z1373⟩,⟨(R Z2186 u122 122),Z7211,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u62 Z3192 62)⟩,⟨⟨Z678,(R (R Z5014 u48 48) u112 112),Z678,Z678⟩,⟨(R u65 Z1698 65),Z6751,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7440,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,Z5230,Z943,Z943⟩,⟨Z1859,Z6893,Z1859,Z1859⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7693 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4208,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R Z5492 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z7061,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u120 Z2924 120)⟩,⟨⟨Z531,(R Z4910 u84 84),Z531,Z531⟩,⟨Z1447,(R (R Z5770 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2222,Z7257,Z2222,Z2222⟩,Z3321⟩,⟨⟨(R u7 Z707 7),(R Z5062 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1740,(R Z6783 u28 28),Z1740,Z1740⟩,⟨(R u109 Z2440 109),Z7469,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3860,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1023,Z5268,Z1023,Z1023⟩,⟨(R u109 Z1905 109),Z6937,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2766 u125 125),(R Z7735 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4343 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),Z5549,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2078 u112 112),Z7119,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u12 Z561 12),Z4933,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5853,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2241,Z7329,Z2241,Z2241⟩,Z3376⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5108 u48 48) u84 84) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1762,Z6802,Z1762,Z1762⟩,⟨(R u121 Z2551 121),(R Z7527 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z5153 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z6844 u28 28),Z1814,Z1814⟩,⟨(R Z2635 u52 52),(R Z7592 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z247,Z3939,Z247,Z247⟩,⟨Z1077,Z5421,Z1077,Z1077⟩,⟨Z1961,(R Z6995 u28 28),Z1961,Z1961⟩,⟨(R u126 Z2816 126),Z7771,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5687 u48 48) u112 112),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2162,Z7166,Z2162,Z2162⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z646,(R (R Z4995 u48 48) u112 112),Z646,Z646⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z6738 u28 28),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7413 u28 28),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z908 90),Z5211,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1844 u52 52),Z6877,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2657,(R Z7633 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z298,(R Z4147 u84 84),Z298,Z298⟩,⟨Z1109,Z5458,Z1109,Z1109⟩,⟨(R u7 Z1990 7),Z7023,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2908 120),Z7823,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4657 u48 48) u112 112),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1377,(R (R Z5733 u48 48) u112 112),Z1377,Z1377⟩,⟨Z2194,Z7223,Z2194,Z2194⟩,(R u126 Z3202 126)⟩,⟨⟨Z685,(R (R Z5022 u48 48) u112 112),Z685,Z685⟩,⟨(R u65 Z1704 65),Z6756,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2367 62),(R Z7447 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3515⟩⟩,⟨⟨⟨Z87,Z3806,Z87,Z87⟩,⟨(R Z966 u84 84),Z5248,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1863 116),Z6897,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2729,Z7700,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4226 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),Z5522,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2024,Z7073,Z2024,Z2024⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z541 u76 76),(R Z4916 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1469 u61 61),Z5777,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2226,Z7265,Z2226,Z2226⟩,Z3333⟩,⟨⟨(R u7 Z716 7),(R Z5067 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,Z6787,Z1749,Z1749⟩,⟨(R u57 Z2512 57),Z7482,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3589⟩⟩,⟨⟨⟨Z164,Z3864,Z164,Z164⟩,⟨Z1049,Z5273,Z1049,Z1049⟩,⟨Z1920,Z6959,Z1920,Z1920⟩,⟨(R Z2771 u125 125),(R Z7740 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4380,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1184 32),(R (R Z5568 u48 48) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2112 121),(R Z7130 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4957,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u32 Z1554 32),(R Z6309 u28 28),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u12 Z2246 12),(R Z7356 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3384⟩,⟨⟨Z758,(R Z5113 u84 84),Z758,Z758⟩,⟨Z1768,Z6811,Z1768,Z1768⟩,⟨(R Z2581 u52 52),Z7535,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38022 ok38022)
