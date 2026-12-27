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
private def s35169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441003) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 900822184887795752) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 7674701293364533772296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 972886383511928902) (lf 1925227) (lf 1925227))) (node (node (lf 106507) (lf 1116978478823964700) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 8412670155297269645356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858317001) (lf 720658413683654676) (lf 114912858317001) (lf 114912858317001)) (lf 974965)) (node (node (lf 1543675923) (lf 1035930178205564986) (lf 1543675923) (lf 1543675923)) (node (lf 11584834534455803985946) (lf 8634103149472806371386) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9076798001593970114710) (lf 7969759136447480545306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3318163)) (node (node (lf 85837127663780156267462668) (lf 7527046286976412385308) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 112713432342661) (lf 130852622082158) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585318752055656528) (lf 828755800930730020) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3359035))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1026932871938015272) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 6051207673089068548108) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071985919098699946) (lf 7969903274725300846660) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112710479126669) (lf 126450682626059) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 7822257256844736544822) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 7674638249566820237332) (lf 14430134419) (lf 14430134419)) (lf 958549)) (node (node (lf 117108525670547) (lf 1117002667811340360) (lf 117108525670547) (lf 117108525670547)) (node (lf 516155) (lf 8634040106774604464200) (lf 516155) (lf 516155)) (node (lf 8120901717) (lf 936838893184614436) (lf 8120901717) (lf 8120901717)) (lf 3244303)) (node (node (lf 1302559) (lf 7822257242551085383708) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 7305577260705321746440) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007363) (lf 7305703377987562766374) (lf 15504007363) (lf 15504007363)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 129204361715875) (lf 1117019159478976552) (lf 129204361715875) (lf 129204361715875)) (node (lf 130305886822541) (lf 6272640659568023879692) (lf 130305886822541) (lf 130305886822541)) (lf 15906676941)) (node (node (lf 1302673) (lf 963864884028997643) (lf 1302673) (lf 1302673)) (node (lf 1507492) (lf 8633995060882726027318) (lf 1507492) (lf 1507492)) (node (lf 119311307415701) (lf 101165808402454) (lf 119311307415701) (lf 119311307415701)) (lf 16577781943)) (node (node (lf 819742003734659206) (lf 1035945568885194763) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 21475328048) (lf 8486529206778466173004) (lf 21475328048) (lf 21475328048)) (node (lf 14832722075) (lf 882802294725836848) (lf 14832722075) (lf 14832722075)) (lf 3440925)) (node (node (lf 14966841503) (lf 9150503880653881835548) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489704943750) (lf 855771899257929736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 7969930279830390702118) (lf 15906676933) (lf 15906676933)) (lf 3178833))) (node (node (node (lf 581639) (lf 900805696441352220) (lf 581639) (lf 581639)) (node (lf 59926403915789) (lf 8633913990591875072044) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 7453340366678639755276) (lf 7449862223) (lf 7449862223)) (lf 1076488969238724782)) (node (node (lf 5435957261) (lf 1053942377691824182) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 8633977048683239768122) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881991) (lf 7674701301061115166742) (lf 122610110881991) (lf 122610110881991)) (lf 892989)) (node (node (lf 102815008792731) (lf 1117021359509012586) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042021443) (lf 9150611998930776129622) (lf 55531042021443) (lf 55531042021443)) (node (lf 6241755165) (lf 891820489096872004) (lf 6241755165) (lf 6241755165)) (lf 3195179)) (node (node (lf 15235080355) (lf 837764092583575592) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 7010510420318724866056) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 7674737344151785357360) (lf 16577781959) (lf 16577781959)) (lf 3490145)))) (node (node (node (node (lf 286731) (lf 3342701) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1035930175722176552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 7453367386077380771848) (lf 129206375243971) (lf 129206375243971)) (node (lf 13355938164705535475754) (lf 999913478834339920) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1155211) (lf 102258474024971) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 8412679162496524402732) (lf 4228259887) (lf 4228259887)) (node (lf 114912724066449) (lf 101165808386068) (lf 114912724066449) (lf 114912724066449)) (lf 974931)) (node (node (lf 5570224147) (lf 1116994970222805003) (lf 5570224147) (lf 5570224147)) (node (lf 12752216218) (lf 7822338331533634011208) (lf 12752216218) (lf 12752216218)) (node (lf 66526426882133) (lf 909828290133966874) (lf 66526426882133) (lf 66526426882133)) (lf 3547567)) (node (node (lf 86322065875085) (lf 8486276978811053899804) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 720652915320127496) (lf 117111747289221) (lf 117111747289221)) (node (lf 193520221225040) (lf 7969786163542802956324) (lf 193520221225040) (lf 193520221225040)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508168) (lf 963886874261880872) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 100344237589254090412032012) (lf 720660612170072076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742765) (lf 7674755370644922777670) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552835717) (lf 136348770959400) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 8633913996089433210934) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 7674701299961603538964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147479)) (node (node (lf 14295474325) (lf 1035940071326973963) (lf 14295474325) (lf 14295474325)) (node (lf 4228341815) (lf 9150611991234194735176) (lf 4228341815) (lf 4228341815)) (node (lf 8120901705) (lf 101166211137574) (lf 8120901705) (lf 8120901705)) (lf 3277077)) (node (node (lf 4228112407) (lf 7527172387765978988572) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 8781316786604770230280) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8634112179769926238370) (lf 882806693175001126) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 7527091331768779194412) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 8191102043237306908684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449960551)) (node (node (lf 1433739) (lf 1035922479140667403) (lf 1433739) (lf 1433739)) (node (lf 12349374612) (lf 8634031089679745056822) (lf 12349374612) (lf 12349374612)) (node (lf 972894631594852500) (lf 936836693490270230) (lf 972894631594852500) (lf 972894631594852500)) (lf 1693419988264583256)) (node (node (lf 7896026205551422750854) (lf 1035953265466703883) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033746499) (lf 9150621000632472748108) (lf 5033746499) (lf 5033746499)) (node (lf 14161633435) (lf 107764488863812) (lf 14161633435) (lf 14161633435)) (lf 3178789)) (node (node (lf 88521290514576) (lf 9150539909450900865052) (lf 88521290514576) (lf 88521290514576)) (node (lf 40136939708425) (lf 936836692550746120) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 7010555475006696325162) (lf 1892455) (lf 1892455)) (lf 3375445))) (node (node (node (lf 1630343) (lf 954848888546885643) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 7896107278036934131756) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198023) (lf 7969876222341210996748) (lf 13893198023) (lf 13893198023)) (lf 1958097)) (node (node (lf 9731940489) (lf 900822189115768890) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 8412634134196832010298) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 765699907918315546) (lf 119311441649815) (lf 119311441649815)) (lf 2105565)) (node (node (lf 12550643867) (lf 819740897712603164) (lf 12550643867) (lf 12550643867)) (node (lf 55531042086981) (lf 8634112179761805312100) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832804045) (lf 936857584882286662) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 55528357437477) (lf 963864884028997672) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270279) (lf 6494019600652427411464) (lf 14564270279) (lf 14564270279)) (node (lf 127008828350631) (lf 8781623053369664536624) (lf 127008828350631) (lf 127008828350631)) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 100617059360931) (lf 954873077803057192) (lf 100617059360931) (lf 100617059360931)) (node (lf 15772246211) (lf 8781532959386884407304) (lf 15772246211) (lf 15772246211)) (node (lf 131407411962059) (lf 8781532989073698357310) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 112159246352424) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 8486529189186280128556) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 936836693356052500) (lf 1728595) (lf 1728595)) (lf 679987)) (node (node (lf 10403111059) (lf 963880280480464968) (lf 10403111059) (lf 10403111059)) (node (lf 499771) (lf 9150503904843137646664) (lf 499771) (lf 499771)) (node (lf 729175) (lf 8191246166121964421146) (lf 729175) (lf 729175)) (lf 3227913)) (node (node (lf 121506840682645) (lf 7379517370382741323804) (lf 121506840682645) (lf 121506840682645)) (node (lf 7822338331541218279556) (lf 828739306377019400) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 7674737337554715590692) (lf 7181492323) (lf 7181492323)) (lf 3473729))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1117009263874179112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 7010456379322219577356) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429720636300764741676) (lf 8781623065464292442182) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7527046280383705464964) (lf 837764092583575559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288703017) (lf 7896107283534492270646) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400518164) (lf 7674737328758622568468) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 974903)) (node (node (lf 3691175955) (lf 1117004865827602443) (lf 3691175955) (lf 3691175955)) (node (lf 105015844192414) (lf 7896161338824648720460) (lf 105015844192414) (lf 105015844192414)) (node (lf 136903762026697) (lf 936839992696242214) (lf 136903762026697) (lf 136903762026697)) (lf 3424537)) (node (node (lf 10805829783) (lf 8486403079600620503068) (lf 10805829783) (lf 10805829783)) (node (lf 127008023060679) (lf 7969669054559328321544) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134604257418382426180) (lf 972878685722574886) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 117656804573195) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 8633895976193365557292) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 7453250294686092181516) (lf 5436465223) (lf 5436465223)) (lf 7449927727)) (node (node (lf 1695879) (lf 1116987274916986924) (lf 1695879) (lf 1695879)) (node (lf 11437260579116744491030) (lf 8486529194683838267446) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232775721031) (lf 6493992586751244533782) (lf 52232775721031) (lf 52232775721031)) (lf 16712130777)) (node (node (lf 5972860937) (lf 1117018059967332363) (lf 5972860937) (lf 5972860937)) (node (lf 15235326147) (lf 9150548947436481200212) (lf 15235326147) (lf 15235326147)) (node (lf 120960373571738) (lf 118759605141592) (lf 120960373571738) (lf 120960373571738)) (lf 3211559)) (node (node (lf 2617548835) (lf 9150548916650155622428) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 6125057697579801018376) (lf 48933703852101) (lf 48933703852101)) (node (lf 13208400242012121219110) (lf 7969849217236121141290) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490133))) (node (node (node (lf 4899086345) (lf 1026906486007955484) (lf 4899086345) (lf 4899086345)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 8191246158425383026700) (lf 16040714439) (lf 16040714439)) (lf 1941713)) (node (node (lf 10805715081) (lf 918836587893719098) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685179542) (lf 7896161328929044070458) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804653068487) (lf 6272640667264605274138) (lf 135804653068487) (lf 135804653068487)) (lf 210014640652382)) (node (node (lf 12550627475) (lf 954848888546983964) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 87970057986056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778327) (lf 999910178688843850) (lf 778327) (lf 778327)) (lf 3522861)) (node (node (lf 11611185315) (lf 837769590141796392) (lf 11611185315) (lf 11611185315)) (node (lf 13490495625) (lf 855785093397463048) (lf 13490495625) (lf 13490495625)) (node (lf 2040039) (lf 936853188446388286) (lf 2040039) (lf 2040039)) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 1053952271081603112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162635) (lf 8191327221019652587528) (lf 59928820162635) (lf 59928820162635)) (node (lf 1071986469458690250) (lf 7969930293024530235454) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81000833945388945089052676) (lf 125351036780551) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 9150620983040286703660) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 828753600833699860) (lf 14295916739) (lf 14295916739)) (lf 1859795)) (node (node (lf 1220629) (lf 1035937874518523976) (lf 1220629) (lf 1220629)) (node (lf 499741) (lf 8634031099575349706824) (lf 499741) (lf 499741)) (node (lf 8120901717) (lf 792723705108496420) (lf 8120901717) (lf 8120901717)) (lf 3293453)) (node (node (lf 990879889489084564) (lf 8633895967397272535068) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670172896167501956) (lf 6124985639985762959368) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772459235) (lf 8191327236412815376420) (lf 15772459235) (lf 15772459235)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 1117010363385823272) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301381) (lf 855771899526365196) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726061) (lf 8191327260602071187536) (lf 15906726061) (lf 15906726061))) (node (node (lf 385035) (lf 918828887084204039) (lf 385035) (lf 385035)) (node (lf 11879686289) (lf 9150485880549023481910) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785989) (lf 8781587009179482718228) (lf 121510330785989) (lf 121510330785989)) (lf 16712130791)) (node (node (lf 84023517546408279781031942) (lf 1035944471588290644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926021685296) (lf 9150539935839179931724) (lf 175926021685296) (lf 175926021685296)) (node (lf 1117012018962530504) (lf 936842191719497770) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3195163)) (node (node (lf 12819095707) (lf 7896125283639350624284) (lf 12819095707) (lf 12819095707)) (node (lf 7896134315035445444742) (lf 747685508200841224) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13134604257418382180388) (lf 7969849215037097885734) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3440973))) (node (node (node (lf 1105927) (lf 774704900767711243) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 7822257251347178405932) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 855785093665898508) (lf 6375989323) (lf 6375989323)) (lf 16040943791)) (node (node (lf 7600842271574581133446) (lf 900819990360948790) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 9150639002936354357302) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 7969741119849947774998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303956054201)) (node (node (lf 1269787) (lf 1117019159478976519) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 8634112170965712289876) (lf 14161633475) (lf 14161633475)) (node (lf 761933) (lf 909831589071503422) (lf 761933) (lf 761933)) (lf 3408169)) (node (node (lf 11208532131) (lf 8634112140179386712092) (lf 11208532131) (lf 11208532131)) (node (lf 12101460469257547055112) (lf 7231862342004387381256) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15504007367) (lf 972878686393663536) (lf 15504007367) (lf 15504007367)) (lf 3318163))) (node (node (node (lf 900799099506311300) (lf 1035913683047514123) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 8486421102795223040044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465225) (lf 7969930265536739541004) (lf 5436465225) (lf 5436465225)) (lf 2105521)) (node (node (lf 14027071633) (lf 1026922976333217803) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 9150539925943575281722) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 6494019610548032061466) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105593)) (node (node (lf 10478020865789331144716) (lf 1116978477548240924) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125907840311491) (lf 12349341813) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967038111) (lf 1071975469308297304) (lf 14967038111) (lf 14967038111)) (lf 3408183)) (node (node (lf 15369347237) (lf 1026920777309929512) (lf 15369347237) (lf 15369347237)) (node (lf 14564270217) (lf 972878683709308936) (lf 14564270217) (lf 14564270217)) (node (lf 1876169) (lf 936856486981271620) (lf 1876169) (lf 1876169)) (lf 3457383))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 918836583665713192) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893214411) (lf 7969849198544423469064) (lf 13893214411) (lf 13893214411)) (node (lf 61030211084331) (lf 1071965575314260038) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 221195) (lf 94567328481320) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 8486457131592242069548) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 7674521155976508391444) (lf 14027448525) (lf 14027448525)) (lf 958563)) (node (node (lf 1812111379) (lf 1053944574500093963) (lf 1812111379) (lf 1812111379)) (node (lf 11584825526706189451290) (lf 9150611983537613340730) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1777753) (lf 8191120065332397817882) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 10478164998020038557708) (lf 7822194192156302082076) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 125908377215173) (lf 104465953628222) (lf 125908377215173) (lf 125908377215173)) (node (lf 193520355475544) (lf 7969759141945038684196) (lf 193520355475544) (lf 193520355475544)) (lf 3391803))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 1035940071326973992) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 6272568601973985820684) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 7969930296323065118788) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 128649974317067) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 7896044233139708969014) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 882806691967041556) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 14295408787) (lf 1117002668079775816) (lf 14295408787) (lf 14295408787)) (node (lf 516151) (lf 9150548940839411433544) (lf 516151) (lf 516151)) (node (lf 8120901705) (lf 972867690203643940) (lf 8120901705) (lf 8120901705)) (lf 3293455)) (node (node (lf 2080595991) (lf 8412553052910864777244) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 7453151213295266594824) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007331) (lf 7969786164642314584102) (lf 15504007331) (lf 15504007331)) (lf 3227975))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 129205167055019) (lf 1117021358502264872) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854109071898132676) (lf 828753600296828940) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906676909)) (node (node (lf 1433745) (lf 1026915279751708683) (lf 1433745) (lf 1433745)) (node (lf 1507476) (lf 9150503894947532996662) (lf 1507476) (lf 1507476)) (node (lf 121510330671253) (lf 855771900197453846) (lf 121510330671253) (lf 121510330671253)) (lf 16577650871)) (node (node (lf 963857191810515078) (lf 1053959967663112203) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1597507) (lf 8634103159368411021388) (lf 1597507) (lf 1597507)) (node (lf 14967005387) (lf 936845490254381104) (lf 14967005387) (lf 14967005387)) (lf 3473693)) (node (node (lf 88521290514576) (lf 8412670146501176623132) (lf 88521290514576) (lf 88521290514576)) (node (lf 1646665) (lf 882793497022201864) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 8191327237512327004198) (lf 15906676901) (lf 15906676901)) (lf 3211601))) (node (node (node (lf 1122439) (lf 900805692213133323) (lf 1122439) (lf 1122439)) (node (lf 90671650296583557193433100) (lf 9150422824656682041388) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027448523) (lf 7674701295563557027852) (lf 14027448523) (lf 14027448523)) (lf 1958125)) (node (node (lf 3288473609) (lf 1116992772206690358) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 9150485882748046737466) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653084887) (lf 7969876227838769135638) (lf 135804653084887) (lf 135804653084887)) (lf 761917)) (node (node (lf 10671595675) (lf 1117021358502264843) (lf 10671595675) (lf 10671595675)) (node (lf 46734412161093) (lf 8634112172065223917654) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810645) (lf 936856485370658884) (lf 1810645) (lf 1810645)) (lf 3260715)) (node (node (lf 15235113123) (lf 900814488306286632) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 7231871349203642138632) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 7969885249331675054128) (lf 16577781927) (lf 16577781927)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1053944574500093992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772262603) (lf 7674728314962298044424) (lf 15772262603) (lf 15772262603)) (node (lf 13355929156955920744490) (lf 1071975470918910040) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1269899) (lf 109955994943495) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 8486466138791496826924) (lf 7449485359) (lf 7449485359)) (node (lf 14027432081) (lf 855771900063236116) (lf 14027432081) (lf 14027432081)) (lf 974899)) (node (node (lf 10134659219) (lf 1116994971498381370) (lf 10134659219) (lf 10134659219)) (node (lf 104466155389082) (lf 8412634141893413404744) (lf 104466155389082) (lf 104466155389082)) (node (lf 5973401685) (lf 7305766421785276301338) (lf 5973401685) (lf 5973401685)) (lf 3383707)) (node (node (lf 121506572230805) (lf 8633850931400998748188) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840311429) (lf 6051162634893771505672) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859683) (lf 855785095276511268) (lf 1859683) (lf 1859683)) (lf 3375425))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 1333091880732491784) (lf 1026937269984591912) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 100344827939109294114947084) (lf 6125012663782550487052) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 7969930297422576746566) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552966797) (lf 819749693805658119) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 9150422830154240180278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632852) (lf 7305793440084505690132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147447)) (node (node (lf 14295408773) (lf 1053954470104891399) (lf 14295408773) (lf 14295408773)) (node (lf 105015911309487) (lf 8634112164368642523208) (lf 105015911309487) (lf 105015911309487)) (node (lf 119311441764553) (lf 882796797167697958) (lf 119311441764553) (lf 119311441764553)) (lf 3227927)) (node (node (lf 6375596055) (lf 7822320292945868685340) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 720658412878348296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 891813892429758502) (lf 1876069) (lf 1876069)) (lf 3457353))) (node (node (node (lf 13221568645) (lf 100064618266635) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695816810634) (lf 7822239236948668891180) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854107422429315212) (lf 828755799320117260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449960527)) (node (node (lf 1695883) (lf 1053936877918584843) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 9150539923744552026166) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 972865490509299734) (lf 990909030104334484) (lf 990909030104334484)) (lf 206716307161204)) (node (node (lf 1543675913) (lf 1035953267949748324) (lf 1543675913) (lf 1543675913)) (node (lf 13356277955) (lf 9150639015030982262860) (lf 13356277955) (lf 13356277955)) (node (lf 122060556353738) (lf 108864000491590) (lf 122060556353738) (lf 122060556353738)) (lf 3195173)) (node (node (lf 10805821584) (lf 8412679153700431380508) (lf 10805821584) (lf 10805821584)) (node (lf 48933703852103) (lf 972865489569775624) (lf 48933703852103) (lf 48933703852103)) (node (lf 56631493189671) (lf 7969786166841337839658) (lf 56631493189671) (lf 56631493189671)) (lf 3391829))) (node (node (node (lf 1122313) (lf 954848892238331932) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 8412616112101741101100) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972619) (lf 7453376395475658784780) (lf 14966972619) (lf 14966972619)) (lf 1958065)) (node (node (lf 10805715085) (lf 900822189384204346) (lf 10805715085) (lf 10805715085)) (node (lf 855785096552431766) (lf 8486421110491804434490) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804250415255) (lf 855771900465889306) (lf 135804250415255) (lf 135804250415255)) (lf 1941725)) (node (node (lf 102815008776339) (lf 837755296490520604) (lf 102815008776339) (lf 102815008776339)) (node (lf 55530505150469) (lf 9150621013826612281444) (lf 55530505150469) (lf 55530505150469)) (node (lf 14832803997) (lf 972886381901316166) (lf 14832803997) (lf 14832803997)) (lf 3440941)) (node (node (lf 10773096719422698307588) (lf 1026915279751708712) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512009) (lf 828759097586614280) (lf 13490512009) (lf 13490512009)) (node (lf 135805726941351) (lf 882809992917844030) (lf 135805726941351) (lf 135805726941351)) (lf 3424613)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 963880277192015912) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634004080183119200394) (lf 7674737322161552801800) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 7674737351848366751806) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42333143932933) (lf 112155286634507) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228243495) (lf 8634103141776224976940) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 972865490375082004) (lf 5839167571) (lf 5839167571)) (lf 13651122103079349665842)) (node (node (lf 14161207443) (lf 963880280748900424) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 7896161336625625464904) (lf 4094124077) (lf 4094124077)) (node (lf 5973401673) (lf 8781623041275036631066) (lf 5973401673) (lf 5973401673)) (lf 3178765)) (node (node (lf 121506840682637) (lf 7527091322972686172188) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412634141899923931268) (lf 7969624018563054534664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024067) (lf 7969885242734605287460) (lf 6913024067) (lf 6913024067)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1026938369496236072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 7305604284502109274124) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941739) (lf 7969930299621600002122) (lf 1941739) (lf 1941739))) (node (node (lf 7527046286980976582794) (lf 837764092583575563) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288670225) (lf 8412616117599299239990) (lf 3288670225) (lf 3288670225)) (node (lf 121510599237843) (lf 7969885233938512265236) (lf 121510599237843) (lf 121510599237843)) (lf 7986798679)) (node (node (lf 3691241495) (lf 1117004867103031372) (lf 3691241495) (lf 3691241495)) (node (lf 105015844126878) (lf 8412670172889455689804) (lf 105015844126878) (lf 105015844126878)) (node (lf 1117012018962530504) (lf 972868789715271718) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3490073)) (node (node (lf 12819112095) (lf 8633977032190565351452) (lf 12819112095) (lf 12819112095)) (node (lf 118211393151171) (lf 8191029983444245594120) (lf 118211393151171) (lf 118211393151171)) (node (lf 13134604257418382426148) (lf 999900283486847014) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293515))) (node (node (node (lf 11074183301) (lf 136348502523915) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 9150404810258172526636) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 7969759128750899150860) (lf 6376005711) (lf 6376005711)) (lf 13503516619794991923246)) (node (node (lf 1433759) (lf 837769595309211702) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 8634103147273783115830) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775720983) (lf 7969732112650693017622) (lf 52232775720983) (lf 52232775720983)) (lf 16712130745)) (node (node (lf 153937533648916) (lf 1117018061242564708) (lf 153937533648916) (lf 153937533648916)) (node (lf 13624729795) (lf 8486529211176512684116) (lf 13624729795) (lf 13624729795)) (node (lf 122059885199514) (lf 122058140024926) (lf 122059885199514) (lf 122059885199514)) (lf 3227943)) (node (node (lf 2885984291) (lf 8486529180390187106332) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 6272631650169745866760) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400238163494748198) (lf 7969876238833885413418) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539285))) (node (node (node (lf 4899282953) (lf 1026906483658555403) (lf 4899282953) (lf 4899282953)) (node (lf 130303739125925) (lf 7822338316140471222316) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 8781541968785162420236) (lf 16040845519) (lf 16040845519)) (lf 1941681)) (node (node (lf 11879456905) (lf 954865381221548043) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974220062870) (lf 8412670162993851039802) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976533143) (lf 828753601236353050) (lf 122609976533143) (lf 122609976533143)) (lf 210014640652350)) (node (node (lf 6862900449933387776138) (lf 1026906483658653724) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 112713432342723) (lf 87970326421516) (lf 112713432342723) (lf 112713432342723)) (node (lf 778319) (lf 972891879459455056) (lf 778319) (lf 778319)) (lf 3178801)) (node (node (lf 125905692565667) (lf 900819985864507432) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335817) (lf 882806691161735176) (lf 14564335817) (lf 14564335817)) (node (lf 1892553) (lf 972881985465417790) (lf 1892553) (lf 1892553)) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 1117002666804314152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 8781623031379431981064) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690218) (lf 8781623061066245931070) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81000834017446539126980612) (lf 125353386082344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 9150638997438796218412) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 7010510426915794632724) (lf 14295916691) (lf 14295916691)) (lf 16510632146)) (node (node (lf 5704491029) (lf 1035937872303685643) (lf 5704491029) (lf 5704491029)) (node (lf 4094009373) (lf 9150539933640156676168) (lf 4094009373) (lf 4094009373)) (node (lf 729173) (lf 101166076919844) (lf 729173) (lf 729173)) (lf 3326221)) (node (node (lf 990879889489084556) (lf 9150404801462079504412) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630279) (lf 6493920521460625080328) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 8781623046772594769956) (lf 15369789635) (lf 15369789635)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 1035953265466703912) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 936836692819181580) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941733) (lf 8781623070961850581072) (lf 1941733) (lf 1941733))) (node (node (lf 81605370723245044590002182) (lf 918828891043889196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 7822338321638029361206) (lf 97318457409680) (lf 97318457409680)) (node (lf 117112149942421) (lf 6272586621870053474326) (lf 117112149942421) (lf 117112149942421)) (lf 16712130775)) (node (node (lf 100615985488019) (lf 1035944469373550603) (lf 100615985488019) (lf 100615985488019)) (node (lf 21475344444) (lf 8412679180088710447180) (lf 21475344444) (lf 21475344444)) (node (lf 136354006221000) (lf 972870988738527274) (lf 136354006221000) (lf 136354006221000)) (lf 3277083)) (node (node (lf 14966579355) (lf 8412634117704157593628) (lf 14966579355) (lf 14966579355)) (node (lf 8486430125394151096454) (lf 765699906710355976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789637) (lf 7969876236634862157862) (lf 15369789637) (lf 15369789637)) (lf 3457357))) (node (node (node (lf 73735) (lf 819740903148535836) (lf 73735) (lf 73735)) (node (lf 59926403964965) (lf 7896044227642150830124) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731147) (lf 909828289194442764) (lf 7449731147) (lf 7449731147)) (lf 16040911055)) (node (node (lf 1187857) (lf 954863185621057590) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 7822320309438543102010) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110882003) (lf 6494019608349008805910) (lf 122610110882003) (lf 122610110882003)) (lf 16711884985)) (node (node (lf 10404098780955983101962) (lf 1117019160485757030) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235375299) (lf 9150621005030519259220) (lf 15235375299) (lf 15235375299)) (node (lf 761885) (lf 936853186835775550) (lf 761885) (lf 761885)) (lf 3424553)) (node (node (lf 11476967587) (lf 9150620974244193681436) (lf 11476967587) (lf 11476967587)) (node (lf 12101460473106039078920) (lf 7305649318299359805448) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15504007335) (lf 7231979457584931782704) (lf 15504007335) (lf 15504007335)) (lf 3375457))) (node (node (node (lf 109960357789828) (lf 1053928081825431563) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280693907620) (lf 8633995055385167888428) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436448841) (lf 8191327223218675843084) (lf 5436448841) (lf 5436448841)) (lf 1712305)) (node (node (lf 14027202705) (lf 1026922978950807610) (lf 14027202705) (lf 14027202705)) (node (lf 34638576050203) (lf 8412679170193105797178) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571222) (lf 828755800259641370) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371)) (node (node (lf 10478164980977407000588) (lf 6715389547731715719196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377182403) (lf 107762877898820) (lf 125908377182403) (lf 125908377182403)) (node (lf 122609909481630) (lf 828753601907441700) (lf 122609909481630) (lf 122609909481630)) (lf 3424567)) (node (node (lf 125905692565637) (lf 1035927976698888232) (lf 125905692565637) (lf 125905692565637)) (node (lf 7969930299079227113608) (lf 1071957875511640072) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16711983305) (lf 972885284000301124) (lf 16711983305) (lf 16711983305)) (lf 3539303))))) (node (node (node (node (node (lf 548869) (lf 3506539) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 954865381221548072) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 8191210127429340741640) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 972888582535184458) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 100064618266664) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8634031084182186917932) (lf 3288719403) (lf 3288719403)) (node (lf 14027448521) (lf 747685509006147604) (lf 14027448521) (lf 14027448521)) (lf 958515)) (node (node (lf 3422724115) (lf 1053944576715079738) (lf 3422724115) (lf 3422724115)) (node (lf 105015911211163) (lf 9150620990736868098106) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401685) (lf 828759098794573850) (lf 5973401685) (lf 5973401685)) (lf 3449251)) (node (node (lf 88521223397525) (lf 7895981168451274506268) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111478853765) (lf 909831586185822270) (lf 117111478853765) (lf 117111478853765)) (node (lf 193520355475536) (lf 828759099465662500) (lf 193520355475536) (lf 193520355475536)) (lf 3473723))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 1053954470104891432) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458639373) (lf 6493929530858903093260) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742821) (lf 8191327254005001420868) (lf 7315742821) (lf 7315742821))) (node (node (lf 95118293049477) (lf 136348502523944) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 8412553067204515938358) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 891813891221798932) (lf 1728659) (lf 1728659)) (lf 991351)) (node (node (lf 10537312389) (lf 954875276826345479) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 8486529204579442917448) (lf 516143) (lf 516143)) (node (lf 729161) (lf 765703206855852070) (lf 729161) (lf 729161)) (lf 3326223)) (node (node (lf 4228112411) (lf 8633913981795782049820) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 7674512142180183867400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442819) (lf 8781442903887011250214) (lf 15772442819) (lf 15772442819)) (lf 3260743))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 6863008545114027376684) (lf 129205167022243) (lf 129205167022243)) (node (lf 8117504253868195217548) (lf 7010510422517748121612) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906480301)) (node (node (lf 1695889) (lf 1026915282369413164) (lf 1695889) (lf 1695889)) (node (lf 12349374612) (lf 7896161326730020814902) (lf 12349374612) (lf 12349374612)) (node (lf 990910679573217476) (lf 882793497961725974) (lf 990910679573217476) (lf 990910679573217476)) (lf 1117028512710705334)) (node (node (lf 963870385950048390) (lf 1117010364392734806) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4765294659) (lf 9150611993433217990732) (lf 4765294659) (lf 4765294659)) (node (lf 14967005339) (lf 972874287273410608) (lf 14967005339) (lf 14967005339)) (lf 3490077)) (node (node (lf 88521290514576) (lf 8486457122796149047324) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535120453701) (lf 891800696276959240) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 8781623047872106397734) (lf 15369543845) (lf 15369543845)) (lf 3244369))) (node (node (node (lf 1237127) (lf 918820090991050763) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 7527172396562072010796) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448519) (lf 7969849200743446724620) (lf 14027448519) (lf 14027448519)) (lf 16040960177)) (node (node (lf 5435957257) (lf 1116992771199516683) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322663) (lf 7822338323837052616762) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110881943) (lf 7674737329858134196246) (lf 122610110881943) (lf 122610110881943)) (lf 1711431637323710524)) (node (node (lf 102814874558611) (lf 1117021359777448042) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 9150621006130030886998) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810637) (lf 972885282389688388) (lf 1810637) (lf 1810637)) (lf 3309867)) (node (node (lf 1017906985415508131) (lf 918828887084204072) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 119311039013063) (lf 7305658325498614562824) (lf 119311039013063) (lf 119311039013063)) (node (lf 15503777959) (lf 7969930285327948841008) (lf 15503777959) (lf 15503777959)) (lf 3539297)))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 1116994970222805032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198019) (lf 7969876220142187741192) (lf 13893198019) (lf 13893198019)) (node (lf 13355938164155175485482) (lf 7305793463174249873470) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1400971) (lf 109960223064104) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8634040091381441675308) (lf 3154468903) (lf 3154468903)) (node (lf 14027399313) (lf 882793497827508244) (lf 14027399313) (lf 14027399313)) (lf 811091)) (node (node (lf 10403094675) (lf 918844284475113544) (lf 10403094675) (lf 10403094675)) (node (lf 12550750362) (lf 8486421118188385828936) (lf 12550750362) (lf 12550750362)) (node (lf 5973401673) (lf 7453340374375221149722) (lf 5973401673) (lf 5973401673)) (lf 3178761)) (node (node (lf 121506572230797) (lf 9150359765465805717532) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182341) (lf 6272523563778688778248) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 972878685588357156) (lf 6913040483) (lf 6913040483)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1035944469373550632) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 6272586616372495335436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 8781587036667273412678) (lf 7315693613) (lf 7315693613))) (node (node (lf 6346382602072256233604) (lf 819749693805658123) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 7527172402059630149686) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 7674728321559367811092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 974951)) (node (node (lf 954848892909928580) (lf 1053954470104891403) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911309471) (lf 9150620998433449492552) (lf 105015911309471) (lf 105015911309471)) (node (lf 136903762043093) (lf 891803996422455334) (lf 136903762043093) (lf 136903762043093)) (lf 3277079)) (node (node (lf 6375858207) (lf 7896107269240841109532) (lf 6375858207) (lf 6375858207)) (node (lf 118210990497987) (lf 828744803935240200) (lf 118210990497987) (lf 118210990497987)) (node (lf 59930162520133) (lf 909828290939273254) (lf 59930162520133) (lf 59930162520133)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 109960223064075) (lf 10000375941) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 8412535047308448284716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898083468) (lf 7010528436916257636364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449960495)) (node (node (lf 1302663) (lf 1053936880133685292) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 8634040096878999814198) (lf 30239992635415) (lf 30239992635415)) (node (lf 990910679573102740) (lf 999887088273571862) (lf 990910679573102740) (lf 990910679573102740)) (lf 1693419988264583256)) (node (node (lf 5972877333) (lf 1053967664244621323) (lf 5972877333) (lf 5972877333)) (node (lf 13624713411) (lf 8412679184486756958292) (lf 13624713411) (lf 13624713411)) (node (lf 122060556353690) (lf 111063023747146) (lf 122060556353690) (lf 122060556353690)) (lf 3260709)) (node (node (lf 10805805200) (lf 8486466129995403804700) (lf 10805805200) (lf 10805805200)) (node (lf 44535120453641) (lf 999887087334047752) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 855785095679164458) (lf 61029808136231) (lf 61029808136231)) (lf 3424597))) (node (node (node (lf 4899020805) (lf 963856091224653852) (lf 4899020805) (lf 4899020805)) (node (lf 97318390292645) (lf 8486403088396713525292) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 7674737324360576057356) (lf 16040714443) (lf 16040714443)) (lf 17248936145)) (node (node (lf 11879456909) (lf 918836583665713159) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287311014) (lf 8633995063081749282874) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122609976631447) (lf 936836693758705690) (lf 122609976631447) (lf 122609976631447)) (lf 17181802716)) (node (node (lf 10671579283) (lf 900805692213231644) (lf 10671579283) (lf 10671579283)) (node (lf 55531042021381) (lf 9150639028225121796196) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832738461) (lf 936859783905542218) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 88255274378863047984037892) (lf 1035922479140667432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 7305703361494888349704) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 891817192172601406) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 1026930672914726952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 7969885227341442498568) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 7969885257028256448574) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42334217805837) (lf 116557292929064) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 9150611975841031946284) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 999887088139354132) (lf 14430150867) (lf 14430150867)) (lf 2023651)) (node (node (lf 14161240211) (lf 1026930675263766600) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 8412670170690432434248) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 8781650062872800903194) (lf 8120901719) (lf 8120901719)) (lf 3195149)) (node (node (lf 121506572181645) (lf 7822239228152575868956) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670170696942895236) (lf 5534689829625983565832) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913024035) (lf 7969903257133114802212) (lf 6913024035) (lf 6913024035)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 1035945568885194792) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 8781343810401557757964) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726117) (lf 8191327257303536304202) (lf 15906726117) (lf 15906726117))) (node (node (lf 7527046286980775231620) (lf 900814492534374444) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215841098488869093392) (lf 8486403093894271664182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530437) (lf 7674755343157132083220) (lf 119311307530437) (lf 119311307530437)) (lf 7986798647)) (node (node (lf 5838725143) (lf 963886877550231636) (lf 5838725143) (lf 5838725143)) (node (lf 105015575691422) (lf 8486457149184428113996) (lf 105015575691422) (lf 105015575691422)) (node (lf 119311374647496) (lf 1071947981517602854) (lf 119311374647496) (lf 119311374647496)) (lf 3522841)) (node (node (lf 14966595743) (lf 9150485866255372320796) (lf 14966595743) (lf 14966595743)) (node (lf 127008023044291) (lf 720660611901636616) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134604253569890156580) (lf 1071957877524906022) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375437))) (node (node (node (lf 13221666949) (lf 85770966990876) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 7379535393577343860780) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 8191120057635816423436) (lf 7449747535) (lf 7449747535)) (lf 16040943847)) (node (node (lf 1695903) (lf 837769590141796363) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578646) (lf 9150611981338590085174) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 828753600967917590) (lf 52232641372183) (lf 52232641372183)) (lf 17249018073)) (node (node (lf 153937533648904) (lf 1053968765702455398) (lf 153937533648904) (lf 153937533648904)) (node (lf 14161600707) (lf 8634103163766457532500) (lf 14161600707) (lf 14161600707)) (node (lf 1810525) (lf 130854233047150) (lf 1810525) (lf 1810525)) (lf 3260711)) (node (node (lf 2886000675) (lf 8634103132980131954716) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 6493992579054663139336) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400242012120989734) (lf 7674737340853250474026) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359063))) (node (node (node (lf 79791760605864921497911300) (lf 1026906486276390940) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 7896125292435443646508) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 7969903243938975268876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 15906513073)) (node (node (lf 14026940553) (lf 954865384912748602) (lf 14026940553) (lf 14026940553)) (node (lf 16711622839) (lf 8486457139288823463994) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068439) (lf 7010510430214329516058) (lf 135804653068439) (lf 135804653068439)) (lf 210014640521278)) (node (node (lf 1286173) (lf 1035913683047612444) (lf 1286173) (lf 1286173)) (node (lf 117111478853827) (lf 792710508083281932) (lf 117111478853827) (lf 117111478853827)) (node (lf 778271) (lf 1071971071261786192) (lf 778271) (lf 778271)) (lf 3244337)) (node (node (lf 15369281699) (lf 918834384642424872) (lf 15369281699) (lf 15369281699)) (node (lf 119311039013001) (lf 891813890416492552) (lf 119311039013001) (lf 119311039013001)) (node (lf 16711999689) (lf 1071961177267748926) (lf 16711999689) (lf 16711999689)) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 954875276826345512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 8781650052977196253192) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458493610) (lf 7674737355146901635140) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112709673787525) (lf 125351036780555) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468655) (lf 7379535399074901999670) (lf 16040468655) (lf 16040468655)) (node (lf 1761491) (lf 7305658332095684329492) (lf 1761491) (lf 1761491)) (lf 991349)) (node (node (lf 10182981046450943836164) (lf 1053952273028038728) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 8412679177889687191624) (lf 1564735) (lf 1564735)) (node (lf 66526426865737) (lf 882795697656070180) (lf 66526426865737) (lf 66526426865737)) (lf 3162383)) (node (node (lf 990878240020267148) (lf 7379535384781250838556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56629748359235) (lf 828743704423596040) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789603) (lf 828755801064947750) (lf 15369789603) (lf 15369789603)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 1053967664244621352) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510062301325) (lf 972865489838211084) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941709) (lf 8781650096957661364312) (lf 1941709) (lf 1941709))) (node (node (lf 1187979) (lf 918828887084204043) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 7896125297933001785398) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237829) (lf 747685509140365334) (lf 121510599237829) (lf 121510599237829)) (lf 16712130743)) (node (node (lf 118209782145171) (lf 1053958868151468043) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926021685296) (lf 8634040108973627719756) (lf 175926021685296) (lf 175926021685296)) (node (lf 136354006204616) (lf 999892586502799402) (lf 136354006204616) (lf 136354006204616)) (lf 3375389)) (node (node (lf 12819095703) (lf 8486421093999130017820) (lf 12819095703) (lf 12819095703)) (node (lf 8486466154191170060422) (lf 792721504474628104) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369789605) (lf 7674737338654227218470) (lf 15369789605) (lf 15369789605)) (lf 3490125))) (node (node (node (lf 188423) (lf 837755296490422283) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 8412553061706957799468) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 972878683977744396) (lf 6375989319) (lf 6375989319)) (lf 131407411994831)) (node (node (lf 1140957193) (lf 963870384875814966) (lf 1140957193) (lf 1140957193)) (node (lf 135802505339063) (lf 7896107285733515526202) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748167) (lf 7969786155846221561878) (lf 119311441748167) (lf 119311441748167)) (lf 1153058410315055288)) (node (node (lf 10404224882845061103626) (lf 1117019159478976523) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8338874188302428700867) (lf 9150639019429028773972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241820749) (lf 972881983854805054) (lf 6241820749) (lf 6241820749)) (lf 3457321)) (node (node (lf 15235063971) (lf 9150638988642703196188) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614661) (lf 7969732104954111623176) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 7969849220534656024624) (lf 16040911047) (lf 16040911047)) (lf 3408225))) (node (node (node (lf 109960827576454) (lf 1053928084040663068) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062946280693907596) (lf 9150503889449974857772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436416017) (lf 8781623033578455236620) (lf 5436416017) (lf 5436416017)) (lf 17248690353)) (node (node (lf 7674638256168252833928) (lf 1035930177937129530) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11584834534455804051498) (lf 8634040099078023069754) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9076770979996205891734) (lf 7010528444612839030810) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3187075)) (node (node (lf 10478164998020038606868) (lf 6862963500321660567580) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111747322053) (lf 114359947665488) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376104025) (lf 7305658340891777351716) (lf 6376104025) (lf 6376104025)) (lf 3473719)) (node (node (lf 15369281669) (lf 1053942375476805672) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 7231979435594699227144) (lf 1663051) (lf 1663051)) (node (lf 2040009) (lf 1071964475802632260) (lf 2040009) (lf 2040009)) (lf 3359083))))) (node (node (node (node (node (lf 155659) (lf 3539307) (lf 155659) (lf 155659)) (node (lf 56628540137507) (lf 1026922976333217832) (lf 56628540137507) (lf 56628540137507)) (node (lf 13758980291) (lf 7305793433487435923464) (lf 13758980291) (lf 13758980291)) (node (lf 13355938164705535475786) (lf 972891881070067792) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 614411) (lf 100059182333963) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 9150539918246993887276) (lf 3288719399) (lf 3288719399)) (node (lf 14027432137) (lf 792721505279934484) (lf 14027432137) (lf 14027432137)) (lf 974947)) (node (node (lf 1812127763) (lf 1116994971229945914) (lf 1812127763) (lf 1812127763)) (node (lf 12752216234) (lf 9150639005135377612858) (lf 12752216234) (lf 12752216234)) (node (lf 48934106603593) (lf 855785094605422618) (lf 48934106603593) (lf 48934106603593)) (lf 3514795)) (node (node (lf 88521223397517) (lf 8412490002516081475612) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377247941) (lf 5460866824533992112136) (lf 125908377247941) (lf 125908377247941)) (node (lf 193520355442768) (lf 7305703376888051138596) (lf 193520355442768) (lf 193520355442768)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 1333091880732508196) (lf 1117004865827602472) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 100344827939109294114947140) (lf 8781325796003048243212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742797) (lf 8781623064364780814404) (lf 7315742797) (lf 7315742797))) (node (node (lf 112710479093893) (lf 136347495235595) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 8486340043499488362550) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 936849887495585812) (lf 1744981) (lf 1744981)) (lf 8121147495)) (node (node (lf 117108525670533) (lf 1026932871938015243) (lf 117108525670533) (lf 117108525670533)) (node (lf 516127) (lf 8634103157169387765832) (lf 516127) (lf 516127)) (node (lf 991321) (lf 792724804620124198) (lf 991321) (lf 991321)) (lf 3195157)) (node (node (lf 6375596059) (lf 9150422815860589019164) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 7969660047360073564168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442787) (lf 855785095410728998) (lf 15772442787) (lf 15772442787)) (lf 3293511))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 7379517379178834346028) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 7453232280287582666764) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1957999)) (node (node (lf 1302667) (lf 1035922481355735084) (lf 1302667) (lf 1302667)) (node (lf 1343636) (lf 8412670160794827784246) (lf 1343636) (lf 1343636)) (node (lf 990910679573217428) (lf 891800697216483350) (lf 990910679573217428) (lf 990910679573217428)) (lf 2039929)) (node (node (lf 963870386419851398) (lf 1117010363385823243) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5033730115) (lf 8634112166567665778764) (lf 5033730115) (lf 5033730115)) (node (lf 14966939803) (lf 104465953980478) (lf 14966939803) (lf 14966939803)) (lf 3522845)) (node (node (lf 10805821596) (lf 8634031075386093895708) (lf 10805821596) (lf 10805821596)) (node (lf 48933166964805) (lf 909815094786473992) (lf 48933166964805) (lf 48933166964805)) (node (lf 1062975421309026468) (lf 828759099868315690) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342673))) (node (node (node (lf 1368199) (lf 918820095219302428) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 7822320301741961707564) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966989007) (lf 8781505939988143390732) (lf 14966989007) (lf 14966989007)) (lf 2105583)) (node (node (lf 5436219409) (lf 1116992772475125814) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 7896125300132025040954) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 7969930271034297679894) (lf 135804250415303) (lf 135804250415303)) (lf 2105581)) (node (node (lf 10537361555) (lf 774704900767809564) (lf 10537361555) (lf 10537361555)) (node (lf 55531042054213) (lf 9150639020528540401750) (lf 55531042054213) (lf 55531042054213)) (node (lf 1810589) (lf 1071964474192019524) (lf 1810589) (lf 1810589)) (lf 3326251)) (node (node (lf 1351717) (lf 954857684640038952) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 7969741112153366380552) (lf 14027399367) (lf 14027399367)) (node (lf 131407143526567) (lf 8191327243009885143088) (lf 131407143526567) (lf 131407143526567)) (lf 3375461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 918844280247222312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772278987) (lf 8191237149027105013768) (lf 15772278987) (lf 15772278987)) (node (lf 130307900137643) (lf 7969876249829001691198) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1663115) (lf 109955994943499) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 9150548925446248644652) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 891800697082265620) (lf 941365585509941392) (lf 941365585509941392)) (lf 811059)) (node (node (lf 14161191059) (lf 954873081225707592) (lf 14161191059) (lf 14161191059)) (node (lf 104466155389082) (lf 8633995070778330677320) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120901719) (lf 8781505947684724785178) (lf 8120901719) (lf 8120901719)) (lf 3211529)) (node (node (lf 88521223348365) (lf 6863008536317934354460) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172896167502018) (lf 6493884492663606050824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181475939) (lf 7969849213937586257956) (lf 7181475939) (lf 7181475939)) (lf 3440961))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 1053958868151468072) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 828747003226963980) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 8191327255104513048646) (lf 7315497005) (lf 7315497005))) (node (node (lf 7526974222789667537028) (lf 819749699509993516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719401) (lf 7822320307239519846454) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726246480931749908) (lf 7969876226739257507860) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 974935)) (node (node (lf 1237015) (lf 1117004865827602439) (lf 1237015) (lf 1237015)) (node (lf 105015844192430) (lf 9150639012831959007304) (lf 105015844192430) (lf 105015844192430)) (node (lf 136903762043081) (lf 909818394931970086) (lf 136903762043081) (lf 136903762043081)) (lf 3408153)) (node (node (lf 10805829787) (lf 8412616103305648078876) (lf 10805829787) (lf 10805829787)) (node (lf 118211393167559) (lf 7305586267904576503816) (lf 118211393167559) (lf 118211393167559)) (node (lf 59930162274341) (lf 936849888703545382) (lf 59930162274341) (lf 59930162274341)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 116557292929035) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 8486322023603420708908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 7305676342096147333132) (lf 5436465227) (lf 5436465227)) (lf 7449927759)) (node (node (lf 1433735) (lf 1116987273641295883) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 9150548930943806783542) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 6272631657866327261206) (lf 1761367) (lf 1761367)) (lf 206716307144792)) (node (node (lf 5972877321) (lf 1117018060974129252) (lf 5972877321) (lf 5972877321)) (node (lf 14161584323) (lf 8634040113371674230868) (lf 14161584323) (lf 14161584323)) (node (lf 122060556288154) (lf 114361558630480) (lf 122060556288154) (lf 122060556288154)) (lf 3162407)) (node (node (lf 1335331) (lf 8634040082585348653084) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 1071944681372106760) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012121219142) (lf 972878685991010346) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473749))) (node (node (node (lf 2751602697) (lf 963856087935844363) (lf 2751602697) (lf 2751602697)) (node (lf 97318390292621) (lf 8633977040986658373676) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 7969885229540465754124) (lf 14966972615) (lf 14966972615)) (lf 17248936113)) (node (node (lf 14026940557) (lf 918836583665713163) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287310998) (lf 9150503897146556252218) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 118211661586583) (lf 828752501724708890) (lf 118211661586583) (lf 118211661586583)) (lf 7449862207)) (node (node (lf 12550660251) (lf 918820090991149084) (lf 12550660251) (lf 12550660251)) (node (lf 97926090784102505085681668) (lf 9150639029324633423974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826911) (lf 972888580924571722) (lf 1826911) (lf 1826911)) (lf 3506477)) (node (node (lf 10773348921001831055364) (lf 1116987273641295912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119310502109321) (lf 7969786148149640167432) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892581) (lf 909831590682116158) (lf 1892581) (lf 1892581)) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 1035937872303685672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 7969930263337716285448) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 7969903271426765963326) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 80999653353768227677749252) (lf 117656804573224) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 8634112148975479734316) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 7674584206371291693076) (lf 1745107) (lf 1745107)) (lf 2023635)) (node (node (lf 945840594210685075) (lf 1026930675532202056) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 499757) (lf 8486457146985404858440) (lf 499757) (lf 499757)) (node (lf 5973385289) (lf 747687708834709540) (lf 5973385289) (lf 5973385289)) (lf 3244301)) (node (node (lf 720662262378037388) (lf 8412535038512355262492) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670172895966150788) (lf 720657313366704136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 7969930278730879074340) (lf 15504023779) (lf 15504023779)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 1053959967663112232) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886871693) (lf 101165808320524) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 8781623067663315697738) (lf 15906726093) (lf 15906726093))) (node (node (lf 253963) (lf 900814492802809900) (lf 253963) (lf 253963)) (node (lf 11879702701) (lf 8633977046484216512566) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 7969930269934786052116) (lf 119311307530389) (lf 119311307530389)) (lf 7986667575)) (node (node (lf 5838921751) (lf 1026937269984591883) (lf 5838921751) (lf 5838921751)) (node (lf 4228358193) (lf 8634031101774372962380) (lf 4228358193) (lf 4228358193)) (node (lf 136354006221012) (lf 855777398426681386) (lf 136354006221012) (lf 136354006221012)) (lf 3162395)) (node (node (lf 10671579287) (lf 7822338307344378200092) (lf 10671579287) (lf 10671579287)) (node (lf 127008023109831) (lf 738678308946083848) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076771388835266596) (lf 7231979452087373643814) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 85764591550475) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416811) (lf 7527109346167288709164) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302214727) (lf 7969786150348663422988) (lf 5302214727) (lf 5302214727)) (lf 16040943823)) (node (node (lf 1695919) (lf 900819990092513334) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503480342) (lf 9150620988537844842550) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038939215151174) (lf 7231871356900223533078) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249018041)) (node (node (lf 153937533632520) (lf 1053968763756265483) (lf 153937533632520) (lf 153937533632520)) (node (lf 15235342531) (lf 9150611997831264501844) (lf 15235342531) (lf 15235342531)) (node (lf 761941) (lf 882809991307231294) (lf 761941) (lf 761941)) (lf 3309863)) (node (node (lf 3422904355) (lf 9150611967044938924060) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852041) (lf 828752500516749320) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911075) (lf 855785096081817648) (lf 16040911075) (lf 16040911075)) (lf 3490135))) (node (node (node (lf 79174032212100) (lf 1035913685262712860) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390243469) (lf 8412634126500250615852) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 8781559983183671934988) (lf 1712209) (lf 1712209)) (lf 2105553)) (node (node (lf 11879587985) (lf 963872580610506763) (lf 11879587985) (lf 11879587985)) (node (lf 16644513974) (lf 8634031091878768312378) (lf 16644513974) (lf 16644513974)) (node (lf 9076798002144061571270) (lf 8191102050933888303130) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 210014103650366)) (node (node (lf 15944730714125) (lf 1053928081825529884) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 96767761621040) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038159) (lf 999917875270238296) (lf 14967038159) (lf 14967038159)) (lf 3359031)) (node (node (lf 11611185285) (lf 954863182198259752) (lf 11611185285) (lf 11611185285)) (node (lf 14027399305) (lf 936849886690279432) (lf 14027399305) (lf 14027399305)) (node (lf 2040037) (lf 891820490707484740) (lf 2040037) (lf 2040037)) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 963882476215304232) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162629) (lf 7674512144379207122956) (lf 59928820162629) (lf 59928820162629)) (node (lf 1062978719843958954) (lf 7969885260326791331908) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95118293082253) (lf 126452897726504) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 7527109351664846848054) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 7674593213570546450452) (lf 14430134467) (lf 14430134467)) (lf 958565)) (node (node (lf 10537312403) (lf 1053952273296474184) (lf 10537312403) (lf 10537312403)) (node (lf 4228341815) (lf 8486466154184659615816) (lf 4228341815) (lf 4228341815)) (node (lf 5973385289) (lf 891802896910827556) (lf 5973385289) (lf 5973385289)) (lf 3211535)) (node (node (lf 990879889489035404) (lf 7527109337371195686940) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630151028807) (lf 7231790284410349322248) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772475619) (lf 828759099599880230) (lf 15772475619) (lf 15772475619)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649251) (lf 1117018059967332392) (lf 102816082649251) (lf 102816082649251)) (node (lf 121509793800333) (lf 7969732107153134878732) (lf 121509793800333) (lf 121509793800333)) (lf 1941677)) (node (node (lf 1187975) (lf 954857684640038923) (lf 1187975) (lf 1187975)) (node (lf 12416491669) (lf 8412634131997808754742) (lf 12416491669) (lf 12416491669)) (node (lf 121510599237781) (lf 792721505414152214) (lf 121510599237781) (lf 121510599237781)) (lf 16577781975)) (node (node (lf 118209782210711) (lf 1117009264881107028) (lf 118209782210711) (lf 118209782210711)) (node (lf 21475344432) (lf 9150548943038434689100) (lf 21475344432) (lf 21475344432)) (node (lf 14967087259) (lf 101166882226224) (lf 14967087259) (lf 14967087259)) (lf 3391773)) (node (node (lf 14966579351) (lf 8633995046589074866204) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489772093574) (lf 101165808287752) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 125909316706469) (lf 7969885243834116915238) (lf 125909316706469) (lf 125909316706469)) (lf 3539277))) (node (node (node (lf 319495) (lf 837755301926486044) (lf 319495) (lf 319495)) (node (lf 59926672416805) (lf 8486340038001930223660) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 7305766414088694906892) (lf 7449731143) (lf 7449731143)) (lf 131407411994799)) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 8412616119798322495546) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 972878684648833046) (lf 119311441748119) (lf 119311441748119)) (lf 893021)) (node (node (lf 87421711769747) (lf 1117019160754192486) (lf 87421711769747) (lf 87421711769747)) (node (lf 1613893) (lf 8634103164865969160278) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 999903581619077182) (lf 6241820701) (lf 6241820701)) (lf 3522857)) (node (node (lf 11476983971) (lf 819749693805658152) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125765) (lf 828753600028393480) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 7969876242132420296752) (lf 16040911015) (lf 16040911015)) (lf 3440993))) (node (node (node (lf 1138699) (lf 1116978477548142603) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 7896161321232462676012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396576851988690042896) (lf 8781650055176219508748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1153052362329948336)) (node (node (lf 1204243) (lf 1035930175722176523) (lf 1204243) (lf 1204243)) (node (lf 11584834534455804051482) (lf 9150548933142830039098) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076798002144061472918) (lf 7674611231267590848538) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195139)) (node (node (lf 10478164998020038606860) (lf 7379472334386467536924) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907840344261) (lf 118757994176600) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376071249) (lf 7969741127546529169444) (lf 6376071249) (lf 6376071249)) (lf 3522871)) (node (node (lf 1026915284114751620) (lf 1116992771199516712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175202411205714526218) (lf 7305766411889671651336) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136354878750920) (lf 936857586492899398) (lf 136354878750920) (lf 136354878750920)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p35169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d604480b481630224058421580ce0852209c08f082508660338218842f019c10b421b80ce086a127c08d049d091e046824684930234124424b811a092a72dc08d1cb50936046824c877701a41dd414180ca05020a3c065028d0526032814880fb018c03e40af811202ba056c089015902ce04480b2828b01940a2414380ca050a03cc06300f105ce0458172877b01a41de43bf80d20efa1dcc069077139d61a98e74843b019c10e4f6d83621d5603287549ed71694016476d90221db27b4c6670dd93d3e03281b102811d96322827a8e3308c43b287d90e323d3c04b43c180d20f027b3c57b1ecb12742a84f638c7209f27b0c6eb0c3e1a642a94f5f890e110a39bc82b0e6d3d7601483969ea7022c0dd8f528f83076415380670f813d6e0ec81fe8ec30ec427e42338ec208ca72ec08d1cb93d6615186609eaf01142f9807880ef011403180769d1701247454f5581f6119406c4f5381f6119c06c474f8e9e026a405c323131d1ca640587289ea30c844f047c18bbe085a38ec79f0e1902ee05d87c10e393d3e0ba81c286631a741984f4d8f421ebe41687ae9e970ae406c4f4981ee07127a3caed0c922baa7a2c1a50106041c167872a9e8700c404d47218e4202ea3e0c82b0f8211fa77bcef701751c86390871100e91c9639280ba9e83130429e4f3f8e3a02ea777ceef04153bee09484ca902b20cc40a869293e30c844f84aa386462a8a3bac7110ee91bfe00780bb1df61bfa79ec7d90ec93bf60468efc903701940df84e502851e7640d879c8f531e243d4474f8e9e02ea38fc71f01753cee79283409e7303b415d4f378e221c5a79ac29b06653cce0dc82f29dbb1a7476e4f31862e0ac41a04f2f86223cb619083389e5721043c1c8330f053ca60dc87c7854a0cca38dc7c70f121c6a793c0ed04ee0aea3d3c08901da09dc3d34f2590421e3a791c1e7058d3c863658f1f8dca207c41988308ebb20443ae4f1d87621402383c7070fa13c6e74b85829dbb1a9436547819e2a1e0441f8edc9043208c41047238e4602ea78cc7d70fc6211a3e5c8330f953b3619c8ecd0f013c5e35785710de93c5615e832905fd3c160758f048e0703a43814eeb8182031c7754ef180ca06f47784f1384621d8605d8efb0ec13a260248e888ea7206c3a9471190361c4203bc0e900ed1cae02e80bb0e5604e2788c83f0f013c3e07c81ca8e2b20b438a47738ee60ad272fc6f5107b1b9472f883c9e0f392c3f347a7809e02b23abc82d0ec11d3e38e882b0e251c0e044804501591c063d480bb0e061c9237ec74f0eae1bf4380870d0f4e3c1a786c72101753c1e78380749e1702ec1d387210f47206c3d14f09811e118c06c472b8e56206c3904f07800a0e9a782c089031e3baa39dc80b0e753c0e1ee83929e030a941784eff90561d3a39cc82d0e713bf60ed824e8f3f20ac3cf4efb905a1c7a77bcef70e453be606082ba8eab042c0a0472d8e5a202c3aa4727905a1c9a776c08d1dd93bde1048ef58e021d5a779c8410fff20cc3ff4ef185b60502777c75701761c043914eed8542092a3b9c0bb0ee620ac38e4eeb809a02b2774c067054a076410a407b80c601ea727c067054a076410b4e4d8d4a1bcc72686c886631a94727432f8662034c1974ee781aa0cca772c37d0eff15a426247098e121dfa771c52d0db93b860f0869a8e0f1c1c4134edf8ab6160a76ec78b06753b6e35386c88e172074385883d1db31a9437a4eab9d561e02382c8210e0a1e3c19c4ebd855a0ce20e4c0f903913ae60e08ebd0665161637285851d7220c276bc6bd05ea1b7276ac7e10e0e1e4c19d4ed382323aba768c6e306753b3e73b802c9d9b1c2c3c54ecb8f161c2c41e8ec69d93076c02781fe9d8712542968ec29d8f1ac437a4ec5892a15ac761c129098d3b0619d86e30b053afe3c58777907e1dda75ec0d70af53aee3e58eb990661f7275bc5650dd938c628683a11c613ad609b82d49d6715b4758c63d0dd93abe17a82c2902f205c34947cd90461f32399c7070e653ab602981fe9d5720fc40e4ea981ee0aea3eac7050ef60b523e4c4d70f9220fc3ea4ea78cc61bb2752c027005216a2751c1e305460922750c2a1048d3a7e14f82489d3b18dc74dc5650816110a74cc5811d2f208441187de9d2b1ac419182d29d271a84283849309513a4600a802907213a3e0ed830c9d1b0c24186808d03b60a841244e8b80c603cc03b4e8980c60fe403d400180060004143820b056a1d3c41587729d0f031406a81c49d0b01a41dd86bf07713a0e405872c9d030eec73fc5d90bc21a6a73ec0cb01a200b273dc69f0b7239e637287eb104620d273bc1dd0d3513e635f84f900d211a41dd4e7580d211a41dc4e738db614f2738c47301b139be34a869909f539b60318076839b042c09641c7839a03040e34e6b80c60fdc03c4e6980c60fc403c44ff89fe1a5c27c4e6788ca01a41ee834b077539963728339106220cc3c64e6383fa07d40164e618ada1bb272fc83f105d3976151824a9cb7077c1234e598d3a1b2c2d98e57903e1fa641987e89cab0994729c6e50eda204441b4e518d3a1a942f686471c9f1b2c3798e4d903a392e41f883c8d9b1a7435485150d99392634e85230d9d391e34e86ab0d99391624c849b0059390e15e831f1c830c4417e421d83be0a7c10e4e3f840a089a364c69d0d91) (ReplayFast.packedGroup 6 0x1a4418150618aae020c040817ea0b7021c804881f010605ec3db90551276155c31d8519103a392c3ff87cb0f061cfc04284a909221a34348905b1252411c4ab860b0dc218a418188c911fe417c7f98878a0bf1594055905d82d20672823c5650d4a1664205854b208e186282dc17b2012207c3db90551276155c0438081085211ec82cc5f912354156043808120aa125c2b184cb06be0e0c1c3891b1252415e23d8428a0ab15542ac8929092e414e1c384caa0134024724891aa0a31b0c280504f8d860bba804c6a5201205ec35286c90a32143c49d8941209b0e0c825c495099141262b8850f0b05411e323856f0de1411640987fd0c15410e24a84c6a07f207c367417b82f640fc2ab893aa07f1a9409486cb10f240fc40f5041870e171a81fc17b0dc6020408c80830e7e05e281ec23d061940ee2b7854ca073166430c503786420c0281ac5650816152a819c567202140c63a288308f6b1fcc3da501182d215320bdc5270d4a1b2440f901112761cfc08c8083010205ec817c12910f14046352851920223fbe7f787dea05b1f4441386c8a0571f3425550298c16255a813c6a502d21b24352881d1c961bd4810c31d0611404628c81190106020404285830ade15c44a0849d2042409c40f873f0f061f2c0c084ab10f21a442b3830320221532813c5190d9d40961508332a04315c44a085190d4a4084811c81f0d91408624e856f0232020c040873f02f621e42b3854d02d20c4447f501f8fba1f7c3e5901d904212ac34486c8a037049c26550198b3a166c0164ff38ab63fca80bc7f31031405623b8580a0271464254835f089a11dc2c4501182d223fa807c4970a9540361b4893a9e970adc7a5500b9e4a0cea804c5030d91401e09482c69fdb188c7f65005863a0cea801c23d0c35400604380810ac6159449d8929085610b423d836920013c7e78f86c8a003246c2fc89489fff08f41834ffd83b609227fdc6370c82255c4a48ff9810e02147f54ff78c46021c04080850dc6156449486450c6e190446489571292163c30588070ee209a4450c1e911413fd641088009fe7020c0408ff1863205fa7f7c8210d913fb604380850c7618cc4a489571fd7163c3054fe9811203ac06c4fe78aca15427f2c34b07be0ee238ac7150f413f8e1d3871d8e3a01d263bc59f0c3131ae63b85cd18d53f8602280ae9fbf15dc24e854a9fbb06dc08881729fb719142254fd981e639a60258e689faf06dc0a04fd58b8a0e4c1cb83ed0ac6131a7e9c10d035e06140b94fd181c200f4210809a9f9f05cc08a854a8ccb19943764ef78106017c14981a51ded3f360d881ca9f9707042bd4f6b8b4e3daa7e4c5a90d353f1e044819c9f8b15ac3764fc386ae0d5434d428f831e071a119c085051e08cc392800d0f520e92119c085051e0bec1194fc188ca0eea7dfc75304113ef6319861c9f770f841dd4fb9837e05027dbc6790dd93ed631b861e9f673afc19c4f9b8c663e6a7d8c10702b53ebe22a80ba9f5b034c0e146758cfa19d43764fab81ae123a7d4c30d06653e9e31f827e9ce307047384fa58b3e187a772c52b092a3b927d1c34507493e8632b80d89f3f20fc1ca4f9d8aba1b92173c2e70d3539c61548e709f37166430f4f998c66187a7cbcf851f113e5621080989cd703d47354f9387e201ea7c8c569098d3e3e36d82f69f1b11941dc4f8b88ca123a7c4c6770ce21bb27c3c0c301820cca7c2c0ef032a10f40574f8386960e427c0c02b07253df63d687250e1a1ea47be4f7f9cee07fa7bec075000a0e927bdc4d502711c660718285010a095401887189ef311c47bbc34b07753dd60248e6c9ee70d141d34f718c7209ea7b7c7950dc93d5e15483329eab0d2c1f083949e8b18dc3764f439cf216da79fc0ef087602c2777c6e51d031e5419d483f86a20d3c34d483b85520cd241cc0471cd920de07c848e906b050c419c6c305d91d3e040874e905f017c777482d80d23a0237ec0610df913e627c84fa90570a4c7a248238ada071a40bc0631ead20460348f54901f02047a1407580b601d22dac69f0b6916de34f85b68413017c104409b8102026a118c0850461056e041815a82bb020c0ae43a780c20e9a04bc081012d10060438400874b01841d243ab80c20eaa1d4c0610751083602f820c841f017c107420b80be082a09cc05d02710ffe04383fe8133020404c44ad8d4212b2258c6a1096112be35084ae89571a8425546cb8d3a1b2a367c69d0d9d12a635084a88b731a7c2dc45b18d3e16c22d9c69f0b65200e41188168fef208c3fb477b90461dea3adc8230eb51cc641187308fd7208c3f547e3906620ba3dbc8330f6d1da641987688e7f20cc39f47ad90563cfa007c82b001d1e5e41587ac8f2b1e5c3ca47878f2e1e1a3b8c7970ee11d7e3cb875e8e8f1e5c3a347358f2e1cd23f0c7e30fc11f5e3f187d68fa31f8c3e847bd8fc61ef23a2c7e30e891ff640888028ff320443fc47bb90221eea3d5c8110f551fb640887ec8df720fc37d47f3907e1ff23c4c83f0fe518c63c48630901b1e2440747d98fb220323cdc82d0f351d2e416874a8dcb20ec372483190721b92417c8310dc9206641786e4902720dc3724809906a1b92349c8190d251bee40986928c632024318400f8df6003a761c56b1d853b8e35d8ee29d4702347514e9f811a3a7a750c08d1d41)) (q (ReplayFast.packedGroup 6 0x159c466c08f0116153a462c62b0c4e23147cd88cca02f02240468643202d4326044808b0ad604a40ce47618d7e1d82863c0cb018e023c04590b50af6153a862c58f0b6540762ab901ca1872024860c8210d9d407634e8519106220243e8901c9d6b023c0458563217d1ade35b8eb4a17f125c2a850bd8c7e09f23c2c7fd0f0942ee40987ed0b6142e63fe8608a02f07e413f4ceba02e182241ec83d0de505de0bb8cea99171aac85c4177991605dc61c47d58faa210a85cc2d50d9242de3848828a16b023c0458f64a1671c1c25550b18d761b72857c021018e0502401c803108540ae8158808a0df41bc25450ad8d3a3c7a855c29f03be085a854c2992135429e02880b0a14b28ac50e83651421428e237882ca14318a432487e31082423a84fc1e30d35427634d81e30619426e0ec82169f770d2c7dd509988b60d242e683aa875317341d45097882642562b28398a127037c5c44d71844207440f54d6f9ade15fc6b8509183720c140b9508f8d5a1bca846c0f7036a0362845cdfb07a6381a844c471077d421e14b826d210b076c123508380524024722812ca103395c365507f862e0cea278c49f09e20d5c34d507d875a00b238ec0650e3941ee24e9010a0f3163c2db507780ae3e7a38ec06909fd0b5e22883cd0e3a0ea2168c2d10d160b5a836c0c30395415e14d82baa06f1f84418502f811a0a8406c502980ae00b2804c5a11ff71b0434d4ff9814609f20e9c28503a6094c1184fed88de0efa3dac4690f692576304831d12af08b4183494981da02c24a0c56d0156067a49dce4b0de124a61028da692370c644d048c98b1a16ca450c4930a0a12aa3c4c7890fcd10a6249842890f3160c3b7c7e1108d10a62828f1709561f344214399893a15320c0c10d02e505ee7f68879063205ec0c0880482f73fe40bd818191921d140408fed10f2020c0bf417b91920e6449d86a102f63fe4418417b873224ec81b86e111923fb443c8083010205ec08d818082f71d1c3f287410f9a1cc428188c91fda21e40bd895d0b0616242b889410a5e246c08d84b107a6055a1ccc8c91fda21e40bd895d0106020421486e10732140c29689410ae23b7c0bf873f0fb90e66214817b12ba0e642b4900912510e661cc88c9205e252431588a112520df4266442991923fe441889570ede021c0428683085240a2464cfed0ab621e2214cff90102021434f86a1129224ec2cc842903ce07e413488c8885305ec4ae82c70b8e17ec26084289ff33fb418c887892af3fb443c86230c763fec4a489290d3e3fe42b08957106218e418d88c8a06f0e640bd85fd12b940be1cc817b0bf625727fbc2a106693fb62b3817b12ba3fb47fb90749fdb159c0bd895d0df21bb4311863f0c763fb446489490ffa0c5c34f8812a01b0c4481b48a182f6257404380810df21bb4311863f0c763fb431e88c91292201c40289290e8e1ef4450900d0859388637c8c758c661bb21ccc17b12ba1be41cc47b586a60eea1ccc91b073241b42b1893a87330e646ca88c8873310a41cc87b912750e6618b83990232246c3da8c7506ce1bb431d89489b2b18fc37647b9892e1312214c4291b2a24ec1cc84c30f72232432290769b2b10a43dc88c90c8a41e448d47b992360e6421487b912761ed418b8d948f6b41b43da4d9586be246c1cc811918eb1a842ab85170f7f41bc25847b9870e36544a4869f0c5a04a443c855b20623fca214c399125210a43dc8561205d1ee61cc892908521ee41af8087010210b43df874718e9228608c8083010222846cac31b205d31d67f9902e9143060481747b989861ed60bd895d0c4641d2214c92907320d7c08c891b010e020449d855d20ae1ee43e6851709610e6680084290f6a41ec31d8645071f0e3c00c83988f6b246c800893b0f6a0d9c83e89488f6b246c800893b0852145c836817b12ba02040428c691ba609d483a44299236400449d85170aae41b40bd895d010e020404288c920fa25241b3862d114238846348dd320ea021c04084370c1e24a44ab847b08521ed47fc48a1a0fa246c800893b0a2e021c04088a120f6015c1cc8433088231d2450d07d1292246c800893b1192145c4508087010230fc6ca8051086a0e6283ec17b0bee257283dc91b200224ec83cd06d20ef05ec4ae90758df21bb2839c0ef016141c60288435069a0e42837c7d1106141b62aa80870102145c2b388790aca24a423d836308521ee43e69055823612c2804c62b0bee2522800c563092e131a0bdc17b11ff207c76e417ba01225243ff817b12ae0c0e3128ff882f70c0c3709009129218b4464862b125205ec3c1873f010602147f9887920be4152181c7830fd240244a4817b01060214800906d0dc615642ad8557125221e449d840b092e3f9c265816906be23fc181868f0b6141b639f869d0fc60c5c4648ff3062221e447f906b847a41a60b4830ca0031edc2aa9000a0cf1f2c3f485b10d1a12a2830c55d06d210b282dc63b0dd9416624b84caa0ab40dc47f5009a012207c3db817b20aa24ec82d906112520d8c82c506182f6418418b88c920cb07e41635061a0b60d7c804881f02f61edc82a893b0aae18ec34e87e320c2232431489570b323a7420590638cd21862830d009103e020c0bd87b720aa24ec2b285570c76209c3f087cb0f061cfc042906110f202ac82f901311fe) (q (ReplayFast.packedGroup 6 0x459e34c869509f93a9e00d80111cc204b2651c6671d4d1c8e3398fb682630a1c02c87231dea04c410443a988f20f0c8b38ca322d20f241d4853d097e3d047c49173a27e358a8b4c06922d245c689f8d68a2d30ea48a1c53d097e3e22651c47922d20f3c8a18ca2a2df16342d84ca3a2d20f3c8b38ca308f20ea403382bf114a45b68b68221044a370433d8da2a2db35fc6cb82230cf636228b4c52508f20ea403480671c5636fc33d8de30446229403491691c5545ae2b49042a2d31b3c41387e10b0215547c4516788f20f0c89c913f1921450e36788270fc2161a89cc6772285328e23c83c301a202fc0349139194e329424783c9194610e47c4513988f2459c8b484790786034405f806922da380470383c9091e44e48b58dfaa2db01a423c83c301a202fc1e783d51bfe37dc247913922d710e433b86eca2d30f0c1d480690a7a13044119152a2cf0f0c1d4852522560f246a8853d098235228a9cdff1bf30f246fc447998120f4c1eb847907860ea40349167227e454c7a08d60a2cf302423c80cd017e072c8b2c06900ca331c8b1c14b191d414e24a856920a5456635286f0983b102c30c4c0980d211e40318bb3819a02fc0e58bc488fb1914055844c88f30f341e583c307520344066806308f215ec29d8c1888f311ec23c83cd1812199c23e8bb3019a02fc033806303962ee25d9c49d1766151c8ac4bb3819e0334034806500c6307428085cd0d861afc19a8bb311bd456626780cd017e018c0e58bcf178e0d2484c8f4d07fd303e1908ed888fb0f0c23e847907960f341e28c090dd2199c1d480d1019a018c607857b099e033405f806500c6072c8ac9163052a2eac8ac8063176a033c06680630106041c0d1882b0e560b2c19a8bc0a2c7018c5e7515980ce018c5dc4c0f9832303c2a68399096a14ca604c3c5079a0f2c23c847b07860ea40319159181a30248b14c118ad63bea604c063181e0ea424b85630a76133c60485510dda2136068801f10993026031806717c6151c604834907fe1ec43d190991d4e30428b1c063078a0f341e58c0d078614f28b0c34907fd456600f8011078645641c88bcd1d6d45661e18bcd180b158c3764bcd803e004431e85c107252e7e06680bf03961cb2426c63d0c66104a1d4c0cd017e018c6028bcd0db60ea442681cb173e0f341e28bf309821cb25cfc6db225521361e1806900c6007c008884d173e2fd2426c3c300c6007c00883cd078a45645f94701a2b62fd21d4d1490bfa033405f81cb179a1b6c602806900ce01940318059109a235c6a58d29177e330422882cf01ca04cc09b8d471076355414a87010751457e3e587dd22bb155c2c14fe3801a000c7f150db8c5a436a5cfc3cd07a617dc1ca8df68dff01a437f83cd07a632aa37fc06900c62e841e28b9e826304cc09886fea2b70f341e98df6a2b317dc1ca51578e1a1e7c1d251558e2a02628a2c01f002217041ca4bcda28a033405f81cb179a35da8a9c069079a35aa6d0c49309512f365e6814f1b41452635e82f5224d368606680bf039601946d08ccc979b033405f81cb00c62f346d0d1490bfa451a6becd7d044a36828a6c06900ce018c1e583d717c9452e282851712211dd610f822117dd0ad63ba82b4a28f453c8a6914a980b451c8a48c0501a203340348065228215ea8a8c0671a65453e2888525122145360348065092a13f28a5c51b0a4a243a8a4c0d1019a1aec2bd5147a28e033405f806303962f328a3d147019a02fc03281cb1999451e60280cd017e072c0a78d76a28b0344066806900ca15ec35d9141893a13f2602cc0522811cb6032820f00c62efa107cc890296330209cc20f0e5a04e28a0d13f0db645028a1c0d1017e123c89c8eb6a283034405f8d4f091e15947c4513f819a44f605f81caa27718d4209513981a202fc31e848e904702fc068848f10463e22704c0631799301606880cd0a5e15ec7044bb380ca018c5d982cf1809382636d83f31c1144de1918ec7226b0ce4899c795109144c60c58308a25f09b415d512d8ace1bb2895c0691a95221644b81371109361611182211b0944a60fc82c0a24f019c03282f0a24b0fe403e482f850e20ba891c6fd0415448675f833aa23f1a640f2511d8612093a406c345078e0e92022c0451019446e227841707fe0dbc3ce87b0a23339f41dd511788e20eea88ac59f0c41444e06a80c503951f6606280c30cc11ece14580df1e19194e20086530fb21eca888ce610161443e02e81ab0e45443624f910b86b61a6a884c1890301441e2b284031fbd203607480788ecf08c43b3880d0ca5441680586cea2071f343c7510188da18441ad8412a1ff019c10b802301b143f640f87e90b6143ee24a90f98d861a6a878c62b21e143de023807aa1eb0d9c879c58f0b6143c61b285b08853155c21450ef8816112a213c58d0c5616c421387bd0fdd43b62cc82370c3543ae36184f6a1d3048c16350e78c8a02ac13e4f5d802a3d72872c62d062e07a4158826a9f4b0c8c83f4e0380a202d26fec08f011a3e925fdcdfd17f60f2470150e38c921742870c69d0a46156c78f50df8aca112286ec25d1895436e0f485b8a1b31a8485050d7a06e160a677cc2f04b233ba86ac633011e0234045861f0d321542349c69321a71f4425450d18ada1122867c56f0a9d433632386f2918b023c04688c4a197) (ReplayFast.packedGroup 6 0x17bc1ca403fa27e2e1c269803f00161b6c1e1806302962f2429e84bd1f1100fe1038451079a0f0c5c3800b0202134c08c806700c6004400e820b227e2ee45c486db087e1c8c29d853d177a129c14381ed082a10d42209053178e021c1a4803f176e07fc2ff86ed04e217243338bbb179e1814329403f840e0f3403180671772039c228800b007e074410f8131035630220f6c06300ce2ee405f801f00220e4c05880af0b5617141288175176e00fc0e8821f03da1d34394811c8417081c5c384d3194a082c89f84bd079a0f0c00f801108660e4c2e088ba8867024423b83c3179a1122105cb870016081c2698ca5097a00e41e18101023210cc5ce8415070e0384048808108a20f341e1806700ca018c00d8011003a1bb436c853b099e44fc5dc819f0e462ef4143820b1f1e07fc16586c304fa1cac17981a321222ed2105c063177a019c5dc805904162eda5cec3c308662e1c10384d3194a12f41e6913f117700441e1801f0726024403185c50e462edc1408bbd04ba11ec45d443381a2007c008843322760e4a105c1d1050e087c04d820b0e2e04cc7df47058e0a1b3a5cdd0370b112e1e005814b001605345c34b99868216245cac7e10f252e463208e60970f018c89f8bca89a7002c08c8b9e887f007c008843f09a5081e89f820692ab0b2c7c748238d32186a103c00b040e04648b246ff8ad60e42269c4bd07210eae21e8f88875308846c3439d8d32132a103c06300d22eca005c39d00161bfc10383c301a202fc24786db09a614f429d8569092a132a103c6ff040e002c1d4806900ce0194031805900222e745fa8bdf175a2fcc22e81ab09aa0d14334867b17f62fac2e683ab0f52208c7cb8b908dff081c005806900c61bfc5fa8bf3078a2fda37fc00b040e1bfc426c06900c620be5e18bc9078a2f1237fc20700161bfc1ce80cd017e07141e181291ce5208e040828701be1c9238cc2870e311bfe03186ff17491c661468be8840f0e741e1806900ce081c41783d30e3236ac64e84d31b791c664268719040e0e741e1882300d225542698c8e92ab034405f8677091e033473081c49047081c1e180691046352a426c82f07a6081c42648df897e14f2426c06922e11c6641783d3040e01a442688df0e3207443388d9091bf01a43388cb0909b20bc1e9800b00d219c48a94719905e0f4c10380690ce619c46f0871900d235a204dc25d01351c6606780cd017e01a4008801d0ce218cc31e863f0cc6213412480b11c5238b46ea871918d920be005882f11bd1c66302871891bf01a489f9178905f01a400582071bee0e7465583c309a5081e1e683c900160e741e1882f040e134c8b9482f878601a48a988231a91134e36d9142840f44e4656400b873a0f0c00f801100160e44260839300db1714163400b8786134c1ce882f12aa237c1e183a900ca002c26a91391905002e4aa83a911be11741e1806700ca2e1c89c8c83193e06ac5ca8c1f087e10d42208cb506923edc6508087050e088c07180591e1a01b43d181310756002c103872a972b0f0c89c8415006203745ca8ca100ce327c06780bf00b20aec335825119720a543a74b9581ba00c40338c9f00b2004400e8223050e082c3a78c9704a217140ff4b8780c611740328ba5172a2e9c217843b03562e8c5c3806300ce2e6402c86690cf62ea45cd90990f461eca652c3c31ce52e9e0408087170e10d45d1495591be018c1e6917491bf033405f806911be072c64748fd83a2082246fc4d3073a0f0c00f8011098220bc1c848c7918e23f44aa88df174308bc72149358e0e1b3a428c06900ca1a6434a8500905f3d0436c8ea689a7134c7c4839d00d2018c41784c1173a32941e68ca6905f0f0c269839d228a1bb436a853c89a70f0c00f8011073a12f42b2839089a313445fa83d51bed13461e783c717e50e7e35486c8873b0e7c1ce83a90ade1c741e180d1017e123c21c84d1229e01a40318ba719660f2465744d1873a1bac1e1839f01a202fc24786e922d10e7e1ce83a90ade1c74034839f174220bc26891811ad60f0c034806522960f541eb8e1d19ca130c269893489a315bc417871d0786018c428914b079e0f2c26883c7126a130c60548518ade1c74033806523060f346e08ce7057e13546cb8221112d20be06680bf032207121cec3a90ade1c74033806500c61c8c7c4839f17420e74417845d196e2fbc60b8bb117ce039c14384d510a20afc8878bdd1dea074410f820905960b3c8bb8c02996f15bc38e8cb6905f01a40318c130afe30521cec56f0e3a01a4032839d229a20bc1eb8ce51bc2134c703482f80d244fc6b5439d873e15bc38e806700ca11741e783cd1b82339c6f282bf0356135407182231b2e214403681d1105e0e740985177819e033419a4e078446225a65bc3c3229d2e860348ba1196e32cc1eb8cb0996f0f3c1e68cb6974301a4031917717410e7e034839f230a0f3c1e68e06a30b38041eb8dfea307018c5e5518180d2018c5e2517f845a390a8bec70b1db90e7e034806317ea2fe41e58bf684170a1c0e8825d0e9e026c1cf87170ea6082a753c4c11d4e13048a2517b82d20c226c8c2bf1b2145e66b083cd1ac524ee364893b1039453603480671b7e45346de5177974e0f2c5d25175a27e2e5a23cc58f0c4a16ca1d4c3a908f214942c387df0e62055a8b4c5691d4d)))) (q (q (ReplayFast.packedGroup 6 0x2a6c3178b4aa49318ec83a5135a26a1bca923c4950a5a1312922c1c10611490e2b8850f127549063f1923f8f1a0d028afc50522bd48f61ff8a96a47715c476f52398ab615644df52378ab605f291ac62d07fd48ce4ea862d131548c61918f16a45f1b042d1869aa44f1a6434b9226a45b0c5c5cd522b861a0c241508248a45311ec2c05227842617b2912ce570d91488e1a6922180aa0e4a90fcca10c0d487604a817ea4371a7486152198d7e1a6a90bc6250c52261a90ac32b060d484e2ad855913814846191918f0afa3b2e765833aa41f15642ad89baa41b158c24b920b80ae014c265502182b24082904c3231cc9481e1588e649de719243038ef3211d38c65338a831c6229fa84cd09904913a6674c86cea103189484090f29db7189476d8606a37f0d948df52058c0e3bcc8fc52038c5a1f8a869c3671ce6434c3f75201903e1f2c88d51ff842a17b284cc59d213147f63f5878ea3f7015c1ca51f98c921ab437851f786d2419a8fac1e91cb147ce18b8830a21b1b0c88651f1845a3faa8dcd1b90fdd47be2b886f0a3db16343538e589d7b0c24364831d228a20723ebc31d1d79135e3f087d70fa21abc26b51eb8ae2397a26bc4930ae2135a8f4c6c105e1479e3ca8f30a12315c48484fad81ee3eb415d506f8d4241ba60fcc1f1fd547960488182a3c7121c55c47358fa61cd40ab51e1863a0c1a8efc6a70d95477602780b4a2170d6488551db8be217f459251d38c4a474a303c5910c92181a8ecc0950859475e3f58bcca3ab4754316862b14f54756549862f1685474e314862714ed474624884aaa39f171c2fc8390a39b002c46b51cb8aae156c2ac89b6a393013c05751c786460cea8e2c2ad04f50cf63a3879506320c341838159063a05fc19e8091055a09f28e1c6270c4a2d128e0c0ef015d46fe21991bd9cae1b3a8ddc6270c4a26ea8dcc7d1096146de833903ea36b0d6c2d451b382b20e628d8c4a502e21532213c47b084d46be2318412a2bf15c48af8dbca35b0d8c25851ab8ae2435a8d4c3590825469e1a98469082546961968306a3471a943568b6aa343163c312919f9cf216ca8cec2a90cfd466e35c85eca3331afc2f65197811e391426284c7069a0484016519581aa0cd27f7cfef0b05406e2b483892035464e40087eb21e546460058920a31f0c8c81c491d801624728c6c2a1231706e41994b95972a0d028c4c51920261b3a8c3c37f08f9122624480d8a30b127c01651839e761b227f5c6251fd5460623b847ca2ef1ac419186f2a2eb1a1c36450138ada207c41387cb0fc2404a8b9c7d10fdd40de81b8842a2e31a6434a84f6a2d3079c1af85c699431a946508800a2cb40c40c15153843e17428a6c50f0a462c4a26bc4a909ae0f142c0514b805a451e250869aa28b392c78b514396362d6c7188b50a277128409e9050a2733e24226512581ce02ea891d08b17f1446e28c84b0a1fb034c0e550f59d2e1b3a385c70b0d9118362c886490c1943be2b88582a1db0c84581509983b6171a849c5710a0a0c84848cf170ede45722fac5ed0bea0ee283dc0cf005941e602b844ca0a70e0422650478ffa21143795039a016391a81bc8211db940460d780d89fc31f8c47f4edb9fea3b6a7ebc5170a322cba7eac6a51cb121860058860921f002c4874f858d3e3e127dfc1df053e093a7cbc5170a3214145914e318c9238c27cacf2b0de53e16312858f2089194e22d86529deb149c8824ef180ae3f52753c637208d3a8e1a3911a8f6702043d9442786ca109a16bc0e505ad2f363128bcc8e5318e43944e9f81ee3f3204dc503228d00ee01d809a9ce7189487a4e5b8aca43ba6b8c0351ae138b60708f949c5306d42bd4cad8ace32b264fc563193d11f62b6847c9c0f18e48764df78362050a6f0c62520f1375607190929b830c8c7634dbd8aae22826c8c56720f5361e0888fd6902f03a440b480f81ba203a6bec6352071231631788c499cf01347c24ce58c263a8a65cc29f1cb509d6307843704ea32c66558cb1016132de2098497069a132a65ac41300560d64808824c9963005c00c824901ae104a657c5cd17f532b60b4854e9957030c06282490056104a653c473194b0a8c06c4ca190421b2a64fc1691745327629584c4992f07a431688c899070a6410d47598fd21d62636c1d90431307e7fa86c89813038c5fdcfe32245246e188891a979b0da483c4bb58d861b041de4bb3861a09b47464bad86d20d9c5074ba981d23f825d3c5c5174b076c0ff4ba3892e15325cfc1bb03012e7607084550e9d2e2634d883f170f168c016493b8d4a24ea45dc34b1f1921362ee9116901b077c74f43a99afa088c1d4479782223bc23a8c6370b4a102430c474d81ee072a394c23d04f51c8e0e8820903de1d2c3a844d380a202b225ec3d1084200f422883450a2220343d0879b0a360dba220c0f3224910fe03e807b018a00641dc44338c5616c21ffc6a70b1a43f436542078c563962005c06500c6002c10383ff227e2eaa1ffc0650786034405f83cd0866123c1ff443387920f3421980cd017e01942b6843f038a332221fc065227e10e466244339f120f3403283ffa27e3322105c79707fd00fe2b484ca8017002c0a5803f170e002c26986db078614ec08c83c301a2033405f86db0a7a1254265856b0ad20714247884c83db12542b184ca8263) (ReplayFast.packedGroup 6 0x40de81b9158a5cf0c8c72652e58d4a4202971c32306614b86290852914cd4b7e28a852914d14b76290851514fd4b6e1b392009f7313f47dc84f6a5b3163c87852d7801622d2957c22d255d4b360b4855097f70f345fd52c98d5a2d92957c3fd0c154a7606180c10669498e1a583bca41304a495651eb8d4a4aba65bc369196d31f66f48c7d04ba366a80ec5f121351dc63b8826a9d7b1abc3588ace996f0d9c5884cab8ad6131a60fc3170562482236bcc1f19561b5c75e8b6d0a4e40742ab8cb716a9407680e8cb78ad6125c0b48c9f0aa211ac0948cb6a03b1b5c6558c1f1d7a2db49318b549d7b3af40b4849d25993af694e901d2592155c60f86d725ae2d340b486a51d79407696486d7183e4a7496b901d0c5247aa96bc5190a1e2d3280ed29d183e1b5c0b48e8d06120b1c18e8119203a4b5c18b850f23d7498c540501d8d3a40748f552d7862e2a2265bc56b0996067421a8cb6a5ab1afc34d8b878b422e1a7afc63d06fa3d7a969d22f00594b460f38e58a59f0ddc26552cd9d1a0c2484e92bb05ba0b02965c057072600ac0ff529da5924a7278cc6af026e370426ccf1909b14abe31281e9255d47d62c7862523e91c2e352870aa37b46f42d950c19e2e430442152bb82d236442bc8ff6983f4b2494e92bb183d4b2609482c702d23a3293ec31724f94b1e31292aea58b14ac82152c380ae3dfa95dc5570a32498e352816906123a3418e82c702321b2440f881d0f96392c25592bb1db1307e94e8cab02d20c2418e926302d20c341168309063a1a94816856702d2153c29383fd183d4a7694e8cab0dae2d5c3508b6d152a18a42ab83170fc6206442087f312ba2dac0b48309063a3c5c5b0849d0d7e427295fc63d08994ade3b4878ca567127c2d09218979b0da48dc8bcca53b4acc65592bd256e4afc65581690ace0c241868e8d2456498418e82c103c6046416e869b093a4a7295fccab257a1a7c95f52c1893e402295fc55702d20c2418e8f6ea57b18b43128a9aa56f4acc655855702d2159c184830d1d1a3fdc18e822d058e491408c8d910a9e0ff494e869f256e0c5c7c252b399564aca95dc56f092240ca959cb5d150e4ac434f816906120c3418e822d20fe1e343c592b30ffe392c2ac8feb1e2e2ce41fe8b51093a3f9a862c1e721894ae60f392aaa16742cc36752b7862e39941588a42a327464c8ea50c5a18a1b3a95ac0e705161dca959c3171cca0ac451851438d3e450a958c62d0c4a2a12957c6c9218b395c86252ad85ee0b0a7b7c3171ede41fa955c2f70581498e5ae926315094aa617a92a0a54f0c8c19c52a383d24a8a952c52d208521e643c86f4a5470ac413252a182520b0a791c1191e454a7e2b6926aa5370c5c1a0526d83660c22823d04723a949ae31e9074a3ab163c304509da13a48aa655d1d5195549462b3816920661544922914c995705a41868e8d19560b0492282f51fed47ae5a686af23d5480673c90f2a3e709a43b8c7710fe147560b491d51d1a475e17a82c0a3ab1be42b386ed0ace05a41848ff7248a06cc2a784370335474e078819ea173204c2c790b8891308142e84481890212228d0c4af22e643ca85fc56b02d242fa8a1d1d71011440e0b492609faf474c8ea4cb5958e04dc5a64b4f8d3e468236bc16924da49441848e8d05822d3c65a8b910c82171c36b837f24d63e5a718c5250a222c4a5a7c1691d1a0b1c1608309245600ac18e8fd724da494465a8b910c82171c36b837f1e8249ac2f78667077a450c367881d1c9638c478b8b4e9c631b3c414879520fe38c2816c56f22f93f5e8f9855702d249b41848e8d063a0b041638119196a2e4432092010b8e1b5c1af837f15363f5c83f9103096132d69288169205932c6062857a9957159c2a78cb5196232ac06a9256a3e749440b4902d02d20c2474682c1058e046418e929b0aae1a849368b910c82171c36b835f0a3612c43e8926b23e64a762148a8ea3e718a48f9529b82d249b49288e8d205a480616381190a32155c32085c706be480436752998a4a2c6a94bc0d5091d40b631d85f920594a5624f8e62a45b1a8428d922ca5271e3479843ad893e0eb41ae5291862e479e8f386e4a51f127c34d528d80e6306a945c7ff2513392c4ae5287824a4a160fe82c6a50749cc028819ca5030b641834ff7861a3fdc184527f8d5a2c7a93ec2b1226d42662358412a05b0c3418482a121313a4e354902d1d2549ee1b18e92a4f315bc6c8527783b6494a007c00f0f320dc2560cac10c5e189c5284ac1958218a45245275a4ea18bc3138a84a4eb2cdc3148a72a4e706640ce80eb0161426684c824924e3005c0158390a4df165c7fd49358a2e2ae2256c935095949b62ce922aa4d7364424e85790d361b0c7fb830ca4d30ac419c51438a66450c5ae526588ce100c221514d88d615ea7cbcf97229a4992933c557223549965a8850d1635494677d856b092e327c0b4855108d64942931c3171de9497e29d84c49df73bec2b592489df715ac92f84951df5498692a83090366066292fc5f90ad614ec09484cca4bb1444547430b81160234185525b817e00b292ccd5f0afe356a7e3c08b1f8d495e0e5819aa4ab06640ce80eb0395494e14b824899cb0c1c672869aa4a30e1c1a68412a49f167434d524d8a4a2e6a4aec5910c922574847524ba496189c3148a7ca497)) (q (ReplayFast.packedGroup 6 0x1166995825722b20d3c2f780890c764c8c2b380890122079c02781f508b2398c08f930f02ce12940af81990142072a997c2a90cc14a362b3928ca65b11bc1dd532ba2b20d3c31d85990b8e013c560840b0162030c2cc85670c7607d437682470cce186a994c57114b5057e0af93290331116696b800b26360ac422c53298362045a991c5c724b316749439322a43f0c44190833a9c2314f49944ac18b3218ec6be861f03b6366a12bd159069e17bc31d859b0b8e159c7c486ed0cce3714278801901623e1c07584a304ae3e5c87c8f2b1b8615bc97a83fd158249625fdc3111e29095e00c80b11f0e095a278c4070885095e25185670032079c04880b101820314075932502b24cac12b924b260613c497a83fd243e4cb45fd930b1c214cb61888780a43f2b647798ad689e3128c2bd854709e20d7212bc6a51dba38bc40f88290ade1e0c3ca92f507fa2b041988ed104ad2b06191832115822aa490f8aa6a65714f434d86c30af64ca66bb8d5d264f1bbc6bc4dc5882235f241ac83505d51c8e314921e84af1a7439183171b8a430c934862904ae0c0450547238d3a1c8c1888f150602430c3018a50a64b066415f853d1aa14a367c48442a2b34a34052808922b216740fc9323858e047c97c802ca61f159c98751598c760d3c8ac530f894a059c9879321a1321542987c56725ea153420981671cf94a361a7863b0b364562888c32f18da1b1415580d90af2429e0b1854c869f44441bd83870ad60d3c044930f214e02fc0949007251a398a987d11103f2401a984c121251b05949305111a0e20d3c88886d7251a35f2976caaf0a322ae2946c63b0b8a4c3c7b4511180a202ac1c8834f0b8a0b04163883f03120c2416e82f69e5b286c23d8a26869f17bc1a74459862e3cb436784589e5b0c5c40f88290ed21e5413586291e5a2b827a3c3211539371618b8dc526060ce43c6878b0ed21e0c725826b261218a45fd8f1515b1371618b86c9103e20a43b4879504d60ce4953862906422aa26c6c57115fd3616317826a8ca718143294459965e2c6c5968ae30aae1a846e2434f88b20944028863b069e03b433c9110869f17148038d8508b23d1c79584591b0a3d1c8c890711f3617142dd8051008a022431d82c70a7a047c0ca81891b1a3da417b834f005a079416c8d8f06422fec571928d14190d3e838834e9e8f41c42e28f471f2e0b1c0ca81891ec944661a591189e8f3b74414879520e217142dd805106be0224163853d25f2046408f81950312363417b834f005a079417082d91dc2363c2488321095a3cc4502434f869e15426c2d0710b8a16ec22c825100a218ec5f5802b07220b1c2b681891ed235f412580d301ae3d9c2a749f1864627c25f5c63b049a366c6be4bd797d62f5c6c28d7a9e7f0ac41314ef78562089a6e8c52315b5363e6ee8d8f04a6374271dc32115f1381e1788de982261a6a6e2c321214136366ec8d8d04a6373a26dc4db09c639da22cce0700a2116407680b10c7619e47304d9b8c3e196412346ff823e00b222cc5c525da116437f85c50b76381c31d90071b360de495592d700a20d7c04482c1058e14f498b8119023e063c01681e505c20b6477084911bd212b46e28a589bd3298c6e2c3211ab9366e6cd8051214e030406287d90cfe1ba47a34d9b80a23cfa689c0d507751c8e52f864914c1116e27584df0d35116637f85c50b76381c028863b0496030c058904100a2092c06180b1087615b415080d71f760a8c14180d3049a073c40685c5008a16ac16082c703123d047b382f705964c5c22d84590dde363c6dc8c031bba087c01a872288b3366c6f48c1b1c3638dc6e28e3b1a26039c11284591ded4c7e24e92f48dff16ec703863b1afa187c33386591cc21bfa98bd2e11e551bfe123802b00a21bfa5f5d31717d54c76233848e9c0f07e4703531b8016223298cc2a7042d381e70392eda00e41c294cc63b1f6d465e2ac91969c0f401c703519788f61622703ce070c764c3c7db930f00a202ac1c8802b04f6093c06980d700a202ac7a3c391069e0d2c7488f470af64bd27a3c53d058e06247b390eb028213fa795c51b253138f60b385509c730c8418886f51e560c02717cedd127645f441383210fc23d1c2ac85829b873b748be881d06420c8c7258aa923f22a9a5fdcb070c922c1222dce3d1b32379c71a8e2f1b86306471c845b0b9a087c0718bfa9c0f014405592ed0c7616646be861b1c0e41c41a6823b232e43a473e5317844a087c5ef43db88f60f6a98ac31f062240e28cbd071013e0144044919725f3002c8c888e925df0c841888ef4a32f125c2b580d9232e058c26092f90a994bb631d92ef262a4bb237fc6ff0dd94c5631d82a3049e00ac1c886671f894c463619146a5df4bbc31c86670cd61bb4988930ca62715bc81b531184e24c3e0ca82c6a61b07e4140530b95f22bbc1b18ae2a1a302ac8684f9586420c447ca830095470c845514935926a2b2a984d17726021ab456b5301a2ee4c043794e4186423902718c51b1c612fae6cf8d8517d54c1e02a883f07214c160c986eca6070c8c980c32115554bfe3bd8842a5fb043c34d4ebd8d4a3af297dc1b306654be60da8198a5ef15b47ed52f58ace152a979c56720e94bc615e8e95840a3a52977c63903f24bb6335827aa5d712942a652e986420cc28acc1f90b8d) (q (ReplayFast.packedGroup 6 0x3cac00f856704ae3b744148795095a3da636b8dc5a43e3742256cedd10521e5440e8e4b1f2e166424e90b521f2453497183231b82191c92d856f1b8a40cc25682c69c6f196499e867e9c5f08bc1324e118c7644e2107c20f177d382e03983d89c0b08b40ac83009bbf18bc2ae9206803f007c2b38257025206740cf81af227a374e2b38257025231f47e3900715fa398a63ec37b0932132a62ece4b0d021bd262bc6550c35314e34586f4803f17bc00f44d78d7e451a00fc56704ae18ec26b9139003d2b06045802c803f095c00f8ac11bbe366492584d70dae159c31d8c5325da14f4376867918ae0afc18b819d02b231749858321243e3dbc3c686850f064d1262ecc5d1ba5314e36b863b0b8e167470244d79582007c6ef8e0b0dae159c12b863b0b8a3da42dd8c53080614f41609299187e31f4776824b05ee030c069933f039615ec26b8d5c9c1718ec12b8567003e2b046ef86d70b8a16ec6c08e05849a1bb433c853d187d377e36b8a6315362a6419086ad0c92373e3798dcb909231ee3ca921e9583007c8c8856704ae18ec2cc86ed1b9631ec2e386671582023c6e24c7b9b96159c12b8dcf081631ea6e7d28707220d3456092689b97376412b8567250e360c31d86ed0b32370c6e583791b9d3766045808d0619373e1c8834d0cce35f26e5c5c70cce37126e1d2870b3218ec01682451ed2186a6ccc5570ab22ce26c0c63b24c131ee31d934298d3371c86e8d80895b1664256926898bb377c12a8c6898af373c6ec825518b9231e317847b0ab22e6a256c63b0b8e015462b401f8c76159c12b801f095a17142258d990dae4bb47b4853d118e0afc87b8e051bf6373c62e8e0b17f23e2420e860521162c3a463c2570ace18ec00f84ad0b8a112c0fa85bd03fa17bc6cc86d71f8e06740cf81af118e4be48898f270af631ea463c1f503fa1b3c40f87830dae370c2b788c718f731ec014930e98f7398c25192f4918f24749958649118d12b600f856704ae18ec2568c539f121122256c63b0bde159c00f8d990dae095c94382c7095a171c2cd925901161c8e05e80c724ad12b636b93070d2e4bd42b78e2e803f159c12b863b003e12b42e29138895b007c2f78d990ace095c31d82c705820bdc3768f890cce11341af85bb080612b42a38c52895b1b5c08c83fd0d9e20a43ca8c7b030a153424884ad243e2bdc57a872314b131ee0cd85490d360b7470844d78dde31ea00fc2570ace36646e581fd03ea473c1ac801f0b7a023c2f786d7081a135c2b785471b86066c7938e2889af14f42a684d7057e06146a844d7858616f436b86cf10521e5417b8f271c5e487c99483171e6238dc26b51cf88262bf473e4dcb811e1b5c6e5859b250e49626f3c08f252936662b3863b0dda199c6be840b0b3218ec2b386ed0cce186c0468d7d04ae36646e581f5048e033c6e2cafd1b8a398a6e5d28718ad36662cc863b0ace1bb4333861b011a1b3c414879504ae09149438d831b8a05a40168309063a496a6c1c165023e067262bc63b251a473a61fcc3f1b96315c12c8d8898a718ec22685bb267e38a40cd4c3f987e094c12e8c52987f30fc12a8d8298f7366463d825d1bcd38d619183211489385e70b8e34a68b0c8417f4e379406157450244d78d3a430c26b927488cf119c2bd4e179c6e1bbc70b53439afa19a422453418aae162278fc56f0731389e05e80c905752bf608f81670339135e36788270d4a1a7478f862915c2135c57e4e259c4a1bbc71352eb82ce4baa99fc49d21f14c8e06b9322a67b0a5c14e861aa6770a5c1235339809601ea99bc0c1252d06de0db814298b3375c62c825d1b154cd616e8308a5c74b8c8a65333856208aa995d19100160cc419188d69df3034c77c52598c7649648e753259f0e415a991c0c5057538b601e8e2ca5db076c12652c98c761664335861aa52b0d340164dd18a323742946c34d0b8d49a66be863b0b32366c930c0170056473a5c8cc93099b332c0a58bca869f0a841274257869e095c2b581290996133424a853a8cc30bc417681bd0285095e12b863b24c20d3c94380890cc22e440fc85c7058e1a542cd859d023e026c0165261831e064c0c3926097231984795863b069e095c36b85990b8e19847cb928701123b7440f8769172202c405f80c11e4e3fdc0c492aca29b148c9764f27a52a43e25c8c1f503ce18ec36b8599250e02240488b910cce186c3a8822d251a398c0b292688cc3095c943863b069e17bc0448f2720d607e42e3914d058e166c2ce8235023e063c0168e7d0a7a247400589190cc219246bc4f2784ae05a4793528da5ae4c6c79fc3171e7d3c9e12b8f27031e064c9304f278c760d3c12b86d70b32171c186830905423c9c9649191251a199c8965295a6224a52964c63b069e095c36b85990b8e0c3418482a11e4e0c7436788290f2a496c946864706614a360fa92870c76022493490730cfe1ba499252698ada1d4437f8198a4b74b5c98d9159862e49a28a6c27b061a19e40c686eca2231abc964471d854a085a22cd14d0aa1095e12b9159069e022431d932b08b2140c7cb9323009e07d412691110ace18ec376849d069e17bc2de86670cf243e438e511181124c3c92d80b08e3b0cbc63682ab0112028494691070f6a1c742b785791b86464406c471d893a159c27b871d22214cc63da909909ed) (ReplayFast.packedGroup 6 0x2efc0a78cc0984b16342e94c21829e05446404259984209641298c249843308412a8cd0a6db149c9b6540d8d8613ea853c567214d502e2b68442a813146c5ae47c38bda17fa3d7c0190775118623087ac8e7711fc3e187af0801056e0d1873b02b51c6e38d847e97330c642ad8b98a80f320c10a8c56a80b0c340dc8306a80718bc3f154018aae156c4b853ff8d5a373a9fed0c701b14fee10b82f2a7f303d40234f4786463d1a9fbc62f04d14fd618c8311133949fe357927ea7e718ac5324b95972a160a9f8c317063225fa0bbc32102ed4fbe2af856116694fb645b8629123d4fae24a9218a7d3124c28484aaa7cf19049f34eab90621d140be4e479c8e3aac721486b8ab6155c43553e78ad20e1c92c4fa7811202347d353e598f61b92920c089011a3d8a7b0c08f011a022c7b090c6a22b191473050bd811e023488a41978112022c0cb80c7017a072a5eac0c9018e4f925c7c089011a42f25c6c55b062a49025c5cb8d17aa2e2c1298b8e97ab095412c8bd4a7cb37641994be9811e02347cc4bd389820e525c6cb8d17a609745f453e3893a154a9f0c7b51f82112283ac63f20e90e762b48387073a41029efc6270ac21f8a9eec55b0aae26829edc02909463f9c9ecd3770a9548969129082a7af155c4e453d58ab6155c4e153d3a7a208e418353d1805a05c41844fdb86ee101c7ed53cf847a4f360b8830ca79702340478f9aa79308f439493c784fe03b40574dcf8642373a9e2c2c10586014c9d953c38636156c3f153c186d2420a72bce570b694efe2b79034a77b1c243fd47998f3e1e628aac0e126a6106c8aa53bb8b1a42ea900c62524014ee6355900aa76f1b0417953b58c72167c30d53b3847a09140ff44898d6a12229d8c27b0fae0c1a9d7c311063e390c19c822d23894eb604f8280a7570c4473253a983d211e29d3c2ed05e206f470390fb02854e960f382c0973f3f9c5cf854a9c5f0c4c71753a384720c327c0c0171f014e8602680b4a73f0c5c19c539da62200b214ec47305394e6e2058caca16f0ca4355930b216e3b729ccc3630aba18ac8db524583764912985c20526152ebe02d8baea72f038c9cb4da585220a341428da4a72f039c5e44baf80ba01845d74d4381ca350a26cc6af09b21bd29cac05509891f266d084930f914e4e19482bd05f9315e2cf8c56a7230434087854ca71f15ac2654c9d892a32729c6c65518ed4e2e34b82ec995f117c657538981ba01d29c3c2a3049d4e1623283be9d9b390c18f8ecca70745dc8998fa4a7031a842af87e2a6ff00941c9537d83720c147e7537b87fa152a95ac01525694de601480150c6e18d41c95377837605ca616c085010630b295ac02907251e9e22a825d25690a7e3d3826f03c908560ef829f04294d560618e6c82274d5410d811301a605020dbc111036d0f06234835307814dd61a690988b03118422a8580a69f18d49a753738dce09ea9b8c40b1fcd4dbe0858144854f0a9c10d4147837a051a983c521260d0ad607182b500e91c1e383839ea183143c86050558abe4152859c4930a1242ca378c6a70c921bc2401c8030de91cd639a84b0a38f0c648e3536d8a362a1a9b5c56908994da618e820105d94d9e3fc8844a6cb10442a55363894213f29b0c3150fc5430e34e85610632430a9afc0571bcd42e634f90b8a533142494c86cea6bb01941848111005930261438c088fab1ac43ea8ec6a6b72db43158b4aa6b3090c11a86d6a6af039c23f472180b61c829aacee10431220e046808904f2220a9a9c45706920e929a8c24b048e078c30c4f7b83563dea9a7c5990c352e8e2b18ba29c13038c03a4ccd8b3e400a64ac0651c1232540a58ccca69b1abc3ea8f16a6971e0c9a4c78d243d4d1e2ac87e2a68737d42e68deca207159c881532b8c2a104a994cd950dad0426084810109554c2e15e82d29cf339e421953098aae14647f753078abe42b297cc0e3067d4bde1f684caa5d70af418f82d2a5c718943f487ff119243cc0f3822d04f54b360328069093a414294cc81f252b1f2c6d0528f8d82449a801c63920054a3631f866f050148de18c923695fb159c57e4c578c66315a943c0ab25ed47562b392cca1e718948ea4f5f8ad23d7a841c62521e5410632090408077037c01d4e5b8c6e396a6fbc56725d51ee62b187b8888f042c6fb42338056420a0d2c1a50465111622386eb0889480e34f9202a4f716043b786f480f30154748812c808f011c03c52698aba49ea1c8c055072149860f385b8a017402c365429d853a423292dc61b197217b2391c08b01121c8a92cc089011e112a92bc08b011e15428e7c13d229b13f499684faa28f04f4178513d85ba1a6a329c3490ca544460508448926b159c49a507b819241ea708c5671c2143f635291108bd717ac34d4935a5ea15447ef81bb01b1095e8a68934803f007c12b863b03f20a0433c912ca1bb0c8c77a508b8ad64c240164fc78cea11227b4c0c321f9384685a930f0059374e6d3822117e136062ce8d809b8b00b40b2830886bb127c1ae4dc3807a2e72560c6c3251d244613f8281056e093a487c30903663fda256c19f0336047c560401f803e140c2b384ad0252410c6e991910016143c48844ad803e3cac256801f0ace095c76e88290f2a3da44878edd10521e5470883791b8a360c6ec8dc2921f146448744ad803e))))) (q (q (q (ReplayFast.packedGroup 6 0x50d61e98ea2917739d445d8448994b186430f8471194945d6a1a8e749d9f014c7674e2b80ca02340ed810b00a600b415081bd1ffa1d54a2f81429c4701441a684350725387e0dc902e9c3b0a8c30a8ffc9bff1a5c1784c139826388c1e783cb078e302a609cdff1c3a0f541e88c129c3b38741eb8c069bff38ac70f47018e0237fa87ac695291543c6152821a9e070d2c78147df8a4e43d476f466f8a4619bc3ee87df0fd220848ba90f09e4b3c9476e54d7823248da821c52d20854ca62b39328a4f715c493d54d58c7e3f12a69c11b192553463bd82d28edf15c4a3045958ede3b7a007c58d0b2a003a985c6b52615533e1f4884ca99b15c41948e5e873f3c6c1cf54cb803e17faa64c51b22b9531e10981e4a98b1a3c16946b7857a1ada899c6af06423cbc89986f4a3ef15748fb546b8d4251aa7f0c69d1fc1530e2af811b216551866e09133238d4e6628e93989c57518471554c1892e52fe9068f7e91431fa43e585b30dbe2282a5ec8350281438e2c890e2a97724d420780d9214f15e48534e53863602542b08e5304d552ce2b3816924e552c634f86a1162948662cf85a3049d3d3e31793c29e2717e400f4dbb88162e7c252812d00aa013472d4ccf810a3c4a5e9c05517a509666678259184533762cb921899b313f40858fb899af09140f24bb1a3ae2ec2669c2ef05e20a947704bb1a966291c16090f713c6299c36d85f114da081466b8a6926de142c09b8cd3176233641128c8319b9335e2fb8a6b0be229b42c68a470d6a52cc4f1820505821b6c36990f714ce52c4a5e8017004e00aca4e839519ae085410d81e101a6035c152814107760c1c34d84ff14aa38d4248856f057a200a66bd29f14ca0da45f18dbb029e335c7a794baa97b17c416086db0da622dc45a8219297a047c092802d230a3f0c7dc54bda9660b0452389e30be229b410286db14ce071ca5dc51b1a6552e62aa926aa96f0854183830d054a06e419a54b3a966188c094897f29624fc4a5b85030a5a29a42ad91aaa96f52cc160812b0c7618f43dc94b587261b4c41f54b38df23012a58c69f14d61a742fb8a70a087125482184c500aa0e4c0148351069613dc27e81bf21f60502a57cebf05a552b62ad8982a85f18d4a1754ab8652298aa54c49d206912263fb848888ff114423f50918a0a4242a53c58b0d0e433430d54a5a8861a649b854a380ba016c0aa54a18d9e514e63d8828a87f1414a2952db86423c5a914cf6b1f3119be2ac92288ccb19bc33250eb892e102c5cf84caa14b189496d507d8b32510c320942f1cb6076c0278271287d0a9e2ef82a699b75034875813d20f925f618b831112f91efe35087be975b2eb48528a20999f024412c8ccf04ba336aa4fcfc30771527600b8027025942968528bad06c62852a4dc125023e2e1aa4cc0551f3d2eb65d690a4a92f03ac05951579f2611448ab5495833601340cc53bd80a6013c0ce51a186d246828c2c10f23094cbe98593bd09111e16304878505f93d667ac932f060d4b4e80492d2a9271be477154918c7e3012a47d01903f251728e0c04d2381523607580af809a02baa45cfc30779522631b8c1c9a4f00ac123824d05461d4268cc5a72885345e68b8d19177a08846934d19844a087c5dc4d179a322edc1118d16a90f009c00a81fea90b012403d47718ee216caa41c3152159520631c823d04fd51fe2b4926aa8fb0b0c36e81190a0612c285cc62521714ee618f93b8a8f719546664fa18cb23e82a3cc369086551de1c4803ea8eb07dca39c125058d51c6160904f03ee04f4016546f86761e542b086e4a0571a242af902aa8db1b3c0a98733104d51ae2af811b205551a629385110a362d42a33c69705dd519698c861aa8c7034c10b4c199832306c3778c02a8c3388c1e98c14a8bf1694560516596e64592a19c0672865489624b86a52002132c281835f2449517632185c6a8b7191c9a7545986464562a2bc69724c304a49c782c706be4982a2ac1590ade2e8a92fc56b24bd514e24983690aba12a2a28c3172405513e00a811f24e5513631c823d0c3d512e16e8334a89300b4a23c5a7048a510aa22c12b241a0b1aa21c40b1f6951060fb812b058d50fe05680c301de3a7412453d78ab64f5a373c6e90dce110c225943d81de02b2868c64521a150ee34a82ec861f0bac176830f0d8606da3d6c453035a1eb28d7c6e9033d41ce2189073003246baa1cc405286f18dc63b543589ba20b2104c2cf041150ce0ec90289efb0d2c1dc4753806e0f4c3b345dd8bba4222390c05b1e1a1c847be8753000604dc104512f852e44ba7c9c3cd0ecd3b8677082168097012c7c94f7388a20f147b9543187ce1ed47e083570ce21862a17c5990b8d50661a59418a85b18e4140542b8bb63fea9c3c615270d50a625281168bd7104c2b2854c8bcf179c2f554278c261a6a7c6c3e71f19489e913922e9c13088c704542581ea01f2a11c3c51f453b361888ecca843427c12744018bca085a09cc0e508a61c82004c44f068e1002003c007001204e2814c83f2051507e0d9874ca83b15ac82c476781ca01d2148c2910ecd506e073829504460f34657541987c22132711d419181a0f347115419878a0f2460b4f2b8a4e3caaa0bc2c10586014c096541586422812a09c32306422a92553c32306422a9aa08c4e709ba1a6aa07cd5119a3) (ReplayFast.packedGroup 6 0x1c3c37d8727020a0472106c62d1edd039698d83ff0016033405f806900c6006c00881c3073e133c297852b025a2154072893f02362e5c64785fb07e60fb44a78c91191a0d841b6915681cb4c6c1ff839f10aa156c18c852b1136140c00580590d3a039410686a723061b2440f882710521cfc3f087951fe63b7c2c4833b08a6039c14481ad0ee63d3c05d420d823624e2072d31b07fe0e7c42a855b0632006c008852b025a133c06680bf0386140c005806900ce01940318c81172e32146478885203e3b7c2c4845d01ca20ac60486fd1fc6460c355820c90570c6435386c9220a207c415873f246d221698d83ff073e14ac44a439f90aa006c008839f025a033405f81c307fe0344032853705ea221444a811b19010e7e1ff931b0a62140c44b88a510aa156c2b8839e87ff0ffc44f889b8be64c6a1ffc3ff111b2234452489180ca018c0a6cc21175605345cb488d8bfa4c6a2fdc5fb11490ffe1ff931b0bf2226a1ffd1df104e1f841ff806900c64c6c1fd8477090e224429385590b110ffe2c691df103e1fa43e5835f0b6a0ffc21981e70dbe4c6c448837d058e225408c911a90db089410f8be090a7143c1cf484b86223f82396c0ab0e571914140472186464242383c5090e0e157ca9742cf8c56163473c41098a6e3542068c0cf019a019c032806301a244fca078d292256140c3908109059e24a446d42cf80ce0194175928f063a246449c4109a27e018c03281090e42006c06880110e5a04b4a0785030e16019c032831d05d6537c191917b11a504260328063227e503c08480d1111a14da084c56f021201a403380651bfe4142084c063227e0194a078bbf0aae140c390872d0232407c2c480e5198206ac267912b08ba019c69480cf019a0cd46a38293059e212c367872b103e1f2c0844721a27e1cb408c806500c6503c281912b00ce34a406888b50786223406780cd127e14dc2ab8cc1177e21b42b7845d0356214439090f911c60cd41678d468e43214c0338065092237fc25588e30fa60b3c3ca833f25f20a1c111872090db0194031940f1aa6532427187db224e392c6e088e290b7392c6e040d1819a02fc0e588b5111a0344066806500c6503c396912b0a5604a4660885b128a13542bd8d5290b701946608063281e140c89580671a52034446b885b05d6449c18e86a30d923f2c4148d530f2a135419d831910d9216ea9286c9104e1f8446e885b09aa3b7a46bc137059e21b418c9038916b2234033806500c6002c8c8913f22924a8443083191a52330466888b511ae0b3c81c514980ca018c29e940e9233173472648b58016019c03282eb063a44143708317116a4a3c16081f91232079c8f6891492530cd41918d46911b452406780cd0bfa0cd48e685f10646002c0338919125222328e6c5fd239954c69d983068b27522434c9034801f164c007552f8a123682a96c06700ca4edc17b552b844a2f9aa94d5192a4f091418655258d521aac46e55238ae23fbaa90c48309164ff2a8fce150b9a36e2a8ec41b101d40460459010a6ab127473a4f73a6aa52123ccc421007a0f141a28f730f320dc29aac1d90be64d529cec69f0d422d5a785ce450995117e1a2845e95832b049ce445f80c2117c785551b8d36546625284a300590d661ac9008a9db1a64a76551786460c64777535580924d5410b446da89a11b4801551583aa0a34118532b8c72169c11d861a9ec708f47b14f218d3a3c82653c46d26551c56a1187151fa1038e0468ca680030a1c07180010569544e5868b3506ce2d02a88c3cd1811459e06e8cae9cdf459c737550f8ac215744d5550d961615844d7550b892e1294096512588aa44929a9cff7065d3d361b984f09e1b02141428f0c989f02140408c4e88af115c7a69352aa1308f49a75031a46e156c8184771862e18b415881e90ee146e62ae8369237251e2755c3191d55541e29385251645134e22484d308855416a828b450c5e2a52a82c62d0c5629f295ed2bd152a18a45b65503a93e17b2a80c31d1ddd53fe11d85a703c952bea57833a9f670c7c7d992f0a4031a7c9004781863e1e02996c34b265953f601685a721f54dfe009937ea9f70c8477a444f81c2113a8cec33305364672a7cc2370c3953de09e8116a2cf4cb48b354f58cbe31da7aac0570b8a3d52765c3231d95202e190880a9e031b0c780904e889f106c227874ea9e717647dd54f18ab63bbaa77c7e11dbd53b608b8b8698a70c846299344a9d7156c4cf54e98ab6269aa73d3810fba11ec28b8588a9cb0c849ee54e39c96423a2cac5951b8153860ac8f14a9bf0c8438554dd89ca3f741cc503b82b240ea9ecd3d90aa1536e1948ec69d6315a475851f78c5647da871c6ad21c508261498208a3df1abc8f74fdb8ac63f6a9edc40727b538be3148e2ea6af06d40e5530f88aa4d5a8b0c027261d3fc62ad8ff088af115c8b0542388a2508aa6cc6451d6d3b261388ec8a59f15a49674d4381c6350a9c4c03127114136295904ca01f158c807548d831e52321fac3f527f14e36319938c985b02046164233804a08ca349c6a10d25069603081a4926b127449a4d9b8c66366aa2fc63f1221411e3129046a28718ac8a1521d862e48722fac6b90be94c3e00a930e979b15745e6534586224d12278c56509e138de3198e36a32718948c952658aca4992213c559084d)) (q (ReplayFast.packedGroup 6 0x234e18c8340916b06dc17748a5863251ba44fc3612005226e1b489a8912f39d42f648958c5a4fca448c62b0c4a2c3a446c1e708f1051e16d8146910b3f3c2a748778c7a3ada438d1f7204521861af91810b112156290879e90a30814a57484f9192285a415cdd115c51ea69c685fe8f4b167c92d47a18c8a02ac13f479fa3ee40fa3b3c5992912199c0f743ff87120ffa3a9c00326e205bc20585650c663a7424595211f42090c30e474980064dc40b89035081618cc18292290c3a39c42458737813a437a05ac0b51c06013ca174727809a013c163470d88e63d9a37fd445092e05a4094906b26e252ca37ec6bf0a75161e2b3800302d2161c81981252a511bee2b2840b28864df42a7469382320b1a2fdcb1b196e2ca22e5c0032a324d940164587858e05a49cd93bd207a49ca1ffc00307264dc40b89448873f1a6c1b0c0031ed50b5ea3a811c84b3027c7b142098a22541a0f7c6371d6d0746319867e82ab3b542c4411d800641a481982392a31040616c821481a3000c09286fe819f000c055872d056e0ae42b68941033a4044241840321a103360858142817f37a40a1409b97c617346034069852a459a033c34506dd0196094941c80671a942b08f20803b0afc5c8401b879235a2008c4930d25002e2858da08007034401986db0022000c2f991908007034401986db00060044a96831d0a06002c36788290f2a456488283190622006c00e886111d217bca3d89150a7a2474094856b244900762f98010803700442f992d68023007403480d1000600cc36d82f70a06019c0328011129e256c2c686ad00360bcc361894501360c844838307045a08f44b0864921e620043fe87eb0e621fdc42284790ba2173c8fc822109aa055204dc0d100661b6c00882f700ce019400d82f30d8625144ad8069129e007404d8907243e45143c5409b8d5a034401986db060e08b411e896100c71924823401b8022034401986db12b601a44a7858d0006033c06680bf00ce018c18e833300361f9c3c5833f06760ab437085b303ce026a00dc0d100661b6c4ad86ad003a392c37a908f0ade191c32489612006214478b89448023034401985030d9e20a43ca801d0c7e1b6c17b806700ca040415686791f6e0cfc18e82f30d8600447e28536802300cc00d8011023a0b1c25f812c8203000c0198503019a02fc03380630202070c68b81e703a2441408ec0d100661b6c17b806700ca0c7417986c3057e14dc06880330db601a408e85fe83a301a4370831910ee47b4438411d80660fb4082c56320b10406019800301a21b6c03485ff07da033405f806700c6072c68b82bf283a034401986db00ce140c36788290f2a209c3f082f700ca14dc36182f3063a3b442c1856f25990396374867e803b000c03480cf019a02fc03380630022007415d81ff0137072c68b406981a2000c01986db0a06002c2fc89210d9e20a43ca80691e624b5a034c0d100661b6c2fc863b0006019c03181f920ca44fc68b88df1f6d01663ca91588067016400180cd017e01a403380630396026c293851b112200cc68b86730cf617f41fd893f09863eda04dc0cd017e072c001806500c6026a02cc003019a02fc03280630396016404dcbcb1722454401982211a45016604d8527229e1aec8c84041971630fc0a7825880670afc06840059dfe1c347044003a6360ffc1f980cd017e072c019888d0d8e03941ff8003073e0014034806322c62f12002c88d00060ffc07286c7073e225c01980cd0a6e15ac92a80bf03964c6c26a8c950a8a4bda001c041019a02fc0e5931b07fe018c00183ed1785000e06680bf039600cc07281750016052c00187490e961e7c39b870f271200146488c3b031233b40d18fb0800b133c068800b00d21d9c002803500b2323c15f8d1e80b311441d240038066052c2678041019a02fc0e5810501a2002c02c8101001a000c0e8915719220afc6904101819a02fc0e5804107fe4c6c019814b01a2040408e82bf07da323208ed31b07fe0fb468e4101820a033405f81cb00820ffc98d852b00b2133c446889b006a35c40f7862d246a0b5c49c85572459016698d83ff00d20fb46b04041819a02fc0e58105006622341ff850301a201a403186cf10521e540208bc51ad2052c3a98c8f0e1a1c3c77f874b057e347c0e88d71041241fa020c3ff0a062234068806306be1b3c41387e10e66033405f81cb00661b1c072817500b22f240ab8119020201041b094230f421e94741811d299225547bd411d8e4e04721b0c4cf283a14da02cc35f111a1b1c07283ff00b214dc1cf941c80b300dc1a283ff0a06223498d80630d9e20a43ca88270fc2033405f81cb020a00cc0058059099e14ac8ab85870b1206ac22e86e30aae3e8c19d8341109e1ea414993970e490416019888d0d8e03941ff800b019a02fc034806700c6072c6968bb9029632140828d3106c234ac01b834522ae133c1cfc1290a6d0d8698d83ed07fd041698d83f307fd00ce03380650066033405f81cb197900ce44d889f019a02fc03480650066072c663403387fe033405f888d0a061a9c36488270e6605540a980330b9604140e5888d0d8e4c6c1ff800b00ca0fcc1f68cc9198a0d148ab84cf0a6d04160198119111a0ffc28186c9103a1a7407281752636002c06680bf00ca129c0e583f307da33249c787670922) (q (ReplayFast.packedGroup 6 0x127461055518ab6271a48ecdd91239553e2ab8ac6aa9b156c4bd554b86220c644d151d1a3a21a6aaa4c5830ade0b5a983c6d72891408e34e9023260d47362b791ccaa8f08b488f552f8ad654baaa2c1f501d9550e2ab8559143954b61be8dd0929309dc4a451e58d92460c40f82ad0e7e479414053ef8aae156c4e25235aa5a4fbc91a55418ab6265aa9fc9c327d2272aa9ec52b209554ee14382b4907706e441d5539860e501419a416186120c1c0b0935901b154de0b792450a9d05ae1838309046a05ac06c5535a48a3fdaa99c3170622297a919c4fb07be14028c2d233230954be09492c4a30b46144e1552da7de2712a94c319062e259aa92c319062e2622a90c1712455546e4b7862712ed54662ac85571575541e014849f1f71540606882c6a9fb034416154ed838206f427f4a45862e0c4452249938ab6264aa6fc5570ab62652908c6e324214f462ac855b12dd48ce2af855d13752b4e5698a4d0c4a2942569c6290c5a2b4a90bd2172465264e2ac8992a5634ac4540862916a94e5e9e8855f272d52ee512856112ed52ce3f9895c92eb25d42b08a22a937274c2b08b40a5f318bc3138a9698fb4be413d449b8ad604a463e9007098e126c46e548fa2a24002a41d48314ca189c53754838c5218bc58754778ac646c2a38d2ef154951be2ac8ae8a8d727c4379546599b605b47f3544986220c5c52e4df3865e504c6f9531b8b7e4c6a14cd0ab053150a697e812ca83b028c22453fd809e014c0cf53f38942473a9e9c8db09894dee66d854a8c0f181c2b7937aa7a328742b08970a72f15744b75395893a4752986c64326194136826812325ad4b562cd92d4a71f042c1794299842e0a6413d513f8a3244fa9b2c597071a4522595cb2b0c5229b29afc59926214d468559464a69b1f2c3f184b124e9473e36191cea68f262431789bca63712d434d41c9a66e072297cd1c904f94bde4bf8f3112d94b5e46e859b12414b562ce901ea5a749942bd52cd8b3639ba947c48b0906036292dc3170632261a91ac55d137948b62ab855916691ce63158625168d057675293108207149c36488290f2a209c3f0881f0e7e156c18c8edf0b12460c19d845301ce06b4144877301761c7c3178095243a1ce4a41818302060572914d2ef15f548960ac94d6a00b40148bd51f78c564d1a8e6c159212946ce11e91e0a32300ac00c81fea30b15845995181a8ce3b828b3cba308d64542853c49d214d458e9a8861ca2a3125c2b1914fa7b204342a84cb1818232c28a5c4970d35452646d8ffa891b0c649ef4485890a123406c5145a52a210289fc50f1451449e00b81f7058e0134a2f432b8656449a895c16f065a0c22893c32d01b1446e02b908d80aa0b1a845ce8d01d908ce00c8232a0ff06dc18450598a2a14a456e501f8256407a815c57b03761542448d02b11222c9a04ec56521be152c04e8cda916b22d4184497d863225f281fd1130825408e18c9022a05f1a642f48500a05722443138b0aa0534e542635023823640aa729c62f1ca5407e091802ca0330ac47975011892651aa801c309036e0bca7f4c16728513f8e2ac855716651eb614487ac9f9f336c5f14fc582160bc27dbce070cc1214e2b888529f630c649c04fa3893e30827d0c10d02593dee18e94a69ed7155c2ad89aa9ea71044a264f4f862e3f827a5d475207a059444f4f27892e4aec9284f1582d245ec16b8f0983823fda33ec3b515c62ae4594867d136a0c4434f832929e251843c0862b0c4a15c40ac8b11165e2c8c24e93708cfb0ed45718b29157219f49048b1a8cfb1a7c49185571e1218ac312862d16222cbc538856d18ea02ac2058afd21a219b433e932b0ea21cb4785c1f700593c2618883290d62533440c8e5f16463c442b7856723663c521dac3b51e8e4fd477a482b8c563f8227cc31324050ed690483b51e5652821dacf4710561c2c860856f15ba159c24e8399263e14f46c384ff09f20ed43da4eff815615b40cd4ed5826e4d32768cecb28aa1e02767c31115b5197e32e865f01b1225e44b8c769d6f427c1264eab8d3e42ea741cfc3105939e631692909ce3156c7904e6380ae236a722c56f10a538fe18e8ef49c3f1f9c3f990f29c2312546104e0991b6131a701c527165137fe08b94770059379e2ad85591351374626582c7093612640fb81f10059175e2ef85d7274d1ade18f91210d6d3716188831714a935c605f82f29ac31a64a814d3184ba278a076d49d058d02ce07680b28ebf07a464b82b10fe21d7c71f4003800654a2690c0031e15038e00180e299db000ca8d4cdb80065462668c00329d92b060018ac09993000ca7e4cc580063b3a652c003194932f600194ba996f000c70f4c95800648a2646c003291d320600194709877000c8c24b8780062e1a610c00325a93026001949a980f000c66d4be380064b4a5dcc0031f412eae0018f089717000c8144b8980064d7a4b0c00327a5256e00193d092ab000c80c494f80064ff24a2c00322950a76001829c9283000c708493f8006371249ac003126924e6001908a9253000c6f344ad800612b2490c0031e4d12060018480923b000c5c44233800608ca48cc00321192456001902e920f000c7a548e980063fa2471c0031ce1237e0018f5291bb000c73140d980060362016c0030059236e0018e4491af3aac0ac95010611) (ReplayFast.packedGroup 6 0x37ea837d15b078a2fca74bc3d31a91380634f90a4839b0b041618053039910a65908429163137d65fc83c91c0137be35088130fda0d9c2d8868d20dd37364aa90fa8c0b37346f786050bbe37d2528c49714a20d342a842978e5a1e8414b94209c93148c8cb8e971c914cbe0f385b4a6430f04221526994f62a14546926914dd4c562ab9550a44b155cab448718d96208499744af8fd21f2c2d8868d095d14262848870a027124c80951eb811a022413f50c58b1e4204aae8478a07705647fb4fd99f4e241c9d680d8808b01147ec82809e2b15645724f099dbe40ec91b4df387820fea68dc1f1058d32d61c38104954b19ec8e0828094c313c446e4a51892e4c845d14999a38e26ca019c319006523860fc838319191e7e36392aa868707e4955415b8a4e0d0c0ad89fd0d9e20a43ca879f14a20ac48ac88d3063a2664190917b15511e7e1a1815b0f3e4bbc554479f8686056c36788270e661b1c17b879f13324c1c18e82c1196a0b0c18481f7154a3e823cfc34302b6238478a415b8d561b24414879506861e7c68d955f1be60c7c784815b1e622982784cf090f3e346c1a186ab0d9220a43ca8f3127b6262a784c79f1a360d0c35586c910521e54aaf8df3063a207c39f86c705ee25dc1618ee9a44a0c226f9d307067225dc158898a9a371e7c68d83432ab6463a0adc15b1415346e3cf86ab06861b1c17b8dd905820b0c0fc81f71a3604b40868309063a4c1caab85651e11346e35586c90f3e1b1c17b82c1058632d44138733154b0464128863f038e055c6a88df31a511e7e1a1879f154a4372569d2ef14c12a9636b95628f3f1b1c17b9129231e0d0c35586c9104e1f8440f83112ae21e7c457cdd91e290de6320837909e10d0e36788290f2a0d0c5528ee91a363cc41a18aa51dd21b1c17b8ad31a361b3c4138733103e4f9c34e897b220a4f7c52488af262a38d2457c8af0ad20e1c1ce81fd03ea348408c81570bf201cc5234d1ba7ce277c314956a95a71b3c414879515a6346c86282b123d6234c4cb50c5a7ce553490d4ee9954a0d0c36382f71dd21b1c8628f1315a543163638f132542431418b91eb2a9e486a862d54914993ba64ef83170c52486c950855713ed2a9636382f722522a9268dd54913f12a9631f86cf10521e5455283430d8e0bdc0e38d511dd2263c1a08d1b0c4a51c268dd21b2ad655048628d1aaad755ac4b44aa58d8e3c4c5525187803e121c8c34aa586861b1c17b92a1154a1b843128ef5063a45eca094aa58d9e209c3f095492a9e2b1c90d94c9062215bc05c8aa4aa93163c9d291bcaa8b07e41ce52f78b2e4faa8f0c1f5255543ae4b590c314050d0e9ed91e1038e43ac36382f7068644a435586c910521e5497b954500e635445df8e890581551635586c910521e547d28966aa7708148715315aa8a0b04161922b03fa3e8268dcd1b055a087c13d82151a5147861a186c7003e43ae2fc8342a0730c4418b89e0868755b41a190eb24b61aac36488290f2a40e498a834114ba0ac45035039a4b61b1c17b82c10586014c81c8ba523c14c1e18c9104a1d755b41a186ab0d8e1b24414879505ee071c6a88ee92a96504c19d4ee98c7e094416082c303ee3a245df8cb51a5237cc29b853d025a133c1f683e907e604346a48d4b1a9e2ecc01b834521d6088c69f4df3897e13043768f891a9219e46a780371a7e0f4c111953a996b3ba410a8306868755b41a186ab0d9220a43ca86d7260e4ee452e8f31140d0d0eab686c72ae24aac17b82c30d8e32d4aa48567023e133c0fb81f10c7e0bdc3918df3065e504ca7e853d06863e8c1f683e907f20fcc3768c6d1bd637b45f88df10cf2369c01b90eb2ae7088c6eb55498d8e0bdc29b8df2996b1b1c17b92ab28ea0b0c0f8811f196a15b495dcf8919bf11f449490d0996b1b1c17b86ab0d92209c3f092bb0586047c3638537028a337c65a9548aae31b1c904556fa74a11e2ab6c6c70d564ae4963556b8ab6486a1edc07307b555a62ac8b36aaaf555c4ea479f8f3e2c02ab3c311062e295aaaec1e706be4aba4c1c319062e260a4c7c3190622263a9f3c319062e25ea820c62927850e7682093e725aa0e729edc319231d3236874944119194b361de8355098905ae010816aa05f165c9664f4b9bb23d2a35bc695205d161e18886b6876b1b1c1da411da196047216bd0cb0b0d02e686582d6800f02e4003449ba192126a82ec56720b94f262b293daa6af03e49ab5161805245829cec69d27394b3e24c92cea313155c8c450138aae404a997c69f1011468635a932e867b156c19e50438d76410a6ddc5651b75455e31591a082b70c449dc4107820e056a892c28b224932f624e8cbca1d70f348ab40b78aca43aa003c0b7000d256e185895a995f18e49e44b9f8aca2e7a14ac295195d4d76185935ca28715748a1521d8ab64872646d017191925861858960a55f1e849579286a5c30c5c9704861862e0c4452c479f86221b8c370955d0f3e419c4308aecaa933764aa455659b42296aab1c31706222982ab0c31706322602aafc3170632262aaaec31115ed358634b8d60aab70c6418889a4aab30c64188899eaaaf26fc43889c69e1304b4014810d27223c244b05167a2a2104c06a818122cd555602a839687231a6c41f84bb0721554ea09862d1c6932d665a855d157e04dc59d50b5a16a)))) (q (q (ReplayFast.packedGroup 6 0x14dc15d883904a558de2cc8d97285d58d631c8361011a4f1aa61d3cb11ba50ba92ec023004a16a269dc52724b9094ea3481c70eea279c6918d3b04a635124f4c0771d1609f24f3c9e712ce27a4a6189ee8bcf179c98c5633942225b450994c3143558c63da91170c392fb64bc8a27012a27ba5f2c3a917ca087c5f6562f863253c2b16ccbf058d225e2cf8896a56f0c5c13292b722b158ae13784449c3f387c23c562984860362b13c98322093f2673b8fc8a4e74ef4939544f8ace059ca27562583e207dc6765623a19204a46e8838506ea588668d802ca63715642ab8a729293013c4a44fd98c7e3f6224dd00709364c6c77d535b86221e028e1d1c326b5587e28d8b38ac3b0c4418c896a887b18fc06182b7054231f413e843d0cfd574675a87b92ba24002b0dc1e9233d41062cb914a94172784505904112d5586663682c0ac2f08b472356158d321862167c369059d37ee16081f11bf52f365e68b48a27f44fc51c8505146136068428d81048d368ea438da2ac27156c4ee561196ba157c4ee560f8ab62632b06d10b0895582e2ad89d6ab63276c2b08b48a29f453c209909901aa06042a645fbab6217ea7a1c69f1e85571eae38b6cac130c440aa5607950e2ce404a89c89bc316dc6f0858d16dd581611d93c6ac07146c5ab5601a4ee01e41de8c12abff2a6c9008a94abfb041480083ed0a7557ee18c8311134d57e6874812b2bd157de0168c3b021613eaafac2c7207a0624a404cbf995e0134a404bbd990e2ef40a58cbe9f2700d47c955f386f6407aa0dcd731ad634cc6a2941b179557c6026812caaa3554418455ef9772186aaf6c36306ce26ea693c3611a4e00b2af5c02d082232529e9c123025600b441f93d2a2a3454480f55e99d6a3752af3c687233d17462c685d0a87b50f42214df39be6110aaf2cbfb2bca390a645c3f307da3a7249dc2bd063e322a2c0c5810ae624ea888c62b0dc932f62b6840b222232f2af2c22d02b25292af1c9dd2b7e40c2701c5291c05578604a8b72abbf046c4dd55dd8d3e4eea6eac36122950a565e58d451af234cc6b58d651baa0f2414a40e581ca110a8bccab92a2e26d2417d3f11bce42b200dc82f22f20f4c00d55db8c7a121c9b5c37d26d54eae2ae93aaa93f16640f2949ea2ff487c6e7878d0c8e1e0c8bf934eabb315bc3238592aa6b05a4a9a82d69b0f361c7fb81bd061114fe922853f1fed575e1888b06abab3ff4a9c4cc39782053c66155d390163ed45518707260557461ba901eab9f1304ae555cd8f6a3de430c55bf863227728b1cd651ae60f4c5e54c6f862e56fa5c9cc6f17252eae5d5861c9b371ed48b1802b1b3505b60b68116913726ac44d89aeab9749dca3853d382564f4aad1d5cd2b96568aae6ce0d17fa0f3c70755cb87aa0f1c5ff55c986460c8454f55c7960608bc54a50cba196336c2a655a7977e569c6a455c582d2159cae1c4a3082215428cac0d7232957069168649244956fe1888a62ab7b2d743248b5aab771694693cd272b39366e2d28d9aab73185412654d18d621bcca688842ab6f16342da55b5862e0c644c655b3ab6a18ac3168a72912b2254585862f14d54f1e9e3827aab6356c4ad98b56ab6b2a043178b329f6b0c841918aa09b1318dc7da8d890c3156ce1b18367168956c61b28367167156be468822f121556b65f48bb91afd56ae2b88b64ab53386460183cd1c29569e1e48d4a8dfb1ae437e519f8d3e467a8b1c3bb222e1ed406b91629d2f3a5c5df4d9b8c66366c30c55a58052158c20893d8ab47300c1e48e14a2a310448a855a18ae22d9aacfd3c90aca431c016462188e211a4310559d88123ed2acdc46b0c39116622c854cab33146c5ad5597881e3f7aacac4fb07d21402a10d0f7058d09e613c82810c725082ac9cfc309f9564626f82f0a9fb0b040f894fc8ce719cc8964dfd9bfa55fa63cc5c50bfd31be6378c7898231254608558f8ace3e22729c69f1ca556360f48a70ab170c6c6c2c0951b09562669182211a65561e2ec9410ab0b43a4ac1c12b1c2156062cc8635194955fe2cf84d69f473cac29e8b9089af135c7d1802caafb1ed488b8d7caaf7278cabcd5570c5e283a9f5c59f27d555de01483949cc7131437585c69bcb18ec2e34de3aaea0e3c9bf8f810252401c73184c697df2fbc6f283cd1bc555d62b5856d071d55b6094838e90234cdc4084eb19d620e4aab5c2bf020955a67c685ec8f4b19543d2555d8c7616742e35557941e278c50d896d0ac20c6c7f04e5383d2394a24cc499203e0b1aaa8c1b705d531be1eb83cd18dd553e3198655112d553673a90891af90a9e10a82a7269d1f0e33187c2982f305c5ef554980ae0e4aaa0c5cd1619144e2948512aa5715a42254df59b62053c66a4c1b8b9a306a268c4d11be9527ea1789291f3541fe62b934f0bfd368e5d28d7e982f36ac1e68dae8f33303460b8c150f322e4a0a3c14720fd362615182469aff186c30e808f06c11dd66bf877517ba088c6c44d7f9b4654ac6bf4d9780aa50a26c9cbdd1b2e0f346c9547180aa0e529edc27106194eb621c838e9d2f3a5c6a752778052006409651d1858e48ac02a8fa0a2b704648e845e18bc2527a837c26d24ed37e67e18e7d293d2fde1df8c128593015402b82c88a27144c51c47018e0241bc6fc8bf6a14b43dca4282c89bf7407c1614df59bea) (ReplayFast.packedGroup 6 0x1574a735031863240c2820c6af2999027605e809ca023142c8085023818e51922e5c8cd0b95405e22895108003088c0004f518d5e49ea799c55d22ad3b9e2d883652bda26da749ca03197e0412712d2450af5385e08f82c687b70d8c1ed4e0b8be6274a702d5e71e41000ea39816900060e7a6e9c3690b7137361cd84fe93cb27946e94da18a4256ca28ec51d1d25364e2ae8a109b0324a49bd4cd3827a334a663c14b198d0dee026837a995f4f2ca17935f07192f9606b8ee687530ea45f28bda991b084c1794c3f8d32334a1c6c38d1b992fbea4790010f720d348b34b9384724522595d0fb0a75119e2bd846708e619fa51bc1bf174503ce079828094172a8c7a383a1154d280e6578051290125166f3921a8e0b1afc4a2442987da14ca12fc56123b1094e3638f13058e097c129839d0e0a0c748be856f0aca4e44214812c8e0b0c247d08429871628da129c25304be1b1c21485f914063caa214c25304be280c1638cbf0bde0b043cf89e70232190c3638a0b28ba17e487b8edd103e1f2c8e5853d0e0a4fa45c9831d05b60cc48178b2b0cf6580458f864908512cae87b8b2a9727094c12f82c702320b043cf8a0b28ba1a542f789e705e604bca36470584a6097c5018a0b0bf21b1c16082c70f3e14f487b945d197e17bc4f3864317260c7416d8705205e0ab4595c2810eea47045954b9384be094c80b82c70f3e1b1c1608a03141651742fc912b0a7a3b7440f873f21ee1a5434c9277197e17bc4f3811906120bcc4b08159028e00bc0269331261a0ab433589070e0a15dc7128c191c2e2e4ca1a916c972748dc4b84b2bac0258ca382c3310e0a0c644e28649138d282e129825f14060b1c2fc807894070b1c321901728823234af98239278d097e12982c71406449c12f839d02b604b408580ed28be190c2f782991416517434a82f3069e297e3b2867929b1282e0878435173d280e12f839d105f36ec163425f84a60b1c321825f224e20bc0159167293920be1bd945e84bf094c163942f0bf2097c03c437ba78e02bc127c0c3049d09866918d3304422f2a12fd42f00aa190c80b839d2c0a57ca0c0cfdd1e660602129c2530d8e3c4a129c5ef0bf20dec3638f2b06f61b1c3cf825305820b1c130942f21ee097c4f3853d293a48ac7d0804d14163794417902f0eea0b6c9298306905f1b1c29c86a50eea19ecb009483105d098616082c7293a09848e849e7a1564a02129c5f90a4e1b1c1298de50b361a641bd879f13ce280c29e91cf058e04b451bc04d1415280e36788290f2a1b1c12989e7285e37942cd837b0a720ef416390f71406304c1d58a0a94071a944be8f6b1fc22cac50186290c92373c52a4a03a43e2b824f3c253285e379434a86990b360dec4f38a03205e4cc47ee93e32396287e2b7883894070dec363853c93cf094c1bd825f12fa50bc3638de50d2a1a6475b86cf104a1fe440f87cb0b361a7429c83bd058e046487b93a1229e15547f0934d290649d460983630cf61dd461f820124d2438c53c425384a6279c3cf425394061b1c1bd8a1f07160b1ca4e8fa1025a093408785650a9a116465880d3042e094a50fc079058d280e1bd879f0d8e1664501933f1f2d280e363933904be0dec3cf82c70c6a1664b1b949d0d864d4496485390ee9097e2fc825e8a271484811425f86f61a7412f942f1bca1a6434a8513058e427408c81591f4201345058edd272e207c39f8a03143e4b843f14a0b8c82282a50fc6c70d9e207c3e586a5272e555c8568983235a5582501d42f0c46280c505c5652271280e36f86e102fa546a289c52704be50bc367881f0d3a5284505425f86f6097c28982c7293a4742289c37b0f3e097c293940112fa1a9485686c70d9e207c3e5835f0a26279e2dd933e8a271b7c4f38629145e368451b425f8f3e0dec2cc86352b9a097c16082c704c30154b1b8fa12669097e1af8513071609843cf897d0d4a18d42cc837b00f6149c12f94012159097e36f86c70d9e207c3e5825f21f2124425494152c4d097e29c963304be279a130c42f0cd235f212fcd9304be09845f78b93267a3ce2289c97d06be1b1c1bd93971fc2280c6c089e71f2e18bcb139299143d0dee1bd82c70256048c6f28eb512a90e0e4ba895d29750dee289879f06f60b1c6ec95f3058212ec92782e107062ed426084c32672416c33386790cee071c293941b1af1144e3cf85130d824102289c51306f60e748b382c694b715bc807451387061e7c2cc90fb1dba20a43ca851314b64b7c80c905894b725f476e88290f2a207472588250f56207c3c1838306be296c1908c0f066215bc3238ba31c0a4d3a52dcf3114b6297c7058a548a271e7c2cc90fb07060e743638f5125be144cabc4f51873a3d44501832121d53d4676e881f0f0625f4198917d0c8e15bc9a7822d17460564180930712d5280e7a8862f0642280a705c3a11c155906315862d14912796315862d13c93a46574862f14b93606198917d0c8e15bc9a7942f0b3217e46c08e910186034c06b849d02e6153424786e91c6d1e9631987a4a677144491d52c9a6764b226e9c9eb0c5e28826c5cdd31b1553ae2ac94ea9b930ac46e4449ba00e126ca60563f907e3f22b1ec6691825220e044877511052a0628c8a80ac7718e46fe56398112517a441cc3f11053c6e87d85a7203d20e678d86ce84a7)) (q (ReplayFast.packedGroup 6 0x4c4a3cfc7d702b618e42d5823303ce1e7c35288531dba207c40e87831c9626a472c868f294e2314116955905fa53ac70249a98dc208cc2d5879f02b61f5c4298ef493271c6c7e847d78b5608cc0f3879f2ac21f5c702921113251f5e2d5879f0fad26162ba8ede8f3f1e7c4d4815b046607c40f3862b0d4a3b74103881f103a162c3f48e4b0b7223141af8984935308cc0f3862b23da3b7440f87e90b720d942ac8e052a4a17cc9f8479f82b618ac11981e7239638143cf86a50c56081c365881f103a1fa472585b906d2231448d498597d2454408248c58c723ffc11e8f7a9137149c2c4485383ee0c748b695c88faf558486e96408f3f18ac11981e723da1e7c2f992352a4a20aa3cfc62b0466079c76e881f0fd216e41b483651136543c85d8aae87b72324a7187e68467094c119837b13760c6476e8ef529f6207c18e8ae90e7e3ba4163437b84a608cc1ed837b0b03483c7f0437b84a608cc1ed837b0dc6552c92d8dd9058e58b4352811902b61b2c40f881d0f961ffc725831913aa54fc4ae90e92882274ca858be287b70dec313862f0466094c36f86230dc21a941ed82c70a4e046488294a123ca0c744ea8fff13450f6e36f823304a6214c544437b86f616041ed82530466483c16390e91fc2552c18c8dd913aa3b74ac1881f103a4a2c4e943db8466094c8c2858106f6056c36182c701da046493b8fe11dba0c6440f8825104e149c4e189730f961eac39987e122b60f6c8ae81530d3216a44d7856f025e3c722c0c37b0466094c37086230dbe189c7eb927513a90dee119825306f61e7c3eb90fb241e160442f47d784a608cc8c287d710bf496c7f047d784a608ccb168383aa963f821bdc37b092a1e7c87c83830b03510487496348707125487c85a5118a3c6c163437b8c461b841bd86c307060b1c29380ed220a1b3c18e88290f2a0d04156942d04f6013411b812d1bfa085c9c743838d8618bc36f86e10466094c54095b30d9e1a944138ef529f63fbc3f0831d1d221bbc9a082c7093a107c0e392772aaa33946b3437b84a608cc370862f06f658b4a098ef486f71b8411982531502463c5264181853206021b5c84922ed08ce3cf83830dc21b8c119955923b20b1c6ec811906d60c644df89b921663b744db881f103a43a409587ff1c96257424b8be313790dae1c182332ab2376416391d90dc20c644df8edd103e20743ff8e4b12ba26f4ac2823307061b84aac91d9063226fc76e881f0ffe2074725895d137a1fa42c782531dce17cc4d442338f3e0e0c4d587d721d20b1c095837b10be26146ec84a706321b8c37086a51dba207c40e87ff1c9608cc1e189cf210225741b58581172627324e7c5270d4a548c4e742338f3e0e0c76e881d1c96207c3ff87e913561f5c87482c702560dec42f89851bb20c64370863f278e08e453d802d25b2257411989b0930b376418c83170dc2557c4c286cd103e20743ff8e4b092e25745f1952490bf0dec1c1879f058e1f5c09590e906320c5c4d582c10dc632fc4c285632bf20b8466b8e450b950dee1c182c70fae25f41bd83110632217c4be812b0c724a049e3437b8c7e0dec015916693570e0c3cf82c702320b0437083190fae1254874812b1d4626ac6ec8be313ce2fbc2958e99237e0d7c97251bf8a561ee274cc1c712ee276476e852723da209c69987330442055a5f7c79f07061b1c3eb8ea31356376487482c7025612545f182530bfd29ee72489b29357556c352908106ca4fd42958bee8faf0e0c18c82c702321b843eb8a7b2c5a26ac8df8e991dba207c40e87ff1c9625742f989c4a37f21544e349aba39e163c74c89ab0a5246fa8e7c9c7273226ca1bdc37b12213a8e163812b21d21254361839f21f63764b1a897c9d330da47998689210129ee42a89828faf215448d4581903a392c40f87ff0a1e15c478b8e991d460c744ab8fea8a131aa4284438394f6494c3eb85810f3e3b747f0881f103a3ad491c87ff1c9653eca7582c712ba43a409591cf07062e4e31f8b8717264f1a53dd2530fae3b747f0882927a21e5453d962d0ab63cc44c04a7b8fae3f84a7d94ea87073b7440e8e4b103e1ffc3f483830d822e1c8a54383870649ec53d895d14f149ee9d48c97168d1f5e92982530c461b7c31287d71fae26fc93ac6a50a4e49ea3ebc62d0dbe16043cf92530fae49d46ec82c72c5a43a409583610fbe43ec2b88a74a4eb188c2c092531dba20a43ca927528820b1c9e3808d250308ec8a84da182b23fc22c0d1cb1fc216048e5925304a6188c3128fd7166e26fc28c86a524f516068e58fe10c5a472c3eb925304a63b7440f882710521cfc3e587e10f2a4a04163962d023256cc4f288b91b423b7c2c092671dea234c0c1857506da0c94159874ea503472c929928129f62b92940cedd10521e5435286230a4249d493dc2c70232479293ac62d243e295a3ebd2531dba3f84414862d0f2a26043eb9269a5de267a3ebcfff0fae1ca2929c559105548ae2cf8ffaa3b35584b169558a3a308b472050bb8d3a545a438c69d10e21a1c85d51cf8ab626f28d6c365162d14761b3851ca2db07e4a984cd78b4e335a865c5672195455e24b95a4a29f4f2cac04a518ac62942811c015204544e601493f2a02f088c80b50eb8b46531a856c5a52b3923d6045808d061a23d26ffd2cf1bfd175e36085d6a0b3) (q (ReplayFast.packedGroup 6 0x1a417b8295253e0e3ca428c6d0da6522c71885871c1e300c6dc8e15044637744a4867b0cd6319470c8e1b0842550214ac2f70db60a540a38069057e5214671451f9aca35ac1e48bca852b0bdc36d806905ee1e6414a851f28fe4ad47c086d31715147e8fd93c9071d0a5603482bf200201a415f948505ee38c414a8c15270a147a14ac1c71e8e0cbc6ae4069a8420bdc36d8295200201a414a8aa509863e22552c7b9052901a614a806905ee1e64800812b182a51fca5a429580d20bdc3cc8295253e2e441c785352b1e305417b46738ce2305214ac2c700d21e6417b90f72b9649dca4e83bd043219cc0e38e310a6a3054b1e8bf71f12339c3ba82948ce743dc31f8535182a2a941d58672954b18fc5528c148ce719ec140406980d20b1a285c63f01e501a617b86f900d236542b3867300d24dbc17b86f90f321b6ca6c80ed0432572c87b850b1c62071c130467380d20bdc37c949080d31e6417b80690ce64a7c36d8de28ce719cc034879905ee2ec463481450db64ce4671c1c702992ec633982f70db64002339c0690f320bdc339929f2ad919ce034879905ee573cae584c328fe3e0436993d280d30bdc36d82c700d2401c5c882f7253e1e6437c936f1762142c7188673042a320c87883071e8e363a339c6730ee9142e50889f314262eb409b850b19c501a616382f717621e64369948b0f7203b410c806919df159493540699ed638c40e390f7274222546778d170cf619ac69181e900d133be50a896d13e61a7ca8b419f833e4c4c0ce4cb38ad637425c8d0f70ace2e42634c0152aed0a6e183829b2a7103ce03b80f300f9306e0618faa8a3f0cbc28f4c1598261b4ca45451fab46202c5538fb515460e8408d851f19651e662fb82f680d3304c3cc958900d11e665f38c1518361e625c8c07723a601f20a6c14d1721161e4f98a010b0e284a62cc0151f3d2ece5d98f3483ab316463482fb19dd017e02f81d49b93389c04688a91216234499e83211b914cf6ad7896499a70b0c02981f519a6248299ad0251e6a09f23e4c55f0f912fde991867b17ed4cc635e91ada35a0b0c09186610581333e34a8c3e851b08e487541d583aa0a34667471da1561c741834cd38d32166c3618cd300594cbe73b9150a62706bc3a651478d86451a986cb1b0aba2c4282cc56508164f625f5c62f20b1184e72e86132b722faa972c6ad10f14b8632392df8b32522296cc46919494b4e0ec9350a59f4a3c95f4f1d83b23c7294cd25325162d3c5214f538b4a3d4a945c31912f14a065478a872126298a93dc1232b0541e63609078a4eb25e499d8a38a3ef1a7c8fb4a7b8ace05a41868a7b1ec9494e2ad8978a46b155c5ae51cf8aae28c280dc213203546b68e782c3235a07c416052118c4a2c828f8cdbd1d764cea8f2c0a301f9473e8ec91cf058a521c330c6611c9e426c17780d30285476616082c3024a047c7ad8660997b18dc65e51cfa93a46b68d6871d1f8b3f1433051ad85de0bb4a3180cca3031af48c082ea85cf137c1735185827e06d4a339050a1fb43f437a516d8702029c72d51678ab22d2280dc6bd0d323eda51bc1b7146e1162167c69f0aba0b3a49cd01b1271434e09e8cc889933e441c984c88a0f124c28390d29bdf145c6f75145a28a47ba0f7cb9303dd22ee73a88bb089539be2d28e6ea2b716aca898369235930f61af81e71bc101a65e58d791a6630f40348d6a88b3158c22c5151a13e4f1a86ec569287a54aa071d0352912510c9b88cb10376038a22cc49708b142ee2ab94aca0f347a40858660a0a74e3473a87a4a07718ccaf7502d8476172a811c4a129ed3fbe046808904f93dee24f802c86b318e41ac8c769e3b4c64854867e99031b0c16081f1058649dc0e68c811e37393c1784ee997aa176ca1d4ee7a13620d2751c52b2ba1391608f8cde9b471e7c6d1856d02b61b1c75191150cea19b492087511c893a8e3cf8da302b61b1c204d0d10812023c7224e998cf244526d1cda30f3e056c748c56d1c9b19dc63a4da38d8e1e7c0ad86370b5639849558e1f0cce368a722c2f729f9387e2b680a720f12fbe2b680a720a51c365f786990e19359e31f912c8b97159c6fb85ca803b0074a0743ad88120dcc2d283ac99cb15b486481292a5932fe46d839e97df102c8ea470d8ada102ca44939b02d254dc38649698816523a442c6491c3d21c6316961a8faf3934aec870a8f530bdc9e2479f8d8e056c3cf856521aa1ea424389a91d3a0d7c1c08871135607bc5c995d30fad21c63cf815b0c6e3a742b2840b089202441af89a90d4a1b2c40e8e4b09a6030454486a50d96207c39f815b0f3e102c2b285ab27ce537c4b4887112f6221481d8ff08f53056c3cf840b0b561b1c3d449698d4a1b2c41487950c5a3cc44de896886d75794a4487870c8e0daa3ebc7d722fa1a649df4b93881615948638637093a441c7b2903503762e4c22480a3129e2ee4a7c4b938c6e19b4a7c928e951345dcaec8dc0950308f4a9c43ff87fe1d4a442d553205a221232fc59f0c6e15944e689b908164f24a7a9437288608ec01690230cbe1204a0e4a7b87fa47c24e7c0a9050127362b290c7135526f62ad8fe08faf510c3eb89bb8476336a4dcc0a90702396a4d5c40b289a3ffc34c87489353102c31b84971dca0df4807937103764b4a429c35f265d1f5ea4490350c8e) (ReplayFast.packedGroup 6 0x55424d6c49924fe284c0a282f516461b2c41487951736094c0fc8a690562234c00f89ac973712640a282f50bfd2e4617a81449627477c591478586521e1224cc5ef163a12643238655164217c459186a506621b2c18e881f0ffe43cc1168321060e2b7224cca1309322c4c5348317056217c45588b231e4a4a9a24cc4990be217bc5c14499964217c45098b23093229a435291f50bde2c72589cb1302b617c45914b138c72167c9da8c77042a39d48cd8b2309333b7440f878309322ac40ad93b5199a08b47218adc89331b1c76e881f0fd22c4c1298499163a2e0c9088b909627079c0fc8b1d170611e459044998d821b1c76e88290f2a209c3f0881f0ffe244c1638253163a2e0c31f8b210b1e18945d885db04262fdc5cd83070d3608b424c860916261bbca644bf795ba3efc8e28f2e97631b0448993b720060334085912701aa2e1ca814b91858218fc16c8b91058e1b04489828d176230242d089ad203e0c649c08b1297630b1c34d85ed25fa0d547c68e751bf2034402690df04652e6e1608147051a0b1c08c86c112260bcc18385db0bca08b434d8feb0922126429c8b131f2e3ccc22b8e149707284c5918b1d0bfe3b7440f87e9104a1d745c18a6928f62e469778adc97074ea40f48c9716422c7c31986c1112e080477b4b778d2e32325bac32115c52a965918ae312d315c48994949a956294a0b6c143267e050209dc13b02d923f61908a0c91cf2cb43248b2e850f0a1c10f88fc911f0c5c903445d88ba056c3608883825216ac16394c102520b1c0f390c903e232cca2088db06be32ac281869b0b16220a445cdd917c5092e36b824a9107395c36746138112023c224445daae2125c91542478b3e1954a4441d18c5a39520b1c1db03a22e94029804f0ace41749de93fd048e058c83641d18bf201a60e8806908ba1954a65445d80d2007c22e81d10c66076c5d28053009e417412390870186034c60d867f039646ba22ec1d10c6615b422e8ba51c9a387a22ec069003d10969de8ba483a31b5c97640698bee2e940278053084a117402980190df2076c046912f00d2091c976865903a101a675786f90dae0b0c31985f100d219fc36d8657222e2ee4a768160884b2e943098053002a3abc37c8eb3058617c47c5931d266e01a40a084248c272e94029804f08bb030c82e9084884b1b6c27f44098c4a1a7c9008b4f10260d7c0f387fd255d0e8e473840b271a2b5c204899b0ab61094529831b08ba1d9c56a858d0c5a0e8c4478f4315960d7c24b875288bb1094204899b0ab6102c9c68ad711162b2c4478ad525be3e6c309845d004e220c82c488f8812266c2128a530636156c205938d15ae163431683a31e860d7c1b391e31d39222e204899b084a294c18d855b08164e3456b80b706be0e1c56a858d0c5a0e8c7a144258812266c2ad840b271a2b5c47389ab03de4c0c567857125ca42442818969159510263868aab02ea10242128a529107125c24e8acb159e15c428291ef228a211c1af87e1202a3a72353c68f0d4d1e6634f855923ee3d0c37288410d1e1e1c353d1d1294d10264cd8e910811198e9e1923e88d72ddca4b8b7488bb191c32492df15b110964ff8313064245643c6878b0ed21e0c72584251c821174180868b15aa056495586f523c207f42b790ca884b27fc19091590f16392c3c687830ed21fa417c8251045a08bc56c92ab03ce11ac0ac93450d1e1a2c98086f50c8e15bc9a7859315aa541456190e509f210942db446ba55608bc56c822d05f20cbc4ff82b10642159c12894a524e62b0c09482bf0c5e2b2c5c193aa88bb0e8c316831304ca0ac44ff43a383d227fa149d37f256a3e045c541bf81be3c3209cc139143611742f78a170d4e0e8c28186c9103a392c0df85990c76222c447801f12da094c9698d290526191c334866b206e423c6a78d3f051206b422980e70ee602ec31790c288bb04e42ff81391436285476e881f0fd21174ab78a1888bb04e450d8edd10521e5462b93c5243e2802149cd551afa1ed42e68d4a837f28642f781390746140c50d8a170d4e1b2440e8e4b104a1fe440f85911116223c5bc864921c61bc400f8d55211e173c0d6896d0cd219ac149845d1a9e34fc07380bb066e4f7a09cc1bf1426524c09c846782320b0a09cca110a36354436a85f716f2322487b8bbf027235241c7929f2b9504e6508851b0aae28544478bad006e53644f1862d062e3dbc5cd90d7035a0c9409c43a39aa2149c50d41bf837e14446a841bf899e0e8c6aa879908ce17c450b83bf0af63f2c6a580d3037e17348c0821b1a51119e1d187991aaa11bc2358d4b0be2285c2e686491a5228648558fbc87470e8c23987988747191c36a84cf1116223c3cc86690cd617c43318d4f1a7e285c84480e708ce3f2c6a580d3034206fc6a383a323020a244f993830ee51e662b88d5288ff0f1423f467386462afa2c3ccc31ab90a5611b827e83872ffc1e58c00832f0ac495b414585ee17c4034c2f70db601a40a28197057e432406380c9002601ec0118219019602347ec8e271c62220a0a2c06905ee004c03d8eb5017a031c0e18021028a004c09686db029901a617b87990df201a415f8295253e161ca6a92cb0209161e2c38069052a0afc881458785ee1b6c03482f7052a4a7c3cc838f290a1be42c386732259161e3cc832f1e8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcf491b8ff10b1e08b401c80df19d6192c3a7409384b209440ce89db0632075c5828959169256c431f826504d62dac31586e529e21d1c18e8325064e0c247ff8159067a2dbc7f8822d01263e1485c844f0dde1612135c25903f209940ce89db2b622d2412c831903ae2c1474985f916de2cb4313847b249909960ce82590d3e2dac0fc88e11482142c0e38b2d00e62dc212cca9904ca2d2412c8b6b148206744ed82b10bf22cb423d85251731099654c825916d6075c58282650ece2dba12cc19d13b61a7c316826a83a315ac0948dd0833b0674204825914820bf4331869f03ae2c14116823d15320c5c0f482b103a1096612c8a99003e2dac204862d0d3e4a445204409833a075c582870d22cd09662048b5b0ad60962204cb2d0ace155c00f8b6b04b22a6418b862d1bdd09660ce81d7160a257c11e863328ea1e647a5940506c256b43328258833b075c582895f16de1b5c27c86e908121b8c7898b6b0f32067459682fd081a2d6c2838e7316ca1f9c3f98a7a881b08e4a3a8129200e32cc46d8cab171614ec3619208833b075c582906903ae2c1436b84f90dd2257c3cc962316b63c4ca3a8b6f26b208e4016819d058e04648af8b6502d2429c7b2840d1fb106760eb8b0516d6079c764816903ae2c1411c935912be1e64b118b5b061206740cd8119036656642408bcc8f3305946c193db1c2d10266328b6f08122d2431391670f322d6c35088090f9a1f8c3c681d7160a1b5c8a1943f16ca24e41168f8507fa4e5249cc1e70c7e075c9d88b048f332dbc2048b490c4e459c0eb8b050dae18fc4af8f1316d61a7c8fb88130f1a1fb43cc8f85045a4ec40948c3d19651e660eb8b0507fa42fa204c1d7160a1b5c4af80ab08122d6c0b484971fb60c3411c893888132dbc0eb8b050dae461c5b5858f0aae102227cc1d726522c1217ec1d720d22c12148c239048a1b5a0ebca4109f2075c4ed8291153207a46324291a69213e40f381d713b60a445b582fd0d3e0c443f191670aae31dc5ad42fd8c4a18ac5b78b490ada1e8439680cf047619d40928e448523075c78989da83af075c1488a9883af487c3c58e4b0f1a1da40ba81d72b622d2427c8a4106420c440f482b10c5e02545b5936104ce1a04116822f0de6516c5b741d783ae487a12dc49720b1075e3c58e4b05fa2dac34f825b15320c840eb856f2c5e43f431281ef16dd0bf612d8a9909f2079c1ce81d70bf22d6c2b78b2d243e145ca77879284b713e40f38a4106420c4480c81e90f1a1e2c5b587831c960e745ad938104b618a417e8b6f0d164b8437944f986221e644ed8ad71532290415890190f1a1da46c28b491c5e2dbc2ad84f90ece2daa56bc79913b60a46190831112be18fc90f855b135a1e343c5879316ca1e0c72587e103ae15bc2bb85790dea1bdc2c189070d021a2c32385032c5e0bf4116860304f62dbc0f8907f2ba256620ebc25103ae0564188921f0f1a26b45b282f9073242545d186e916922d6c56b91f70d420cbc5b593df267e16645b741d7a43e1e2c725878d0f060c849a2900d0d0a1a2c0eb962f1b9e1bd4301857305211e667898c1516d61e64315862516922dbc2b68f45135a2e4c5b2479996d6305431f895f0f322dbc6448b5b025232cc1af8de118f61fc2644cb6b0622155c5a7479996d61a7c19083110f322d6c2ab8eee8f332dac60a83210622257c0948cb306be1e645a48c7799ca17fa60aca4106422a6480c82b10f1a1e2c3f487690f06392c7178b6f0c661a9c7898b6b0c5a16ca56bcb490c7e30145ad8c1515ae0c4418c8b050172276a60ac6a10c7e0c84582912d06123ffc4ed815916de189c08d903095af18fc6028b5b169231dcad5849d15ae359c4ed4ad78d4253c419d86270c561e2c5b78b6b1c96166487c8ad70d6245fc8bb8b050c8e305263bd12d038e357a632cf1316d53056315862716d654245b74bef846a09f2240c64509022fbc66f4bf782e257aa5b9cf4916e5198e2fc8b6a84cb2a64314860104ca2dac34f826b0dae276a135ca4105620c5c331426594822a6415886290c021b5c4ed8bf70f1a1cfc3b48fb116b64f0c13281e7073a0b1c5a493a1038e5782132c9db062e18a4132826b045a02541868b4902b2535c65a4bf794823cc454c4bb18642065a5cdca811ffe0aa47a54b8382c6315a591c49521a65032590d3031b46504a589c32313e5070e58981c285b30a9416c9539065d045e34c8116896b12d41ca4b1f8ab6162258ecb1d163e2f241e58bca963f0f341e78d72963b35a45e283d71ad52c4e1eb83cf1c252b760e0891495633b0c9548a69828a4a82501c59920d608f4a1794431405284e35882d325fe3b1a19fc14f05a23afc19f49ad9b964b6a489c1f904a5126624c8b1f14d2284c031832f1226191c4d6864917062c824d6c4991426018c1978a69135a4cc2489c49914260c74031832f14d226b4558406394260c7424c8b1f14d22c744d6891305820b0c0f3805300c60c34a02810d07b62c8431983612bde35fc94e864715630cc49988b2287b7192431283da80c7284c18e8a69163a26b424c927f163e08b49e280631641284e509849914d226b499885fe942726b45098499163e2ac410283232c32369a534c9ad225229a456e8a1309322c7c8ac878f0bee20845894add935a126418e832306422ac456e83072156) (ReplayFast.packedGroup 6 0x3e46d78d2911d2310c0788bdf08a6075c06d871b101d044607c8daf1a5203dc6cf80c1018603144748c4301e22f7c229834908360444a8e820b0e25044607c8daf0836075c06d80c304a2097412a8d7b1b3a3ff4300873a801b03dc6cf808100c203e46d7845303ae036c06280c1082a108413591011b5236741a682850826180400687571e7a1c7c88781a719aa33cc088816c801b0954142834d00c208c40e981cf001a35ec5c484a5052206fc0d381ab19e6044466a42918f460e9426784d51de2111c66a426b882a1084653834d1b5109665ef8bd71f2635ea0ebc0f91b5e075c6d883d704b1075e0eb80c504d636a47dd95871fc909ae07c8daf07a609665ef820181e234a20ebc3c301f236bc60b8dab078a4ce46d440f981f234a20cbc3e710590286100844f1e26103412c82510902155c050819703ad0286227855704023c4c2aa90c7081a096412884810c7a56ec20584f9271a17fc2438c8b22da3a6c86f8c9506c2181c13583f1014232e4a4482410cd624d4a34877483af096437d81d72469065e12c81970c961a9476e91f510520a443ca90188c970c84325419784b21984325822f032d198612c8edd00b220a20cbc2590dbe198c0f481968aaf0804206825904a2120437191cf29f6155a227c7a1081911268fe8c96881b550c2068d9904b20ac41008edd10521e549cf8f2f063a1122206c2592a86155420681e924923f8a206c2592a860ac41288201089e1b5c912840d1c5e1db43c88f2e889f0964aa182b104a208042aa86df0dc6513c39185852a32113c0cb822d20d210347d98c572459161635e82f505820b0c0298585073e127433047cd82d245ec186831d045a065a3d0d29f0401155e2ab8a048df7080412c82510dae155c57b427997c646d20cec0ab1cb613e4205864529124cac30e86990d2a08dc9b8819d171609e2148c55715e509ae69381db1a310966100826b04b20a446cc86fb0ecf45ec18e917d0ade02e237dc26b04b20a4437d87a110521e546cc82010aaa10343b39161218e0c841988f2f2b820ab431f91272a863f3c85a81f1042651a429b8281102e1dd23d0cedd1b311d9e19086391b3208043718edd22fa0cc4414856f0c8e1e5499583390b960ab405281f705011bee148826b1b32096410086e302b6546483593b908190a4610082590df602ac57e829103e21bc237dc12503ee033a148c20104b2155495d41619bb202ac6c1947502c2337c0f882910f410586241848b06560582378ce990e59198e2ab8b568c97155c57c460799b638f4016425984d6181c100931b0902096437194fa8c0f155c543458585ea2f8c7e790b5203513e60b384a526e1120638686d6889f080418e831f089345ec206c5571e2910260da874c871718e41408f71014a40b2135c5550df241d41008eb3263509662ab8a588403080413593d50f3e09649eb426b8402472c12c93d70ece056a12cd4b9239508068e5855524d64f5c76e86a5103a392c12c856f0dea53948e5855524d64f5c3528edd103a392c12c856f0dea0c7440f8769040242ec36f86e3060e08b413593d525465002135c2592396155493593d70d4a3b7440e8e4b0ade1bd418e83090a8a1d9c937931523f24fba12cd1cb0aaa49ac9eb86a504b24c541c5864927de080485d91cb0aaa49ac9eb940123ea09aa1c5c2592396155493593d7066253948e5855524d64f5c198831d262a3b7440e8e4b103e1ffc36f830712ba08b49f790f304d717bc9ea4259a396155493593d70c7a102c81a85930d32128c32386ed1f321bec198866d29ca1124221824500a2256a100d1cb0aaa49ac9eb886b1dba080440e89ab1c964f74a728c0f2bb20cc2100c25927aa4c542c791cb0aaa49ac9eb863d0dbe1a947ea908103ce0d7c100826b01520a0417ec675257d080612c93d52396155493593d70d4a42041af8edd103a392c41287f9103e1ffc2c786df07164fbc871864905fa0804aa386088717009c2c7863d0aaa1b7c10990eb045a08e47f5860907fa191c22193d9090e120c24e8d6084d7472c435855524d64f5c76e881d1c96207c3ff86a519b60bf49f7826b0b422e1c1c5856f0dea0c744ad94e4871715549c882c685fb155436f86070de109ae43582658d8233b212cd1cb0aaa49ac9eb886b1dba20747258265262a09642f793ee84cb41f42cc944304763a9c1c58cda84b3472c2aa926b27ae3b7440f87ff0dbe164432483310c120c744ab94e483af3c9480c419d8ada434446f854a81bf17dc8c34093833a037c049825903f229042fc8b2d0a16566429e81c700e62f2a06fcb6b033a276c0498b5b0abe0c641358b4904ca2dbc06f8e011659037e0ce89db01262d6c350855f04d62d241328b6f0c4a075c582831929e20c74184858f01be0d7c1c08f4303ce3e84163426b833a276c0498b5b0abe1a8418c81d7160a18aca7886e5063a1d1c1848159023648da06fc25901be5362132c25903ae2c144af89aa81bf096432281d7160a257c374848708860ff4132819d13b6024c5ad855f0d42096418c81d7160a18947c286e5045a0cf2049c09316d61a7c06f40938126551412c40df96d6075c58282590126257c06f862504cb26ac5b740df833a276c2ad81d7160a09640498645082a094418c89590fc61b94a78878d0e8e0c74192832706820c247ff815916de)) (q (ReplayFast.packedGroup 6 0x101c8d8863d061a15345d182390d2e1a6401681f701520b1c1408d9705f906fe16082c31d1a043400641b18b3251340f981fb279e104401641af86421f5a0d5c2050011029e27c840b0c6e437c8688cbd014e0d8469382412885069e9e58bd51b91069618e8fff2825065e248903483273ac48fd418fa18e3f3a0a5c6bd225218fc37c85f11dae4cc40a58b8f02db4bcc640414b8c7e0b040fb81f1225209b4335867b21520bb4178914705ce06f440d84e91afe46d492e8475120d03cea4280f2826b13a426e8c3f21f1045eb0c800881331644324809881ff163443840f9862e0ac4191913481bb1b5ca788978813318a411782bd0f09025e9818d4680d32d7408d89dc80c3031c0dd81170059016e182834e807b1bb437c85328077185472e4031802a40f4056400f88ca065a006c12d00a60b02004c00d1a5200ec5ef80091f9a37d2004cd29038e00f40ba800f188600ec5ef803101ba016c04080091b5e34a4334867b1b6a367c1458061012e1c4c7879357034211846d9406184a2095412e8d9d00d235ea01ec00907e636ba01dc0091b5e0fdc07c400f9a52003c0c980091f1236ba007cd29001a071403b8bdf1a5206c466a814b051e3262004cd29038e0024694800d031e32640078bdf02963f3466a400f80ee00260048da90076335401e80d501fe2f7c6fa814b19321304007834b07be3f94a388e85077613742cb869a801f310c694803d035e06d46d98dab01fe11dc60b803b19aa135404c8dad001236a45ef8df50296326426080550366369c00780c702da03540708061026a064433241359b4e33cc096949d24ee0c2408785eb270e18040d28d9c81ff00246d4800d1cd1026620d845680c31bbc6da403d801e1d34694403b801e3a7c694400f801236a46218d29001a39a45ef8031007605d40078db11bea0f5c0a88c99088e3db401e84cf221a0d2c6d691551b5500f6694803b001a00246d48e6917be003c6d88151193237d42238f6d0d86133c08583d702ea310c018803d07c236ac8aa8dad093a023c6d5805509ee33141cf820b082a4dd201ec03d025251c2007c2c3001e335401d8175188600340048da91cd22f7c01884771a52111c0858055099e13ac27484df058239dc6d58c17125245546d6400f807605d400680091b5239a45ef8d29029632640c28cf3034613046218bdf006211dc1f680611b56305c228803d071e1054007406197be016c6cf808128323d546da8d7b17ae1e9a01ecd9f188617142e08d7b17ae0a04698403b838e34a2007c0e10e360262004c00d00120f0c1e9807d17bd0026621842106be11dc69480090076507c007403b9a5205b421080e1007609444c9403b9a5205b421080e1007605d438d8e2c80773eb4694400f9b4e022c046808f061633cc6ce844505f623c2004c1a717be310c6cf80090f3a069c5ef8d9f188600243889389044a1e8c02d8421007a0d7c0408477001e004c010808f1b5a11142338347121a03fc1b78dab0a360fa46d8400988421c5c3d887c5101e00ec987825104aa35ec6da8d9d03b6387415182491b5a1804004400f9b3e2f7c02d8421007a020469487a30e224e245eb822508ce3264029800f01fe36ac09a8f6d088e1b0c03084ef09d239dc7e195f6826b016c66a8df507d204d48928db5299e17741ab9410826b06ac09a8db309c2126207fcc991a520d1422883a700ce508c1b886b3094e133c2c6812d088e22840c28cd50fea33cc0d191250ba1003e64c805b005203fc085810d19aa37d467981a3224a36d4a678dab068a11441d3806728460dc4359800f0ba222843fa41a79886003403e83f907d636c425e8daa82db11542298db5053a36ca07cc00d00f9036e045910903120cac88380ae80c313842798df4801b00340df8c42801b08045ef80611b62003407c8daf0182036c6d48df502a212f464c8dab09e6033206dc0db017a031400680c31a5224641008bdf00c236c407c8daf018237d40a88c99019a042c27a84f309da20fc662820b1b55036e00680f91b5e105420d84211b5a36a49ba820117be01846d880bd1bea054464c805501b6042c1b040db8182042c0b64061840206fc62180f91b5e069c6d5800d03ae031406180bd1a522464030820b01b636a40e98dad1c52133c22b40db9a52031407c8daf01b611fc3e287a31c52133ca11420b9b3e35ec12c8f370075074e1a683ed00ae17148fd8bd3096a0e4c714854709ca136c6ff4061817a031400680c3034e36ac0df8d291232310c07c8daf082a106c2108dad1b520d34030871103a60962030c415001a06fc62180f91b5e106c6d684211b52151c67993750a8602f406280c3034e36ac69489191b3e11440308e2909c6139434d8cd50c22068c3d98db4837f03ac69441a7801a031427083e90bc23fb2006c0f91b5e03146d9857f1b6200346d583e9022217741df8d611cfd04461f484e709ba3a0a078c3e906a645d2006c0c10186031407c8daf1b6634a44748c4301e22f7c01880f71b3e15fc6d881d7022236b40d38415084200346d48db5069a0a2c0df82b517ae074e2e283ed2a9106fe6d784211b52367c128825d04aa35ec6ce8057174d069e0888dad0182030c06280f91b5e34a44748c43010203c45ef805b01ee367c0eb81a704a2097412a8d7b1b3a38746da85752249069e06080c3018a) (q (ReplayFast.packedGroup 6 0x12c43b856501720376078804f01b903c6163804d01bb19dc95f40b980b2012c02288770902159486386e70816101c04e802d03ae011443b8565218e120402586e708160274203802d00b202e407681bf03ba3ff489e830680b3012c02288770902159486386f90c7a125c082877f0ea60464281809d03860164a22912b17c643740e383fd0806101c118901f0a9a056405c92cf01221c0c79c85ff01e20f0c7728a37175e0374116880d174a427c35181c51a2e290c4bb88a3020507160e381c50d9e207c39f87ff1fd6496c68b817912e507160e392bd0126164430588050fc2345c93a40dd81723ce438181c70a06125c183831d041607148a5913d03ca1a8c6a981e703a6037496381f283a7557c88295a0838b071c0ee81c52abe345c8828a42838b03740e391051a2e54a206ed2bd01b9070e02288770aca431c02584970ea6027431e839d0cee298202cc8770aca431c02584970ea61be40ad877f0a06041408c804509024af49558e8d02b201645b6869f2bc501660ad92bd090202740e1815b2b6a511495581e7174a4a645a78479060e583c3f8831d00b1070e2b289d715aa1654191856f0ae2403c5b0944507fa42d406ecef30125012e02288770902159486386f906be012c24b838706ee0e241be83ff013a03747088be32556056c0f38ba52b6a4af4183831d038607145b08a3f152a2b542b8927c838b56d490090832532583c02c87f08387584c73d8b6c81bb21dc025838706fa1be42ff40b9847e485204ec0272a41012e06e88770cee18f412490df008a12042b284d301d61c0c333867900960e6c050835f0df2070c05c809d0a96124434b8699093a0c1c21481df03b617b40e285f903f656d40e9809283f7400c0ad41c581423e5c3ba81c50d4a1b2c40f87cb1aee12a42b88a28838b024c51c83a11435070e06e804510ee19dc31e84810aca092426980c521be014407587032a6e199c33c804b073602841af86f90ade09042bd8f67060e256c24e8171048a077c0ed909f216a138c361815b2b6a024c0e181d306fe07143ba82011af1074e9ce92bd10324eec72587f312ba2db20e2c32304ad070e0ad835f03a60dfc0e2931704ae070c93e8a1a838b1dd4ad481fa81bb011443b86770c7a12042b2824909a60314a9b80a106be431c37c831d253a07142b7857b093a4cfc3a485bb273a45f406e41c590ee011433b863d0902159412484d3253a0c7486f80eb0e06199c025839b0df202e404e854f0a964df49138491093a10a40e2911f13ce0b8ca0741c581420d7c0f385c5273a037435286cb103e1fa43e581c50fc616e492d41c581424ac40e292dd0951092643b835f008a12042b290c70df2102c88d8231236236041248e8d03b607742e28549060e0c749ce80a101ba056c89e94168493159486391b11b02120407641d381424e7406e404ba23621dc050835f008a12042b290c70df2012c8d880b91b02074c07681db03ba1714183933f273a0c740ad80dc83a7012c05c8877008a120437c8565218e46c46c0835f01da079c0ed85c503a5075e2a4908a8097012c43b86770cf201142408565218e1be431e82312a6e134c0628f6702e20904016944703ad090643b8565008a08c4a9b86770c7a120426980c51ece05c4658849d0186199c37c802b06f20d2c1b983510bfe028c44591fe83af159411895370902134c0628f6702e232c424e80a1218e00b46108fbb03ae0c1c40681db213e0ea4361952902b6024c4f78a43146227fc19190d883af12042b284d3253a075c99f42318806151c118849d0af2102c2a3909d0d863fda118cfcb0611075e0ee80ec8173159443b90c70c7a102c05c85932a6e0914336809d1771074e183831d273a028406e81d7038a074c89f95292435075e96e86cf103e1fa40eb81f3a4b644120ebc4790b6a262c5468a850d0e15c43e441d3838a028444741c5a42e4ac4314862d0e0e2d7a06ed5b5257a57fc44780dc817318f42b2840b21aa529468c861d17ee05bc32c8bb9251e1cda051c6bf0d7617fa022d4d9008a07142b290c703ae54dc05c80a3015207cc2a2902b120e1d940b8926b0c7a074c0fc90b51f123d342ff40a38cf2028a105c2e51dc108060498649148507ee8be8a1a814702e40e285650c7a499424180d7008a431c0eb80a903e6151493587650b8a05c40e995391e9a40242ff4045838a159486381d7015207cc0b8953701462734935863d047208d41378271005a4a3c06c837909e23d347ef8377107e3e5c29980a10bfe01140c785e30eea056c50d8a3f148628e42838a3083e73f9c9d18cda838b18f42b286ed080602e404781c5248a241a0e2c1c5080e02e42a3808f0c7a07cc7478f0a83e70a049b980a9047200b20e2c1c5081602e42a184070806151c04785650c7a009c00a895b248a0c3448a8907046a028c2458281259e4d4c0e38fcb267e1b0c09e902301fa16fc7e482bf1ee647a20e2c0b9080e100c2a3808f20be3bfc0da89070e5a3a3c06840b98aca23340f980b9038907ce2b291b1119a32b42a7854b0d32128c0eb80a912c200b49be81f304ee0a7c16c82c083e715942a7854b094623340eb80a90c7a46c40e986ec83af1594a9b863d21be3f1c5f7928e838b15948d8863d0806101ca6c81c502de241c0e981f7139d074e4b0802d060a07c49b941c58aca) (ReplayFast.packedGroup 6 0x50203dc07d00f603143d744558d3616ec26444518b3e4d5430a85ec889f01dc7ba828088933e2460944478d82225a21ec5ff0caa41fa078c0f1012506160868185001910a674490f70589108624a8cd888272f2c6a282231a6510368b18bc907aa358a1ffc2f50bfa14b40a242c985820b2441f819283a343240e843a78c561fa42ae8369074d0fe60f8828087ef11248ac43f383f2475a081c62902050fc6205902b2069052e17a814a87d71a5c24a83e797221b721efc6e30ae214142c143a98fd20e9e2578f230b710e9617a9330870f15ac24b90bf206605a41c3834d213240f49414387a0be12021bfc2c119a6165c490437b892a39dc9e94379860e0c2416182c103b642ac0b880531f9d06c69e581b081f31ac407c413b894a04ea14ac63905290dc60d9918486df167c73743518ad6588a1a4cbe92075097e317825e868f1974a1c40039bb2000a1a2c49f2b250c56358917e86270c4476842fd8a4e587a174c31902f90b6618a8780856b149cb01429d864645f2072c63d01c90a1e3198d9a84ef0c6428942559daa1a4478c40998626026211fc803108216b494a413985da0bbc0ec823f26b900ce142813900661be412a831d16260c8413b8eaf140244c46ca425580661be412a81e7050a018c09c82b5141e18ac5588a11175a157414e86bd05ea51f48b98286853b04e4019829d053e286214ec03302720a745588a11056a283c12a81e7050a018c8a18317115e278a14ec139006628045588311050a018c15a8a0f0c5609540f3829d14222eb42ae91430dca1f8c7a18a190f0e210431986a6856f3b0c53442b580664a7c09c4255827200cc94f81390066475c589829d141e156415a8a1925e618fc4f183172142095215ac03302720a7e31992f2853b04e434f86a100c62844148cefb0b8a401a143c0330be2213a09cc139050a00cc031862b0c5a283c10589e2850b17dc019413992da00cc37c855b02723b5c4f982852a2d04e64b6855b063200cc2818139093246ac142c69f0bee018a09cc96d006614b450881c70d4204e4b1782f5162509562f88a168067286c12a8a0f050a28643138287006625b2143c2851432286c14381e71dba207c3f48479003e018a143c255050a286450d825300c61a94840900717590a1614389e3062e0a1412a8a1b03ce094c03186a5141e18ac1198f21200e364a143c25514360a140f382331dba20744148e4b0f2a0a1c5008c0f1e5e15bc156838a850f095450d828503ce57d41194285850e18e4142806314361a9412a8a0f1dba081c40f881d0f06392c4628a01051f0c84353428794360a140318255141e18ac8f68a170b3e278c18b82871c0a1b042ae869b092e2842143c0630f3e2e0c95542859436244c12a801f2af5095650d92ef008a28020b6c625218900d63fe9288800b00d40028286812b26b4571406384aa2b7c022816d14d60c5c04a8063296222543f1878d1e62285204ac063162a095456f855d051d018e12a8adf008a0254559816d112a018c4d7828516520a44a3090430ae21262142c0632a1a05b444a8f4f14d5018e0b688951616025455983230d6229ac18b825515be2ac4594869d00c6156472f409582da29ac1428b290df2285414e8b0b012a09dc4d7409585620c5c2b0809511a61e3439f8ed303050a76142947f16510a1612a8adf008a1a940b68a6b062e2c2c44a85591e4105b60b6863f04aa2b7c48b82851652056c11e8a81207a196415b824926561ca40278bf6850b05b412a8adf04de18fc14292f3135d0a16142889120ea05b45598291864658bc2b194b0850b09540228ade84df41d437c8b9b1ffe2a0432c843c82db05b412a8adf16520a148d9826e850b2c9c12a8adf16521a94365826f104e0c743f082850dc60c644d780631c06160a142c6a50d96207c34e825515be0a14147c04516150a169ef917b135d0956190831104aa3bd459442558be20be4190825502da0cbc559863f0df20c4450a8b2525e23ecc3bc87090ef60ab43c188490f1e390c84793af045a191c3248c6d04fa19fc1558b2701de0eac94b8baa82db18fc48b82f50be24cc4a49816c84ab1be41888321142a29ac15890190f1a1e3c3c587830ef6392c1428ab305ea17c413b933123b6524c84780a1038e52c411886491dde351c69f8b27112a095482b4285857a390c74a8ba1045a2c9462b8b2684ef1af417a8ed71d5e475c8ec81251eb656447bf40638ae249e4031426fa2fa15bc35290c100c636444d78319201509aea42850a84bb0cac7ff4259992e1e24a9d40b7892e041472d80b703124dc212ac6371d3603bc72d4249856e2fba0d8c1b114050906322872d2be20a0211fc71d05c60ba496088b480b30c6c02c41abac3206aa118c2f50d7a0b247cf422fa1d23ee2105c6f929b108062438e9a83f7163c7a141f3882a0dea0f2c5312411077e156896883af48bc80f41d38bee3c4a0e2c6492a76070e9b39176837f046c39a4103845e2ec2078c8e727fe2b8a06ec6ad226902e62cd85c680b315843178808809755cc5f8404580b2012c02288770902159486380b901ba1b9c2058407013a00b407888dd2ab903c637c815b2b6a1b9c1fe80a1273a4af43f1878d0cee4afc05680c3018254e4aea8ff7045a0b1c0ac811901e23e14af140dd809621dc2b280dc81e32a547d28ad48173)))) (q (q (ReplayFast.packedGroup 6 0x56c05b83b514ce0e64a3d8b16852b209c3f0919683cb1e7cab881e50d4a1b2c0508295103a392c05b882b1b460f743cf815b1736514c6d195c91e2e2b9a1eeca49246229d21e8ca7317362b9214ac0a11b46056c3cf80b706221a94365881f103a209c72587e1052a0f441ee8b9b1f6a3c5c57843dd949648c453f429586220a545cd8ae507be2b9a14aca7307be29d20f2c1e5073217cc14a43d18c560da41d443998c561b1c95c91ec852b0a540f2839901421e7c315815b10aa2e6c4258af487330a5405081e50c561e7c05b8a83149e1464191921b0e1649e4a994295aa5e1e7a0f2c79f2a5e02dc2f9879f1b4603d40ad81e5166a2aec8ef8323103e45f43c1856f0ace41ac1cc8ae502b22fea0f2cda302b61e7c28c81e505031b3c414879520d6487c54f41e58a321b3c40e8e4b0f3e056c9738dc10c8e15bc9958567214e565c2e580a503ee0a547ec40f5949229cc76e83230a32207c38587830ade159c24e90330732559ca708a56816f3b7440f87e901ea02dc316825128ae126a070c12903ca400205bc62d0d4a0a04128897d1e423b7440e8e4b01c202dc4b58389a94215f460740b79dba20a43ca881f0fd21a9407a80e1203247d486d94eb134a0d7c05b428181c209442d582811dba20a43ca805d008a3cc44b7438783ce0dde0228232850303d412885ab0d8e376436b82812a5e04a49508c11058e0bdc96583770712521c664428181ea09c624b925081f70e1c08240f5862e1a94050862d1e410386316831b1379017602e81f303ce18ac8f6879f0ab2215470289832a4a1b04a60405d882a496c907805d130e1a94724806301c2487c19d8a5d063a3b74184881f104e3c840ac873f0fc23fc4211889a81c31e3c41091df0be62a4202ec62f082a483c42f4047808e0ebc0e3404780b60bdc1f18271075e0dec02d8b7900ba011c0318de7081a1e7c3159178808f0dec911808f186e0ebc02d8251008e118c24780f507ba18fcad383f906a6407a023c4cf008e353a02ec271186e0f8c1d7837b00b6133c1288d4d01f6353c20d840d008f011c6a583cb0e2a3544ae78d48808f353c07080810502352474b8fd107a21c4c6a8804709d21384220929d1982354c69f8d4700ba1eb2140c34b244103ee6a68271186e0f8c1d7837b00b610ec6a58f8b01f64a7407a863f0502351c5df80531e06352420e86730f3e3e2458884bf07aa354221dcd4d04e230dc1f183af06f6016c9fc839b1f12130c6a495a7083a1036031879f162109c61d78ba906f6016c1f1948d015e4704060929d081a1d5421d8e970cfa0c1c13882c088771304a07440d80b60bda1f6c0ef1f150f8e02d92ac875f04a402d856b254a482205ec0bd22c60f4420640bd817a2f0a04bc32f012d0dee295837b03e257421c2c7df13a90dee160805b21d246fc295849507c23ee435d82f685074e8c0164061a53a31f202dc38500c20fb402d91bf0d86125473b852b2c7e1d8409e8eb51715016e1f6805b06f617fa02dc38503ee0ebc23f805b228e0afc1c2405ba1f61b0c1c284951cee0f8c23f83af027a0bcc2b4849f290a00841f680610996334402d81b902e2441c7ab81c70042191420a85c9120e4cd41998e2308760a0c73f84a1095e12d42518d751a7235b43298d68896b2f3c5e38bc517761c6432944a389462ef2257cd251a5e34b469a8da50ca5128e80b8cc6894332146478c87172e405c648449f827a04847f4447f87c619142b48e1107df184c33a8fee87c70ebc24a90090d860e141f680610726158c26581230c7e331415f808b018e3fbc5d982ec875f176c87d4385893e54bc24f83850a56018436184950ac61314814837508fe43ec1d783ef0b462474b1c43af80c23b941f686c3092a43ec31f83e2870b14ac77283ed00c21b0c24a92c5075e54f487d8cab0dd60e140ae91eb1c220f8a02dc6c3027a408c02d82f2893f0b1c31f90fb093e47ac1f6837b203e168c2ff449fa1f60fb41bd85a10bfd0fbe24a847f17c50fb683290fb0c8607e48f592d486f7158c952852d0d86475c75a837a87c716a47e4801722a10f7674b95a7183620421d7c3752a7902f68b183d70819018631c86c3092a510487c93eb0b4e16642d280bd058e0ebcaf4813d204601842a383dd05e60f8c30e93b320490f8e154817123150f7685585e70c3902f624a90f90b4a169c9f594410c72048c80f8e7d017a031c06491eb17aa43fc15f94bd209d0ebe24a90f90b4a16649f594410c721b0c16383af004204f489d8b230a560eecb1880d5276642ac81282f2875f1254a2086390d860e7c04692410cd635fa0aec3ed08fe400409e84a10ec211fc811849f02ba005401380210d864d8c1ee83af07c648cc7ae82c71efe071c0dd89070c6e06ec8f280d907de08dc179827d0bce10d430e43ef996e238c2a3861c87c70f8c1f79362893f005401380210b762b0223fc47f027a1b0c24f83e126c5127e1f6847e891758bc4bc447f805211fc091947088ff128409e86c308fe3c048a38cdd1dc111fe250847f24de44e223fc2f51e810d762cd835c88c3116c82743af875e4d8c7bd84fc842b0854641827a88ab115423f92b51f02118222ac49508aa3ee2028c38f072a0144395446188c2446222ac4a10052005422a904a88ff125482584fd265a13ea233c5c520ed118600a80191a26) (ReplayFast.packedGroup 6 0x204757811f05ea475c617910b11ba3b22003c03b0a8e081c00388b30106021444482b119d2102467c40078ade020c0428e3906421ab435886af19fa0cbc0e08333054a33ec67882db000e32ea01dc085007603ac058808118aa061c69e40eb81d60a720a4c60b0d061b92077c1891d5d03ae05880eb031203bc1918eaf029103be05880eb031200ec0c380851d5e0cbc69b40eb816200ec07586bb0b92020404280ef189a0cbc2a48c4b0f2e13ec828852f0f6903be19180ef02930c8446a40ef8102021417a8c4a81d703ac04180850ae21ab47ca88f681d717241e0803b016203ac0c380ef0dde021469b40ef807602c42e483c101d60624757832e81d702040428c4f0b9a31040758f29189903ae0408085051613540db8c22807702c41038081197200ec8c680eb0496034c0b385491d6e1aec35e86b902920f040bd80ef034606843778c450b9a317a0d0cc6718e6309c26a8aa281df081c0c481a081d7183c97940b1840e02c401d8207016232e404180eb0496093406b802b03c6425c2fa817b078203bc14f8eed0106343c2b8828a853f3bb465c8083053e17343778cf4853f3bb404186ef1a1503be68a8cf70b9a3442075c0b10c1e081c65c80eb0106020414f8c2908c610c407785fd091d0a7e04180810df217c42fe930502f61ed46158c350b9a30ca075c0b10c2e183c10386f90106020433f8e371e723aa461440b181060214681829f01060214616820720e633fc2bf8ce91a0203ac1649305086e02c400c903e8593020c04286d919f50a762f8817a852b0204043808518a2035c239846f243205ec6358217188d0a0613f827d0502067a145c32111ed0a0615f94fc840f18fc97941f38ace3abc08f85848353403447741a3989231fc2e68c7083434bb41634195915a1ac471c416d91aa49f444441078ab6156443240ad9dba207c3c18e411dba207c3ff87e901be53643b388f711f22e4c0b689028003041c2ff82c300a604e495091ad020e024c352805903e61b2c413873300023d6c0ca95db015a3bac7c3883480034a840e383c302321a5c02c817b04a2524437484c50a06054c0ab8d490cce19dc33c83e91aaa350c69f8d4b0516000422f80090342068c0d482e502e6341a0f9d2a1020e024c02c837506fa06546fd92ef1201065602e92ef15d504e601080291bf6521a083d3310df23b5c35e949305820b0c02981630d32333c7bf8107039a15b483a41078d7a1be476b82c102c6162c16181192926140c02c8139020d058e23082e71e3504e616082c300a61be476b86bd0bfa10a4a4982310d32333c7bf810b027e13a40e6863f20ea1c040ca8c1b266a3b9a02cc05901260bd48eb8eaf0d7a046402985f70df217f41d281391dae0b2421494931c9e140c17884df08b613a40e68f7f0b164a7c83a81912b4e041e2fe91db162e46e45864059820e07cc02c825302c60c741034163820e016412981f30662191c36b8163269d081e0b1830683e73b7414081f3082a20a43ca88270fc2207c08395250d3a376402c85590fc64be49a385991242081c1a0428190521e54083804514f23cc4511420785020ac41038a8a850328d4103c50f2475041e6ec8767008a08cc0f381f103ee0a0435286cb103e1fa423c810703ca2d1a083c767008a08cc0f382810d4a1b2c40f87e908f220747258913040e162c99f8107118a2d8a140c767008a08cc0fb81f1122637644e9949b16820c647f08627052905862b6816080b33b7441487951042207c14e848122f6016418e917d0ade0b5c140429d86ee3b7414e881f0fd21a940f383b515222a2c23c86c3093a4cfc54b8f7f0b16015c39382071cb629e21dacedd10521e541da8f3114750ed676e88290f2a1a943168e590b164cfc7988a34853b01140838edd10521e54410881f00b20a041da851505390ed6315862d14f10a7605b8a790a12430c54186ff13110a067eb828080b31a7451d8a911682456402c831d22f6274a140c7e90dae54941198fe103ce25d423c8f31152d041e0228edd103e1a746ec828103e207dc3b3810713a62d0418c93df052b2da40f2c23d17ee40f2083cedd0502079c40f87e9020e149c0f242818ece08ca0f2c73908f216e45a3835f06d2430c5ac81d113b1041e7ff831d218103d62d586c70f3e056c6d181e501ea041c1408047092e497c95a8f8107a2392433e4281820e02dc07a81e5052a291c33786a505010a56355829d050315bc3cf8281193e0ed2140c523052a1b2a083c0b70f3e056c07a81e50c0205d46d1828114ca292435586cb103e20743c18777020e0f742b78c9e87bb02dc6d18281053a2922083c5230d56295c72392eb17f624eca8a81070ec50a063cf80f503ca368c0ad85ab0d8e011c24b925f256a3e041e882810cf90f461cc8e23171252021ccc23d0c723ffc81e883b0c390a063cf8da301ea125c2b585ab0d8e011c0f282810a7640a2140c79f0d8e079407a8da30b56011c0ad90c9092e497c2918f81256a18e449483610c32187c323822d24862b9c7238abc81eb0e6442a81e51b46056c3cf80b701ea0ed48358a6481eb0e641b38519014246dc370851d1b46056c3cf80b701ea463c14040f581ea29d21ccc1e51b46056c3cf80b707322c2455d83dd07a242dc50e43dd8a46368c55d8a7302b62cd4a3d8c572c2e2b921ccce4903ca)) (q (ReplayFast.packedGroup 6 0x2b60b29022810f1a847ce4085862e03fa041c31b01fd0206a9d87f50ff21ffc422895c80ff102c868403f8ae6193c81b403b85ee0022003c007103e05b2003c16d000e02b401d803f200e0dda01fc03f007602b43c187690e7e020404281e700fe068418b80ef029101fe37f8086807f00ec04380ad000e1b1c03f8fff288200fc95582c121d20b746ea403f807602b40f88087207a05c401f82c3010e08f4a0294411ffe01fc44f8cbf0552512a01fc08700fe3d4c80f403b815a1cfc003807f0106020405889130076061c0f881f711b600fc08c812910ba0c640bc403f83ce1e0c08387e9010e001c0c68da3007e48ac1af95b702f506363c181070fd223bc31585b906be04120c3d0e9058e021c003812904b608ca058c0b10f06041c3b48081007622cc8728888820f020c042819481631da40038081010a094c0f3803b11663cfc444403b8f0600ea056c0ad0162041c0c3818d010e18e403f840b135607c40fb94d919b64dc481a81bb172632c4071857b17720a54764861c831b1e0c043807f010602140f881f7201a0794477418781061e0c0438007010a061c119906b0351061e043807f135620bc2b280870c721bb403f89ab01564a340ce41078162244c00340b1810e041c2cc80b1030e22f496f944305460114842418783ce1e0c3b48081010a0c5c0a4c2630562061a083c1070f061da4040814921ca061e04180851126011480688888293020c3c18085117a403402288b2820f1e0c0418085031a249a056c0070d3a02b40a4855d030e041c12988c3062e500a083c76903ce03bc46180830ed2079c07784150f061cfc042900d1166041c0d0cff310b1041e043807f020d061e20a8783030e021c0038083010a094c119906b032b403447c418781061e0c043800700fe021448981f103ee40340f288f882931da4003893704a6079c0778913117d03be0408085062e4fda056c0070f6e052431588290f2a1e0c0418085201a23cc0568fe10ac2401443440ad810e0c5c18c88bf20d621a2043c187015a03bc496862b000e021c04080b7119621542ac8195127a1b3c40f873f0f6e3fcc216887b06be0742077c18701de001a056c187000e03bc0c3800702b602dc46581950d9e207472580ad127a016c4a192db008a240a056c007030e02dc46581950d9e207c39f8ff310f602ac31e80852312404c3448691015906562938006830f001c0c38edd103e1cfc4a68ff303a621ea0c3c0071942001c0ad818702f61b0434e8083010e02140ca85ef124e3b74313881f0c161e0c2c5900d11f2452c49b8fb10aba21cc3f183170ece230a0cac007030e05ec2f788ff010602143c1818da01a011447c4187810e0214306416d9dba001a0a4c087010218ac8304107a89e571446e40ef9dba3fd418140b184a6001e08380ef000e02c445691c70f1a1cfc7f940b181de041c05882f5000e0c6403f8083010a3fcc39e87470e8a3c443f28793201a4cec19d88b311820c741bc8832820f001c7f987450f2605240838887238e001a0a4c0070632020c04080850562052413386df02fe1d143c98f3082931db43c88f30820f041c0f391d70161041e05886bd000e0c64040808505ea17dc2f8817b020e18b42c691f30b65041e0408085113a0ac4131876b0eda1d6c3c8822726d20ce2003c00710ae03bc42c80b1010217dc2f8887302f616343b840ef81de02c40418085020e0c642ad8ff30e7a1d1c7258f11201a05240c3818d032a05b447c41958bee02c20c6c69f222105b637c8d9528f605ec356823d0c7205b20c3c63911de08f437c8d9528f605ec356816da07a3ffc2a0831d219a18720a4c20b0161041e083800701de01fc4d58865036221cc058808728f605ec21385fd10c5041e003885d2696001c0418085201a2172077c0ef0162001c083887b125a0c642b090750ac624f47f986a10e8e1b9431585f71299041e00381070162021c0b68187029221bc2b8920505390526043808506323fcc3a187470ffa05220c3c187016105b6058816d030f189c31285f7124d05b624e80b10d76021c042816d0c16162c34d416d800e041c05880870102201c40287470f7a3fcc2fe886510c611ec21540ef99de02c6003887f1fe61cf4788803b12121d0c3fe87470ab60c640438085008a24c405889510c7603bc4b18627029103be498873d1e2200ec48487430f761db4003887f0632021c040808503621664467862f04d245a412f40b1800e21fc7f9873d1e2200ec484804512621d142ad83190d3e18ac418403b810602148064007800e02c4467803b11ca01fc041808501d624249a5900c81d7159c0b4906928ea1e6411c8cdb0506475488692508163001c18b80830102021445382b106821e343b4878304ce40343178909008a24c201dc007010a229c01d88cf056249f4766856f0ae224246c889468077001c1658083115e4d6c4844007840e001c36b807f03e654d2003c03b05ea00ec0038083010e020462d80ef1a1100ee00382070106021c040832f007622cc46a8317064634346308b85031a021c04286f920b64a7c63a88f91fae23bc481858f0ab2411201dc007065e020c04380810642343463081871ab1001e058832f000e00ec2a3856f040e020c04080eb02da0c84618827525e503ae0418085032a22ca058c0070076151c35e807f0106) (q (ReplayFast.packedGroup 6 0x2f540de802d170e4acc05f40238046033402d814a819b1af41618fc500460b040f880cd0be21c72066c6f905820334069901c819b1af406687c705dd033635e86dd00460b04161805305c6042c066805b08c2137c09685db1dc2445406180d7091e18fc78e4023803617dc01186bd05820b0ca43919100a633147ad86990d7a1be42f886dd02c63eda05ecd051b8e0bec6eb40238116008c0468013011237645ea88eb116e389c0ff81d4813b14ec02d853c80f3563401ecb2f14e2040c571401b807a0bd403c801b017a0afc04e820920963caa04ec01b013a071c06d409d803601e404e80bd290a03ba06dc079013a147c6b28d6b284a0f146b940bd803601e404e80bd2842304a05ec03d05ea02f4795801b00f20274a1280db01df159c22440db838e147a05ec01b00f21ee200dc03d05ea01e404e853b0a7a30440e380bd058e43dc25f8f89003502f6ab5853c807b01e404e90a50e02134416195a71e1e444c0e3883706e218f40948191007901e607785ef01de1b0405e809d01b601e416280550216526425d869b1dd22f8a03cc09d01de036c360883f0262027407780db200e0bd403c82c6826351c416340db82720bd415f80570d8220fc2338293026a036c2b48667244e07fc0988e088273015c360883f08ce175c09c922701b600b2098c05b0a7503be04e813101de17dc00f8078826f4b0c163413580ae064a098c06d01df17fc17a86f904623b8c99840bd813a4ce405e82f501de17fc2dd801f038e01e47d18b2b029901e60e393391e822c747c484c3087201e208ac83f203e5262077c11501de04c480386c10bde5262098c1310bde572a098c0550d82048c25d942b05e62f545f1411581de0b1a07bd07b042d03be05e82f501de1b0463c40ef817a0bd463c80570b8a3e7c2e2809d01de015c7ad81ff2596168c2b48ca30bd903be05e85c501b60afc0f880ef256a2e2a077c14905ea016c29d8f9081b7015c011937f03fe15a432283ee817b02f436091e905de2f5416082130d8250cc2339365027102f605e82ef0d7a036a05ec0bd01b731e416040bd8d7a0bc472791d6813b03bc06d80bd06962ed407b809d17aa04da04ec0bd06962ed404e80db01de04c408a8194826303dc1a58bb5223637e207bc34b013a2ed407b8f7d01ae2f9420082f281ef02741a58bb501ee045606b8be5076e4fea07bc34b2622005401083bb0b2e31a402d817b21d103be05e834b176a03dc6f480ef09de43e207bc0bd01ee176493140f7817a036c09e94f306962ed406581351cf9036e05e834b176a005c011802701b6168c4aa81dd077a1ed41dd8fc11f3e3e0480380c500b615a431e84d281b7009c99c834b176a036c07784ef0d3503be7be80d50285036e0138023002e0d2c5da80db22960e5446e82c105ea4cfc29c40db813a03bc06d81c70ad63b1409484c71efa498c5f28b7681b7009c011801706962ed4938839511ba03dc06d82411a35036e1a58023004e005c1ca88dd24e2190406d809d058e03b4782819111764f841db90eb1dda065207bd41f01ee0bcc076821101be0aea077c01706962ed4a07814d05ea1a6c15f84bb01da007c1ca40db802e0d2c06d83bb07724fac09840db8046031406a8469229e329431b8f80813b027406d85a701de091431040db813a37641a58bb5031a00549bc80db2b9a4c448a48f7d068e3e0a06dd379002a0d2c2cf85992c6231a49d990e8813b0d2c5da80db022a02740c6411581b60d2c5da80ef018a11a4232816b0d36045499f83bc82d7009c00b8dd90b4625540ee91d70bfd045600b85ef1f3e3e0425c863d0dae134a077c01706960eec1dc922f092a04c206dc34b176a036c06283bb077203bc0f8828c81df016c0c6819d19ba316206dc34b176a036c06a832d234a05ac11c818c81b70d2c0d08dd9176a03bc18680db058e419468d8057171631a408a805b0a76132206dc30d060e0d2c6ec8055021a18fc01681f1051a09fc06d83bc8343376417a8eaf07e653f46fd95ca81df376411a80d906962ed46ec8239031a067434d80ef203e03442dd95ca81df00541a582c720ca3b24077963f18d20e4c1db8569117506766ec8149021e419462c418d9bb204de01681359716423205ec0bd00520d5c00c802500562b041aa8be3077e03540a180c500fa3f0c35e85ff1bca14ec10481cb003902f605e8135018a04da09ac0bd026a06345ea82f5176a0674195846908de0684807853883430edc26e94110bfe16f492782c7203e14f20cec0bd031a2f9409bc111077102f609b818d033a03040d9807d0179067609a818d05b62ed40ce81a1214613ea0d0c49d033b04dc1dc843f018a072c05e418d976a06341dc83bd01aa17942ec8d70831b2ed40ce84e909ba0bcc0c683bb01ae3b820cec137026a0bd40ce8195076e17fc00f8e870179067603e80c5032b061c1dd418d89d250442f493b6830f39fc27785e5276d05ee26b859703fd04de0bd8bb51f82213409b8e7e82f717947e04135976a05ec09a85ff077a0eec065837e826b2ed437c85f11dae04d41de417b9cfe17642f28e07271647a40de84ef028505e6636821482db0ca415e869f0d62124c2b88f170a0a08fc8204149a882236a09bc699093a55a2083c9fb146a04dc76a85710d221362077c273174902c636d82f70bfe16ec988838d0a79) (ReplayFast.packedGroup 6 0x1be431f9075042a079c0f48a47058e43dc436855503ce0b1c2d586ad11b21a7c89a8e650c9218ac2d78ab7155a53fc88a8115038e355a03ec1e903ce291c16386ad060e0c247ff822d156e19248798801100e1fdc3ca85d1043e234c37c8d950316264203cc6bb17220b02003c0071f5d010600380ba807b001c3924025800e1dca011c02305ea010404a89130bfe006c0318079007a009429384990d5201f431292c703ce0b1c08c809d243642cc9fa845d1d9d027604a802305ea0104489863f0036018c01e80250a4e1264354807900fa4b1c0f391eb058e09ac29d85ff0d8200cc2aa80a10dda220c9e98679038e084c68b409580f2006c01e849900821b344148795017a00ca03cc0250082006c03c85270dae4fc40229483128901e6022802305ea00f429d804104d6051c6ec852701d6071c00e82328083008c17a801b007a0094597804100f2248c24c85110a7615c40758045136a071c6f38b1106322dfc31390d680f3025424c404180460bd400d803d006629c41588aa500460bd400d8025165e29c43148033056201044da88d30f1a1e2c3f487ff1c964ea44ae80630bde0162020c02305ea006c0128b2f14e218a4019801f00c607a43e6403d8036008c17a8033007a17bc0318079013a010453882b127521fc43ca929a8083008c17a801b013a00f402085ef00c601e4312869f00b62c6c05889b50632046c2af88d6816301046ec80ea813b006c01e802305ea01042f7806300f2163c31292b31bb20094019809d01623cac8de80bf03ce51cc14687051c2e2e1a05fc0630c4a163c1c391bc81633f540f48a670dae09dc4bf409d9bb21b0c02d927b29820b1a03cc01b007a008c17a80410bde018c0128b2f00f22c6402d80b714dd01e642a8045161d0106012801b00460bd404e807903ce006c020806308f21fc43ca858f0c4a008c17a8fd5243e2b8a03cc02305ea006c0128079013b2cbc03ed2ef15c101e601182f50082006c0318025006618942c7807d055a0ac403c8ae314aa3f5431f805b04d609ec10f822515b63efc290809d17cd01e603c921e80fb00f400d807911a63cbc475899d058e302499f407980460bd400d804100c6163c312802500661e343c787e90ffe20842d88edd06be01e402d8b1b0bf63ec495789b4808317bc01ec0250036008c17a85ff008203c412989130082006c01182f50bfe009401981e70b7a00f487d89210d3a028445b93ed2521010601182f50bfe009400d8dd913ce010403e85bd124101f62ff801f038e00cc163825321ee29c459788e7136a345c314855b0cd62e0494840418046279c00d82f50bfe007c0e3803303f2016c135809d1e560982012c02305ea009403e85ff0162010203ec0250b3e4cfa012c023004a01f4360859f18ae4e34068869b02021524184407d804a008c0a3801b09320bd44f385ff2a9a016400f85110a76071c6998d6b1996173426a8d791aee195c71240258036008c17a8033004a01f4a4280bf0932037c2ff81f903ea007c96485110a76071c20940df817e009436080d18b3e553a05fc07d004a008c17a86c3016217fc21e859f0caa02340ed8ac10bda07dc7508186816307f40fa85bd27962b0203ec02500460bd403e82c701621b0c02d80bf0bfe50bc2cc801f1b2d02fe3618639058e53fc2cf963b21f2013413f8451271902c603e8639004a008c17a801b093202fc32a844680fb008c17a801b00fa126405880bf8bfe094c04a40b180fa1b04829407d80821b0c012801b00661e9462b818705423e1c99292fb00fa345a020c6c30036008c17a85ff003e094ca178caf0b3214f479581c71b2e26d4a698b1a804b006c01182f505be009405f80d1197210f47cd907f04a650bc0d38caf0bbe29c499c80b120e219ac02040d180460bd401280bf00b60b1c06885df263217fc00f949c81a3008c31c82f5004a02fc99582990bb64cfa05fc7c103b241fc0468cb9215607dcabf402580460bd401287c1017e32e483f40bf804600943e082e105ea07e42ff85db217a5892012c01b0932008c17082f5004a18e48f582c7017e17fc2ef821306b2407c0688dbb0466025205fc2c7285e16641c880df073a36ea012c0331b8a32e421e8253269e29c45ba86470d5e0ac489a40238582008c02982c2804702fc00d80ef0932008c01980250bfe393c85581f9060e025476e88290f2a02f67988130804b006c05f87c103b2009436085db19d900960468013004200940478dd917aa23ac05e80f706424ed4302891e81df02fc00d86c301de0b0495082c3024a047c3e081d908ce040c0468025011e02f407b9287276a2502081c0bf01de0b040ec82c3023e04940118ac125ae176c2ff40ef8d8602fc01182c301de44a402d82c10bfe07dc2ed942881df0b0c05f801b017a03bc160805303b205ec72740ef803602f416180bf209e04f4160805325ae3d6a05ec033011602346ec8bd511d622dc71382b1017902fe16180bf01de1b0c1768bd5228e008ca0b93a724f604ac4aa85fe817f03bc36182ed17aa0bc409f9147017e008c16082c3024a38ac96b843d0bfe3dfc60484ef23321f0c33386690dae4672077c2c3020603ba098d21f14a9040e0119079299503be00d84990046144406dc53b038e3542066c0452b3d02fe01182c322520b0402985ff03e21b048f482ed0216))))) (q (q (q (ReplayFast.packedGroup 6 0x259a0c9c9f5238e25ba0c8c6c705ed063607a81868313482c7bf418780761b1c9048186807700ec76e88290f2a1a944cb831913f2056c8058f31034a29320c3c187006614a40ad86c7031a0c5c18883190312265a0c6c1870d8e00cc294815b00760c5c188818985ee00cc852818900e627ac5cd8a06831314f45fc4187806614a436386cf104a1d7417b815b030e27e40398189149a069477a418985624e941154187806614a48c7417b8ade065a0bbcfcb037215320b5c9f11a8d059634f820c82c71494019414d8dc643ba0a1d16f0752050c3f340ad970e30240564145804605120a5c1611735006e019801b2555051e1b38032827f07a499941358be60162068c62512b903261938138818f17542e986ef29890226352823d118a4b4405740398c46031c5ea8dd91fde47ac05d8039057e1d3405880890c4a254c47d80d112950226044808b10fa05dc48240398c4647ac5ea80c9004600e42f9909a8073031c0108834805f08cc01781f71bb200e47ff903d063a0cc43238171113d00e676e881f0fd208cc0f384790c5618b435289bf201640844958a250d4a3b744148795103e1cfc8058341064e0c947f89237056600e43a785730fbd00be315862d0dbe1a9476e88290f2a209c3f0881f0e7e08cc4f289811172402c1a08327064a0c74159830706122e940ac802f02fe1d3c29387df08a61622098c05d2ac100ee01d832305961e7c0ad86ab0d960cc440f88290c8e1e54098833924b6552c18c8ccd13a504c63c191c712e60ac44c389d318ae08b4a3d8e43134500ee165879f0b921aac0ad86c70d9620744148e4b0f2a471c544823312e631b401d411dabbe2cca057c63f061a0b1c13d827f0572062402280ae81e7008c01f40f1838232dc9a940a586224f92042c5670c8a02ac2038373089501e608d91f080c700cc01190a500e64c0c1978bf08067008c08e8033156a0c8c09a80630d3e01e401980f10c5633bc586407980660294078962f25e626c2019c13f004602143fa803301e654ec03c8319132103ce042878d004604fc0798999156d01e607885f700c6021442080330fea008c0988649169e54ec847831d00f102163ff8023027e03cc04280a501e217dc031858d028e1b849fa814b0c921824971822d0535052e18c89b2828f03c42fb80630d3e1be4079808502621f8ca6c889082872104a59413f814a4bcc07841398ae6010208bc62b107903ce0198085026217240788023026a018c2c681390df209bc197814303ce03cc102813f153903ce0118c6d014a045c07982bf1f1e2f8464d81511b71050e01180f1010a09bc19786f91b2a04e401985c9014a3e9c0a18205022e0b1c0798b910d76051c156940717c20cfc36d8db8828f50b413d804d19ce08ec61d94270cfd050e011832f00661634042813101e22a7403c813f8622467c31594d9155904e6011831d1ffe3d1a042c0f10bee03c4019813100c602140118a4706460714537869f014a04e444a8a65114a4bcc4bf413981e21be40118a47014a39844bf91c70f16392c54441358bee03c2098c55501e21be437680a581e21bac2fb926b0c66018c08e80bb0066029409a8131155a2c3c12c8b0c826b00cc07880bb023a17dc031869f0c46029409a8c1f156904d6052803301e217dc0428062814b00cc05280f10176047431f86330c46291c536808114dd04c601981310c7e1bac078926b0bee15742b081350272081409f800914ce410c5c8413f806603c42fb875f00c504e608e80f1162e2ac44d8413581e202ec5578ab1132104c607880a5017652da08ec5f101e1029605280f10dd641d2052c6330dd603c49358033023a018c34f8dc50c4602ec7a3832f026a204c09887ed027202941588a65278229ba09cc0f101761bac9359043056e2e440e38d46826b03c405d8de7056e0282098c11d00c61a7c6e286231cc90476375924901e102961588a66813f027c0528fff065640f4236816506c1040e2b7811c8203008c0ad40f181e2040c0118100822b58a41a440e78512039c020403b840a00ea078c103050a244c011801f1dba20a43ca8f3101e1040e0818a71004600cc55c82b101f25164323878d0f060454571867d1d9a2e84116934f165d045608a89b5020629c40198023157251643c687690562011458892b92b1504560818a710066008c55c94590f1a007c031867d28a20114793930c8207040c5888023157204544da8319238e1e348fb80bf00c5045601181d3115e19f2081c045017e008c33e410181ea018a07bc3a315b101468fd8050816b20fcb0640998a064004a34403f812627fc19185f903a602fc4f7803f065e283404c8a430b320dac7968bed016a318c0e48c38807f02fc0e985f9050a011495585c513de4a2c4bc9253144e47745f68beb0c5e28c40828119038e459201ec6c910521e5441387e102b6180407b93e7149e25ec4c2803f040600f207bc323040a549477a40f1948e471c4bf403d8a46156c87091970b123cc48c1863101ce22ac01e40ef8bee0ac407c80dd13360c7498183091e6205643c6873f243a011456140df8a0214d2068c64925d102fe2fc80230bee0d0a05ec1ef04660e2c2b390a72b2e241a05dc5fd004502c62f98022813b559452c40958bf2008a03ed4852672171a03cc1e700f207a452381e70b9201f47a38a9d0622) (ReplayFast.packedGroup 6 0x3b7440f83a72ace15b43e587e90dc6049416394730232047c255849124ae2f8a092c97d03ce11e45c195628007000c76e881f0262260c1d380452ac1000e00182c7030a1b840f3803d23da04d2001c185024a45ec16e811f057e000c36b4125824a061437085ab0582079c0ff81dd03b22e948f6830f00b20c74360922f20f247a42778e50830b056c3cf9535030a2912098c6e10b5600f40028edd103e1fa4098900728ae53020c7c62b1ba5061616580f482e72e1c99f41058a32160a056c363006502666b78e32810f0b2c0d5809280fb02b403e8b610ae204141918ad5063a021cb0589d706320c1c1848023147e05640b98119013201e45ca8b57056200140c28a9482e748dc3a387e5267501f6082832315aa0c74361849d010e275c4a980eb060e0c24011909f02b201f48188ea3273901f6011808713ae254c08c811b058e2d5c906807c820b021cb0589d70632254c19d878d0f161cfc7258f1716c203acb17819d273a15bc2b18ba3038e05640be8b7902320bdc962802281d701148e195052c5a08f481e81f103ee2fda056cb03015a26b45b040ad9606063c581808713ae487c3c680ad1f6205cc5ab40ad810e275c58190ed243e1e343e583190dbe02b45a2804716ae0ad40aa841f20a902b658190ed010e275c90f878b1c961e343c183190aca07bc5b680ad0d16041437a91cd201902b672082ff0c06056478f86f6810f02b404340cd81d622ba043c0cd168a28fc2b38a952a0a063c18b82b1160605a4834917b084a0c74803833916ae1e5404340cd819a02b60568192819b2a5424080cd16050646a209620831f033454a4157a6e608dc7ec40ad815a0ebc050939d031e2c0c0cb921f014a1e4c8e187e1075e1b0c24e8b5712a653242b78df728ea0e7a056c3af0142063c58181970d8602b40c880ab28ea487c15a878d0f1605543c18e4b08ee127499f8afd02ae337c0ee8296831f02b40c8818f075e41ac9ce80a11dde01148e1418f831e02b40c886d70e1a2d14a828559033b0cec7778c5d0f15065e0568ad5032e2c0c0c78eca832f02b42b38195893a3b2c2b7854d02b24d6a056c317152a0ebc5ab8311160651d40c786e30322254ca6482b50fba21e43e586890d62468c2558ad5015a046468d8ac0832706445b085711e2e212442387950fc214447604191863a45ec876418f8ade15c46c88b60830b08f48e1816913ae061456a876f2a2e2d84023939c830b05a45a2823d2386275c0b8830502de05645b68239046a254c0118485030a4e742b19445008e063c4b08b61038e024c1ba857116fa2dec20b9204830b0c649ef8819206221043f9811912ba0b1c049817783ee3f3a082cb6d05f2571c11681050622487c6e789ad0f1a180c5b087e3273a05ce189805b15a90416b0580a10ab20ebc5a28b6103be439a066c321062e094451f82b122b225a43c6878b16c21e0c72580cd168a04140b98b8d0fc6275c050952f012e4a820b9c321147e45640668b450f16392c3c68783056225a45b08251257a055e24e9371206a05642b78c52820b0c8417c86810d0a4e7437a8e41092a15bc81a95c6819b1e2c725878d0f061e5419083170c5e156404387e316ae1a0434286f528aa4d1204bc02305ed01de0f880ec80eb0b0c0c2890e80cf362c0b5404d98260fec019403d804600f2020c6c728d2071c29b8edd104e1f8439980a10b1206b422994a301ce35143359326803b1a7c2d580052bf618f4020856f0142071c75c8cb128d235746a890d716422e5431682ad250223f42278bcb044608946998d2305be0072020c4872bf61a7c00294690142071c6b98d770082013447e8eee809b159446680050c4a18b4ad09281206a102c4dc84a513763252020c005014251a4afd869f082a0f0c01b928100821894ad090351b7626e42528d1b0199010622987e31dde1cbc3c681ad29460d0414482b3008100de34f8e78800b17f44d48f5f08060df408280051dca01345d180451c5200da026c0451fa600de0ad82f7012d0016243804d0c8a4dac03b837d1dca15a40b98df302ee14c428180a924b211f412884a7082a0f0c6e881230232536402280cd0cf2071c0e781f126e642ac0c88edd104e1ccc1658005006e345c0ab8d4300ea1c3c3cd874b00ce07ac68f4191838e345c50689ad14710636370818282e70134322856906fa496408284971e9a075a026c18d1ebe100c1be81052bb6013402285691dca17e409482bf146e3d6c0b982ea831b0114aed837d020a3b948038eeb22121162021c5112355001668e8bc31a8200146954037806e010c5db417786fa15a477283e5264105ce24b8eb902ee2e8c9c8817282231a6456041018c7237647ff823d04ba238cacd407d8d8641341bd84951efd00f60c6825303fa040431a85990d8e00cc01e85c51df617bc088807d1cd60bdc0e395a680fb00cc17b807d0e0104462e280332a9a55f43da83b31afa0444334904b057e43dc2929122807b065c0c88101031a244c2d586c70066007c2f782a70d4a3b74294800910521e540ca819328b200f20cac6c7031a007c48993e7020217bc76e88290f2a06441538009014200cc29486a5032e16ac7f08193007a18bc0ca4197831a040412986c7003e17bc63c907c832b3cc45244193831a244c3638033003e4f44a9485292436064c31789df238e)) (q (ReplayFast.packedGroup 6 0x401c5798527058e0f7ca64811915f6054c2b7849d01d90276000809c814f02f405381d106a200140b38a50814f02f40f885270ace431c0fb8cdb0142029c07d81f703e22e241a68f5d016e53f2053c0bd0c7e44b433b80a1017a18fc0f8815b01ea149c2b390c703ee336c363847d22c200b405380fb943e4bd207acf75049e27a2073c1292a5e57f205ec03d0dae000476e881f103a392c0738005289202f2073c0e71dba207c36b80010d3a0284a2487e281cf1b5c00092ef01932c043148a5c817b000434e8fd70fc602761c4946e8007022400086a5019225cc05e8a210ab2027418c8fe12016279431380028193149c04e8001204e15bc2b88d91146502f6022809d800202249778a06811317e401e402f8ade52a2001d1b314790006017849701ea0224315802f013a000c2d58edd00b6207c3f492610466079c2d988c90b1602f47fd8000817b00bc044862b1dba207c3f49261013a08cc0f385b906be55aa044cedd10521e5490f809d005e16ac3638003008e02245738edd104e1f8440f87e90ae2143c76f899f08ba2bac2c681d110a6401a044c089013a00bc2d586c70006011c05e80c914b645f2064c09d005e16ac3638003008e02f42938edd104e1f8440f87e9063a0c24064847903ce05a411940c9967a15c476f90bf137d02f60018dd91dba209c3f0881f0ffe00bc04e83fd01920c7418483070a8e08b411c8feb017a00f459e802926760d444df40c99dba207c3f4802f013a000c064908308f20d7c0f381d1046503268608b3c817b407ca3b819081130274017800301123ffc18e83310c8e4cac6ec80fb03ca4834119408980062e6c3cf402f81ea3b7440e8e4b103e1fa441080030d3a02f40f384790192039c017862b0142202448d83190112271a017c0e7013a03244db83190d4a3b7441487950b56487c738802f15c9039e064803d078602f400181f103ee3b7440f87e903ce11e404e818f01ce040c43381e50261040e01e83c31dba207c04e85ab06323ec4017810281cf26fc49580e6826349a4081c8290f2a039c90f88ec81cf0c644148795104e1f8428c8edf26820cec1a08453035a039a064cedd103e1fa405e81e70192063c00181f708f2209c3f0809d02624bbca64810315d904c605e800303ee07c40648edd0243209c3f085cb0ade5322088c6c30222043e1cf811f0203059c81140c99dba207c3f480bd03ce11e400180c90dc20c44080876715ed04060018edd103e1fa405e81e7119216cc2c588f503e207dc40e8e4b0112099457a40c9807a0f0c76e881f104e1f8404e80a123ee3cec4928527143a0acc15785891dea032441c40bd800602741198fa71dba207c16394731c2e046406680bd074e028476e881f0f96027429384ab09224fa441387e125de2b9ca6486c328da15bc1cf80ed825e03b498f40bd813a000c11982c702323e9c06692ef014208cc7d38edd104e1f84293946d10724124097856f15e24c7c24e80bd01db469c82840e58ad2496469040e3877a39d49c640d78c8a3764a3d823d04ba04048569631080a195c2418474813b000c322803d013a121c7a640a7803200ac1a9835b009a2b0429b409d80063b7440f87e901ae11e40f382c70ffe18942c7908306be4abc01e800501da0274053864501c62444054802d021e2e7c1fe8feb045a297a071cedd103e1fa423c81e721060d7c01e87ff0006121c057822d21e63fac32383fd2c56039206bc045000600f40028da3013a029c06b8077024202a4016813101c610d4163810f173d04c601e8da3013a029c0018edd103e035c090800500ee02a401684870142024439f88210c8a1a742b284a50886556c2018809026204ec09c85eb02b205fca7d89a48273151c811857a8263028476e88270fc2207c39f8119272206342b7852722ba271a090c09d000600f40028da3014e035c03b86451222038c2b28645090e1132071c1e71dba20a43ca881f0f961fa41af85b50b72149c34686df0952487c57b40d7a9fa0584a3a86f1016f02ac2b681f1057e12b40cf8f691dfa439a053c0031dba207c3f486451bb247ac0f3847925de241204ec03d090e3a7400181ef007a0dcc1c080031b4601142b2840b013a431c303865f0aca336c9b8903501c60fc47ee8eb90d2a035c77082f2813b08ec68c40659dba207472583312bb23b62001c121000616ac0328edd104e20a405b87e10f2a00f402e83c3013a22c44f08a570d4a00141a0833b14b20a2415983270a324d0409c9308813b000ca7d4065816e0194090809d11fe000c34e80a10fc6189456940658262117404e88ff0fd216ac7eb80b7014e0d7c03240a7a10648f204ec09d016e23fc090800325de47dc52b409d824218cc76e881d1c9623fc3e58185090e001404e92e92bb2303a04ec0a10ada184c05b8a590a32029c74e835f0139061601180f4824f392c147412181ea02dc0c28193014215642ad819701f703ec1388121024e1b0caf44197826226020c9c5ab0006064c0cb8045005d065e0018e3f22f5064e0018fe0830b16ac00181851fc201147eb41858dae02840988edd103e1fa4119888d247104d608d82e88263001401e41258be600f2001cedd103e00f409886e30dc2000c4be8861074e559c290812520ce54cc1af863d090e502c1fe8edb1d3a558a092c13100062184290897d030a) (q (ReplayFast.packedGroup 6 0x1a60438069033e074c0438069031e0114067819f024217e44d68103034a0216011810880d302fc0428121010e06cc2b28045019e487c4d6878d0f26040c39f87e1093a01a40d38f08810b04740438623020a159c78981b3008a02ac067802315fa02142439475135a0a0466f810303c64cfa08ec109010e1b7c370811d03b204842b388af1e26033c03e816d032a040a0ecc109010e51840dc81a5036302fc0d941a5a8c215bc0229095019e056416c4087823a1a840d281a303621b943a381211f621e34b17921f063a021c06741a5834a03b408e86a10142075c067917b063a223c00341d7862e1f8c3c69019000d0696050811d03ae033c19081a50d423bba0ebc1050199075604a8108810f0484184815900d20ba2000c001010d01f6000807c81d7000407540638002018a00ec001003903ce00080f281ef000407b40ef800203ba01fc001007d07460008d8c839f0004b0341cd8002122a034c00100d1072e00089488127000404941c9800223f20dec0011b9106ee000927483730004ad041b38002470a0d8c0012c2106be00094e8835b0004afd41ab800256d20d4c0010bf5069e0009408834b0004aeb41a3800256fa0d0c0012b79067e00092bc833b00046374197800254120c9c001260506460008e3a831f0004925418d8002484a0c3c00112650616000888082ff00045a8417780022b3a0b9c00115fd05860008b3882b700045614157800229f20a6c001167d04f60008b4a827700044974139800225e2098c00113810496000898c824300044ee411d80022d72084c00115b104160008964820700045b340fd80022b2a07dc001115103d60008a8681db000454d40e780022342067c001160d03260008aee817b000453140b780022aaa053c00115f10276000890a8133000452940898002269a03bc001141901be0008a2680cb0004547405d800228e202cc00113dd012600089d0807b00044cd403b800228c201cc0011391001e0008a42800718dc21790628003000c48980590dd200e4001803b000e0004391803d0a4e0174367881f0f96019402482c7023236f49144065807a149c367803b00ba00e4001800703ee07c4090405d800202da02cc0390006001c31c912c809318e489680418ace565c853890702ad000e01c81d31dba20a43ca803b000600040208f3114b901060038527035e000401d9449007a3b7440f869d01421f8c020862f25de2972020c03b00024bbc574403d80721b1c073803c80771b1c01c8f1300723764003906b007609142b381692b8a1094a80403ba0d200e60208233009207c401c8007007637640f2403b800201040248913241e08cc0f8803b00723b7441387e1104200f4003869d2a96202402c82bf038e017429385830b1215bc7b08cdb00ca1b0c1cf813d2b29019623b8001241e160c2b786c70a6e324c08e841f0832359404c834d072d0176363805b2bf90166024800700b2455c75a8dfa80b300ec0928059039a333a02cc03b0d8e4cfc29381c7021101260208edd10521e540018001011201747988a768083001c000803d000a17e476e88270fc201044e1933b0fbe00bc5a6404180ca00f400280a1082a3b7441387e107860414017804080770224000803a807351d40fb8232800f022401e8007013a00e40028fd7009200042c04049800e0274000925a8073027401c80070142000442f4039800e000476e88290f2a3f5c022921f0191001e04e8001000e00e45aa815b00b62d7c2b883848073001c0008edd10521e5401c921f160100e604e8001000e275428c863f1dba209c3f0881f0e7e20a40228233168607c418c833d21864d0477a823508460c746d0911c800f056c02480a700b20274053804900b600e418e83310c9a3b7440e8e4b1db215d42ad88270fc21ccc40f800300021a7401e83c30a4e449caa581c71f0e01dc7f093df1cda1624a51834f0c062eec03780068073027405380490ab63b744148795103e000434e805900b61274aa58fe127be00f401c807721f2149c89388390ade301c05e921f15d102f63618565279253742d486b705e501662938edd10521e5441387e1000248ec90f8afa8093012404e80a702b60114119855b1dba209c3f0881f20921f7c29380590ade2c7c361849d267e11dc73b80bd063a4c1a05ecdd90c7e0c24183817120de19fc374854b02ee46d2024c0a702b63b7441387e10c8e490c293804908ee2c7a02cc0010d3a123459d40498c8e0cc418e8307013a01141198ec920de08d411c822d061205c40b78dd91dba207472588250ff2207c3ff86a50d8e071c02480d90cb617fc02c83c312ba164430685cf0c4e115a024c0fd0fb201247e740a79dba20943fc809d000600040538187132e54ec70540a7813a000405391bb017a01144d140bda3761b8476e881d1c96207c3c1800125b64ba41908c0f1396180c8e68300814f000404e8edd103a392c05389a307120e0a053cedd103a392c40f87ff000225744e980a71fc2011490740a79dba209c3f086a50002029c98489c300b6149c0a689ca814f000443a856f0ae2272c0228233007a07dc1d8913b02e5027605e8767007a02f400080a7013a001405580cf0ada121c95f811906be3b7440f87cb24ce02de9778af2813b029c000815b1dba20744138e4b0e661f8404e92ef16022ba435286271e42) (ReplayFast.packedGroup 6 0x16e01181ab006a001c3248081022900d60038045273a067c40980351031011ea3c85b3013e055a00fc1fb000d003e00780a3075e042c00f80fb00b60bdc0e380470ad201b47448f89177e048c090810d1a96352427480c28147042c00f80fb092a028ca5f406d81f6058c6a8401f803e01b40f6801f821603ec007801f0172016c24a85bd0b8a1314a08812b85ee071c6a48d4b029604f409183f5177d048e17b81c71a9d042e02d800f255502e602d84950dd6130c25f81230216398c05c859d215e407a085c12300b6361c97b80fb001e042a091c0fb097e40bc26186eb0b8e12fc2b582bf214a071ca07410b857e018c07940fb8bf217cc007852b1d8a0dec0d5800f0a563b14022807d01261634002837b032e3aac295849506be03b62b184c4809b01147a1400f8bfa17c4296805b0d76042c2108495001e0d2c07d8f76801f14b402d86bb0216108487b812302563b0c24a92470efe1bac3748ee3057e3f0c416800f01da4c8c026410b832217c408541918a5a412c2fb86bb00b612541bd83e1258608ba085c52d22d6412c2fb86bb00b6115207dc0d50eaa4532076d1eb265e00b202dc0950d86016c24a810b0256064403e805b004654bc24a86c3021604ac0c881ab0d3e125402d86c30216008ca97812b024606440228005032e206472587f3033203ec0ca8be301d903ee011952f092a016c361810b02560644022812301f643e20cccdd911160e7c049895d000d03b6049869f2a5e011440487eb01da32741af916e832b37645ea81bc81f74fac1b0809301f603fc07341919efe475a0a9c73102a504de1908f6e82171b0c02d8495004604dca9e40ed8ace042c0d6869f0ac615940b48161032218ac07641698aca158c049855502d204ec037813101fe1ab41908dcf243e19443c6878b0f261cfc3e58e4b0fc21bd42ba811b03060bf482a8dc3163d05a61678092821706b404985630aca029c16780c881d3081404940d981b2063431986d681b305a46ec8567031a1b5c07480d9081e32b42a884732c2903a69ac830c81b3159c0c686d72b86549c06c819b0332525449f802d061a37dc252810b15ba32c40e0855101d2185c97e84e32896503a06cc56701b232b40da8f6681b3063436b85672b86549c06c80c1032a24fc016929d1f5237dc252861721f238920cad3bd28e5036693680d8831b05a400d830882df15e42bb894e8197035406280cb25b103c62b1854a8187071c17b940f0982083a02ac5110ae20c8c12a4029881615946c485510a96009c9bb40158052006400a928500aa530a014c599093a43e49e58029018603c4208929d061205c401682452a7103c601480c10b32127487c80f102e23fda078d3cb1f360914016849d0b3243e42fb8093007e166424e90f90bee35f432380bf1e261ab4078839b022a08140e185d4822b17dc0d580ef013103c62fb835d0b8a4aaa014c0290cae103c6be40298b32127487c82a7279600a4078818d02de04520c6c49d061a076c121802d01b21044922855281e312749e5942f19ae527c494824301b205bc2bc8552805317e42cc849d21f217dc014957d01e100fe2fb803e81e305c4184830d26a603c4a768ba30a7900ce1ec803282970f140194143879600ca09ec3c9006504861e68032823b0f3c019410d87a600ca038c071006504261ea803280e701cc0194105878e00ca081c3d7006503ae1d0803281cb143401940d78a2e00ca068c3111f6502be2ad80ae819b18f47e340af8632060a054c0230325027e0f4806e808b0634022818d014200140d780230626156c01e408f80363ffa043c08928c202da030c6a115a22a445a083170646377a018c3650065006e0228087006202fc03e801b063a01846ec9441015e07c40a481e7000e0f6c04993cd1115018600d863f1bb203340304031803618fc0478dd9065a00c47b182b9120e2ee4207861c8063006c0438031011e0c346ec863f013e3a4c0278c0502e2199c6bf408f8036021c018929d011e41ac8e48e92811f006c31f808e806318fc00290ad01a2035c1cc814b0062023e12495388063511c04780a9086a00b4072810d0061034631f82b91ff1021e6ec80cd0036011418e863f00c202bc0fc939d00fa07c40fb830d1bb202845fb80eb279a001c04380ed1f9e0da40a1809280c30a6c030401b8036033e05f807c810f58bc098401b847a001c067906f063a021c00d40cf808a034411e8305054208b431f8023066a465405f81c1266e2e8c06786e90a9e46a42a640edac5e00e2068c23d000e0c7405f807d010f021c2f98092819f001c03e867f0c8e3d648c985f30351021e1ed86490d5a079c823822d015d0216068809280d318ac03e404d8cfe11c4026405da0220172003c007017e01a4043813c80d301a40038415008e040c03e862b0d3e021409081a30ac21f8c3ee933a810b01a42b58007010a0d443cc89ad019d02162ac80330046143423d810906463d42003c1050242001c0ca8068800f0214082812101da04f40038162810b041409080ed010a04f42b0811d0066001e2fc800700fa0ac4729408580d200140828085024106560028085810a51840d281b8823b0c5c463847b0d3e055403e832303a90416789819f01da041436b80ce820b021c09e8f1300fa1a7c2ac81d6810f01a40028045019e01a401183130211)))) (q (q (ReplayFast.packedGroup 6 0x4a42009c013048e028400880130052024c020804300fa3c4c2cc8021003600fa021c6a110261fb431e85ab22de010c1af82008083024c0508011002600a435087e30f1a18f4020807d0086121c023835f1d35011e05080290b1a00447a181e70a361a4c3df404380fa051caee40418bf23cc40794029835603640ce4013805206ac0098011008203d40e782b1007211ac0598ef916e501060148013002201140d586a10fc61e3401c8021007b487c05e4039808a479a014c02903a64e72014c0d9033a028400880130fc61e3406c801d1e6202f200ec0110149004e008803b00de1a842ae801301b2029403b401380761a84008801303920732009c1390076004402c8317002a0172008c0110026065c0c7801d0c5e03d401081d3009e019405e8599062a127487c80988043036400a812500f2019200ec01102c2004c0c781970bf2008c0ad8721062a053400a80c8802700440d88011003200740098028803b061c9e580688027004c0ba80110c461b8400e80bf00fa18ac0b08321017e01f400c806f067642443c6878f0f1605343c1877b1c961274010809302d24bc4356908f02b61bd432386c30ade4cac16381810a9900862cf8c5721f208b49c9815a803b004c00886230dc207e403e862b02c20c840f881f7067642443c6878b029a1e0c725828f2afe1b84008862b06420cec3c58e4b0f1a1cfc3f481610276079c12886df01261ab484785b50dea194408d836d0aea0bf40c18b9d02a9004e311801d011a004c0108185171e35fc2b38664803b004400e80bf00fa18ac0b081310642159c6ca80412122053200ec039002200f400e8130807b004401e801d02c2424c0a6403d803a056c361849d03ee043a01cc0110dbe188c370801d00de061c0b08131017e1ac42b38c7500fa05b40a6804103e207dc6fe82bd063e1b8402340298192007631580ce802300a403e8625000e007400880390bfe44542b686550ea23e2433c805108f900e601e802900fa18940038043007203f4a30876f0ade52a40bf4043808600f400e802900fa189400381470092095c7cb8c7b109200bca6d4049800e03dc36f8c7b0fa62124254817b29b500f600e80228023010c00e802900fa1894003862d0dbe03d498b814708164e34049858d0d5a00f4008806505f2008c024403d857a00f2021c02900fa18b402180f5017a005402b806480870074011801d003200a403e8625000e159420580430112445405590d1250e0334336875100a1010e00c80a7003a035c05b802900fa1894003804d005e165200ec01d005201f43168055017a010c4d6806480ab00a403e862d003a03d4021805500c9015e03e862d00ab0364027c0790249013600c817300f2029a00ec043005201f431280070032121c03f85370039010e014807d0c4a001c026804300320cbc2f984870c4605e42b294a90af2184c0278577120e196411b82aa809f102ca54941d02dd0136021802900fa189400385f3012618b400a80bd0093072c04c8059057a08140178a128087010c014807d0c5a039c24386c30c4a001c1d68623093a3a6c34d92c30702169c1b0950102b9010e014807d0c4a07bc003402983a600a42fc8023017e00540218193017e1b840038629017a016404c86b1057a17bc023c0e9295d010e2cc801a805300a40038629007f17e401180bf013203d43908064807b008c04c40298bf214cc7cb80bf005217e43008023296e17bc01f80932a9a00f46df820501ed00f62fc80231e26166431186e101d601940778647183900a62fc85331f2e02fcadd80e3004617bc0c982a7007e0cbc0498db91c2a08140758176803712740144019817e023c00f801b0612056403e80070b1e18940c68045003200f408c82c703ce0c648cf403d80fa189434f90308033006c1848171060e08b4003830b00fa00f424e8019058e079c0fb8c21110a024a00cc01b060e08e4021801903ee0b0417b802321f217cc2d44043831a04b201ec18d00360c24312869f009215c4a348039008a435c0db8537038e42448af8337023213346a28e8b058d007e24b800f017e01f404780070c4a006c185869f031a0114184815902e2007c08c803d0dca1d1c0be8043009100f60c69441001e011402383190ae201542888583007a1f743ed8be30ffe392c042401f80360c2c1838239061205c4a20802d0ac6125c05f807d011e001c2c78625031a011426582c706be24a41ba81e701e2008c2db801f0ade1f9c42d83190079011e18c8048802b036400a4035812202ba00ac035002a17bc2f98c5700461ea200ac035002a06ac03e8093008a011c09c80ff0249011e01a800f008e511c38e939d00fa024c022804d058e046402786ad00ae0cec3c6878b0e7e392c91b86f502b2159420590ce80af003c18e8323061202640ac86c305e605f49b6812f02a61d02027c2c7023218b4022883101061d140e6902102f90136023944700fa024c0f381ff00ae013c026805b00fa18b4049858d008a467a02dc0f5028e121c2058444809b1634022804d0c5a03d42da87ef0fe21d143ca833b063a0c240ac8134808f024c02281ab032e01f42c6939d10261fb4023803b01fe03d201ac05b0582025c2f9803480b7001c01a85ef00fa06ac02281e7169d00d60d5800f012600d42fc81ab012600d4003802301e6016c31481c50131) (ReplayFast.packedGroup 6 0x2b1c358832306320034a5782bd15e5008605d8000803f004c00dc0010bee28aa009c0010df21a7c18c80bb038e006c00f85fd002200340118fb517823654b17833b0c561e3c3bd801300e627da009c00106323b2c00985f1005e2cd450e92f115c9007e000801b01761be434f8ac52a2e18aca6c8b3080370c6400d8a29003e29fa00dc00101761a7c18c85fd00360034a8b80a51541007e9019292803716ac31692b12b66292c0178eca80271a7ca8b862b0c4a159459b4009800202ec00085fd000217c4011801300222fc400680210036086c00480291bda007c00780a1005a37ac084810d1be219ec0259609141100b6009802300222fc40148ded003e003c00d821b001a3ddc7aa911300cd00a600d821b0012008c009801117e20034010811d024237c433d804b14120c44083800f01420552010c01b0026172410d8009000e00440118bf10042007c0149342803f498c9c2801f1bd5008600980070046172400d821b001200849a1801117e200b46f8810d1bd63eec8898d46805b0004009801b0b92086c0048007004600849a186f90bee003c008800d1cce19ec3388deb00962eb40b58e61038d0086009801117e217240148f791bd604340104029802600445f88ded024200863348df08037000400d802080470034197402180263da46a3401f821a37c2009c001017600042fb80010032007c000800700220064a0989f10df2004c00790b11f6a051c0398bf3071e18f4730880b2b9e071c08d8b968027172400380110032504c4f88021002601cc1df8bbf25423a1a010caa30d6603942e48a0b0b1a02847da8147092612a43e787ed0f561fe42da80330442309200fc5f1154d006600c8000803b007400f8bff0212385200fc105027a300a00ece0f17fa0474706401b865e00662fe800c802b17c400040138022008c4f88a0b00e62fd2006c0010be2000400986db05860b046ec800d1562005400c800100261b546ca8c750dad0066029818b1d1e30ec29a40158002004c36d82c3001a047c55880231b0e0b0436886d51bb21a6c73b8cc50b7a3ab47e18d950a7e037a006c00100261b6c16082c300a61b4436a8023002a006434d8f7f04de365475284bf0019006634c84b72851005600086db05820b0c02986d10daa170c2de86ed0d3612cca1440138046361c0008013028a1b4c1a285f1093a4532009c011281e000401180751562071a008d0f7290a0b1a002c0010bfa004426180050585004600086e907d603b2002c0010da60012005c5f70001001e2fe8000800b000400786e907cd00060028007000217e404a800f05ee0824010400780020a44002c00500fa000400780070c56065c0a68019135a0322003c07d0d3e002c00c8007035a01143f187dd014a00ea003c00b0082001a005c001000a01f434f800f002a03640ce80111a76004c00590d68023005400f80d9000a007400d8321000e01f41fb80110125007e00a80d9033a01f434f86e50f2a01f434f80a51e6201da00ac07d0d3e06ac02287e30fba0004007801500ca4cec092401580fa1a7c0d580450fc61f74000800f007206ea003c0070002007c24b8563000a003c01192ab2596062426286fd0d89001e0028007007e02a401a40138ab2055a003c03f0c7e00040078023000e07440434007804606b4022800500fa000400780070c560534098876f02b5001e002807d0d3e204c00a87ed0062420c00383110d3e1b9440c8eab0f0e049a002c03d008a0004002856900fa125c009801f0356008c6ec92ab03ce4644a43920b005a511c5a78006802701f434f803d008a06b400980070c4a204c3f6858f0002001405484970ad2003c01181cd1d7a21c40148e5f2106022c2b7800b06be403c6e8877f1cea04aa009c001000a004c2ff403d8002001401e4041800243240948d1b029215ac1a8815f02ce495201fc001007b4a8400781448023000480380e1290e1b04008403b8002003c0b9933b011100d601a804502ca01f201ac19700fa1a7c0ab88a5024900a600084970ad21a7c5d185510ade102c72f8625000d0086000800f01b500762ac80c880270d1c009401b8ab201ba00ac001001e05340ad90410191004e2b4800f092e102c815840b201d004600083510935002e2b88064800300440098019017e01f49ce8015014e000402281ad011220c43a2800b06be051c1b480c90236121c2b28035257d002e00888130fda1f8c3c6916f0126471c05880b68003004c00c8015014e02fc03e80110ace028400d80c906d2000404e807d28ea146c005849d21f2162c00e87ef0fa21f842588583023215bc68d81010a96044413c401da8ea45bc2db809303ce385c5f1401b8032027400e81930046121c23e90d106be0dcca7e801b001705cc0e8800b1d76532200dc40b093a1b0c00d401d8156006404e863f212205cc24e800100461b0c24380b508fa4344a7e81ef00370a5c0f882bf02022e22000c01900ee02dc17b80010be6018a00ac013017e4e74050801c802700a400880a1002603d435087e30f1a00f406c8015024a40440324013814200a4008801300761a8400d80d9002a017409c401b826e01da009c0290026028400891e70d424e7400d809501f9006e07c85ef0341004e0508029002603d401d801b0d021a149ce85f9004617bc07e80930646214200dc03b0022)) (q (ReplayFast.packedGroup 6 0x1402080130006003a00bc00d0042005c00e800b0052006c013804f006e163435a800308663c1ca354029801a008402686ad00061bcc0118841005a00d401f87e9006245ba00ec017001a0044010800b008e00744f8804b00e6035c01d8c0c803b002c023805100220084014802f028e2ff401d801d1c1e040c01c867b1f82376c0158223043236da017c023008e01440088021157e01cc0568bfc8053002c010804f007600ba00bc00d00422a9c00b802913f62824511800b0d42002435883110aba045c51d40178042003455380510022010c0058073002e011c02a8bfc808700840068aa700a200440058047008601cc5fe4043815a014a002c005008500e6002803880970014025403f800a00fa01ec0050079015e00280a08037001400d402f800a00ba020c00500810156002915a80a70014a89404f800a2eb2026c0051f6901160229114809301147304047800a0e3a01bc005143900d60028aba806700140264013800a004a016c005158d00a60028a2c804f00144fb402380060814191917729a2210c3478488803f436c3ac813e801f16348d0400980060054007863d0c7e002451d8061002f00145a94009801e005400180070c7e0022007c003002a005a004c035001a008c008800f154e028400f8009006e2a0a00fc69f141227b4316813680330044004401780320cbc5538007008a1bb401d81631aba159c0e34005801e007a001c007001619240028021002e00a40028021002e009c0358073006a003c011800d009200ec4fb89f913e2051c027801d005e000c63486991f71009e2e480070c8e19240028021002e009c014c07313f9009e3da8045007618cca1880330c32187433f86990b4a0dbc023882d04da03543aa82c6802f001c32385c9000a008400b800b007600a403d800d0046009c7da81631805009e01d807b004e0094011814701ae30349968c18802f008401d8005000e005c0088027806a003401189f1001e300c06b89f6802f001c008800b000e008401d80050c92005c01a800d0046003c5548ac9064200b200bc007004200ec0028017004b00d40068023001e504c0168ac6802f001c319801703ce0084024803b000a07a40128035001a008c0078a4b1c6a00b2012c5c90c8e4cac10c8035001e541c8f59501058e00f4a3881470135005e00b80070042172463680490076004401a800d0046003ca83800b23f6026c025801c802f00840028649000e0044024803b001617245ee802517b6087410c821b01d6041400b81e1004e034c5ec8f9f0692003c56640478c66011402494311f8619fc99183ba80670efc87a80ca8027004c4d0402597a217345ed400980e6035c01d8c02800b001c3248005004a011418b8035001a003c023862d00660024502814701425772019c035001e28bc0a382cf2bba28942af863d1cc225da004c2bd0c8e001401a832300220b2c0118009001a0c5c12885c9050e00cc09787d50ade00ec0294047864600441658023006a003c004800d0c8e1924002802500160c5c12885c9140e28f4515828701ae00cc089803b2a3d00ce3198045064600cc156867f007613fc9ab8586806744dc766856f045a208c2804025a8b20814158878f0eb608a40038072800b0c8c3248025008e001400c9562800b0b2c019800b000e0014188800d00460044a24903912fa29640399575028e2ff2023c02506460b2c2e480450c7e001c0bc800d004600446ca80470ace5872023c20500e62f82012c00b004900b6039802c804b191c328864f0c92011c3568025040a00ec16585c9000e00d40068011001e015452e8af30c7e035c039817917cd0156003800d006a081401d83230b92034415e930b055a284c3bc856f0f064e4c116805515260a1c31991710c35015616580070046004401a800f008a00ec31f8d9504fa19fc9d683ab07da0072012c03b000e0c8c1658035001a008c008800f0016281c5158899057a035c89082d318060b54038813300be0094766404780760c8c356869f0b1a011c02a800700b204bc76591210676015c2b7878d102a0b340638dcd00690166003804506461ab489082d5057a0cec3c687cb006a003400789e1140a36540a380d70aaa12a202bc32300b10156102832300aa0b4400f858d040a0c8c35680570ba6016674087fa80af04bc024803b0736450202ac205009200ec356877d0e121fe44248c251b820e6c2b7801f00a7127427b40478d220c8c356804722420b52023c0070922012401d812f1d9615bc27d80348013011c004404980920022028c0210045013e028804f0206050c5ff40519802384c08e8e18809f300c0908e14804f0084062802b002a0eec0608027001200d402481412281013600989c4807300e402680731815011e0238144809b0084006832f009638640848c0080973ed40a3941280034a7c00040498da60002023c6bb0001011637c8000807f000401e86f90bee2b1c316862b007e292a021c013138501060098970807f445455d403d8026265201dc0010db6002201cc0110042008c00689f1180238640a7815119c2356c7b68ca8806b051400440339c420002002c00100120ffc002402f801a008c06b838f13e2383a016c0d7180500a6002800f24c64b32009c013099e007e00480070289004e0508013003e002c0108001158e17f42f88b53040a) (q (ReplayFast.packedGroup 2 0xe002800d004218f400789f10d5a000ca35804910925874740401180a20062007c00b00220084011800f00760092007c63d001a00840a3800f00e6035c00f8e3500ae06fc022880a801f163401180030d5a003401086f300922104421898f0fd21fdc06e91530b6900160068021009a002c31e8049007a) (ReplayFast.packedGroup 1 0x1c00a8017000600140008032800b0084006801700062a9c005801113f6282400486b11b9d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35169 : (runProg 6 (evenMask 217) (s35169,get4 s35169 0) p35169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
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
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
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
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h48 h63 h64 h76 h84 h89 h90 h94 h96 h109 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u16 := (R u48 (R u32 (R u12 Z777 12) 32) 48)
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
  have good : Claims4 f s35169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3805,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R Z5103 u84 84),Z917,Z917⟩,⟨Z1894,Z6851,Z1894,Z1894⟩,⟨Z2719,(R Z7750 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4116,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),Z5271,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2057,(R Z7038 u16 16),Z2057,Z2057⟩,(R u57 Z2933 57)⟩,⟨⟨(R u1 Z389 1),Z4404,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u61 61),Z5573,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2241,Z7339,Z2241,Z2241⟩,Z3326⟩,⟨⟨Z677,Z4926,Z677,Z677⟩,⟨Z1751,(R Z6345 u16 16),Z1751,Z1751⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z7502 u28 28),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R Z5142 u84 84),Z973,Z973⟩,⟨Z1937,Z6903,Z1937,Z1937⟩,⟨(R Z2771 u125 125),Z7804,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z288,(R Z4171 u84 84),Z288,Z288⟩,⟨(R u71 Z1169 71),Z5421,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z7123,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z473,Z4506,Z473,Z473⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5676,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u12 Z2258 12),(R Z7406 u16 16),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3385⟩,⟨⟨Z705,Z4969,Z705,Z705⟩,⟨Z1773,Z6741,Z1773,Z1773⟩,⟨(R u121 Z2547 121),Z7581,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1062,(R Z5185 u84 84),Z1062,Z1062⟩,⟨Z1969,Z6959,Z1969,Z1969⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z320 71),Z4219,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5460,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2177,(R (R Z7192 u16 16) u28 28),Z2177,Z2177⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z540 u76 76),Z4603,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z5738,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,⟨(R u109 Z2330 109),(R Z7436 u16 16),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3454⟩,⟨⟨(R u71 Z751 71),Z5010,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1817,(R Z6784 u16 16),Z1817,Z1817⟩,⟨(R u116 Z2598 116),Z7623,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4074,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1095,Z5231,Z1095,Z1095⟩,⟨(R u7 Z1997 7),Z7003,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z338 7),Z4356,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,Z5528,Z1376,Z1376⟩,⟨Z2220,Z7260,Z2220,Z2220⟩,(R u62 Z3192 62)⟩,⟨⟨Z628,Z4714,Z628,Z628⟩,⟨Z1720,Z5805,Z1720,Z1720⟩,⟨(R u62 Z2368 62),(R Z7461 u16 16),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3519⟩,⟨⟨(R u65 Z853 65),(R Z5059 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1847 116),Z6809,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2647 116),Z7713,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3817,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R Z5110 u84 84),Z938,Z938⟩,⟨Z1903,Z6857,Z1903,Z1903⟩,⟨(R Z2741 u61 61),(R Z7760 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4135 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5279,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2069,(R (R Z7072 u16 16) u28 28),Z2069,Z2069⟩,(R u57 Z2940 57)⟩,⟨⟨(R u1 Z402 1),Z4415,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5653,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2245,(R Z7356 u28 28),Z2245,Z2245⟩,Z3339⟩,⟨⟨Z683,Z4932,Z683,Z683⟩,⟨Z1756,(R Z6716 u16 16),Z1756,Z1756⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),Z7518,(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5148 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1946,(R Z6917 u16 16),Z1946,Z1946⟩,⟨(R u62 Z2781 62),Z7818,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z292,(R Z4184 u84 84),Z292,Z292⟩,⟨(R u71 Z1175 71),Z5427,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,Z7140,Z2157,Z2157⟩,(R u57 Z3021 57)⟩,⟨⟨(R u90 Z485 90),Z4535,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 Z1566 63),Z5696,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u12 Z2262 12),(R (R Z7413 u16 16) u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3417⟩,⟨⟨(R u7 Z722 7),Z4991,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,Z6747,Z1790,Z1790⟩,⟨Z2556,(R Z7589 u28 28),Z2556,Z2556⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,Z5211,Z1072,Z1072⟩,⟨Z1974,Z6968,Z1974,Z1974⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 Z325 71),Z4235,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5469,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),(R Z7197 u16 16),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z545,Z4675,Z545,Z545⟩,⟨(R u1 Z1672 1),Z5745,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2339 109),(R (R Z7445 u16 16) u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3488⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5019,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1822,(R Z6788 u16 16),Z1822,Z1822⟩,⟨Z2613,Z7634,Z2613,Z2613⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4083,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1101,Z5249,Z1101,Z1101⟩,⟨(R u71 Z2016 71),Z7012,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u120 (R u116 Z2910 116) 120)⟩,⟨⟨(R u71 Z361 71),Z4374,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,Z5536,Z1387,Z1387⟩,⟨Z2224,(R Z7295 u16 16),Z2224,Z2224⟩,(R u126 Z3202 126)⟩,⟨⟨(R u109 Z635 109),(R Z4906 u84 84),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1729,Z5853,Z1729,Z1729⟩,⟨(R u126 Z2391 126),(R Z7469 u16 16),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3528⟩,⟨⟨Z877,(R Z5064 u84 84),Z877,Z877⟩,⟨(R u116 Z1852 116),Z6818,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2655,Z7729,Z2655,Z2655⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,(R Z5128 u84 84),Z954,Z954⟩,⟨(R u109 Z1914 109),Z6862,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2757,Z7775,Z2757,Z2757⟩⟩,⟨⟨Z247,(R Z4146 u84 84),Z247,Z247⟩,⟨(R u7 Z1145 7),Z5298,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z7077 u16 16),Z2083,Z2083⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z424 65),Z4478,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5661,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u48 (R u12 Z2249 12) 48),Z7380,(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,Z3353⟩,⟨⟨Z691,Z4954,Z691,Z691⟩,⟨Z1760,(R Z6721 u28 28),Z1760,Z1760⟩,⟨(R u57 Z2518 57),Z7547,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R Z5155 u84 84),Z1046,Z1046⟩,⟨Z1954,Z6923,Z1954,Z1954⟩,⟨(R Z2795 u56 56),Z7829,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z296,Z4197,Z296,Z296⟩,⟨(R u32 Z1193 32),Z5445,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2162,Z7153,Z2162,Z2162⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u12 Z496 12),Z4547,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5708,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2282,(R Z7418 u16 16),Z2282,Z2282⟩,Z3434⟩,⟨⟨(R u71 Z736 71),Z4997,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1799,Z6760,Z1799,Z1799⟩,⟨(R Z2581 u52 52),(R Z7593 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3939,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5218,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6976,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u71 Z329 71),Z4248,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1362 u28 28),Z5494,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2194,Z7204,Z2194,Z2194⟩,(R u116 Z3105 116)⟩,⟨⟨(R u12 Z561 12),Z4687,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1695 65),Z5759,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7449 u16 16) u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3500⟩,⟨⟨(R u1 Z814 1),Z5027,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z6793,Z1829,Z1829⟩,⟨(R Z2635 u52 52),Z7656,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3713⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4098,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z7019,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u120 (R u116 Z2916 116) 120)⟩,⟨⟨(R u71 Z365 71),Z4380,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1391 u89 89),Z5542,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2232,Z7320,Z2232,Z2232⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u109 Z644 109),(R Z4911 u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1735,(R Z5969 u16 16),Z1735,Z1735⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7476 u16 16),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3534⟩,⟨⟨(R u90 Z895 90),(R Z5088 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u116 Z1860 116),(R Z6839 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7736 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z5134 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1927,Z6878,Z1927,Z1927⟩,⟨(R Z2766 u125 125),Z7787,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z269,(R Z4165 u84 84),Z269,Z269⟩,⟨(R u71 Z1161 71),Z5305,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z7097 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5668,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u48 Z2254 48),(R Z7400 u16 16),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3378⟩,⟨⟨(R Z701 u94 94),Z4962,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1764,Z6735,Z1764,Z1764⟩,⟨(R u121 Z2538 121),Z7561,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,(R Z5163 u84 84),Z1054,Z1054⟩,⟨Z1961,(R Z6937 u16 16),Z1961,Z1961⟩,⟨(R u126 Z2807 126),Z7843,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4209,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1224 120),Z5452,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2167,Z7166,Z2167,Z2167⟩,(R u121 Z3046 121)⟩,⟨⟨Z519,Z4570,Z519,Z519⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5715,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R Z2292 u76 76),(R Z7429 u16 16),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3443⟩,⟨⟨(R u71 Z745 71),Z5003,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1813,(R Z6780 u16 16),Z1813,Z1813⟩,⟨(R Z2586 u52 52),Z7601,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3674⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,⟨Z1082,Z5225,Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z6992 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 Z2855 120)⟩,⟨⟨(R u71 Z333 71),Z4324,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,Z5504,Z1372,Z1372⟩,⟨Z2212,Z7223,Z2212,Z2212⟩,Z3116⟩,⟨⟨Z599,Z4701,Z599,Z599⟩,⟨(R u65 Z1703 65),Z5779,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z7455 u16 16),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3509⟩,⟨⟨(R u65 Z840 65),Z5047,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1842 u52 52),Z6798,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2642 116),(R Z7693 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3756⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4103,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1123 u94 94),Z5263,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u48 Z2035 48),Z7027,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u120 (R u116 Z2922 116) 120)⟩,⟨⟨(R u71 Z369 71),Z4399,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1447,Z5549,Z1447,Z1447⟩,⟨Z2237,Z7332,Z2237,Z2237⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z673 u16 16),(R Z4919 u84 84),(R Z673 u16 16),(R Z673 u16 16)⟩,⟨Z1744,(R (R Z6309 u16 16) u28 28),Z1744,Z1744⟩,⟨(R u109 Z2440 109),(R Z7485 u16 16),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3574⟩,⟨⟨(R u90 Z908 90),(R Z5096 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u116 Z1864 116),(R Z6844 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7743 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,(R Z5104 u84 84),Z924,Z924⟩,⟨(R u109 Z1899 109),Z6852,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2723,(R Z7753 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4124 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5272,Z1129,Z1129⟩,⟨(R u120 Z2059 120),Z7048,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u1 Z392 1),Z4407,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u61 61),Z5575,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2242,Z7340,Z2242,Z2242⟩,Z3328⟩,⟨⟨(R Z678 u16 16),Z4927,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1752,(R Z6533 u28 28),Z1752,Z1752⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),Z7508,(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,(R Z5143 u84 84),Z976,Z976⟩,⟨Z1940,Z6905,Z1940,Z1940⟩,⟨Z2772,Z7808,Z2772,Z2772⟩⟩,⟨⟨Z289,(R Z4175 u84 84),Z289,Z289⟩,⟨(R u71 Z1171 71),Z5422,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7129 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3018⟩,⟨⟨(R u90 Z476 90),Z4508,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5678,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u48 Z2259 48),(R Z7407 u16 16),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3388⟩,⟨⟨(R u7 Z716 7),Z4973,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,Z6742,Z1782,Z1782⟩,⟨(R u121 Z2548 121),Z7584,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1064,(R Z5188 u84 84),Z1064,Z1064⟩,⟨Z1971,(R Z6961 u28 28),Z1971,Z1971⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z321 71),Z4231,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5462,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2180,(R Z7193 u16 16),Z2180,Z2180⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z541 u76 76),Z4607,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1659,Z5739,Z1659,Z1659⟩,⟨(R u109 Z2332 109),(R Z7439 u16 16),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3455⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5015,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1818,(R Z6785 u16 16),Z1818,Z1818⟩,⟨(R u116 Z2599 116),Z7627,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4075,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1097,Z5233,Z1097,Z1097⟩,⟨(R u71 Z2007 71),Z7004,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u120 (R u116 Z2905 116) 120)⟩,⟨⟨(R u7 Z340 7),Z4362,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,Z5530,Z1384,Z1384⟩,⟨Z2221,Z7268,Z2221,Z2221⟩,(R u62 Z3193 62)⟩,⟨⟨(R u109 Z629 109),Z4715,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1723,Z5807,Z1723,Z1723⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7463 u16 16),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3522⟩,⟨⟨(R u65 Z856 65),(R Z5061 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z6810,Z1848,Z1848⟩,⟨(R u116 Z2648 116),Z7714,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z5111 u84 84),Z940,Z940⟩,⟨(R u109 Z1905 109),Z6858,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2744 u61 61),(R Z7765 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4141 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5280,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2072 120),(R Z7073 u16 16),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z415 65),Z4416,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5657,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u12 Z2246 12),Z7363,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3341⟩,⟨⟨Z685,Z4933,Z685,Z685⟩,⟨Z1757,Z6717,Z1757,Z1757⟩,⟨Z2507,(R Z7522 u28 28),Z2507,Z2507⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5151 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1948,Z6919,Z1948,Z1948⟩,⟨(R u62 Z2789 62),Z7823,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z293,Z4193,Z293,Z293⟩,⟨Z1177,Z5429,Z1177,Z1177⟩,⟨Z2159,Z7145,Z2159,Z2159⟩,(R u57 Z3022 57)⟩,⟨⟨(R u90 Z486 90),Z4537,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1590,Z5698,Z1590,Z1590⟩,⟨Z2270,(R Z7415 u16 16),Z2270,Z2270⟩,Z3425⟩,⟨⟨(R u7 Z723 7),Z4992,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R Z6749 u16 16),Z1791,Z1791⟩,⟨Z2560,(R Z7590 u28 28),Z2560,Z2560⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3915,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1073,Z5212,Z1073,Z1073⟩,⟨Z1975,(R Z6972 u28 28),Z1975,Z1975⟩,(R u63 Z2839 63)⟩,⟨⟨(R u71 Z326 71),Z4239,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,Z5471,Z1341,Z1341⟩,⟨(R Z2187 u122 122),(R Z7198 u16 16),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u12 Z548 12),Z4676,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1689 65),Z5748,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z7446 u16 16) u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3489⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z5023,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1823,(R Z6789 u16 16),Z1823,Z1823⟩,⟨Z2629,Z7639,Z2629,Z2629⟩,Z3708⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,⟨Z1102,Z5252,Z1102,Z1102⟩,⟨(R u71 Z2018 71),Z7016,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u120 (R u116 Z2911 116) 120)⟩,⟨⟨(R u71 Z362 71),Z4376,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1388 u89 89),Z5537,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2225,(R Z7298 u16 16),Z2225,Z2225⟩,(R u126 Z3207 126)⟩,⟨⟨Z637,(R Z4907 u84 84),Z637,Z637⟩,⟨Z1731,Z5855,Z1731,Z1731⟩,⟨(R u126 Z2393 126),(R Z7470 u16 16),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3530⟩,⟨⟨(R Z885 u26 26),(R Z5067 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u116 Z1854 116),(R Z6829 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2657,(R Z7733 u28 28),Z2657,Z2657⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R Z5129 u84 84),Z958,Z958⟩,⟨Z1920,Z6864,Z1920,Z1920⟩,⟨Z2758,Z7777,Z2758,Z2758⟩⟩,⟨⟨Z265,(R Z4147 u84 84),Z265,Z265⟩,⟨(R u7 Z1146 7),Z5299,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R Z7078 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u65 Z428 65),Z4480,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1509 62),Z5663,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2251 12),Z7394,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3372⟩,⟨⟨Z693,Z4955,Z693,Z693⟩,⟨Z1761,Z6727,Z1761,Z1761⟩,⟨(R u57 Z2521 57),Z7548,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R Z5159 u84 84),Z1049,Z1049⟩,⟨Z1956,Z6925,Z1956,Z1956⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7833,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z297,Z4199,Z297,Z297⟩,⟨(R u32 Z1199 32),Z5448,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2163,Z7154,Z2163,Z2163⟩,(R u57 Z3032 57)⟩,⟨⟨(R u12 Z499 12),Z4548,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5711,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2289 u112 112),(R Z7419 u16 16),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3437⟩,⟨⟨(R u71 Z739 71),Z4998,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1802,Z6761,Z1802,Z1802⟩,⟨(R Z2582 u52 52),(R Z7594 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5220,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6978,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2848 u56 56)⟩,⟨⟨(R u71 Z330 71),Z4314,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),Z5495,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2196,Z7211,Z2196,Z2196⟩,(R u116 Z3106 116)⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z4688,(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R u65 Z1698 65),Z5774,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z7450 u16 16) u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3501⟩,⟨⟨(R u1 Z817 1),Z5042,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z6794,Z1831,Z1831⟩,⟨(R Z2637 u52 52),Z7663,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3715⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4099,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1109,Z5258,Z1109,Z1109⟩,⟨(R u71 Z2023 71),Z7021,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u120 (R u116 Z2917 116) 120)⟩,⟨⟨(R u71 Z366 71),Z4383,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1393 u89 89),Z5545,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2233,(R Z7322 u28 28),Z2233,Z2233⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z646,(R Z4915 u84 84),Z646,Z646⟩,⟨Z1739,(R Z6041 u16 16),Z1739,Z1739⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7479 u16 16),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3545⟩,⟨⟨Z897,(R Z5090 u84 84),Z897,Z897⟩,⟨(R u116 Z1861 116),(R Z6840 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7737 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R Z5136 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,Z6880,Z1928,Z1928⟩,⟨(R Z2767 u125 125),Z7793,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z270,(R Z4166 u84 84),Z270,Z270⟩,⟨(R u71 Z1163 71),Z5308,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z7098,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u12 Z453 12),Z4495,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u62 Z1520 62),Z5670,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u48 (R u12 Z2255 12) 48),(R (R Z7401 u16 16) u28 28),(R u48 (R u12 Z2255 12) 48),(R u48 (R u12 Z2255 12) 48)⟩,Z3380⟩,⟨⟨(R Z702 u94 94),Z4964,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1765,Z6737,Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z7563,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R Z5178 u84 84),Z1056,Z1056⟩,⟨Z1963,(R Z6941 u16 16),Z1963,Z1963⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7845,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4210,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5454,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2171,Z7176,Z2171,Z2171⟩,(R u121 Z3047 121)⟩,⟨⟨Z531,Z4571,Z531,Z531⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z5719,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7430 u16 16),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3446⟩,⟨⟨(R u71 Z746 71),Z5006,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1814,(R Z6781 u16 16),Z1814,Z1814⟩,⟨(R u116 Z2589 116),Z7608,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4062,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1083,Z5226,Z1083,Z1083⟩,⟨(R u7 Z1993 7),(R Z6995 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 Z2857 120)⟩,⟨⟨Z334,Z4330,Z334,Z334⟩,⟨Z1373,Z5522,Z1373,Z1373⟩,⟨Z2216,Z7227,Z2216,Z2216⟩,(R u116 Z3117 116)⟩,⟨⟨(R Z621 u45 45),Z4702,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1704 65),Z5781,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z7456 u16 16),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3510⟩,⟨⟨(R u65 Z843 65),Z5049,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1844 u52 52),Z6799,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2643 116),Z7697,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4107,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),Z5264,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u48 Z2041 48),Z7031,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u120 (R u116 Z2923 116) 120)⟩,⟨⟨(R u71 Z370 71),Z4400,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1461,Z5553,Z1461,Z1461⟩,⟨Z2238,(R Z7333 u28 28),Z2238,Z2238⟩,Z3317⟩,⟨⟨(R Z674 u16 16),Z4922,(R Z674 u16 16),(R Z674 u16 16)⟩,⟨Z1746,(R Z6317 u16 16),Z1746,Z1746⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7491 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3575⟩,⟨⟨Z909,(R Z5097 u84 84),Z909,Z909⟩,⟨Z1866,(R Z6847 u28 28),Z1866,Z1866⟩,⟨(R u116 Z2706 116),(R Z7744 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3808,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,(R Z5105 u84 84),Z926,Z926⟩,⟨Z1900,Z6853,Z1900,Z1900⟩,⟨Z2735,(R Z7755 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4130 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5273,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2062 120),(R Z7069 u16 16),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z2937 57)⟩,⟨⟨(R u1 Z395 1),Z4408,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1487,Z5579,Z1487,Z1487⟩,⟨(R u48 Z2243 48),(R Z7343 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3333⟩,⟨⟨Z679,Z4928,Z679,Z679⟩,⟨Z1753,Z6577,Z1753,Z1753⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z7512 u28 28),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R Z5144 u84 84),Z982,Z982⟩,⟨Z1942,Z6906,Z1942,Z1942⟩,⟨(R u62 Z2777 62),Z7812,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z290,(R Z4182 u84 84),Z290,Z290⟩,⟨(R u71 Z1172 71),Z5425,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7130 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u90 Z483 90),Z4513,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z5693,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R u48 (R u12 Z2260 12) 48),(R Z7411 u16 16),(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,Z3390⟩,⟨⟨(R u7 Z719 7),Z4975,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,Z6743,Z1787,Z1787⟩,⟨(R u121 Z2550 121),Z7587,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,Z5208,Z1067,Z1067⟩,⟨Z1972,Z6962,Z1972,Z1972⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z322 71),Z4232,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5464,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R Z2183 u122 122),(R Z7194 u16 16),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z3069 u127 127)⟩,⟨⟨(R Z543 u76 76),Z4614,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1663 1),Z5741,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2334 109),(R Z7440 u16 16),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3456⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5016,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1819,(R Z6786 u16 16),Z1819,Z1819⟩,⟨(R u116 Z2602 116),Z7629,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4079,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1098,Z5247,Z1098,Z1098⟩,⟨(R u71 Z2010 71),Z7005,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u120 Z2908 120)⟩,⟨⟨(R u7 Z341 7),Z4363,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1385,Z5532,Z1385,Z1385⟩,⟨Z2222,Z7273,Z2222,Z2222⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z631,Z4716,Z631,Z631⟩,⟨Z1724,Z5809,Z1724,Z1724⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7464 u16 16),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3524⟩,⟨⟨(R Z859 u89 89),(R Z5062 u84 84),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1849,Z6811,Z1849,Z1849⟩,⟨(R u116 Z2649 116),Z7723,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R Z5113 u84 84),Z941,Z941⟩,⟨(R u109 Z1908 109),Z6859,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2745 u61 61),Z7769,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5281,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2075 120),(R Z7074 u16 16),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z418 65),Z4472,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5658,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u48 Z2247 48),Z7364,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3351⟩,⟨⟨Z687,Z4935,Z687,Z687⟩,⟨Z1758,Z6719,Z1758,Z1758⟩,⟨(R u57 Z2509 57),(R Z7527 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5152 u84 84),Z1023,Z1023⟩,⟨Z1949,Z6920,Z1949,Z1949⟩,⟨(R u62 Z2790 62),Z7826,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z294,Z4195,Z294,Z294⟩,⟨Z1182,Z5443,Z1182,Z1182⟩,⟨Z2160,Z7147,Z2160,Z2160⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R Z488 u76 76),Z4539,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1591,Z5700,Z1591,Z1591⟩,⟨Z2271,(R Z7416 u16 16),Z2271,Z2271⟩,Z3427⟩,⟨⟨(R u7 Z725 7),Z4993,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1793,(R Z6754 u28 28),Z1793,Z1793⟩,⟨Z2566,(R Z7591 u28 28),Z2566,Z2566⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3927,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1074,Z5216,Z1074,Z1074⟩,⟨Z1976,Z6973,Z1976,Z1976⟩,(R u63 Z2840 63)⟩,⟨⟨(R u71 Z327 71),Z4240,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,Z5477,Z1355,Z1355⟩,⟨(R Z2188 u122 122),(R Z7199 u16 16),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u12 Z550 12),Z4679,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1692 65),Z5755,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z7447 u16 16) u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3493⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5024,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1825,(R Z6790 u16 16),Z1825,Z1825⟩,⟨Z2632,(R Z7643 u28 28),Z2632,Z2632⟩,Z3710⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4086,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1103,Z5253,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z7017,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u120 Z2912 120)⟩,⟨⟨(R u71 Z363 71),Z4377,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1389 u89 89),Z5538,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2228,(R Z7302 u16 16),Z2228,Z2228⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u109 Z638 109),(R Z4909 u84 84),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1732,Z5858,Z1732,Z1732⟩,⟨(R u126 Z2394 126),(R Z7474 u16 16),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3531⟩,⟨⟨Z887,(R Z5068 u84 84),Z887,Z887⟩,⟨(R u116 Z1858 116),Z6832,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2665,(R Z7734 u28 28),Z2665,Z2665⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z5132 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,Z6865,Z1924,Z1924⟩,⟨Z2761,Z7778,Z2761,Z2761⟩⟩,⟨⟨Z267,(R Z4150 u84 84),Z267,Z267⟩,⟨(R u7 Z1148 7),Z5301,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),(R Z7079 u16 16),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z431 65),Z4490,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),Z5666,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2252 12),Z7396,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3373⟩,⟨⟨Z696,Z4956,Z696,Z696⟩,⟨Z1762,Z6731,Z1762,Z1762⟩,⟨(R u57 Z2522 57),Z7553,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,(R Z5160 u84 84),Z1051,Z1051⟩,⟨Z1957,Z6931,Z1957,Z1957⟩,⟨(R u126 Z2803 126),Z7837,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z298,Z4206,Z298,Z298⟩,⟨(R Z1205 u56 56),Z5449,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2164,Z7158,Z2164,Z2164⟩,(R u57 Z3033 57)⟩,⟨⟨(R u12 Z500 12),Z4554,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5712,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7422 u16 16),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3439⟩,⟨⟨(R u71 Z740 71),Z5000,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1805,(R Z6764 u16 16),Z1805,Z1805⟩,⟨(R Z2584 u52 52),(R Z7596 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4050 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5223,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6979,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 Z2852 120)⟩,⟨⟨(R u71 Z331 71),Z4315,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),Z5497,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,(R Z7217 u28 28),Z2207,Z2207⟩,(R u116 Z3114 116)⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),Z4694,(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨(R u65 Z1700 65),Z5775,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2348,(R (R Z7452 u16 16) u28 28),Z2348,Z2348⟩,Z3503⟩,⟨⟨(R u1 Z823 1),Z5043,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z6795,Z1833,Z1833⟩,⟨(R Z2638 u52 52),Z7668,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3716⟩⟩,⟨⟨⟨Z164,Z4100,Z164,Z164⟩,⟨Z1112,Z5259,Z1112,Z1112⟩,⟨Z2024,Z7023,Z2024,Z2024⟩,(R u120 Z2920 120)⟩,⟨⟨(R u71 Z367 71),Z4384,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1424 90),Z5546,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2234,Z7323,Z2234,Z2234⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z652,(R Z4916 u84 84),Z652,Z652⟩,⟨Z1740,Z6057,Z1740,Z1740⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7482 u16 16),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3547⟩,⟨⟨(R u90 Z899 90),(R Z5091 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1862,(R Z6841 u28 28),Z1862,Z1862⟩,⟨(R u116 Z2700 116),(R Z7740 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5138 u84 84),Z969,Z969⟩,⟨Z1931,Z6882,Z1931,Z1931⟩,⟨(R Z2769 u125 125),Z7798,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z286,(R Z4167 u84 84),Z286,Z286⟩,⟨(R u71 Z1165 71),Z5419,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7100,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z465 u26 26),Z4498,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1553,Z5674,Z1553,Z1553⟩,⟨Z2256,(R Z7403 u16 16),Z2256,Z2256⟩,Z3382⟩,⟨⟨(R Z703 u94 94),Z4967,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1768,(R Z6738 u28 28),Z1768,Z1768⟩,⟨(R u121 Z2542 121),(R Z7568 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R Z5179 u84 84),Z1058,Z1058⟩,⟨Z1965,(R Z6942 u16 16),Z1965,Z1965⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7850,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4211,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z5455,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2173,(R Z7189 u16 16),Z2173,Z2173⟩,(R u121 Z3048 121)⟩,⟨⟨Z535,Z4575,Z535,Z535⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5721,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7431 u16 16),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3451⟩,⟨⟨(R u71 Z748 71),Z5007,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1815,(R Z6782 u16 16),Z1815,Z1815⟩,⟨(R u116 Z2590 116),Z7613,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4067,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z5229,Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z6997 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2863⟩,⟨⟨(R u7 Z335 7),Z4334,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1374,Z5523,Z1374,Z1374⟩,⟨Z2217,Z7244,Z2217,Z2217⟩,(R Z3120 u122 122)⟩,⟨⟨(R Z625 u45 45),Z4703,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1706,Z5784,Z1706,Z1706⟩,⟨(R u62 Z2365 62),(R Z7457 u16 16),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3512⟩,⟨⟨(R u65 Z847 65),Z5052,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1845,Z6802,Z1845,Z1845⟩,⟨(R u116 Z2645 116),Z7701,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4108,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),Z5266,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u48 Z2048 48),Z7033,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u120 Z2924 120)⟩,⟨⟨Z386,Z4402,Z386,Z386⟩,⟨(R Z1469 u61 61),Z5555,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2239,Z7334,Z2239,Z2239⟩,Z3318⟩,⟨⟨(R Z675 u16 16),Z4923,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1749,(R Z6329 u16 16),Z1749,Z1749⟩,⟨(R u48 Z2455 48),Z7494,(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3577⟩,⟨⟨(R u90 Z910 90),(R Z5098 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1871,Z6848,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7747 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3809,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,(R Z5109 u84 84),Z932,Z932⟩,⟨(R u109 Z1902 109),Z6856,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2740 u61 61),(R Z7759 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5275,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2068 120),(R Z7071 u16 16),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u1 Z398 1),Z4414,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5582,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2244,(R Z7353 u28 28),Z2244,Z2244⟩,Z3337⟩,⟨⟨Z680,Z4931,Z680,Z680⟩,⟨Z1755,Z6713,Z1755,Z1755⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),Z7515,(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5146 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1945,Z6916,Z1945,Z1945⟩,⟨(R u62 Z2780 62),Z7814,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z291,(R Z4183 u84 84),Z291,Z291⟩,⟨(R u71 Z1174 71),Z5426,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z7132 u28 28),Z2136,Z2136⟩,(R u57 Z3020 57)⟩,⟨⟨Z484,Z4531,Z484,Z484⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5694,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R u48 (R u12 Z2261 12) 48),(R Z7412 u16 16),(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,Z3413⟩,⟨⟨(R u7 Z720 7),Z4977,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z6744,Z1788,Z1788⟩,⟨(R u121 Z2551 121),(R Z7588 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,Z5210,Z1070,Z1070⟩,⟨Z1973,Z6965,Z1973,Z1973⟩,Z2825⟩,⟨⟨(R u71 Z324 71),Z4234,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5467,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2185 u122 122),(R Z7195 u16 16),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3071⟩,⟨⟨(R Z544 u76 76),Z4615,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1666 1),Z5743,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2336 109),(R (R Z7444 u16 16) u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3458⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),Z5017,(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1820,(R Z6787 u16 16),Z1820,Z1820⟩,⟨(R Z2611 u122 122),(R Z7633 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1100,Z5248,Z1100,Z1100⟩,⟨(R u71 Z2012 71),Z7008,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u120 (R u116 Z2909 116) 120)⟩,⟨⟨(R u7 Z344 7),Z4364,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z5533,Z1386,Z1386⟩,⟨Z2223,Z7283,Z2223,Z2223⟩,(R u126 Z3201 126)⟩,⟨⟨(R u109 Z632 109),(R Z4904 u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1726,Z5812,Z1726,Z1726⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7467 u16 16),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3525⟩,⟨⟨Z864,(R Z5063 u84 84),Z864,Z864⟩,⟨(R u116 Z1850 116),Z6814,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2652,Z7727,Z2652,Z2652⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R Z5127 u84 84),Z943,Z943⟩,⟨(R u109 Z1911 109),Z6860,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2755,Z7772,Z2755,Z2755⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4143 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5283,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u112 112),(R Z7075 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z422 65),Z4474,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5659,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u48 Z2248 48),Z7369,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3352⟩,⟨⟨Z689,Z4952,Z689,Z689⟩,⟨Z1759,Z6720,Z1759,Z1759⟩,⟨(R u57 Z2512 57),Z7535,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z1032,(R Z5153 u84 84),Z1032,Z1032⟩,⟨Z1951,(R Z6922 u28 28),Z1951,Z1951⟩,⟨(R u62 Z2792 62),Z7827,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z295,Z4196,Z295,Z295⟩,⟨(R u32 Z1187 32),Z5444,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2161,Z7148,Z2161,Z2161⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z493,Z4545,Z493,Z493⟩,⟨(R (R Z1601 u96 96) u127 127),Z5703,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2276,(R Z7417 u16 16),Z2276,Z2276⟩,Z3433⟩,⟨⟨(R u71 Z733 71),Z4996,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1796,Z6757,Z1796,Z1796⟩,⟨Z2579,(R Z7592 u28 28),Z2579,Z2579⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1075,Z5217,Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z6975,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 Z2842 63)⟩,⟨⟨(R u71 Z328 71),Z4247,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,Z5479,Z1358,Z1358⟩,⟨Z2189,Z7203,Z2189,Z2189⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u12 Z555 12),Z4686,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1694 65),Z5757,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R Z7448 u16 16) u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3498⟩,⟨⟨Z811,Z5025,Z811,Z811⟩,⟨Z1827,(R Z6792 u16 16),Z1827,Z1827⟩,⟨(R Z2634 u52 52),(R Z7648 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3712⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4087,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1105,Z5254,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z7018,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u120 Z2913 120)⟩,⟨⟨(R u71 Z364 71),Z4379,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1390 u89 89),Z5540,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2230,(R Z7310 u28 28),Z2230,Z2230⟩,(R u63 Z3231 63)⟩,⟨⟨(R u109 Z641 109),(R Z4910 u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1734,Z5864,Z1734,Z1734⟩,⟨Z2401,(R Z7475 u16 16),Z2401,Z2401⟩,Z3533⟩,⟨⟨(R Z888 u26 26),(R Z5071 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1859,Z6835,Z1859,Z1859⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7735 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z5133 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1925,Z6874,Z1925,Z1925⟩,⟨Z2764,Z7783,Z2764,Z2764⟩⟩,⟨⟨Z268,(R Z4154 u84 84),Z268,Z268⟩,⟨(R u71 Z1158 71),Z5303,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7090,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z436 u89 89),Z4492,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5667,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u48 Z2253 48),(R Z7398 u16 16),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3375⟩,⟨⟨(R Z699 u94 94),Z4960,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1763,(R Z6733 u16 16),Z1763,Z1763⟩,⟨(R u121 Z2535 121),Z7557,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,(R Z5161 u84 84),Z1053,Z1053⟩,⟨Z1960,(R (R Z6936 u16 16) u28 28),Z1960,Z1960⟩,⟨(R u126 Z2806 126),Z7839,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4208,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1212 120),Z5450,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2166,Z7163,Z2166,Z2166⟩,(R u57 Z3034 57)⟩,⟨⟨(R u12 Z503 12),Z4567,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u32 Z1608 32),Z5713,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7425 u16 16),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3441⟩,⟨⟨(R u71 Z742 71),Z5002,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1808,(R Z6779 u16 16),Z1808,Z1808⟩,⟨Z2585,Z7597,Z2585,Z2585⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4051 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1080,Z5224,Z1080,Z1080⟩,⟨(R u7 Z1990 7),Z6988,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u120 Z2854 120)⟩,⟨⟨(R u71 Z332 71),Z4322,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1366 u28 28),Z5501,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2210,Z7219,Z2210,Z2210⟩,(R u116 Z3115 116)⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z4695,(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R u65 Z1701 65),Z5777,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7453 u16 16),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3505⟩,⟨⟨(R u1 Z828 1),Z5045,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1836,(R Z6796 u28 28),Z1836,Z1836⟩,⟨(R u116 Z2640 116),(R Z7688 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4102,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1114,Z5262,Z1114,Z1114⟩,⟨Z2030,Z7026,Z2030,Z2030⟩,(R u120 (R u116 Z2921 116) 120)⟩,⟨⟨(R u71 Z368 71),Z4387,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5547,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2236,Z7329,Z2236,Z2236⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z657,(R Z4917 u84 84),Z657,Z657⟩,⟨Z1743,(R Z6305 u16 16),Z1743,Z1743⟩,⟨(R u109 Z2438 109),(R Z7483 u16 16),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3572⟩,⟨⟨(R u90 Z907 90),(R Z5092 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u116 Z1863 116),(R Z6843 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7741 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R Z5139 u84 84),Z971,Z971⟩,⟨Z1936,Z6896,Z1936,Z1936⟩,⟨(R Z2770 u125 125),Z7799,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z287,(R Z4170 u84 84),Z287,Z287⟩,⟨(R u71 Z1167 71),Z5420,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z7102,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u90 Z472 90),Z4500,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u32 Z1554 32),Z5675,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u12 Z2257 12),(R Z7404 u16 16),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3384⟩,⟨⟨(R Z704 u94 94),Z4968,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1771,Z6740,Z1771,Z1771⟩,⟨(R u121 Z2544 121),(R Z7578 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1060,(R Z5181 u84 84),Z1060,Z1060⟩,⟨Z1968,Z6955,Z1968,Z1968⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨(R u71 Z319 71),Z4215,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1328 90),Z5458,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2175,(R Z7191 u16 16),Z2175,Z2175⟩,(R u121 Z3058 121)⟩,⟨⟨Z538,Z4582,Z538,Z538⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z5723,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩,⟨(R u109 Z2325 109),(R (R Z7434 u16 16) u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3452⟩,⟨⟨(R u71 Z749 71),Z5008,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1816,(R (R Z6783 u16 16) u28 28),Z1816,Z1816⟩,⟨Z2596,Z7614,Z2596,Z2596⟩,Z3679⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4068,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1089,Z5230,Z1089,Z1089⟩,⟨(R u7 Z1996 7),Z7002,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2864⟩,⟨⟨(R u7 Z337 7),Z4350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,Z5526,Z1375,Z1375⟩,⟨Z2219,(R Z7253 u28 28),Z2219,Z2219⟩,(R u62 Z3191 62)⟩,⟨⟨Z626,Z4704,Z626,Z626⟩,⟨Z1712,Z5803,Z1712,Z1712⟩,⟨(R u62 Z2367 62),(R Z7458 u16 16),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3515⟩,⟨⟨(R u65 Z849 65),(R Z5058 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1846,(R Z6808 u28 28),Z1846,Z1846⟩,⟨(R u116 Z2646 116),Z7708,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3760⟩⟩,⟨⟨⟨Z194,Z4115,Z194,Z194⟩,⟨(R Z1127 u94 94),Z5268,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2053 u56 56),Z7035,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u120 Z2928 120)⟩,⟨⟨Z387,Z4403,Z387,Z387⟩,⟨(R Z1470 u61 61),Z5557,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2240,Z7338,Z2240,Z2240⟩,Z3319⟩,⟨⟨(R Z676 u16 16),Z4925,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1750,(R Z6333 u16 16),Z1750,Z1750⟩,⟨(R u48 Z2459 48),Z7497,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3579⟩,⟨⟨(R Z913 u84 84),(R Z5100 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1893 u45 45),Z6849,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7749 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35169 ok35169)
