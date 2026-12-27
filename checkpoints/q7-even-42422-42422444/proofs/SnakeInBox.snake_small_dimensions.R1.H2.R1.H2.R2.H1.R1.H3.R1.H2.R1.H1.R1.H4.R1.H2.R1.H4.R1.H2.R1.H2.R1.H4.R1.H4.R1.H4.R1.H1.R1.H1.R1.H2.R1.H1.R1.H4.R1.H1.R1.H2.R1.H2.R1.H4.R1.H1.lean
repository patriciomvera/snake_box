import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s38290 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 7969903251635556663322) (lf 90117)) (node (lf 999887088878043286) (lf 125353386082400) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15638012041) (lf 8634103141776224976940) (lf 15638012041) (lf 15638012041)) (node (lf 131407546245347) (lf 1130484879457419272) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1269899) (lf 3539325) (lf 127557845844056) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 9150404801462079504412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1744981) (lf 8634103147273783115830) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 138004279803930) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403094675) (lf 1116987273641295883) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 94564442800168) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 900825485033406528) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315055288) (lf 138004683096174) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 972878685320429704) (lf 963875882433953856) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1581121) (lf 1080990361923141672) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 9150566961834990714964) (lf 15772459235) (lf 15772459235)) (node (lf 3375389) (lf 972878683977744396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204359) (lf 3473755) (lf 828759099599880230) (lf 1204359)) (node (lf 1335331) (lf 1080989262411497483) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 1035927976698921014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742765) (lf 1130484879725854732) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 85771235885084) (lf 1071984269562069086) (lf 253969)) (node (lf 11068532865974057410602) (lf 864776896805077020) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 48934106587207) (lf 1080969471201902650) (lf 48934106587207) (lf 48934106587207)) (node (lf 974931) (lf 101166210785318) (lf 974931) (lf 974931))) (node (node (lf 117108525670547) (lf 100062001020939) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515669) (lf 117653516009512) (lf 1515669) (lf 1515669)) (node (lf 9224362949183415074970) (lf 8412679173491640680512) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140754267504860) (lf 1071957875511640072) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 981870491076804746) (lf 1080969471201902603) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13624713411) (lf 864785690750566444) (lf 13624713411) (lf 13624713411)) (node (lf 15906709733) (lf 8412697199984778100822) (lf 15906709733) (lf 15906709733)) (node (lf 3424553) (lf 828747003763834900) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 127555698245674) (lf 4630683653)) (node (lf 1876131) (lf 774704900767809564) (lf 1876131) (lf 1876131)) (node (lf 7449731143) (lf 8043681236124437119030) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929871) (lf 1130534357749841932) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433735) (lf 105557411561483) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 8486457122796149047324) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568621101206) (lf 1080980466318344250) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 991349) (lf 101166881873968) (lf 991349) (lf 991349))) (node (node (lf 84023517546408279781031942) (lf 109960491499578) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 1116998268757737512) (lf 12953526455) (lf 12953526455)) (node (lf 121510666338460) (lf 8634103152771341254720) (lf 121510666338460) (lf 121510666338460)) (node (lf 3178761) (lf 7453160222693544607756) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736230924) (lf 1026937272333533268) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125907571876035) (lf 8412580083304722071596) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365787996386) (lf 1035947767908532314) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3309873) (lf 8781442895090918227990) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3252619) (lf 1044953872617635888) (lf 1237127)) (node (lf 127005875364007) (lf 8412490002516081475612) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 8486466144289054965814) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 1130514567211335702) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187981) (lf 94561892663303) (lf 1187981) (lf 1187981)) (node (lf 1450033) (lf 1080949679992864796) (lf 1450033) (lf 1450033)) (node (lf 119311441764553) (lf 128649974775866) (lf 119311441764553) (lf 119311441764553)) (node (lf 16712130743) (lf 1130522266879852612) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376969) (lf 126453166161978) (lf 12416376969) (lf 12416376969)) (node (lf 11584825526706189451290) (lf 1080981565829988392) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122609909481630) (lf 8634040106774604464200) (lf 122609909481630) (lf 122609909481630)) (node (lf 3326223) (lf 6272640659568023879692) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 1035945568885194763) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 963864884700430380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621465828) (lf 1053968763756265568) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3547567) (lf 7969714100451206758426) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 1044931881311010848) (lf 155659)) (node (lf 53328528777233) (lf 128651921014880) (lf 53328528777233) (lf 53328528777233)) (node (lf 6107521091) (lf 8855473077860397006892) (lf 6107521091) (lf 6107521091)) (node (lf 131407411962027) (lf 1130494775062216712) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1946263557) (lf 3441023) (lf 130857454469230) (lf 1946263557)) (node (lf 783720904639398026) (lf 963856087936090140) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102762974726246480931749908) (lf 8855473083357955145782) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363505) (lf 792721503199559712) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013723795) (lf 100064886734902) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564863632) (lf 1080958476085461032) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12765561280206010400794) (lf 8855337980866691924032) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2056411) (lf 828747002958528520) (lf 2056411) (lf 2056411))) (node (node (lf 50031738724379) (lf 981890277923356683) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197695649) (lf 1117024657037197352) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007363) (lf 1080980466318442580) (lf 15504007363) (lf 15504007363)) (node (lf 3522845) (lf 7969876222341210996748) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3375457) (lf 101166210400294) (lf 1335435)) (node (lf 3422904355) (lf 1053968763756265483) (lf 3422904355) (lf 3422904355)) (node (lf 7315431437) (lf 7379562420672666271798) (lf 7315431437) (lf 7315431437)) (node (lf 893029) (lf 1130491476795719692) (lf 893029) (lf 893029))) (node (node (lf 647199) (lf 1053928084040663068) (lf 647199) (lf 647199)) (node (lf 11879686315) (lf 8855301932278463594524) (lf 11879686315) (lf 11879686315)) (node (lf 52232641372183) (lf 981894675969933370) (lf 52232641372183) (lf 52232641372183)) (node (lf 13651122103079349665842) (lf 1130514568285077542) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14295474325) (lf 1035927978913873974) (lf 14295474325) (lf 14295474325)) (node (lf 3691307031) (lf 126450682773544) (lf 3691307031) (lf 3691307031)) (node (lf 6241869909) (lf 9150548936441364922432) (lf 6241869909) (lf 6241869909)) (node (lf 210014640652382) (lf 6124985642184786214924) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888236557) (lf 954873081225707592) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 981879282807029804) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 1053959967663194198) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195179) (lf 7969759133148945661972) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 1044946175633473578) (lf 13221568645)) (node (lf 125355869618308) (lf 954848888546983964) (lf 125355869618308) (lf 125355869618308)) (node (lf 1958095) (lf 8855337975369133785142) (lf 1958095) (lf 1958095)) (node (lf 7584211023) (lf 1130494775867523092) (lf 7584211023) (lf 7584211023))) (node (node (lf 1695919) (lf 117656804573224) (lf 1695919) (lf 1695919)) (node (lf 385067) (lf 8043744272225569259548) (lf 385067) (lf 385067)) (node (lf 48934106603593) (lf 1026938369496236090) (lf 48934106603593) (lf 48934106603593)) (node (lf 991351) (lf 1130522265537675312) (lf 991351) (lf 991351))) (node (node (lf 12282224791) (lf 117656804573242) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184567) (lf 1117002666804314152) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338135) (lf 8855491103254022799424) (lf 6510338135) (lf 6510338135)) (node (lf 3293449) (lf 6125012663782550487052) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 1035944469373550603) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 9150449846254446313516) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365787996326) (lf 8486529214475047567450) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3440955) (lf 1071957876451164182) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061023700435124228) (lf 3449251) (lf 972885284000301124) (lf 9740061023700435124228)) (node (lf 1035927981531652230) (lf 9150359765465805717532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839151171) (lf 981884780768084022) (lf 5839151171) (lf 5839151171)) (node (lf 1080995317913796782) (lf 1130534358420930582) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11879587985) (lf 864785695515344940) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 8855464061865049227292) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564384969) (lf 1053967664244621370) (lf 14564384969) (lf 14564384969)) (node (lf 1117028512710705334) (lf 122053643190342) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14563942549) (lf 131948912001035) (lf 14563942549) (lf 14563942549)) (node (lf 4362575917) (lf 1035947767908483112) (lf 4362575917) (lf 4362575917)) (node (lf 53332555800609) (lf 1117002666804510792) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227925) (lf 828755799320117260) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 1117010363385823243) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 981879283209945132) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664621449416) (lf 9150621013826612281444) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3227975) (lf 7969759136447480545306) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 127555698163744) (lf 548883)) (node (lf 10625756967207516225552) (lf 136348502524000) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99740291233317385788735498) (lf 9150666019036560490540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234498218) (lf 137997836664840) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 95118293049477) (lf 819740903416971292) (lf 1071967769371164742) (lf 95118293049477)) (node (lf 1053937981793255562) (lf 1035913683047759900) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311307415701) (lf 900825483422728250) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248952553) (lf 1130514567882424352) (lf 17248952553) (lf 17248952553))) (node (node (lf 7748434236364146507923) (lf 900819990092513334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 981884780365135912) (lf 3959840787) (lf 3959840787)) (node (lf 121510733373595) (lf 954868680561950784) (lf 121510733373595) (lf 121510733373595)) (node (lf 761917) (lf 1044926382142177288) (lf 761917) (lf 761917))) (node (node (lf 85232590957989897477251082) (lf 105562445185088) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140750441873568) (lf 7822239236948668891180) (lf 140750441873568) (lf 140750441873568)) (node (lf 8634112179769926238370) (lf 8855464092651374805076) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277089) (lf 7969903243938975268876) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3514795) (lf 127555698212902) (lf 1597603)) (node (lf 1466531) (lf 1117019160485757030) (lf 1466531) (lf 1466531)) (node (lf 1495254456089526284) (lf 864791190456238134) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 15906726117) (lf 1130500272888872972) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187975) (lf 1116978478823964700) (lf 1187975) (lf 1187975)) (node (lf 130303739125901) (lf 900805693824106524) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038389123694614) (lf 1080973869248479290) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 1130534359494672422) (lf 2023603) (lf 2023603))) (node (node (lf 10537312389) (lf 1116992772206690358) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 900825483422728232) (lf 135802102669479) (lf 135802102669479)) (node (lf 794717) (lf 8634058116775067467840) (lf 794717) (lf 794717)) (node (lf 141303889133760) (lf 7231790286609372577804) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 33537051025421) (lf 1035937872303685643) (lf 33537051025421) (lf 33537051025421)) (node (lf 5704851525) (lf 1053936877918699564) (lf 5704851525) (lf 5704851525)) (node (lf 13208400238163494748198) (lf 8634103164865969160278) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391789) (lf 5903651740395191353366) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1220741) (lf 3285391) (lf 972878686393663536) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 1080949679992406044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16174932169) (lf 8412670160794827784246) (lf 16174932169) (lf 16174932169)) (node (lf 61030076833839) (lf 1130525562193559572) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214731789) (lf 126450682626059) (lf 2214731789) (lf 2214731789)) (node (lf 909359) (lf 981870487116922908) (lf 909359) (lf 909359)) (node (lf 66526426882121) (lf 119853210615866) (lf 66526426882121) (lf 66526426882121)) (node (lf 974951) (lf 1130534360165761072) (lf 974951) (lf 974951))) (node (node (lf 7896026205551422750854) (lf 119856096297018) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2039993) (lf 1026937269984591912) (lf 2039993) (lf 2039993)) (node (lf 6376087639) (lf 8043735289215570313288) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 7453178237092054122508) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682637) (lf 1117009263874179083) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026930679425286276) (lf 8043735273822407524396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659657) (lf 8634112174264247173210) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244351) (lf 1071939182068809750) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13490069641) (lf 3187075) (lf 118759604551750) (lf 13490069641)) (node (lf 162730472685576) (lf 7822239228152575868956) (lf 162730472685576) (lf 162730472685576)) (node (lf 14295916739) (lf 8855419040162426601526) (lf 14295916739) (lf 14295916739)) (node (lf 1076488969238724782) (lf 1130500273828397082) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1543675923) (lf 94564442800139) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 9150638988642703196188) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711885013) (lf 1080990361923141690) (lf 16711885013) (lf 16711885013)) (node (lf 1693419988264583256) (lf 1130522267282505802) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416458889) (lf 136348770959418) (lf 12416458889) (lf 12416458889)) (node (lf 4362559535) (lf 125351037239336) (lf 4362559535) (lf 4362559535)) (node (lf 1585320401323098144) (lf 8486466160781729382484) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3277079) (lf 7969759128750899150860) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 1026940568519524363) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061188665352) (lf 8855419034664868462636) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 61030076801099) (lf 9150666050922397696102) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457353) (lf 828759098794573850) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1071984265401319456) (lf 1138821)) (node (lf 10805813393) (lf 1035953265466703883) (lf 10805813393) (lf 10805813393)) (node (lf 981897982089117834) (lf 963870381587251254) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 1130525561388253192) (lf 1941613) (lf 1941613))) (node (node (lf 774704907479523466) (lf 954848891969896476) (lf 8781623067663315697738) (lf 774704907479523466)) (node (lf 33538124898317) (lf 7379562406379015110684) (lf 33538124898317) (lf 33538124898317)) (node (lf 972894631594852500) (lf 105559559241786) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445818464107210014896) (lf 138004279853088) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1243039678052057092) (lf 963870385144250422) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12282388643) (lf 1116992771199516712) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 8855392024062220468288) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056413) (lf 909828288926007304) (lf 2056413) (lf 2056413))) (node (node (lf 120407194820755) (lf 1035933474257109003) (lf 120407194820755) (lf 120407194820755)) (node (lf 4765294659) (lf 8486322023603420708908) (lf 4765294659) (lf 4765294659)) (node (lf 1603345245797105732) (lf 9150621005030519259220) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3260711) (lf 1044953870201716748) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1044957170481479718) (lf 1409359877)) (node (lf 15235080355) (lf 1117021358502264843) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 8855301946572114755638) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 1130522263121756172) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 100064886702120) (lf 1302667) (lf 1302667)) (node (lf 15906218125) (lf 7896161312436369653788) (lf 15906218125) (lf 15906218125)) (node (lf 1108007568621101266) (lf 116554675683386) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1859795) (lf 1130514568553513002) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 105557411708939) (lf 1237015) (lf 1237015)) (node (lf 1107986675685277846) (lf 105559559241768) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 761885) (lf 1035933474257371200) (lf 761885) (lf 761885)) (node (lf 3318163) (lf 8191020978444014092300) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521677) (lf 981901273039798279) (lf 51129505521677) (lf 51129505521677)) (node (lf 6778691653) (lf 7822284272944942678060) (lf 6778691653) (lf 6778691653)) (node (lf 135805726957799) (lf 8855473100950141190230) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522861) (lf 828753600967917590) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3457393) (lf 882802288686039088) (lf 188423)) (node (lf 88859811120685952352403462) (lf 7379472334386467536924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 131955221397648) (lf 9150539923744552026166) (lf 131955221397648) (lf 131955221397648)) (node (lf 132507192090855) (lf 1130494776001740822) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288604689) (lf 136348502523944) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 8855419025868775440412) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769417) (lf 1080983764853276730) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798647) (lf 16846225592) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563860629) (lf 9328918586) (lf 14563860629) (lf 14563860629)) (node (lf 4094124059) (lf 981902372551442472) (lf 4094124059) (lf 4094124059)) (node (lf 122610177982670) (lf 8855392028460266979400) (lf 122610177982670) (lf 122610177982670)) (node (lf 3211535) (lf 8781343810401557757964) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489084556) (lf 1026938371845161046) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630151028807) (lf 8634031084182186917932) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803301) (lf 1035953265466703968) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408193) (lf 8781650060673777647638) (lf 3408193) (lf 3408193)))) (node (node (node (lf 221195) (lf 3416479) (lf 972888582535184458) (lf 221195)) (node (lf 58827831877675) (lf 8412535038512355262492) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 1053942375477149750) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662171696) (lf 1130514567479771162) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3422773267) (lf 1035922479140667403) (lf 3422773267) (lf 3422773267)) (node (lf 132504104607919) (lf 864785690750451752) (lf 132504104607919) (lf 132504104607919)) (node (lf 52233044189259) (lf 1117024657037197370) (lf 52233044189259) (lf 52233044189259)) (node (lf 141303956185273) (lf 1130534361910591562) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 828750302433935496) (lf 900825487919087680) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 483383) (lf 1035953265466703912) (lf 483383) (lf 483383)) (node (lf 7181492323) (lf 981901273442500692) (lf 7181492323) (lf 7181492323)) (node (lf 3195163) (lf 7453277316283856453644) (lf 3195163) (lf 3195163))) (node (node (lf 14966595743) (lf 1053962168901124186) (lf 14966595743) (lf 14966595743)) (node (lf 119310502109321) (lf 1053936877919010860) (lf 119310502109321) (lf 119310502109321)) (node (lf 13355938164705535475754) (lf 138000118751274) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3375437) (lf 999900282681540634) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155653) (lf 3539277) (lf 1044953871141240858) (lf 155653)) (node (lf 1318945) (lf 125351037239307) (lf 1318945) (lf 1318945)) (node (lf 1044953874296242312) (lf 8855464070661142249516) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 131407546245323) (lf 1130485978969063432) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1400971) (lf 3359103) (lf 1071975470918910040) (lf 1400971)) (node (lf 129204361732267) (lf 864776894657544220) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972254741) (lf 8855464076158700388406) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194345) (lf 1130534358689366042) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013707411) (lf 1116987274916986924) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564880044) (lf 1026915279751708712) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12765570287955625001034) (lf 8412616123096857378880) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1121531562716496056) (lf 5460866824533992112136) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 972878685320413320) (lf 963875879145439243) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4362477601) (lf 1117019159478976552) (lf 4362477601) (lf 4362477601)) (node (lf 15369789635) (lf 1026937269984690260) (lf 15369789635) (lf 15369789635)) (node (lf 3391773) (lf 999900281742016524) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335431) (lf 3490139) (lf 7453277330577507614758) (lf 1335431)) (node (lf 2886000675) (lf 1080989264223535204) (lf 2886000675) (lf 2886000675)) (node (lf 5033730061) (lf 1053942375476838454) (lf 5033730061) (lf 5033730061)) (node (lf 7584194661) (lf 1130485979237498892) (lf 7584194661) (lf 7584194661))) (node (node (lf 385041) (lf 1026906483658555403) (lf 385041) (lf 385041)) (node (lf 11068532859376786292748) (lf 8412580074508629049372) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232775721031) (lf 1116998268757737530) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 138001058676774) (lf 811091) (lf 811091))) (node (node (lf 14295408787) (lf 100064887046198) (lf 14295408787) (lf 14295408787)) (node (lf 12349489300) (lf 119852807700520) (lf 12349489300) (lf 12349489300)) (node (lf 9224371956382669815962) (lf 8486466149786613104704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 5534689831825006821388) (lf 974959) (lf 974959))) (node (node (lf 981871590588432522) (lf 1116998269764829248) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 900814488306401324) (lf 14161584323) (lf 14161584323)) (node (lf 15638241477) (lf 9150566962934502342742) (lf 15638241477) (lf 15638241477)) (node (lf 3457321) (lf 7969687075554907602964) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 1071957877793341482) (lf 9463472261)) (node (lf 1417349) (lf 819740897712603164) (lf 1417349) (lf 1417349)) (node (lf 7449862223) (lf 900819987475267638) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929839) (lf 1130485979774369812) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695879) (lf 105562444922920) (lf 1695879) (lf 1695879)) (node (lf 401455) (lf 8634031075386093895708) (lf 401455) (lf 401455)) (node (lf 1108007568553951382) (lf 1117009263874179130) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958565) (lf 138001058758704) (lf 958565) (lf 958565))) (node (node (lf 10671546515) (lf 116557292929082) (lf 10671546515) (lf 10671546515)) (node (lf 1515703) (lf 954873077803057192) (lf 1515703) (lf 1515703)) (node (lf 1826911) (lf 9150611986836148224064) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 8191029985643268849676) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397525) (lf 1026937269984591883) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182403) (lf 8486367059599694495788) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 1053962166686449754) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359031) (lf 972878684648833046) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3375481) (lf 1071984266475061296) (lf 1368199)) (node (lf 819750800901554310) (lf 8486276978811053899804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839167571) (lf 8634040096878999814198) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994831) (lf 1130522263792844822) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715081) (lf 94561892663307) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622121) (lf 1116978477548699676) (lf 35737416622121) (lf 35737416622121)) (node (lf 136903762043093) (lf 131948912312378) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577781975) (lf 1130525565414785092) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563860617) (lf 128649974464519) (lf 14563860617) (lf 14563860617)) (node (lf 4362575931) (lf 1117010363385823272) (lf 4362575931) (lf 4362575931)) (node (lf 1004422578034032798) (lf 9150548940839411433544) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424531) (lf 828753600296828940) (lf 3424531) (lf 3424531))) (node (node (lf 2214846487) (lf 1080981567373705302) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821732469624815622) (lf 8412679162496524402732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 1117021358502264928) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195205) (lf 1044923084815204378) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3473749) (lf 101165807747104) (lf 286731)) (node (lf 53330676293661) (lf 128652189450336) (lf 53330676293661) (lf 53330676293661)) (node (lf 7181262915) (lf 9150620983040286703660) (lf 7181262915) (lf 7181262915)) (node (lf 131407411765419) (lf 1130496974085505032) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3020136461) (lf 3473791) (lf 7969903274725300846660) (lf 3020136461)) (node (lf 8633859947400709554314) (lf 981870486714007580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726248130400518164) (lf 9150620988537844842550) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194289) (lf 1130500274231050272) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161207443) (lf 864791193073483830) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1116987273641295912) (lf 1466419) (lf 1466419)) (node (lf 12765570287405265141786) (lf 9150485886046581620800) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 958525) (lf 7969714090555602108424) (lf 958525) (lf 958525))) (node (node (lf 50031738707987) (lf 981890281211904064) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197630113) (lf 819749694074175532) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 1117009263874277460) (lf 15504007331) (lf 15504007331)) (node (lf 3178785) (lf 909804095509413900) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3408225) (lf 909828290939273254) (lf 1597579)) (node (lf 6644129827) (lf 1053968765970890854) (lf 6644129827) (lf 6644129827)) (node (lf 1495254456089526340) (lf 7822284278442500816950) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7315693613) (lf 1130494775330652172) (lf 7315693613) (lf 7315693613))) (node (node (lf 647215) (lf 1080949679992307723) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 9150449837458353291292) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 109957605818426) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 1130525563401519142) (lf 2056439) (lf 2056439))) (node (node (lf 1220741) (lf 1035927979182309430) (lf 1220741) (lf 1220741)) (node (lf 11437512780695877238806) (lf 128649974464552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761947) (lf 981890278326222912) (lf 761947) (lf 761947)) (node (lf 17249018097) (lf 6272559594774731063308) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537319477275) (lf 963880280480464968) (lf 33537319477275) (lf 33537319477275)) (node (lf 1017928978064244931) (lf 94564442914860) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029808136231) (lf 1080981565830070358) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244331) (lf 972878684514615316) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 1044957170749915178) (lf 10000375941)) (node (lf 1368103) (lf 981870486713860124) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 9150485880549023481910) (lf 14966972619) (lf 14966972619)) (node (lf 7584210991) (lf 1130496974890811412) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842271574581133446) (lf 6442778635) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 963856088607408156) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 1035945568885194810) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 999895882152001584) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429708439) (lf 117653516009483) (lf 14429708439) (lf 14429708439)) (node (lf 16711622839) (lf 963886874261880872) (lf 16711622839) (lf 16711622839)) (node (lf 53332690001951) (lf 9150639008433912496192) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326217) (lf 6272586616372495335436) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 1053958870366240852) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182341) (lf 900814489917128748) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 8634103167064992415834) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506491) (lf 1044942875756363798) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3473785) (lf 999906881764573252) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 819740897981153308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839151123) (lf 8412697182392592056374) (lf 5839151123) (lf 5839151123)) (node (lf 8855513644349823500462) (lf 1130491477735243802) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1319057) (lf 864785690750451723) (lf 1319057) (lf 1319057)) (node (lf 62126769446953) (lf 9150611967044938924060) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711885015) (lf 1080989262411497530) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 138003608223814) (lf 2039929) (lf 2039929))) (node (node (lf 12416360585) (lf 131950724382778) (lf 12416360585) (lf 12416360585)) (node (lf 4362575901) (lf 1053962166686400552) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348696) (lf 8855464086054305038408) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162391) (lf 7231889365801174908940) (lf 3162391) (lf 3162391))) (node (node (lf 253979) (lf 1117010364661170262) (lf 253979) (lf 253979)) (node (lf 40136939708425) (lf 8412697176895033917484) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 8855491123045232099428) (lf 1925227) (lf 1925227)) (node (lf 3260743) (lf 8191120065332397817882) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 1071957877122252832) (lf 548899)) (node (lf 10805829789) (lf 136347495694347) (lf 10805829789) (lf 10805829789)) (node (lf 120410416439491) (lf 864791188308705334) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224444023324234301610) (lf 1130514566271811592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6346382602072256233604) (lf 85765799510027) (lf 1071978764487606342) (lf 6346382602072256233604)) (node (lf 1417261) (lf 1053928081825677340) (lf 1417261) (lf 1417261)) (node (lf 121510330671253) (lf 954868679756480570) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419314353) (lf 1130522264463933472) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1220629) (lf 954863185621057590) (lf 1220629) (lf 1220629)) (node (lf 1499315) (lf 100062001020968) (lf 1499315) (lf 1499315)) (node (lf 122610245066955) (lf 8412670166292385923136) (lf 122610245066955) (lf 122610245066955)) (node (lf 1711431637323710524) (lf 828759097586614280) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85232590957989897410068490) (lf 1026926277217255488) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140750441808032) (lf 8043600165833586163756) (lf 140750441808032) (lf 140750441808032)) (node (lf 1876069) (lf 9150611997831264501844) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 8191264172823892541452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 1071957877524906022) (lf 7158066364012550996100)) (node (lf 1859747) (lf 1117019159478976523) (lf 1859747) (lf 1859747)) (node (lf 12249124504285399777292) (lf 8412580088802280210486) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 15906726061) (lf 101164465954828) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302673) (lf 94567328481320) (lf 1302673) (lf 1302673)) (node (lf 11879686285) (lf 8412616103305648078876) (lf 11879686285) (lf 11879686285)) (node (lf 135804653084887) (lf 1117002666804314170) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 1130500274902138922) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670533) (lf 1116992771199516683) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 954868679756480552) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 8855419045659984740416) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 666609715362562060) (lf 3187075) (lf 3187075))) (node (node (lf 51129237069837) (lf 1117002667811340360) (lf 51129237069837) (lf 51129237069837)) (node (lf 6778593349) (lf 1080958476085575724) (lf 6778593349) (lf 6778593349)) (node (lf 13208400242012120989734) (lf 8855464093750886432854) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3440941) (lf 1044919786011836438) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 999900284157935664) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 6715389547731715719196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174882961) (lf 8486457137089800208438) (lf 16174882961) (lf 16174882961)) (node (lf 7449960527) (lf 1130534358286712852) (lf 7449960527) (lf 7449960527))) (node (node (lf 3288473613) (lf 126453166161960) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 8412697168098940895260) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 1026940568519524410) (lf 53332287332425) (lf 53332287332425)) (node (lf 974935) (lf 138002266783818) (lf 974935) (lf 974935))) (node (node (lf 10805764245) (lf 6442926087) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 1053958868151468072) (lf 16711688377) (lf 16711688377)) (node (lf 6376087631) (lf 954873078608461896) (lf 6376087631) (lf 6376087631)) (node (lf 3260685) (lf 7969687071156861091852) (lf 3260685) (lf 3260685))) (node (node (lf 121506572181645) (lf 1117009265149542484) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670170696942895236) (lf 954857685445673004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803303) (lf 8855473103149164445786) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277119) (lf 1044953870872805398) (lf 3277119) (lf 3277119)))) (node (node (node (lf 900799099506311300) (lf 3219847) (lf 122058139484230) (lf 900799099506311300)) (node (lf 1333091880732508168) (lf 7896026204447548293148) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14295916691) (lf 9150566945342316298294) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 138001058578458) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 1026915279751708683) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491191824) (lf 9150666010240467468316) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711885001) (lf 1117019159478976570) (lf 16711885001) (lf 16711885001)) (node (lf 206716307144792) (lf 999910175803162698) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14563942537) (lf 900825483422728199) (lf 14563942537) (lf 14563942537)) (node (lf 532539) (lf 126450683084840) (lf 532539) (lf 532539)) (node (lf 1859683) (lf 8634040113371674230868) (lf 1859683) (lf 1859683)) (node (lf 3293463) (lf 8191120057635816423436) (lf 3293463) (lf 3293463))) (node (node (lf 778271) (lf 1026940571136852058) (lf 778271) (lf 778271)) (node (lf 14564270277) (lf 9150566939844758159404) (lf 14564270277) (lf 14564270277)) (node (lf 61030076604459) (lf 9150666053121420951658) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162443) (lf 882806692369694746) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 6494019617145101828134) (lf 1204357)) (node (lf 12953329821) (lf 1035953267949748324) (lf 12953329821) (lf 12953329821)) (node (lf 1053955576127045770) (lf 981884780365168694) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194667) (lf 138004279656456) (lf 7584194667) (lf 7584194667))) (node (node (lf 774704907278172292) (lf 954848892238331932) (lf 1044957172897398858) (lf 774704907278172292)) (node (lf 59926403964941) (lf 7822284264148849655836) (lf 59926403964941) (lf 59926403964941)) (node (lf 990909030104334484) (lf 1026926274868150330) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958563) (lf 1130534359092019232) (lf 958563) (lf 958563))) (node (node (lf 1220755) (lf 981884780365135879) (lf 1220755) (lf 1220755)) (node (lf 12282388627) (lf 105557411708968) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 9150539929242110165056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105581) (lf 972878683709308936) (lf 2105581) (lf 2105581))) (node (node (lf 711654513434574986) (lf 1053947873035026443) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 8633895976193365557292) (lf 5033730115) (lf 5033730115)) (node (lf 1603345246266892356) (lf 8855491114249139077204) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3309863) (lf 8781623033578455236620) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 828759099868315690) (lf 4630585349)) (node (lf 12013887651) (lf 1117021359777448042) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 9150449851752004452406) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 999876090942701580) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 3892641803) (lf 1433739) (lf 1433739)) (node (lf 1062946280693907596) (lf 8043735265026314502172) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 999917878962176150) (lf 1026937269984591930) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1859763) (lf 1130525563669954602) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856606773254) (lf 105562444922938) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 1026926274868150312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 1053947873035288640) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 1044916486805815308) (lf 3350935) (lf 3350935))) (node (node (lf 33537050976269) (lf 981901273039798283) (lf 33537050976269) (lf 33537050976269)) (node (lf 5704818693) (lf 7896071249239915102252) (lf 5704818693) (lf 5704818693)) (node (lf 131407277777063) (lf 9150639020528540401750) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178801) (lf 1044926383081701398) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3482023) (lf 7969876242132420296752) (lf 319495)) (node (lf 100617059360931) (lf 7822194192156302082076) (lf 100617059360931) (lf 100617059360931)) (node (lf 16107815056) (lf 8043744286519220420662) (lf 16107815056) (lf 16107815056)) (node (lf 132507192090831) (lf 1130496975025029142) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9731940489) (lf 136348770959400) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 9150566931048665137180) (lf 16040452267) (lf 16040452267)) (node (lf 12691792317210438565960) (lf 1117012562409111610) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986667575) (lf 130854232694894) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805764233) (lf 125351036928011) (lf 10805764233) (lf 10805764233)) (node (lf 3959840811) (lf 117654187327528) (lf 3959840811) (lf 3959840811)) (node (lf 1004422578034032798) (lf 9150539933640156676168) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244303) (lf 7453205258689818394636) (lf 3244303) (lf 3244303))) (node (node (lf 990878240020267148) (lf 1026938369496236043) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 8855392013067104190508) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789388489) (lf 1053967664244621408) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440961) (lf 1071984264730230806) (lf 3440961) (lf 3440961)))) (node (node (node (lf 352267) (lf 3441021) (lf 999910180299456586) (lf 352267)) (node (lf 90067113590792198824411146) (lf 8486322014807327686684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569923) (lf 1080963973644025910) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792662171696) (lf 1130522264061280282) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5570256915) (lf 1053936880133685292) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607917) (lf 954857684640038952) (lf 132504104607917) (lf 132504104607917)) (node (lf 51133398212635) (lf 7822320312737077985344) (lf 51133398212635) (lf 51133398212635)) (node (lf 136904835801273) (lf 138004280361054) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 972865490509791368) (lf 954868679756480519) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 483359) (lf 1053967664244621352) (lf 483359) (lf 483359)) (node (lf 6913024067) (lf 8412697198885266473044) (lf 6913024067) (lf 6913024067)) (node (lf 3244315) (lf 1044931879968833548) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 1117012562409111559) (lf 10671579287) (lf 10671579287)) (node (lf 128106595131529) (lf 1080958476085887020) (lf 128106595131529) (lf 128106595131529)) (node (lf 13355938164705535279146) (lf 138003608412254) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3391821) (lf 127555698114586) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 828753601639006240) (lf 286725)) (node (lf 35736342749213) (lf 126452897726560) (lf 35736342749213) (lf 35736342749213)) (node (lf 1663051) (lf 9150611975841031946284) (lf 1663051) (lf 1663051)) (node (lf 130307900137643) (lf 1130488177992351752) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1663115) (lf 3383707) (lf 127558248497246) (lf 1663115)) (node (lf 129204227498147) (lf 900805692213379100) (lf 129204227498147) (lf 129204227498147)) (node (lf 102762974726248130400632900) (lf 9150611981338590085174) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 1130494776672829472) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 100064618299446) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 1035922479140667432) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12765570287955625000986) (lf 8486403099391829803072) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1153058409375531192) (lf 6272523563778688778248) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1269787) (lf 963875882702389312) (lf 1269787) (lf 1269787)) (node (lf 1441187618913386528) (lf 1080992560946429992) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15369789603) (lf 1035944469373648980) (lf 15369789603) (lf 15369789603)) (node (lf 3473693) (lf 127555697999884) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3539291) (lf 8781442903887011250214) (lf 1597575)) (node (lf 3422871587) (lf 1117018059967332363) (lf 3422871587) (lf 3422871587)) (node (lf 7315480589) (lf 1080963973643714614) (lf 7315480589) (lf 7315480589)) (node (lf 925805) (lf 1130488178260787212) (lf 925805) (lf 925805))) (node (node (lf 647185) (lf 1026906486276390940) (lf 647185) (lf 647185)) (node (lf 11068532865973856059404) (lf 8486367050803601473564) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 52232775720983) (lf 954873077803057210) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 1130511269750145062) (lf 811059) (lf 811059))) (node (node (lf 10537312389) (lf 1026920777309929483) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 6442926120) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 8634040102376557953088) (lf 1810525) (lf 1810525)) (node (lf 974943) (lf 5682263784414951669772) (lf 974943) (lf 974943))) (node (node (lf 1286173) (lf 1116998268757737483) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 954857684640153644) (lf 15235326147) (lf 15235326147)) (node (lf 1062977070778040516) (lf 1026938369496318038) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522857) (lf 828753600833699860) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 7969876238833885413418) (lf 10000343173)) (node (lf 1876141) (lf 85765799608348) (lf 1876141) (lf 1876141)) (node (lf 1695947) (lf 8412616117599299239990) (lf 1695947) (lf 1695947)) (node (lf 7584211047) (lf 1130488178797658132) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433759) (lf 109960223064104) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 8855392004271011168284) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 981902372551442490) (lf 1777753) (lf 1777753)) (node (lf 958549) (lf 138000521019440) (lf 958549) (lf 958549))) (node (node (lf 12282159251) (lf 116553870163979) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 1026930672914726952) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 8634112159970596012096) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 8781325796003048243212) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397517) (lf 1026937272601968724) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377215173) (lf 8633941012189639344172) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071984270166999206) (lf 1080983764853325914) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359035) (lf 999900282413105174) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3408249) (lf 107764488126532) (lf 1122313)) (node (lf 1035923583015338118) (lf 8633850931400998748188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 8855401025763917086774) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994799) (lf 1130525562327777302) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456905) (lf 94567328596012) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 8486529180390187106332) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564384981) (lf 136347495694394) (lf 14564384981) (lf 14564384981)) (node (lf 16577781943) (lf 1130534361507938372) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139159) (lf 128649974464523) (lf 14564139159) (lf 14564139159)) (node (lf 4094124077) (lf 119853210615848) (lf 4094124077) (lf 4094124077)) (node (lf 53332690051161) (lf 981894676372734024) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178773) (lf 7453232280287582666764) (lf 3178773) (lf 3178773))) (node (node (lf 270367) (lf 1080981567642140758) (lf 270367) (lf 270367)) (node (lf 98531217821735768159698950) (lf 8486466138791496826924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129425608) (lf 1117024657037197408) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162439) (lf 828753601236353050) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 972878685319921696) (lf 548875)) (node (lf 10625612834976808796176) (lf 131950455947360) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7181393995) (lf 8855491092258906521644) (lf 7181393995) (lf 7181393995)) (node (lf 129207851638955) (lf 1130500272620437512) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 1044953873959813188) (lf 80999653353768227677749252)) (node (lf 1053937981860438154) (lf 85768349892636) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311307530437) (lf 9150639002936354357302) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175177961) (lf 1130511269347491872) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013756563) (lf 864791188308672523) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 100059450884136) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350219) (lf 7896161332227578953792) (lf 122610379350219) (lf 122610379350219)) (node (lf 893021) (lf 1044923083607244808) (lf 893021) (lf 893021))) (node (node (lf 85231410240267290920763402) (lf 105562176749632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115221553312) (lf 7084369473998944649260) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772442819) (lf 8486529211176512684116) (lf 15772442819) (lf 15772442819)) (node (lf 3211553) (lf 999876089399001100) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3440993) (lf 972878685722574886) (lf 1335443)) (node (lf 1368227) (lf 1080990361923141643) (lf 1368227) (lf 1368227)) (node (lf 1495245658788495372) (lf 7896071254737473241142) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 892973) (lf 1130496974353940492) (lf 892973) (lf 892973))) (node (node (lf 81605370723245044590002182) (lf 1116978478555529244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577771) (lf 7822320292945868685340) (lf 130304007577771) (lf 130304007577771)) (node (lf 103367511432038939215151126) (lf 1026930672914726970) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 127554489851942) (lf 2023651) (lf 2023651))) (node (node (lf 14295408773) (lf 1053942377691824182) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 131948912001064) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 8412697187890150195264) (lf 6241869853) (lf 6241869853)) (node (lf 17249018049) (lf 6493920523659648335884) (lf 17249018049) (lf 17249018049))) (node (node (lf 15944730714125) (lf 109960223260744) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1026915279751823404) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 1117010363385905238) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260715) (lf 1044953870738587668) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1155205) (lf 3506539) (lf 1071984266072408106) (lf 1155205)) (node (lf 30239321546787) (lf 85768349745180) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040714443) (lf 8043735279319965663286) (lf 16040714443) (lf 16040714443)) (node (lf 7449960551) (lf 1130500273425743892) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187857) (lf 125351036780555) (lf 1187857) (lf 1187857)) (node (lf 385063) (lf 8412679153700431380508) (lf 385063) (lf 385063)) (node (lf 53332287348809) (lf 1080981565829988410) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 1130525564072607792) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 117657073008698) (lf 14429905047) (lf 14429905047)) (node (lf 1581241) (lf 981901273039798312) (lf 1581241) (lf 1581241)) (node (lf 6510338127) (lf 9150666030031676768320) (lf 6510338127) (lf 6510338127)) (node (lf 3178765) (lf 828747003226963980) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 1080980468130512980) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276696404162) (lf 8633977040986658373676) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789404901) (lf 8855464095949909688410) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522875) (lf 999881586957139990) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 127556503666756) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 7084369465202851627036) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430150867) (lf 8486484158687564480566) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913600174) (lf 1130494776270176282) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1450129) (lf 954857688062918700) (lf 1450129) (lf 1450129)) (node (lf 62125695639569) (lf 8855473069064303984668) (lf 62125695639569) (lf 62125695639569)) (node (lf 136903762026697) (lf 1117018059967332410) (lf 136903762026697) (lf 136903762026697)) (node (lf 1693419988264583256) (lf 16846225478) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14563844233) (lf 136348502523962) (lf 14563844233) (lf 14563844233)) (node (lf 4094009373) (lf 1080983764853276712) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517664) (lf 963886874932985940) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211543) (lf 765688907164893196) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 119856096346202) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 8486484153190006341676) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030211084363) (lf 9150666049822886068324) (lf 61030211084363) (lf 61030211084363)) (node (lf 3293511) (lf 1044928582373425178) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 127554086813728) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 136348770959456) (lf 106113677910173) (lf 106113677910173)) (node (lf 129207314800843) (lf 900819985864540214) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224435015574619766954) (lf 1130522262853320712) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 702640716170477700) (lf 85771235573788) (lf 130857453862982) (lf 702640716170477700)) (node (lf 33538393350187) (lf 1080949679992553500) (lf 33538393350187) (lf 33538393350187)) (node (lf 990910679573217476) (lf 963875879145439290) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16175145137) (lf 999887086058979360) (lf 16175145137) (lf 16175145137))) (node (node (lf 1243008891726479364) (lf 954863185889493046) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1466531) (lf 1026920777309929512) (lf 1466531) (lf 1466531)) (node (lf 122610245066907) (lf 8486457142587358347328) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105595) (lf 882806691161735176) (lf 2105595) (lf 2105595))) (node (node (lf 120407194837147) (lf 1026926274868150283) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027619828400288) (lf 819749696624312364) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 13134604257418382426180) (lf 8634112170965712289876) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211559) (lf 1044946173620207628) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3375461) (lf 127554489466918) (lf 1089541)) (node (lf 11476983971) (lf 1117019160754192486) (lf 11476983971) (lf 11476983971)) (node (lf 1495254456089477132) (lf 8486367065097252634678) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16175177957) (lf 137998105100300) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433745) (lf 100064618266664) (lf 1433745) (lf 1433745)) (node (lf 15906250925) (lf 8633977032190565351452) (lf 15906250925) (lf 15906250925)) (node (lf 122610110881943) (lf 963886874261880890) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 138001058709546) (lf 2056403) (lf 2056403))) (node (node (lf 14295474325) (lf 1116992772475125814) (lf 14295474325) (lf 14295474325)) (node (lf 828762948696850582) (lf 963875879145439272) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 761941) (lf 9150566950839874437184) (lf 761941) (lf 761941)) (node (lf 3195139) (lf 7453151215494289850380) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 963886877550231636) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 1116987273641410604) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777123) (lf 9150611998930776129622) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457325) (lf 7969714098252183502870) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3408241) (lf 127555698294832) (lf 1613957)) (node (lf 88859811120682653817520134) (lf 774704901707366428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16107815112) (lf 8634031089679745056822) (lf 16107815112) (lf 16107815112)) (node (lf 7449927759) (lf 1130488178931875862) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731785) (lf 128652189450280) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 8486484144393913319452) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 1035947767908483130) (lf 66526963769429) (lf 66526963769429)) (node (lf 974903) (lf 138003608961118) (lf 974903) (lf 974903))) (node (node (lf 10134659209) (lf 9060483130) (lf 10134659209) (lf 10134659209)) (node (lf 4094124083) (lf 1080980466318344232) (lf 4094124083) (lf 4094124083)) (node (lf 122610245099727) (lf 8412670170690432434248) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293453) (lf 8191048000041778364428) (lf 3293453) (lf 3293453))) (node (node (lf 720662262378037388) (lf 117656804655190) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026937276495052932) (lf 8412670155297269645356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789404873) (lf 8855491117547673960538) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309887) (lf 8781623039076013375510) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1138699) (lf 3375485) (lf 15570763846) (lf 1138699)) (node (lf 162730942472200) (lf 8043600157037493141532) (lf 162730942472200) (lf 162730942472200)) (node (lf 14698602707) (lf 1026920777310273590) (lf 14698602707) (lf 14698602707)) (node (lf 62129856946225) (lf 1130511268944838682) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491159056) (lf 819749693805658152) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1117012018962530504) (lf 1080992560946430010) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 141303956299961) (lf 1130525565817438282) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14564139169) (lf 900825487650652224) (lf 14564139169) (lf 14564139169)) (node (lf 532535) (lf 131948912312360) (lf 532535) (lf 532535)) (node (lf 6913040483) (lf 8855401042256591503444) (lf 6913040483) (lf 6913040483)) (node (lf 3326231) (lf 8781415867995595816972) (lf 3326231) (lf 3326231))) (node (node (lf 10805829787) (lf 1035947770123173978) (lf 10805829787) (lf 10805829787)) (node (lf 15638012101) (lf 1026915279752134700) (lf 15638012101) (lf 15638012101)) (node (lf 58830516477995) (lf 137997837049864) (lf 58830516477995) (lf 58830516477995)) (node (lf 3195211) (lf 909828290133966874) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 828755801064947750) (lf 1335429)) (node (lf 12953329809) (lf 1053967664244621323) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173398212746) (lf 100062001053750) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7315742821) (lf 1130534357481406472) (lf 7315742821) (lf 7315742821))) (node (node (lf 139275) (lf 963856091224653852) (lf 1044957173836922968) (lf 139275)) (node (lf 33538393350157) (lf 7896071240443822080028) (lf 33538393350157) (lf 33538393350157)) (node (lf 990910679573102740) (lf 1035933474257109050) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 958515) (lf 1130496976098770982) (lf 958515) (lf 958515))) (node (node (lf 14295408787) (lf 981884783653765174) (lf 14295408787) (lf 14295408787)) (node (lf 1515699) (lf 109955995090984) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 8043744292016778559552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105565) (lf 999900281473581064) (lf 2105565) (lf 2105565))) (node (node (lf 8043492070650799079562) (lf 1053947875249963072) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 8855256905078282829868) (lf 5033746499) (lf 5033746499)) (node (lf 15638241507) (lf 9150639019429028773972) (lf 15638241507) (lf 15638241507)) (node (lf 3326247) (lf 8781650055176219508748) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 972878685991010346) (lf 1409392645)) (node (lf 15235113123) (lf 1117024657037197323) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 7822320307239519846454) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929895) (lf 1130525561656688652) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695883) (lf 9328607272) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 954848889352650780) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 1035944469373550650) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1728691) (lf 138004279935018) (lf 1728691) (lf 1728691))) (node (node (lf 10256777031044682629126) (lf 109960223064122) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986675685179542) (lf 1053947873035026472) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832853149) (lf 1080969471202164800) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 8781316788803793485836) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280076) (lf 116557293027412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681115941660810297348) (lf 8043645201829859950636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288167) (lf 9150666042126304673878) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211569) (lf 1044928582104989718) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3359091) (lf 972874282441424944) (lf 581639)) (node (lf 127005338427555) (lf 8043555121041219354652) (lf 127005338427555) (lf 127005338427555)) (node (lf 131955221397648) (lf 963870382258569270) (lf 131955221397648) (lf 131955221397648)) (node (lf 132507192090799) (lf 1130500273559961622) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715085) (lf 819749693805658123) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 1026906483659112476) (lf 16040452263) (lf 16040452263)) (node (lf 12691900403601495457864) (lf 125351037239354) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16712130791) (lf 138004682702958) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458903) (lf 125353654517818) (lf 12416458903) (lf 12416458903)) (node (lf 3959840795) (lf 1026938369496236072) (lf 3959840795) (lf 3959840795)) (node (lf 122610177982622) (lf 8043744296414825070664) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260687) (lf 1044923083875680268) (lf 3260687) (lf 3260687))) (node (node (lf 990879889489035404) (lf 1026938372113596502) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687948871) (lf 9150539918246993887276) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 1080989262411497568) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506497) (lf 6272613645666841002010) (lf 3506497) (lf 3506497)))) (node (node (node (lf 614411) (lf 3473789) (lf 127556906319946) (lf 614411)) (node (lf 90068884478223274941366282) (lf 8633895967397272535068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569875) (lf 1116992771199860790) (lf 14698569875) (lf 14698569875)) (node (lf 202317723697200) (lf 999883787524096026) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 82814444134824463330082835) (lf 1080958476085461003) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132503030833297) (lf 963864884028997672) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909905995) (lf 7896107289032050409536) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153058410315186392) (lf 1071978764957499486) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 972878685320429716) (lf 954868679756480523) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 450607) (lf 1080989262411497512) (lf 450607) (lf 450607)) (node (lf 6913024035) (lf 8486484175180238897236) (lf 6913024035) (lf 6913024035)) (node (lf 3277083) (lf 882806691430170636) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 1117012562409111563) (lf 14966579355) (lf 14966579355)) (node (lf 15638143177) (lf 1116987273641721900) (lf 15638143177) (lf 15638143177)) (node (lf 13355929156955920744490) (lf 138004682154094) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3440973) (lf 1071957876719599642) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 1044926383752790048) (lf 548869)) (node (lf 53328528793629) (lf 126450683084811) (lf 53328528793629) (lf 53328528793629)) (node (lf 7181295691) (lf 8634112148975479734316) (lf 7181295691) (lf 7181295691)) (node (lf 131407411962059) (lf 1130491476527284232) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 3408255) (lf 1071978769453793374) (lf 1155085)) (node (lf 129204361715875) (lf 954848888547131420) (lf 129204361715875) (lf 129204361715875)) (node (lf 102762974726248130400632852) (lf 8634112154473037873206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952559) (lf 1130496975696117792) (lf 17248952559) (lf 17248952559))) (node (node (lf 10403111059) (lf 100059450884107) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564880016) (lf 1053936877918584872) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12765570287955624935450) (lf 8633977051981774651456) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2056427) (lf 7453115184498247565320) (lf 2056427) (lf 2056427))) (node (node (lf 50029725442067) (lf 981890277923356679) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115288670369) (lf 1117021358502264872) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 1053958868151566420) (lf 15772475619) (lf 15772475619)) (node (lf 3490077) (lf 1071957875780075532) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3318163) (lf 882806693175001126) (lf 1204363)) (node (lf 6644097059) (lf 1117018061242564708) (lf 6644097059) (lf 6644097059)) (node (lf 6241689613) (lf 1116992771199549494) (lf 6241689613) (lf 6241689613)) (node (lf 7584194605) (lf 720652914045222924) (lf 7584194605) (lf 7584194605))) (node (node (lf 647179) (lf 1035913683047514123) (lf 647179) (lf 647179)) (node (lf 11068532865974057410572) (lf 8633941003393546321948) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 48934106488855) (lf 963880277192015930) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 137999849930790) (lf 679987) (lf 679987))) (node (node (lf 1286293) (lf 1026920779927552054) (lf 1286293) (lf 1286293)) (node (lf 3691405335) (lf 125351036928040) (lf 3691405335) (lf 3691405335)) (node (lf 6510321755) (lf 8855401031261475225664) (lf 6510321755) (lf 6510321755)) (node (lf 909407) (lf 5903624713299868942348) (lf 909407) (lf 909407))) (node (node (lf 18143888236565) (lf 1116998270033264704) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 963864884029112364) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1035945568885276758) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 1044926382947483668) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122437) (lf 3391851) (lf 7969903260431649685546) (lf 1122437)) (node (lf 1876101) (lf 864776894657396764) (lf 1876101) (lf 1876101)) (node (lf 1827023) (lf 8486403093894271664182) (lf 1827023) (lf 1827023)) (node (lf 62129856897071) (lf 1130491477332590612) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695903) (lf 116557292929064) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 9150539909450900865052) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 117654187327546) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 1130514568956166192) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 116557561364538) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 1053952271081603112) (lf 12953526455) (lf 12953526455)) (node (lf 6510338139) (lf 9150620994035402981440) (lf 6510338139) (lf 6510338139)) (node (lf 3260681) (lf 5903651734897633214476) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682651) (lf 1035944471588290644) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111478853765) (lf 8855301941074556616748) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108013067185963174) (lf 1117012562409160794) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391803) (lf 127555698081814) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926016521) (lf 3424633) (lf 909834889216999492) (lf 40134926016521)) (node (lf 1035927981061849222) (lf 8855211860285916020764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107619411) (lf 9150548930943806783542) (lf 6107619411) (lf 6107619411)) (node (lf 1080995317913796814) (lf 138004279771158) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1187977) (lf 864785690750451719) (lf 1187977) (lf 1187977)) (node (lf 62125695672361) (lf 8634103132980131954716) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762043081) (lf 1035953265466703930) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577650871) (lf 138002265882694) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805747849) (lf 128652189450298) (lf 10805747849) (lf 10805747849)) (node (lf 4094124061) (lf 1026940568519524392) (lf 4094124061) (lf 4094124061)) (node (lf 53332690018337) (lf 1053952271081799752) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195157) (lf 8191102043237306908684) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 1117010364392734806) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 8855401020266358947884) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465800) (lf 8855473108646722584676) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3211591) (lf 828755800259641370) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 999900283084193824) (lf 286739)) (node (lf 10625756950164884652048) (lf 131948912312331) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979639883) (lf 9150638997438796218412) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234498250) (lf 138001058430984) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 95118293082253) (lf 85770966990876) (lf 999910174259494982) (lf 95118293082253)) (node (lf 1053936882281627786) (lf 1026906483658801180) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510599237829) (lf 9150666024534118629430) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175177905) (lf 137999447277600) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161240211) (lf 864791193341919286) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 864791188308672552) (lf 3959840803) (lf 3959840803)) (node (lf 122610379350171) (lf 8043735284817523802176) (lf 122610379350171) (lf 122610379350171)) (node (lf 892989) (lf 828753600028393480) (lf 892989) (lf 892989))) (node (node (lf 85232590831888008332066826) (lf 105559559241739) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750441873584) (lf 7379517379178834346028) (lf 140750441873584) (lf 140750441873584)) (node (lf 15772442787) (lf 8634103163766457532500) (lf 15772442787) (lf 15772442787)) (node (lf 3244321) (lf 1071933684510670860) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3490145) (lf 999900283486847014) (lf 1597587)) (node (lf 1400995) (lf 1080990363735162982) (lf 1400995) (lf 1400995)) (node (lf 1495254454881517580) (lf 8043645207327418089526) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16175177963) (lf 792710508083281932) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187979) (lf 1116978477548142603) (lf 1187979) (lf 1187979)) (node (lf 11611234445) (lf 8043681221830785957916) (lf 11611234445) (lf 11611234445)) (node (lf 103367511405016791359471638) (lf 1035937872303685690) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023635) (lf 138004279902246) (lf 2023635) (lf 2023635))) (node (node (lf 1745045) (lf 1080963975456096310) (lf 1745045) (lf 1745045)) (node (lf 101717107859607) (lf 136347495383080) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 8486484164185122619456) (lf 6510321749) (lf 6510321749)) (node (lf 17248952513) (lf 828743704692031500) (lf 17248952513) (lf 17248952513))) (node (node (lf 33537051025429) (lf 1035937874518523976) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734143692867) (lf 1035922479140782124) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400242012121219110) (lf 8486529212276024311894) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309867) (lf 1071984264596013076) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3539307) (lf 101166881488944) (lf 13221601413)) (node (lf 56628540153895) (lf 1026906483658653724) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040845519) (lf 954863183003811894) (lf 16040845519) (lf 16040845519)) (node (lf 61030076833871) (lf 1130514567077117972) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1140957193) (lf 125353654517800) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 8855401011470265925660) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 1117010363385823290) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 138004279984176) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 119852807700491) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711688377) (lf 116554675683368) (lf 16711688377) (lf 16711688377)) (node (lf 6510338079) (lf 7896161336625625464904) (lf 6510338079) (lf 6510338079)) (node (lf 3195149) (lf 693631313126834188) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682645) (lf 1117009264881107028) (lf 121506840682645) (lf 121506840682645)) (node (lf 954873085387358340) (lf 7896161321232462676012) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835916005) (lf 9150612001129799385178) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162431) (lf 127553415725078) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9740205152083120300038) (lf 3539321) (lf 1071964475802632260) (lf 9740205152083120300038)) (node (lf 162730942472230) (lf 7379517370382741323804) (lf 162730942472230) (lf 162730942472230)) (node (lf 14698586323) (lf 8634058111277509328950) (lf 14698586323) (lf 14698586323)) (node (lf 1080995317645164718) (lf 1130496975293464602) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1204243) (lf 94567060471852) (lf 1204243) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 9150620974244193681436) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564368585) (lf 1053968763756265530) (lf 14564368585) (lf 14564368585)) (node (lf 206716307161204) (lf 138004682096710) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14564139157) (lf 136347495383051) (lf 14564139157) (lf 14564139157)) (node (lf 4362559543) (lf 1117012562409111592) (lf 4362559543) (lf 4362559543)) (node (lf 1585320401457348640) (lf 8412679184486756958292) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227927) (lf 7453250294686092181516) (lf 3227927) (lf 3227927))) (node (node (lf 253975) (lf 1026940568519524359) (lf 253975) (lf 253975)) (node (lf 48933166948361) (lf 8634058105779951190060) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930564976683) (lf 9150639029324633423974) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342663) (lf 8781415875692177211418) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3227993) (lf 1044953871543894048) (lf 1106053)) (node (lf 12953329823) (lf 1035953267681312868) (lf 12953329823) (lf 12953329823)) (node (lf 129207314768067) (lf 954863182198292534) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224444022773874507946) (lf 999873891919446024) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 774698310208405636) (lf 864776894657298443) (lf 1044953874362466378) (lf 774698310208405636)) (node (lf 26941055131661) (lf 1116978477548388380) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573217428) (lf 981890277923356730) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17248952497) (lf 1130525562998865952) (lf 17248952497) (lf 17248952497))) (node (node (lf 10182981046450943836164) (lf 963870384875814966) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466515) (lf 1080963973643681832) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 8634031095177303195712) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056429) (lf 101164197134344) (lf 2056429) (lf 2056429))) (node (node (lf 120407060603027) (lf 1035933476472012864) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 8412535047308448284716) (lf 1597507) (lf 1597507)) (node (lf 1603345246266892386) (lf 8855473099850629562452) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3227943) (lf 8781559983183671934988) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3391845) (lf 1044953871946547238) (lf 872488965)) (node (lf 12013854883) (lf 1080992562758418538) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 8633941017687197483062) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 1130514566540247052) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695889) (lf 100059182333963) (lf 1695889) (lf 1695889)) (node (lf 130304007577741) (lf 9150485866255372320796) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804653068439) (lf 981901273039798330) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056371) (lf 138000118366250) (lf 2056371) (lf 2056371))) (node (node (lf 14295408773) (lf 105562176487482) (lf 14295408773) (lf 14295408773)) (node (lf 1107986675685277862) (lf 981890277923356712) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241820701) (lf 1026926274868412480) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 7969660049559096819724) (lf 3285391) (lf 3285391))) (node (node (lf 33537319477269) (lf 963886877818667092) (lf 33537319477269) (lf 33537319477269)) (node (lf 46734143692805) (lf 7379562415175108132908) (lf 46734143692805) (lf 46734143692805)) (node (lf 128108608643239) (lf 8634112172065223917654) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506477) (lf 1044923084546768918) (lf 3506477) (lf 3506477)))) (node (node (node (lf 73735) (lf 3441009) (lf 1071957878195994672) (lf 73735)) (node (lf 88859811120685952419553286) (lf 7084324429206577840156) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13826064528) (lf 8855392018564662329398) (lf 13826064528) (lf 13826064528)) (node (lf 7449927727) (lf 1130491477466808342) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473609) (lf 131950724382760) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 8634058096983858167836) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865737) (lf 1053962166686400570) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986798679) (lf 15570763893) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416376981) (lf 6442926091) (lf 12416376981) (lf 12416376981)) (node (lf 4094124075) (lf 1117009263874179112) (lf 4094124075) (lf 4094124075)) (node (lf 122610245099679) (lf 8634031099575349706824) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162383) (lf 1044919785340747788) (lf 3162383) (lf 3162383))) (node (node (lf 990879889489084564) (lf 117657073090646) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1026937276696404100) (lf 8486457131592242069548) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 136904835915977) (lf 9150666044325327929434) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 1044957169407737878) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 3391869) (lf 130854232637510) (lf 106507)) (node (lf 1400875) (lf 819740900531290140) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 1035927976699232310) (lf 14430134467) (lf 14430134467)) (node (lf 202317723713644) (lf 137999044624410) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 3422740499) (lf 1035922479140667399) (lf 3422740499) (lf 3422740499)) (node (lf 106114751783085) (lf 94561892663336) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 1117021358502264890) (lf 1794139) (lf 1794139)) (node (lf 141303956185305) (lf 138004280197194) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14564139145) (lf 900825483422728203) (lf 14564139145) (lf 14564139145)) (node (lf 532527) (lf 136347495694376) (lf 532527) (lf 532527)) (node (lf 7181475939) (lf 9150548947436481200212) (lf 7181475939) (lf 7181475939)) (node (lf 3162395) (lf 828759097855049740) (lf 3162395) (lf 3162395))) (node (node (lf 10805829783) (lf 1035947767908483083) (lf 10805829783) (lf 10805829783)) (node (lf 13490495625) (lf 1035922479141093420) (lf 13490495625) (lf 13490495625)) (node (lf 13355938164705535475786) (lf 137998105485324) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3342667) (lf 972878684917268506) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1044928583178731558) (lf 1597573)) (node (lf 864779649745649808) (lf 1053967666459263076) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1053962173196812426) (lf 1026920777309962294) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 893035) (lf 666609718516678668) (lf 893035) (lf 893035))) (node (node (lf 139271) (lf 981870490002604060) (lf 1071984269159415896) (lf 139271)) (node (lf 11068316686594672508940) (lf 8043645193033766928412) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1761367) (lf 1053947873035026490) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 1130500274633703462) (lf 974947) (lf 974947))) (node (node (lf 10537312403) (lf 100064618610742) (lf 10537312403) (lf 10537312403)) (node (lf 1466517) (lf 116553870164008) (lf 1466517) (lf 1466517)) (node (lf 9224371956933029609626) (lf 963875879816708160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1941725) (lf 127555697967112) (lf 1941725) (lf 1941725))) (node (node (lf 981871590655615114) (lf 1080969472745799744) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 6644359235) (lf 9150404810258172526636) (lf 6644359235) (lf 6644359235)) (node (lf 15369789637) (lf 9150666041026793046100) (lf 15369789637) (lf 15369789637)) (node (lf 3408169) (lf 1071984264059142156) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 999900283755282474) (lf 4630618117)) (node (lf 1417379) (lf 1117024658312331376) (lf 1417379) (lf 1417379)) (node (lf 6375989319) (lf 7896107283534492270646) (lf 6375989319) (lf 6375989319)) (node (lf 7584211051) (lf 138004279689228) (lf 7584211051) (lf 7584211051))) (node (node (lf 1302663) (lf 105562176487464) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 8412670146501176623132) (lf 3288719403) (lf 3288719403)) (node (lf 1108004270019068054) (lf 1053958868151468090) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1126035161941164210) (lf 1130534359763107882) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10256777044239291965446) (lf 109955995090955) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107986125593821334) (lf 1080969471201902632) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832803997) (lf 1116998268757999680) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 6272568601973985820684) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663780156267462668) (lf 116557561462868) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111478853827) (lf 864785692898099244) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941351) (lf 1026940568519573594) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260721) (lf 1044931880639922198) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122439) (lf 3473779) (lf 127555160555568) (lf 1122439)) (node (lf 127005875298467) (lf 774704904257503260) (lf 127005875298467) (lf 127005875298467)) (node (lf 16107765904) (lf 8412679167994082541622) (lf 16107765904) (lf 16107765904)) (node (lf 132507192058063) (lf 137998776188950) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456909) (lf 819749699509993516) (lf 11879456909) (lf 11879456909)) (node (lf 1071953480082866342) (lf 1053928081825988636) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12691900407449987498056) (lf 126450683084858) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712130775) (lf 1130514570298343492) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563942551) (lf 126450682773515) (lf 14563942551) (lf 14563942551)) (node (lf 3959775259) (lf 1035945568885194792) (lf 3959775259) (lf 3959775259)) (node (lf 122610177917086) (lf 963880277863219272) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293455) (lf 8781370831999322030092) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 1035945571099918422) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 8043744281021662281772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803273) (lf 1117018059967332448) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522881) (lf 828750302701420570) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155211) (lf 3506557) (lf 999917876880851032) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 8855256896282189807644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043744303020015894674) (lf 8486529194683838267446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 1130525562596212762) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 1080958477897957420) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 981879282806915112) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232909840411) (lf 8043681241621995257920) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153058410315186360) (lf 1130534363252768862) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 972878684649324680) (lf 954868683447631936) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11732417493144888000542) (lf 1117018059967332392) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 15504023779) (lf 8855419056655101018196) (lf 15504023779) (lf 15504023779)) (node (lf 3293467) (lf 909828289194442764) (lf 3293467) (lf 3293467))) (node (node (lf 14966579351) (lf 1117012563684425818) (lf 14966579351) (lf 14966579351)) (node (lf 14564270217) (lf 8486529189186280128556) (lf 14564270217) (lf 14564270217)) (node (lf 13355938164155175485482) (lf 1130480481410842632) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457357) (lf 999883785980395546) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p38290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6406280b303ea48e4180523d8d921bba91dc567094a150c25e8da8a4730acc0ee5237910e207643c881ca46b07d410d819e90cf21a443352338ebe02b2918c1130645201e43c8806a45f049c1915227869a0e42912c3810e0e489c912522b8e0e48aa916c70717620dcc5e2522ba44e327a914c05b0e0e458c12891c51cdd489e1bc870706e630da912c37518451ef614087ab0f52218443987970f7a458c8e183750b4e0bd43398666a4470204383828f051a00b4062914aa417482c72a522183ea46428b0c1fb22c1487e0408709020207240d0519d81ba46723b3c76710e61d0a90ece6f0be639e2867d0cf1c09486e38490d2a43312a407a91f4a42f11240655215857e0b0474e5213889e157a908c43f1d4d475e06d91d6a2ab02cc05c91549c8b48447228e21034e3892722c1b503523912908ce471cd606b4714520f81b238a2906ce9103c63982905c13b01ea03c4722520980b61d743cc80ad0caa0962903c0ad230e1ea23d3c8710f4d481611185ab04b1480e02d916304ae16ac75b520190c21e5a8ffc13b1cb547f606b80d31bfd47ee3c7874590c21d128f4c05b04da47a28fcc5f31d5147de2208ea6a3eb016405691a5028147ce384849f0952158c75547c5910a1f128f8c5ab1dd947be384870723db021420e51eb81b2035c70351e9807201a28f3cea90b563b9a8aec8730e9d0bc68ae82f0a3cb39b42d58e76a1931aa438990c910b9478e2cb916f8d5245bc41a51e181c2477e0268092a3a7474c8eb51dd8f2a476e43987a8a347468c3cb51d980b6470a8ebc07f0086024a8eac7070c7e33ba8e9c71902b647460aa81d6a39f1c64021804503b5470631f8c08a34311148e0473b887a110477347398fde02b439d87608e671e4c3cd87330e721d043f691a0a39b1d6c05651a1a34201b28e5c0ad07c21d6c8e4c8610fd1471e3cd88270fd947161108290a387088c12951c180fe46fe3848707083946f676291bb873a12a41f251b9805a0a428dbd1911d1546d62208ec4a2c302048b051b38ede04ea8d8c0f50e6d46be03480030275439602390e485e70bcc05651ad810a46ae22280caa353469405647378e6e02b28d3c8610edd46963b791a390c21d6a39bc7370eb90bce3af82f30f831ce43e051a1800e0f828cfc07900f639ba8cec07f039a45528cdc8710ed546660349159815a45643a0477d90a21df28cbcc0d0c8a301a8cac38104191cde39b8771027545ce8b98792a2cf1c248af915322cd464e0f4813aa32307148bf518f82ce0c8a8c6c8710f25462e4398778a31308bc14847e590e21f928c3c8730eb146163c5820ea30703648c0c20d015a45643c5517f8e1245f6040819ea2af455c0d4807f1c8145ee0598300a2f31dc44288798a2ef04ec03491758ed645ce4388740a2e321cc3b3516f910a217287bc08521ed45b639c879aa2d721e442351698f3602b439c875ea2c31c248b05167a1a63bfa8b2c08122c1458e1118250a2c3041c0d1515f85de4576056915b8f7645664388756a2af06940d381a91ca639048aac04b0125454e21f8eeea2a308b4131514f868a1bfa42cc6790e7b1cf442c514d809243528a5c709229302040d1514789b2442a11cc4e30e0108de11b82390d7d1cfe39f886ca28b053419d51438d961bb28a0c21903b944fe10183948daf1b5c1ed84aaa27b0c4c19151238e2615bc8918876a2771b841a28700a2731b8439683490e0144de892856ca21b1cac8865135829a12fa899c231006544c62b686c508c620b44048486a25f08bc0268248a25b11b488f47c3910a1f0a895c0c90ac144a61a88322a24f15ac892c807224721e4415512188da139488fc53f0252125a88ec34d223704bc19151198dbe13ac88bc72d222b0d3c380480990d22022889c0eb0729444619180510491206e442881aa21f206c4428862a21b174c37e48838bbe1bf2407c885101d0be617f82f9019519fe33f872090a71ca433b8883110a214a885c6ed221315ac22fc86710d220b222ac455016e117a883c5a50e3e1252882c6c50992118c2425103803600bc1e751018f2621c43dd47cf90e21f3a87fc7eb21fb21443b850fb817a030c01950f98d86166c119c713107221a443d4231846208cc35f50f78896108287ac6df0ab143ce35686b9097943c622381f90ab543be3968704a1db1b7438150eb87460e94874c31f0d7d439e2a3856ea1cb017c2008072a1c7111c22e50e1818a087a86fc05f01ca01ca86ec05f07f601ca86dc0e9070e0c1a86cc11b047e00ca260c2d70cdd12ee26086af0975435e223845d0166157a867ce1309fe38622aec0850742433a2acc55d018e156286ac05f01ce0fdc03950d383f24346223855ea19f111420c50cd848e090401950cb8a56103430f85030e26206c864c88510e9431e11a8288a18b1b0437785972187219441bc879106d430615090bf8e261ed442d887ca17b1af435781fb067142ee2938504a173218c6d5c885110535d66ba8d89099636aa6bac4cf09aa35d2378c6c10d9e1bc285bcd1906d22f6a85ac36b06da2f1a859caa906d2299a858c47108e600ca857c6410c8602b2856c23505b209aa855c5270a8a42a62338502a14f1894298842aa14b429426784d11a01429667e84d91a3d30fe8528c3f09b23172852c4cf09a2310a851c2e90c4e0a82376c6c10dd9) (ReplayFast.packedGroup 6 0xa4c0468e3c8ea34a240fe8ebb00f6031c06280b90e121c1c96c8ef508423bac01783a1088206847718eff034a00ec1f591a10cda38f43458751052e3b3296cc4391dd53bb677681fd064a093475592891d76061493580c7018a02fc05c87090e0e098c77d80310c9e108477f92d78be63bd2776c24d018a02e43838eed1d4a4b568c48e9c9d4b093490891952442061493581df018e031402b870700f60b24056875b10c21fa47528ea90be63ac433885a723763a9a969c037007238ac90f8e489d4b09349089195018e02e402b87090e0e10847538397074212a41ef83eb1d493bb606380b90e121c1c77692cf887610fc964c41d1dcd3bb677687e910c21d6c94481f503be015c9678e8701aa4b2475e807d0c9e02b4968c2d11d7d4b3e77687e910c21d6c0c2926b03ea077c06380c500ae0194383807b059202b406a91eb1d164b24966c5f324823a6a965c38305e93bb677692c9a5120c940fa81df018e031405f80b900ae1c243838263005a00c40d08421034a3a4475c80d500f60b24056875710e21e2c1ba820c9ddb4a241929195030a49ac06280bf00ae3bb42f982690b4e46ec75b4eed864a3bb48ca52c3864a454606280bf22a13bb606280bf00ae09a42d391bb1dde193c77652ad87d60f82928c381060d46568b081fd1cca093472c8e6724a2193e06380c50e0e16ec338424d83ea07f48b081df018e031402b8707049a193c72b8e6501aa0b349559195255a02b43ad88610f2e4a1c72d822304b2169c3389250a563031405c870722c609448e28e5aa32b458432782cd03ea395c06a824d0d6e1aac125833f00ae1c541c98e5d04da0e0c48691948c9f07d403292b10c9e4af606a91eb1d15193e958824d22c21adc355824b067e061493581f503fa077c06380c500ae4af41368ecd1d164a7c32788510ee21e4495f92c7254d4af612681df059a45da8d7c0c501721c1c8b18251238a3a1a8bbc057235e209c3cd8251001e00148bb51af80ae1d243b991aea577110c8a951a3a346095a958d2b1018a02cc95d830703ea4ad412691610d6e1aac125833f030a49ac0fe81df018e015c95e864f10a24b1c96181f503fa4b2495f8eff0d0a3bea964ce990d0a3a6a963c709258b0dcc60d52c3830a49ac06280c703fa02cc95d8307257a02e438487070be61c9c960c41d1de94afe3c8877103be02e402b8709027604fc07785450342069410752bda50e3aec95e8ebca56307d495a92b0a57707d495a838125634ac40fe92871d763af495d92bd8d0a4ae295dd287018e0314383866d25731c9c75f52b7a50e3a1a95ac0b3018a03540678e991c520acc959c69506094ac6126818524d607d40fe81df018e031402b87070c9e21443b88791254e3a5c74c872725223a6a953c1df0172015c384813b041a03bc953424d865207d48b080570e2a395c06a82cd049a0e4c91c826d0706465492ac379127146568b081f51cae0e0c0fe8e652556077c06280ad0eae21c43dd82f50ce64952205d2411cd109368b091951c4600dc0fe8e6525560b340fa8e5701aa077c02b80c5255a02b43ac88730e6a1d5c438878b0e821d340c2926b016602e43848069049a102c0d081a5041a0234957c38105260c02205d161018e02e43848707005e03bc2108015081639828cad16103fa399495582cd03ea395c06a81df00ae031495680ad0eae21c43c5921f232a496a956c07b00ee396c94b8e22a55710fc72f52a7834a068291cc3291cb946560d281f522c2077c72b91952471193e163822300f61c1c3ae8799015a09642d3864f0ce24a9a954c0cd01aa033c7358e25070e0acc34a8308a54f454c77f52a5a44a327a8c3c015015a461c39a52a38ebe09ec3d7c8270f5d4a863428668a53f1c1c759929d81064622949c70704464a741bf835f0e4e3a049498e82a53b1c1c3e887d510c2209c3cb875f04b202b42d3844322a60b5c338529ba5363a0a943c22f250d4a6e1af8ebea5331a1486d47ef8fae1fba94bc07f0e0e0aac14652958e0e10dc8fb8eb125270b5c948c6850cd94a3e3ac80aca44303540678e85244238aa946c0f301e239b48b08e58a5170d7c75952898106495a92cd25907094a1e383808305520a3a942d1fb04194a0e1af818c8ea3015c0678750a50303540678e8b24b638a23a8c08d00d61d143a8527f81ea04ea93ec35f04f549ee29384670a8a141293cc063247d49de03d827aa4eb48f4939c26f24e31e8c435523d8d8248f2937c65f0d661aac2e0419f81021c6438482d5060202cc06f819f229604040ee526d86d20b941c252578e0e495a935d23524ba0d0c8b086b70d560ce23e3c8790f8d49a602b80d503c6083409d91a70f1d499e3848558a4771aac38386b5247549961a08338a4c71ebc930c8270ea9497e06f82b30601497691a83431ce5496e03f80df0566477a92cc8670fb5495e11a82d9052149568b08707018e07f433692539cca49463938e68a49f0b54131524d8dde491e389886510f221da3d1c85b0f4548d692383792469492e35586b50986057c25c5247a44a48ac384870718de24b4923821b042e067c63c854721a639fa924c01b008607740d05247a44a48ac38a9226a48b055c921c15307214906345866ca46b1c1c4b3922524560d3438487151ce648d41c8473f8e7e203291fc2d522a1117e22f856ca473)) (q (ReplayFast.packedGroup 6 0x4b1c3a887ad25a9498603c82cd018a02e402b870706be062475d8291051a4a5c11082931c7a09440678037011a49843cd52d586e62c323d6c0b3018a09b476692cf1df51d4603c8329059a077c05980c500ae07e493f877110a21e643d691af04da3a2c95b830104461d42967c695060d4b36430876f24fd4b1e73f81f91cd54afe19492c706e64af62a38c1c9c93093409c819f018e031405c87090d6e1aac38386b51cda3a140fc833f1d5639248ef84ff1d52108475384c3006212a41488e9d06be4a9e1ba8c18a3bf0dd49634e49849a3a140fc8eab2422031409c86b70d560cfc0cf8e6d00f2077c06380b900ae1c243838e491d6219b433991df1d3a0a4414680310526108475484ff24420bec74f80d705860bca910c709242b30bc1bc8c96a3bf093474281f91d5604e40cf8e6d0e121aac35a835f23be325c2a884c31929477e062824d1d0a0b2406387071c923ac4336867303f23aac908821523be3a7c1c38ea2a3bf067c736807903be02cc05c805701ae0bcc149829723be38aa724c24d1d0a07e412ac7271d5509360ef92211c923bb41268203018a02e402b87150e0e0b3490a828d254e03d493f92690ede06940d4886104aa1f441c9837f06be496c71652a7833e03140598e7125663a0290ace4903be488477681390d6e1aac19f824d033e031c06286b30e0e48549358e7104aa0bec3368e8323ca172c31f8c88a42b077c06a82cd0406031c06280570e121c54383807901ea49fc93487710ede214443082550eba1f441c982fb015a0dfc336835f03124654637864118e1392691082030272067c100824d03be015c73680f524fe4854934876f1c5606940d388611c921f448aa82af1d3a0b2494ac35f06fd48861018139033e08041948e6d2442069c72483211d4548860cf8e6d03be031405c80570e0e47dc1af92d4a42b067c7368079049a03540ef80c50172015c38381a9041a47dc3c8835f10a23a743a9828d052600dc04651f781ea01e43b5818c9d4b012c04a476b8e121dec430876f027a127c2ac424d86ea0e0406a819f03be015c12682551cda01e493f876b0ee221c4428874d0e821d7475280ad01aa02cc05c805723ee01a401a80371c56496c0498e9f055e48528fbc19f1cda01e41c080d5016603141718e9f24b60c047158293237f00dc9104ea5818e031435986ab0e0e47dc758867107063a7c94a85c684ab067c0ef80c70166031405c87090e0e3bb412a8e7124d64a1c1838e810d0a3a0c20e921c84ab077c77680d500ae01e493f877110a21d743cc82551d493bb606a826d058245da12ac05703be49fc3b888510ed621c43a682551dda46fa946c5a70ce146fe06a80b3018a015c180830705264a348df82cf232a1a149438ebca51b01e406280b90e0e088400282911c5a48860d4808ca37f01e40ef8799018e031438382590b4e19c49049195a50e3afa776c05703be49fc3b888510f5a01e405980c504460b1c1808751852649f212ac0d503be031402b875100f249fc3b5877110e221443a0875d0f320954136925f1d4b077c06380c50e0e4a7c11182c7015a09648da85a70ce23b42126c3810406067c38c81d9049a1d4403c87190406067c0ec805703be1d4493f876b10e21d043b888510f320954136876f10c21dec07a81a5018a0634752929f04ee4a2a752c0c524bd095606a81df018e031402b870722ee01a416082c7059e001494f8255252e169c3388ebe8ea303540cf81df018a1d448bb82c1058e39c494b8e6e8ea3067c062826d24be39c21b8c0c7017246fa126c19f034a035409c81df018e02e402b87090e0e39b403c80f524fe1dc43b7885110c21d743bd818d031e093420e8ea8849b01e40ef86b70d560cfc9128371081e02b20cfc1df018e031405c87090d6e1aac383916103fa07d412691951dda067c19f92211d563a149698ea51d3a488c1488293005a00c40d08421034a3aa403e875107064b1c74f92bf252e2144715875301191d469699221041a49a43c8928d10a239243a9921f011a38aa0cfc0c701721c2438392890ea246cc967819ea36701ec03b807d1c5a39468d08eb8833f4a24776919503ea077c02b819f1d0e035495380ad0eb63944430800323654a9e94480c7018a1c1c16882c31d7e49047594e51a32a07d49448e8701aa1d4477681df0166031405c80570e121d5c3ad887110c21d343c5876f02764a9c07783810706068475981a506024b74149808c833f4af4776919503be015c0cf80031ca1067e95e8eed232a077c05c80570e12067c0d080ef1ca304ec3b888510eba394295ec1f500ca03548f580cf259a3a2a0cfc1f500ca067c95e819f059206943a88eed232a07d40ef8057015a1d5c3ad92dd10e2218496d878b0ede0a5c09f92e11d15067e0d2875103be015c0cf92cd1ca24b76776919503ea077c02b87570eb621c4430878b0ede04ec09f80f125ba4b862a4820ea5bf0d0c19c52dd9c52487c72352cd830a49ac0fa80c7018a1c1c06a8e2923424b34748419f834a07d438c8715010e077496d8293033e0c841c852db819e077c02b808d0e9e21cc3ac8e51859202b23a8d2891dda46540fa81fd03be02cc06280b900ae1c2474b8ebb01aa01ec1648751015a1d5c3ad887110c21d343c5876f254e04ec1c0838301de000c0788ecd0342394418081a5243e) (q (ReplayFast.packedGroup 6 0x624106418b8e2a080c12680c70e0e0314205866d07264a240cf870922220e0c6998ca11a9209e475f8e6f0e4e062c0c483791d7607fc9348e5aa223093494480c70e0e0314205866d05861c541018393033e077c02b8383233e1c1c1798ca11a92194c94d440b833e0934944919f03be015c38a87170ce6444434c82c308160a4c15d91a10e760e0c179473b8e763bbc21c8ef88817080c126819f081607fc12680c5017e1adc355822d25be098a205c0c5017e102c100515b8eae02b2888c24d0c9e3b641a19150a15f0e0c1af8ba088171adc116826504c617341979110849b031c0628707215e19b412686831d5d09360628707215e09340fb840b0172015c8ad8e9701aa4a449128ecd07064b8c110822305223aea8add1bf018e031438390af0ce2169c12681f7033e077c05c80570e124a448ad8e6b01aa4a4c9548291006208842108e2300fa39e2954d19f1cde088c7115293887e39da8add291237e031c0628707215e19c42d3866d049a07dc0ef805700f2456c949929f1c4610fc747529f81ae1a2c7455293818a02e4383822104464b828adc0d500f24a448df80c70e0e0314857866d0ce6077c02b9225253e4a4c056838322b60bd294fc0c50e0e02e421f8ec507064b8c110822305223ada948c0c70e0e0314857866d04da4a42724ce491d014a4e0638707018a42bc3369291a44a48a63418ecea44b031c38380c50ce21acc3558e490b8d46fe16690af05863a7c7248eaea15f42bc8d7c2d1059a3ac2857d0af049a07dc20580c501721c1c8d78eb11d363bfc8df91891d7d46fe0cf8e8300f2077c02b9153015a1d6443987a90ef2031c05980b90e121c1c1af822304f60a4c8ab819109fe107477c51afa15e102c0cf87271d5639fc8d78ebb06be46fc2208eeaa37f46bc75d8223033e39fc03c81df018e02e402b87090e0e02b43ac875b10e621843d487e9050217cc77a84211dd60e5c1d085ab1dc74ab477151af818a02e43839188a2d313fc76347518e121c1c3a851678be6335a857c24d03ee102c0cf80c50e121c1c06a80d7019e39ac74b8e9b1d1638a494b91a11d0e1d46748835f0be613fc66b424d849a031405c87070ea2462472d4e23a2d2094a3a8c24d081639949558e590ea2067c72a807903be031c06280570e0e0b1c7118e690ce219b42d390af04a61e6c413875f015a440606b868b1cb942be1368e5d1c92399a711c24d08161c9c732440b849a067c35b86ab0e0e07fc19f8e551cb2102c1368e5d1cce4a1c72d835f1c9239a4711824f0c9a308a711c24d03fe3964205826d1cba399c724819f1caa4a1c72d835f1c461acc35587070b9633ba711c1ff049a3964205826d1cba399c7248e69033e39549438e5b06be388c31f869519e1392606380c50e0e4a42711c6b30d56172a205c24d03fe39640fc8e570d6e1aac19f840b244a477c3a8819f1caa01e416680d503be031c02b8e230f36209c3af80ad081e47bc7304e23859a1d561ba8250881709340ff8e590ea20b3406380c500ae1c1c20582530b4e19c473485ab1cbd1d4606280b90e0e088411182911cb5102e02b824d03fe067c72a8e5903f2395c06a840b00f20b3435b86ab067e077c06380c50e2a1c1c3cd8793104e21c43af87bb0ea248e41c982f5245619cc857866d1cd11d460ff824d03f2395c06a819f1caa01e472c82cd03be015c3cd88270ebe02b43cb88610f561d5406380c50d661aac38387511cb6088c1af82810ca639a43d6c6710cda1a142e34751833e07fc72a807903f2395c06a80c501721c1c1469297052646fc711440b80f20b340ef80c7018a02e4384870725621e6c3c98797104e21c4430875f0f761f44056837f06be396c148828d00620a4c21082ef1cc2397421e840a849b077c06280570d6e1aac09c824d1c924afc1668329067e1eb491491012526033c8b381f90ea246bc7148797252e218474387d12529459e194813922ce03d419482cd018e031405c80570e0e4b941af929f04ae09442d382210ce20a4495c529f83be1c243cd88270ee605042a4855118d14a4e0ef8329059a1eb48bb526188823a3a8b3c19f04023b547668387244249846095101849a392495f832902721adc355833f0f5a48a4166805705c2035c88091670ea24a4c77f475186521eb4914871503f20e4c3a8529380f20b349498ebb06be2c32949c1df018e031405c87090e0e0a441468031052610848af843d1de9459e02b82cd06521eb406b9101245201e40cf81df018a02e496d92e50e4e1c1c8b3929b251b0a4c1465101818e031438386710cda169c339910104ad48a6166819f018e031405c8707258e48a43c988710f761c9c741866d0ce64a3473880d705e94a360638707018a19b40cf86851d011eb619482cd033e077c063805704da1eb473592c71ce639c47408387250e4aa448692931cdd1eb61368329059a077c06380c500ae1c1c03c87ad1d164ad495b822306be0dfc3e887d310c221443cb920904b24a3474d47ad84da0ca40fc929f0f5a3b541c38ecca53f0314972835f253e4b9c1c3922125d3151c61852e7a50e3ad2972c709257b4af460d52e38582031c06287070ce219b42d3867304a6440688082f4a5c30a4474352dd826a126a96dc05703be46bc3cd88270ee649fa95fc3811c92093409c819f0d6e1aac194833f257e) (ReplayFast.packedGroup 6 0x1dae3838eb906e3020c16d9188849b112435986ab0e0e020c92b82db042b19b433886830b8d067e042844d0839062e38380c5018e067c0c580d7019e08547388e252342490495442158316035c06380c50e121c1c1b881f9042a47bc3b5910124a6093477a8eff06be459a126c7270ed61c2492f824d250333142a48cd0849b077c0cf824d2512467c3b5837103ee494c06280c70316035c10a9101255e1dec430876f1cd203d402b849f0279497e1af9253818a031c126818b01ae0854880837103f247de9449110a2031c1c336868b1d891dae0c580cf018e08548f7837103f2035c062876b1dde4a6c10a837103f213fc775476b8e0e1d44336421586e207e40fb818b019e093494487090d561c1c35a84c30ed60854888835f19ae33148b485f322023b3a8b4ceff095239a210ac76b06e207e40c580cf01ae440476784ff042a3b32880d1010e4e468471e5101a3423902767d29b1df108560c580cf06e207e406284ff1c7a496c10a925e9ca33aec71684ff1ca11dae35a837103f21aac0fb84c30316035c1269289018e031438487070cda44043b5868b25163b3471ac4a919891dae0c580d7018e1c1c062866d06e207e406787518d1638c476691a122d10dc60c580d5019e38a48d0824d25123a1c1b88e9b01ae3a2c0cf80bf0e321adc35587511d2e07fc9408ecf03ad0dc60c580d5018e0314383929f0cd9062e0cf83711cee0dc40c5819f049a4a248cf81df00ae38d43b581f703f2494c8fb80ad0eb221cc3bc92b0a55f4abc73452b19cbe3adc957c0f506be064a955c72725ad455e74d915706be0a4c0c9800f04f51d863b080aca5371c9c77a52838a5a0d7c2f984ff0a0209fc1408dfb0e460db495552519cca13fc7304e998e4e3baa71ac0c706e21dac0fc80b90e121c1c77584ff25911dae74c8e3503fe0dc40cf824d2512467c0ef80571cbe494407a876aa4a70b249448eb6a4a3397c75b80f5250538d61b8818b034a3a3c0d4925b1c6947de06380c50c9e4aec7754e9986e23a648dfceeb0e4e3bba6a4d19f1a92064c07a92529a934a6c1af8d48a223352475f4ecfa47e0c8419c4ea580ae04f21b8c19f049a4a248cf8ecf03be015c74c9153015a1d6c430876f0eae21c43c583712552494475f91111d0e47dc75291bf1a913a961269289016602e40d281a71d4a392a928ce9906e24aa40cf824d2512467c76781df00ae454c056875910e61ea41af925104f60a4c95752519d320dc4954835f033e0934944919f1d9e077c02b9153015a1d7442887d3031602cc06280bf04424a248a986b30d56099413185c1064a1a54928837ea55f3a641b892a906be067c1269289233e3b3c0ef805722a602b43ae88510fa6062c05980c5017e1acc3558305255e1a542e052af84d20c04192838106fd4ab602b80ad0eba21443e9875b10c21fa43ac88730f520fac1cc83e10b4e09941348221064a09ec957837ea55708ac114862d21914aa61269289033e4a4e935921d1d054a4671b8e4109fe49862f98410a4bb0d74912c359219146fe0cf824d251239bc0ef8057237d47de12692891d0e067c73781df00ae38b40d487271d7646fe0ff8e5b24fe47dc1b7820ca2a70b249684ee39cea00ec1f5806a9d9f3a641269289033e077c02b8441087e1cec7418ebf1dfe46840fc81ff1c820d7c74d8e69035247da74cc18b018e0314327c7072481062e0c580c701721c24383864f1d8a10e420e8ec68fa30db4864464f833e0934944919f03163acc16481df00ae02b4767875b10c21dbc0cf818b1ce209340ef80570c9e3b443938ecd03fe397407a92c30275102e3938ecc8317067c1269289233e077c06380c50172015c3848707081619c432785a70586062c0fb81f90fa202b43ad88610fd23a6477d8e67237612a477b83e5072e108274cc19f049a4a248cf82c303be015c056875910e61de40638e771dd63adc72f835f01ea064c27f91ef1dcd1f4606380b90e121c1c3e88eeb08764b223e8c0c701721c24383843f08724b020c5c40b049a193c0c58e988817102c12692890586062c0cf919f03be015c38a870722a61f4405691bf0eb639ac743839310c20d7c64f87e90be63b8a8dfc1f90316093494482c30816454c0cf919f03be015c056875d10a21f4c39392c71d760d7c8df5153833e0934944919f03be015c74d929b03f23bfc8a980ad0eba21443e991bfa5860dfa205c24d25120b0c0c5819f233e077c06380b900ae1c24383840b1d063a6c94d81f703f239a477f80f522a602b43ac875b10e621843bc87e9032613fc77c84211dde0e5c1d084a907be0fac772440b80ae067c126818b25120b0c8cf81df081646fc2f987d1015a1d6c43087e91dc71f4406380b900ae1c2438387270c9a3b8c0fc8e9108423a3c1cb83a107c20fac7464ee3818e02e402b87090e0e3bd42108eeb072e0e8477147d1a4c2110c3e8440ba33e497420591bf9d0e44460fc8d498e4e3aea205c1df06be1c9c20587a910e61d6405692610fa311040fc8eea88171c1c13f82e51655062e1c1840b049a031c38380c50cda1c54101839303160b0c6a4822d049a4a240cf929b1d06077c06280bf00ae098c76e8325065e0dfc73492cd0fa135261269151033e0934944919f03be015c32480ad0eba21443e9875710e21e2c3848707064a0dfc31f925d1a62)))) (q (q (ReplayFast.packedGroup 6 0x6cc0c3807900ae1c24056875910e61de43d4922906be25440c98191001e069413d8293052e478471552298eb621843cb875710e21eec22480570e0e09b48b191c3064a169c333867323be0bd2880c1b30e0e112412692f903d644041f38ebd0d0619b405a8458a2cf088414992ac836703e40d992c3081506ce07c8707089206cc16e92290cd906ce07c81eb00f2015c91280ad0eb221cc3bc8ec501f207ac0c38079049a3acc945916703260fb407980f503654bfe1af832918354ab603c8057015a1d6c4308797030e09b48af8251064a477a8cac63f1ba1102e2058ed0a2cf01e402b80f9059202b43ac88730ef21d5c438874104ee061c9459166a20301e402b80ad0eb621843cb875910e61de43ab88710f761d040c387071d3a09b4980806d0b4e000c002866703260944339836f05e93b9676684a91cb937f638487071baa19346e941b39cba3b240ac8e4c81f3062c0d980f9086e0b5492091c50e7503e60f580f903660b54170864f22024c2a3e8c7090fa1193e2238e9908923bba07cc1b305aa4a2403c805701f2193c8a980ad25fe06cc16a80f90c9e018c0c3818b0e1246543e8c35f12a203ee07680ca81f306cc944807900ae03e42249153015a1d6443987f5089206cc9448447257d03e60d992890892454c03c8057015a1d6443987a90ef202dc0d982d500c6061c3848707232a0d7c66b92ad0326064439387251dca003c07d80f91bfa157413d837106da18842fa87d0a6174a240c387090e0e3bbc8f78eb706be335c984c5f31dcd4bfe3ac88730fea06cc94492c3257f061c03c8eff1d764afc77a9281873a49828d1c70925014676254813ca32b1c9c8ca5157a34602b24fac2c722c51f4629c90c8836706cc21b87ad0b531c2421b870723da1cea0d9d2c303650bf617d828c83671f448e292ff03d601e402b87d1238a46bc05691af030e062c38486b30d561c1c2e591bf036616ac4fa8dd119aa0d7c393863f1d760bf46e941b38eb221cc3d4877903d6061c03c87090e0e3bfc6fe919501da0d7c1118cd70322064c13d8cd50e4a455c07980fb01f20a4c1b686210b52432472981b3233a39028e2c2d70c9d1f4622491af237e1acc35585cb25fe07ac03c8057015a1d6c4308797019202f40c387090e0e1f442d58cd506be0de43938ebb238a09623e8c1eb00f2015c056875910e61ea43bc81870e121c1c77f8dfd232a11141b8835f0446335c0c8819304f617bc2fa87250a7203ec07c87d0a60f1f9c982c8730fe94c0e04182d30195459e8b3819285fb0b4c17e530180ae02b43ab88710e8201b40028e2285fb1c1c041828d05fa032a97fceab0e4e3ac297ece9d044a38aa97dc0ad234a04f297cc6b30d561c1c15e8214a5ef1c2438392f5810a1082979cb810c9a2e12978ce9124d23982977d1d519e14bb619492eb8be6308a973c06305aa032a972c70921a63a2a971c70921a63a1c1128e289bef3afc1128e4084531de43d482288f7b1c240c584370abd08ae0f580790f7908a61af82c903d601e4383850109f617cc140896704fe18b4007822b04520a4c391818d034a0db404590c923c237da970c6951ded211e423887925bf221c39452db810a1c24383841d8896107296bc18b0e12157a968c70924a603242af52c9873a015c056875b10c21fa40c587090b560f9424f84470ac5061e9618186a58f127c8fa52c383164b0638490d0a56b19c42dd8ebca52f09b48bbc32922ed4a0e3b5824d1d6d1dae21c876aa44b0b0c1668e9e9df7113c3d6c6b30d561c1c16b87ac8f7b03d419491f4830f4afc0c3419f810a4ad20c3c19f0f7a3bfc77a818701aa035c0678e971d9a38f41128ebb0be60d7c2048efb05aa1a5486d8ed48ceb1a5477d44099d563bfc35986ab0e0e3bac2e582278b5633ba112c2d3252d061e3de8ef5033e1ef477f843d00f2015c0f582d1015a1d6443987790f52061c9448ebb0be60d7c9418281001e06320c3c19f0f7a3bfc21e807903d6015c16880ad0eb221cc3d48eab030e3aec2f9835f04460a020c3c7bd1d56067c77f843d00f207ac02b82d1015a13ec2808dfb030e3b3413684090cea3bac21e807903d60b44056875b10c21e5c3f486b30d560e742d585cb1c460f9412b91d5044a089c36d92248813020c168870705e20a4c117828e830f020c3ac88730e6a1d5c438874d0f7a01e402b870705a64a5c14682911c7a0a4c1108037011a10240c380148f7b1ef495fc0850e121c1c95a52b7816e0c1a95ac4450839490604287090e0e1114076924108414ac62c98248a553015c7588eef1da23b94136803b07d601b23dec19f09fe0dc63938ef8833f1c24383819f06e1154e22691ee86e3154c1b8807900ae1c1c77a844925620af416b82dd05b63b347558ebb01ae088c13681eb2552103c3de52a98892015c3838e230b4e4aa433352b18892154c383866d25531a0c77d4553a552032405d84ff03da01e43848707083a154a94ec0d7019e38c22a9c2db05ba0b5c15e80c900ae3ae47638ea901ae09b494e82230e0e199c2d385531c454abe1368e22a55313fc22491ef253f1124383866d253b1a0c77b525f9c6e0aec857c297215d494e383929ca2cf000c0354371a2ce0dc2920c02501950dc6383835f06e23aea8c4c0830e0e0b6c14880310e121134210516786be13fc3848707033e) (q (ReplayFast.packedGroup 6 0x1acc355870704291fd616482c31d6516a612a818b0e121c1c8d087f525120b542d491ed23491fd68d080f903161c2438387f5237e02142108e77005e068a8dfc7f504aa46bc8d080f924d6062c88085a905a63bbc98491611d72396c0f791958e1202040c581a301de458407c926b00ae01f421e85f31d3a396c194813b0ee221443ae80ad01aa033c74391911c5937de07c81870e1202040c581a301de458402b8ebf1dfe465403d92bb0ee221443ae8df701591fd68d087090316157c12a91a101f2062c3848707237e0214210802f22961fd28dfc255235e468407c926b03161cec66285a905a6444403d92ab236b1c24040818b034603bc8b080f9030e39a48b48eb1065247d46fbc0d5019e37da2d4c7190e1216a28d2c0f9252546868d080c90186095494491a522c21c2405e818b034600b413280ef22fe069435b86b30d5617049278325067249048da51b980f647d28dac0b7019203e4935869521b60c1c1c091b5237217cc97851b99cd249a474d51b59cb649a474351a581f249ac0c58e83248248728d0c4470192062c92080f9030e09548d780c9017a49ac0c587090e0e46848b081a3005a03bc14881b301aa033c8888df70be63a448c88e36a34303e49358e83250e48720d9c43701f249ac02b81b300f602b43ad88610ede46542f98ea91bfa39828cac0571cd237f475841b3886e032405e805703663a7472d807d065202b48d291fea20303e473b4e5383de39a47308e418be6396a6fec329027537de74d91911c81374675f85ab1d39331607c87f59d061ef63938e7e8ceb0b241668e9c8b5302048bf81a30042040406580df01d20772203c7e50e81095622491c4836703e40c587090e0e39e475c91b90345061e0f781f31cca458473f40f981f2035c06a81b3080e062c0c380f90b520b549208255019a1c24383835f19ae254497384472556062c0c380f9036603342d4870912a24b9c22380d51d363bfc22381872496468a2d4c709030e09541af81b30d661aac2e58cd5164606cc38481870e0e335c3268eb101f2035474d86b70d56093c76e8c1b0817057419f425581f2035c0d980d504aa101e972840a84ab03e406781b301aa4b8c8fb80f9019e4bf406a92e3036637dc0c381b30e121acc35587070b9646fc2d58dd10c7e1c9c33a8dfc836703e406b8449238a3b1422491c501f2035c0d9835f01f2035c06a8e8b25ca061c3848ec3249605747728cc481f303e42d441918706325a07cc255032203e416e87070aa6061c384835f253e101c66b40f98f7a1fd412a80f9030e1c2438a835f1ca6434c1c98c9707063a3a729ce530e12061c12a835f0fea3aac1368b229ca706443fa921104da09541af81870e122c8a3dec7f504aa064421f843901f2061c1af87bd04ee1c2438b8ef523420aec71e8e3f852e2ea23fac0f90fea3b126a4d1df24411fd60c880f9087210fc76392db1d99095612a85a88f530e0c91047798e121c5475f8eff0106495c8698eb107263a6c1368383166d16a62d481908ed746d476842558322095475b843f0ed64b6c75d4255a3124a0a0d9c24d1d6506460d9818700f2015c0f582c3015a1d6443987790f5238fc6a482550c9e0b0c0f580790e121c1c1af8cd712a2064c0c8800f01e6069413d8293052e47bc9848e5284ab352471f81eb00f2015c0d9825525120b0c056875b10c21fa43ac88730fea1ea43bc818703161c24383835f19ae25440c981910022003c07981a504f60a4c14b91011ca61c9c32692bf07ca459e24f85629ca7394c720805122cd4406384818706be254403c80b7088e111495f92910e4e024c0288e529a9309549448eb51d6e440412a92891c7e07ac03c8057036603e416180ad0eb221cc3bc8187030a062c3848715232a477c910839321a605746a45195a51201e43848325065e444472d856301ea4b1a880c255251238fc75f81eb00f2015c0d982c3015a1d6443987f5088e478271fc1eb00f2015c0d98255058602b43ac88730f521de488082dd00c6061c03c818b0e121c1c1af89510326003c13d8297089219c406585bb01c238fa880c2dd25121c1c22492b484ab07ac0d9807900ae44048d780ad0eae1d6443888730e821de412a9195030e193c384870706be335c8f7920323f23ac2901c1eb00f2061c1af81930006015c1368068a32b0954753825503d601e402b9101235e02b43ab88710f7606cc0c3826d2406465477787090e0e19343228cd706e60bd2901c2551d6d465604180ad0eae21c43dd870722ae388c192822123be0a3c14982ee84ab07ac03c8057220246bc056875910e61ea43bc875710e21d040d9825506be1aac35985cb01f2061c03c87090e0e335c4a881930322335400780f3034a193413d8e5325520a4c14b80531c82459e070809284ab44048b38eb11d3a465496b8254a32b03249295167830e440435586b30b9607ac03c8057235e02b43ad88610f2e1d5c43887bb03661c1c13691672406020c92980b5232a19cc17882f50526477c1478325044209428cac6ab0d66172c0c387090e0e4ab42d591951bf94ab607c807900ae02b43ab88710e824aa4780922987ea1162901c7091d7e480c2d5837919a9459e88081eb00f2015c8d780ad0eb221cc3fa81b30e0e02f4064844724520a448b3828ca4533afc8f0c727257d44060f591010592) (ReplayFast.packedGroup 6 0x1acc35585cb1cee16ac10a833f1caa0ca43914187830e1c1c04182d30522008c6e886748e471c243838c6d081a321a33ac2551d9e061c383808305a60a4401182551bfa039435585a90d6a085426186b7067e1c8c20483790ce91c8e35586b30b963abc35a86ab09861c243918c6d18b647c48b48eee8e471c1c27f850109f63bfc6fd91f1190e30842f885ed06ba0d6439190c89bfb37443c94215830e1c1c04182d30522008c10a8dd181da331622380ca842b09540c3870701060b4c14882150f2703e470e841d8e4e386210ac02d00461adc35586b502c20cdc20e8150830f08540c381eb2525061e0f58efb030d1d5641387730281102627f925106523aaa10ac6ab04aa1acc2e5875525261adc10a833f06be10247548e611df2479c1948c2088131d5412a9293042a4b04204477994d60dd454142278e0e0ca472f8e690f7a089a3b5c0f90e0e382470192ed1c39102627e805f08111d5612a92930d6e1aac10a833f1d723a7472d83290e4b3afc6fc87090d661aac3838eb70b9637446108c6d190e0d741ac850109f61c8c27cc5f10bda43221adc72506ae0d6c27c46758e12306c8d18eab0652399227ec6b70d560cfc07c87091c12380c86792fe842b085412a92930eaa13f435586b30b960184384835f0cea3aa47738ef90b561c9c97789611dea0be42b18c9d06ea0534610467586be1aac35985cb01ca018438385a91e0217cc67791f11d5d10261af86750be61c9c204467581ca3bfc2d486748eab0954030821509fa111c05b85a91d9e19d477f835f0be6102233ac7271e0116a62008553808e01ca27ec0f90d661aac3838e091c2638741af85f30b96089c708442182c23b5220ec1630971085607c8e0b02b63ae412a8ebf087a3a7402d80f91c16039433a919f0e323a1c10a841d015a0344716807f0086474404a441d9d7e10f474e805b0e121d6c43087e92222158c75b849f073a37441f242159d7e1c9c2238eba83673b4c0c5c4ff1da903e62d480f90e121c1c0d98085042a4a243fa8553031610740c3418b8e0e1c2404280f9031613f47778e77034600bc210844b1d3113f63838709010a062c3aa876b01f2062c02b87091ce239548cf8e8301ae1104056875b10c21fa427e92f7072e0e8473a83eb07be127c25485631cfd1d5607c805722c239c48cf8e8301ae1104056875710e21d0427e92f707423b8a10ac1b301f208540c3844b1cb108562d4922501f208547628e771d4e035c8b08754842b16a40d987070e1202140c582150ed7068c017844508410856912821501f2015c7418e711cda479422080d704da13f497b83a11cea0fac98087330016094a27ec44b1989085638380f90316015c226918925ee00bc1d0914b1cea39c473b8e6d1cde00ec1f580d704da01b43a088710f26470c2d386670d063a020d9c1b31dce085427e81b301f249ac9448eef0be63ada27ec1b32202458427e81ef1cbd13f62d48215036646bc8808e4b22c213f48b18ec489fb08548d785a9036644048b086b70d560cfc07c926b09fa09dc6fe876b087610f420787789bfb488c149807d0e1202040c581a301de45fc0d28e4b22c2015c05687570eb621c4430874d0ede37f472092d3011a0abc7154e4180fa015c14980f924d609b48af840d23bd37f602b8e5d1bfa3a7a27ed1951ddd06ce10a85a901f249ac0d99289234a45847258e530e12062c8a990d109f937de1c1820c89fb469438480810316068c07791610e7603e4935805709fa01f4056875b10c21dbc3de8df70be645a409e4df780ae467475d47bd9c8239a227ec0571d72398477a807b09524bea178cec71d6617cc76841b381f206cc0c384471cb106ce2d48215235e13f438480810316068c077802d22c2392c0d9855f042a46bc2d484fd0102458472587090316068c01680ef03661cec02b8e43015a1d6c430876f1c9a08542d491af09fa458472187090102062c0d180ef1c961cec3de8df724460a4c1784e438d6a1aac26186b30b9601f477c8e611dea479c25489e085e309b435586b30b96015c8da915f05e216ac8ea836f22ad37de76392391cba3b9403e91f48f7b13f404091611c961c240c581a3005a03bc0d9873b00ae390c8888df71d8e01ec11191e7255d06ce38380c9052206ca27ec73b01f21c247418e791cda13f40f2818721a639aa27ec07d01f239c406b92c90f79085607c818b0e12112410a91a100c60b7473b808122fe068c065810109f946862d48449042a44048b08e4b244a3b147538e590eab4a5c72f44fd8e32468227cc4fd09f2432210ac44903161c643848755010245fc0d180210202085416e80cb234303ac07081dc842b11243aa91611cb216a47259225042a0b6c7218ec722c73aa494b8e609cb303e40c587090abe061a725c18b01aa035c8db929c9c870e7421c807d244a1c24040818b034603bc8b08057015a1d5c3ac875b10e221cc43087410e6a1dbc3cb8e4b1c86393672c91f30279390e38480810316068c08080ef22c2015c111801500723934721826d0652458a725c7090102062c0d181011d66392c8f48e9c8eab112407c87071cf21d5416e86710b763a023aac5a901f239c40c587090abe03e4736826d042a0b6c7378223087201f416180d700ae1c1c0c380ad1c461d5c3ad85a710e2218433387bb0f2e19cc3aa82f4842b))) (q (ReplayFast.packedGroup 6 0x61c07c809f1c264b84114409f84aa027c0c382d500c61c2435986ab0d6a062c07282290d2a1704132801d005201cc6e883ff032108a607282d50e2a1024183418ba51203e438487071c3a382c2f9835f19ae08a443987e71c2210f407c839d03161a5470d418b8e0e258c3848cf50c8a0f841f390d6813f027c77a825506e1027e0f5818705aa4a248cf825522a61e4c072840b06020a4c27e850109f6027c27c8eff1d7617cc1af818b04fe0c9419787ab259a399227cc5010d561ad427f8d49065e13e41af84c32345140676a87271db913f621d843d1dfd13ee944915303d6467c38384fb1dfe3aec2f9835f12c6481c13f44fba512454c0f582d5233e018c27f8d49064a0cbc10084f90e4e1f4473492190c9d13e694492b8881f481c140440b8e2a10261c88063068e48fa1acce7301f205c47024187830e03e470280e721ca3a0213dc0e721c9093602f85528457157c0c8c55903fe12fa0c3c7090322434c0c3422599420de461c421586e630920c5c70706be1c8a0c3c191030e03e41124187842a06440c380f90316390c70c418b8d6e1aac27f818b08163522113c0f90839085638a8187071e064410a81710f25064610a8187244a07ac03c86b70d561c543838393032202e406282271d523b1c77c8e9100b60e0c06c83711dea07fc19f8e6124560ca4609835f0ca618fc75c928d05e5089e0c880c5030e085411381ff24a61adc355833f0e2a0e4c9128707049a08ac7428e871d36395c19486748457352427d850103d601e41c180d92456103c3de8059015a1d7442887d304f617cc2f885ed1bf23a74194822b18261b4c92e427b83d63ac475f83292529093638382f125164a92113c715030e0e4c07c82271bfa38320c8c187042a0644126837125a23bd2126cec71d220e0c07c8e1300be1c541c982df1d7223841af807f01b633147144191830e064412692d1044f1c540c38393042a1e4c1ac827b044e3aaa1acc71507261adc3558c891d2d09ee38a83930d6e1aac13d87a903d601e406c805b244a10f4056875b10c21fa438a8393044e0e0c27d85011bf610f402d86b30d561c1c2e58eeb073a16ac1f28c9d1a8a1b4c1ae835909f109ee35b86ab1dfe13fc3d4424d8e2a0e4c07c87091c1a089c8688ecc844f1adc3558c8883234b040c842259c92384a10ac24d03d6061c35b86ab0e0e089406280c70ce2169c10a8ea91d7209ec0fb81f9067e39841138ef484f703e47098707018e03143368671016602fc38a83931d2223842048ef6842b1c1c11280c7018a19b433880b3017e1acc355821503ee07e413d85a90ebe13f22d4c0b3017e03e470584091d7909ee0c38e3d0eaa1c9210ac707044a031c062866d0ce202cc05f81870d6e1acc3558715072606440ff833f042a09ec1af85a90ebf10242e345a981f238247068e071c060e0c1948c128813010c720427b818e1c1c062866d0d063af210ac715030e0e4c35b86ab044a031c38380c50ce219b40c881ff067e35242d3922503d601e438c8717057607643418ebd06be102410a8e85215e38aa10ac05b044609ec10a825884f7088c02d879b0f2e209c430875f0f560a0413d840f052e483c05644098d6e1aac19f8e9f1d1648e42d48e3083231c540c383930322102475584ff0f5939062ea8072844b061c07c82251c263904724c1711da5390675c835f1d8e1c2438a83931d220e0c9098e298e12325c77a85471931238675c8ec70e2e497a112c1871c52390447082250e12434c27f8e4382e23b5271fc71502e20e3a470c70921a6061c07c84fd219e05740c5475586be061c91281eb00f21c2438b8707057638fc3aa829701a62ea44708bb109fe103c75580ad04464a8a71fc0f90e12433c71f8dfe8e4b1c2486980f91c1a1c947664e418e12434c71ecebb09fe062c07c81711c1538a622481870e121c541c98e291d3a3a7c742835f0706325c27f855f1d5538a622487090abe1022712c383193e103464b4c878526474a210c75d0159102602d8715030e0e4c91281eb00f21c1c0c8876b190e0d7c6fe87ad09fe3a5c1c180d9193e103c056875d10a21f4c94a842108111eb638a83930d6e1aac3d64dfd8d6e1aac7668c8989fe1eb60c587ad1a91321e043871507261adc3558eb31d0e39443d4c7a903161eb60b0833e8ed71c6438b82bb03b21dac1af87ad190e13fc74b90af1c79321e3848c9717520e0c14b8e288f5b1c247458e311d9a06a427f8a8a8ed71c247598e2d1d0e3aec0d4838309fe2a7a0c8c0f90e12382c7068e07219e0d7c0c847559c7a1c9627f822582e2062e35b86ab0e2a0cdc1c78d48830f1c1c0c380b9018a062c73c8e49252608941488e25003a03e4702842321aa39d2391c5f3254916a60d48a6a85fb4b545874227865203d4166805b0e120d7c1118c1b04b215443aa879a842b0ca4733418b8d56061c06387ad0d66172c06280b90d6e1c1c17e8187018e1eb435580b3017e1adc0c5833f0e4a4a1c35586b30b96085439185a9044e3aba392c0f91c3a16a4780418b8d56061c06387ad0d6e1c540fb81ff0f26058419b83910316352217ecea91df2479c392833f1cc20ca46108c8706be0dcc31f8eb9186a0bf4644472583fe4a6a113c329044e0d7c72d47238e0e1c9433ac35f25d5085607c8e0b06be1daa0c3c18704aa3a0c7368e790d6e) (q (ReplayFast.packedGroup 6 0x1c1c30a451f8e12147a290c7090a41146e384851a82a301840a8409580fe0252049c07f0125026603f80988bdf1c1c30945ed8e0e185a2d4c7070c1d01ce02f8072833b02040ce419b8102066a0d0c0810341148e38485228aa7101404f45018dba443227ec04721bd13ee03190ac81f303e470a44f981f2384a25ec0f91bfd10769428068881701e407981a7031910262c6803286e3216c3da435b89ce0d6636f86fc85e70b0c06c838305dd0bc605a866e84ab07ac02d832924fd08a62af856108ea14820d9c6330575068e41387d483171c741c7418782aa0c8a09dc7d70fed02b64388776813f02b4769809f030e02b40c286b70d56458419c92350e2a0e3c0c540ad830e027c07c813b02e2384c03e81f522fe070c0d2919122c203e43848e0d1c0647f46ff8e01058601640f7803d034602343a788730eb202b421d90d31c31068e07c8293052e488c705413b8e2a061c1c9809f22c203e435586b50276384c7638e911cc205ac06c838302ee3bc40d181fd1dea12f425285671a3d068e77891611cc2393c07880591d2248348bf81a5041a1e3c430876f027a127c25292671de904ee0c3825525121fd403187150726027c17981b302d605dc114805903de068c06280b303fa01cc1f383590276391c7498e9701e212941b8413b8d56458435a84bd03de0bc406c838302750d6621d92d88277016403e80810e1204ec0d081a523010bc67648ecd094a159c68f8373198d04ee02c807d00c600b4077826304ca0c942d3813b0ee221443ae87eb015a03648de8ecc8347027c0c3871507264a243fa82f3045207bc02c81b300c6020438c870922fe068c0ee80ef01b601cc1f3835905e20d6c1b8c13d0ee221443f590d51d1a3a3c1cd83de86b73a4c24f84a524ce3a5a1acc063086e032c16e873a85e3027c8bf81a5030e1c541c992890fea0bcc11481ef00b201f417880d907064602178c09f0e3245fc0ee80db0102061c94491610d561ad4764835905e248ec76684bf24cd0d6603182dd242d08a603e818725121fd404f916106b208a421c8e5e86b3017472f42f380fa458407c8e0d23d6380c703805903de0e0c1798e0101e20d640fe8e19087602b43ab875b10e221843c5876f042204ec09e83250a8a35221acc0f922c2380c02c807d0e1245fc0d2820d0f1e1e4443088510ede1d7409e80ad093e10dc21d85631c310bce07c8e0b1c1a37d43848717243e04046ff82bb22960a5c9168bbd03fa2e842f785f506b6386212ac09f22c21adc355833f0e2a061c1c980f90e321ad412a8e131d523b1c7488e61036605ac19483831c9e05dc24b8ef11856120c86a8ede84ab027c0c391610d6e1aac19f8715072635240c2840d246908a68b08e571cba079406c8383015a1d5c438878b042208347318567034a39940fe917e830f061c031809f22c21adc3558229067248fa114c18700c60d0c91f4191810207f46e84187813e061c8b086b70d560cfc0fa917f0386061491a86b703220c8a113c0f91c1d06461c381711a9203e42068e12830f027c8b086b70d560cfc12a8715030e0e440c84201820200ca0d9c045036506460c28191246906ce04087190e1249220c3c18702ee03940c2923522c21c2435986ab0d6a43942e184bf069a15640c58ea91df239848f38ee71dea0ca42548c6083233b4c0c5c40d1a91061e0c29235010203e43838e1304aa38742f98e0b05a60a44016914b03fa107204fc1872512027c73c92931cee10e41ce818b06b24a248cf8e6b03ca39dc02e8e6f059239c406c80ad0eb621843b787e90eae21c43c5838305ba03e470280630d6e1aac116819104c6099419c85a70422058c1f083e5099a39ea0c8ce7700ba0b7407c8e0500c608b4131816b02c20c94905418b813e061c944929303223a0204fc09f031608040b8815b0d6e1aac19c8d49243606ca100c09f0316080471f418b83160d7c04f818701f2089c707822d01f2384416e80630e121aac35a8263065e486c70190cf1c32130c71a4201830e027c1008229044f03e43848e1d21a6089a100c187013e0804114c171045108ae0fb80ca8453018c35b86ab247e056c19c420181f2386c0c8c2d50e0e16ec950418b830e027c07c92891c1605c475a409f8e2a027c1c981872512018c07c87170e0e062c7098ec71d223ae4470838306be010c06d8c9f1c52064477c863f0c9a328464e8e410d3106460218063089e08a20c5c187013e1c541c9818b032208041af822b05e601fc0c5835f0456039c03186b30d561c5c35a90d500e60eac20085c10b4a018c35b86b5045a09fc133803321b2051408842f3a5121c5c15d80e700c61acc86a80730802169413fc22d0491080638a839325121fd475f92890e4e3aec22380e700c61c2435586b51d6e09fc021820084ff10f48cf81eb1d663a1c06c805d015a1d6c43087e9073a0e0c3938ebb0e321c2438381d91c5a06a455385590c9a127c1f24191830e027c38a839303164a24031870705ba1124336868303223af41af822904571c2438380450086473c7228a8b081a2a4a114c0e70e121aac35a820180e60ffc11541918e0e0b74224866d0ce6039c0f5871507264a243fa919f00c61dac043807f019608040a48d4909fe1d4474b8eeb25b20e0c06c805d190e0bca0c5d28901f21c243838e0b1c1a381c1af8e24813f) (ReplayFast.packedGroup 6 0x286451686230f72395403e8077085e2724758c5351d5f0ee4219442f903a1ee403e80771d56126c1d6842e9d5701e403e846108de11b44fb89e10a17154428545fb8c3617ea753c46f093539867308a069ce701f403d86190c6a18c47398a2c9d4b26641b1895e9cc348f4432881d0f72395473089c90a5e3a6c75283ad076226c4753861f0c4a28a451685811d53176c2d24ea78a5e38d2752ce55247a21943dc881d1cc22724297807d00ee10cc316824511f1398603c807d00ee14c4730850713ee14ec24d83ad08593a7e0a686e709853a7637383389d3701f403d86190c6a18c45168a291c6a39ac2fd4e99878a3a5e23684989d271524267856c9d230f1424e4e8f8e4a1dbc2fe43a38d72169402a83a3079d3a3623684969cab3954746853513913a3672a8e8b826a3a1e29c88a69d0b1b9c0a683389d03397c4534e7f86da049c4534e7b90ce1bba73ac8550ced39ce51485fb8c7e17ea72ace55140d39c62c085a89cab044c09789c909aa01f403b8e5510ca1f1c3dc8807090e1a9c738870f086139c603c807b1cad39560978e55139139ae3ad87f89cb7396c4fb846108ea121c4f088071cd31524733c82b0ad539961e291069cc704a445345078a8e141a730c07900fa1184237850913ed3896712882c9cbf0d9c4af4e5d8f0e21b43764e5b80f201f470d8465103e396640484869caf0d844af4e5589aa1bca729c8650dd9394639787209c9f20ac416880710ce121c35086ec9c9b18942184e4b8b0a160c0194e2b8a6638aa724c46f0a35386e2948e1a9c8f0d944af4e238c32388a722c07900fa14fc29e89f71c362722721c16f03ad390692386ec9c7f1d8c4104e3d89da184a71ac07d00ee10c270ec07d00f63872718c867109138ae03c807706d6082c0de4e2984060e42712c8670dd9388e03e807b0c6a18bc50c8a291c3b15dc2fe4e1b88ca14223f6c05b0fda47248b691cd0016094a70cc07d087a1eb2354c5af0ed61aa23c6c20d0f1a023270ac04f0129384e1f0840700d938460fc80eb19891f7e02c84a90fbe43fc0a04e0f836a0232706c5870b510dfe16183832466068c1bf4e0b80760fac1f0840700d53826704905d07de4162704c3eb07da416a703cf970b563e2a702c55508ea146a701c1fb020e066a700c5870cd937fe086819a9bfb43bc10f461181ca184220ec38303ca10720e1c10103ea070c0cd4dfb84920c54191485f8c62217a204c58f081137e603f81da9beb14fc390440f80f60b241af840e8d2f074434b8d4987161c8234bc1d10e421a5c1838c898192116a15bc2b7012d21de06f8876990f03b49674c61835208324fac04b012d258e2c085a491c30b5c180488585ae1a14182422b80c208aa441c04301291a3e34b868f0e412206180887f8192115a43bc04d10ed21ee1af82c9015a1e9c43d800f050121f6025809490f70d7c0f5818c90f30ad42f886bb064521de159809690eb19bc33688738b0e17c2438c39907bd21a632d80ca8f1b45743c64861874a0f4a42fc5810be121762c385c690b718bc2f8483b815a063a08ac83b022921460798114909700dc0344845827a45e412c46918d221a3439042b985721c82421c03107a1210611882489077466c3b2483989520502418c7ad230920be2418116904f0e641f048238466165240cc0dd012d205e0708096874b0e941d186be90271cac382480d8e9e1e4c2b5480181d6115a19ec7770e9d0cd619a86b106791ffe02d8e228ff7016c8ab47f7859e4822399c05d0e651fd609590d88fe701ec93e47f185864b2a3f4c07d24c11f8e03e92808fc3017490247df887646ea3ebc1e31d491f560f18eec80db015c036406980ae01a2035c05700d501be02b806e8b331b0c2cc418d80f20632128c05b04a109f603d827c831f01e40c7419380f2064a1f1c05d07c50f8602e83e0811b01dc04643df80ba0f7a1f2c05d07c9096602d825884a7016c129425780b6095a0a0c059028104f602c813c827f016409f448b8d8a122a244c6c50911121e3628486850301ec140441180fa1042377c6c10ddd1bce36086f2890b1b1424247d3a16a42ca3e8c3692145166e361859a8b2b1b0c2ca45978d86165a07ec86901f91f3643488128f4321a43d047bd90d220e239dc8790e751ee643c87fa8f6321e43d8478390f21e0a3dac861102d1da643087688f5b21c48ad47ab90e21fca3d4c7e10fbd1e963f087cc8f371f843dc47978fc21e923c4c7e10f111e4e418882e8f2320c44114787906220323bbc83110011dc641887868edf216c425476b90b6210a3b1c85b0ffd1d7e42d87f08ebb216c41d4717910a1c5a3adc88510891d6644288408eaf214440c475590a21e4200ac87300291d4643987e28e272204389474f90fe1c4a39dc8770e251cd643a87128e4b21f4389472390f61c4a354c85f0d511c5e42e86a881fb1d8c07e40158e6a005220ec0d500ae107233ac35f03d60b241bf465380b627d2327c0f50c2f01648c9440b83c2102a30ac063249d08e636f82388c271cac441461180aa437220cc0850831026e03f809a812f01fc04b426380c6098a20dc0850835107e042841e8c1f1c1c308426b80c609aa133c06304cd0996031826484d3018c134429181060a42144c08305110a2e041828a851b020c14645f58106431a147c083051d1476384851c8be3))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c24b834f0a7e32741b58a90885f1b842ec872b0dfd0f5e23a851c86b704040cd42b186b6229c72f82b107ae2132158c80305620f5e21783d7140d10be4af8793085e28cc26288f9140d0f5e3b883d68563257c3ad89c90d8a0ac4401874e856310bc5198833056227844fb872b0c4a28b24fbc42f14663a9438249e1885e28cc2ee85df1432188c51643d792be0d6c453842f146601e403b81bf02260f5c4ccc6b1225120ce503870f12be0d6c453842f146601e403b88331c5606f44cc89b184061cb475d4833898a257c2178a330f1220cc47cc4eb13c21f2e2a4856a8eb710bc51984f10f961d6c2178a33056218a4312861f143228b451485810bb20f142d247cb92be200c3a787cb11f1257e1ad8e8691f3200c03c807b0d3a395a401c35b1d011d6e1ad88a70c3239cc50c86c31c3a14e4514874f0c660db447c435b940e257c158875b13ee10bc519807900fa01ec2938507103e208440487630ede26c44e48465100638e450c85dd06b61cac51685fb1452160475985a486b710bc51982b10bba0d6c37e89e10d5a131c2d283ad090938e63ad89f70a4e01f403c850710421d8c4d889c900ee18a475749b180fa01e43ad89f70a4e141c410876312be14fc09a89b09c47125435c85a493630ac403e8077093a3a441d68a190c5210ca4afc75b13ee281c262807900fa149c2a38507103a399a3adc1270eb51ff623784948eb710bc519875b140e14bc4e484f11d6d1d6e29e8709085e28cc3ad8a2d0e561c8430c86370c6a388c47c8a190ede391c36187248eb714f4384875b0ffa1c823adc75b1007186471a475b8c3201f403d87f90ec61d6c2fd8e731452286431986c31d8a23e23fec42f14661cb44cc837312bd1ad63178720885b1114070845a87af10bc5198e2b222e2662158c42f146601f403d89b10562044c21687150e56281c51683d7139214bc2698e5b0d6a20ac403916b090e122c2fd8463076a28a44f08a190b021b7c87446b5885e28cc50383d7139214bc15881131362134c72d856b0a8615244f086df09710f5e4d8842d140e1c741eb849508de11b475589f713c220742938547099a399a216c2b1022626c403c807d00ee281c21685251c8a272429f853b114e27dc2838821104a1d8c3c484310e1e06fa216c3d7085e28cc21688f90ffa272424a86af0d6a1bf439086390c6e178a3fec42d11f226c471c89f70e121c8431b8454885b39fc50383d70ffa272424a842d0d6a286439085311d351ff673f8a070562044c4d886c51c721ff429789f710061c9438483b50ede1c847398a189cff39fc1584ebb869e0e42216c4951d5620841b8842c9d4b10bc1a88a329d171b1429a87249cc71ef44244e3980f201f475f8e1a8ffb39142178a330c32188431387fc909f1cac39048038d8a14bc2698ec9091510b6315807700f60a921ebc2b1085a3a2c158842d109e124c1d6807d00ee10cc3fc88030eb61e241eb83c31432387451487071c7223e43198ea50e4138e6089807900ee38e21ebc3ad00ee01f4158842d109e10cc40187890ff21d6c249805307a20f5c75d4e399c720db47314ebb885e28cc03e807b1d4a1c8438386ab14521bf42fd8ebc9d4b10bc519872d140e26647158e629c7306fc731484f892610bc51986190c4a187c3feca2d14521cac752442d85620eb408989b100fa01dc4e48535085a1ff4404848b09a6281a1ebc07d00ee18647398e6b08650ac64d88ebb1392281c29782b1109e3a6c1e6c3cd003e0f5a427c2b113623aec4e48a0709a639142178a3300ee213c7678e391da1213e4d88ebb1392281c2698e45085e28cc03e8ef11da10ac64d88ebb13920ec44d88ebb1392281c42784d31c8a10bc519807700f63b847c4904505623b4639088d18e561152427c9b11d76272450384d30a5e3914362842f146601f403d88f9109e28641da862b1da23b84845904511a21c84396872b133228b41b482e91dab1c94769c73d0cf9234603e80770c0a28a42168e6b1c39213e4d88ebb1392281c47c852f1c8a3a6c42788d11da21692468c42f146601dc03d85d9145a234431382e70cfa0a8c3d88854909f10bc519807d00f615cc35985810e4228a4396872b0c4217f44cc8a2d109e1e6c3e84ed180aa26c475d89c9140e134c03e8077079e0e8440b8f909d9f013c766c3a1079d3b263c3874e9d8b391c3924ebf90421dbc722842f14663b141d683b5143239cc75f88210ede01f403d85fb1d4a28a2762c529103e20242178ec5146539167228a069d8b44144f086df06a21c02722c5250e3a10bc519807d00ee3b1472288a7076210b43fe880310121e248828e2b13c22664763c6df22293b16292807d00ee20843b183b108593afe51685d90b4a1ab437e4ebb885e28cc03c807d00ee3adc4fb8ebb0e3e1494503850710421d8c218842d0c3e18a431283ad1452286451685810bb2169275dceb713ee125c2368eab13c220742a8882b1d76281c293856a9d7b17645164ebb899a281a75cc5470a4e15b275bc53b08de125a217c42f1cc3219491e442f9cc228648b5842f14523ad630e8e1c885f398450c8629085e281a752c7070e4110be298916b085e388c75a87070d821cec390872f1d493ad63dc8eb4885f1ee47308a19145a188c2178eb58a4a38d2759c3ad214d395640388370b2a1a8c242442f9cc2) (ReplayFast.packedGroup 6 0x24ea771c7250e7a19da763c6370575216642c872492773b1c450c37912691e9677c82291276228477d83670a4a1c7c7d48fa31dea3b8c1bc87a49dc702e40138151010a02040c48ee28f4b1b04042808311be282c39287130eba1e941b082792002217c2f88587124e28644954fa9921e08a277cc8a104523be47d4890e9df301fc450871f01063be415d500186f224b277cc0bd1d893b8e77c90011dc611d425a8522a00314ec1bc8efe9f570aec05d80af060d21d643a85ee9f531c7c03f808305f60aea4fcc18913f13bd61a68ef491ff23fc51b862711f523fe30d862111fd3e8e38e9244943f287c311861d146d287e50f861b1445228649d822911423bee1bc8890914308a4450815902ca3bec0af90009df7009c05c8151133a3be411448a18452228405c802702a2267477cc37912393b8e03f808306be3dc40d68fa8921f0de448748a18172009c0a88ef91d1a24ec114807f01023e8c0ae88a106f23bfc77148a19142226c26a8efa9f4702e401381511df23a3449d822906f2224477f818900fe02047d58fa2a00306247d0c07f01023f7c7a681b51f413f8627e83949f573f840da8f529417021404186210c56282c4964ef99df208a4780c3791245243e1b9890e9df3009c05c811302a2267449d8229025e0de44488915123a14cc0c4846509aa121c402881b1def151c282499d810a02044c8c4750a4124ee11480270172054403f808112763be477b8f0113221c744ce4f9784363b92505c85f124d272e4e584d5141526464c88f8984360e42780c07f01021c7c4cec1d902a6076a4c8c085013e44840418081024e0c8c39086bb0a7a17c47c4836f1322262c780899c9f1302140418081122a248c48e892d09aa3c06206904706be400277fc91509aa248a4c8c97f09aa264277dc08301023fdc1af903c9df301fc040815d02ae075277bc027017224ec0a8822900fe020477b821b02a605740ed871d1dce24d41b789a69def01fc0408ee5824e075239fc73f090d08a61148895024e009c05c8229112a24ec0a89121128e01fc04081d502ba256403f808103b61c7c38e853d12a23b941914ee78dbe1c02772c08501061ac435d87010be225c44b384d5081a41e249dc07f010205640af81d4845324ec77282291dce057c1c84ef586160c8a773c93b1dca3b9c114c0bd017602e4042808301021c6c38a871d0e5e25ac114887512b2147c2f7895112ce151c31f90869de31cf43924e599cb21c8a777cec909093bb63608e409dcf242405c802702a224ec7728eeb12e21b3c03f80810722054c4ac8ee30a663b9c0d8c1b11e5e06bc7a641b1837606c47d04eeb8dbe13ac3968700927724241a6837512753b9e36084d909aa25044a38e97078a2574314924c9dcb24ec1ba89089dc73eac7fb81ad1f013b8616c823504c93b7e16a8edc9687013c04b423d96a20ecc5a1423b847608f435f4edd845a0992768c5610166116a767d30708213b16076845a9d7f03d45394ebd80fa10ec3d64ebb81be0aac04b4eb38d2a0e1c1814eaf83f2032a755c2d305523a9611782889d37188c50c4e918aee4312743c59b1d03430c3774e7f80c212ea739c5770b29399e33c8e5f8e7a21aa72dd2370a09395e20c85ec9c8f0a5c046926324ed39163c9874e905f01044174e398a7a076a08bc3ef0906045c035476781e203d479241178ece045a70ec10d229129ce02c92fa946701540194a2d8b121b9435f4a07816e02d4336488d83f6041c0a8475b83c646a409f470b85aa0c12184c791111a20843b7863f0bee1a7c3944303861202d418143278d620c9c89446c79b561ca21aac5491c520d52193c75b02261b8436f86dd0d8e1ac4419812f064e281c1b1836706ca2a6c5368a9d14ae0c3423182450e162a8a503ca070ef20dac64c4a0793921de41b58c950e22118c26389e1100a203c2a486d7095a0d441b5836d182632445d0832909e608fc133902c93932a1c1b58c9286ab1c442639130864f0d44097875b02261b7c38886c70e5a0d541b68367064e27245038ba7098e1524514c9e1100e0e4441582030ad9281e36386df0eb60d44097872d06aa0db41b3832713921b8436e823f048a099c1c782e105f61cb4089870f072205a45038a19183e3324263902d049e2c9a50cc5750b2d281e388870f107a20dc3c3885513c233344fbc6450cf1278623184c7090d27263878cb5174a09142a48cbb0aea165c41a8dab0e5219141c782fb19810c9e1aa8367025e32e436386e10eb60d541b3836d1756307436e86df198e118c11f8267048a0d444e48153164a3374127870b064e3ee24e4c72d07210d56396835106aa0e424afc5af0eb220d21aac12f0d6220cc3ad81130dbe1c44101835515122a1c5468463098e152489b848686ab1ac409788330dc20d541bc8a7091f320dc2cb43558d6220cc37086df0d8e0d541bc8a7286ab118c1b2837914a6091453c83550e171c3c385857523c51d6e37086dd0d621d6c1b3883306f229ea453c79311191d6e36e875b025e32f23adc6b122521d6c36f8ccb08c61b8461087110226121c403882b114e0dd464e872d1d761c44101856d19bd229e36f8ccb0a92337a419c351245d1d6e66f86b10eb633cc26a84cf197a332c8908a9106d6447464e475b898a1b7c66584c7197a04bc3ad48038e5a1c823adc6b10d5e)) (q (ReplayFast.packedGroup 6 0x75a4a3c57f1f1124d63bb883c925f169402a8ecc92571604141860e924f18b404587250ec610d248ac6e70971235629385470a050cf6298833d214d233e1e083c9006521ce315836905ca0a9a3c8c085010621ca186c34d003206c4467830d11aa24ac48a89271d360d3400c81b1119e0c3446a8915124e188c49587910e5a20dc42a834d125b0e3c1708678922b091400c48db9e1e409c1f5902891ab0de40d846a989e6178a186c72d215a0214041892f11ae28bc186824f0db2091451186c311aa15d43198f970bde0a64380863b0bc6139c27686a913ca118c4e648d5a15a288c5178a1f11aa20d450c48d5945e28dc2bc86d911ae093c3ac88d38c9a16ba467c019215a233c12285e0919f02ec0148263003242b41a688cf125e235c44a8a2e919f0064856834d010a01fc04188db122a234c42f86330be2233c15d85ef0ae6188c170863b0cf2215c2cb48d391a602f405d88d50cd618f4844491593960064856834d017a02ec0428083122a410483e86ef10ca20dc496866b145617cc844492d810a020c42f86330be2286c2b986230b2d245605d802904c60064856834d017a02140418895125a19ac42f89150c46249a496c0bb0052098c44a8791211124563c8808500fe020c42f8633124e0aec17086791d36215e3de88568f230214041863b0c7a1e4449648db817600a4131834d146a24d446d8895849e40c23c8c6330bdd0a6e36e82998e5a1bfa0d8c019215a25ac48a8909069a06c4089812f128e09144ae8623053225c43968eeb12b225344f0880b0eba166c74d83b512c2250436e85d70dfd0a66122895d0536251a0d8c019215a25ac48a8909069a01fc040832305321ac4122889512ba188c3c888e512e21b3c0d8904491cb1cb427887008f230064856896b12ba24241a680bd015e251c14d89710e5a1c04279845c8537188c36783b91d0d0a6603f80811df1006614d879112e200641a689090d9e1bbc48a86c111ca416c432873b12d6239405d80af00fe020c45e830505ce3ddc14c903a922b24544ac4019869a0a6c3c889710d822424472905b0032256483c891510ca1cec03f808320820a647c249158a5e149c4a3893b12a1224636084d90a66390200cc34d0536242405d80190052098c45e8891049e25842e682489123239403f8083203a3d8c14b869520411e4614d8909069a0064014872d11221e4437f8fa1122a258447280bd017602bc042808312d622f41828fa305ce093c811885f2036259c33585f320493e8e00c802904913e862ec8248922b006401485cf04911e4605e80bb0dbe1b743c88f9721ea25344b0891512ce19c432690869f2f02f405d808501061ab436e88b89f1317442d24f018e5e0e3a505c085010214f428f4923869a1cb47c4491d8dba1bfa14dc379053524661ce9186922b15242a889ec91bf1a0c22e4891817600a41314791817a02e404280810d5e1584291429b85360d340428081126a237c1b28a0b12461e4448e893b122a1b14297874f0f0e446448c889113c2150c08985231cfb1af4191489194160d9429786c50e9e1e1c03f8081098e118c7648203090e044c0ea8891034e3e823c8c07f01021e44448908b1cf93b26722856c9cfb1e4444889230a4e237c50583650e5a01fc04089150d8a3bac48c8e7d03b6044c76489e09cfb248c48c8545017a245423286c5015e1c7c73e87011dff13cc22b4e7d810a020c35685f1219624b23c8c1891dd6248c29384f711be282c1b280bd017202042ad891924f615143c88e7d0e9d0a6e14d8f009df71b342658e409deb219437749f98f0e121247dc5351c81226e31a8720853723ec03f80810536226c4fc853f1de927e614d8efa91ff1034855489b93f223fc44d852f09aa1b3c1b286c1208d27e603f80811f2d23fe1b286c100fe0204505889121463bfc48a852f0e9e1e1c10d81d903aa14f40898fa2853723ec1b286c1069a08a4299829b06f2282c48a87130e6a24ec3c4881b123a062493d891911fe01fc04084e501163d4a47fc533098a022c0df81bd0226080c0be48b98be217b4317866e853714cc47d83650d820d344fc84d5053622e436786ed10ca1cec31590589173135429986c1218d22a632c869885370214041885f09aa14cc0d283650d8201fc04088b9215e432437888650e76186431088ff0e5e1c844548fe705363d32864c0850106217c4968279208142be1b286c1215e431e50590b58e7642ce43286f2a15f02ec0148263010a020c42f83650d82020437888650e76186431088ff0e5e17343908a2b1152093c7f248b98a6613541b286c1215e1cec43286f1117142be042808310be188446a48fb86f2237a47ac085010618a430f88f510be23ea856c07f01060bec76350a380fe0204845c53f026a076a83cc6cf0ddd417637184bea0b7021404186210c56259c42f895ca0b30de449349cb8d9e1b2c49548a98a4a0d94360892d11521b3c29d89cb208f18b4720499d817a02e40428081133a158428f50458d82493281ec5770b2d27e6042809e915327e44545001881a140a7d4c465090d3e8e2438465123924ee04280810a7624ea77cc21b03a93bd610d81d8927711bc29048a18642076a3d2c5d90df916d62da86be845308a448787a50452009c05c81511dea24ec27588a09deb1cb4450493b845202e401381510f4a) (q (ReplayFast.packedGroup 6 0x1bba72ece5d091548de26a848aa46b338c74d8cde9d23187474845ff8af219342ff522d86e63332915c37319d948962eb85c2a443134c2638d60a43f1cec730475b80b21d6a722c20b1c8948761a38334a437188c38952199cc6165a55bc4d309aa2ada908c6c92089483e1758ed49c6338c42fd49a9a32a26a2747c6c31d1d48362668d72a4170b6c34c5209846a0b641484d6389a613542638d62a3f307d410f51e78c9a337a8e7c61b0c3a3772747c61d0aee3a3a8ddc2db0cd939062678e4080070b0c00149278a72249a207c1eb081d1ce621f87388b5b1b442d64a2b80ee28aa8c4c0d5041d3b462238ed08fbf07c43ef50e781d2479a517c61d239d12be36684ae802b016c00a43098c7e0c220f6c1ed145d258630e8960a19f07e42b04e8381da4aca707c03d1c1d142e233850a8a0f149c2834e358c4a38d23f9c2c90fe51fc606c87f08fd310f43f447e388721f8a3f0c2cb0fc139e629390e69cef01548dd4e6f83fa433a736c1fd22d1380616b929892571cbc70048e58c6624aa385c35311c90396072870a93c314bc4f042b781c20ada359c07900fa39e473b807b1cde4a2473691891d061acc35591f89ce318c4738451583fa1452903c12712b9279602189e48beb0b642fa52058b561cca901c0b5016e0a2c8ffc031083547f622782db019547e62d585cb056147de1168262a3e7138424a51f189d212ea8f7c62b143147ae16a8268a3d30fb481a51e7870e087a8f2c22d04cd478e3118594a3c319f472f86f2a3bf035c39951d98d7a0cea8eac39907c541ce07080988cd7113416d860b0cd51cce83987329437088c50d49c993920d8c1b38a9aa3a70d8c1b38a9ca3a341f484485f32081473e1dc8e729bd7189430f86291bd547163168bd0895f132c23184aea3871b942bf85c09b330ee46cc51bf90ae19e228ac10f0a2946f6021840113c9220e06d8882a3770aa42d191b7845e09228dac46f0a3946be0fe835aa3531afc1d291a58b1600ca363c6c90d8d468e08785192291433e22590ce8cd31cac1a886fe8ccf199c064866892bf15d474d864512bd468616a82648e7301e402e84a303da1ce477c49cb8d9615d44e586eea33f467c4de84cf1369467e26a84cb13a9467631490c49dd716ac7755195818602c48c9c3e708ad1db60e28094823304f43b691710231464629484650909461631186769c8b39142b8517f89ee156a8bbc6590b8945a628b819ca2c7078c06c8a7287271cbc1c95161836a1e36068878ca2bf43fc1f2515b80c212ec06180bf1d6e157a83dc86724791f761c285710f261f7281fd08720f617cc81f515780c205fa8a9c1f1095204f28a5c55d1d6e0f3a89bc06100be05e200ac07b04460052898c6e7067d449637184c2a22305d40ee45ad8c8a16b2886c0610d721ab426150658d7a1ac42614f159e2a3c5c1f790649e2b0fb41f48f14a20f1b3437651019cbe48f2874c2c723b11f5619487d48aa718dc39044f98186017c01292f70aa613e27d4c5291f511b1e37686c710c543961b98954a1bf1fac8e490fd239a002409e50dd8aee18742cb50d98d721ab425f50d7a60a1e5286ac5750b29172616691768b8b172435685c4a1a71b2439450d1893e1582867c5170abd432624684f4a18f14fc96e4ebf83d23afa857c53b0e41422e892848aa0e7004c0028e12a0b718d42d250598c56166a36bc4630dad380617d83948693380446342998dc20d2414c50478c721c8281dc463090940e637083451f41409617583849c170e64705501ba036131c26989aaa03726b426489d49253030c05f80610ac224a42af4a17818602c450b4fc588da12fa700c9c7049e244a50bc5dd0bb2117246fc35111be017c50b8f1d11be285c03084bb00c641fc8398fc5205e0fb425389ab1c021b743708f8993be245c12788c89c0341fc83980611f8a129c25d80c10e021c0c309872d13c6260464388c905d6414a50bc0c3017e01842b0855f0dbe24a623a84be91bf13cc27589290df6030c05f80630ac240bc4948a17017e030c2b086fb11be41cc2d59086942f24a437d80c3017e13cc27884eb0ac2030c0588025002e11742e985d9135e271c50b83d3076a41aa494c35109d613c427984c5200e380480d8f891251406e70080bf018613ac2b084f109e613148399023204a40e436c83db203540e61ba8974a04b0dd44cb4e018186030403186dd0dfe171c2e4872b1c01408e14c86b10e5a0e440b49128a03702fc061856100c627544ef89b50a5e15ac4148dab0e5216ac81c500780c6018419a4fa38a7a1c827d0c06300c20c4c19d4f899222247c48b8f8912253e5e2bf85c69f1314bc23186d70ad6203c41448df818602c446f4f778c1618342e047338e66094a77cc39907d20f7a775c2cf04a53b36804826d200d391e05b80b50ce128de1d0841894570b1406991cc8a2b14548a4418d846e098a001c35f052e28dc0c68003001e28aa51bc77f0efa1ebc3a987f3000a0232517c4ff032528ae15f8e46944707a407a8140943f0ea435f4a1b858e09624fac1c906b5279606d80728c0f113430383a90835273603182650052032a4e5c865106e16524b5c6e70d7d211e314884692c30ed4739495d868644f2423c3b30b290c2630d854706121a8c35088470bed0c262a3861b06122352493c36d124d253638f81d913ea) (ReplayFast.packedGroup 6 0x4eee0e88720a7730dd41b98c26a76f30ac1bc8c92a76b330c66d8ce5224e32ca9d9cd350a8e34fa9d8c375275f31cc62c8c4b224e31f29d6c6f306ea21941b98807182e464460d4105a32a25d41b9893c8207040c08286bea757042435f46d58d921b5272dcc971cb63252930c53f2222125a10cc21924c14ea68a481d4a74f1c740eb53a58a7a146a9d1c34b066d4e8669a8d1b224e342a207c223081d4e7e64c8c97221e324a9cec47d0a394e6e3128eec91f71b0426588faa733189482248899112434a9cbc7a70f154e5600b802500be0f54201539399f6134468653918aee211a84cc40d213117de2bb85f6a71f1b942e14e75906e39d29bcc63f26f14d0e9a187348dab1b4c36a8c669cb71b4c2a884671cb61ca29c6c0b70ac54e2e29a8d82a71314fc24b45f98af217e29c3c4cf1add39063608e40a70b021c0ee53838e5e0be41ca53818dc61afc8d2c58923494bbe9778032a6ff00c412451a98dc646a2945d28b0b2d2f3e26784d5179d40f630e903ca53b138474652198c7e486293fc47714591cfe39f86f2a43318ac361927f24324df442a50c38d864a7281ec6ed218640f29bec837207938fe71f842aa6f70d142eb90eca6f3187417591bf2079184e2798612a6ef1ef474d52a98e561b841a292a8a6eb1b7c2738612a6e7014413f537189ce1c0a90cc5770cf20a5490c936aa6df04a42788496a617151c985536d8c9a2f0a9b5c5770bf1470632691c0907f0a943cd883ea6d315e436c863d26cf093c2d75365826a07729b1c44b0ab511fe018847ea53b4a74391529b8c3e4a6a9b0d25d0b354d7e08984c5090d4d7616e818ca6b702dc2b05359818e115a9abc47721994d56063845aa6a70ba41738b32a6a30bac5db4dad8c4e19146d6534f85d20b9c59b534d869a48ba1a9c5dd06a54d2e1738678a69311dc35f51e185ce47829a3d1710fcd4d161a2913ca687206c282508ba11615aa893c3b109a6449c8c8435389e60d4c87753418a92493299fc2eb15fd4cf640c804f03b54cee46785a4a6730d2c381533785d219e2721c1751c854cd617482e716714b7e39d92dea667112c20d533187624412997c86b0ed616ba996c57f25054bf60c292fc9d5318d4754532ba5064ca616e8262a64f08bc98a4d798a6a35e2405c465081a134c1d8848508561d8c40552c387624b0a992c3b123212f66316861f17b120660eb881903b544c60a69130a64718fc33b5321876233fa6bcc5310a5635e298fc40d221d4c762a192c6a61b187c9864ef788ca3bda5fcc61f0c5a2fe291bc6cf0d96314a6d6c2e726110a8617382a09ac731f42698c4a9ab7344426c8cfa9aa7313c26b8c429a9f354c6b18d4f1ab535b629792369aa7354c98e8dac9aa735b46c584d11aa54c7626584d71abd36b66b484c91b59356e6bb84cd1ab54c6e2bc863d0bf137e60408df8a6331b3c3668c2ca62f032405b8304a62b0b4c14553138a622032988c3a10835303630f8c0ca36301648d8530f8a7e04a4277849ca61b18b45f7530b8a923472984ce6724794c1e3228676a603152426786c6a5ff14ac63452fd8406075a8a1c4f321d90e163ec838487530ea42d245ad8aea3a6c41a875d1b561d64435924d0b5a128c8a14c0d8c4a18b460652fb8742107a3e6c4ab0f9a207a97cc4cf09b235826d0c5471b414bc663983751a694bbe372858b0d7d4bb62a885471b592b8e9768dc70a5a2b8a976c5270a662b6a975c5310a5634aa972c52b1b7d4b8e54f8527154136962a88da4a5c3430c37652dd822606fa96dc6350afe17342d252bb8c3a4aea96cc5390a622b8a96bc4ef092d4b4629892d0a5ab14c429c8aa0a5a714e452652d18a722b72967c53b08de0154028849aa21344243794e818c3a3a0473952cd8c561cea965c3b512c227e64fc883ca4fb49f437652c98c520ee477747db8f7a1f6a963c64d0da21ca2961c4651ddd4b061dc8e54a57f135463a52bb8c422f0295ccf3309523ce295ac5df09e61c12245c48b10794abe2a48728a55b1d6443152ab8aea1b2c862435989d60d623d2c6df0e561e92777c6c51ddd4aa62e986fea54b1b2c3774a1f874e287a951c4cb09aa3692950c5790c9a17da94fc0ed06014a763de8a2ea53718a43168c00a53342fc152529781161d3c3bb8432a52b14d429c853115794a4e0268094a52314e4563528d8a722a6a945d0c30de5122e3c3848aa51317542e250b39caa42ca2c8c3a90b2149661059258a50f111420d52859bbe131c6da52838dc61702764c5491d912b2e2658acaa503132c6d4527f8aee1874119c2330b2d49f6432881d215549de37185caa4d702148588495092e0e840908032914f229c2b54e259c4a15b2100c085092a125c1d082009b4315246d04a0d89b213446d449b3a32a26ca4bad19512e9278e506854913c539063668e40a4d300b4017829101924bd283dc0c5018e41ea933c0e700e5498e31190b4a4b3496437652618426032a92fc6e3097149763c3883ca4af113416d907aa4a70ea41d085a4a0f70a4401892f4911341ec444525188f200ca927c0eb08b949262e7857f2491493636886450e51491e9238d9aa4971b7c27384b8a4931b742e052478c8a3652922c63f0c9a365a6a7c4cf09b2353a920c46511a9443e23288d50d92443a91fc4790d7d48ee30e8d36a473206c414510fa21e)))) (q (q (ReplayFast.packedGroup 6 0xc7439081db03ba1a0473781f5282e452427a84131cb60b7a450d41d039e2644a1882470482107c1d3802f004a167404285cd079e18d436388a10e12104c39086811ad2150c73793bf03b24b0c8674d698a3a0654a198d69016a4f2a6b4c51d032a3a7a450cd6923da031c22588a0883f107c20d8d6d21f5426604294029323160431a89911dcb24bc9fd4e9f8196396e09391409323160431a81cf0e0e1c84340860f010639c4a0e8241051203040648991083200bc0938212932335b4a0c90cc9143505c8a488a08d8f049c888922e87af1c244c842df941611d41eb86c7032a479416f80ca9c8f0dd41b98b8a93234fac48a488193224f7c28f46938a5e15c21e7c1cf28620f3c4408693013e1a3a180c0af01760c02349c6350d262ff26b6c11f032e076a5fec41b0b0624ba349c6350d261c8438491ec92d7065c9ce491588ea25aa440c0c928691b1e74f8914879f073c1e7468985a60b5c30743cf8b021c1c31a87210d261a244978e7083ab0b4c14441cf8a7e073ca1893c2839f073ca1883ce839f075438e86351102073c2e680eb27d9073ea18871d0a4a14f429f86c7110218d40ea81cf240e391c10193bf2132150c27a817502be41941914881a8622202363c53f0c6a1604a17824127f64e7c341892e83ab50c429f93c3286207541e7c53f0a7a4ec20eac24717fa14fc29e87190e3a507431a86c725b617342bf9103079e0e8c9f6802b004a02d4059940f229246a40ea84f506424202363c6350e3a2ff47728e470b3a50c437988631b5614fc29e85250e325074364910f257a1b1c3798865103a201c4ba8d6d02260754040818525d20c4c9618e5b2616479a974c6c7276e4ba49d6837926423bdc64c510f8a7a1494887872727a1443e379886d0f261b049b693d50ad6151c98693af192d3b9612094310a7e14f4a0e86350b0250bc9fd8419074e4e7c305910f1ab616049dc8e6f1dc9443e31d853d0832009404284050a7e14f42928719221e4e84a10837306264b0ca02510f8de6218c6d5853f0a7a1494364910f257b481c95e539f8c1e115c05a8288a21f1b049cf910f06ca18b490f53c39ab64f0c1ba92071aa54ec690394209adb35b48f38c989adb151c9ff93211ad94d6605993589c8f4fb47238698a753391c9f648a98c6a1734454517b92ea46541ba891097fb14f4a18941d21722ff49178127062e4ea25fed431217214f429f942b0a4a507419081d52292440c96d92072172452427e82e117f942e6062917a97fb041c0bd84c52762504485c8bfd0a8e50a28f3cbf923cd50469d092e9282249d41278379193922060768880a86f391c4705435816e0c02a19c22f051d50c610d942ca75f0d9490f5099a1324ebc63e837919c942660cf86f310da1e4c3419098a85f196c2228e70a85b1cbc913542b9d5618d42c093fb0c1e1a144975403874200ca84cc57117f2479c84c53b5888a1062992d3251956135c65c532589aa500a8f3c6c10de642d4432880706ca2f4c5e5932517d1426666891e7213233829d7d4290a8e4ed41bc93aea853336c1bc8c72a84f2d3c1278d84a84b03c409e54238be609f29f8c031005a1c248a480c725ef4bdc04f5357874e1062721c53f026a126c24e86bd08de11c42398323219a390c05f91489ad3067c9f84bfd97fa0da46b44d539aa61364a0952c3a6ae506a6b4cd791ad2362c6e3862d258550869d08d7925e20dd463e8547275d4d5e9fe9356a83f3c6c828826d20594e36059938ca83b01341228816a21f2ee45df910f17794fee2c0863527f639c2a0dc31312d5506620b8e70a773353c262860f0c7624549dc53cb81960b7c90391e4a1734f2c39390b8a5d34ba461753b9a77242e6364923d21724af2999c53d2665505e83f872721054cce23e8197282e4ccc29054178a7a4e9428e841b032e43eaa0ac1950a395016a0293b4a82730f462184d518954fb69f68698a8232ce42a38b36a81f1ac4189818d0b8d502e86693f52815503637293eb0d7d4f6e9dc93daa817047c191540986e63052a03c379191950166728549199d4f3631682a685fb4f9c17e53bfa7964f329d6d3ad277d4f0e6ad837328024f0c672540389b23292a00cd1b06e6330a9ffccb706e6343a9fec6e7247d4fee2f8822f27f317c432e8288a7ef047c01953f5862a0c5c01953f38d8242d29f5c31927d54fc6340809f0e414fbe0278816a6db4db45e2509f88ea4e9284ed09f0e4e42729f6c44908ad4fae18d8032a7d3111c22b53e786ea0de458d53e5a32a23129f1c2dd04c94f862ac853d0a4206549efc4470ac14f762988570a7b7328c1bc8c3aa7b315246d153d78a864e929d8d3b11ab64f349d053b1a7964ec29eacd3b0c9a34e29e9c15f06694f4691e86c710da0dcc3c991e7279f14c42b553cd8d8e4f3c1bc93cca79f30dc3268c34a79b327c3268c9ca79748f4431837306ea36ac61192c71841479e8f38ce09017187c40553c99e3e41549e3c26d20614f16373847906361afa95ed2bd0e51048629f90b10066048424b53c389a632ca9d0cd79274234fa109c1dd03b6084c8a453c18a86222295ec37506e64af28a2c6e722893a7e74f84f4a54f0dcc9534d639ac631629d9c4d5182d356e6ad8d0b1a36134c69f4d5b9ab6135c26a8d00a7434ecc9d053bfa76e1bcc4328807232248529dec4d7194d) (q (ReplayFast.packedGroup 6 0x2afa971d2e30a6614b4695547d8a6214e45464dc38a6214ac6e1547b8106021442f547986da14cc39d54778c4619e2a3ac6231dd951ce85680189d0f188c74349358c5210d449a859aa8e31f9440a546f880e4e7aa36c74100d151ae2ba8822a33f467c4f354698c664d9e2c3860e8db31b649b3426984d247ac34c5253a4a6106a73dc345085d1f2673d87c8a8cf08d42e54e559caa394a421c01d1085012e025809aa8cb09141815097a12e00caa31c46d226b1b9c89a50af8e1242baa30c54721a5517e36685452215036e02180daa8bb258426b92e0a8b7014c24a500188ce40021d1c5870745516629f849aa3e711b48f954578cb23832887c08305b6443a7f6c07b00f23fb261acc9d06f230d2902c4412409515616d8290a8a71b1429b873aa45b48b4693485d8cda2174337498d931a19f2a28c0370119513e1a68180a89b03d409e544b84760a22a24c44b146d28060f18a00a88f16dc35f5445873a10e41f05443806e01aaa20c445262150fe03d80791e9508d611a82d904c550f616a8306a87709fca1cc3130682014419147ff801a004c3ff52b785ae4adc2605435888615aa93dc63124f51ca6324854d0e5109a616e8268a6e31b7c9b8542fa7ea00cc08d83228e7f118c265873ea8570c4c7425429825e13bc24c5421826a44f2a0ec6cb0c9a1ca2a0cc7090a7a213aa0bc44b0831504609a8eb6a81f18fc73a90dca817191450c8837125b215449654058766215e33b88570b31500e66e837918e94ff618983368b87161c2e153ed84960cda9f0c4170a354f6623c84bea7ab0d0489e53d1848a276a9e5c3670e75487e36083670a72487a9e1d23d10d61cf4983439385f60e4a85ac6c10a720dac85a53bf80aa4262742c3431d094e4e26593930de54ee62d59074a3bf0b048ef51ab83ea020407591aaa76300e407981a701aa063c72d806aa75f07c42529424a75b10fc77c53a181060b64065539f88720e741ef539d81e607840c7536d8ace079c8c441178072045a41cc1f110714c761ff80e727d146ee30591baa5af03842228095003e106293dc5810c1d46d629d91b48b67093c2d9433d8c4a0cf24c0c33f1346237c36f8549130148761b98904a21b10142d449aba32a26aa872c06300c2487284ac18924f5284629f812925ad28262ba919c940b13bc75b4a0181aa08348fd806a93ab46542a489aa937b0f1475449ad8a5e1354712498d9cbe1bba48fd02911df12a4817433b80c6018435d86ad06750cfe19f8a1120724db219fd195135a4dac47785db140218a419f92ab140923be19f8a050d963bd441b833f140a4dac4de891f140247bc4778a090a86222431d895521ca26324aac6370e5e0bec34c491f937a0cfc50286cb0dde218c6d589d5141213e406180bf0abe11d44aa941b123d28268ca89ad00c247c24eac581221a4c7450449bd867e281436586ef10c636ac4039195135a4dac06180c100c227544de8a01273a160450486710c9a4b1c7ed84a9212926f641b833f140a4e7c19f8a050aea46544d6805f080616641dc84ef13794e7e2ba8837075a16629cec9d51d520eb41e289bd233e14d481d433f867e4daa9c9c865100e40ea19fd195135a17549b6806300c21b946b186bb067d3e863728fa0a6df221c41b8e9aa6130b9c3139308a6db247c4aac37912a94dae06180b108b54d2631a9331878a251a990c49f233e273c2638a1092bf1b444af43a38c5e0e8a2fbc61d0bed4c3629f936ea61718749b552578c16495a739c61d1ce5383e0688e0e9c6b14c471a496b8a7a25aa3fec53b0ff94ba61fa84548e6f016439b437f83ca0dfa34bc0e10d2d21e61548878a1bf016486f52cd83c65092002c7990e8e01a400282529d7f01e475f52bd808e44ca91fc6c32599479e361873aa35314ac391517b906e166a8a0c535266144460a883170645443e0759216a207183c2fa85caa12f4fac9fe508d8d5e1ac408840db81b6025a7ccc58307861692001c0d3000535b629e8d6c9a0f34143268d069dcb1b9c25f4e9f8d761ab419c4e5ba3161d0a720c6350b023b926b6d3a50a4238140fe80ca9ad3111422b4d638dca171a6a9cd531ac500961228024945b187c2988e408cc31964330829093234bb49ec8dc6914311dc1d5480d8dce4d22363c5491019107e123940a839f0ec467e4121862628b2012c025098a073c20f81351d1a04844d99195135a133c4d545559352465426a89ac883f0094a18841f1ab6481c1ba8d62883f0094a188d5b06e64c921e7d3930996135c67e4025804a50c41e78121839e04d46fc841f082650740ee83cb0482502c0ba8120883f104c24d84732199104e1e1847109350f3e4ba919506ea481c48843a38cb2183a16fc6e3247d0096a188025240e4f6a082cbb506e62f2207cc5350a62362a012d41d039e26440128241048e50c408280f907461af418b831f1bf2076c16f81dc8747049c31a8025074650740e786c71322091c1209431020a03e46fc81db03ba0b7c8818f99212e108c84642df83ea452416f93e10aaa200207cc635125e160c20f4025804a50c42e68991039e507407c8317063e0c4c6fc81db03ba4efc8bd81f50a860b7a07cc127283a073c36381dd064605c407c869085bf4524866847b274900962e68991079e073ca0e8635048e0904a19841f004a00bc45086b7063e) (ReplayFast.packedGroup 6 0x1042207d42302160424710840f0b6a3cea207c7990efa508c90b81071e4a07ac86d8f2902160424077802f005a181c874840f1e6a1efc14890f71e5613dca6b440fa84643a47999217020e3c9403c8a2303d6436c794805b0212042c303876102760e74338805b04aa38842f5841109ee52cc35f8609081d52ce25b8562a1d3508c90b81071e4a01e451181eb21b63ca402d802f0212042c303876102761e643be80ef005a3ce48748f3509fe07b41af8f2b052217ac208839d1e6543a6792841b0f7f016c2f5860b081f103c79546078c0e1fdc79c460784aa3884799860708723cd2303c6070d7e12dc2b04799a846041c79281eb00f2288c86d8f2900b6485c21080270042095421b80cb0fee3ce43df8799005a03ac6e880e71e4e3cb4781838304da0bd43398f3308723cd433785a721d253bc79552178042009c12a80cd242d508e010802704aa3cf4a1180cd0196111ca5954bd8bd60a4479554239e7a538c7998f2f21b63ca42d5805b020e3c9403c8a2303d647343a291c902c252dca5e8f02a1b7530c01682629447288c1688f3c9d07050487f939e9447537c15e802d29a10b3e16784a90b56288a00ac7410fca1d0c1f383f51e663cc41cc94231e56088c00a80ef1d060b5c79e84410b560f82741d4231e561a543a387550e821e9c12a8c871d06436c1c082931e4e1fcc0f28f25299a0832a11c2d329ed471ea638f269d670b5c90b4259873211041f485a707c21fbc3a5803b0b723c9c7598f2904b252fc7964eb380760e6422083e90b4e0f843f7874b1d663cb406b806a9d670fa401d85b91e4e0b541c38c871e7516e606a806a84b3169c31d80ed1e52171416786951e5e436c75982a901923cac111845d02ba0fd47918f310652129c12c91c70b710b2e1659422a9f33b8479450dfa1be0f7a8b6d16d1435537e1668f28a97b01ac00383e084ab095479d47bba9623c0a12ad4bd1e76537c79481df018e02cc06282cd04aa3c8c0fd81ff03ee3c9479c8f2700f203543dd8f2d0d2a53eca7c878b29fa0842a7cd4df1e52016c0ef94f8a9f70e0464347bb84aa3c8c0fb8f2701aa07ec792807903fe3ce479d94df1e52077c06380b304da0e0ca7d82110f7653f62b394a588ba0ff479b47bba9be3ca4166805b03be19cc34187f11e7a52943dd54fb84aa3c8c0fb8f2701aa07ec792807903fe3ce4a6f8f29059a016c0ef878b29f31eb43fbc43f1e650956a6f8f290652077c3fb8255027e3c940fe92b88fef537c79483291e76077c06380c50ee643f48b694f904da3cb47978e830d2a436c1548f271e56035403d822314361fdc2d384c11e7953e6a6f8f2906523cec0ef80c50b92194c06b8f2b1e5a53de1548e82a9eb1a2c22e54f38e8201baa78cf3529df182c14854ed81b2035c79394c11e0553ae03794e987da3ccaa73c7271e795346a688264a9cb475479854e388823ccaa70c3fd08b9537e062895d23ed53761928262a9b70b0c1688f2d1e7a03b422492e6a2bf457c09f54d985ba3cf406480c50e4e158479c54d786be064a422c1ef00b20ca400591cd23ea48040078258801700240058844a9ab0af416a8f2904460ca4511c25922f2288aa69c3830f5a1e2c91981a3064a0cbc33a8f231e4a1cdca5480ef299953462dd8f3aa99f169c33786851e7553360d2819aa2e7079416187ac966b01ec16491cc81572cd4055815d1e5d2cd60b28f2e81573c9c0a68f37015603b40738f2d1e06060c1c1832f068e0d2c794826d16822cd42678b388157052403083251e6e52c47818183065e3ca479980a5015610dc1f6843908823cd479e808501960b6c16b8f2b1e5a088c136825122e601baa65cf2f065e3ca2519c3a51465532605a80b70cdd531e86d8f2ea98b0e1c79754c3865e3cbaa36c1df03ce078c79c8f23088e12d42b047fb84ae1fec8c6800128d953060b88f2e84f709ec79d54bf84da3ceca5ec27b1e053bae2d58441239248041f080131dd552ee0f58f24a9733cbca5bc16102ca3c0c1f68f36a96b03540ae8f26a9671c9c79c54b182c23cba2dcc5ab073211041f245b58b7216d2a57c46d098552b669b84d51a2530d661a8c3306f2326a61ac37506e6307a610cc3506ea3082723ce47171a0de45d053b3a7b652b41b994a106ea4ecaa56d3b709aa52ae6188379193152a606a820ca82b14f4a0a54a781e21cda487c07b121d529622187ac87ab01541ea47dd86d614cc3ee4e4586d63912a51c6dd0b8719642e151eb94e6437c8bec01107bd3c368f582350745143e0fe850f22f93b367668f0ca9430dcca4fc375183952762978533149150261ba9408a93718b415254998c5e1a2432e8698a92f0dac1b18a84a89306e44394b1d86e62c728a7c6e1229d29661b4836b14b130861b98c20925f24bc1e64e398a1a51224a0c373128123ee36688fa93af0214041885a937f01fc0408e38936f26dc26584d513ad26de4db84cf137d525623184cb090d259e042807f010602040458f6f1e9610340c4896693db14ac29889ec836701fc04181b2a9270d449b8490f85921cda484c90f121152463198790a91f1ac435d85c0a91b01fc0418ec6923310e448c548b84f225c2722c5331c8922e605e80bb010a020c45c548988ea148aa43c63f2611519e2bf9466a90b18dc42754838c3e14e439d5481a5c239caa3fc5330a5e))) (q (ReplayFast.packedGroup 6 0xbbe0b28f22859f3cec79780151e5a0b3c13d8f0304563c9ca7686830c76387ca74806f0e8e1d243aa87c1070e0fd4798803b05e5084617782f504220834313840685e7079417987f1070610743138211080f0db42b48ee2870f112422e42cf889209541678309a97e3ca2115c44904aa53040758f03045609b479482cf85ba16ec4e6422b870e3cdca76822b06123cac3a082cf1e52094616e8250870f03ac341844929c10c26a6094eb1e050b3e8c6865302ba0ca4791422ba9823c0c07586830892095404182db221e08ac8ca8f231e6605d479b84a700de101c9cf8f350cd6182c2d3944129c909462dd8edc802b3cec341844901da094422c85bb1e5209ec78183e707ea3cc401d8f2f1c023c9c06a80150b71094679d86830892130211bc1751e5d07b6a628f268347079c75e40fb81da3aca02dcf271e0603ec02d8f2d0d1602c421b845a81f704fc12a80fb05ae374209fc0850281016e031805a81f73c9c7818f2d0faa3ca412883251e4e0e0c78180fb015210dc12a8e210ac2157c0f6849f0dce11d4792813f046e1dcc0d186751e560a443048915065a3cba128cf0301f647da0f6ce6f02833cd421c8f3281f70b7402dc7d51e51002e0178f3301f63c940058437087e10e41678f38801703ec792805b1e46288c0778021004e09540058f39070e05040f68f3d04a2113c06580eb03223c9c8b18f2c859f0b3c79a41ed8282002c79c838700b63c8c1848f2903da288c2078f3282830e1c1848f291e66016c7918a230282156c2078f3c828303241c383091e523ccc02d8f2301de0284a768f2d0c0e0b5c16981411e7a3cac3b985ab22d9156e1c383091e52016c7918a2301de0b6c79581ef065246e2207c5ab10890e1e1848f2900163ce47998255093e103ca7681ed1e5a032430382d705a6156c79e8f2b0b56286c86b8386881f016c791849f00163ce40108027081e078c7938e110192433a207c05b1e46127c1848f290652103c02d8f23144603bc39b800b1e7203ec7928021004e095403e8f350896145c9c680ca881f002c79c80fb1e4a0954064840f00fa3cd428b8562881f016c2078f2286130c240058f3905b23cac16e8f3d00f6288c16a8f2d29da016c791805903de1d8409d8387019203bc12a916714e50e1e07d8f251e6613dc28b87e31e690c2607d8f25021e00bc00d8021004e00b4710826304ca50342db8f3a859f145c20c41ed8042009c12a80cd1989002e0058f29005a07b416794ed1e5a0b5418485a704c90b3e79980ef00b63c8c0f68839234e002c79481f10952016451191f5166a3cac16c825129cd07b60058f29064a016c2a180fb1e4a043c016826704c64494a6c400b80b63c8c19481ed1e5a3ccc1678f3d0b560e1c02d8f2303e212a451180ef0612002c8fa43879e66016c79180ef05a63cac19485b510710b3e0f68f2d00b63c8c0f88f330952288c07782d7242e29cc128c02d00f601f4a788f2a83db016c79181f11e6612a451180ef29da094479e8a73005a07b2128d4ed00b63c8c0f88f330952288c0c9c5ab297e064a0f6c07b00fa3cac79a82db29dd064e3f687ff07c903ee0c982cf1e7a0084013825505ae03ec16784491e79064e02d8f2303da3ca41948f2d032653b40f68f290efe016c7918021004e095421b80cb01ce03ac78187d51e4d064ea7682cf1e7a07b4794805b1e4607a47998a2301de095416d8f2b06520d7c128877f032610fc27b92131e710b3e0f68f2900b63c8c1678f2d29da0e1a167c79901923ccc0f68f290b56016c79181e901de09541698f2b044653541af8329059e127c3f08f390f2a462c8bf81928f333ccc0f68f290b56016c791879906520c223ccc05b1e4607b4794838786521e6479943099e66016c79180ef0042009c12a80cd0196111c2228f390fbe3cd20f6c02d03da0c24a7691a11e590c260c281ed070e00b4184877e870f3ccc02d8021004e00b412a8437088210fc79e8f3905ba09ac065831b022211f423c938c83db016c0c2908d005a3cec0f694ed1e5a185416a827b190e0c6c19c8f03070e035479341ed8b4e3cec2db85bb03da3ccc79e879988821dfe02d8f2300f207a4207c0ef14461cda0f6cf331e7a110402d8f2303d201e402c8a2301de00bc0168255064a103c79694ed04c608d4947876101923cac8c587ef06be064c27b8e5725ea3cd41ce81ed07ca459c79c460780b63c8c013825501da4b9c1948f288b6b45e450d440f85aa00b4a6e4309864a099a128c77f03461ebc3bd920104460ca43f9825105ca19d202dcf33081e181c79e82d71e5a0b74794879900b6041c79282db1e560d7c11194ed0b6a01e451180ef1e5e058478194b702ba01bc79387410e8e1d241c187a7015a1eb43aa87c105ea0844140819308720c223ccc26d0f75181e3cc840f0c0e3cb416a8f2900b6041c79285b500f2288ca71928f29623cbca5a8f028f33041c792840f0c0e3cb41698f2b06be0b5479482230b6a032451180ef005e476c8c58281032617ac2f984f725ea3cd2303c6071e5200b4084810b1c423cec797832f04ce16f4a234607a97e538ca7685b500b6041c79280791446473479994b91dd516d608394ba881f436c794805b020e3c9403c8a2301de00b40f59423242e1e643be840f086e113c22687611e663ce479a813b09fe07b41ce835f297a) (q (ReplayFast.packedGroup 6 0x1b9436e813f004a48f4435873d172a31ec313867d05ce2c4a09fd23d10ca201c37286e318ba1ab435785d1027e313c1e290c6827f118c26586c10a6a12141d683b918ea169430c86391df62e541b28c1c81d34e9c1ca40ab88c60ee429a848480df1ac49a6405b8036047c40c403581b20502009c71d03b9002e40b801f250d001e333866f089a17c2002c00529be001400380af04aa536a002c00b1e660014791800704f6110421f80eb1e7a016c79c400b800e004c005827b1e0601bc1368035045a3ca2037c007019a09ec78180051e4607bc03785c91e5101be00580aa80db02d41314035800e02d413d8f0304da098c794400b806a3ca400580791e4a01f479a807b1e56001c05b8e211e763b8479785b70dca0cb435f851926ad002e19280051e4607bc00380cd04f63c0c02b87ad239a1e2c8d380051e4607bc003827b1e06002c12a80eb01da3c9c796864f070608aa01ac0051e4607bc00380cd04f63c0c2e4826d002703b47964005800e03b47998f2d01d23ca4160827b1e0609b401a849f00de1d043f2918d00da0014129801307c501b603787411e5a03a479482c1006a127c13d8f0307da3cdc00284b500da3ce2037c27b1e063cb40748f2904da001c06694b900dd03a601a814d0157001c05a91f680db10fc3f28007019a09ec781805707ca0034075813f0f5900d6005825502a2532c7998005006a3cb4160827b1e0609b4799800b04aa05440558007019a52e43994035800e3ccc005825502a202ac19280b7016a00d4794806d0b56533c79e406d800e033413d8f0301d23c9c0f280571c163cc479d8e7705de3caa01ac00b04aa530c0a84015899e135468640079e66002c12a8007015200d4036849f01560542003c0151e5200140c882c104f63c0c13694ed0016095439983ed1e6e0574003832503263c8c0a884b502be04fc79c419382ba09ec7818191002a3ca413682c1000a53b439983ed1e6e078c11b8f26800f0054794800504f63c0c0c8826d0582095c8c687410f3a1fbc0ae94ed0e660fb479b8069000e51b41f28f27093e057c79181f11e72111c867415d802a3ca40028191058209ec781826d29da002c12a803500da127c0a883250ff500162d5800480db057421f806d1e7105760c880151e520b04a768193000901b622391930322005479482c104f63c0c13694ed240a001201ac035000b001479e4035832200547948f23058253b412a84410326127c25493df1e7100560f682dd1e7a064413d8f03006a01b479d8f2f07fa0fd47998f371e62096400a406d857a0b7479e82d91e5601b41f380c929da09ec781815d29e601eca76827b1e06015c12a87a70f561eb40f981eb06f63ce4792855f050239bc27b80130fd23cd20aec2dd29c63cf2036c27b1e0653b41f3807b00ae17ac2f98f3528823cc401d806d0e821d243f287c104221fc47978f2702ba3c8c0f794e30f5908461f386410c7a209c79940359e763ccc10891e504f63c0c10881ed05ba3cf416c8f2b032200d47938f2f02ea0052108c1ed05ba3cf422082d91e5601ec15e80c90176018c0c894ed04f63c0c2d385bd0b6e09741088f3505e23cc401d839907d60b3c70942f1a4520e8ca2042119e7a3cac03d827b1e0610142f9839d0bda0b3c5a383eb1e62002c71082111e5d0b3e2d3844129da09ec78180570016388479782111e620fac12c83e11e6e47240b291cd03de3c8a108c31d146507b6031819129da09ec781805704aa38848d68f3500fa3ccc21c839d1e7600147978f3d1dba47dc197832d06620b142d385b71e461afc0f791cd23920f841f283e707da0fac24f8f371e621bec86441919e5a064479d8f33059e001434a8f3d042211641fa8f31073209ec78183f51e6200ec1f3844107c21fbc3a581ec84233cec34a8211287a3ca2108cf3b0d2a0b3c799827b1e0648a479883eb1e663cec167869524523cc41cc80051e7a11040c8827b1e06015c1f091c905e20c1c79382d301aa0842178cf33000a3cf42208f3b0d2a0b3c0c88f2f08ba0ff41fa815d1e6e3cc479184a707320ca40f7915e85df2cd49008a1a859f3ccc79d80c9190e0b3c17d8191086e032479d91c704f63c0c06a8e0b25d23cc216ac5a307990b3e06492b31e7507b62dc81ec8323064479480051e7a16ac79941918b4e3b7a0a0c2c5239904fe0f38f26806b3cbc01a8f2d05aa0b2403d81e501aa0c94031832f1e4604fc3ad890f0ece064495c413f81da095421b813f25cd00d6164807b03ca0354192806300ae002c12a8f2f29a608b4167803500d60bbc7988055028100d6031800b006a00ec7988141a1320502167c383059d0bbe1f58f32859f002c12a87410e8e1f3c3aa8675045752a4a668f24802b110479b82c529da0fb400a8f2b00f608ac79494bf240908ae79b83ed23ca0cbc79184a703de47aa00ac2c529da0054770830884233cac0f28b34802b0fb490294f8800b0b3c0738f03002a3cb479d84490d063cbc11582f31e5209b416094ed05e2169c79980051e6e0ff437d85e904221ccc1f585a31e6108463fb8f3900b60bba002cf3b1e66169c16780e71e06005479684490d063cbc11582f31e5209b41608f2729da18ec70f94e900de00148ef87490eaa02a43e0838304210bc61678f3b08921a0c17842f3816a16ec33742cf9e761a0c22482cf2949) (ReplayFast.packedGroup 6 0x463e0b8918e961f4f9c58750eda1da103c8f24e8383d23a0a826cb8916160ba45a05019a91e0c8a801c31306713ebe07a90029d07129c7414297a40a3ebc844817120320d0c0f2823524f24134831838301b63e7c0da803d052e1e32902c32121110b3e76f8155059d3ed62c08fb51071480629892d29aeb35d46f28dbd098e367a72dcddd0a9236ca111c223058e09f2034d0e91cb601a27d8c6330b1e0a1430741ef83de07ac0f28fb0a3fb17749b851f5810647f28f5cc4318ee0f6c62e406d80da01ca8f0c5390a6a2ab28efd089277240c28ecc5352521471e0238dfaa3830db45d240698072035403442bf80f60afc8e651bf81da11727b6c07b00ee3db2245c5350772122c1f051af8a2a46bc2878496980b18a43168c04a2df211c2ba916e908f15d44234f358a8e3cd28ddc6c30c464f2a8bfd17f10c946e626a8fa881c7038c1265197889a10628c9c61d242146360a781109f6b199470644bfa6ae12fa3bcc77906e64632785cf0b02c23ed28c6c37914d9212e067884aa31710f48fa517f900e3ea2570c5310a722b828bcc6451c7d45b694685370a5e2a8218dc6bb06364cea8b3d23b1a750b3630686be85930b34164901c84d713ec13582dd24f51e763ce8520a2cb04340d044ab88ce154425547cb8a621f2a800c373194d1f3623387cd2001095e2a28256a2bf04740968032a287189c99b4def8c5237ba2bcc6d10af144ce371864ea26307849d8477380761dca897c6d3255d400629590009e7300b479c400383d6000a72bc4ef1cad273607689cc9adb1cb46b646ab8e5e1aaa207c34b081d1cce3838732870f1b8c1c342af855e44ba893c04704fd44962e994a291c303b44705115819e510a887c4e528c5441e22691baa1ef128c9d650e9834e4e7286dc06327413a662708e989c9314ec72449638c62258a86bc62f28ad432603b943ea18707ec8b250bf81c2385284cc05f2579415e0ba93d2a08718bc9fc4f3d8c52430a79dc62d23c10dfe06c837e9e73006c9994f378252498279ac52f224d3cce29f926a922b1c2448a4ef78a623932405c529101535962948ef69abb35742a48d649e63037470a476d81ba1db2160c51705813cbe02891329e5b07a4a264f2b84ce099419282bd0e6d3ca614b945080b301640f792329e4f013c792c3a107a13c8e16d860b05193c0e35791d89cab14c41dc84d51ca93bee09782549dd714c4314873a8fbb082c3ee44e38dbe138c37e4df58c6e37d275ec6db07b615d412785b08533176414c4eb38406117a757c5431c49117e22f91069cef1b749248f971ceb0b748fb4e678d9a1354297910a8537175c14d4e5988de284272bc12d078e12621acc72b06b11f6e8f787db24d938fe31286768b671b6c1ed85b29c434dbc9264e1f8d8a3962709c3bf0929384629681892685380673386ee9bdf14d49604dd18c4e48426b6c6dd2229351632285750db133161b686270e45321e1b58722968f093c81a4b458bae450a420c70908de4b3c420425d8e5e0972150c62705412abe8218f87052e415a541ca550c7e19141748d4494ab47048cb4a23944637c43268df2944718fc3228dee939b1124a7a494d8c3a18ac5e24919868650bc469c12b227915e62bc88d28aaf35b420a80cb0aae5052487c36d011614e485f82a68ab70b9c2ad48698d861b146aa485b8b0e162c14848578c5a51e2422c6230c7e39d473948398be216a416d866e84b3191412c482786be4072401c0db02f11ffe18992c28ff70dd45c747f7824e060a3f9c24f12bd1fc69b9913c8bf319342fc47ed86961fa62758ee68fc7133c88347e1898e02aa3efc40910b50f361fc83cc8fab0c4c35f47cf87fa11523e0c72f086d1efe3df8a5706c629523dfc36906ca2a0a3ddc36d06d62efa3dac36d06ce2ed23cec19b034207f428d423d847a1e741d88b448f4f014c430479d877208f23ccc0dd0131029626d88150f6a1f943c783df015202941074795887e159c25183df28e2136a3bfc7e70e860f7c052806a8ee70fbc9b691fb0b711d9e07981168eb7014402681da8e9301f448c422b84f208aa399c63310051ad6189812125dd08e639582388d5718dc857419d8202067233ac47d08f64332329d3f525ee1afa327c4e9097d181e9538c2c8bdb18b43148bea8b9315b491c85028b7b17c42268a368b774b842cd45b589aa3bb22b4c6371299158e016801b0491156e3138645237e47ba21bc7070d69107637782eb24e5103e27986e10e05101e377927104e10f8e32e886887c30ee42cc43878b121702197c5390c4a1c8a196c31322610c26820835f1ff50bd6189857f25850bce1b5836315150bc629b8aae85df02142258eae85b31c6c1c742cf8dca0ce2160c1fd26c50a0635786bd067109ee9f1860e84bb0bec1c742598c4615d442b42578a56187c2068e3f200109562728e8c84a70db43169296846f0db4316808b0a724a62115c61b263508461e284990d723aa20f6c63b24f5057631985a880df01bc1ba837902b9064e2ea895483230de465c415d8d624d3464c413f875a166a037c6e500de31d491e8865100e1b8c62e813f189e050626580aa827f1abc09f83ad218d04fe372806f18ea48f443288370c52166a037c6dd0d5604fc01281410c7205746fa806f0e61057609f86e518861b8c91e8865100e31748a08c4e8283)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144c121834d016a0bdc16d8641071a0b6415d82dd043638522c4c6bb0d621adc35e85c726ba523a185c25d0bd10c260d084ef223a1ac438586bb0d6e1af4097834d227a02ec00c818d061a091485685e90b8d068688e86bb0d621adc35e812f069a44f488f8499092e1c7c38e82570342020c05d822900320c2c0c6830d02fe18442e3425780be455a0d0c12f223a1af424c8055092e0d3488f83171d6e06840d886b10e16144c2c480330786095c18446fd80aa37ea320c2d7031517de2d485f105b6512a184c71d0bd20e3c755830886170e5479882ba84af015412e82488363447435e812f0dfa126c29d85250e3a1c7c24c84e5098a5164a1485f7069a44f40d886b10e160c5c35d86b70a26095c12382450b4a026c49e830b0c822a2c5d4836d0db718b49f946418d82190460c8a89174e1bc442b88648c831b343768865103a1aec35e90ab080a0eaa185ca97199e336c5da85450116115434a839521e23e0a12bd11d0d7a04bc37e849b0a76149424c84e5098a50a42fb86b10e160c2c1a6913d08aa19046768c271966333c66d86c30c520ecc36d846704ae166c8b78cf7106a33cc40d90d7080a42aa320ca550c82334ca2f8cc88c832c3460c86cf0c812c3636686408b770ecc2dd4a55994e517c65446fd869a04bc89e81b1223a1ac418b86b70d7a144c02a86fd127a0efc401c25d08a91bf60978055069a44f40d8911d0d620c5c35b86bd0a26200c37e893d8066465449e46fd80aa0eb488e86b10e160f0c37e8bad19da2a3c3608926927b00cc84c8061127a13bc0bf48038a26015495846fd825e0d3489e853f2242206410d81dd111a200a330cb8b06da29aa2fbc5130bee0eb4097834d223a0c5c19f913d0362015401983c319ba18a4358870b19ca166c3ae886b247917de1a6911d0d7a04bc19f913d03623074358870b19ca162465586cf093213142fb824519ba19061d986290b7517de1a6833f025e447435e913d183a1ac43858ce50362162465585f705ba1264a2c8a8d098a14943678bab0c5a0db477645f7848e090c02a804d19ba2eaca2c83b3151a022c7be45899cae50bc1df923a8a270c5488e44078bba0f1427686fd0e361c7471143878c8219da18fc53f09390b3e35686af09da3992108c4ef04210a5e1bc8b9483df2f3c5f084cb17a506767398e630bed000e0d4800280e7353c84040719aa60dd46ad406d845a011c038806d00e602d476e8f0b008e01c4116924900d901c6200807082c301dc03e8f5082a301e48d841098a26112c9ab40e5810242f491c819c80e305440938883229a04240a88167161a05ac038822d23424f8c8f28265057a04e408d80c5024e066c0728ee121920584893896303de02ec02f804700660e5c18f8e85071a0f9c14b82cf20ea11041c38a5521be03447bd4387870e036422084a71f5e3caa167d009202a405c2538a5482c30a4c84482cf201240547f18f5d202e034c2208160859f2a0c1c1905481cb0544116914d00e247940b5810902723a7c0938ee12342011c763407182a208b4023805f024e039413f84070c6e01c405c80c523ee16243458661161d01c602380e504fe101c31b8151024e01c4167845121b64b9c587c88305750b3e0a8804701ca09fc0b58407063e02eca4682cf23ed101e08481391e16101a541cffb20da40447c281e9150510768078f8303523fe2203c04702a208b40b58b0d02ce042409c806500be098c05d923321da49e41c6840681cb0544116914d02d62c340b381090272011c032805f128e4b6c122871b01ca0e5420e8263017648cc96d90ed080f092c2034b0d82da0542541c03f03521e3252aca8314aa4bcc1728d2682a305447db45bf85ca0bac60845018d861b146c9441d821204e478542dda162126a0a8c151045a453420081090272011c02f817706860d341a8826322a202ec06482dd246648ec2b093b32139101e36a850127b610742038b0e883b0dcc1ba841d16191406112837306ea30921c3d061094e417a1afc3991fa105c6406909682a310040a84161894e3afa0a8c22d1f810426116804700be10040b8815502c2493419181090626098c114942f018a0b741c3815082e31004116850102e246848f28ee104ca4f8c0628fbf02ce05ac903835b1f920e347de8fb30b7e0d7c64e864519413efe0b88fb792ba47922dfcfb707063efa0b8c4010b7e3f2c0b8816720313f2e116914d08023c2c93c8263057a08d42df85a707ce3edc0f28fbf1fb603647e58fcf1f7a0e6403d8fd180ba11048e545bf85ba16fc80191f68a030ffc2804fc186462574994948e8a0310048a6822d008e017c28090d920b609fc7e0942b23c93f0691992830d165232280c22d1fa23c2c93c826305ba1402785c6e5200514068a68fd125b61004a47918f008e09fc4aa8637045a1404228806500be52342c4923b046a098c15d80c5110615849178fc11e153f5624187949e174ecc7854fd1a29a10041168047234247947708343240e3a7c763c88320b63b1c13f4fc19fae3f447ea8fc11fb2128c2b383831a3d3f5e3938fd6a49b4794924c15512b90ef624180410779400e1a19002a4731c2491c523ba16250a291cc6bf245311f49145233a26611dc928522988f600ca1d3c4d516a904861d38120a42f132c26a8b5a8b131b9411685c10b122462902c34d0719) (ReplayFast.packedGroup 6 0xd34030805f02fe465427788c480430c241a680b1002e231c19f8063002e018426a852f0046008434291f104063aba011c02301850ca62318e1e83b70c241a68641067e005c030805f118e2324a4e86cd0dda219443688070f26278408981790363080c2b840c38d9e22d2011c3090682008a05fd071205a16ac8414063802e2362011c33b130100869f28017802e26cc01080170612018402f833f0046127c99084f50fc626a4432852f08c6201c2438113069a05fa011c0171356008400b8309232a008c19f855506120d34378886b0ed6219440386cf135214bc05f848708c21a8c03185432215018e8ca806300c2130c37189af049e1b64393902e817f26a40899137040626b42a18993064502c6272848e8043005c18491950042008e872891080430c241bc81b0802f0c24872896d002e13a42628309069a1b5419f8021128624144a486f110ca201c4f081130a9202c2010c0bf00420c241a686410336005c274833f018615840ed85490045076e1bc89168047005c058816900461c74184834d072a005c27484c50daa190419f83e700be3c7492d841d095902c600b896d098a0c241a680230a4a0cfc030805f1d6605e200bc309069a1b540ed89a30e1625b4184834d0daa076c4d1870b00c247c4011833f09aa0c241a686411132030c05f80b100c6005c494855f0dc614341a480951ec640ac04584250bed076e18490e506120d3412b811300be01840c082030daa008c292833f03b6273c19489e713c2201c415857086530c241a686d503b6273c49882570226017c03081810406008c292833f23e2150c2b6882b100e121c23091331462093c4c841db86120d3412b811300be01840c082030daa008c292833f03b647c42a1856d105a219c3788e4f1225076e0ed820300c60184838902d1f86389419484a9122d008e49b86d500450ad61b6904481831cbc44d40238612008c397936a80470c241a68615016213e4061806300be005c011872101824f242d082490aa6116a060c0c101620e2c15a81690d1a0c1230ac309069a242a256c309070222b444c889d0d9a1bcc231861510ca218c403880f13c212b401c8a00921725d4485899700c6017c4e383fd2791271e05f83090e5e0304058802124b60c14149819b07fa0c241c080611f8e0fcc541490b861213e406080b1002e008c485872093830ff4818490b872a0ad4485830487170c2427c80c10162005c6a4838b056a0c1444d8dfa93474c848cf499f869a05e24cbc30900c2017ca27499380c24192385c30900c601841a38f030e152646031902c92db25b44984981861213e4031806106823c0ca0d496d86f225b24bac309069a190249ec6330c1d24de1a683089217226c12446418612018402f821b0c811a3631a868d272923b6175947691d314ec75348bf8c661c8235bc61f20890c2635b83430611117e267845e911f1b3c82248798a72484242ec0a100d51fce8ba8f2c8f9b18a472a471f8c5251aa385c06109d23b9236ac4ef025e095a35bd00706130c241ba921c8d0b018402f84e90301190609381788c2b076c4d645f7938e23b495582451381172609a8e7d28b1169629b93928a27232444788c70a6e5252185c6dd0e010c264ba8309132e17244d186cb0a2616942f0899f117e030405883070616018c12288e90c4e0b9c82790210b5638022e4c5a50a2622fc1848997133e40e42ee890b0fe6264a2d2c51306160304058806300be22fc18393c886130c2c7d083088a2722fc289899700c625d42ea85c50616017c34593c88a2725d42d285db1326144c2e3c6cb1411169618585a500c6477a2d2c51300c20c2c0318335121618ec36589750b4a176c45f8993049e16b69528575265d1696030830b00c60cd44858895117d144e4ba89a30e560c2c2ef89810dfd12ae30e937c891f04bc8ad430b86860c264858379126d076e36686cf122d07561b2836714d1062e0ed8309223a0c5c35e8513025e0d340c5849b00aa00cc2098dfa8317062c0ed81a109ca1314097911d0d7a06c4358870b0d761adc1a6913d0a261c7c292853f0a76123c2d28249003e15640ea929b0daa0c2c776899121090c2e1b2836706f2294a0eac5f70832113406482890c1d062e0ed81a109ca13bc262812f223a1af40d886b10e160c5c35d834d227a144c0c586150956075420293bf09361c7c38e85250a760e44101821d110a172c30786d506f20c2c8f585ad0a8e1724712846718cd16b636a8c7318b6152471244ab8a2604bc1a6913d223a1af4358870b034213bc0c5861506120c5c35d84ab0bd2179434285ca8957168c1d590cc8317062c1c7849b0e5e168c2f4430b8daa0c2c4c88c6718e61f34646430b8de621b43c9830b18b61f2c634430b90da1e4c431880f1d7212ac62e41db869a4474358870b034213bc122830b03b6255422a41db825e0d3489e911d0d621c2c0d084ef06120914185858923ca171c0ed80b3016e08749c1885c83b7171c097834d227a4474358870b034213bc184824506160c5c289824300661394262824d0c7616248f286bd0d761ac412e885d0cce031c227844d0c6621e472483ab0be2062c9e4838d1c3a0eb415781db0406190437985ad10ca1c348bd92d08c832e245c18b7f169218942ba94048b5b1bcc43687930ae22d6c5ba8b710b5a2dca2e3c12f0612)) (q (ReplayFast.packedGroup 6 0x35ae316861f180d037606e82ba87970f2c1e180329abf14fc09a8413092e11cc2564d5d8a423ada5e6c62d0c3e2f32074c6eb01d1095641682549ab314ac5694d5386da2f02650cca106c60da45d94ca1978e0d946504c25973a0d946124d5194a20db45844a7f973a0db453f4c7b9a7a31ec1b78ce2995b0db41b58af8994f0d9c1b28a408b3f0d8c1b48bac85f31cbc1c78391042e0be2246c59f0919327607f8e9e9923013402881dc843308640ee4c89891e1252625c62d178d312629885351b09311629a85311b11310e01787fe874f0e9c5ba4c418482091c61ec48f2851305605a8c889357485c4d54be184c219b25e7cec52226116a5d0c7070b024f125a5c62d177109ee770827a96930f14987465b8cb628da0b7c16f02d6100a587c34702920cd2586ccb5099e32e200ac0151a3e132c6884acb97f213545ec4ab795962af2559c20b27b9123624686be95634a4c15d4aad831613d2542c4ad0b0617da541c2410ffd16162c2882c94b302dc063821e94ab0d0c0bf4a3386d20dac5304a3197820d9464d4a1797860d9464e499f9a72133c69147bf8f7e267c1b3836d17412806018801f049127e66d28dbe93cf46d4225852093c70e44a1d89df82a60cd2022c17d0302011493349d9a5f2359a4eac313068250ec19b49cf86264992290c46f0a761e740808520938f02cc9ad49b586d62a224d9c48f0d1926be2288453019526b69c38d8293572d2c2678b4e93530da45d549a3a6e60c8a100c9930401267e1b587be932f017c0ee4993a8b6125a4c8c6c90a4e151c885498186e62cb24bac341284125b62a48e66921f18b44874949822625724a1c25f1ac524de45686b4926313e44ae492986d6514a434c4770fc5171631f8e3e84af250c074c919031603a41bc8257194903a648c80e9188a062c5378c3d0a6e24c420ec629242103a648c818b01d2246420e84c50436049c1a6892b238e060a20ec41d06f232b465283951955107648c80e9188a305461e941318861bcc2978865083a2e3c10d8392883b0d9491f42f1882e16a20d7cd5d0a8e15446af41a1846a1712074c0e903162462074c94301d210744a48869035e1bcc43281a10bd23564556862323c24f2a0d0cd5515660684a2941af995a32946588a850c4614dc9f940e981d214f40d784c51232086c093834d03ba27940c141af835e24a417885e98d920d22178c379187906be6568ca5264a3054367834881d3250c0d780e905e224dc1bc80e9035e354c2f44937995a32c431192108bd30bc449b86cf06f232b4a3a8cb0835f03a40d7932506ce2ab455b8ab0835f03a449886cf035e0d9c5568349156506be07489310d9e1bb44328807123232945428ca91f52044c0d7834d064645942f48ffa926330541b38a6e81d3250c20e891912620d340744931926e1b3c49886ec926f21a46248c45126e498a074c4c50436049c0c1817d09fa430c074441d883a250e62583791965107691e8865128610744a4cd5306f24c9220ec41d06f237bc6524943995a24a61bc8c4485e30bc44948aac926f30f42948c409263219c432886903421cec29a91a91aa1107661e841d189124a629b852d1aa1198e331866501952466a048c2928120de464848238d86208a48bc5332089244e1a189049223123c24b490b825e3a5a482c12f227923ee24d88df88e611c412188d9847e00ca212d497084a3242467c0b521c1232600e828883db07b464883691745231e181905485bb1ae42e540df81be026200bc01705b9231600b91f481cb005c07248b5802e48e2456c017245105c600b8170913b005c919418b802e062a44cc0171e5d20b600b915e8637005c18d4557802e155a3ffc01712311f7e00b87de85eb005c17a4675802e19d2177c01705dd1fd600b91a48fc7005c9c04653802e194a35ac0170d690f8e00b83e28e17005c8d646f1802e28ca36ac017277d03ee00b80fa8d1b005ca064685802e392a320c0172355185600b942e8433005c10c43d7802e0f5a20fc017083d17de00b87fe8b33005c9fa4555802e4faa100c0170401154e00b8f328a27005c467450d802e4c0a17cc01705f113e600b87f4895b005c86640cb802e032a019c0170065123e00b90b08917296454c836d176d11fe30f88fa884b0d8c1b38a988283050467e441d8e220ee41a4869f0d4227e48f144099dde1a8477643958a6a0ee43e6869f0d420e2e4fc8598869337bc729433f8b0e440a178c52905e10cee89d935f26890676206819c861300b423f4257995a32cc60a8cab0d9e1f320f6c36506c62eda0edc3652089068631286291ad504c600b922927c200ca061c6bf0163005c20440ab87c24974055406384ee07b2030c12f1d6d017e00b813127ed008e12f938e80431bb472f8e3e802f0c2400b834f002e008427983092232005c46f89d5067d008600b88df067e0c2487780230a920082011ca17002d008618480171ada44644ef81a1136a095c089802113b215d424540218612005c39684c522720cfc46f85431cfe24dc38090ef0dba06842a489b513be406c2ef85dd1f12278c4af89d8802f005c184806100be018c010833f11921b3426786ed10ca201c011821b133e044c09489e1118d008e031833f0042005c46484cf0d9a1bb443288070046044c09785128047018c19f8021002e232426781db0612) (q (ReplayFast.packedGroup 6 0x4bc2a590a5084a12aa2a5d2e311d20eb47408f968957187c7d744258dda21b43c981cf0f9634da0e7c6ed10ca20dc9c88424825b073c010812d22da1b3c122861f095504b60e780210d9e2814122812d25c6425c255c7bf2089073e01086cf0d821bbc43284ab29061b3c0b780150dde21940e786cf02de45b425586ef10ca201c1dd8d371efa06dc2a4845e89571bbc43284ab154505be3778865103a20dc50290dd11fd04b62ed84ef078a08449a489bd025a05bc08e91e521021a14818899f049e230a23fc379192905061e7880702821a821ddc6cf1d21073e4bb8d208043008400a83bb039e344468f86cf0dda219440391411a01073e01081cf0a961b3c2da43878e1e1bb4436879310d61cf40d28c7b070e19dc33e90bd0d26190c06c82e711ce23ac86f41cf8d9e008400a86ed10d61cf443687931a060eec23f87110e1e219440387b9039e044c2b88cfd27ba202c1d882031a3a10d429e93848ae31bb4436879310d61cf44328807034a1bac012914112e5073e4f081cf1cb911fe388870f034a1bac686897d12f633ec01285711a310eee68180210776344468f847f048a1e367328bbe87771b3c01083bb0b6a152e5168d0c8777340c3678021002a049c6f782451dea091438790bd0e221bb443288072076399c1d683bb0a86152c2a28f39137e1e3279ccc9706ca2ef23c6c2470dda21b43c988650f72069479c86750d0a4e94754840518f64f7477b8f3b0f1937be1228ba49a0700846f790e08d43344c69091411a050506403883721ca1a840a050e5a72233ea870c6cf002a34441a48d369deb32541b28bba8b6b187c2da4def804200548708d1312da34824bbcdef1a1900863678021214a25dc77a402180424394094853f08261b3c30f8eed25d624ec73150e58d9e1bb4432883721ca437469b50e5804243845168d209ca7394c4bbd30f075a396441b881d1ce64392010c0211abe1b3c0948021063e0eb4a4089771a6d43965a488ff9a6e348447f8d2c804313bc36786eb12ee43940128d3d0c7e0082872d0e11a6d25de4bb86cf0dda21b43c990e10f9634824bbc6cf0dda21b43c988650f721c4438789768ae30e1c8a386770cfa15c42a590e492ef14fc09493dd040607740438435075a390a4b9c97312ee34249ee8e3f279e19f40f3943521cb190c8c150e18d9e40f2507c36f16551bf62e486fc9157283c71588aaa1bf14bc349910b03ce4602866c5d104823b9285ecb3916662be458d83650b6931ee68c8ca118f517262e490a30786107a2bcc24f0af142c62ed80248dfb04d437e85c8a15714c46c3509d9f92411284bc6210c362f1a63dcbc718f618842da422b9772346468a822b192541b62cf9044a0c318b429a84098762102282fc531111d40e61b5836914b529ae1b5836314d5406e1b5836914a540663109478a02f18b45d8439589aa0e52794c0cf1e51405630d93c29c87428c72150098ba24cb2724c5d11c91357e8518d5e8047162c01142cf8bba0b3a79cc02f1e71058603c81608a031b0428045bd8b7a183a803c6c30e453fe602b91988e9301743a442538a72094a2dac52f0b693f8e2e78e768aaf11d42ab4fdb81b245ca7ecc623281d3cf629a8f3c957314c462e4ab7956e13542678ab89faf3f5c1b391c09faf2a1c1b28a5a94cb29941b6836515253f2e1b38a5294cb2ec41b38a64936b474c4da8fca8d431c44a2e86a125952e965d28bb906ca324a5d2c36906c62e927e7ca6d06da2e327e5d1d319293f267e18bc506ca327a7e1c36906c62ec27e0cbb906da2a6a7dfcfbf178a0db45534fbf86d20dac5324fbd86ea305a7dbcdc31ce6279e29892e48a43148420d80c706b6279a7d9cc350c56391a7d7ceed111e30fa09fc13f0b913ea6725837525a93e867d085370a5229d27d0cc4d0a5a29c27cbcaa30a6634da799cf331bb53e262988c74994f18fc4964adf8a722b7a522cca7148a0db457b4f83982a19b272ec7111cb92f5656e836d17e929865308a8f06da2eb2530c36506ce298255fcbd506da2afa7a8cf51151e0dac64d4f7d9a4252546894a959ef62a541b28a669ef70d9c1b68bb29ebb2b741b58d369ea30d8c1b38aa29d7314fc75c4f338a662b9a5a7c5350a622d3a708c4670aa238426acc5391ab13cbe23a8f2e9e6314e42958a4a9aa714d46a94ac58a6a2b12797c4e924bd3cae36686cf18bd3b962bf932b1c913b1e0c180ff03012b1629c8ac48cdb11243364da18a7e04d447d83c71b41384e2708e969b4308fc6b9c48f09de125c2778e13105927e66d089f8946313542678d72942f285c1b48363175d167e2cf8a30862f0c5c7764e858a6a3a1218bc6a10d9e1b2c18b9236935b4a8c4d64317a59231fa18ac6bb062a0c5c75fc5131d513ae609a929c9d6714c49c54eafa882100a753cae506da2ffa742c539157d354e29c8ac0946728cc6a98aa295232a445318367175d2a461b68365152132b66568a4706d2290273fce7f14c60da45524e7f86d60db45e14c5398ee13546294e7d86b60c8a732c3651931398e79c84ac9cbf14c429a8c4e9cab31e42978c548297052c8994e4f80be16641914c1398260da41b18b8a9827304c1b28b8c9c9714e47254a05825e28124a6c94d25763502725c53114ed2b7e2988ade9c931b8c7cb4e258a7229e2711c589028e1f8a6d2c20b24d9) (ReplayFast.packedGroup 6 0x2b46943852295970db41b48aaa84671b0c1194ab98c5e410c2d4479d805e14ec20b879c955b26dc4e98a15098e27aa182ceab06092a9e144800693bf277c1c648698b1a087487d866e852b0a5480f4803882a38123dac3b91b3d05fe31286290c5a300a071c0e3069a200c0bf4391847e090c727417f872205fc1a68aa687230e44a18817f869a089c0bf41d583aa1ed454b468f8b4617921c8d317237d05fe0bf8454870f1b8c17fc7f50b9505fe1c882ff069a05fc9ac868f08ae4fa4222818b0a820e1ca44468f8d1e11523fbc36d01164f3216fc7070b0e0b7c4348032823303c408c44fd83f2484a0bfc34d0fee05fc27e8aa784360e323fbc17f12462ab40bf834d04361fda549c21b244d05fe0c5817e834319640d083a2867f196419f438f9dbe0e3a4dfc599137d0c2e396830a8bdf15642f743eb9e2a0faa53ed1b7043927b6362890e800f001c30745ef835e41fa16dc2db05110c1610e84c1000e163487d421d8c1e17bc04280b0842f0d3c81190ee82ff11540bf834d0e5e27b20bfc455060a085c1a6872f06461ac4334817e842f0d341828a7d043a05a410b8dfd00e50e461a68f0082ff44f41c884f5042e05fa53ed42d08a929ae921833487a7168c1e94a5b869a0972182c455069a1cbc1c7869508a90b6606480b7060a0b620bfd11102fd0f4e9bf83d2945f0d9c7084a2da4f20e3a50bcfd70e45038e27e80e32409283e154932693e71b9419b49ed81c63f822f9d0a1209617cc84d49bf905a0c8a1f5c3eb20d126a6075845a933f501c67b497b92f635846ab84c71acd25ee4bd9221099236a24bdd20d1b0d0fae78d83eb20e125de23183551c3d25ce173890e8b2b1b14392875d076a16543518eee92c34ab4377452b8a6214ac29c8ad091ff14e452d452d953614b468741cf9276229429689f282df1c3495092c7080a4f5a0a0c3b91a210086010814102de29f429c88ff004205040e748ff804205046408c3702de29f41b58539083915c631690b482df00840a0816f2242315463c8395190239540e7c245039e2e6c209c62d242105be0a0802118c615c463c41418042050447f85251cbe392c0b784ab0252104a47fc6a1028200840e7c2451825050601081411cbe392c890812915721b340b78eb711d213141d694811f1105be29892fe8283187c9088141004205bc0e748e7a0363f3a0e7c1cf06d629dc53c839514e1073e6188c33072a30aa0b7c141004204bc0b784e51d2e29ac1d68c330d923a020b7c02114d64c640b781ce82830504350c61f242105060108c1300421a841b18141182e30741ca8c1e8f1b4afc6284141824e428c29f88fb075a448401086c90dde0504740886d187e317c63a87930f951a866198c31072a30ac8908c2d2632133c7299481076630a2010c0210f1a2b7c350478d80421e3409386a10a4a37e44a68dc30827104c73146a18d4200847e488e7111e0dbc80b48e78d4200847e486cf178a230e31690448f1b1b3c46186ef10de1ea435080210f1a239c5738c011bb6082c9368b7a91cf23fc473836f152614cc67048ff8c560dbc5d848e79f7e1b3c473478d918600843c686a10042230c7e186cf253623fc822894d8a6a42aa47fd29b1f861b3c37788650f6220dc09f888f1b8611bc79b8087141e0de44398bb091871a844a680210d42230a473c6ef10ce401a461c6cf1a7614c484e480b810601fc7d546a186ea09143508021154e14e46a08629154e1b3c360880b0ddd224641b88070b2a1a8c244480b90ca4f2c64f478d86de33a2350c3750d411ade3128e3f27ba4f3c33e9435058a079c8c1434989960d22350c6cf00421a848908d171a7613541a482451a811a860108d25004234ec2b8c5310a53133c2a4910887772794787412d8a6e04b21c3cdff1cf90a762e88ee483db21ac39e9322804300840f683bb053a1efc1c38acb252a223a1c3c38709b22fe444785251df50e1e0978efb0a4a223c94d8e9917990a761dd81ed0042448432185290ae20a741c34529877607b401091210c861b3c2944643974a13542dac78d06c626a21ddc3750b6a0eec96a86cf0d6d16d61dd81ed00421b3c321836b0dde219441b85b50d422af451782451eb91a8626a89c88c871b3c2da86ef10ca20dc3218a2f048a52b2321c6cf139216d6262812f1d2e0eb41228e811ea10eee1ba81ed0042448412283bb295915c630f905e8a531bbc2b888650c3e16d21c3c36f197107b61ba81ec853b187c29a888e83db1b3c321861f03da4b543df8eec83db187c01086cf22421bb443281ed1dda16d42988d1083db1b3c32180212242187c29490bd0dda21ac3b588650f721bac3888ba50d4232849b48a17219a07b41c383b1177e10d414e898c8d43009427490cd0bb6285c12791e5206d190e12285288b6b1b0429a873a8ae3344430f85312089152e2cf8eec8a531b3c81e8c34895724ec4f6402186ea00820a0d0a30dde219441b8a05261e28441d683bf00aa11cc7408fb7006608fc0a04425994a134465a4141a53641b2096c529153d008609680210d9e050496a861f1f5e09143df41418d9e04b485284250dda219441b814119fa34844b08d0c82830084212916d0d9e04b485281411f5e459c2a4910a82831b3c85286ed02822192212c6cf025a00840e7c425214a347c67e8d21153a18740e78890884b)))) (q (q (ReplayFast.packedGroup 6 0x1b9c2aa814f0065037606e8ab08b0b18946254183a3ae1e640c142118c6a176c4de82111f321612778c6270c8a3bc281cc5dd081d401e3138ef19de24d2a6ccd1d921f208cc2ba8d989447199c51190629f530974a1d4f398c66105c41c81308307012c0c14ed58a723b52775c6c31dd5170e37283a30bea170a792c6e10e561c040ac90029d9344e473ec4f301c538a67148ec88fe31fc41964e798c46391272cc72b0bbe1bfa38fc6c30a6a1c7a6fec6230b2924de3228ee2913b14c429a8bd284bf0534899889d04be3c0a47cc709126d1a7e34f88f88be715642f945bd8c664c3c72c8a11078e1ae42de848e917f1c1c45f4133812204ca6fdc7070c6604847064d658e0e048486b4cefa4120cda65bc6371bfa10dc3408fb10b523c9400b4839907216a2518ca311cf906460c88c4e856732dc15981aa826314f44b581308567049c10d8a9300260acc9024cb78b2606ac648c127069a086c5498dfb0e3a324261eccef06ca301a35bc86d0f2621ac39e88650f7238d435b4b2d8d92263256fc62b046529c60c48d64942f401c93b48d5a8c2283446a43ab86f22cb20d5c593035506ce07186590baa0e8c397862f1d561a620d5c1ab0756285c0108243047e18a4364923d233a21942b988370b360eb41d980e914e206cc61e4a7193ae30f250bc1ab0c523ea4282c7bf1a6d0eae0d58629252a40f20d5c18b0c5248f443288370b360ee4364919d0aee06ac561921f197d06ae3149295242248f443288370b360ee41d6886d0f26207456f86c9233a1a8c2b98a17048608fc9558a71207252441a6861507563ce490f8cb9196e151c73c81ab0a093ce61bc8a86942f18a491e8865106e166c1dc818b247a219c3609295142d2b7e52d8ade832719640c94adf9e7218a4364919d0aee2b7c53292108cbf197c9444f398f821494071862924224aac79c8a90a07b34dc36486ef10ca20dc2cd83b9139140e65608367197929c6314923d10ca20dc2cd83b914e1408e20282770be1407e8bf86f2a0370ee424450178a7234da803c23528d129c63888a71182d2fd60c58b54959718b45fa48ff8a6a23fa505c53d14151e76237879c863718c418d44078baa2b2a167c2cf080d039635e80e49c831a0c7204fb58c4a4c4a265c623281508666fc82188263132c098415183d2054218dc0c91f690c6618c831a9fc3133c9e74fcf8a6a0ec42154fcb86f2320a7e1ca7906f22a3a69bcd3720893f06173867c9f7f0ee42cd4d5d89b24f3a5e2cb9706f22eb2265c081010a147a212c42509964ef2503c709127611bc34644098a6a135c20442dd940e0b720a7c14f067110ae71f842b141b18ec88649d9941a276232dc62d0c3e2f12290c5810c6217c432d927a8427357475b87fd07421482099c53f003604cc1094fbda02a2a4212dc14d02f9001e12d80069f5f44042e24fab8a623b52748c6251d2133466689191197139c6435873d10ca1ee47384fa38c0e24641ed8c20886714e42194f978c5a2bea738d0a71c7e10147384f898cc60bc2738c63b1ce1169637585a49efb51ec00c80209d0b062c7424f3b8c523cea7aec61f202d21e63df8e470ef218b443c433f8c5e0cfa79dc62d16053ce62ea81a09e6f49ec7388289019228da61fc62d0c4a2eca061c707018521060599354863b0c744204b3d8ac6206640c8213009a30fa2dec2850b7916fe2df904c860f2be43108b3c836702bc05d83070365088e8ee82229ddf161c2e545bf8b7e35342df8eee9e37046c09580329e2b189c700c2e70545354e3138e0090331d6c40c405b8a7a065c02d439f873e3f422e4c6251aa5123678a8b3a863b17246af8e43063a123278acb39072a2cca629cc5327e53c06314862516f9314e62990449deb18a46f346618cc20d947e54eef85ce2f223e6cc9319321f3464d4ee5849e335275fc2e524b13a463168b9c8b1317442c44e639cc631626c9d2851b2529c66288a712376315a731ce6318cd1c7e1dc871e937f090c11f89be9cfb4a046c34e6784823972732c6250c5a2c22731c4c718f926ae4d58b7716c6131c5ab4e5d8d0a3afa72ac02127b5394e1ed8b4694fb158c53e4e0185ce3802434c403088a21a2727c62d0c4a3042680c2131a024cf2725caf10a66378a6b7cd6f15560d9c6514e1f9b3a14dc5784e11a6ee1c8a702c53915dd37fe1d580329bfb1ae42c683d1093537be5ee808b158d36a61b38e8e9adf0dac1b18a969ac3040c0194d538c5237721e1c3c3105922b61f1860e875722b41d547df8066105c3ef42f1843a020c05882f100653156091813700660e9462a4d3ba7da257a69bc69f046520e622788389a07140c85484651add2c3658684cb09aa331a629c6cb0d9e314a680c04f187d32d664c852f1925327e314871299135284a554acb8cb2161c941452d959614b45e44c7b8d8651aa296cacb0a5930de6a98645158916963bc8c010c0e16949ed4c29986e30a263cc1990a3918062c7860098ab04dc644460181621804041821c9417282c456851c987f084c04b80b3229130de1b28369194530a65da83631791300e922924694d31c247d1486981ce116a300c6670162182430080bb10d1181e3038379254e3252296c36b14d10eae20b83aa825b04b42964c01a76e0dcc7de48f58c5a23d25e6d48b1205125e27884970e3a1c025bdd0391f81) (q (ReplayFast.packedGroup 6 0x1dc07590051fb6110481440af81da40840738f0f00ae03847b1803700ee03ac8029029088202bc81683ed0b723f6c3a040afa05211040769021058a039c787805701c23d8c01b807701d6401406683f3015e078c947915d1ff201549e385a307a228041498e0f1f4a124416a41e381d640140f389c7205d02be0759005015e079c0f1902f096a3ee2057d029088203b481082c50c76039c78780e11ec600dc03b80cd1ff20fcc0738f0f01da408405793c70b4601541e8802f070e13ac2f246ff8d86188c39a416f8e56247207cc6ff0e6631140b78b4f05ce03e4375870d0f923b4c435473381f21bac6bc87090a4a1cbc0608eb30f92219441b843721ba253207cc0f912464a5223dc70d26450a6e1a7829b01c505be37f889d0a4a35e438492950f4a1cb48238eb3290a3114399894d0e1a26741a780e30722329c14d847b22d631249b7816e8f4b03e43d28d79252a1494386899d048a50e49ea8eb3047e047c95588f918911e9615982451d651bfe3d286fe8f9348f407c47a5a40e4a523c8c6e127451bfe72f837906ea32d2354c6e1068a1bfc354913a8daf132436b475b83ca07ac7ef46fd8c4a3912374c53f026a23ea36ac5db0a42258a025ccf300960dcc6a346bb8c4e3f020e0c5472482283496f404b99e6012c1bc8c8a8097481c6798aef06ce012c1228de90c52062c6cc404ba7aa044c5c183411c0a33cc57783671816012c0458e3312e637c4397808b0c5a1c4c487878905c244fc0e046afa4124f541a08a0f13bd1a1e14483a28d03035441846638f22198a33fc0e31231137e25184de8ceb1524453912e89bf0fa487b87eb0eae137a334c6b90d7604422d6c6cb0b59194e41c851a8c87027c06491ec8b97519c93d449789d62cc20ccc12f0332125a25bc627269512ce0ac941e87c70d442758ee70e2a4d1418987f124fe13e21ebc3511209096e275825a8787038c684837319610ea60718d0506e632ba100d00104010cc636e85d30cd109ae395869884ab0d142c387070dca44f47d88dfb00a23582100c0e319f9066635e912882872fc41728b6c821b187c95041099a160dcc65941078c6a0ea44b183a1010a2a0c04284450c6a0ea42c08963146e0e8402a81070cea194a083c10d08a618d41d4858112c6111451b81090d5e080412091770d5e0fcc2228a37010a1b54083851d0e3a52644d781430976423437483211025041e0cc8107135e12eca4c872b0dd1080693c822d04d61b5445483a30e3a31e486d410d8c6a0ea44b18445146e04242c08707125e21fc400845708de46d4073810d040208b436a8101020e47dc1988178840318d41d4844512c628dc2c0892f0e0e14ec100864324f5080610086350752258c04283a1045e1ffa100c6350752258c22287070b0228dc497846f021246d408691770a76095437484f10482080212ac2410c6a0ea42c08963088a28dc49783a10a76021412a410d8d7e08c408686d487534a1ca2083a88213258c02a8445010a0e842c085cb27be04241e184b30ca50f0e2228963146e18d42c083d7125e3adc4b186350b020f5c49787071c72190c4b180850b0218d4307822f07850f5e2e5844512c628dc28b805507420eb42c087070212150c042863507e626f422989af27be0f8c4569499050e23943d283d70e5e1b547d9867f096e4eaa33fd29527b242340898c0119124ecc84545cb92c638e438385cb0c871a1c44d45cb818a160431a860f048a3a922a9c05d00fa10e48e6433f867e481c24a431f8a7e3adc9c4831f08e6340224dc6810cfd12561598020867f12546b2833f0b0e1b9438387d4867f1b942c389d70cb211bc19f85870e0e3ec409989b2892b06842c9858721ae19641d182350baa12544eb853f026a10dc2a981751dde004c3578f270935154e09a853f0dfa090c65b44958a7e172c3578993092a210c2a943179e323c7427f8f088513418c13b906d236e3ecc2ea85df28660a2429e92cf0eb61f040c29207186a4f6c36488190c862ae418b87c906c12ae636486a5233920669ed88190d4a18a494548198de6219418b87c718260d82144d43320da418c7d985df236e014400f801b045e0a2440c80c90a4a106455c85730d764d349038c3520ae30146148232a0af1b248ce4fb3a0da46dc0268051008e3aac2fa865d0e5e004c7d9817520ae4f2417e4fb3a0da46dc02380550806418a609c37918250c5e84b86c90f9a3ecc18b8eb32556312218bc317175a4aac5d7431786d24ecc18b509799460dd4613506da0c6020c11785db2866258c28993fb00b61572831c22f20bf21fc1444acb8c522b2a32ec22f05123aaca19865d0c5e1a62744c4cf24f938463118e1090bf02c42d4431b90be0c6c75247999d121e6471750598e7a3a2a422c3b91089109e361862d106e1ec439d9059084e0a9a46ac86510c620746d588d496631b7c38140079dc2001c13d4b1d81c62c74598504d8e56178a807c4a3201d412e8cd87e5095210fc8be9152911b13a44464309861208c2821ca1f083121fe05a887e9e2f015c02e8f168cdf11243374bcd889e172a4eed029087e40ba4e2c9a706e625c20e7c9dd138a289c0e7873e914b2f3451d41cf914a14dc0e789c48aab44f402882410aaa17da5a0cb4106e62cba81ec2e5121d312e792913c8b07112c2af44ed89da44e22aac583029f) (ReplayFast.packedGroup 6 0xf47b181a505aa0e44813404d806a40bc01e8f63080a3c3c15f80d702d100d622580451f4a01247f280f3007a3d8c8168037014a409c01a8099012e036c0d2801f1e1e20bc3b384190eca028427b883a806b00f47b1804d014a409c22580451f4a01247f280f3007a3d8c8168037012a06944178765015a00d480281d1023247b427b818f014207a408b8fb902b63c3a01ac0451f4a40b40248fe501e620bc3b4803503fe0f7a08cc5eb034a3f94022803703ae0bbc141887b2039029601e83911ec5012601e8f63080a00dc75184451cde40bc0248511014a0694441809520e63c3c15f801f01ae035420d9021200a18cc6a491f8814b012428c803d1ec639bc817902d014a50540fa8883217e40147878773204d029601b803d1ec61c2c9498049007a3d8c737902f088a40b40428405038a25ac80281e7014a106c08c8f0f01aa0afa08cc5eb057a010c06d803305260a0c1108fb1203a09f49cb82d6814b159c0228fa5072e0e84813902909060fa425180a4809300f47b18e6f205e111481680451f4a4b5c51b8419038a409c8148397200a120c1f48794807b00f48028049205e0f4401e9005009240bc0228fa5036a40b41ef81ff006a1da41fe40358f1e00d201ed02d008a3e9401e8f0f019e40a41f6911502323f940d68767094a0fd48134119807a3c3c816902907da44543a387570e861d443a087e5080a18e481780451f4a145c2ae90f1204e127c24183991df2475426e83bd088216b201ec04503c240a4816815b1f720fa401e40a98d0640ca01ed029008a3e942418203007a3a8407884a70ad206ec77c80a9023106ee24187e70fd645c43ab882f09b614c421481bb224515a69d790ff21ed01262028639008a3e9481680d103ce06d42b3820f00921e3c81391c90ad118e678780cf057f40ac0228fa51e1e00e401b844508ae0f9c03587410fca0afc8168569204d182e3f28569a1ee40a2286d46f00d5137e4288fe4872300dc70a808507420e445a144a5808a3e940d680f30e8202b40f5818e822b3ee408a820309233ee4022817d20524c74477440b806e4fa448f4115808a3e9407881b5007a04549664401888a00dc4e0845687fb01147d281a701e640b41fe882f1e1e07860249026806b00dc22280451f4a1dec205803520421434413403583c200dc38582d7206640a40f0807900ba110401a42d785ae0e1c8104049874201241fb914a87fb01147d280d50ece409c2ae902909ee0fb489843f589ee15721efc203008a13140be438781b237da16ad0f7268e20ba057c4a3095202bc816403b807616e2160c4232055077e3a288db00d507368a68f0e82d321dc8104167a0660b148104045824e00dc43e804502ce3c3c200903082cf3d8c03b8167088a0b04813804507ce00dc02b9115019e1d043a287e520620ff4816902921ee40bc22d86950d06408481982c50882473477c81df0279059e0b3816902b240b20b4c2c1204e40ac0b484231ec505a68158045205210e41609027006e059c0aa8f0f0076015c03e83e700fe05a40d281cd039240147f280d50b721dcc0f08741205e1eb422381ff057a032a0b3d02b008a0f9c01b8fb920620ff4200902d20523c3c25382d501d6059a16ac2c1204e00ec02283e708463d8c0e681c9200a3f943f985b88583011415fc3f5206104f622390d080231f948cd83df002204f20e9c4a3205105a601b887c82cf21f47b14045808a0afc0b382c1204e00dc43e816882cf080c0b380371d460b541c381d308aa15a44274387858205a481342d58582409c0e481699ec600dc211935910fe1c2c8154167808a0b04813812f09ea05a40b690051e1e0b54022816d02cd0b5601d80d5093e00dc03587410fca4fa481489dd10e1059e16088da808b04bc022902d1a9e038c1968070808b059c0228167006e3b9c39590e282cf40bc0b388d11dcd059e375902d0582409c0b382d52009059e0b381531e1e3ee41f784a504010b5616090270ace137c8144045888e4f7c86781ff00890b0609782d520610afe0b49004847b0fb407540ed87da129c075d46f2229033602e9028815f058c7dc4037819a03b407080e720423d8c7878037015e40cc075806b10960f9c31c93c683c70fb481440eb81d640140f2874322ba039c78780eb200a03847b180ed204202d40f18fa5036a383c794838683c7078c816874322ba1d043f280af2066039c78780e11ec600dc075900501da408406680b3058240a411e82bf07ea409c87b902f0c16023479482930921182e0d281a91fca04048b442bf8e8645743a28f0f00ae100c757855d0c16407415f8f2913ba06a428b8fe4847b03b407380af206618e49e4823c8c731a0c22a423d81da40840708f6301ce3c3c3a1915d0582078c3a2805701d640140668ec7047a407415f8f2913ba06940d48e6d1fc908f60579033016e182c8f6944124061ff4813823d0c722ff2248cf2320390b0681590290e82039c787805701c23d8c03b80eb200a03b481084391fb5078e075900503ca40a43a387550e82466c0738f0f00ae03ac80280e11ec603b481080cd03c610e44ee902b0582127c25a8fb91e5a0f467378fe485830b047f2838318c1078e3a080771fb502be0738f0f01c23d8c01b80cd015e236c0f1806a870f40741498ea483c71d04076902101ce3c3c02b80e11ec6))) (q (ReplayFast.packedGroup 6 0x34441a780e31cb21b840c840a3809e344439786350146176414c8c4f0536509c1348046814b038c1a09439004e399a051cd8b0d9203e4316904501430d9465c409980c6430204ac0f9242101ae9088d8a80d315d456f404f86e632e2024c3631971011e1a78010808b1b247434043884e2192020c035044e15540208011064a00d424f8081010601d403f80851f0a3c7c820907d1ff6033c163814d00863f1c84481e901ea462a021d47b017a02ec0208e490ce1010601a83e70082169c78b80430102020c03f80851f0a3c7c820907d20ea3fec0679445087247240f58b34808701042bf822d053a00d411385f6808300d48f28edd0176089c2aa403d8d1a063201ac03d006a011c733803d09d2453475486b921b244d4114403d80da3924a498041007a0f0401a84ac807b01b47249493007a01b4020c245065a0c347be89c4807b13a401a80470d0a12b443488a0806b0fdc01a4037869a009a01ac035008e009e0178027005a185201ac4e912c611e40368e492926051c89a90d920b609141a68303004216fc511401180924014008815b0092401400890291e1e00d41f6815f205900d60228fa5007200dc0d2803d006a40ac814839d00924014075877f1ec645c40e284de806f00f40249005002200d48159029006e056c787815f205a08f49498f62807b0124802801103ee40a424f803d205a128c9ef902e807b0124802815f002301147d28fb901e200d4815902908720124802804f204e108c7b180111e1e236c01e902f03f204f402088710fd61fbc87e874b10ba5092008c0451f4a03c401a902b08720124802804311061db40b981a51fca40b40f483e9094e20bc0088764809f3ee48148037009e3d8c0358f0f07ee4fa481781f100d2034c8188611204101a6024900500d63c3c0b9902d094e0fdc0228fa501e200d4815843900ba01f401b942514e6469c818861100d2408422c8a2b089240ca035c035205601ac076902c80d7033c0228fa501e200d4815843900fa00dc1f9845527d2102c81781f114e601a4818404f9f7200d481590290872012480280451f4a3a8c85f81c503a23f940f4804f20424534787803901ae01ac81683f308aa1a44818406b87da129c03580110e81013e85f804f056e1a5a024c09503ce00d481580451f4a012481380410132028405183e707fe3c3c81480d500d61d142a940a3813201147d28049204e010401a902b012a10ec0f3807d014a3d8c05480a31e1e015c0ef91cc815303541dd40a58092409c01a82c0814702844f28f6302c60452050d02d014220540228fa5012a012481384830ace074c05284da81430124813860b0129026604c80a11e1e40a405780948143026404a80a12052128c4e0902c8143019402488db0092409c04a902901460af401a902b0876382c2d382c320420284345866e814340cc323903100d20f0a04cc0a3008a3e940249027008200d481580991e1e40a446d850c813300d48158049204e0e6c04a80451f4a02641f383ff20523f548164099858640844e680a080d31a5434181668093080c0228049229a05e2024d14d00d23f9402484f7218501268a68f0f00d23f9402b8099006a40ac04a843b03ce01f48148049015a15243404049a29a01a47f280ad006a40ac1ce8049229a3c3c81880d500ae0f9c04a843b03ce01f42a9928f23924c141f284110c9a02a422a40ad83f6020401b82bd01961124050c2d1206501a678780d5008a3e9401c8057013200d481580950876079c03e84ff00d243a43be80ad0ea610843c582bd041a0e041719021253e21dc149808d1ec5012604c80a1205a03347f2808101a207ec02480352056025421d81e7008a3e9401b80570072035403587410e8e1f943d581a30eaa0af410780cb089240cc814839d273e51142a286510821034604a80451f4a3ee40688f0f007203540358741209640a2068c0a1205a0fcc10181151ec642fc248820109ca13ac1e6802508a90336050902d012a00d481580451f4a03cc27f913121d23c3c3bd91a702c63ee48a990288143026404a81e7008a3e942b381cd007216e48fd9188813301147d281a5036a42fc7b14095806a40ac04a84392051025604a902d0132078c0508f0e814b0fa48144099813240cc0f28095205a40bc01a902b00fa01147d2803701423c3c01c80d50b7202943a1874705860b248ae87552042231406d81fd1ec63f9415581a70ece4fbc81340a1813240cc04a902f0406011401b80d1019a028416481191189034681780950406011406880d91ec6408403f80fb023307fc0be40a1813240cc0f28035205601f4947915d0f5a1e2c05080db83ca01147d281b51c1e0e1c106829320420e0447040a580ae029204cd02f006e02641f393e881330b440f28035205601f40228fa501323c3c02b803901aa02968ac85b881330264813902f006e111c1fb84568133033401a902b00fa025481681e505a200ec787809901a202867b191bd2061026601a902b00fa0794168803b1e1e01147d291cd251e38643b491db0f16108c7b180431106036c0d28293070e20bc810800f1d760b2c80e403b80ae0fbc06a91590075025681789c1006e4fa2026c5d302dd01260b18f0e806b100401a403da2a612a43ba87ef10e100d601e8f63009a010c01b8095006a40bc8169029008a3e940248fe501e6) (q (ReplayFast.packedGroup 6 0xe9c1598b7d048a354473293f2844306ec1078b3f01c63ae45aa83a70dd6235c18983410dce4f54a1c8113023e407c5b6870908ea245454287e30462030c2f086670b222e1467791d0841f0dd4a158b1680931964024420d83ca0e1a0fdc6cf1aa507e61a5825a83ef1b3474441f58a6a406a0f8c58b128507ae1228f7c83d312ac07c41e78c36329a0f1c4d720c10786312867c83bf1c2418e41d3848e399a0e8c5870c01073602a83d2838b260459f41bb87562c5a0dcc24516121b04528886701e506b62678200834f0d1462541a38b9a06820ccd495008d01262c3872b0c5e174c024869882fb1bbc432886b0f621cf43e88063228505ce11b902304a505be1e08946826f032420c40998c4e1d3a032c62f004a0a2453486d480931a2494f4027809225640328c99013233940138cdd05664f541a09439247a044c4328837026e48d40c5804701f21cfc12f8cc6826f019464c809919ca009c66e82b3022b4f541a081118e5e02967d48a6a804f009c04c8ce5247a219c4328245175618b4360806519322564903818b151a011c07c80a5198a3deca294027813233941208247048a2eac0328c99164a01244ac811119be17441a680270a26399c4b18ce3290e3382079c36d01e504465928c1d0482019464c85a7049e099c1a680108133019464c829b19be0d3c5928ec9183a019e8f280ce80cb527c592838100920194672923d10ca21bc3d887a900ce33741228bab0b6a0b94936862d24220a9c07c81b916922a32033d207151a0dac592806519ca48f4432883721ba33843838343062625640338bab227a13e4089812f0b1a203402380f90e7e331a033c2e500850196024834500ca2d1466e8049068a1b8472c8ce3062634ec66f4065964a01241a286e11cb2338c1758381048a17744634049809233940328ce3022203e40d380e3048a2eac2da8dd080cb2c940248ce502224c94655809919be1b2c3768863101e21ac3b5875f0f46219440380f9008e254c4ab8115198e13d4a4a83db0dae441425783af076e03c40f8806707e2307409c811300ca2952033c3db049e16cc138826f0b620b1422180670afa461a08accab285604da04cc1110092339499280f9008e069c4ac92db075a1bcc9c98865198e201c66880e30e120bd40be4049834e012404c8cdf1cf63f8a04cc1a7009217646558359198e0f6c08a404982de337c67181991756189c59282e70222011c36280f9034e05cc0718c990b6a0124803809919c105ce10b8b2519c62eac173830306a241520b7cce3164a06645d582e7034e1b742e7816f02e60c0c1a59054833309140d340498222011c36280f9034e17645928ce305d618f402441118332339408881a3034e038c1228c991756481c2b88a8c833311540d385d91cf639dc0cc4111822233941eb81ac836b0bac33e41ad8222339426281ad033211520d6cd6d02f904462628cab09a2331c77d81a7022209040d64111a24211b408e814702221ac49ec41118222143c25d41ad92b20f2c48541a799ba1b0c0718c99034e339491e88670346481c546836b28fa18a439141a781c63224370818f1956337402380f9068a038c64c8959240e2a341b581a7198e13246258dfd19c5069e1a287ed07c6413424b41a381c605f20ccc19919ba337c60e84f1164a068c2ef8cab108e20d41a8875904723af466341a386a2204a0ccc72b19be30742ec8635059e138c6558cc707b62c941348b4683231cac2e9862f0cb244947868698831f0d440cc417da93e32620b9c6dd191205be73e9116826f0f9c0718c888247048c09b8e6682db15dc41141698b0226f20b3c2db1e6d058e2ee949282bf14c435b415b86e63d7209ec5d92161046608c843b0886424208cd08f087a424a08ac35120e903ee51a864d147503d6310921081e714e4076c62d0e4503ae5db83731745000e7fd9011208241540018f8481b708bc14593152415035612080350a26100a069c4c70d8a1b1a068c46511a9033e1278010819b1b8499c40cb8d9625842d740af8e563b9a056c99d11f1013e11f913d06261b844198c4b023602bc02784f3168a1c04a1590030e3605540a4880b0de24f7c0568ee1066d02b689e824302a608fc18983371c063b749f182bd043a300c790906f20ee421c7fe90132106035439c404fa27a02bc62586e1048a013c38087030e36178c40580ac815f1c54113816d227502b6121913d0236312c18986e1048a1e9c35a80ad009e02bc12a825113e502be05783eb049a01b416e40af9aaa0f0c67d93791aad013e89e83130dc2013a056c6e10e06013e0ac8338808f011c027819081530bac31191e70f3e028e9f6826e812b479400840498c362162023c0471b06362c03582b30c52313c68880f90092223a023c047048a2f4a035cd8b012a34440238bd300d60124050c0f90839025604a8cb906ce2af4189934c812b362c0238bd301f202546c4921101423614051819301c5028e30f8d868143362c365804717a609145048d82812b011c5e98d8b012a188c035c2451b05011e07c80a31b12189c65c836500d6011c027c04f1d923442023c0a10146362431380f9008e1c8c0278d1101c6313c36086c31b16360c14d91e50bba509c7564047809e3444627886720f2362c14d942723ca011a051c0f90146360c31580a91b16028469b40a9809e) (ReplayFast.packedGroup 6 0x18ac82242078c560da49558d39072a34520cec2b301f218ac1498d3706d242dc1ca8d3c82f706941b6862b0526164c69b80f903160db431581ab1a6e4aac500923d0a6603e4315886510de20dc3d485970ae6067410392e302f634e2103c23924d9067607c8f3116e605ee9678a06808705ec314819d00860db480b4043833a05ec1038a4d15420da417280432479081e31485310a0906760bd81ab0c52081c52f86c90a620e540ce9044840f06ac31485391a6e1eec1ca819d92262dea0bdc17b17820dcc5d6417b8c5a4b445199210810b020c04280bb017a21d20abc9132242055a06ec63705f60374495415782ae4f6a07dc46d01f650a208ec031023903ee2368e5712260efc07d86331df614ec08e817b033a47c4a0b84e108da417486c8838833b051c114803282f73bec29d80fb122605ec05c80bd13ae157c3568229295d05ee1df80fb1df614ec08e849308da395c2708033028e06741fb817a833b0efc2368e5701f63bec29d811d0066051c249818b0c6644842708a59146e06742d484fd23e10676879850f0cd10476319858f050a07ba07dc913040e03ec1df846d1cae04741188033028e193a08ed12109c206740a3811d211a46bc8f8419d922603ec1df846d1cae236207dc3c5075a1384236893b045241747e280fb061a008207dc6df01f6289c4ff819d1475081e38387090e3247cc97d809e83df183c8cb85f083733d0c2538f8c83530f8435181f482bb0d3c396870502ba177c071415d8372057439681a909961c1407185dd061644e48f28ee703de033c5ae41ef8372057439681a909961c1407185dd061644e48f281ef031608bc10380cf16a108be0678b708373057439681a90996191438280e30bba3b9c89c8c5f18ea4d04445873d1c7d06a6117818b03521cb438280e30bba37720d4c1b90e5a1c1477380e30bba364472d81a8845f062c0ae85750e5a1c0419380f90c5208ca0dcc15d0e5a0c2c773913918ca479406781b883cf1cec496415d8e5a1c04358832302ba079c097804683cf079c396870501c6177c0ae87010d620c2c1178d9710662b040078cbc845f1cb438086b12235079e0ae872d06163b9c0c58d7082bb08bc3968ee706161c1407185df1b7217746d7862316be07bc38086ad0a6a0ee4448859b10aa079c41e8db70eee369c35d8e3f214e2f9431d840502b908be0f7872d0e0a0c2c23180e30bbe17741178de71dea0822117c30b045e1cb438280e30bba07bc1038dd8845f07bc231862304130ee49b081f4840f2784403882b0a5e131c2a489b10ad907be39687010d6248c20d6c4c720fd06a6263852f0e5a0d3c38086b10646044c514418599920dcc6904157835630d20a8d23d045e2192030c15100c21bac51889b71a9e26ac0ab8021092a26b4122824703de00dca4381d31ae9055e903923d156e21941b6883703de437412289ac80c301840ab824502a228c48c989ac82af05440308a3101ea07ba0a8c12f031625740104129a40e0082030c1290a5603e42628060825303e42629411025214c407c8b49261e370c36483ad1d024b92094c52b02a203e429284c513b2447c0948461093a055c26c81ac82af1b241d68e8101f213143608d5f0e22432c6df41519cc21594295802701f220dc0a884d1035e2d2498783ad1f6d054607c837906e631744ba8d1e827702f43fa8bcc81fb2c741e182e726a102661b2809881ef0a6ca324089a66a2c0202cc3511689015e7e9908102ae3eb2007c3670a661524369849f0ce6096c312825f04ce1914324864b00ae3ed451793cb0e6a1d3c1bc9123098e13341bd837310221ddc1048e35040e1154007818506ba06a40a880fd1dee118423484050822148c09d87611372261c4fd84ed1235003e2a485330c4a127c369836704be099c324864b00ae3ed41bc912306f61d3c3bb82091c6a19cc32284cd0ee2081c9e58811098e131451781a5001e3bdc21a81bf080a0eb41af839b0226529c2588fcd08221184701813b0932148c4dc8760801f15242998625093e1b4c1b3825f04ce192432580571f6a0de4891837b0e6a1f143a78777041238d43398645099a081c9e5881106e61c8c0d2808901164584007805901ee03f42508fcd1c063ffa07ec4b1073e1c5a07bc5491f6a133432586450da61a9c18784b106be1d2419e405988d60c4407e400f80b21cdc3d7800f01ee09f41b04207893e3b4202bc49f0ce63b441b3862504ce192c3248645093e1b4c2a4853304be19cc22a83e700ae3a542b789a91056111440e8ee91de642541ce8ecf2889015e22a83e70412081c02b84451dd23bcc1ce807d1fa1015e22a83e708b63b1407380e11d96385c71d8057222a1d1451542678a921b4c429425f8ce617ac31f92df1da23e0c77e425b8a6614a211ed0a30dd108e61b4862b0f6251248f34191a5520642117c629106e3efa110c2eb03c1013e1a2804e841f300491e88651dd6481c4e441c5965a346a0ddc1c5037506e60dc8b8916ea0a6c88c8b8116c2083c5be857503162d54055c4c70155083e0dc8b8906a6038a0e2c1b917123b240e241b9838a06e491e8865100e083c5b08b7527aa044c4f08bf48373083c5b08b17045e088407182b316fa2d245ba84cf0d9206e4376422f86ea2cfa110c20f16c22d544b68b74841f2dd41078b3f04422944299818b2856))))) (q (q (q (ReplayFast.packedGroup 6 0x4d648a4401d811e01dc03e800d02c200048618f41000a3e4c0bd84a91f1500360028001011e003403d80772192430c79f8f731c5a0adc7b684a902f500360028001011e01dc92b802d0dbe1b8436e82b109f6003412f90c3003900b60009257005a003470e91a304b61c1c166402d8002495c83d8707000a00040478077001a430c15b817b003a06e41538531058220a42b5401d82f601dc3938f8f09523d12006c005011e01e403b8f550e4e3d62002c001011e43d400280b3018e07f40ff81610ab212fc2738d68800b0004047858321ea01f403b8e3702c2452470e8515005a1afc2af807700fa01ec7b780c9089e216c00282b0801301dc03d834b1ed1001670382651ec90006384853d290a023c0e58299000207641378161040e10544d440018e1214f4a4281cb05320004103826e800301f40e582990012023c03b80011eb6070c00e809d000900060e582990e1214f4a4281cb0706080c0cb808f00fa01dc03d80091ede3dfc7bc82ad14d21bd4000801d05150026384853d290a39bc002828a800311d429e81dd0e1201f403b807b1ede146c7bf8f79047605ac1698f07052201f403b8f5b00ea01ec7b782850c66000402f858d1141000624f800d00120004053807d00ee014c0e888390b4e3e2c1f287eb0fde43f43a587d71e8212d47c883ed0b71027628b807700fa01ec0478f6f050614f44018218800b007423a86df032e065415f87090a7a521404781a500ea01dc84f8417016e155c163828311ca426444c83d5000a13ac04e401d803a271c05bc0b7016a023c29e8219024a08fc098417b93060dcc4a5401d811e0654319853d117e0afc384948500ea0b1400e82bb0d721af428c85a90cc609ec03b807d02f61e4437b8c891802181c2638f90857701d404787090a7a52141628633032a049416382bb127a16a4141841504310aee319807700f6161c15882c905763db47ba8edf0b563d82164c53d117e01f403b860d1f2a1be47bf42c78c6601f403b807b0cc60b1c7b786090ca50b1e3198415220e130415d42c5832e2364319819703a206540188f891e710afe237930c811f0afc31b9419011e1acc3958df501f20a9c1608805058a26244a789bb06c61b1439a8629048a27c2162c72b058a24e44be837908ca0cec48642c586e60dd44a289071e6a1b84309893e857f0b14047853d085a210444041cb9272481c048c3791219023e0e5871b0e560afc16382a7032a065c145808f012207442d485f1050a231409842c783961cac162c07d00ee0a9c16087f91dee09f2160c2c113120dcc4a742c1903601e403e8506857f0aac0e542b986e6256a15bd0c30dbe41942619043018e468a155c72b08590a9e4c7829986e6009a145c20704fb2684137c37312d1081e103826792ca0dcc4cd41cb839622fc08b82b884bf3d9c7ce85ab1f19096e83d92692291045e35993f10e1246cc3218290813b0274004807700f63c147b881171ed5095e158807900ee01ec7a581610bea19ac11ccf491eb216ac7a74233927208be1ba8906841f3ad442487bd21b9033e1bc896e818304cc4b7807d00f20304067813313fa062c4e88e1b103e20241bc893327aa50ac08989e113d1033e509834f05363b248f288cb0562033c49040c1826603020bdc07d00ee3e52099ce7d02b9030609988af0a7a284c03e807701c614c406087c1147a3bdc3bb817b144a2d244e886c5048a240404c896e82f7284c03b8531031627441dc89348183284c2988133115e14f4384807d00f628e41038a3d0182394451286371d1e05ec480420780fa01dc03d8ef71cd617ea0bdc36512dd04ce50981331202081c1178a3d02f601f403b8ef70ec614cc361820e845f04cc48082070a6601f403b86ab048a27445128501077210cc3b1820f8e4a0d9c4b742078c5205ee1228a24826718b41b6853300ee01ec0c589d10d8a4a62074d0030113056489e4085a15a0212043c5930dd606ac24a817b028214fc3148089214604cc86383ad04ae03a429884d9010e1bca074c2b3092a02240a081ab214604cc8638629075a272c01380e91a720dbc63b40e98dd60acc24a8089028206ac29f8207117d02263148045056606ac0a0817b01d22efc5ca8bcb0d9e0ecc37789cb10d62fdc39e833f17f619f4175808881d305040bd86c90356164c07485310c5214fc1d984d90dde021e432886d0f721e4c21a93dd010e080c9b2413388e611bc238811d026600ca103c33f0e6105ee103817b045e0acc10793b682f712540bd81aa845f0acc0e28207092a06ac0228bbb130a16f468f83951a19081e0d58207092a05ee117817b035508be85185bc841f1b341a4420781f21074159836318020e5401341c5835644840a0c2b30282083c023414185660e5464440458282062c02241418282244c022414182820114364862b0526164c09a817b063e03a426285ba82f704d4277831e82830a4c2c98042808b050415993d50226011407c817b0c561b2491e9211218a21941b286a3100e2c342439207150d01161498593008a05040cec313068250ec8a24141845e0da42c983650d921f32022c0f90c5601141038d3705661bac1b48d5b01f218ac149859301d20ecc8598ba4808b0acc3158593033a08bc1b4848d05ce07140a08044838b0acc37583950389081e24a84070566081c117c6c901f2) (ReplayFast.packedGroup 6 0x12024c3730009002e005805f001b1ec4024800d0009017e002824505710126002807700f60da4a4d400b8f7202440028373128900160028009a47a0002002c0050002219441b87b10012002c024872f00ea0264159834100bd0266071916b0f0601f403d895b06f224941a08099143a1abc2ff90410baa0ac204cd3d502260d04397807900ee18bc3e090af14d21494501942b1386228c0df835513b5024603e80770c523ac203ac865103a01e403e8075129e141c01340758002045415983791249017e05293d4809325a403b807b009208fc0bf88fd06ca0a92024c00114420acca1c82490c520242005c86510ce0124005896901c650e412293d50482017a005c86510ce01243d8807700f6038ca1c824527aa090402f800b11f9017e03a872f1cba176c080865d1fd90126122881d0f620004360807900fa01244b488e30e5e18d40138507129e29a40798892809301241bc88dc809301dc03d800b86ca526a004c005001600041598009124a0de44ad4009848a002443287b900bd002643287b90f6201f403b862700123bdc465400b800a219441b800b0c460124048c09100ea01e403e807728720d0418993d5047e28642cb82b10ae61b9435f808f1fea3dfc0e480e481231c1c08b408f8dca040c09080328093164c03c807700f650e41a093d5236e3da47f389f503924552005c8650f721ec400582450092017e71a88f0809301dc03d862700120a941b288ba80171ec403b807b119a3c540058a1d0e0e4f540898313068250e403a88f3047e01249e881710b1a053a024c807140627840c589c2801301dc03d8e00800b000403b807b000a268400488eb0c4e2304173923d10ca1ec4151400b800201f403d8e312479002649c8001009200144d0807500f201f403d8313048a2654364923d0c4621943e3881d00120d84388823f04864aac86282b10ae61a8c3728509116a2622004c0051342000412289950c461b2435290c4800b001444b80010dd601d403e807b0012266c1078995048a00941208247027a50cc72e8fed2092065c0cf4009800200244ca8087000a481c44b4009800a225c00086eb00ea09140128241048e0a2472e805b0da900164c78001001223ac002897d09aa000412285e9132900160d2800480130004360807b046d00160008245122606ac4ca400181820004024808f0182002400088eb06da001403c80770696263c299800b037a06fc101811303f2260c49c800f1342013421782b100d22652005c001018200141eb897d0d8a1e141b88771011e263c299834b001223ac1b6807700f624e404c82a5134218ac217899480030024006800b00020dd445b400b811e0b941b5807700f60a7c3db87711c5600041ba8920800300240028001018201e4370800b0ce60ba4181834506263fc470183388017023c1b5800100ee01ec00581bb05ca0a7c3db87711155002e00286e1011e0dac03b807b068a0c4c73d92a90562002c3158575107e165a005c07700f62334172829f0f661e8405140098016023c060800906ce0dac49c40098a66002400280c100f201f403b805f1312141c4128789037e044c9a2804880bf03040048e2b05821e02004c05f018200244d0800b0002225c71a86250ff21d8c3e289390a6601e403d836706c21a7439240098182000402f8897001218cc002872b215e25f449c8367012209144ca409180fa01dc31483b91d161d8c219405f8016023c1b585331c561e241b9805f048a256a02fc6c3193d014e361921a8017030415340098182099c029808f000a030413e82a700be002449c83791cf6002a004c5330c3e002202fc53300be00241b9861d12b5017e03e807b127236a44ca405380fa01ec02f85fb109a1ddc029808f800203044498373112d017e060826680a701f403b85391c9900b62638e68801301f403d836b1c561e143c4876f001100164b780c106e62692000c001000a481c4994005819e0006060802d068a00b4000807900fa01dc7bf80051fe900b60168048800300040248001005b0dcc119400d86e6238a000c00d000239bc37086b300ea01e403b9345023e0d141898f4d143e12b4157400d800239bc03c807b005a0034024c091127100b60008e6f06e608bc03c807b001b0d2c7f340098bfa1a6c389400583924d12000c00500020724006934500150006000800d0012002a006c37524a9002e4868373120d000600580012865002e005860d00023c8c2fa8077001a014c024802c80a700042fa845500ee0074016c25f0561007636e922480171c9c002807700020a9c791800b003a3d7c2b38f9b1f3e1bec7c3401d8002181491181c70c82213c60a400b80020032002c001000a3c8c000800500160a3414780c923fd002e002800100f201dc0058f55001b1834216800d102e1caca4c88c88017001430280010bea002c169929e8017002c00e826b0859007603c80771ead002e03c8077001600347a3801d1ea6159c153401d80f201dc37d8f4c801b111421680e10bbe115a005c6b3000201e403b800b0e5601249dd82390561002e222842d249e175c12b400580f201ec7f5800500f601e43938fee800b01e403d8feb21920aac22690c90d66000403c807b000a180c9dd8fdd054e159c7f480e11dfd001600590c880030004047800d02c2430c002801d0dbe12ec26184e708f2)) (q (ReplayFast.packedGroup 6 0xeb42c080bd004a01cc31a803900bb2e340b98a6c80731b244b183ad02724a9444a824f1112218c19080cb24ea40d47888fa703e60df43e186a50af615f402e843f0072035c19580f101d104e63608581017a009431a8bc302e62a92092c115020e258c1d68073022e0dd403986c9017a00944738125188e29ec5cc8c7709b23afa092c0bd004a01cc3608963075a160431a8125172a05cc53b4125817a4a9443787a910da1e4c0128125171e369453741258ef2048626c8ab2822f1b042c080bd004a18d41ba8af502e6290a08ac073017a4f6a083c0bd00e6395205ec0bd0bb2085a05ec1a7017a091439585d90c6a3f8c1348107286e0d448ef8c20820f1764083824527f5030608393fa817b09142ec872b0c6a1a648a78fe3019e0d440608e41275102e605c80bd0ac1043e558823f28a9042e1118a1a81db03b46918373199503b60998da70316042c6d7804b0d8235c407c84d5048a2f94379886719960d94076410b8096042c1ca8d708217244c043410382020914011cd130206008c68c804f1a3648f44328a9b22da46ec6494103a40e3002027c1011802013c599410182062ee40808d151802008c68c830326a604261a280030bae4152081c0231a322ee43138d1b247a21ac39e93530cf904060118d190c8a040c68982450046169c68c8bb90202345c115916b10aa042a080cc010202346c37080230206344c2d386310b02001c0844101a47a21ac39e80231a3204045dc810b896e2cca080c1010207008c68c81031a36257c60086e1049604261a293fc8207188c955401d846a0072011c0231a36040c07c8ba516964842081c1030203091468940238046345459981a70201040e6008103034e346a081c0230b8e3452080c0991855008e19880231a2603bc0118d1325b60eb468d8245177215fc31a86c100421a1c0b98a9a8047346c04380030baa0404011923d10ca20dc18986e5008a2ee4023897f0486437468b90d70b0e101c20288b51a1a07dc6874101992648f4432916b01f218ec32c8d170c3a4c2c1ab921081030794161820d0eaa020207ed29f0d3103be001834300a903ae26c804680770d0412e4001800200ea074c001230d024e0009162811300041bf40818002108203fc0010f59015604485d10afe358c83a808107ce169c0368f1f08920154988907d288a1fbc3a5809300fe44547c240938ba241d41f385a7010211240448055262241f4a2287eb21fa0f241e0857f03e23b6428980930d1901562bf905b00a900f6040857f0ba2358c130803d210202241f9905b0cd9024e19280ef0216043c7e386171ff502262e8857f03e23b64372863128f6258c18c851302060c8a01ec5d10afe358c020806d04c241d40f88ed907ce1b9419284c500c2100c318947b07820f2418c803d0a2622d4077810b021e4ed47e38ffb1d0641f2040c5d12385015e3838313048e09042ce947b02e1000e1a188d301d208b403982510006022458e80e301fa179c2f28edf04ca3b8401282450b42167405a860f0212024c91e886f0f5203ac02b8081155d03f6372831301d201b4113800300e608b407e85b70d7e123c45a83132856022400180e30646044c08a8373020104566858cff079e407c67d4101996632a46528425203d03f607180fc81d30cb489e92070006038c074848b022608040448073025e13d40e68d4f01f241a436981831f0210a477683291bdd03a60448073062609144f985e481130c4c370833701d201b4113807304a208fc189832300a20914370800301c6022438d871d0e561bdc4058c550bc616dc12a8171116a023c67785ef0ab206bc81f897a81131b8418983390dc2022438040e981d21b8418989a3066d03a600180e301d203f64a0897881d3000c0718e7b01fa0c0c761855501c639ec181800301fa01cc37080030626091c120859d116a15640d7905280e750ac07480cd0686244c03940e982020d0c074410182020d0c18983230686056419a41018dce1b9437092070686038c03683331dba02d406284f5025e087c0bc40819a0e19349368ab50416359a02bc003075101563728d6317c21702001c343000601dc1f5895d00aa04bc05a80c908ba3c94a1584f480ab056419a8f0b1db9000e0018343020204e418980552492089c4ae8113025e056443086e10dca179402b400382020d0c189818702020d0c09c831301c6089c0408003074a1b84191811302b21a3c02bd0751e3e0fb402b400381c6000c080408186261b941d280038686091418983231506054c2d18081010601fc180800282030d0c19a90030dca1b84903831301c60c8c3478edd1dbe03141ad90bf119e0d0c19a8ee10005039e9b3804a81cb090c11f861481c311dc92540cf831e04bc4cc401b803600da063c1d3048e00da060c72b256902de0a18d3280f7093c03d40b3a69e4cfc5de40a79f5636fa052c4f302b9028e121848e813b1b743094099849e02461a8809480fb0d3404a407b85ce49cc83c4079869e0a6c04a407781ce093203acfbb02ca40da02fcec927fd01261228b49009224ec48188b128f627fc452896680930f14620400d86da01a2005c389132d00262a686551111001631085f88003000443280088003002c0068245009204bc02f881d106e00141c080010dd601e403e81570c52252c2cd850b075a23a44a7405f8572) (q (ReplayFast.packedGroup 6 0xb414989ef003a069431989e70c4a38fc0f093070c76192c1768dc91c1a101421890a7007e02341d6874d047a01fc6bd854f09aa4422016cb6700a21b045f5836500b2373401682e7014d0166a18801c807300e40124051803a336c1bc920718e500de903801c806b18ec32280e6805b188c3138bea80470ed4039401d804600d40528035019e01e400e803700a200d4011805f005a016407c80910d860dd45de809d0166243a048cb11172630bc63482e5247e082c1c2405980b231aa02fc051005a055c02f8037003a0244697812d001a2ef2048c05f00a200dc00e8375172631b47d0800c80bf033c01a4051803a00d401681a7068a0c0c0598ec3019e1b849a2805128560c241244037803a00d40168a4b15a62a7c52e82e506ea29d40d3830315b2156c0848ad4803b00d40168079003a2d9c569803718d6016404c8dc880b30a6c05b403796ce3b240d38d2d1b9a0bac01b80d71b7e13143ee4037834e37343128b671d9234b41758dc907ae191402f90590cf1007601a8079003a00dc29580591d920d1437083d701220c4c36180af0152384469740598a5600dc00e807900b202bc0a7809e815f188c361893716d1027e00e803700b214ac03c86ff0eb200d401180a5185e3514697405980b200d2048cdd30e3e35fa01bc0350e5600dc0488436806f00d401b8091819e150201bc637109e067c04f401d806a008c36e85d7003a38f431b81910a82213c04f926f23d9007629580350046175c36180790c521cec42a801d006e292c0dd8b650dfa13140668120806f1b0c03c86290e7621540118035003a088401a80230bae0dd42078c70803b0a6c4c58d330b8a38fc698863b28d2161c12a801c806b00b401b80791b9e00d469a8ae30c52062c6c083b921f100d601b837319b5008e01b803500e600b403c80cf02c2131401184c909a62d946df83510006059402680af01da02441278c5a82cb01cc1da80f91b8a188c87c402386a2033c0718003005a01e45a68d7b00461b0c0b2804d1afe03e4311920e82c30d4406780e3000600b40b08d7b00462aec0b286c3009a35fc73c804682cb2d3462680991af90586071800302c22a7c1ba8a7482c314dc039816100f218a42ca416181c6000c016815798d602de1ba8d2c816702cc05b40598376374c04c8c70805b091401b802d02ae01645f98adb16de375c02482e713da360202cc157005a029402c9039022901660ab82cf02c201e40b28bbd166e013c3628ef100b234ba0b2c15706e60dd481c8c1a82c314d429c8aba82af038c001802d022a00b4071830300f202cc0ab8bbd0b0a2a7c0458ed520e638ba0abc003029f0dd4962402d806e02f401680358006038c978402d806e02f456d80491b021b146e38bf310ae022c2a085db15c618d40168cdb1b460dcc01a8d3520e612f4728411785ce263201bc52b006e01e490840a1875a05ca01bc0a100f2041c01b862d1751041e38686c9273218b45f84037814217b408b80a10bda091c47a82411cba00dc05085ed11ea041c1b9865a8287356490840a1848a02840d58c6b06f2334a050c2450d8248f443280a119a62b4c6ac93cb06e6037469640a180f2244c050412598de521c5c9411781c6000c08b8b3702430dd45884117848a48f443787a9022e29d46178b931b4a31a208bc375247a219c1228117153d0456699837518e1041e2c082451d52074c0b483ad0a4209dc29586c100f248f49088867238a4e4c0838ba1022a045c3168a5c822f045c1ba8bbc822f1b04079411594ea08dc5c94107959208dc5ef407985e604941b38b23192e041c66d8ec900f20a6c7728c1a820f04941b3812119a60bcc64b8117022a06ac0838cd7027318cc0584125822e0bcc09087110e1e227c54f8ad3024a2b6c36481ab247a0c4c9ea943910ca044c11f8837218a4aac86e857315aa2b5c16f86e50e0e2b2435f873f01462aea092ca4b1d9201e414d8a75049e2b52090c245022f045452e8367175104561b2836d1515041e91e8865106e43746698245175103d61b280f481fb2fbc80a8bec81bb03f412280dc81fb1864058c085047e0d049ea943904ba03f40588007066a277c07f82f7060902c664e80b081fb1c1c9ea94390b0e1b9404789cf0be2054c755920481bb0d0435780dd1bd503c619281ab064a30d2075c24f00f903a636186c516fe2d5c024800281af4dec00140cb935a364a049ccf90c7e33da03ace8b07721d747394073800619fa038c0e300060082031c4b700c60a82004c2450006038c0d0800880bb135c075403985121b52004c0d70e3a02f401280730c6a1b04004803900ba01c481e877880e301cc36487fb0dda21b43c98375172a0484529405d848e090403981eb098a01c47cc882d122100e600480730042258c1d68116801301cc0108963075a160431a86c1017a009406580bd004a01cc01089630b0218d41d686c100122edc0b98a98801301cc8f2923d10d61e8c0048d3918622d1c12783d904e247a401c400980e600844b183ad027201cc05e802509b20174004803880bb00844b183ad0b021b0431a805c807301cc01091e5112a093c729832124ea3e9c81b807505c205d40bb80f11d9a00e432b809281af049408a86c10c6a041c2c0949901fa18ec4b183ad229a01cc13480bd004a00e4065ca4702e62be201cc6c112c6) (ReplayFast.packedGroup 6 0x48f443386c1010e481c0a8862901f227243914087807600a2028c20b1d25011665f8ac32376366a014c08700521cbc159859327aa0d044f14029a47a219441b90dd0152011404382b3247a219441b83250b261baca1c8341287609248db8e9b002200a408590410bc21b94057863b00a102be91e886b0e7a4612054c045010e0acc9ea8113240e299c0c58bdb0a6e50ac39f8be6810f164c0438042814f14fc0ef81351679021e9038086814b281402e409f8c523efa048c245160901e603c814d06860cb400184e900da060203cd42b00f1023626a856c80f301e4046803d01f6062c021408d80f206aca01820300f202440d5808d013b0de465d409996a202541278d8c811b1b3c26a808c812306ac3c68c5118ea1b24046c6ed10da1e4c349407f835603c461940798436481c0e28c3480c701fc03180791909018e0318aeb2456350c1a093d51b6a33b46ef800f022237b203fc0792856321203cc37919d9019e19280670095018e676920706f2321200fd06b20ce13fc7f940159a5248f4433805d00c62eec00f8d210d8203cc3168a9d1692040c29a801527e60d9464a401f803e3982031d23d10ca018c693824500f23482031c2451a42188c031407980fe01e4694407f834e11fc61640798c52018a00fc83723de007c076407196920172031c01f255603b200fc83721ba34940318071106e349c311859b1a3e01e400f83b9020501e631186c3153a14cc9e58c9480e320dc86e8d2500c6349c31185970d46161c3838d29247a347c0228731177618cc39088d5192a149400e91bb14d22a72031c1911a52261402280871776017e6b2893080bb000c00440598a4e42ec97e856c80a3158c13f82fe809f0d1c4ef403f8c62160401f402594c615e45294009807a0904038824500120094341905f24f5009601e80250012168c721824501c601cc028804f0d921bbc433805914ae1efc360832e80b31b24377886b0f46219c12283030b46390c3608059195a0cbc523405985ce0172027c073007a038c03880250012014402786c902f9013e039803d01c600940048051048a013c122830305d601743cb886f2479014612283030b46390c36481bb0dde21ac3d1805900ba0b94028405d8b4609d43e78e0880b31b243778867048a1b045e380f3155101461ba8b9c801300f4038800908a9009601e80710c62160412280e300e648f4432886b0f721cf40288101004a161429a83b1081210ac650402580e6038c01e824500a2040426b80710dd600940d1916d00b2135c91e886d0f2621ac3b58865100e219c36083b1090a1a8c02f80f315f22f0c02e8bbe80bf48f4436879310d61dac5238aa51542017636c87271ab901665c688e70db5014601e923d10da1e4c37580e3048a01cc028802500ba03e41ba88e7242218b45298ab317290146028803d048a038c039805906ea3a4202cd23d10d61cf40da805906d20dd40f18c5680b32f6c650840880a348f4435873d10ca1ee401e824500e21b24318858100e601440dd8e6502fa3f3c57d4051807a091407186eb00e600949008cad00ba4fcc316804f86ea2bd201ec0870073038c61a40378e5e18dc4c8802d94d2007600e805f006e485200ec0e300be007401684e702ba00f401c80d71a5d00e600e802d26ea017c273815d1a6600e4696803d221e013c1dc8258807b007401684e702ba017c90a4039803a058c016c05f003a15640168d1d1a561524067835109e606b4027402d814a007200fc351027d00760288059003e00dc01080630526007401e80390059018e03c806300b20914669407986e6007c01b8379185d018e02c8051003e00dc010803d003a00e45f5405980a200dc043403d80a200f400f8037004100f6028803700c62c44367801f166e016401e824502fa2bfa031c05100b200f401b801f00be30bc83c886510d61ec439e8245177a018c1b28c9680bf00dc0a74059806e007c08a403d806e00b40438050805b00dc63580b7003f007c02880370565007e028801d005a091401e870728f6160400f803100b2017c5918ba906364c24123824127aa19140478cd480bf0164016824500a248f402f886b17262c44032c73d0d75017e02c80e3003a00b41228051247a21ac39e805f16922f4435d8b4c80bf017c02c803d005a0144122806500f200745f48dc100de07ec31d85ca80f300b401e805101c6017c032923d10d61cf402c824500f21aec5f640798c62251c1d68e7080cb00b402880e316ca2da4120896d053a2d6202fc051247a21ac39e917900b300740168245007a00c400f8cd880631cbc032401f81c600f40168051003a091491e886b0e7a2194318947b00b200c4017801f02de39745a480f900be0d945f8917917d9017e36081070e7501662c0863103de0a247528137063500fe0f78167050e3a9201ec02d007e017c028923d10ca45ac122805917e2375413c837901c60014638803d1ba5017e028923d10d61cf4122805f16d61aec5f7405f80a248f4435873d048a18fc1bc805f15fe11ec07a405f80a248f4435873d048a12dc09280fd000600f61a0803c807f00b41228051007e335c5919487175100fe016801d19b225440128315269900b6669801d005a50c46e6402d80a21b24377886b0e7a00b42e28dca805b36fc02886c916ce1bbc4318dab0e5221ac39e88650f72)))) (q (q (ReplayFast.packedGroup 6 0x11401081eb002e0094004805d0482299403089470e362a4a030c01b0a2500b60228021004a0024364805d219a01843778865100e03e49f986191eba2f644a383ad06f240ec63140099f5e03e435080250042011401680270012330402e824112da0a746664009808a009c91e8865004a008407c80170d8218d4004872f0b9a4b6c22880db075a494c0488a691fae4e4c120829d151240645d34091a47a218c6d5801d0a8e518431d90090be500b60228021002e0d941b3802d0c6a1cbc1bc8b9514a602a45c8402d8042028a012c02101f2005c022803723ca024431a8009048a1cbc2ed9433014a48f4432886b10c645ac3b58dab005a0094056862118a60d9432692a1283a15e4a309301080a150c60c8661213e0072056c0f90d9202b43168c2318a6093c14a9274815b0d944614025804a2e6c1bc8bb0804b48f4435876b01f202b430f8024815b15e45c54025a47a21ac3b5886522d61b049e5802514d20074206810c805b02b45d78bd7180e35ac90f931f005a298a056c0f91ad6314c1b28c3d152232f4054ca6901510296364802717f2076c14b409181f21b0491e886501221cec122923d10d61cf43b580a5260e3094056837919e902b62bc8c24814b30f42e28cf101470de46124091848a3032010d207002e0174022834100aa0914010923d10ca03e43608091181a1cea048ca651f7a2a52010c017008a18d4397805d06260d049ea85db00aa010476c838f00c21c845879081269a006c1ad815903a63c0c2a0802b01722b4200bc045002e18640108241048e017490881e90079008602280170c6a091491e886b0e7a3f242e28ca0802f011412280170a4a008490882450f7e16d47e480710a7a02a45d2402182b6196a00bc129008a0904123824500ba024400b87bf00ba09041228021242223d462181d2802f07a400b40918dd61cc460687210e121efc2959210810723fc61b93091589011605180910106011405280292536050a051c09101060114050c029031628ca048c0450106024407c809d80522984908409181064a6a043c02917aa2afc048836d010e2f8a048c02912da2b32041c045247a21940418091013a00a45738d8f0a6e1b046f593cb19d102760418029247a21b43c98ddb122600e407d80610f9636c2048c029010602446c78ce900520de44898c808123020c0148ddb008a3ccc26a8ce901460dcc01d8d40810700a4022808315ba48f443286c1004e0d9ca414083810600a40488533014200e4051806109aa03ec04e8c508147008491e886d0f2606c41c940a1808a020c048803b247a219401486c11ea2520a048c0830c6e48f4435876b008a00dc01480910072008453c82fb0af22b942ea895508a6043a048c61f005201140418a8f0122484401d8f50812300a4a3f8d5906e61aac5514083810601147d78029247a2ba443285330d8237ac9e58cea810f14cc2a4845f036e5252041c0291bba473c0f6923c808b0114014808319d6481c0148fca810700a40418faf19d1020e7d7920700520de46404045a40e50c40104037808a00dc1228071148a01740389201048a484447a82111cc9011601b8029164e062c0514037805203e40418087149e2c9c5a8804509aa00a404880a127e63cec01b80a386e62cea050c04500520d8c1b28b3b006e2c0a048c029008a1b24376886d0f2621ac39e805d03763c049cd93cf06ca4c1c4c885430a922c0c5bc801d16ba08fc371853d12d611d41218a0b098612e4056888c810f011407c824501222c7c57b84d50db602440228b1f048a2bdc04180870e1e0da458d896d1642011426a86f310da1e4c435873d0482091c02e80a103764f3c98389910a86028c59440a1917a091402e80450dd6074c018805b01522caa048c083010e091402e80450dd60284387836306ca22cc57d8af909aa25b457e80910376074c018805b160e02a698f801c81231bcc436879310d61cf4120824700ba01149e793071322150c04880a3803a25ac14e853d01590286122805d008a03e4050921111ea3e5c0e984d500b6264400e40a1848a03e47329210810f091402280f91492291452084d50db5020e01481a5010629141b38245164d020e02280f90052020c5938b1f048a13549f9862d15ed020e0d2804501f200a404181bb010e135405093f306e62cec79d80dd06f22c52050c0830376021c1b9804509aa03e49f9805d048a091c2ed824111ea3974060801b060d021e07c80290d822d4431a805d048a176c57d80f516a61604050896281070114014867301062d4412286c91cca245a041c04509aa03e431293f280d7008409e80c0808b01ac0228b3906ea2c4a022c06b00ba006c0418245048e09040f58e5d03762c04313818b01f20114908408380522dc2035c06b27aa044c0c5923d10ca201ca158b5b01f20662035d23d10ce481c01486c100d62cec523824501e62be2035c02900d60dcc593406b848a48f443392070d8229340798b00802f03e409183c5002d01161b28026807b14946b980f8805300a4022803d0d7211c4237806b0c6608fc04181ee80d7028c043403d808a164c035803d142206aa051c18b0089020e04180a2810f0084035c913008b050491e8865106e201c02289490351011690386eb247a21940228eeb00d501160148087247a219441b90dd0e22272409c8044810f) (q (ReplayFast.packedGroup 6 0x1c7258af106ce018c37f881b1bc6003c6dd8a71003a11d42748007226a501a003c02b048a001c0149207186a0174003802b005e1c740938df91b42481c0108029069a002404c8c50801300bc91e886d0f2600ac004863300621c7400384d50a5e00cc00e8243047e04c42a1808d1112080c31d82f1023e065c0eb40338de621b43c98865103a201c018802f0e3a001c8dc854708ca044c02c4031800e00a40138379240e31d2017c007005e00a49038c34805f2a4c003402b806600bc0158009005200c401b8c1f19060d941b98c330f8214942094037805e001c014837906ea324464d4031806200ce017802b00522f12018c021005600dc014802f1b5a339c1bc8c7e805f001c038803900661bac0038009005e00c4010923d10d61cf4015803d17b645e45eb403d804200dc1b28c17198201ec65e4039806600e40038009005e0d9401384d50dd600c418d947b132200b6016801c807300cc3758007001200bc018802b007230941bc8bb28073001c0178021247a21ac39e8381034a45e45fb88f709aa057a019c0f90dd6001c004802f006200ac01f9210805f1bac015800700d6002491e88650e6218c4534801d00e203e42c0802f01a23002017c02b0d8216d401f873a805b105c02d84ac8057481c003402581b20202003c021001200e401580250c6216040038241048a00b49ea8aa70d12013a016c02d004a0904123800928f648f4432805d0d8200bc01e873a805f00ac0128245005a00bc91e886b0e7a00848bc8e7e805f2b843e99210805b00ac004802528f61c1c01c85810bee091491e886d0f26219c360870d0b0a1894016862d14ce01445fd402d97ce03cc5674025805600dc01c802d0052002402182430c66202c38386eb0e621c8411f80210bc20174017853b068650ac4ae811b019607441788dff000e4adc012402f92261502016c029247a219c00486c1005a18643198a611d0a1c8a016c029005648f443386c1005a05fc53092d10e4500b600480b1007100ae016803904860914004862f247a219440e870700521bac968802b003a0d0c489942b12ba046c2a089f90ab2044c6819085039e101424d885e805700e41a1802d001200ac3ce893b137d00ae0168039227a08fc1898243048a002431780210e0e00dc01486eb006600ac017858d101a1f7c13d80cb05520cd40aa84b2806700e489e8113047e090c12280290dd601fc74f80ff006650ac0e7407f8072008400488b9126100b601680430072017403f8008805b0024317803900ba1c1ca1c8e510a4a00b403fd47b00fb090403c87fe805b00e491e886710ca002401486c114c229f439d863b28562b2c980802c80f300bc0e98a0080df4f5439789e2807f3a441bc8c3e807301bc1a68037001201740108039048a01bc03c92a5007e062c041886b0e7a4794008824f1d22314c9838a7e80f301bc01c800928f601740638079004200dc360923d10d6219c39e80f30d762bb203cc039048a00846048a630c4a487c5d7406f8072091443c403f8bb6030201cc029186a062c01f806f01f24a94435873d0d9200a401c807906f20d9c3c6939b190501e68bc8cea8073296c01c406f80523f0a01fc029004231fc014802106f2339a01cc03f0052008401b86c1247a21940378acb0072093c572885717fd00e601b8039004201f2037c029004200dc01c92d1007e48440758ea6807f1b240148b9714f2389431682b4807300a436080f100fe2e5c81e8a78805b00a436080a317c5008601f8021005200b401c800900de101c0bf807925a2027203cc021007e3244037802d004200a401c912101f200fc004840702fe4844014859e80df008401f8087014201e403780a680f300fc0108009005a01e40148f2b006e02942a48090814b05fc0148db3022e2f8a050c03f0042002403c817f010e00a496880a12421028e0798acc810f00fc014802100121bac07c80cb0de62194403807902fe4fcc043803f00420024016807902fe324401486eb019603e4795854a80f306cc3438042808b161c50b403f804200a4004802d007201140c98079007e024411f80291cb6150c01480a50a92009c2e4921f01462b72052c0291992189490f8acd0147090c0984091805200840168f2b01221bbc436879301460de47f08c5e814700a47f08cc8812300b40108029280500fe0048079004200a401680390b0e1c1c3718475046200fc93b863b27823cba03cc009004200a40168587003a047401f807924ee18ec4448547280501e600e8079004200a404883791991024600e8079005200840168f2b001218cc2c3846706f2009c46a86ee80f300a4010802d1e560024319858718be1bbc23388d518e901160108029005a30d201fc587046a098c332893c805b0c4c01f8021005a481c021402d804200fc022817f005a00a4903818b252a29844d693f2808b00fc00485c30baa017201fc0090c6600b42c386e50e0e1afc230923d0042011407c803f0b0e1b9438386bf08fa524411f824311f100fe4318dab10ca2074014801d13f2140c202803f1c190116a4885870dca1c1c46f86be807f18ec869402d804201e2012d08107f24f22010c0090c620174122816f128e00fc122805d0012091ca3d863102de0904019805b0b3203bc16f8947075a4cc400d85a4802f0d0402a4009802e062c0228245005a) (ReplayFast.packedGroup 6 0xbc03f80311c520d940194039800a002c00b800d00720284020805a807300543978017145a296c00c803901c501060028015001600ec280872f01f2296c0618e291526034201dc01501c6296c00b80190e5e28b400680f3135600e6003865f05f1005e00a8a5b00de00540718a5b001a4f54089807d002a1cbc06180ad01622ab408480ae801b0054071801b09d200342ed80d5008251ca006c01514b6067400c80e308a20be2002c005001a02341b38050801b481c092400b869a0052002c00d0a6a1b14054801501861d3c3c3800500160174092801700c603643f0811d014650e402f4017848a002e00685350d8a030c0028071002e18c42c0873b110e002c0468173046e01441d6827706f2258c93d803b00ae18ec02e912f0145002e00b82470482005400685350d8a030c002803900961b4431885810e0e1cd440d80a900ba040455381c1022e02d407d8115083e025c00540398c62038c05489470482018200bc00d0d8a030c29a87250eba018c06c859a800b0024006800500c6030c03a40058186003436285350e4a1dbc00a80e3048a00140288379002e00ea002c0710012012c002827900a1005600a8091017204b403480cb007101a6034812d01ba030c00a80b300d604b405986c501861c8c3de8245013e018a035c06b019a1b14389879b0fed01a6098836b0d8a04b405980c31252321c3cf87d910aa20240608313000603ac1759025040a0d0ca158373013a0ddc2318329091227dc02586e500aa0cdc031824b11da09cc324800080bf0c4c11f82de802b01a412280630a020054021809b025a02cc06e83b901861c943ae90d500960dd4027805f01910056060920700d2091428080150182037406180b301721d3c3c3824500c611944a481f4802b02e4034813506e6005202fd49100bd00561dc8083001201a406180a701320304001808b0096435438f883d01ba1e1c3f080590029022e86b83a30dca17547bb408380d209140318f3d025a0372034c0c301d604b405980db0106018c28080c7011601ac01c83b900d2094c09180c8811704b404580cb86e600da045c0c3025a036c05980830a0203ac03180ef0e261e6c1b9808b10e5031e03d8103207a003a041c12d01b603ac061808300f6040c00780f1008e0b94065820b0f32037c85c8e3321ce389a041c12d01d6030c06b80db018e020c00185db0106000c04c80d30686010400a40d781b61b1408880cb81661cec3ec837324da00dc1058026818f0c9406040c3826e035c06588f50c5a014c09780c701c50166373810f0626090c061811f00b2463209bc629026b0914031412f86e601aa088c37300a503ee08a872081cf154407640c982da0022024c049019e244c07180c080930124097846d09c2039c82e8913045203242ea811081cf033c270912d01f6039c0c580da81cf033c270912d0166018c025857501f6032c411846d075a50a2064c12f01921384067846d271202cc74b83ad1d3203ec06b818b01b604740738110823b018c63d804a8223138474687191d2e0f1c489846d1c464172064c4e11d1a044438c80cf08da3a5c1e38e991226178492f905d0dc6052c0a3811d0192063409d409181220dcc028413182262574060412da40e0302094c63b0c8a101407a412580760de4028408b8116014a091c40521ae012a039c4cd00e504862698072823b13dc2af401d8a3a007208dc51f0039045e20b801c822b14f400e41118a760072087c4750039043631482088217120407c40f7817a03da042c633010901261678048821314bc4bb40d38a5e034a083c6c31c2104160d386a882034fec18d40ff9c7e214c34f885481fb131c33a40f59c1a012a043c08106f2010a033c02b06f200ca02cc1970039002602c800906e6021a003c00700cd018e003806281d3001c0744035800e00d2049c007012503ce0038e628093001c02440f1800e37ba077c0070209012e003804a81d7001c5a040e7800e271206ec0071add036e003852c81b3001c3da40d7800e393a068c00703a9033600385be8197001c60240c1800e4f6a05cc007280102de00392ec8167001c96c40b1800e2852057c00713d502b600389d28153001c51f40a7800e269a052c0071aed028e0038dbc8143001c633409d800e333a04dc007194502660038d3e8123001c6a6408d800e2bca043c0071a95020e0038c3a8103001c62c407f800e2dda03dc00717b901c60038c1080d7001c5e4405d800e379202dc00718f901660038cf680a7001c5da4051800e33e2027c007184d010e0038cc2807f001c4b8403d800e2e7a01dc007191d00e60038aaa806f001c54b4033800e2cba018c00716c500be0038b0a8057001c58c4029800e2a02010c00716ad003e0038ac6801b001c6cf4009800e003c006800919ed003e0039207133d00360038cf7001a0de401d8c8c8013001c6f980e3001a0914004400d800e267c00680210dca2752006c0070042018c007818b1c3e2bc4607800d00950086003818b1b3a1b140078e1f00362e1c0718c0f19ee0d9451d802100963bc40e98df28043001c1a6800f15e2038c60785d1048e026c0458f84801f001c5c380e3240e0d349a68c91191a16240334009800e2bc41b38e4b00c6014c3c486c31bc6003c6dd80091b3a03ec2708c0f0426022c493801d075a062496e8e128013))) (q (ReplayFast.packedGroup 5 0x1dc8fe85dd09e6002c3034007801209140028009017a0bf41818e47000e3c4a004c005001e3084026800908a9003e00280090b4e003c2f1872b0fd200140048c35019e181c64480730aea03e4600802308c60e2a007c0050012125c7d190748013001461a82fd1912003c2eb85df1842004c3038095049e242400a80170a86159c07080e51c8e1f6c00440179c42085461c4015800a175c61091e509ce177c00a92b7017d005600285d705fa47940248c0109ce507c1fd83b920d1004e0028c35001e175c61085751912033c0558c00801f00149b886071912033c2798c010017131c84040098ab630e2003c2e705ca0892002c007000a244c06040078316001600a80e30016001433980070682004c02a804b0c8a002436280e91db63b5c03d94c9110a0b9c7604009800a001c00a80e30682004c02a804b0c8a1b4418993d50016002406880f901861cec96f81e710aa150c38e867905c20e340a981c31d3a0a040074013802a002c003800906260d0400280f901a2018c083804b287627ca003c00b001200140098501000e00f401489730055001e1bc80068027004c02580150016001433980e300320d3400d84ad02de1c6c16c8bce802700143228007000a03e4005801306f200f404083650d8a401a009c00706f200aa007c0b700390036062912a801300541a6821b024e2a4c00988770719001e0138005001a002431f80430d8a03e400580c3002e215439d80d1000a003400480f9001e002c0299219000e018a00bc00b00a6001401982e7018619ea003c033002a038c1a69207009e4334003400f800a03e400680090c7e010c07e809c801b010c002800b001a00cc01f8053001e04040138405005a49040328820801f002c6488014801b010c362800b000a00dc019897300a5002e00580670016008400a93d5048a044c031942b0062118c086400b801a001400a8017048a018c9ea8113047e50e40078009010a18cc085800b000a030c1dc889110aa38fa007c005048a3f64031400d800a0914031800d1fb20022006c017001a001400a93d5287208fc0568633001603e4021824500c6030c02380ff1dc615242a38367014a0164007400b8e0e19140058035009618340474017810e00bc1bc80050ce60914031809f107a1e1c41a8759106e00bc6a2804b004e005c3f0863b0126011404e402f848a018c1dc809f107a20dc3bb8855000a00bc004805b0c66429c0948e3e805f02044228004802f215400280c30ced00361228500801718ec32280f4800b0014005801501c6296c00b801900f2003412082470c290036002800b0076003407c80150e5e296c06185010072) (q (ReplayFast.packedGroup 3 0x240d3833700060c94770814d240e033c207814909e605140cd80f9020a1c6c38a871d00da3b7c1168edd04a24d1405d82bd119e00340958f1b21d61d6c10e8a1f1e2e046c18b801f0016003c0088013000241448068ff7004a062404440018002403a009d0710002402a008c3dd0231003e9168185136a041a005c0ed01ce40fc83f8d95098e3782004c0052072000a003c00505fa002400580070dba03dc2e7857f279239d42e04007800a002405e9465000a32240678c0105fa0024005800f0242001c8f280050022507c13684eb1f46413a007c005017a09142ee8b45060647949e4400b800a033c60080091912) (ReplayFast.packedGroup 0 0xa0d440028133000a001c0018b45000a001c18986e10672)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38290 : (runProg 6 (evenMask 217) (s38290,get4 s38290 0) p38290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h82 h84 h90 h93 h94 h99 h102 h104 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38290 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,Z7384,(R u1 Z4 1)⟩,⟨(R Z754 u95 95),(R Z4650 u112 112),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u104 Z1863 104),Z5299,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2746,Z5960,Z2746,Z2746⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3879,(R (R Z7764 u28 28) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,Z4964,Z1049,Z1049⟩,⟨Z2136,Z5495,Z2136,Z2136⟩,⟨Z2909,(R Z6288 u52 52),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z418 65),Z4247,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R (R Z5066 u84 84) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2313,(R Z5591 u112 112),Z2313,Z2313⟩,⟨(R Z3120 u122 122),(R Z6712 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z597 76),Z4434,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1606,(R Z5184 u84 84),Z1606,Z1606⟩,⟨(R u121 Z2538 121),Z5766,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3451,(R Z6997 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,(R Z7578 u28 28),(R u65 Z25 65)⟩,⟨Z811,Z4683,Z811,Z811⟩,⟨Z1923,(R Z5426 u93 93),Z1923,Z1923⟩,⟨(R u62 Z2781 62),Z6032,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4096 u112 112),(R Z7852 u52 52),(R u7 Z304 7)⟩,⟨(R Z1098 u18 18),(R Z4984 u112 112),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2191,(R Z5518 u93 93),Z2191,Z2191⟩,⟨(R u57 Z2940 57),(R Z6409 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z473,(R Z4343 u112 112),Z473,Z473⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5106 u84 84) u93 93),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2346,Z5619,Z2346,Z2346⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6847 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4459,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1692 65),(R Z5222 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u82 Z2599 82),Z5790,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3510,(R Z7058 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R (R Z7650 u28 28) u52 52),(R u1 Z44 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z4904 u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u7 Z1996 7),Z5446,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2828,Z6100,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z328 71),(R Z4139 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5016,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2240 u99 99),(R Z5548 u93 93),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6493 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z519,(R Z4376 u93 93),Z519,Z519⟩,⟨(R u90 Z1421 90),(R Z5125 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2396 u102 102) u112 112),Z5639,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3351,Z6911,Z3351,Z3351⟩⟩,⟨⟨Z678,Z4566,Z678,Z678⟩,⟨Z1741,Z5241,Z1741,Z1741⟩,⟨(R Z2660 u99 99),(R Z5818 u112 112),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3550,Z7247,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R Z7728 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z4931,Z961,Z961⟩,⟨Z2083,Z5476,Z2083,Z2083⟩,⟨Z2858,Z6212,Z2858,Z2858⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4197 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1182,(R Z5039 u112 112),Z1182,Z1182⟩,⟨Z2270,(R (R Z5568 u93 93) u112 112),Z2270,Z2270⟩,⟨(R u121 Z3048 121),Z6616,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4404 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1472 u61 61),(R Z5162 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2452 u112 112) u127 127),Z5676,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3390,Z6959,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),Z4603,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z5278 u112 112),Z1788,Z1788⟩,⟨(R Z2714 u84 84),(R Z5843 u112 112),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3620,Z7303,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R Z7442 u52 52),(R u1 Z12 1)⟩,⟨Z773,(R Z4658 u112 112),Z773,Z773⟩,⟨(R u38 Z1876 38),Z5304,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2758,Z5980,Z2758,Z2758⟩⟩,⟨⟨(R u38 Z265 38),Z3883,(R (R Z7768 u28 28) u52 52),(R u38 Z265 38)⟩,⟨(R Z1070 u93 93),(R Z4970 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2161,Z5500,Z2161,Z2161⟩,⟨Z2913,Z6305,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z427 65),(R Z4316 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1234 u84 84),(R Z5070 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2320 u61 61),Z5595,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6769 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z609,Z4439,Z609,Z609⟩,⟨Z1651,(R Z5190 u84 84),Z1651,Z1651⟩,⟨(R u121 Z2547 121),(R Z5771 u112 112),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3458,Z7012,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R (R Z7590 u28 28) u99 99),(R u65 Z29 65)⟩,⟨(R u1 Z828 1),Z4695,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u38 Z1943 38),Z5431,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6044,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4108,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u82 Z1103 82),Z4988,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2207,(R Z5524 u93 93),Z2207,Z2207⟩,⟨(R (R u57 Z2948 57) u61 61),Z6428,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z479 76),Z4350,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u31 Z1358 31),(R (R Z5110 u84 84) u93 93),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u62 Z2354 62),Z5623,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6888,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,Z4474,Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5227 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,(R Z5798 u112 112),Z2629,Z2629⟩,⟨Z3519,Z7114,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R Z7676 u52 52),(R u65 Z65 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z4911 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5451,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u63 Z2833 63),Z6120,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4154 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5021,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2244,(R Z5553 u93 93),Z2244,Z2244⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6520,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4386 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1427,(R Z5136 u84 84),Z1427,Z1427⟩,⟨(R u63 Z2407 63),Z5647,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3357,Z6919,Z3357,Z3357⟩⟩,⟨⟨Z683,Z4571,Z683,Z683⟩,⟨Z1754,Z5245,Z1754,Z1754⟩,⟨(R Z2664 u99 99),Z5823,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3593,(R Z7256 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3861,(R Z7744 u28 28),(R Z162 u12 12)⟩,⟨(R Z968 u84 84),Z4935,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2097 57),(R Z5481 u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2873 u127 127),Z6232,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4202,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,Z5044,Z1197,Z1197⟩,⟨(R u76 Z2277 76),(R Z5573 u93 93),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3069 u127 127),(R Z6641 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4411 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 Z1515 62),(R Z5167 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2467,(R Z5691 u112 112),Z2467,Z2467⟩,⟨Z3415,(R Z6972 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),Z4615,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,(R Z5285 u112 112),Z1820,Z1820⟩,⟨(R Z2718 u84 84),Z5855,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3645,Z7339,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R (R Z7451 u28 28) u52 52),(R u1 Z16 1)⟩,⟨(R Z783 u12 12),(R Z4666 u112 112),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1897,Z5310,Z1897,Z1897⟩,⟨Z2767,(R Z6004 u99 99),Z2767,Z2767⟩⟩,⟨⟨Z290,Z4064,(R Z7822 u99 99),Z290⟩,⟨(R Z1075 u93 93),(R Z4974 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2177,(R Z5509 u93 93),Z2177,Z2177⟩,⟨(R u104 Z2921 104),Z6328,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨Z436,Z4322,Z436,Z436⟩,⟨(R u57 Z1254 57),(R Z5094 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2330,(R Z5610 u112 112),Z2330,Z2330⟩,⟨(R u62 Z3193 62),(R Z6816 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z623,(R Z4444 u112 112),Z623,Z623⟩,⟨(R (R Z1655 u94 94) u95 95),Z5212,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2556,Z5776,Z2556,Z2556⟩,⟨Z3472,Z7023,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R (R Z7595 u28 28) u52 52),(R u65 Z33 65)⟩,⟨(R u82 (R u65 Z845 65) 82),Z4702,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5436 u112 112),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u126 Z2803 126),Z6060,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4116,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1112,(R Z4995 u112 112),Z1112,Z1112⟩,⟨Z2215,(R Z5529 u93 93),Z2215,Z2215⟩,⟨(R u121 Z2957 121),Z6448,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4362,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1376,(R Z5115 u84 84),Z1376,Z1376⟩,⟨(R u62 (R u38 Z2362 38) 62),Z5628,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R (R Z3315 u112 112) u127 127),Z6893,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨Z660,Z4495,Z660,Z660⟩,⟨(R u38 Z1723 38),(R Z5231 u93 93),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2637 u52 52),Z5803,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3528,Z7173,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3823,(R Z7693 u28 28),(R u82 (R u65 Z69 65) 82)⟩,⟨Z938,(R Z4918 u84 84),Z938,Z938⟩,⟨(R u104 Z2062 104),Z5467,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2838,Z6160,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z336 7),(R Z4171 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5029 u112 112),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2250,(R (R Z5559 u93 93) u112 112),Z2250,Z2250⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6532,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z545,(R Z4392 u93 93),Z545,Z545⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5151 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 Z2413 63),Z5664,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3375,Z6926,Z3375,Z3375⟩⟩,⟨⟨Z693,Z4583,Z693,Z693⟩,⟨(R Z1761 u102 102),Z5269,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2695,Z5828,Z2695,Z2695⟩,⟨Z3609,(R Z7277 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3866,(R (R Z7750 u28 28) u99 99),(R u76 Z185 76)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z4956,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u121 Z2117 121),Z5485,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2877 u127 127),Z6252,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4227 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1205,Z5052,Z1205,Z1205⟩,⟨(R u76 Z2284 76),(R Z5578 u93 93),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6660,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4416 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u31 Z1555 31),(R (R Z5172 u84 84) u112 112),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R (R Z2480 u40 40) u64 64),Z5756,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3427,Z6978,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),Z4627,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5289,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2731,Z5866,Z2731,Z2731⟩,⟨Z3656,(R Z7343 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R Z7488 u52 52),(R u65 Z20 65)⟩,⟨(R u76 Z795 76),Z4675,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1919 u102 102),(R Z5422 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2772,Z6020,Z2772,Z2772⟩⟩,⟨⟨(R Z297 u102 102),Z4082,Z7839,(R Z297 u102 102)⟩,⟨Z1084,Z4979,Z1084,Z1084⟩,⟨(R Z2186 u122 122),(R (R Z5514 u93 93) u112 112),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2926,(R Z6344 u52 52),Z2926,Z2926⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4336,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u121 Z1276 121),(R Z5100 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,Z5614,Z2339,Z2339⟩,⟨(R u126 Z3198 126),(R Z6842 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z638,Z4451,Z638,Z638⟩,⟨(R u1 Z1663 1),Z5217,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2584 u18 18) u52 52),Z5781,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3503,(R Z7032 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R Z7630 u52 52),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z4715,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),Z5440,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),Z6088,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4132 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u82 Z1121 82),Z5012,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2236 u99 99),(R (R Z5544 u93 93) u112 112),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z2961 121),Z6472,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R Z4371 u93 93),Z493,Z493⟩,⟨(R Z1390 u95 95),(R (R Z5120 u84 84) u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z5633 u112 112),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩,⟨⟨Z667,Z4557,Z667,Z667⟩,⟨(R u38 Z1729 38),Z5237,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2644,Z5808,Z2644,Z2644⟩,⟨Z3534,(R Z7217 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,(R Z7705 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z4925,Z943,Z943⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5471,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2852,Z6184,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z342 7),(R Z4182 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5033,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2259,(R Z5563 u93 93),Z2259,Z2259⟩,⟨(R u57 Z3033 57),(R (R Z6564 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4396 u93 93) u112 112),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u31 Z1450 31),(R Z5157 u84 84),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R (R Z2448 u112 112) u127 127),Z5669,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3384,Z6931,Z3384,Z3384⟩⟩,⟨⟨(R Z702 u94 94),Z4598,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1771,Z5273,Z1771,Z1771⟩,⟨Z2703,(R Z5838 u112 112),Z2703,Z2703⟩,⟨Z3615,Z7291,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R Z7755 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z4960,Z1032,Z1032⟩,⟨(R u121 Z2125 121),(R Z5490 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6272,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4235,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1217,(R Z5060 u84 84),Z1217,Z1217⟩,⟨Z2297,(R Z5584 u93 93),Z2297,Z2297⟩,⟨Z3115,Z6672,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z593 76),Z4424,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5178 u84 84),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u57 Z2518 57),(R Z5761 u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3443,Z6986,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z740 71),Z4636,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1859,(R Z5294 u112 112),Z1859,Z1859⟩,⟨(R Z2741 u61 61),Z5906,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3671,(R Z7359 u28 28),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3679,(R Z7393 u52 52),(R u1 Z5 1)⟩,⟨Z758,(R Z4651 u112 112),Z758,Z758⟩,⟨(R Z1868 u99 99),Z5300,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2748,Z5964,Z2748,Z2748⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3880,(R Z7765 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R Z4966 u93 93),Z1053,Z1053⟩,⟨Z2151,Z5496,Z2151,Z2151⟩,⟨(R u104 Z2910 104),Z6292,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u65 Z421 65),Z4248,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1230 u84 84),(R Z5067 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2316 u61 61),Z5592,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3121 u122 122),Z6713,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z598 76),Z4435,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u31 Z1614 31),(R Z5185 u84 84),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u121 Z2541 121),(R Z5768 u112 112),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3452,(R Z6998 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,Z7582,(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4684,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1931 38),(R Z5427 u93 93),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 Z2783 62),Z6036,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4099,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1099 u18 18),Z4985,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2194,(R Z5519 u93 93),Z2194,Z2194⟩,⟨(R u57 Z2945 57),(R Z6412 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4344 u112 112),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5107 u84 84) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2347,Z5620,Z2347,Z2347⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6884,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R Z651 u93 93),Z4462,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),(R Z5223 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u82 Z2602 82),Z5794,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3512,Z7064,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R Z7651 u28 28),(R u65 Z62 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z4906 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u7 Z1997 7),(R Z5447 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2829,Z6104,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z329 71),(R Z4140 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5017,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2241 u99 99),(R Z5549 u93 93),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6496 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4382 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5128 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2401,Z5641,Z2401,Z2401⟩,⟨Z3352,Z6914,Z3352,Z3352⟩⟩,⟨⟨Z679,Z4567,Z679,Z679⟩,⟨Z1746,Z5242,Z1746,Z1746⟩,⟨Z2661,(R Z5819 u112 112),Z2661,Z2661⟩,⟨Z3572,(R Z7253 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R Z7732 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),Z4932,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2086 57),Z5477,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2863,Z6220,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z365 71),(R Z4199 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1187,(R Z5040 u112 112),Z1187,Z1187⟩,⟨Z2271,(R (R Z5569 u93 93) u112 112),Z2271,Z2271⟩,⟨(R u121 Z3058 121),Z6620,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4405 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 Z1504 62),(R Z5163 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2453 u127 127),Z5678,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3405,(R Z6961 u28 28),Z3405,Z3405⟩⟩,⟨⟨(R u7 Z710 7),Z4610,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1789,Z5279,Z1789,Z1789⟩,⟨(R Z2715 u84 84),(R Z5848 u112 112),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3633,(R Z7305 u52 52),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,(R (R Z7446 u28 28) u99 99),(R u1 Z13 1)⟩,⟨Z774,(R Z4660 u112 112),Z774,Z774⟩,⟨(R u38 Z1877 38),Z5305,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z2761,Z5984,Z2761,Z2761⟩⟩,⟨⟨(R u38 Z267 38),Z3884,Z7804,(R u38 Z267 38)⟩,⟨Z1072,(R Z4971 u93 93),Z1072,Z1072⟩,⟨Z2162,Z5501,Z2162,Z2162⟩,⟨(R u104 Z2914 104),Z6308,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z428 65),Z4318,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5071 u84 84),Z1235,Z1235⟩,⟨(R Z2321 u61 61),Z5596,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u62 Z3190 62),Z6789,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z618,Z4440,Z618,Z618⟩,⟨Z1652,(R Z5208 u93 93),Z1652,Z1652⟩,⟨(R u121 Z2548 121),(R Z5772 u112 112),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3469,(R Z7016 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7591 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z830 1),Z4696,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5433,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u62 Z2790 62),Z6052,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4111,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,Z4989,Z1105,Z1105⟩,⟨Z2210,(R (R Z5525 u93 93) u112 112),Z2210,Z2210⟩,⟨(R u121 Z2954 121),Z6440,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4352,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1365 u28 28),(R (R Z5111 u84 84) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z5625 u112 112),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R u126 Z3301 126),Z6889,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z655,Z4478,Z655,Z655⟩,⟨(R Z1706 u99 99),(R (R Z5228 u93 93) u112 112),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2632,(R Z5799 u112 112),Z2632,Z2632⟩,⟨Z3521,(R Z7133 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R Z7685 u52 52),(R u65 Z66 65)⟩,⟨Z917,(R Z4913 u84 84),Z917,Z917⟩,⟨(R u71 Z2018 71),Z5452,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2834 63),Z6124,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4163 u84 84) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z5022 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,(R Z5554 u93 93),Z2245,Z2245⟩,⟨(R u57 Z3020 57),Z6521,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4387 u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u76 Z1430 76),(R Z5148 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2408,Z5648,Z2408,Z2408⟩,⟨Z3359,Z6920,Z3359,Z3359⟩⟩,⟨⟨Z687,Z4576,Z687,Z687⟩,⟨Z1758,(R Z5251 u112 112),Z1758,Z1758⟩,⟨(R Z2665 u99 99),Z5824,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3595,(R Z7270 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3862,(R Z7745 u28 28),(R Z163 u12 12)⟩,⟨Z969,(R Z4952 u93 93),Z969,Z969⟩,⟨(R u57 Z2099 57),Z5482,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2874,Z6236,Z2874,Z2874⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4203,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1200,Z5045,Z1200,Z1200⟩,⟨(R u76 Z2278 76),(R Z5574 u93 93),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3071,(R Z6644 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z586 76),(R Z4412 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 Z1516 62),(R Z5168 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5695,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3422,Z6974,Z3422,Z3422⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4616,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1822,Z5286,Z1822,Z1822⟩,⟨Z2719,Z5857,Z2719,Z2719⟩,⟨Z3647,Z7340,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R Z7452 u28 28),(R u1 Z17 1)⟩,⟨(R u76 Z785 76),(R Z4667 u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1908,(R Z5418 u93 93),Z1908,Z1908⟩,⟨Z2769,Z6008,Z2769,Z2769⟩⟩,⟨⟨Z294,(R Z4067 u93 93),(R Z7831 u99 99),Z294⟩,⟨Z1076,(R Z4975 u93 93),Z1076,Z1076⟩,⟨Z2180,(R Z5511 u93 93),Z2180,Z2180⟩,⟨Z2922,Z6336,Z2922,Z2922⟩⟩,⟨⟨Z440,Z4330,Z440,Z440⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5095 u84 84) u112 112),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2332,Z5611,Z2332,Z2332⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6829 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z625,Z4446,Z625,Z625⟩,⟨(R (R Z1656 u94 94) u95 95),Z5214,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2560,Z5777,Z2560,Z2560⟩,⟨Z3498,Z7024,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R Z7596 u28 28),(R u65 Z34 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4703,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u38 Z1949 38),Z5437,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u126 Z2807 126),(R Z6061 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4124 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u82 Z1114 82),Z4996,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2221,(R Z5530 u93 93),Z2221,Z2221⟩,⟨(R u121 Z2958 121),Z6452,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z484,Z4363,Z484,Z484⟩,⟨Z1387,(R Z5117 u84 84),Z1387,Z1387⟩,⟨(R u62 Z2364 62),Z5629,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3318,(R Z6894 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z661,Z4506,Z661,Z661⟩,⟨(R u38 Z1724 38),(R Z5232 u93 93),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2638 u52 52),Z5804,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3530,(R Z7186 u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R Z7694 u28 28),(R u65 Z70 65)⟩,⟨Z940,Z4922,Z940,Z940⟩,⟨(R u104 Z2075 104),Z5468,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z2839 63),Z6168,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4172 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5030,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,(R Z5560 u93 93),Z2253,Z2253⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6548 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4393 u93 93) u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1439 76),(R Z5153 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2415 63),(R Z5665 u112 112),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3376,Z6928,Z3376,Z3376⟩⟩,⟨⟨Z696,Z4584,Z696,Z696⟩,⟨Z1762,(R Z5270 u112 112),Z1762,Z1762⟩,⟨Z2697,Z5829,Z2697,Z2697⟩,⟨Z3610,(R Z7288 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3868,(R (R Z7751 u28 28) u99 99),(R Z190 u84 84)⟩,⟨(R (R Z995 u28 28) u52 52),Z4957,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z5486,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,(R Z6256 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),Z4231,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1206,Z5054,Z1206,Z1206⟩,⟨(R u76 Z2288 76),(R Z5579 u93 93),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6661,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),Z4421,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z5173 u84 84) u112 112),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2507,Z5757,Z2507,Z2507⟩,⟨Z3428,Z6979,Z3428,Z3428⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4628,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u104 Z1855 104),Z5290,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2735,Z5869,Z2735,Z2735⟩,⟨Z3661,(R Z7354 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z7567,(R u65 Z21 65)⟩,⟨(R u76 Z796 76),Z4676,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1920 u102 102),(R Z5423 u93 93),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 Z2774 62),(R Z6024 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z298 u102 102),Z4084,(R Z7840 u52 52),(R Z298 u102 102)⟩,⟨Z1086,Z4981,Z1086,Z1086⟩,⟨(R Z2187 u122 122),(R Z5515 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2935 57),Z6348,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4337,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u121 Z1277 121),(R (R Z5102 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2342,Z5615,Z2342,Z2342⟩,⟨(R u126 Z3201 126),(R Z6844 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4455,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1666 1),Z5218,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2586 u18 18) u52 52),Z5783,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3505,Z7033,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R Z7633 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z4716,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),Z5441,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z6089,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4135 u84 84) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u94 94),Z5013,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2237 u99 99),(R Z5545 u93 93),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z2962 121),Z6484,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4372 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1391,(R Z5121 u84 84),Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R Z5634 u112 112),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3328,(R Z6899 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z669,Z4559,Z669,Z669⟩,⟨(R u38 Z1730 38),Z5238,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2646,Z5812,Z2646,Z2646⟩,⟨Z3545,(R Z7225 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,Z7708,(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z4927,Z954,Z954⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5473,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2854,Z6188,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z361 71),(R Z4184 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5034,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2264 u12 12),(R Z5564 u93 93),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u57 Z3034 57),(R Z6565 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4399 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u31 Z1458 31),(R (R Z5158 u84 84) u112 112),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R Z2449 u112 112),Z5670,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3385,Z6940,Z3385,Z3385⟩⟩,⟨⟨(R Z703 u94 94),Z4599,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1773,Z5274,Z1773,Z1773⟩,⟨Z2704,(R Z5839 u112 112),Z2704,Z2704⟩,⟨Z3616,(R Z7292 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3876,(R Z7756 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z4961,Z1044,Z1044⟩,⟨(R u121 Z2126 121),(R Z5491 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2902 u40 40) u64 64),Z6280,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4240,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1223,(R Z5063 u84 84),Z1223,Z1223⟩,⟨Z2304,Z5588,Z2304,Z2304⟩,⟨Z3117,(R Z6704 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z594 76),Z4429,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5179 u84 84),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u57 Z2521 57),Z5762,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3445,(R Z6990 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),Z4641,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1860,(R Z5295 u112 112),Z1860,Z1860⟩,⟨(R Z2743 u61 61),Z5942,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3672,(R (R Z7360 u28 28) u52 52),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R Z7413 u28 28),(R u1 Z6 1)⟩,⟨Z761,(R Z4654 u112 112),Z761,Z761⟩,⟨Z1871,Z5301,Z1871,Z1871⟩,⟨Z2755,Z5968,Z2755,Z2755⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,(R (R Z7766 u28 28) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1056,(R Z4967 u93 93),Z1056,Z1056⟩,⟨Z2157,Z5497,Z2157,Z2157⟩,⟨Z2911,Z6300,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z422 65),(R Z4314 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1231 u84 84),(R Z5068 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2318 u61 61),Z5593,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3123 u122 122),Z6719,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z599,Z4436,Z599,Z599⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5187 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2542 121),(R Z5769 u112 112),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3455,(R (R Z6999 u28 28) u52 52),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,Z7587,(R u65 Z27 65)⟩,⟨(R u1 Z825 1),Z4687,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u38 Z1934 38),(R Z5428 u93 93),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6040,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4100,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1101 u18 18),Z4986,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2196,(R Z5522 u93 93),Z2196,Z2196⟩,⟨(R u57 Z2946 57),Z6420,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4347,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1341,(R (R (R Z5108 u84 84) u93 93) u112 112),Z1341,Z1341⟩,⟨Z2348,Z5621,Z2348,Z2348⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6885,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z652,Z4463,Z652,Z652⟩,⟨(R u65 Z1695 65),(R Z5225 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u122 122),(R Z5796 u112 112),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3515,(R Z7097 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,Z7663,(R u65 Z63 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z4907 u84 84) u93 93),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5448,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u63 Z2830 63),Z6108,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4142 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5018,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R Z5551 u93 93),Z2242,Z2242⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6508 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4383 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u90 Z1424 90),(R Z5132 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2402,Z5643,Z2402,Z2402⟩,⟨Z3353,Z6916,Z3353,Z3353⟩⟩,⟨⟨Z680,Z4568,Z680,Z680⟩,⟨Z1752,Z5243,Z1752,Z1752⟩,⟨(R Z2662 u99 99),(R Z5820 u112 112),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3589,(R Z7254 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3859,(R (R Z7741 u28 28) u99 99),Z141⟩,⟨(R Z966 u84 84),Z4933,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2089 57),Z5478,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2864,Z6224,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z366 71),(R Z4200 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1193,Z5042,Z1193,Z1193⟩,⟨(R u76 Z2272 76),(R (R Z5570 u93 93) u112 112),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3059 121),Z6628,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4407 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 Z1509 62),(R (R Z5165 u84 84) u112 112),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2455,(R Z5680 u112 112),Z2455,Z2455⟩,⟨Z3412,Z6965,Z3412,Z3412⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4612,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1791,Z5280,Z1791,Z1791⟩,⟨(R Z2716 u84 84),(R Z5850 u112 112),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3642,(R Z7322 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,(R Z7449 u28 28),(R u1 Z14 1)⟩,⟨(R Z779 u12 12),(R Z4662 u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u38 Z1879 38),Z5307,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2764,Z5988,Z2764,Z2764⟩⟩,⟨⟨Z268,Z3885,(R Z7813 u52 52),Z268⟩,⟨(R Z1073 u93 93),(R (R Z4972 u93 93) u112 112),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2164,Z5504,Z2164,Z2164⟩,⟨(R u104 Z2916 104),Z6320,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u65 Z430 65),Z4319,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R Z5088 u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2323,Z5608,Z2323,Z2323⟩,⟨(R u62 Z3191 62),(R Z6791 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z620,(R Z4442 u112 112),Z620,Z620⟩,⟨(R (R Z1653 u94 94) u95 95),Z5209,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u121 Z2550 121),Z5774,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3470,(R Z7019 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7593 u28 28),(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4699,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R u38 Z1946 38) u40 40),Z5434,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6056,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4114,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1106,Z4992,Z1106,Z1106⟩,⟨Z2212,(R Z5526 u93 93),Z2212,Z2212⟩,⟨(R u121 Z2955 121),(R Z6441 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4356,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1369,(R (R Z5112 u84 84) u93 93),Z1369,Z1369⟩,⟨(R u62 Z2358 62),Z5626,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3303 126),Z6890,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z657,(R Z4486 u112 112),Z657,Z657⟩,⟨Z1712,(R Z5229 u93 93),Z1712,Z1712⟩,⟨(R Z2634 u52 52),(R Z5800 u112 112),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3522,(R Z7168 u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3808,(R Z7687 u52 52),(R u82 (R u65 Z67 65) 82)⟩,⟨Z919,(R (R Z4914 u84 84) u112 112),Z919,Z919⟩,⟨(R u71 Z2019 71),Z5465,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2836 63),Z6128,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z334,(R Z4167 u84 84),Z334,Z334⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5023,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2247,(R Z5556 u93 93),Z2247,Z2247⟩,⟨(R u57 Z3021 57),Z6524,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4388 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5149 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2409 63),Z5650,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3372,(R Z6922 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z689,Z4580,Z689,Z689⟩,⟨(R Z1759 u102 102),Z5254,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2693,Z5825,Z2693,Z2693⟩,⟨Z3596,(R Z7275 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z164,Z3863,(R (R Z7746 u28 28) u52 52),Z164⟩,⟨Z976,Z4953,Z976,Z976⟩,⟨(R u121 Z2112 121),Z5483,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2875 u127 127),Z6244,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4214,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1201,Z5048,Z1201,Z1201⟩,⟨Z2282,(R Z5575 u93 93),Z2282,Z2282⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6648 u52 52) u99 99),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4414 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1520 62),(R Z5169 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2477 u64 64),(R Z5754 u112 112),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3424,(R Z6975 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),(R Z4624 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,Z5287,Z1827,Z1827⟩,⟨Z2722,Z5860,Z2722,Z2722⟩,⟨Z3649,(R Z7341 u52 52),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R (R Z7472 u52 52) u99 99),(R u1 Z18 1)⟩,⟨Z787,(R Z4668 u112 112),Z787,Z787⟩,⟨Z1911,(R Z5419 u93 93),Z1911,Z1911⟩,⟨Z2770,Z6016,Z2770,Z2770⟩⟩,⟨⟨(R Z295 u102 102),(R Z4068 u93 93),(R (R Z7832 u52 52) u99 99),(R Z295 u102 102)⟩,⟨Z1078,(R Z4976 u93 93),Z1078,Z1078⟩,⟨(R Z2183 u122 122),(R Z5512 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u104 Z2923 104),Z6337,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4332,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5096 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2334,Z5612,Z2334,Z2334⟩,⟨(R u126 Z3195 126),(R Z6840 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z629,Z4447,Z629,Z629⟩,⟨(R Z1658 u94 94),(R Z5215 u112 112),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2581 u52 52),Z5779,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3500,(R Z7025 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R (R Z7616 u52 52) u99 99),Z35⟩,⟨(R u65 Z849 65),Z4704,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5438,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u126 Z2809 126),(R Z6076 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4130 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u82 Z1115 82),Z4998,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2222,(R Z5542 u93 93),Z2222,Z2222⟩,⟨(R u121 Z2959 121),(R Z6456 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4364,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1388 u95 95),(R Z5118 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z5630,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩,⟨⟨Z663,Z4554,Z663,Z663⟩,⟨Z1726,(R Z5233 u93 93),Z1726,Z1726⟩,⟨Z2640,Z5805,Z2640,Z2640⟩,⟨Z3531,Z7198,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3827,(R (R Z7695 u28 28) u52 52),(R u82 (R u65 Z71 65) 82)⟩,⟨Z941,(R Z4923 u93 93),Z941,Z941⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z5469,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u63 Z2842 63),Z6172,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4176 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z5031,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,(R Z5561 u93 93),Z2254,Z2254⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6560 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4394 u93 93) u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u31 Z1448 31),(R Z5154 u84 84),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨Z2438,Z5666,Z2438,Z2438⟩,⟨Z3378,Z6929,Z3378,Z3378⟩⟩,⟨⟨(R Z699 u94 94),(R Z4594 u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1763 u102 102),Z5271,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2698,Z5832,Z2698,Z2698⟩,⟨Z3611,Z7289,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z194,Z3873,(R (R (R Z7752 u28 28) u52 52) u99 99),Z194⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z4958,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u121 Z2121 121),(R Z5488 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2882,Z6264,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z398 1),Z4232,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1207,(R Z5058 u84 84),Z1207,Z1207⟩,⟨(R Z2289 u112 112),(R Z5581 u93 93),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3104,Z6664,Z3104,Z3104⟩⟩,⟨⟨(R u76 Z591 76),Z4422,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z5175 u84 84) u112 112),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u57 Z2509 57),Z5758,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3430,Z6981,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z733 71),Z4630,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 Z1856 104),(R Z5292 u112 112),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2738,Z5874,Z2738,Z2738⟩,⟨Z3663,(R Z7356 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R Z7568 u28 28),(R u65 Z22 65)⟩,⟨(R u76 Z801 76),Z4679,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1921 u102 102),(R (R Z5424 u93 93) u112 112),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 Z2777 62),Z6028,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4086,(R Z7849 u52 52),(R u7 Z302 7)⟩,⟨Z1090,Z4982,Z1090,Z1090⟩,⟨(R Z2188 u122 122),(R Z5516 u93 93),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2937 57),Z6404,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4340,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5103 u84 84) u93 93),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2344,Z5617,Z2344,Z2344⟩,⟨(R u126 Z3202 126),(R Z6845 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z647,Z4456,Z647,Z647⟩,⟨(R u1 Z1672 1),Z5219,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u82 Z2590 82),Z5784,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3506,Z7035,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R Z7648 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4723,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),Z5444,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2826,Z6092,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4136 u84 84) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R Z5014 u112 112),Z1129,Z1129⟩,⟨Z2238,(R Z5546 u93 93),Z2238,Z2238⟩,⟨(R u121 Z2963 121),(R Z6488 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4374 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1392 u95 95),(R Z5123 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2384 126),(R Z5635 u112 112),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3335,Z6900,Z3335,Z3335⟩⟩,⟨⟨Z676,(R Z4562 u112 112),Z676,Z676⟩,⟨Z1736,Z5239,Z1736,Z1736⟩,⟨Z2648,Z5814,Z2648,Z2648⟩,⟨Z3546,(R Z7236 u52 52),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R Z7714 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z956,Z4929,Z956,Z956⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5474 u112 112),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z2855,Z6192,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z362 71),Z4195,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5036 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2266 u12 12),(R (R Z5566 u93 93) u112 112),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u121 Z3046 121),(R Z6568 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4400 u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u31 Z1459 31),(R Z5159 u84 84),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R (R Z2450 u112 112) u127 127),Z5672,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3386,(R Z6944 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R Z704 u94 94),Z4600,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1782,Z5275,Z1782,Z1782⟩,⟨Z2706,(R Z5840 u112 112),Z2706,Z2706⟩,⟨Z3618,Z7295,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3877,(R (R Z7757 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z4962,Z1046,Z1046⟩,⟨(R u121 Z2128 121),(R Z5492 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),Z6281,(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z410,Z4243,Z410,Z410⟩,⟨Z1224,(R Z5064 u84 84),Z1224,Z1224⟩,⟨Z2306,Z5589,Z2306,Z2306⟩,⟨(R Z3118 u122 122),Z6705,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z595 76),Z4431,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5180 u84 84),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u57 Z2522 57),Z5763,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3446,(R Z6993 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),Z4643,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1861 104),(R Z5296 u112 112),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2744 u61 61),Z5950,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3674,(R Z7361 u28 28),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R Z7421 u52 52),(R u1 Z7 1)⟩,⟨Z762,(R Z4655 u112 112),Z762,Z762⟩,⟨(R u38 Z1874 38),Z5303,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2757,Z5972,Z2757,Z2757⟩⟩,⟨⟨Z247,Z3882,(R Z7767 u28 28),Z247⟩,⟨Z1062,(R Z4969 u93 93),Z1062,Z1062⟩,⟨Z2159,Z5499,Z2159,Z2159⟩,⟨(R u104 Z2912 104),Z6304,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4315 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1233 u84 84),(R Z5069 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2319 u61 61),Z5594,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6725,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z606,Z4437,Z606,Z606⟩,⟨Z1649,(R Z5188 u84 84),Z1649,Z1649⟩,⟨(R u121 Z2544 121),(R Z5770 u112 112),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3456,(R Z7000 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7589 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z827 1),Z4688,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u38 Z1942 38),(R Z5429 u93 93),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u62 Z2787 62),Z6041,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4103,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1102 u18 18),Z4987,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2198,(R Z5523 u93 93),Z2198,Z2198⟩,⟨(R u57 Z2947 57),(R Z6424 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4348,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u31 Z1353 31),(R (R Z5109 u84 84) u93 93),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u62 Z2351 62),Z5622,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6886,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z653,Z4464,Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z5226 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z5797 u112 112),Z2613,Z2613⟩,⟨Z3517,(R Z7105 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3803,Z7674,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z4908 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5449,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2832,Z6112,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z331 71),(R Z4150 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5019,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,(R (R Z5552 u93 93) u112 112),Z2243,Z2243⟩,⟨Z3018,Z6512,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z523 76),(R Z4384 u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1426 76),(R Z5134 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 Z2404 63),Z5645,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3355,Z6917,Z3355,Z3355⟩⟩,⟨⟨Z682,Z4570,Z682,Z682⟩,⟨Z1753,Z5244,Z1753,Z1753⟩,⟨(R Z2663 u99 99),(R Z5821 u112 112),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3591,(R (R Z7255 u28 28) u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z160,Z3860,(R Z7742 u28 28),Z160⟩,⟨(R Z967 u84 84),Z4934,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2095 57),Z5479,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2872 u127 127),(R Z6228 u52 52),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4201,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1195,Z5043,Z1195,Z1195⟩,⟨Z2276,(R Z5572 u93 93),Z2276,Z2276⟩,⟨(R u121 Z3060 121),(R Z6632 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4408 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 Z1510 62),(R Z5166 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2461,(R Z5689 u112 112),Z2461,Z2461⟩,⟨Z3413,Z6968,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),Z4614,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,Z5282,Z1818,Z1818⟩,⟨(R Z2717 u84 84),Z5854,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3644,(R Z7333 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R Z7450 u28 28),(R u1 Z15 1)⟩,⟨(R Z780 u12 12),(R Z4663 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1885,Z5308,Z1885,Z1885⟩,⟨Z2766,(R Z5992 u28 28),Z2766,Z2766⟩⟩,⟨⟨Z287,(R Z4050 u84 84),(R Z7820 u99 99),Z287⟩,⟨(R Z1074 u93 93),(R Z4973 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2173,Z5506,Z2173,Z2173⟩,⟨(R u104 Z2920 104),(R Z6324 u99 99),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z431 65),Z4320,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R Z5089 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2325,Z5609,Z2325,Z2325⟩,⟨(R u62 Z3192 62),(R Z6808 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z621,(R Z4443 u112 112),Z621,Z621⟩,⟨(R (R Z1654 u94 94) u95 95),Z5210,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u121 Z2551 121),Z5775,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3471,(R Z7021 u99 99),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R Z7594 u28 28),(R u65 Z32 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4700,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R u38 Z1947 38) u40 40),Z5435,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u126 Z2800 126),Z6057,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4115,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u82 Z1108 82),Z4994,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2213,(R Z5527 u93 93),Z2213,Z2213⟩,⟨(R u121 Z2956 121),(R Z6444 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4360,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1375,(R (R Z5113 u84 84) u93 93),Z1375,Z1375⟩,⟨(R u62 Z2360 62),Z5627,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3305 126),(R Z6891 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z658,Z4494,Z658,Z658⟩,⟨Z1714,(R Z5230 u93 93),Z1714,Z1714⟩,⟨(R Z2635 u52 52),Z5802,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3524,(R Z7172 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3809,(R (R Z7690 u28 28) u99 99),(R u65 Z68 65)⟩,⟨Z926,(R Z4915 u84 84),Z926,Z926⟩,⟨(R u71 Z2023 71),(R Z5466 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2837,Z6148,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z335 7),(R Z4168 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5026,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,(R Z5557 u93 93),Z2248,Z2248⟩,⟨(R u57 Z3022 57),(R Z6528 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,(R Z4391 u93 93),Z535,Z535⟩,⟨(R u90 Z1433 90),(R (R Z5150 u84 84) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2411 63),Z5663,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3373,(R Z6925 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z691,Z4582,Z691,Z691⟩,⟨(R Z1760 u102 102),Z5268,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2694,Z5826,Z2694,Z2694⟩,⟨Z3606,(R (R Z7276 u52 52) u99 99),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3864,(R Z7747 u28 28),(R Z166 u12 12)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z4954,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u121 Z2115 121),Z5484,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2876 u127 127),Z6248,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z387,(R Z4226 u112 112),Z387,Z387⟩,⟨Z1203,Z5049,Z1203,Z1203⟩,⟨(R u76 Z2283 76),(R Z5577 u93 93),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6652 u99 99),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4415 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u31 Z1554 31),(R Z5170 u84 84),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R (R Z2478 u40 40) u64 64),Z5755,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3425,Z6976,Z3425,Z3425⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4625,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1833,Z5288,Z1833,Z1833⟩,⟨Z2729,Z5864,Z2729,Z2729⟩,⟨Z3651,Z7342,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3727,(R Z7484 u52 52),(R u65 Z19 65)⟩,⟨(R u76 Z790 76),Z4674,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1914,(R Z5421 u93 93),Z1914,Z1914⟩,⟨Z2771,Z6017,Z2771,Z2771⟩⟩,⟨⟨(R Z296 u102 102),Z4071,(R Z7838 u52 52),(R Z296 u102 102)⟩,⟨Z1079,(R Z4977 u93 93),Z1079,Z1079⟩,⟨(R Z2185 u122 122),(R Z5513 u93 93),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u104 Z2924 104),Z6340,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R Z462 u12 12),Z4334,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5099 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2336,Z5613,Z2336,Z2336⟩,⟨(R u126 Z3197 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z632,Z4450,Z632,Z632⟩,⟨Z1659,Z5216,Z1659,Z1659⟩,⟨(R (R Z2582 u18 18) u52 52),Z5780,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3501,Z7026,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R Z7628 u52 52),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z4712,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,Z5439,Z1977,Z1977⟩,⟨(R u126 Z2813 126),Z6080,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4131 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1118,Z5000,Z1118,Z1118⟩,⟨Z2234,(R Z5543 u93 93),Z2234,Z2234⟩,⟨(R u121 Z2960 121),(R Z6468 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4370 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1389 u95 95),(R Z5119 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u62 Z2367 62),(R Z5632 u112 112),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3324,Z6897,Z3324,Z3324⟩⟩,⟨⟨Z664,Z4556,Z664,Z664⟩,⟨Z1727,Z5235,Z1727,Z1727⟩,⟨Z2643,Z5807,Z2643,Z2643⟩,⟨Z3533,(R Z7200 u52 52),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3828,(R Z7696 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z4924,Z942,Z942⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z5470,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u63 Z2843 63),Z6176,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4180 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5032,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2256,(R Z5562 u93 93),Z2256,Z2256⟩,⟨(R u57 Z3032 57),(R (R Z6561 u28 28) u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4395 u93 93) u112 112),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u31 Z1449 31),(R Z5155 u84 84),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2440,Z5668,Z2440,Z2440⟩,⟨Z3382,(R Z6930 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R Z701 u94 94),(R Z4596 u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1764 u102 102),Z5272,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2700,Z5835,Z2700,Z2700⟩,⟨Z3613,(R Z7290 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3874,(R (R Z7753 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z4959 u112 112),Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z5489 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R Z6268 u99 99),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4233,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1210,(R (R Z5059 u84 84) u93 93),Z1210,Z1210⟩,⟨Z2295,(R Z5582 u93 93),Z2295,Z2295⟩,⟨Z3114,(R Z6668 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z592 76),Z4423,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R (R Z5176 u84 84) u112 112),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u57 Z2512 57),Z5759,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3441,(R Z6982 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z736 71),Z4631,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 Z1857 104),(R Z5293 u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2740 u61 61),Z5878,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3670,(R Z7358 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R Z7576 u52 52),(R u65 Z23 65)⟩,⟨(R Z808 u112 112),Z4680,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1922 u102 102),(R Z5425 u93 93),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6029,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 Z303 7),Z4092,(R Z7851 u52 52),(R u7 Z303 7)⟩,⟨(R Z1097 u18 18),Z4983,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2189,(R Z5517 u93 93),Z2189,Z2189⟩,⟨(R u57 Z2939 57),Z6408,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4342 u112 112),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5105 u84 84) u93 93),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2345,(R Z5618 u112 112),Z2345,Z2345⟩,⟨(R u126 Z3207 126),(R (R Z6846 u28 28) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4458,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1675 1),Z5220,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u82 Z2596 82),Z5786,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3509,(R Z7036 u52 52),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R Z7649 u28 28),(R u1 Z42 1)⟩,⟨(R u90 (R u82 Z895 82) 90),Z4724,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u7 Z1995 7),Z5445,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2827 63),(R Z6096 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4138 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5015,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2239 u99 99),(R Z5547 u93 93),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6492,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4375 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1393 u95 95),(R Z5124 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2393 126),(R Z5636 u112 112),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3337,Z6905,Z3337,Z3337⟩⟩,⟨⟨Z677,(R Z4564 u112 112),Z677,Z677⟩,⟨Z1740,(R Z5240 u112 112),Z1740,Z1740⟩,⟨Z2657,(R Z5817 u112 112),Z2657,Z2657⟩,⟨Z3548,(R Z7246 u52 52),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,(R (R Z7716 u52 52) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R Z4930 u112 112),Z958,Z958⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z5475,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨Z2857,(R Z6208 u99 99),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z363 71),Z4196,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1177 u95 95),(R Z5038 u112 112),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2267 u12 12),(R (R Z5567 u93 93) u112 112),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z3047 121),Z6608,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4403 u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u31 Z1461 31),(R Z5160 u84 84),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z5673 u112 112),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3388,Z6945,Z3388,Z3388⟩⟩,⟨⟨Z705,Z4602,Z705,Z705⟩,⟨Z1787,Z5277,Z1787,Z1787⟩,⟨Z2709,(R Z5841 u112 112),Z2709,Z2709⟩,⟨Z3619,(R Z7297 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3878,(R Z7763 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,Z4963,Z1047,Z1047⟩,⟨Z2131,Z5494,Z2131,Z2131⟩,⟨Z2905,Z6284,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z415 65),Z4244,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,(R Z5065 u84 84),Z1228,Z1228⟩,⟨Z2310,Z5590,Z2310,Z2310⟩,⟨(R Z3119 u122 122),Z6708,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z596 76),Z4432,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u31 Z1574 31),(R Z5181 u84 84),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u121 Z2535 121),Z5765,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3447,(R Z6995 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z749 71),Z4644,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1862 104),Z5298,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2745 u61 61),Z5956,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3675,(R Z7380 u99 99),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38290 ok38290)
