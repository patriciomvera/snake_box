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
private def s27195 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116992771199516683) (lf 155653) (lf 155653)) (node (lf 3422904355) (lf 8855464076158700388406) (lf 3422904355) (lf 3422904355)) (node (lf 131955221397648) (lf 8191020976244990836744) (lf 131955221397648) (lf 131955221397648)) (lf 2056419)) (node (node (lf 1269899) (lf 1080989262411497483) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 8634058116775067467840) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51133398212635) (lf 127552744636428) (lf 51133398212635) (lf 51133398212635)) (lf 3482023)) (node (node (lf 46731190509587) (lf 9150566931048665137180) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622839) (lf 1130488177992351752) (lf 16711622839) (lf 16711622839)) (node (lf 1603345246266892386) (lf 1071944679626948640) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3277119)) (node (node (lf 981871590588432522) (lf 7896071249239915102252) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276696404100) (lf 1130525562998865952) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 925805) (lf 127557845057606) (lf 925805) (lf 925805)) (lf 3449251))) (node (node (node (lf 1597575) (lf 128652189450298) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 1026930672914726970) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933972254741) (lf 1044923083607244808) (lf 48933972254741) (lf 48933972254741)) (lf 974903)) (node (node (lf 81605370723245044590002182) (lf 7379472334386467536924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 8634040106774604464200) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029609626) (lf 1044942875622146068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293455)) (node (node (lf 1237015) (lf 105557411708968) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 1130494775330652172) (lf 4362575917) (lf 4362575917)) (node (lf 128108608643239) (lf 999890383050162214) (lf 128108608643239) (lf 128108608643239)) (lf 3391821)) (node (node (lf 86322065875085) (lf 9150566939844758159404) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495625) (lf 138000118366250) (lf 13490495625) (lf 13490495625)) (lf 7584211047) (lf 100064886702087))) (node (node (node (lf 10000343173) (lf 1053947875249963072) (lf 10000343173) (lf 10000343173)) (node (lf 1333091880732508168) (lf 1035953265466703930) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 122610110881943) (lf 909801896486158344) (lf 122610110881943) (lf 122610110881943)) (lf 1153058410315186360)) (node (node (lf 1187857) (lf 864776894657544220) (lf 1187857) (lf 1187857)) (node (lf 132504104607919) (lf 8634103163766457532500) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087639) (lf 127555698081814) (lf 6376087639) (lf 6376087639)) (lf 3375389)) (node (node (lf 14563860617) (lf 963880277192015912) (lf 14563860617) (lf 14563860617)) (node (lf 140750441873584) (lf 1130525562193559572) (lf 140750441873584) (lf 140750441873584)) (node (lf 132506789388489) (lf 7969876242132420296752) (lf 132506789388489) (lf 132506789388489)) (lf 3490139)) (node (node (lf 6375596059) (lf 1080963973643714614) (lf 6375596059) (lf 6375596059)) (node (lf 129207314768067) (lf 138004682702958) (lf 129207314768067) (lf 129207314768067)) (lf 1080995317913600174) (lf 100059182333963))) (node (node (node (lf 1368199) (lf 981902375571374166) (lf 1368199) (lf 1368199)) (node (lf 1053936882281627786) (lf 8855337980866691924032) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16711885015) (lf 8781343810401557757964) (lf 16711885015) (lf 16711885015)) (lf 140754267504860)) (node (node (lf 1204243) (lf 8043681221830785957916) (lf 1204243) (lf 1204243)) (node (lf 1466517) (lf 8634112174264247173210) (lf 1466517) (lf 1466517)) (node (lf 1153043565163249824) (lf 1071957876719599642) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 3195179)) (node (node (lf 972878685320413320) (lf 819749694074175532) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5704851525) (lf 138001058578458) (lf 5704851525) (lf 5704851525)) (node (lf 13355938164705535475754) (lf 130854232637510) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3391851)) (node (node (lf 10625612834976808796176) (lf 8043735279319965663286) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7449731147) (lf 1130534363252768862) (lf 7449731147) (lf 7449731147)) (lf 16175145137) (lf 100064886734902)))) (node (node (node (node (lf 286731) (lf 105557411708939) (lf 286731) (lf 286731)) (node (lf 1466531) (lf 900825483422728250) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 828744803935240200) (lf 6107619411) (lf 6107619411)) (lf 1859763)) (node (node (lf 3020136461) (lf 1080992560946429963) (lf 3020136461) (lf 3020136461)) (node (lf 401455) (lf 8855464081656258527296) (lf 401455) (lf 401455)) (node (lf 12765570287955625001034) (lf 828747003763834900) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3260681)) (node (node (lf 1243039678052057092) (lf 819749693805658152) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711688377) (lf 1130500272620437512) (lf 16711688377) (lf 16711688377)) (node (lf 130307766132933) (lf 828759099599880230) (lf 130307766132933) (lf 130307766132933)) (lf 3522881)) (node (node (lf 15944730714125) (lf 8633941012189639344172) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 1130500274633703462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 892973) (lf 3187075))) (node (node (node (lf 1335443) (lf 900825487650652224) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 1117002666804314170) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311307415701) (lf 828759097586614280) (lf 119311307415701) (lf 119311307415701)) (lf 16712130775)) (node (node (lf 1433745) (lf 8412490002516081475612) (lf 1433745) (lf 1433745)) (node (lf 35737416622121) (lf 8486529204579442917448) (lf 35737416622121) (lf 35737416622121)) (node (lf 761947) (lf 8191327227616722354196) (lf 761947) (lf 761947)) (lf 3227925)) (node (node (lf 12282159251) (lf 128649974464552) (lf 12282159251) (lf 12282159251)) (node (lf 4362559535) (lf 137998105100300) (lf 4362559535) (lf 4362559535)) (node (lf 9076870068535266394278) (lf 1044946175365038118) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539277)) (node (node (lf 720662262378037388) (lf 8855473077860397006892) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14564270217) (lf 138004279935018) (lf 14564270217) (lf 14564270217)) (lf 61030076833871) (lf 864776894657298439))) (node (node (node (lf 1155205) (lf 1116998268757737483) (lf 1155205) (lf 1155205)) (node (lf 32438613270563) (lf 1053968763756265530) (lf 32438613270563) (lf 32438613270563)) (node (lf 1108007568621101206) (lf 7969903241739952013320) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 2056427)) (node (node (lf 2214731785) (lf 1053928081825677340) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 8855491114249139077204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1004422578034032798) (lf 127553415725078) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3211553)) (node (node (lf 12416360585) (lf 981901273039798312) (lf 12416360585) (lf 12416360585)) (node (lf 1597507) (lf 1130494776001740822) (lf 1597507) (lf 1597507)) (node (lf 1080992019110461640) (lf 127555160555568) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342687)) (node (node (lf 10805829787) (lf 7896071254737473241142) (lf 10805829787) (lf 10805829787)) (node (lf 8634058124478159274122) (lf 1130534361507938372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129856946225) (lf 126450682626059))) (node (node (node (lf 9740205138888510980100) (lf 1080981567373705302) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068532865974057410602) (lf 8412670166292385923136) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14564368585) (lf 828753600296828940) (lf 14564368585) (lf 14564368585)) (lf 210014640652382)) (node (node (lf 3422773267) (lf 8486457122796149047324) (lf 3422773267) (lf 3422773267)) (node (lf 30239992635415) (lf 9150639022727563657306) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181492323) (lf 828753601639006240) (lf 7181492323) (lf 7181492323)) (lf 3375405)) (node (node (lf 50031738707987) (lf 8412535047308448284716) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111478853827) (lf 1130522264061280282) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407411765419) (lf 130857454469230) (lf 131407411765419) (lf 131407411765419)) (lf 3539307)) (node (node (lf 10805829789) (lf 9150539923744552026166) (lf 10805829789) (lf 10805829789)) (node (lf 1695947) (lf 828739306377019400) (lf 1695947) (lf 1695947)) (lf 958547) (lf 900819990360948790)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117653516009483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347235) (lf 1026926274868150330) (lf 15369347235) (lf 15369347235)) (node (lf 14295916691) (lf 7969669054559328321544) (lf 14295916691) (lf 14295916691)) (lf 958565)) (node (node (lf 702640716170477700) (lf 85765799608348) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468971) (lf 8855491103254022799424) (lf 7449468971) (lf 7449468971)) (node (lf 12765570287405265141786) (lf 828753600833699860) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195149)) (node (node (lf 1286293) (lf 981879282806915112) (lf 1286293) (lf 1286293)) (node (lf 4094124059) (lf 1130522262853320712) (lf 4094124059) (lf 4094124059)) (node (lf 1062977070778040516) (lf 909828290939273254) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3227975)) (node (node (lf 18143888187405) (lf 9150485875051465343020) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 137999849930790) (lf 1646665) (lf 1646665)) (lf 16175177957) (lf 3416479))) (node (node (node (lf 1089541) (lf 963875879145439243) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 1117009263874179130) (lf 127005875364007) (lf 127005875364007)) (node (lf 990909030104334484) (lf 101164197134344) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577650871)) (node (node (lf 1695883) (lf 9150359765465805717532) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 9150639012831959007304) (lf 62126769446957) (lf 62126769446957)) (node (lf 761885) (lf 1044919786011836438) (lf 761885) (lf 761885)) (lf 3277079)) (node (node (lf 10805764245) (lf 954868679756480552) (lf 10805764245) (lf 10805764245)) (node (lf 483383) (lf 1130534357749841932) (lf 483383) (lf 483383)) (node (lf 1108016365720846502) (lf 909820588183830570) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359063)) (node (node (lf 990879889489035404) (lf 864791188308705334) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6107553867) (lf 1130514568956166192) (lf 6107553867) (lf 6107553867)) (lf 132507192090831) (lf 954848891969896476))) (node (node (node (lf 1613957) (lf 981901273039798283) (lf 1613957) (lf 1613957)) (node (lf 90068884532267570048622602) (lf 1117021358502264890) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 66526426882133) (lf 7231790286609372577804) (lf 66526426882133) (lf 66526426882133)) (lf 761917)) (node (node (lf 10805715085) (lf 7822284264148849655836) (lf 10805715085) (lf 10805715085)) (node (lf 1080969475564863632) (lf 8634103164865969160278) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 2105567) (lf 720660607472500762) (lf 2105567) (lf 2105567)) (lf 3211559)) (node (node (lf 14563942537) (lf 1026940568519524392) (lf 14563942537) (lf 14563942537)) (node (lf 5570617411) (lf 1130514567211335702) (lf 5570617411) (lf 5570617411)) (node (lf 1925227) (lf 1071984266475061296) (lf 1925227) (lf 1925227)) (lf 3424613)) (node (node (lf 14966579355) (lf 8633941017687197483062) (lf 14966579355) (lf 14966579355)) (node (lf 1495254456089526340) (lf 138004682096710) (lf 1495254456089526340) (lf 1495254456089526340)) (lf 16175194345) (lf 94567328596012))) (node (node (node (lf 13490069641) (lf 1035947770123173978) (lf 13490069641) (lf 13490069641)) (node (lf 11068532865974057410572) (lf 9150539929242110165056) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14564368585) (lf 828759097855049740) (lf 14564368585) (lf 14564368585)) (lf 2105585)) (node (node (lf 12013707411) (lf 8043744272225569259548) (lf 12013707411) (lf 12013707411)) (node (lf 828762948696850582) (lf 137998105485324) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15369789603) (lf 792721500045443104) (lf 15369789603) (lf 15369789603)) (lf 3178801)) (node (node (lf 85232590957989897410068490) (lf 900814488306401324) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853765) (lf 1130494776672829472) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224444023324234301610) (lf 1071964470836248644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457393)) (node (node (lf 1319069) (lf 9150548930943806783542) (lf 1319069) (lf 1319069)) (node (lf 16040714443) (lf 1044912088490803208) (lf 16040714443) (lf 16040714443)) (lf 811091) (lf 981884783653765174)))) (node (node (node (node (lf 1335429) (lf 126450682773515) (lf 1335429) (lf 1335429)) (node (lf 1876101) (lf 1116998268757737530) (lf 1876101) (lf 1876101)) (node (lf 14698569923) (lf 693629114103578632) (lf 14698569923) (lf 14698569923)) (lf 8121147479)) (node (node (lf 253969) (lf 981870486713860124) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 8634031099575349706824) (lf 11879702699) (lf 11879702699)) (node (lf 122610245001371) (lf 101165002440724) (lf 122610245001371) (lf 122610245001371)) (lf 3162383)) (node (node (lf 1745045) (lf 100059450884136) (lf 1745045) (lf 1745045)) (node (lf 11584825526706189451290) (lf 1130484879725854732) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 65427854647335) (lf 1071957877524906022) (lf 65427854647335) (lf 65427854647335)) (lf 3408201)) (node (node (lf 85837127663781805736280076) (lf 9150539918246993887276) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166948361) (lf 138004279902246) (lf 48933166948361) (lf 48933166948361)) (lf 62129856929895) (lf 3539325))) (node (node (node (lf 1409392645) (lf 1026926274868150283) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 1026940568519524410) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 52232775720983) (lf 1071957875511640072) (lf 52232775720983) (lf 52232775720983)) (lf 206716307161204)) (node (node (lf 1433759) (lf 7896026204447548293148) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 9150548947436481200212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1810645) (lf 1044928582104989718) (lf 1810645) (lf 1810645)) (lf 3195163)) (node (node (lf 10805764233) (lf 1035933474257109032) (lf 10805764233) (lf 10805764233)) (node (lf 1441187618913386528) (lf 1130494775867523092) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 136905372803303) (lf 101166881488944) (lf 136905372803303) (lf 136905372803303)) (lf 3359067)) (node (node (lf 270367) (lf 981884780365168694) (lf 270367) (lf 270367)) (node (lf 7181393995) (lf 1130534360165761072) (lf 7181393995) (lf 7181393995)) (lf 131407411994799) (lf 1026906486276390940))) (node (node (node (lf 319495) (lf 1035944469373550603) (lf 319495) (lf 319495)) (node (lf 129204361715875) (lf 8043681241621995257920) (lf 129204361715875) (lf 129204361715875)) (node (lf 14564384981) (lf 6272586616372495335436) (lf 14564384981) (lf 14564384981)) (lf 2056413)) (node (node (lf 1187977) (lf 8486367050803601473564) (lf 1187977) (lf 1187977)) (node (lf 1466515) (lf 8486529214475047567450) (lf 1466515) (lf 1466515)) (node (lf 1810593) (lf 828753601236353050) (lf 1810593) (lf 1810593)) (lf 3408169)) (node (node (lf 972865490509791368) (lf 1080990361923141672) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161633475) (lf 1130491477735243802) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801099) (lf 111063023042630) (lf 61030076801099) (lf 61030076801099)) (lf 3359079)) (node (node (lf 35736342749213) (lf 7896107283534492270646) (lf 35736342749213) (lf 35736342749213)) (node (lf 12249124504285399777292) (lf 1130534361910591562) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 16175177961) (lf 1035922479140667403))) (node (node (node (lf 221195) (lf 1117012563684425818) (lf 221195) (lf 221195)) (node (lf 15906218155) (lf 8855401031261475225664) (lf 15906218155) (lf 15906218155)) (node (lf 2040025) (lf 972878683977744396) (lf 2040025) (lf 2040025)) (lf 3195139)) (node (node (lf 14161207443) (lf 8412697168098940895260) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685179542) (lf 138004682154094) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15772442819) (lf 882793492593016864) (lf 15772442819) (lf 15772442819)) (lf 3391803)) (node (node (lf 711654513434574986) (lf 1080958476085575724) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 954873085387358340) (lf 1130511269347491872) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742821) (lf 999910174259494982) (lf 7315742821) (lf 7315742821)) (lf 3252619)) (node (node (lf 1335331) (lf 8855419040162426601526) (lf 1335331) (lf 1335331)) (node (lf 1974479) (lf 6493920521460625080328) (lf 1974479) (lf 1974479)) (lf 2056439) (lf 1035927979182309430))))) (node (node (node (node (node (lf 286725) (lf 1116992772475125814) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 8634112154473037873206) (lf 6644129827) (lf 6644129827)) (node (lf 1728595) (lf 1044916486537379848) (lf 1728595) (lf 1728595)) (lf 2056403)) (node (node (lf 1400971) (lf 1053968763756265483) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 8855419045659984740416) (lf 1433647) (lf 1433647)) (node (lf 52232909905995) (lf 1044953870201716748) (lf 52232909905995) (lf 52232909905995)) (lf 3178761)) (node (node (lf 46731190509573) (lf 8634103132980131954716) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526455) (lf 1130491476527284232) (lf 12953526455) (lf 12953526455)) (node (lf 1603345245797105732) (lf 1044953871543894048) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3309887)) (node (node (lf 1286173) (lf 8043645201829859950636) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 138004279853088) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194605) (lf 127558247759942) (lf 7584194605) (lf 7584194605)) (lf 3473785))) (node (node (node (lf 1204363) (lf 131948912001035) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1035937872303685690) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102762974726248130400632900) (lf 828753600028393480) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986798647)) (node (node (lf 1187979) (lf 7822194192156302082076) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 8855401035659521736776) (lf 16040452263) (lf 16040452263)) (node (lf 9224362949183415074970) (lf 972858889278636052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326223)) (node (node (lf 10256632915856606773254) (lf 109955995090984) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575901) (lf 1130496974353940492) (lf 4362575901) (lf 4362575901)) (node (lf 131407277777063) (lf 127554489466918) (lf 131407277777063) (lf 131407277777063)) (lf 3440973)) (node (node (lf 121506572230797) (lf 8634103141776224976940) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107668906181) (lf 1130514568553513002) (lf 128107668906181) (lf 128107668906181)) (lf 62129856897071) (lf 819740903416971292))) (node (node (node (lf 1122437) (lf 1080969472745799744) (lf 1122437) (lf 1122437)) (node (lf 162730942472200) (lf 1053967664244621370) (lf 162730942472200) (lf 162730942472200)) (node (lf 1108007568621101266) (lf 972852292208869384) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1153058410315055288)) (node (node (lf 1140957193) (lf 954848888547131420) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 8855464092651374805076) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376087631) (lf 1071957876451164182) (lf 6376087631) (lf 6376087631)) (lf 3490077)) (node (node (lf 14564139159) (lf 1026930672914726952) (lf 14564139159) (lf 14564139159)) (node (lf 140750441873568) (lf 1130534358286712852) (lf 140750441873568) (lf 140750441873568)) (node (lf 136904835899593) (lf 909823886718713904) (lf 136904835899593) (lf 136904835899593)) (lf 3211615)) (node (node (lf 253975) (lf 1116992771199549494) (lf 253975) (lf 253975)) (node (lf 981897982089117834) (lf 1130514570298343492) (lf 981897982089117834) (lf 981897982089117834)) (lf 1080995317645164718) (lf 105562176487464))) (node (node (node (lf 1122313) (lf 1035945571099918422) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 9150485886046581620800) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1777879) (lf 720652910891106316) (lf 1777879) (lf 1777879)) (lf 974959)) (node (node (lf 1543675923) (lf 9150485866255372320796) (lf 1543675923) (lf 1543675923)) (node (lf 1515669) (lf 8855473103149164445786) (lf 1515669) (lf 1515669)) (node (lf 1859683) (lf 882790194058133530) (lf 1859683) (lf 1859683)) (lf 3244331)) (node (node (lf 1269787) (lf 7084369473998944649260) (lf 1269787) (lf 1269787)) (node (lf 6778593349) (lf 1130511268944838682) (lf 6778593349) (lf 6778593349)) (node (lf 13355938164705535279146) (lf 127556906319946) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3441003)) (node (node (lf 1297071879269629968) (lf 8412670160794827784246) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 6375989319) (lf 138004683096174) (lf 6375989319) (lf 6375989319)) (lf 17248952497) (lf 864791193073483830)))) (node (node (node (node (lf 286739) (lf 105562444922938) (lf 286739) (lf 286739)) (node (lf 1859747) (lf 954868679756480570) (lf 1859747) (lf 1859747)) (node (lf 14430150867) (lf 7231799291609604079624) (lf 14430150867) (lf 14430150867)) (lf 1728691)) (node (node (lf 80999653353768227677749252) (lf 1117021359777448042) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 9150611986836148224064) (lf 7449485359) (lf 7449485359)) (node (lf 12765570287955625000986) (lf 7969687075554907602964) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3293449)) (node (node (lf 1220755) (lf 864785690750451752) (lf 1220755) (lf 1220755)) (node (lf 2039993) (lf 138001058430984) (lf 2039993) (lf 2039993)) (node (lf 15906709733) (lf 792724798580326438) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 33537051025429) (lf 8855301941074556616748) (lf 33537051025429) (lf 33537051025429)) (node (lf 98531217821732469624815622) (lf 101166210785318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175177963) (lf 3219847))) (node (node (node (lf 1597587) (lf 900825487919087680) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 963886874261880890) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510330671253) (lf 7231916385199915925512) (lf 121510330671253) (lf 121510330671253)) (lf 16712130743)) (node (node (lf 1695889) (lf 8486276978811053899804) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 9150611991234194735176) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241869853) (lf 1044953870738587668) (lf 6241869853) (lf 6241869853)) (lf 3162391)) (node (node (lf 12282224791) (lf 131948912001064) (lf 12282224791) (lf 12282224791)) (node (lf 532539) (lf 1130514566540247052) (lf 532539) (lf 532539)) (node (lf 1071984270166999206) (lf 1044953871946547238) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3391829)) (node (node (lf 990879889489084564) (lf 8855491092258906521644) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15638012041) (lf 1130534359763107882) (lf 15638012041) (lf 15638012041)) (lf 7449960527) (lf 864776894657298443))) (node (node (node (lf 13221601413) (lf 1026930675263766600) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 1080990361923141690) (lf 58827831877675) (lf 58827831877675)) (node (lf 1108007568553951382) (lf 8191327221019652587528) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056411)) (node (node (lf 3288473609) (lf 1080949679992553500) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564880044) (lf 9150639019429028773972) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1827037) (lf 1044953870872805398) (lf 1827037) (lf 1827037)) (lf 3244321)) (node (node (lf 14563844233) (lf 1026937269984591912) (lf 14563844233) (lf 14563844233)) (node (lf 4765294659) (lf 1130496975025029142) (lf 4765294659) (lf 4765294659)) (node (lf 1117020816129425608) (lf 1071953475719970864) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3514795)) (node (node (lf 10805829783) (lf 8043645207327418089526) (lf 10805829783) (lf 10805829783)) (node (lf 5033730061) (lf 138002265882694) (lf 5033730061) (lf 5033730061)) (lf 202317723713644) (lf 819749699509993516))) (node (node (node (lf 79791760605864921497911300) (lf 1117010364392734806) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532859376786292748) (lf 8486457142587358347328) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16711885013) (lf 7231871351402665394188) (lf 16711885013) (lf 16711885013)) (lf 17249018097)) (node (node (lf 5570256915) (lf 8634031075386093895708) (lf 5570256915) (lf 5570256915)) (node (lf 3691307031) (lf 9150666044325327929434) (lf 3691307031) (lf 3691307031)) (node (lf 15504023779) (lf 7231871362397781671968) (lf 15504023779) (lf 15504023779)) (lf 3391789)) (node (node (lf 85231410240267290920763402) (lf 8633895976193365557292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571876035) (lf 1130525562596212762) (lf 125907571876035) (lf 125907571876035)) (node (lf 129207851638955) (lf 909834881834991684) (lf 129207851638955) (lf 129207851638955)) (lf 3285391)) (node (node (lf 1319071) (lf 8043744286519220420662) (lf 1319071) (lf 1319071)) (node (lf 1827023) (lf 630578719320277000) (lf 1827023) (lf 1827023)) (lf 958515) (lf 954863185889493046)))) (node (node (node (node (lf 1106053) (lf 119852807700491) (lf 1106053) (lf 1106053)) (node (lf 1876131) (lf 1035933474257109050) (lf 1876131) (lf 1876131)) (node (lf 14698602707) (lf 8191029983444245594120) (lf 14698602707) (lf 14698602707)) (lf 958549)) (node (node (lf 774698310208405636) (lf 864776894657396764) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 385063) (lf 9150639008433912496192) (lf 385063) (lf 385063)) (node (lf 122610379350219) (lf 7231871355800711905300) (lf 122610379350219) (lf 122610379350219)) (lf 3244301)) (node (node (lf 14295474325) (lf 1026915279751708712) (lf 14295474325) (lf 14295474325)) (node (lf 3959840811) (lf 1130525561388253192) (lf 3959840811) (lf 3959840811)) (node (lf 1892455) (lf 972878685722574886) (lf 1892455) (lf 1892455)) (lf 3260743)) (node (node (lf 33537319477261) (lf 8412670155297269645356) (lf 33537319477261) (lf 33537319477261)) (node (lf 48933166964805) (lf 1130514568285077542) (lf 48933166964805) (lf 48933166964805)) (lf 16175177901) (lf 3441021))) (node (node (node (lf 872488965) (lf 981890277923356683) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 981902372551442490) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990910679573102740) (lf 972878683709308936) (lf 990910679573102740) (lf 990910679573102740)) (lf 1117028512710705334)) (node (node (lf 1302663) (lf 819740897981153308) (lf 1302663) (lf 1302663)) (node (lf 35737416572945) (lf 8412679184486756958292) (lf 35737416572945) (lf 35737416572945)) (node (lf 1810651) (lf 720658408449245206) (lf 1810651) (lf 1810651)) (lf 3293463)) (node (node (lf 10134659209) (lf 963875879145439272) (lf 10134659209) (lf 10134659209)) (node (lf 11732417493144888000542) (lf 1130485979774369812) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 132506789404901) (lf 1071950177185087530) (lf 132506789404901) (lf 132506789404901)) (lf 3178841)) (node (node (lf 1302559) (lf 900819985864540214) (lf 1302559) (lf 1302559)) (node (lf 7181295691) (lf 1130522265537675312) (lf 7181295691) (lf 7181295691)) (lf 132507192090799) (lf 954848892238331932))) (node (node (node (lf 1105927) (lf 1026937272333533268) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1117024657037197370) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 66526426882121) (lf 7969660049559096819724) (lf 66526426882121) (lf 66526426882121)) (lf 1711431637323710524)) (node (node (lf 11879456909) (lf 7896071240443822080028) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 8855464093750886432854) (lf 1466419) (lf 1466419)) (node (lf 1826977) (lf 7969714100451206758426) (lf 1826977) (lf 1826977)) (lf 3227943)) (node (node (lf 14564139169) (lf 1080983764853276712) (lf 14564139169) (lf 14564139169)) (node (lf 13624713411) (lf 1130525562327777302) (lf 13624713411) (lf 13624713411)) (node (lf 61030211084363) (lf 107764488126532) (lf 61030211084363) (lf 61030211084363)) (lf 3457381)) (node (node (lf 14966579351) (lf 8855301946572114755638) (lf 14966579351) (lf 14966579351)) (node (lf 1495245658788495372) (lf 1130522267282505802) (lf 1495245658788495372) (lf 1495245658788495372)) (lf 132507192074417) (lf 864785695515344940))) (node (node (node (lf 900799099506311300) (lf 1035947767908483083) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686315) (lf 8412679173491640680512) (lf 11879686315) (lf 11879686315)) (node (lf 16711885013) (lf 7231916387398939181068) (lf 16711885013) (lf 16711885013)) (lf 17248952513)) (node (node (lf 14161191059) (lf 8412679153700431380508) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277862) (lf 138000118751274) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15772475619) (lf 1044931881311010848) (lf 15772475619) (lf 15772475619)) (lf 3211569)) (node (node (lf 120407194837147) (lf 981879282807029804) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907571875973) (lf 1130496975696117792) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224435015574619766954) (lf 8191327254005001420868) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3482023)) (node (node (lf 10805813393) (lf 8412697182392592056374) (lf 10805813393) (lf 10805813393)) (node (lf 16040845519) (lf 5534689829625983565832) (lf 16040845519) (lf 16040845519)) (lf 811059) (lf 1026920777309929483)))) (node (node (node (node (lf 1597573) (lf 126453166161978) (lf 1597573) (lf 1597573)) (node (lf 125355869618308) (lf 954873077803057210) (lf 125355869618308) (lf 125355869618308)) (node (lf 14698569875) (lf 7969687068957837836296) (lf 14698569875) (lf 14698569875)) (lf 8121147447)) (node (node (lf 385041) (lf 6715389547731715719196) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 8855392028460266979400) (lf 11879702695) (lf 11879702695)) (node (lf 120410684874907) (lf 972878684514615316) (lf 120410684874907) (lf 120410684874907)) (lf 3211535)) (node (node (lf 10537312389) (lf 864791188308672552) (lf 10537312389) (lf 10537312389)) (node (lf 4362575931) (lf 1130485979237498892) (lf 4362575931) (lf 4362575931)) (node (lf 13208400242012121219142) (lf 7969876236634862157862) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457353)) (node (node (lf 85837127663780156267462668) (lf 8412697176895033917484) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1477229061188665412) (lf 1130534359494672422) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 7584211051) (lf 3383707))) (node (node (node (lf 4630618117) (lf 1035933476472012864) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 1035947767908483130) (lf 26940786663433) (lf 26940786663433)) (node (lf 48934106488855) (lf 882780298453483528) (lf 48934106488855) (lf 48934106488855)) (lf 206716307144792)) (node (node (lf 1695903) (lf 8043600157037493141532) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 8412697198885266473044) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1810589) (lf 792716002487304214) (lf 1810589) (lf 1810589)) (lf 3244315)) (node (node (lf 12416458903) (lf 1080969471201902632) (lf 12416458903) (lf 12416458903)) (node (lf 106115288670369) (lf 1130496974890811412) (lf 106115288670369) (lf 106115288670369)) (node (lf 132506789404873) (lf 972878686393663536) (lf 132506789404873) (lf 132506789404873)) (lf 3391835)) (node (node (lf 6375612447) (lf 1026920777309962294) (lf 6375612447) (lf 6375612447)) (node (lf 58829979639883) (lf 138002266783818) (lf 58829979639883) (lf 58829979639883)) (lf 1080995317913796814) (lf 1035913683047514123))) (node (node (node (lf 581639) (lf 1053958868151468043) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 8412616123096857378880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311441764553) (lf 828747003226963980) (lf 119311441764553) (lf 119311441764553)) (lf 2105581)) (node (node (lf 11879587985) (lf 8633941003393546321948) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 8634103167064992415834) (lf 12282388643) (lf 12282388643)) (node (lf 2105561) (lf 7453250302382673575962) (lf 2105561) (lf 2105561)) (lf 3457321)) (node (node (lf 972878685320429716) (lf 1080992560946429992) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15235375299) (lf 1130494776270176282) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 118759604551750) (lf 61030076604459) (lf 61030076604459)) (lf 3424615)) (node (node (lf 35736342732817) (lf 8633977046484216512566) (lf 35736342732817) (lf 35736342732817)) (node (lf 1695823) (lf 138004280311896) (lf 1695823) (lf 1695823)) (lf 132507057856689) (lf 1116987274916986924))) (node (node (node (lf 352267) (lf 1035953265466703883) (lf 352267) (lf 352267)) (node (lf 11879686285) (lf 9150548936441364922432) (lf 11879686285) (lf 11879686285)) (node (lf 16711885001) (lf 127555697999884) (lf 16711885001) (lf 16711885001)) (lf 3260675)) (node (node (lf 14161240211) (lf 8486484144393913319452) (lf 14161240211) (lf 14161240211)) (node (lf 1107986125593821334) (lf 1130480481410842632) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15772442787) (lf 1044942876427452448) (lf 15772442787) (lf 15772442787)) (lf 3506491)) (node (node (lf 8043492070650799079562) (lf 1116987273641410604) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026930679425286276) (lf 137999447277600) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893035) (lf 127556905418822) (lf 893035) (lf 893035)) (lf 3375481)) (node (node (lf 2886000675) (lf 9150566945342316298294) (lf 2886000675) (lf 2886000675)) (node (lf 1974473) (lf 7231790284410349322248) (lf 1974473) (lf 1974473)) (lf 2023651) (lf 1053942377691824182))))) (node (node (node (node (node (lf 548869) (lf 105557411708935) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 8855473083357955145782) (lf 1368227) (lf 1368227)) (node (lf 5839167571) (lf 8781316786604770230280) (lf 5839167571) (lf 5839167571)) (lf 2056371)) (node (node (lf 1663115) (lf 1080990361923141643) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 9150566950839874437184) (lf 3288719403) (lf 3288719403)) (node (lf 52232909840411) (lf 1071984264059142156) (lf 52232909840411) (lf 52232909840411)) (lf 3211529)) (node (node (lf 1243008891726479364) (lf 8855464061865049227292) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711622839) (lf 1130494775062216712) (lf 16711622839) (lf 16711622839)) (node (lf 1603345246266892356) (lf 1071984265401319456) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3350935)) (node (node (lf 18143888236565) (lf 8412580083304722071596) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 1130534359092019232) (lf 56630687899719) (lf 56630687899719)) (node (lf 893029) (lf 1071978764487606342) (lf 893029) (lf 893029)) (lf 3506553))) (node (node (node (lf 1335435) (lf 136347495383051) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1053952271081603130) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726248130400632852) (lf 7231871349203642138632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986667575)) (node (node (lf 1187975) (lf 7895981168451274506268) (lf 1187975) (lf 1187975)) (node (lf 1071953480082866342) (lf 8634058121173113978952) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1810525) (lf 999880487445512212) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 10256777031044682629126) (lf 119852807700520) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094009373) (lf 792710508083281932) (lf 4094009373) (lf 4094009373)) (node (lf 135805726941351) (lf 1071947978161831974) (lf 135805726941351) (lf 135805726941351)) (lf 3457357)) (node (node (lf 88521223348365) (lf 8855464070661142249516) (lf 88521223348365) (lf 88521223348365)) (node (lf 128106595131529) (lf 1130522265135022122) (lf 128106595131529) (lf 128106595131529)) (lf 7584211023) (lf 85765799510027))) (node (node (node (lf 13221568645) (lf 1080969471201902603) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1080989262411497530) (lf 1400875) (lf 1400875)) (node (lf 999917878962176150) (lf 999873890375745544) (lf 999917878962176150) (lf 999917878962176150)) (lf 1121531562716496056)) (node (node (lf 2214731789) (lf 981870486714007580) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 9150611997831264501844) (lf 132503030833297) (lf 132503030833297)) (node (lf 12913148743045081579550) (lf 7969876227838769135638) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522845)) (node (node (lf 10805747849) (lf 1117002666804314152) (lf 10805747849) (lf 10805747849)) (node (lf 140750441808032) (lf 1130488178931875862) (lf 140750441808032) (lf 140750441808032)) (node (lf 136905372803273) (lf 972874282441424944) (lf 136905372803273) (lf 136905372803273)) (lf 3277151)) (node (node (lf 6375596055) (lf 7379562420672666271798) (lf 6375596055) (lf 6375596055)) (node (lf 1053955576127045770) (lf 1130522266879852612) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1076488969238724782) (lf 105557411561483))) (node (node (node (lf 40134926016521) (lf 1035945568885194763) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 7896161332227578953792) (lf 1417261) (lf 1417261)) (node (lf 14564384969) (lf 7969714092754625363980) (lf 14564384969) (lf 14564384969)) (lf 974943)) (node (node (lf 1812111379) (lf 8043735265026314502172) (lf 1812111379) (lf 1812111379)) (node (lf 12349489300) (lf 9150621008329054142554) (lf 12349489300) (lf 12349489300)) (node (lf 6913040483) (lf 909811792090808346) (lf 6913040483) (lf 6913040483)) (lf 3260715)) (node (node (lf 50029725442067) (lf 7822239236948668891180) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042054213) (lf 137999044624410) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355929156955920744490) (lf 127557845844056) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3457387)) (node (node (lf 10805829789) (lf 8634031089679745056822) (lf 10805829789) (lf 10805829789)) (node (lf 7449731143) (lf 5682227753418909384712) (lf 7449731143) (lf 7449731143)) (lf 9445818464107210014896) (lf 864791188308672523)))) (node (node (node (node (lf 548883) (lf 109960491499578) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 963875879145439290) (lf 11476983971) (lf 11476983971)) (node (lf 14698586323) (lf 675614715594063880) (lf 14698586323) (lf 14698586323)) (lf 1126035161941164210)) (node (node (lf 95118293082253) (lf 774704900767809564) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 8634112159970596012096) (lf 3154468903) (lf 3154468903)) (node (lf 12765570287955624935450) (lf 8781343814799604269076) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326217)) (node (node (lf 14295408787) (lf 900814488306286632) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 137997836664840) (lf 16711688377) (lf 16711688377)) (node (lf 15638241477) (lf 882806693175001126) (lf 15638241477) (lf 15638241477)) (lf 3162439)) (node (node (lf 33537051025421) (lf 9150449846254446313516) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217821735768226848774) (lf 138001058676774) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906726117) (lf 3375485))) (node (node (node (lf 1597603) (lf 954868679756480523) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 981901273039798330) (lf 100617059360931) (lf 100617059360931)) (node (lf 990910679573217476) (lf 792708305905909768) (lf 990910679573217476) (lf 990910679573217476)) (lf 16577781975)) (node (node (lf 1302667) (lf 8633850931400998748188) (lf 1302667) (lf 1302667)) (node (lf 62125695672361) (lf 8634112164368642523208) (lf 62125695672361) (lf 62125695672361)) (node (lf 761941) (lf 1071984264596013076) (lf 761941) (lf 761941)) (lf 3211543)) (node (node (lf 14429905047) (lf 136347495383080) (lf 14429905047) (lf 14429905047)) (node (lf 532535) (lf 1130525561656688652) (lf 532535) (lf 532535)) (node (lf 1108013067185963174) (lf 792726997603581994) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3424597)) (node (node (lf 990879889489084556) (lf 9150638997438796218412) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1044953874296242312) (lf 138001058758704) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7449927759) (lf 864776899690758172))) (node (node (node (lf 1220741) (lf 1035937872303685643) (lf 1220741) (lf 1220741)) (node (lf 90067113590792198824411146) (lf 1117019159478976570) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1777753) (lf 1044953869933281288) (lf 1777753) (lf 1777753)) (lf 893021)) (node (node (lf 3288604689) (lf 1116978477548388380) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 8634058128869695373398) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1827033) (lf 1071984264730230806) (lf 1827033) (lf 1827033)) (lf 3277089)) (node (node (lf 14564139157) (lf 1117009263874179112) (lf 14564139157) (lf 14564139157)) (node (lf 5033730115) (lf 1130500273559961622) (lf 5033730115) (lf 5033730115)) (node (lf 1117024664621465800) (lf 7969903263730184568880) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3375461)) (node (node (lf 14966595743) (lf 8412580088802280210486) (lf 14966595743) (lf 14966595743)) (node (lf 6241689613) (lf 138003608223814) (lf 6241689613) (lf 6241689613)) (lf 1657386792662171696) (lf 94561892663303))) (node (node (node (lf 9740205152083120300038) (lf 1026940568519524363) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90673421238059478307651596) (lf 8634031095177303195712) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1777877) (lf 747674508655378444) (lf 1777877) (lf 1777877)) (lf 2105593)) (node (node (lf 10134659219) (lf 8855392004271011168284) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 8855491123045232099428) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772459235) (lf 747685503771656224) (lf 15772459235) (lf 15772459235)) (lf 3457325)) (node (node (lf 85232590831888008332066826) (lf 8855256905078282829868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 138004279803930) (lf 125908377182403) (lf 125908377182403)) (node (lf 9224444023324234498250) (lf 999906875724578884) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3408241)) (node (node (lf 10805813393) (lf 8412679167994082541622) (lf 10805813393) (lf 10805813393)) (node (lf 1958095) (lf 7453115184498247565320) (lf 1958095) (lf 1958095)) (lf 974947) (lf 963870384875814966)))) (node (node (node (node (lf 1138821) (lf 119856096297018) (lf 1138821) (lf 1138821)) (node (lf 1417349) (lf 1053947873035026490) (lf 1417349) (lf 1417349)) (node (lf 14430134467) (lf 1044917586049024008) (lf 14430134467) (lf 14430134467)) (lf 991351)) (node (node (lf 774704907479523466) (lf 900805692213231644) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449468967) (lf 9150666030031676768320) (lf 7449468967) (lf 7449468967)) (node (lf 121510733373595) (lf 7231916391796985692180) (lf 121510733373595) (lf 121510733373595)) (lf 3260685)) (node (node (lf 1220741) (lf 1080958476085461032) (lf 1220741) (lf 1220741)) (node (lf 3959840795) (lf 138004279656456) (lf 3959840795) (lf 3959840795)) (node (lf 56631493189671) (lf 999900283486847014) (lf 56631493189671) (lf 56631493189671)) (lf 3293511)) (node (node (lf 51129505521677) (lf 8634031084182186917932) (lf 51129505521677) (lf 51129505521677)) (node (lf 40136939708425) (lf 1130522264866586662) (lf 40136939708425) (lf 40136939708425)) (lf 15906676909) (lf 3473789))) (node (node (node (lf 1409359877) (lf 981890281211904064) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1035945568885194810) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1761367) (lf 999900281473581064) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 1433735) (lf 7084369465202851627036) (lf 1433735) (lf 1433735)) (node (lf 62126769446953) (lf 8634040113371674230868) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832853205) (lf 1044923084546768918) (lf 14832853205) (lf 14832853205)) (lf 3326231)) (node (node (lf 12416376981) (lf 981890277923356712) (lf 12416376981) (lf 12416376981)) (node (lf 1581121) (lf 1130488178797658132) (lf 1581121) (lf 1581121)) (node (lf 136904835916005) (lf 1071984266072408106) (lf 136904835916005) (lf 136904835916005)) (lf 3227993)) (node (node (lf 2214846491) (lf 954863182198292534) (lf 2214846491) (lf 2214846491)) (node (lf 6107521091) (lf 1130525564072607792) (lf 6107521091) (lf 6107521091)) (lf 132507192058031) (lf 963856091224653852))) (node (node (node (lf 73735) (lf 1026937269984591883) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 7822320312737077985344) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526426865737) (lf 5682272791614206427148) (lf 66526426865737) (lf 66526426865737)) (lf 2105595)) (node (node (lf 1187981) (lf 8043645193033766928412) (lf 1187981) (lf 1187981)) (node (lf 1499315) (lf 8855491115348650704982) (lf 1499315) (lf 1499315)) (node (lf 17248805025) (lf 1044923084815204378) (lf 17248805025) (lf 17248805025)) (lf 3260711)) (node (node (lf 14564139145) (lf 1117012562409111592) (lf 14564139145) (lf 14564139145)) (node (lf 14161584323) (lf 138004279771158) (lf 14161584323) (lf 14161584323)) (node (lf 61030211084331) (lf 972885284000301124) (lf 61030211084331) (lf 61030211084331)) (lf 3506533)) (node (node (lf 999887088878043286) (lf 9150449851752004452406) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1495254454881517580) (lf 1130525565817438282) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 17248952559) (lf 864785690750451723))) (node (node (node (lf 1138699) (lf 1053962166686400523) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 8486466149786613104704) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711885001) (lf 1044931879968833548) (lf 16711885001) (lf 16711885001)) (lf 2105537)) (node (node (lf 10403111059) (lf 8634040082585348653084) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675685277846) (lf 138002266234954) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15504007363) (lf 101165807747104) (lf 15504007363) (lf 15504007363)) (lf 3309873)) (node (node (lf 120407060603027) (lf 1026915279751823404) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182341) (lf 1130500274231050272) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941613) (lf 1044953873959813188) (lf 1941613) (lf 1941613)) (lf 3359091)) (node (node (lf 12953329821) (lf 8486484158687564480566) (lf 12953329821) (lf 12953329821)) (node (lf 1695945) (lf 5903624711100845686792) (lf 1695945) (lf 1695945)) (lf 679987) (lf 1026920779927552054)))) (node (node (node (node (lf 1204359) (lf 128649974464519) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 963880277192015930) (lf 1368103) (lf 1368103)) (node (lf 8043744303020015894674) (lf 828750301493461000) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974951)) (node (node (lf 647185) (lf 774704901707366428) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 9150539933640156676168) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956933029675210) (lf 7969876226739257507860) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244303)) (node (node (lf 14295474325) (lf 981884780365135912) (lf 14295474325) (lf 14295474325)) (node (lf 4094124077) (lf 1130488178260787212) (lf 4094124077) (lf 4094124077)) (node (lf 13208400242012121219110) (lf 8191237165519779430438) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195211)) (node (node (lf 88521223397525) (lf 8634058105779951190060) (lf 88521223397525) (lf 88521223397525)) (node (lf 14564270277) (lf 1130500274902138922) (lf 14564270277) (lf 14564270277)) (lf 62129856929871) (lf 3408255))) (node (node (node (lf 4630683653) (lf 1035933474257109003) (lf 4630683653) (lf 4630683653)) (node (lf 162730942472230) (lf 1053962166686400570) (lf 162730942472230) (lf 162730942472230)) (node (lf 52232641372183) (lf 8191237149027105013768) (lf 52232641372183) (lf 52232641372183)) (lf 136904835801273)) (node (node (lf 1695919) (lf 8412535038512355262492) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491159056) (lf 8486484175180238897236) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832803997) (lf 1044931880639922198) (lf 14832803997) (lf 14832803997)) (lf 3277083)) (node (node (lf 14563942551) (lf 1116998268757737512) (lf 14563942551) (lf 14563942551)) (node (lf 141300197695665) (lf 1130500273425743892) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835915977) (lf 127555698294832) (lf 136904835915977) (lf 136904835915977)) (lf 3440987)) (node (node (lf 2080595991) (lf 1035927976698921014) (lf 2080595991) (lf 2080595991)) (node (lf 58829979607107) (lf 138003608961118) (lf 58829979607107) (lf 58829979607107)) (lf 1080995317913796782) (lf 1116978478555529244))) (node (node (node (lf 1122439) (lf 1080980466318344203) (lf 1122439) (lf 1122439)) (node (lf 8633859947400709554314) (lf 8486403099391829803072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 136903762043093) (lf 693631313126834188) (lf 136903762043093) (lf 136903762043093)) (lf 2105565)) (node (node (lf 1319057) (lf 8855301932278463594524) (lf 1319057) (lf 1319057)) (node (lf 12282388627) (lf 8855464095949909688410) (lf 12282388627) (lf 12282388627)) (node (lf 1777825) (lf 792718201510559770) (lf 1777825) (lf 1777825)) (lf 3522857)) (node (node (lf 972878684649324680) (lf 1117021358502264872) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1017928978064244931) (lf 1130496975293464602) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 58830516477995) (lf 122058139484230) (lf 58830516477995) (lf 58830516477995)) (lf 3457383)) (node (node (lf 10625612834976808796176) (lf 9150485880549023481910) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5302214727) (lf 1130534362850115672) (lf 5302214727) (lf 5302214727)) (lf 16175177905) (lf 100064618299446))) (node (node (node (lf 614411) (lf 1053967664244621323) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 8412697187890150195264) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794139) (lf 1044942875085275148) (lf 1794139) (lf 1794139)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 8634058096983858167836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 1130484879457419272) (lf 12953526455) (lf 12953526455)) (node (lf 1876069) (lf 999887084515278880) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 981871590655615114) (lf 7379562415175108132908) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8412670170696942895236) (lf 1130514567882424352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742765) (lf 1071967769371164742) (lf 7315742765) (lf 7315742765)) (lf 3408249)) (node (node (lf 3422871587) (lf 8486529194683838267446) (lf 3422871587) (lf 3422871587)) (node (lf 1646737) (lf 666607516339306504) (lf 1646737) (lf 1646737)) (lf 2023635) (lf 1080963973643681803))))) (node (node (node (node (node (lf 155659) (lf 105562176487482) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 9150639002936354357302) (lf 1400995) (lf 1400995)) (node (lf 6107603027) (lf 5682272789415183171592) (lf 6107603027) (lf 6107603027)) (lf 1859795)) (node (node (lf 1155085) (lf 1117019159478976523) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 8634103152771341254720) (lf 3288719399) (lf 3288719399)) (node (lf 50033349713947) (lf 7231799298206673846292) (lf 50033349713947) (lf 50033349713947)) (lf 3227913)) (node (node (lf 10182981046450943836164) (lf 9150638988642703196188) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581241) (lf 1130496974085505032) (lf 1581241) (lf 1581241)) (node (lf 15369789637) (lf 828755801064947750) (lf 15369789637) (lf 15369789637)) (lf 3408193)) (node (node (lf 18143888236557) (lf 8486367059599694495788) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 1130496976098770982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 1071984268219891786) (lf 7315693613) (lf 7315693613)) (lf 3539321))) (node (node (node (lf 1597579) (lf 136348770959418) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1080973869248479290) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102762974726246480931749908) (lf 1044926382142177288) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130791)) (node (node (lf 1302673) (lf 8043555121041219354652) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 9150566955237920948296) (lf 1450033) (lf 1450033)) (node (lf 6241869909) (lf 127553281507348) (lf 6241869909) (lf 6241869909)) (lf 3195157)) (node (node (lf 84023517546408279781031942) (lf 125351036928040) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362559543) (lf 1130500272888872972) (lf 4362559543) (lf 4362559543)) (node (lf 1108016365787996386) (lf 7969903258232626429990) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3490125)) (node (node (lf 121506840682637) (lf 8634112148975479734316) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638143177) (lf 1130525563669954602) (lf 15638143177) (lf 15638143177)) (lf 7449960551) (lf 85771235573788))) (node (node (node (lf 10000375941) (lf 1116998269764829248) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 1117018059967332410) (lf 32438747504683) (lf 32438747504683)) (node (lf 1108004270019068054) (lf 127552476200968) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1153058409375531192)) (node (node (lf 3288473613) (lf 1026906483658801180) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607889) (lf 9150621005030519259220) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967070935) (lf 1044942875756363798) (lf 14967070935) (lf 14967070935)) (lf 3178785)) (node (node (lf 12416458901) (lf 963886874261880872) (lf 12416458901) (lf 12416458901)) (node (lf 1153027619828400288) (lf 1130491477466808342) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1117024664621465828) (lf 999895880608301104) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3318163)) (node (node (lf 778271) (lf 7822284278442500816950) (lf 778271) (lf 778271)) (node (lf 1053962173398212746) (lf 1130525565414785092) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1974385) (lf 117656804573224))) (node (node (node (lf 9740061023700435124228) (lf 1053959967663112203) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131661) (lf 8043735284817523802176) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711885015) (lf 1044923083875680268) (lf 16711885015) (lf 16711885015)) (lf 909407)) (node (node (lf 1812127763) (lf 8412670146501176623132) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 8855491117547673960538) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 1044953871141240858) (lf 7181475939) (lf 7181475939)) (lf 3309867)) (node (node (lf 50031738724379) (lf 8043600165833586163756) (lf 50031738724379) (lf 50031738724379)) (node (lf 6778691653) (lf 1130514567479771162) (lf 6778691653) (lf 6778691653)) (node (lf 13355938164155175485482) (lf 127558248497246) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506539)) (node (node (lf 106113677910173) (lf 8855392018564662329398) (lf 106113677910173) (lf 106113677910173)) (node (lf 7449862223) (lf 5903588682303826657288) (lf 7449862223) (lf 7449862223)) (lf 958563) (lf 864791193341919286)))) (node (node (node (node (lf 548899) (lf 116553870163979) (lf 548899) (lf 548899)) (node (lf 1417379) (lf 981890277923356730) (lf 1417379) (lf 1417379)) (node (lf 14295916739) (lf 7453160220494521352200) (lf 14295916739) (lf 14295916739)) (lf 991349)) (node (node (lf 6346382602072256233604) (lf 819740897712603164) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 385067) (lf 9150620994035402981440) (lf 385067) (lf 385067)) (node (lf 12765561280206010400794) (lf 7969714097152671875092) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3178765)) (node (node (lf 10537312403) (lf 954857684640038952) (lf 10537312403) (lf 10537312403)) (node (lf 4094124075) (lf 1130514566271811592) (lf 4094124075) (lf 4094124075)) (node (lf 15906676933) (lf 101166210400294) (lf 15906676933) (lf 15906676933)) (lf 3211591)) (node (node (lf 51129237069837) (lf 8633977040986658373676) (lf 51129237069837) (lf 51129237069837)) (node (lf 98531217821735768159698950) (lf 1130511269750145062) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906726061) (lf 3391869))) (node (node (node (lf 7158066364012550996100) (lf 963875882433953856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1053958868151468090) (lf 127005875298467) (lf 127005875298467)) (node (lf 990910679573217428) (lf 882806691161735176) (lf 990910679573217428) (lf 990910679573217428)) (lf 16577781943)) (node (node (lf 1433739) (lf 8855211860285916020764) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 9150620998433449492552) (lf 35737416605713) (lf 35737416605713)) (node (lf 6241820701) (lf 5903651740395191353366) (lf 6241820701) (lf 6241820701)) (lf 3227927)) (node (node (lf 7896026205551422750854) (lf 900825483422728232) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532527) (lf 138004279689228) (lf 532527) (lf 532527)) (node (lf 1108016365787996326) (lf 127555698245674) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3490133)) (node (node (lf 990878240020267148) (lf 9150666019036560490540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 138000521019440) (lf 1663051) (lf 1663051)) (lf 132507192090855) (lf 900805696709787676))) (node (node (node (lf 13221666949) (lf 963886877550231636) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1080992560946430010) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106603593) (lf 1044957168468213768) (lf 48934106603593) (lf 48934106603593)) (lf 892989)) (node (node (lf 9731940489) (lf 7379562406379015110684) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564880016) (lf 9150566962934502342742) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14967054497) (lf 828750302701420570) (lf 14967054497) (lf 14967054497)) (lf 3162407)) (node (node (lf 12416458889) (lf 981902372551442472) (lf 12416458889) (lf 12416458889)) (node (lf 5033746499) (lf 137998776188950) (lf 5033746499) (lf 5033746499)) (node (lf 1117024664621449416) (lf 1044953872617635888) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3391845)) (node (node (lf 10671579287) (lf 8486367065097252634678) (lf 10671579287) (lf 10671579287)) (node (lf 7315431437) (lf 16846225478) (lf 7315431437) (lf 7315431437)) (lf 202317723697200) (lf 94561892663307))) (node (node (node (lf 13490004101) (lf 1026940571136852058) (lf 13490004101) (lf 13490004101)) (node (lf 11068532865973856059404) (lf 8855392024062220468288) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 136903762026697) (lf 7453250294686092181516) (lf 136903762026697) (lf 136903762026697)) (lf 17249018049)) (node (node (lf 10403094675) (lf 9150539909450900865052) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 137997837049864) (lf 135802102669463) (lf 135802102669463)) (node (lf 15369789635) (lf 7231916398394055458848) (lf 15369789635) (lf 15369789635)) (lf 3522861)) (node (node (lf 85232590957989897477251082) (lf 864785690750566444) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377215173) (lf 1130534358689366042) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224444023324234498218) (lf 127556502732868) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3441009)) (node (node (lf 12953329821) (lf 8634040096878999814198) (lf 12953329821) (lf 12953329821)) (node (lf 14966972619) (lf 7969624018563054534664) (lf 14966972619) (lf 14966972619)) (lf 974931) (lf 963870385144250422)))) (node (node (node (node (lf 1204357) (lf 125351036928011) (lf 1204357) (lf 1204357)) (node (lf 1876141) (lf 1080969471201902650) (lf 1876141) (lf 1876141)) (node (lf 14430134419) (lf 5903651732698609958920) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 139271) (lf 954848888546983964) (lf 139271) (lf 139271)) (node (lf 909359) (lf 8412670170690432434248) (lf 909359) (lf 909359)) (node (lf 122610245066907) (lf 792714902975676436) (lf 122610245066907) (lf 122610245066907)) (lf 3293453)) (node (node (lf 14295408773) (lf 1116987273641295912) (lf 14295408773) (lf 14295408773)) (node (lf 3959775259) (lf 1130534357481406472) (lf 3959775259) (lf 3959775259)) (node (lf 61029808136231) (lf 127555698212902) (lf 61029808136231) (lf 61029808136231)) (lf 3342663)) (node (node (lf 33537050976269) (lf 8855392013067104190508) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964745) (lf 1130525563401519142) (lf 48933166964745) (lf 48933166964745)) (lf 1957999) (lf 3506557))) (node (node (node (lf 4630585349) (lf 1026926277217255488) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1117010363385823290) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 52232775721031) (lf 127555697967112) (lf 52232775721031) (lf 52232775721031)) (lf 1693419988264583256)) (node (node (lf 1695879) (lf 7822239228152575868956) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 8855401042256591503444) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832853149) (lf 828753600967917590) (lf 14832853149) (lf 14832853149)) (lf 3162395)) (node (node (lf 14563860629) (lf 1026926274868150312) (lf 14563860629) (lf 14563860629)) (node (lf 4362477601) (lf 1130491477332590612) (lf 4362477601) (lf 4362477601)) (node (lf 128108608659657) (lf 882806693846089776) (lf 128108608659657) (lf 128108608659657)) (lf 3277145)) (node (node (lf 2214846487) (lf 963870381587251254) (lf 2214846487) (lf 2214846487)) (node (lf 7181262915) (lf 138004279984176) (lf 7181262915) (lf 7181262915)) (lf 131407411994831) (lf 963856091493089308))) (node (node (node (lf 188423) (lf 1026937272601968724) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 7896107289032050409536) (lf 129204227498147) (lf 129204227498147)) (node (lf 1549287205854937160) (lf 828744804203675660) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 2056429)) (node (node (lf 11879456905) (lf 8412580074508629049372) (lf 11879456905) (lf 11879456905)) (node (lf 1466531) (lf 9150639020528540401750) (lf 1466531) (lf 1466531)) (node (lf 1810649) (lf 8781370839695903424538) (lf 1810649) (lf 1810649)) (lf 3309863)) (node (node (lf 828750302433935496) (lf 1080989262411497512) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235326147) (lf 1130534358420930582) (lf 15235326147) (lf 15235326147)) (node (lf 59930564976683) (lf 127556503666756) (lf 59930564976683) (lf 59930564976683)) (lf 3539301)) (node (node (lf 1318945) (lf 7822320307239519846454) (lf 1318945) (lf 1318945)) (node (lf 1495254456089526284) (lf 138004280197194) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 16175194289) (lf 864785695783780396))) (node (node (node (lf 106507) (lf 1080983764853276683) (lf 106507) (lf 106507)) (node (lf 11611234445) (lf 8634040102376557953088) (lf 11611234445) (lf 11611234445)) (node (lf 1777865) (lf 101164465569804) (lf 1777865) (lf 1777865)) (lf 3187075)) (node (node (lf 12013723795) (lf 8855401011470265925660) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 138003608412254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 127555698163744) (lf 15504007331) (lf 15504007331)) (lf 3359035)) (node (node (lf 120407194820755) (lf 1053936877918699564) (lf 120407194820755) (lf 120407194820755)) (node (lf 1026937276696404162) (lf 138001058627616) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7584194667) (lf 1044957172494745668) (lf 7584194667) (lf 7584194667)) (lf 3391859)) (node (node (lf 1581217) (lf 8634058111277509328950) (lf 1581217) (lf 1581217)) (node (lf 16174932169) (lf 6124985639985762959368) (lf 16174932169) (lf 16174932169)) (lf 13651122103079349665842) (lf 1035927976698888203)))) (node (node (node (node (lf 1335431) (lf 128649974464523) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 981894675969933370) (lf 30239321546787) (lf 30239321546787)) (node (lf 1744981) (lf 720650711867850760) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 647199) (lf 7084324429206577840156) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 8412679177889687191624) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675162) (lf 8191237155624174780436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260687)) (node (node (lf 14295408773) (lf 1026920777309929512) (lf 14295408773) (lf 14295408773)) (node (lf 4094124061) (lf 1130491476795719692) (lf 4094124061) (lf 4094124061)) (node (lf 13208400238163494748198) (lf 909818389160575014) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375437)) (node (node (lf 88521223397517) (lf 8855419034664868462636) (lf 88521223397517) (lf 88521223397517)) (node (lf 15638012101) (lf 138001058709546) (lf 15638012101) (lf 15638012101)) (lf 62129856929839) (lf 3441023))) (node (node (node (lf 9463472261) (lf 1053947873035026443) (lf 9463472261) (lf 9463472261)) (node (lf 162730472685576) (lf 1117012562409111610) (lf 162730472685576) (lf 162730472685576)) (node (lf 103367511405016791359471638) (lf 1044942874816839688) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1153058410315186392)) (node (node (lf 7600842271574581133446) (lf 8633895967397272535068) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 9150566961834990714964) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 882806692101259286) (lf 1826911) (lf 1826911)) (lf 3293467)) (node (node (lf 12416376969) (lf 954873077803057192) (lf 12416376969) (lf 12416376969)) (node (lf 106115221553312) (lf 1130514567077117972) (lf 106115221553312) (lf 106115221553312)) (node (lf 136905372803301) (lf 882802288686039088) (lf 136905372803301) (lf 136905372803301)) (lf 3473755)) (node (node (lf 253979) (lf 1053942375476838454) (lf 253979) (lf 253979)) (node (lf 99740291233317385788735498) (lf 16846225592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8855513644349823500462) (lf 1116978478823964700))) (node (node (node (lf 1237127) (lf 1117009264881107028) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438154) (lf 8633977051981774651456) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14564384981) (lf 7969687071156861091852) (lf 14564384981) (lf 14564384981)) (lf 1941725)) (node (node (lf 1450129) (lf 9150449837458353291292) (lf 1450129) (lf 1450129)) (node (lf 1515699) (lf 9150612001129799385178) (lf 1515699) (lf 1515699)) (node (lf 2105505) (lf 127555698114586) (lf 2105505) (lf 2105505)) (lf 3162411)) (node (node (lf 972878685320429704) (lf 1117024657037197352) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1613893) (lf 1130500273828397082) (lf 1613893) (lf 1613893)) (node (lf 13355938164705535475786) (lf 15570763846) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359083)) (node (node (lf 1297054836638056464) (lf 7896161326730020814902) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 6375989323) (lf 138004280361054) (lf 6375989323) (lf 6375989323)) (lf 17248952553) (lf 100059450884107))) (node (node (node (lf 1155211) (lf 1053967666459263076) (lf 1155211) (lf 1155211)) (node (lf 15906218125) (lf 8486484164185122619456) (lf 15906218125) (lf 15906218125)) (node (lf 52233044189259) (lf 909804095509413900) (lf 52233044189259) (lf 52233044189259)) (lf 3318163)) (node (node (lf 1220629) (lf 8855419025868775440412) (lf 1220629) (lf 1220629)) (node (lf 1515703) (lf 1130485978969063432) (lf 1515703) (lf 1515703)) (node (lf 13134604257418382426180) (lf 127554086813728) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244351)) (node (node (lf 981870491076804746) (lf 7822284272944942678060) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1026937276495052932) (lf 1130522264463933472) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584194661) (lf 999917870841004102) (lf 7584194661) (lf 7584194661)) (lf 3424633)) (node (node (lf 6644097059) (lf 8634103147273783115830) (lf 6644097059) (lf 6644097059)) (node (lf 1974417) (lf 7969660047360073564168) (lf 1974417) (lf 1974417)) (lf 2023603) (lf 1080963975456096310))))))
set_option maxRecDepth 524288 in
private def p27195 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ac76c8e290d753bf67468a149df71a8412686e78e8e1b9a77cc5d30b793bde3248b9d1ddf020c70947038c9207ec3818333062e199c5b68eef16dd1c0e32486ff0e061de43a386d30d4208ac050851307ce37a414e85c49deb3bd45b74ee1840e3b8277ac31717551c5e38287169de701fc324827504bd3bc632483db1cd62e6c777c29d1ddb174c2e04eeb8d360282774c6a702093a2606480c316e23a245904ee781ca038c5ad8df716913b9618b8b9c9dc7020c75d4ee18c92020c13982609dbf0c5c0b54edb80aa030c76d4edd8192030c5ba8ebd163d3b6e04580690d0e1a4a76cc0e702453b5e18b824c9dab018474f4ed380f6093211ec23d1da31b6c3c14ea79d4e028274ec60f1d3905f604086590c960a6c16480a701a605f46f280ef03613b3e19082ab06713aee3248eba9d9b3aa475f82ff1bee18142fc82f48df31e4437c4ecb80aa03240db81dd024638a43654ec98c960fd42644ec78cb2195474d4ec585fa0bd2761c6e70e8e1a5a760c0d304f60b2275fcea905fe2d8275ec07f01a609ec7294ebb841a0a7c1314eb99bee192405d81d10b823ade5a98eb58cce2d5a759c29b04653ac631c8eaf8ca61df43c8878e8db71dcc36d4ead8bf2180c225813d08853aa67468e9303ee3aa2755c017007e06c40bf4ea99d1a3a4c32a8e8e9d4f1dac34f4ea5826a3a8e09883429d43175c2e04e9f85361dc274cc6590172029c0e48e9905913a7630a86389d3712fc2704e9984f606c239dc7910e751dfe3c0877e8e571e443954e9788c61382747c30706853a3619a86491d1e3a32749c6491d253a56324897706562622749ce8f14293a4602c86491bf2088c7218b5c9d1f0cc4324832b13a13a3619689be8de7094c37186e10ef21e2c36986f31bf239041968513057a171c2dd4e8b81021924130825f005202e46f24e89839238626fbc1cf1bed3a1e040864b01de06840bf4e2381a2388a353c6a70f161a12742cb5d0ab62d9a6d7cdaf16013a0e21e80e71cd13a061f680be9cff0a141438b869bd70f8c5c84b35814e02b46f54b199cfe2cd458c818516392cd60c88187166939fe59b8b5903122c7a73ec0cd163d39ee5be81b716a116b602c869f0daa02842d6822a9c1f028470786e08dbf1e2436f4e7987b6398c33b4e7783f6145c1154e7580b237e41148517174139ce0918b4a9ce3032c0638afa9cdf1b2c343c7790d0d396e02c823b1cb539b62ad8b929cd70f945c84e6980ae028471381269ccf192c21a843d09922e5a37bc79b0ded399628b8bce9cc7192c730c6491cbf02141e34e5d819a032c5814e5b806a019a72ccb930a2e2f2a6f9c78b0d210ae66f982b89b4b2d6c28b8b648eeb17dc3298da50ee9395e06a8e538092023a727ce4f1ca539563c586e08deb1bd43694e5380fe00fc0474e518c92166c5244e4f8cb204e471ec133035526a632c803f008206ba38ac59b135119fe1f48e3c8cef0f841f28bca800b1b3c36b86770cfe1a0c38a80049c9b1a740504005800a01aa725c0a107121a74724c7790e21391e13b825e9c8b016402d8b909c8707e41314e4183f6089271fc517069e0e3a71ec07f1c77192c32483c69c730d3c21e838e9c6f00a41314e359c322dd2719c3e5175d37de0408df69c631abc0914e2f80ce00040914e2d808636f215dc2bb014138ae04283e9017d19f633e80a09c531de43574e278d5e1bd63bc869c8cfb19f434f42bb8d420aec33f86f4800b00141c44e2580f201ec5ae4e2380fe06946f54e218f121aaa70fc0671bdf02846f786828d7b1dac35e49a7935616844d34e1d866a077233ec67d0d62048a70dc1bd024538660cf8e089c2f1e243674e158f161ae2709c20704c538463c4870c9c1f1e2c34d4e0d8d8e077a705c1dd014237bc3634e098c96381e040817c9bdb37b40c3807f1661381609180670d561e243414e038d9238063c586a69bff1e443b04dfd8dae028433f86a09bef192c6fb4dfb810237da6fcc1fb044537de07a81809beb0adc6f9c0a11be31bc46f7c7890d3137b60c18185030e2d0c5988deb808e023a6f4c3e317a11dc610282328d031a043b84de7808a36b26f2c64b1bc702040c04de188ba190a6efc53d0c7d377616a82e49bb718ac18086429bb30ad44d24dd7840e012410d4dd586160b9222fc40b08be374e25e8113085d374618486428e5b1e04396473985ca013410d47318f361ce2163c79b0e610b0616382c1017d373e235866d0c7d3736288865f0859372e309844f080a108a6e4c66d0c8d371e36787890de137163b586b09b8702c405b802e9b831844282820b8ca61d443c0879284130824105860c9b7f189c3224dbd80ba0eac0394dbb88ea191a6dcc05d01ae01ca1d2c05d074a01ca6dbc0db06760b3a6dac10b041e00ba6d9c29d0b85112622485fd088936c626f84d90cc1134626884cb0cc136be5878485162536ae04283531b5536b602e80d9074201ca6d5c3e9078536a610c8213005d369e24486530e7236963cd878c9b47083412d4da18c1e18e42808d9f8efa1d3e3c8874e9b3b194c37687730f29366e30585fd039e0bd26ccc4a90772123a6cbc3f507fa02fa6cac5fd1b2719b41828d9188f2190a6c7c323064a262a6c6c8dd064222ba6c5c40f082200ba2cfc59d0b3e02826c4c5830562173a134c2b10b0609a231bc60f0c6d) (q (ReplayFast.packedGroup 6 0x3bdc1138ef30a2617145d54b41819205f40d980b916821a2c143828d16be3bcc5ae4b4182fa02e411d8ec116bd0ca605d80ad1c75087e0be8183019204840d980bb015a0154325864916b601e40738ed90d621abc3b587790d3e1aec0b5816d043e0f1c5c9421f80f206cc30285f905f63a3419483bb014105f60d980bb017202b4325864903a2072410f8e1d1e3205f47448b9716e23ca45c78b871d16098c1328029005a05fc1e48183172601f45a0833717123c54779876b16421a540454b419e523a240ee8ecb0d9a3b9c3b58b390d2a3a1c0458b2082fb02ec056864b0c923b8c5a08e2f1e4a05f2717c07b00ee01f45918b378cfe2e8a0becee31e3238740e481b300aa05f45b980c91c5e028434e8b370ef200047184e2f9dc602ec05c8649052e0a245d58ea117392cde70e81c91dc62dcc0648f190366029c05c80ad00aa192c34c869d0f121de434786c70d5e048c75c80e1066a0cdc0bf8b9d03060b2459b8265011505f67178f191c3a06cc02a817d00023b6a0bece2f1e3238740d980ad00aa192c0be817f01c23b6e09186b10ed61a7c76d4e2f8392018c0648e5d01863c8c5ba417d8392018c0be8e2f02fa0a3c0c181c9036601540508699166e1e2479786c704ce077c5ba417d830606cc02a817d1e463b6c59bcf191c3a07240d980550d321a743c487790d8e1abc09180e303be2cda798c2ff05e92cde58f8e87166d3c8e0b18ecd039202ec05c864901922c7c33f8f2316f905f60c181c90cb2195404381b11e5e09940be82e306853cbe06181b300aa022c348878b0d363b6e14780a096833b8c78c8e1d039207440d980a7017202b402a864b17022e9c064807b051e3b6c05086990d3a1e243bc868f0d8e1abc75c8123066a0cdc070800101c62ed40bf8b410592060c743826501162cb276dcee303a22e9c03d80bb017202b432586491e5e2f541e48bcd00560d4c1f2817f178e2f840c18037072a19fc2e08b2d0bae3b6c1338bb49e5f0f745e64f199e320744173821f172e3b8c5d381631d9a02ec05c80b3015a192c324823317be00b42d483c917c23cb62ad8bd49e33087c05c80ad0c923c645c78f2b9c262e1a5c7c21f1bd6387474481631d9a06cc05d80b900aa192403d828f01421a743bc8711171e2e4c2ad8b9b0b8a144c71c8b909e5300cc01a8b211d0e2ce25c7c21f1bd6387405d80ad00aa192c32483c917220d241a9843d070e0e545c74f19817602b432586491e323c961ef83e31e430f1c5e54f199e321c443bc869d1dc607240d980551e4a2dcc0648f21175201f42d480a11e4f0a5c5d54f259e321c443bc869d02c63b340e481b3017602e402a80630c9201ec14780a1019239745ba8f211e47156c7508b849e333c64790cee305ce07240d980bb017202cc05680550c9619241198029005a05fc1e4818316fa2e8c064807b051e028434c87890d8e0cb40ee4f199dc60b9c70e81631d9a02e405980551e32156c11c85131c722e8278cc2e71e32387278fc2e70ee302e405987709e3302e405980550472144c71c8bd10b522f3a783c39507113ad619a82ce9c3b37dc0e88b53043e2d245aa8eb50b5302ec05c86490a46171210fc1c903a237dc0d980bb01720154324821f0b522d1c5a980c905263c1470e8f0701421a743bc86d31dc22d2c0fd822b0a26171475a4f01817202b43248df90446390c5a54e1d9bee16a414981c9168e032410f86050bf2087417d80550caa0d145a6823b066e1f9470e45a98392018c78085a91c5f032472e8b748b533c0410f81631d9a07240e881b3017602e402a8e2f04762dd477b85a90ed63c52717c21f03660a4c3454e05817202b43248df90446390c5b9468b80aa1a2c3a386d70446002c0018e048d17015434586b31c5d3c4e1f38de88deb1bd41144f018172029c78082cf03923c3410f81631d9a07440d980bb00aa3c4c2d4876b1e32072478a8b830ba62e1278ec64b1e370cac4dc4f1982c63b3405c80bb03a2029c78082cf1e2602b432586490ab6199c78bc3c717a93c5636686b1036602b402a864b024603840bf818303bd3c4e7708ba71e2a2ea2780c1c91e1a0cd478081d11dc22e9c5d48f131e2b174c7884f139dc202ec05c86490b823c463338baa9e1f3b845b94f0d814e02e406480c317062c7c13d8f0b8bc20b32780c21f02c63b340e481d1036602ec05c80550c9216a43b586b10d9a3ae45c08b830cce3bb45c24eb9836602b402a864b024607740708f00843f0bac0e48df700aa19545a380c90526087c1a28e9904760cdc70e8331101138766fb81c9168e0cdc0e88b531e0a06cc05c80a10d321e2437882bd0b8e3ae21dbcea116ad087e6fb8e1d163600cc0e88b531e0a0a4c0e48b47019206cc02a80b91e0e028434d878b0cf21a643c486c70d061a3c0b18ecd014e02b43258067043e0edc0bf818303ba022c784c33504ca0b221dbcdf7017602b43258649005603841e48011076e2d4270ecdf703a22d4c782829303922d1c06481b300aa02e478380a10d321e243638e871c3a3af2783c07b00ee2d2c7798b1a9e0b0f8c5a74f01830605fa74cc2eb169938760c181c91bee06cc5a38e1d1d3116a614681fb00f6192434f86d5014208ac28985a90b8a3c02781c0c10192030c5ac8b1d067609ec2f082d09e0337a45f04eff81ce06f403d831705d6) (ReplayFast.packedGroup 6 0x1a840508e3b8196175c5a6470384762d343728b548d2f00c41db866716a50ede018817d0c0a17e432481d305f62d145a483b704762d345aa8ee116960c5c3728b570d2e08842d389be8d2f00c40e98b49076e08ec5a68b550dca05f45a28ee116960c5c34b86010bf219242988a488d2f074c0188b49076e08ec5a68b550dca2d5c0be8b451dc22d2c18b86970b36178452546e5817602e43248eec8d2f18042fc8530876f00c40e98b49039a2d1c30285f905f60edc7468b350b3e05f45a28079052603240d980bb00aa1a5c36b87470d4202841dd8e6316a11a5e14985ad865a088a1dbc03103a62d242cf8293017602e402a8649076e089428985c516ae145c5a7459f817202b432481f903f6098c5a543b780aa00c40e9817d168a2d240e68b4701920edc03c82930c0a17e417d81b3017602e432a86490dae1b3c3a387890d421bc42d68e99068a0af474985c70b3e17045ab45ad83a600c40e68b47019205f45a2807916920a4c0d980550dae1d1c35080a10da61de43718697017602e430085f90c9216b45a581fb062e094c2d58b570dab17142e085d30a5916b60be81d3168a01e40e68b47019202e4056864904be3bcc1328e3b16350ede03c8293036602ec05c80ad0c96192478086d70d9e1b4c3a387890ef21a8437886ff01420ccc18b8b4b04c6097c016826507920adc5a88b4d07c20eda2cec3e516f500c6018859d0daa048430285f905f60a4c17585ad0e0607ac3724e0584ca097a381c29302fa02ec05c80ad0c9239fc74886cf0f121bc43338b6f0b82171c3818b5f01960af2381c0bb0c9202e42e0817d0ba62db22d6c2eb052605f40d980bb00aa08ec2d68b591cfe2d845af8b6d06763b8478187e50e062d722d6c23b05d60a4c0d980bb01720154324807903d62dd47868f0f03f60c5c19986ff0e021de43b586d30b5a08ac75c8b849b8f0a1c05d80b90c9217142e085130b8e08946e382bc8eef098c5b945f78f221ddc2fb46e580aa06cc70286d70e8e1acc76c46d5866a1674018812102fa18142fc82eb05f6394c73f86d50dca2d0619589188dcb029c05c823b176a3b9c5ef46d580f20bac14981b3014e02e402a81cd1db21ac43b586d50dca381411d8b751e1e0b240fd8b409dcf17841674e898ef21abc76c4e7f96d607345ac4e53824205f425f81eb03a91676018812102fa02ec05c80ad0c9618142fc86490c062d6c5b881cd05f62e5c2ce8b35090a2e4c1e48b91089600b421e8263170e0c5c4dbc32d136d2cd61968f1c8b3b00c45b881cd172e37ac05c81210c0a17e417d817d16b601e40d980bb015a015432586490b3a2e6c2e085c7166a2e1c131825f005a09941e48b93090a38741618b8901960a2415d4e1d8c962ce64e58331141d2cd60188b71039a2e5c090817d16b6192c2fc8603062e2cd450784c10896283259ac0b900622dc414780bb0c9216745cd85c10b8e07345cb8deb03ce2cd45c4833b17192cd60be8b5b00f206cc05380ad00aa032c15d826504ce394c590459d80622dc40e682278cce2e5a018c1b31d122cd470e803103ae02e405680550caa1924149859d04be2ce40738ed91d961abc0c181870ef2089c37f834506660c5c75e8b22967305f405c80a716be3c2c5b6459d966a06cc7448e1d024218142fc82fb006205f405d80b90c0219242ce8ecd16be089c16185c116de3694298859b140916760d980c90526075c05d80b900aa192c32a864900f2039c76c8ecb0d621abc3b58779044e1a7c37f83450586028419985c1062e059c71889f70b3a27e259ace8902fa00c40d9805516b6039c76c8e7f1d961abc5908183030a1de459c86ff166a09dc5c3828f1db70c5c1994e8982fa0bac5ad8e89030a2ce41718b8c9d1305f45ad80c9036602e40568649171e0c5c7954e7f82fa2d6c03c8031019206cc05c80ad0c92061c0ee8b8f0d9a0c5c3b58b870d2a097c132803301152e3e0738079043e05aa355c0470121087e35c878b0d92077a018c32d066a03240be81b300aa087c1138b5b00f23b6435586b10f121dac34786830d3e2e3c05080c9014e02b402a8e8900ce00c40198b211d7a023c5c482771cfd3a260be8b5b00f20cd406480a701720aa45c48ebd05922c841328e3b80663a225c7c0bb017218042fc86491cd62e6c2e2833717123bc4296422782fa06cc05d80a7017202b432586491c3a089c5af8ecd1dc20b3c5b685d316de0f1c742422783663874064805500f23b64358876b0d3e1b541138b8e9c3b032411d82870d15089e02a81b31db21ac43b586ab0f121a3c1138e1d1c753ae628985c49c77032405380b900aa0b2416782651d7238ec14a8e310ba63b845d44eb980f202e4056864903f2000c1318b231d13061c0454e3b80f206cc36a80bb0172192411585130b8a16b4718cee11755387602a81b31db21ac43b586e500f2029c05c81fb051a0b245a0c2651dad089e06481b3017201545a080791db21aac35887890ed61a0c34f86d5044e08ec7608b8f836602ec05c86491dee07ec14680a1045638cc28985c51771087e19a81d702fa19640d6821f168201e432c81d702fa06b402a81b316823b6435587890d061ac43b586d5044e08ec35787790d76039c0c180b902d62e3c77b82451dc92e3e05c8ec0844f03240d980bb01720154324868b00ce0a1c14682950006))) (q (q (ReplayFast.packedGroup 6 0x2edc0d980551b8e028434d878b0dc20c5c199824d04ca08e2199cb8306523a4418b817d00623b8c7128bb7036601546e380a10d3e1dac3808169014e02e405981f91dc6371c30085f9046a08cc29382e70bc23ad4199423997060ca4748831702fa00c47718e25176e06cc02a8dc701421a7c3b5870102d2029c05c80b30c0217e416682390bc2149a11cc23905920b9c19a83329db30154050869f0ed61c0434e87790e221a6c3c586e1072a0d2c1c48513046a08e40fc82e7049a3c241994ebf840608042c487749d2300c4771817d1d1b3b347428b6e9cff2cac5988485077f156c1df4e39862a37c61888774971f05f40188ee316ba06cc02a8b8e9bd300c47718b7302fa2d740d980551646061c3338ba7171f074c5a58ed9171e0c9c0ee4dc7851e3c9a5e3cb63006e0e540344bb7970600c4771817d03660f941f1867716de2eac5f0867f039a074c5988317170a2d5c0c38b8e970705a405d80b90b531924750416982d202ec056864b0c9216a45d783dd078e2ec237fc3250ee90ef61478317001a003c0b883bd04a516a60be80311dc638940b48b9d051e06cc02a80a1176e1a743bc86af02fa05a45af8031036601542d48bb90cce2ed40e98b4d01ce3c7c09143b78cce2ed20b4c17d00623b8c71281b3017602e405680550c9619241db85c50b52144c14481690396073437f80a10d3a1de43888b8317be2d5471c843d17ae0e3c1a483c8970705f40188ee31c4a0a240d9805501421a6c3c586b901762d945e68ba1169e0c5c0738171090a398c5e546ff817602b432586490dfe2f341ef8f208dff02ec056864b0c920f8c1ee8f1682d30edc01885a902d22e0a1dbc3b700623b8c144816902fa38940d980550caa19246f486ff0142371c34e8b5916e60d143bc8317142a1c442ad8bc69b8f07340b480311dc60a241db8de902fa38940d9805501421a7c3b587010cce39fc5d383171b8d37a60be80311dc638940d98055170a3bd40e68be11bd2028434f876b0e02371e78f8332876f00c4771828902d205f471281b3017602b402a864b0c920edc5b78b851dea072c0e68b5717c2039c6f480a10d361a743c587790d721c440b8848517b20f245e8834906a610f41c3839517910ede02a817d006205a477182891c4a06cc1db8dc70ab61bfc050869d0ef21c445e3c6ff017602b402a864b0c92199c2d38bc7039a2df41e48b7b06920d4c1c4839516f12f1e05d80ad00aa192c3248bd507922f341a48353178d1bfe2ce83e70dfd0ede7128ebf076e371e5b98771839a1ce63338ba6876f06cc18b8667076e1b843c5869b0142167437fc3e5039a2f321dbc64904a20aac4944169866e0edc01880bb0c9202e42e0865503ae0d140b482890e7208140188ee302fa3bd45b781b3017202cc02a823317820b9c176833316ae3a2437f473980621dc40be80311dc638940d980550b4a028434f876b0e021a643c486c70c96192417383330b363afc540816703b905a632a81d7006202ec32480b9076e17041a28ee302fa192c39c83371506285c548824b17562d74333816902ce0cc45d381d31d962d2a39cc0311dc602ec32480b9076e1704144865503ae0d140be81b300aa0cdc71286490576285c54885ab1de90ede0be80311dc638940d980550caa195c2e387390bca0a241db8265050219fc33b8337057519de33b8bd107ba2f621dbc1d7006205f41db81d3006202e405986050bf208147988232876f02e405983b703a91dde34c80a08e7300c42d48bbf05fe1dc234bc337062e25ba1dbc605040a08d4119853305da1ce2018c0bb0172192434b85c1006217445cc40318172192434b803103960edc05680550eee2e040648ef11d222ed419b8dc703f207ec1318ba68eef3a3405d80b90c921a5c2e285130062072c0be81b3015a01543258ef10eee2d640648df11e02098c01681f90792167c03e8b669e0338945ae81fb0b3d37c61f18b648eef3bc474680bb0172192434b85c50a26170401881cb0366015403c8df10eee3bdc2cf83e316f53bde06585d716e91dde05c80ad0c9207e40fd87769be3032403c8ef11d1a02ec32480b90d2e17042e381b300aa3a447808ef701420cdc6f882bc9e0302e432480ad07c62ebc19b8dc703f207ec1318ba09de302ec32480b90d2e170411d8ef08dcb1b945b64ef78176192405c86970b823bc67488eed8ba22eda748c0bb0c9202e42e286010bf21b942964e8d85261a5c1448b890dca2e6234bc6971ca70a5c1498b9a8d2f1a5c01881cb076e02e405686491ca62e6c5c28be11d1a384c5d54e8d82fa2dbc03c81b300aa37a4050869b0f161b8435c80bb014e02b43258649062e07ec12682651bda05bc24283c717b1394e34b83b702fa199c5cb8b6b1ca62e9c18b8e8d07ca2f32746ce53174e07ec0be8b6b00f206cc05d80ad00aa192c32480a10d361a743c587790dc21c44129855b17aa0f245e6834906a6145c5e3cf07178d394e05c80ad0c92384a6fec48517610a36325864905191c0e2ad8a3c8d2f00c40e583b702fa02e432586490192032c0618b5917022e145ba8b1f1de619fc5b9828d96fa0c5c2ad8485147900c601880b9015a19241468e131695167e6fe8224851b00c41db8b531e0a2d242cf817d168a01e40d980bb01720154324828d0d2e2d5c2e285c10a261c0c11286d70e8e) (ReplayFast.packedGroup 6 0xa5c15b83371e33134c5bd4f17852e01e40df805501421a743bc86d30d321e243418f17172639645d8823b044a000c0334f1780f20154050869d0ef21c44018864b069e3c3c71d80bd099210d41c38397172b13345ca4f0f869e0154050869d0ef21c44018864b1e1d3c5614b8079037e0154050869d0ef21c445d18b87174200c402a864b069e3c3e28b838f086a3c361f584c89e0b05946f88bd90cee2eac0418ebb1736394c0df807900aa028434c869d0f121de434187111c622ee411d8f0517a13c2e21a8e689e0b0d3c7828f09872e3c1e2668bdc9e0b020c01880550c9619241c3806b086a00cc2648b311c8f02f47234df18c920fcc6f88ee305463bde2e28523175137c65ef8eb91d7e37c2779c23b0d170bac3454ebf843e06cc5d0421f87ba087a75cc28905262e226f8cbdf07e606fc03c80550c92028434e87790e221b4c6f88ba11d7e0a8475c4ebf80aa19245c88ba1175e020c1508263047607e41124df18c9600c41f984c9086a0154324821f069e0e3c1c38513072e17141508ba5899a2e925efc3f30de718042fc86490dab0a7436a462581ce0bac73441659e0205920b4c0851ded05960b486f317c22f540b280c90196030c5c08bb5165a07f45d3855b062e08a45ef829b0bc236dc5de45c98bc22f7a114cb9717c218042fc8649179a14c40ffc517149107f614c8ef282cb1bcc5ea81690de62f841f0807900aa06fc14b80a10d361e2c35c86e102ca3b8c5d3855b062e3afc129800b02d505960b486f317c20f8403c81bf00aa0a5c050869b0f161b845cb8165174e156c18b81fb04a505963798b9702d22f841f08079037e015414b80a10902121c57b8165176a08ec78285c9179a0f8403c81bf052e028434e87790da61c4430085f9069e145c298859f071e08a472881fd03fe18946f84f0581060a5c32482b91e070994103826082cb020c34d878b0cf21a643c4868f0de601e402a864905323bcc12f8263165a09940fc803301160ed40b280108de71bcc780c0850c96192477bc3e9078d384e042864b0c920fa406f8e1307913b7602a8b9b17a22ee45e4823b006e0e5403546f382d212140f3c66717b105a6325864902d2079a261c3f11cc5079e26181e700f201543248bd507da3bdc141829d05460a845da8b97174e032c0fd823b037e3b741dd86f29dbb0fb402a86490b3e144c76e85ba9def0fb426186490b823b762e88bde89873b7405e80af090a070403c864b0c920f1c2614eb78196030c59344c385420a8c14e8283017a01545d18bb11726032c11d8eb703f619242dd85130986167a777c23b0b3d3b7624283ed1cc63b061f686490b823ade2e88bd69d432cac1408e9184ce1a5a71dc6491ddd08e6000806883cf08e40f34e13804202fa0f3c649062e079c5d34703810619241508263005a192c1f883c884730c5c242864b0c9205a410fc6491746079e04182a11c2506ce1f686010bf219240418ebb054205f62e085c50ba214b20b4c08507e20f1a018c649017202ec0be81690196030c0188b5f163a19fc7508e90806305a406580bb0172192c324821f039a079c7318239051a38ec0188bd517c20c5c38140318cce08e43258eb7017202ec0b480cb03ce0a3410f81cb16ae00c4519843909ba2f72018c1b302fa00c47718e250472087c0e58e3b017202ec0b480cb03ce0a3478086bb0ef21abc5ab80e700aa3af621a81249d6f0c5c71dc0b9017600c40b480cb03ce0a3410f81cd171f3b8c355428d8c9217042eb8bae847305a406180bb03ce398c10f81cd019602e411c8bd11dbe079c10f81cd090a2f3211cc649047217020f3c21f039a072c0b480c300623b8c32585f90c92180c225828d03ce1aac18b8a3d146637f42ad8b8f170537f65f0843d16ad079e146821f039a05a406180cb171e2e0c24281e717692e3e5c786670cfe2cb25c7c67f16612e0e76f8bd883cf05a4061821f039a02e42428b2d1d7a079c7604b37974e2c8c2428b36851b180c10f81cd0bf2072c2258169019600c477180bb0172192c32485c11c760a342eb8ee5176a0cce21e8a32851b05a406580bb0c9202e42e0821f039a030c11cc5d7164e2ed433f8dfc843f05a406480c3163e19fc0188ee316e6087c5c280cb16ea05f405986590c0a17e41468b8103a63b7419981aa843f05a406480bb0172192477b85c082d305f411c8b65047205a40be80311dc638940d980551706087c0e581cd1d6e2e3c050869b0f161ae47814f019e022d5a781cb4f17423c060738ef5862e05c2778c6671e5937b65c28ded062e09940b8800b04991a8e35180a09dbf199c5ea4ebf89560c5c2ad8485090e09441298af70cc60c9475f4eb596a612145a84de98cce2f325c1c0bb0472087c0e680ad0c9619245e684851e41087e5c18de903a608e40be80311dc638940d98b7b043e3ad275bc28f1dc62e8275acb4f1742039c76f4de9847205a40c18b7b176f061c75e8b28971f02ec05c85a91e262f325c1c23917061dc65e6866717a11ce6712873902e2039c75b47399dea0c5c39c46ab8e722eaa199ce9f05c60bd2194c055024908e60be80311dc638945db81b300aa2e0c6e380a10d3a1de435786990f121b1c1948e9104722eac3b88b731bd20ccc5c78738866700c477180a7015a060c0c286ab167508e65c183291d2205f40188ee31c4a)) (q (ReplayFast.packedGroup 6 0x3a40df800f00f206cc5ce8ee5047205c41cb80e501ce063a573c31705d626e2571c07900aa028434e87790da6003c11d8df504460b9c59a48718b362b821dbc3b7177108e603c805501d20a3c050869b0f161ae434c87890d0609140078ee504711bfe03c805501421a743bc86d30d361e2c35c86990f121bc4341800f0c922e1c11d8f1500d6144c00080030b7605c411185c7064e0af22d4cbb5087a2d3228ac64b0c922b9c2d38ae2851b199c5dc418f969a2ecc09b8b3c81d300c40c780e907b60a6c7098e430ced03a60df80e9031e0a6c15383bf051a388a075c64b01d50efe1f58de907da2f42074c18f05363b8c007807900aa03a42d48dc701421a6c34e878b0ef21c74388851517ba2edc731887106a20d3c1df8f068a2b063c14d80e90b52018400780310c961bfc075c317102a037c05f40e9831e3b8c03c805501d20fb46e380a10d361e2c38e83ed031e3b8c1f58bb681d3063c77183ed1b8e01e402a80a10d361e2c37086b90156063c14d8061001e192c32486ff062e28f476c817102de199c3328bc9001603ac0748af91b5609340f383250afa157428a4e239dc6003c325864917a2398c5d08317147a37b62ad8bca97bb1a743bc87110d361e2c38e86b9031e3b8c0078079006201543258bb7099210d4731838710e2003477a4bb7801e01e45f08ba71e022f541dfc34f077d2e9621e812490e31a743bc87111dc62e945d146ff8cce38c237ac6f5014114562588774831f063c1ed86f3071b192c1ed86491cbe19da0c7c18f07d606fc03c80550de6394c050869d0ef21c441c6895b0d321e2436384d316f6077c0c18bb6871b192c01884c9086a01545e884cd17ba0e32162c2c304bd063e37f8e431e1206fc03c80550dfe390c72980a11ca6003c018864b0c0217e432485310ee2063c28b887115c228ec18b86670b362e9c1628ae2831f1a6c3c586e10d7206fc00780790c9619245f08af91c62037c18b81fb147a05bc0b8824d147619946f680e501d603a413283250afa14543ba8b43031e388c5984e43853a16a237fc3ed1ca61dc430085f90a623c240df807900aa028434e87790da602f4058800f0c96192437f851714760c5c1988667174e390c11546ff837e01e402a80a10d361e2c37086b9001e192c3248be115f238c41f481e7062e07ec51e816f02e209342ab855d0cca12c407580e90dfd3c5e0418299017d08e611c8170858b0a641624f1580aa028434c87890d0601ac001859e858b1924041825f058a02fa784cb970cce2e6a6f8cb8703fa2c821c6c387071a0d241a78b951cb22f626d3c6c703c52f6e0508e2702492f1630085f90c920a0c0be495b87ca192c01884c9086a01544ad8349069e2e5472c835107192e563258649149702141e4495b87ca192c01884c9086a01541c3838f072e145c5ca495992b2169c4ad420396fa3b2c5a841659ca2292a007c165001e03241018f1895eb0bac1e3c55b137d080e0b2800f0192030c5e2807f01962bc43ce8317018200c4325864904062f3c1e38af4979f018414d80be978b134c58f4af58c0217e432486f30a62134c5be8b8516e2156c0ff4af189a62dd23cec4d316e607f458f4761975607f459842018d721b84100400f82ca192c3248f15001d0ec61cb83951789003e0b2800f077a2f2c1d8800e8dab0cdc50a43bd837e01541ee867706a2134c7608b7d053a0a8c5d88b9304760cdc0368e6f03c5003e6f8828f037e01e402a80a10d361e2c35c86e1001e0ef41008bca877b003c0b283bd17a21d8436a8bca8ec3192415185c50a462f3a36acdf1051e01e40df805501421a6c3c586e1062e2e440fd83b904a518960df80790c490ef61f98bd0801f37c41478079037e0154050869d0ef21c4434d878b0dc21ae418b8165097e00c432583bd04022bd410184c9086a0d44007838686a30e5c2668bd2801f1b8435c8079001a003c1a8816b04a6093425583250aaa369a101c3eb02c9080618b828f037e01e432484870902156c129882104a21624005820304020994331816b03060c9404487751cae2bc228cc5e117ad0ef628c83bd17b20a8c76043bd9be20a3c03c81bf00aa028434e87790e221a6c3c586e10d720594018864b077a3c5c05e82a31e12132228cc6d51be20a3c03c81bf00aa028434e87790da61a6c3c586e1062e059425f8bdb17262ec40fd823b04a60934720857d09d2157c28c87610f221e743344bdb9be20a3c03c81bf00aa028434e87790e221a6c3c586e10d7209140b280310c9619241de83eb1e0e13241528435070e0e3c1cb85130b7613342e88bda8dab1b5414d8f171d822f6278bcdf1051e01e40df805501421a743bc87110d361e2c37086b902ca0ef478346d582ca18042fc86491e2e2f641f986d49e2f37c41478079037e0154050869d0ef21c4434d878b0dc21ae40b280310c960ef41f58f0709920a74784c4351e120e1a5eec39717b93c1e01880550c9619241f584c9086a0e1c1c783970a2617147834df182ca192c3248df11e2b02147814f05810a192c3248f0387de0f1a6f8c1651be219dc7828297037e059403c805501421a743bc87111e063b8c5d18ba1174b3b8c1a783eb0062015432584c9086a0e1c1cb8ba49e073c140b28f151dc23c5c0b281bf00f22e4414b80550142020c34c87890de219245d7823b1e06) (ReplayFast.packedGroup 6 0x111a1d9c1630406003c018864b0c921dc404283c9005637941d9477182c6394c101800f1d9a00c433b83b7051a0a64355807b1de21d863258081006206040708df7001e01945ab8dfd17360bac73483f58192030c1fa428d8cb2192c1464739801e3a32101c739017a02dc0b18ee30ec237dc32580b100620604014823501c238240c186050c0217e42938eb305ce0bd470980ab017a003c76685e11b6e0b3c19a87710f3a156c101479d96ae3b2c5c2477196963b2c5b94761801e3b340188b6f1c263a1239cc3eb017a00c4709800f00ca058c72980bd01623b34018864b0c921c746fb818100520384131808f0192030c35583f50ab62df470c8b2a8e3b003c7668b6f1dc23a12047c3db001e3b3402a808f00f6028434e87790d5e1bfc2ad8b930a2a2d4237fc05516ae14545cd408f87b602f40588055011e2e1c5a5807d05d602847138e728d73003c5b2467f83862d5c5a885c98ab62d2a28ac2eb02450fd65c28e1916610ef65d58517170d0ede00783b396de0e363338b6a856f0a3c1498b86851b02047048181003a03bc05f80d301b606c20c7c38702df3844341416387da390a047c00f0062192c3248b67174638dc0c040658386071c5a98df716d5003e04780cb0192058c0c7816f062e00c4007808f01820a343258815179e2494047800f0c9601941fa8a1e851b192c007816f062e058c30085f90a6228ec49281630c96003c3248a3d0b4e2e6c04780c9170a18142fc8221178226e4113c13b05f505be04780cb02c603240b7818f95e20eda0b7c08f0186058c064879d171e023c0618df101921e740b18761001e058c32586010bf2192429887710a2e2b842cd86670b9214520b1c08f01960fb47218baf07da390c04780cb02c60c5c04780cb01922dd4578800f0c962eb4756813b0b5228ca047c08f031d03a619b8a0e811f05bc04780e905461924261800f0c960c5c76083b3147903a6146822702de03a4007864b0caa0c5c15b84d3068a283c19b8b7a856f0adc325800f02de0c5c1138b970476249215bc08f044e37ac11d816f062e003c3258924851b089c0b7808f07c60f74074800f062e0a3478283bc851b0914325865717aa19fc1408b2d04c3099c4b9422781d2089c5d74239966a3872113c08f01d20f741f18bb11e0a2ed20b7c16f031d088e19b8e1c843f192c32a8bab17c2020c75d84d317360d145c2823b066e24d20c7c38d011d05c67198bb882df023c0b78ba107c6087c7828ba682df1c0c75f416383662e72047c18f001e01e402a81bf0512028434d878b0d721b8411c8163011e0efc14481bf00f2192c3248317147a20540b8816f001603940c1824d04ca099c7318ded044d023e0b18239037e01e402a818f04463b8c14480a10d3a1de4388869b0f161c7437086b9001e00c43258649062e28f440a817102de003400580e5030609341328267011e089c33385a7176e0e3c21a84c8844f2d0c598804d044d023e325800f062e205403c80ab07d60fa45db8e7f0cce023c0268b4282c7088c7718b9f174209841118ee3047206fc03c8055031e03a414480a10d361e2c35c800f02c600c432a828d166a38741a284d302761ce2146cee300f2192c17382ed0d562d2c26480e71e1509861118ee304722eac0df807900aa063c14480a10d361e2c38e83eb0dfd08e60df807900aa063c111828901421a6c3c586e10d7208e41518061001e01e4018864b0c920c5c40a81710016093413383ed0b8a02fc29180d5165d08e61518ee30c920fb477b4223837e063c03c8055051a394c05086990d361e243c586830d72088c11c800f077e192c3248317147a398c1308e6d173509860df8079001e0c5c0b8800100aa08ec033423984462e4411181bf00f201541468e5301421a643c486f1031e003c11d826104722f4432586490b4e168451e832b057909861118ba08473020c05086990f121bc432486f50b3e0b9c0fc8b3504c2099415b4223837e01e402a828d1ca6028434d878b0dc21ae434c87890d06063c11183170bf2180429880e9001e01e43258649147a20540b8816f1476002c07281830b4e09345a18edd04ca099c0278b31044f03540474223851a06fc03c80551ca6028434e87790e22088c5cd8b870472256c1134239817a38ea111c00f051a17e43008531037e01e402a8e5301421a743bc86d30d321e24378818f0c9208ec11c8ae3010638ec05488710b8e0ae415e8265166a098417381f9044521c62fc86010a62003c32586491766145c4388514976703a403c805501421a643c486831dba2f8c57cc39f08012b8e3258bab1cea145c1988a3a84730a340df807900aa394c050869b0f161c740c78649016202f41f58ae304c608e412f4ae397561bfe3338bb6851b06fc146828f031e003c03c80550c96028434d878b0d721b8437f8317102a05c40b7800b0306093413282671cae2c8237fc69d0ef21b4c34c87890de20fb402a8649047637e472082e70a2616ec2e38b3505790a360c7864907da06cc5e281bf0dfe0e445d485d10b8202a4200423983f20994571418f81d22ebc07481bf00f201540c78bb9052e028434e87790e221a6c3c5871d15f23b8c5ce8239051a0e5c5db84cd17652be65dc83b707d6256a0c7c0e90c920fb40c782a31dda17020c7c0e9037e01e402a8eb901421a6c3c586b9175e)))) (q (q (ReplayFast.packedGroup 6 0x2eac579864b0c0217e43248ba10a620ef44de89f514060c5418884870902198c0bec5590aa61dd20b2c665061e0c4c0be408f8c0a17e417d80050c962c1457f8daf15cd01ae03581631d1a087c04785f90c0214c402f864b062e08a45c98bcb17b2145c333816510362f5416084c914260cb409689bc84530c5c2fc86010a62035c02f8649031e2f8c2ad8a491cca2e62101c3170406156c33382288407035c5f0818f0405087e0b1805f00d6023c1f580ab031e2e0c1018be1062e156c11442038cce2f8a0c7c3ab02e3010c039408f800a18042fc8649160a2c3c58b83170ab614c40ff8b0c80db04fc5de406b800a2c1c09c8ba302c62eac1f08b8700b2001458380d7056e389432c8b7300d601b405080c5164601fc01f8e3d012101b65d583e1170e0164325869d0ef21c4435584c9174210d41a783bd071d01ae5d5866707d62e9a018cbbb001f12145de40058406003c325864900da02140028ee3051a130c0188f0300c900c6324864b010a003c018806b17a22d940c0802b07920fbc6f4406b8c92192c042803100d6023c007803100aa192c5af8b451c4a2dbc06583e501421a743bc871102e22e541a4835316c60e541c38435087a13245b5406b801e01546fb8b5f1c4a2dbc06583e501421a643c4868302e22e541a98bc6800b192c0368203001e00c402a80050132027c03283ef09922e5433c843506920d4c6fb844116c62d7c5b28b5b076200dc11d818f00d500161018eb9001e00145d78b651722032c6fb8482800b080c03686490c9602140188005011f060401583e90791001675c808f001e01545b78b5f16b636941f280cb047605c45ca835316c60e5478a8005001208920b8c3ef076d023e324800f006201541f88703172a00ac1a98de516c62d7c5b28b5b16ba00dc1ca80cb047601ac34187890d9e390428985bb0ba22db2036c08f179601b40b8808f001e3b347718bd10ab62e820b8c08f0d7237dc0b881c3169d05c6101806d011e394c35c859f1bee05c43868bae82e301b47298203011e1ae46fb86050bf20bec0078ecd06a209141c6817107be0f841dd821e871b3a2c132807d0c960204018818101c238240c1859f1bee015405086990d3a1e243bc868f0d5e0e3423f8f29011609dc590447f80fa0154132800f1d9a08ec6fa83b916690e3602a8b4d0a2a2e221a8c6ff17a1023e0368203001e3b340478ee30e7237dc2cf867f0e72192c0408031030203bc6e3867700aa0e3423f8ba3167e01ec01a80a10d321e24341835100d111fe3258081006206040708df71b8e003c766805500fa0ecc050869d0ef21abc1f58ebd09910fd619b81dc871b1ce43258081006206040708df70cee003c7668055071a01f4050869d0ef21abc1d983f50ab637f409243f580aa2e945d343b38b922d5a1c6c05517462d445ea807b087a2f6a15ccbb1173a156c5dc408f80da080c0078e53071a37dc047806507d619e2047c20300da394c1c6864b010200c40c080e1005217e46fb859f0c06023c15e806d1ca6080c1c680811bee167c3258031030200a4070808f0cee015423f80a10d3a1de435786f100da080c729838d1bee11fc325808100620604070859f0cee0ecc1fa8e8b04ca0ae223fc6030bf2112c300853100fa2f645a88bd51cb210f443242b9847617e4300853100aa1d846fa82b90a2e394419386f487eb2ec474c8b4d0b5201f473443b3871a02046fb859f0c9600c40c0802901c2023c33b805507661aac1fa8bb100f607ec72c8eee811f192405e8263011d0e3633b800f16de2d9c5ad838d037201942698b58871b01f40078b5f01963c3c1c6406d801e00c432583ed00da1c7403082a316ca02047048181017e03bc23f471d84060fb403686b91bee167c75c8baf172219e4241cef3169d11fe32c871c82fb120c23f877480db0fb401886590c9601b40408e0903020074077817d054602fc38ec0dd01aa06c20bec3ed00da37dc33c82030b3e3ae40be82a107662ec4386cb931de62d4233cc00f0062192c2fc8603038606e40328b470992133c223459f806203240658e351d6d0ece1a783dd00fa3ae43258081006206040708df700aa028434c869b0d3a1e243c587790d0619e435786d30766167c378cb491cce04922cfc64b010200c40c080ef01c237dc02a81fb002200d459e8b3304760bac6fc43b38c960204018818101de2e7459d8e5b170d0af63b884c880db0fb4007864916ce01b415185c50a462db2036c34f07ba080c0078b5f01962d6c11d82bd00da13345b4406d8c9600c4264843500aa0e5c1c3870d0f121a0c03642bd801e2d6c11d817d05422d740fd83dd00fa0a2406580550c920194050859f0d321a7428987890ef216ec37886d30b8e16b415e417d8c0217e4324817c851b0a3c1448b9c8407058c018864b0c92080c1d98ee305360a3472f87388767080c00780310c9619241d9871d010a0f245b2802b03011c761d981631ca6080c0078ecd00621ae4146829917a237b46fb8ba31696070c37fc64b010200c40c080e11bee003c766805500fa0f842ad8b8716960bac09186b10ed61a7c05080c901862dcc70c8b2287eb003c032864b010200c40c080e11bee01545d58be10dfe01ec78986b10ed61a7c1fa80a08767080c32586491cbe080c3258031076613240b185f90c061c746fb877188c6) (q (ReplayFast.packedGroup 6 0x18042fc86490a622f341a78517071e284c546861f062a0c440be41b38c0a17e45f084850445049e32a8345000a192c58480e9176a0fac26484630bf2180c2238005161204fc5d640e98c0a17e41e3406d8caa003c1a28065054a03a4036812700ba06cc03f80cf057906ce00780650caa0d1407486590cae0a040d681b303f601b432a800f068a3ae432583eb076e13220d9ceb9170e01641de4127800a192458b8b071606156c18b86d481d33ae4325864905722e245ce8ee51772207451e8a15065a08043c586d11cee2eba047c351161d01960d981bf001e18142fc864903b602e405d85c50a2601945c98ba3011e072c0e682fb16a2049c5ea408f800a2c3c32480bb017217042e280a7016619541a28b7d03fa07fc5eb40658c92076c05d80b90b82171405380b30c0217e403281cb039a03a4115824d011d08ae05380b3000a2c1c0ff8ba881d3003c15782610589019632481db017602e42e085c5014e02cc00786050c0217e432a834500da074c17d806501d20c5c115824d83fe14b2115c005160a2c245818aff066e0bac4d841ff807e0c4a074c0bb0c9202e42e085d11751019632a800f068a18142fc81db0176192405c85c50b8201b40e982fb0472144c75c81bf00f2196432b8281035a17445d4831701d201940fdcb711d222c82032c05903f607fc032822a83ff07ec02c86d70da61d1c3bc86a10dc6094c12683bb04ce39f405040e98c0a17e417d8b8916ea3a640ff8b2680db1954007834501d201b45cb848507610c4e29d807283b7003c00281db161e0c4c1a8c14f17750c4e5d18317000a2c3c02e8bb10caa0d145be833703fa033c01f82b307e601cc30085f90c920eac1fd83508567192c50786590caa2f542608e97141907f65d18bb10cae3a820edc00f03b60acc18981fd09a6121423fc14f1779110632a814f06810c4e269800f000a023c6d7813b003d098618b800f1d7206fc03c864b0cae192414082610626099c06389730f9a25dc24283bb172e02840fd8efa84c300143258daf04c22bea162c4d3000a2c241628bb48567134c157cba7090a007c002814f160d076e0078eb9037e01e432586550c920d140ed8b8717122dc418b8337019a201450a8a0f0776078605086990f12369a0edc655001e0d141f68eb900f2192c02c806d099210d41db80d503c20c5c0fd81db0a2a110423f85a90906167c15782b3049a1b8c3bc86d30b5916a61ee8b7a890707ec18b8059037e01e405086250d36120c5a3447f8c920cdc23f4515800a192c3248b0309870cdc50a83b9141d076e007805900da3ae432a834507da192c26483b703c20c5c06a8435000a2c245ba84410a2a130c2cf81db175a3bfc09f8b4c8b3f192423f451587ba2eba261c005161207ec18b8059037e01e405086250d362d34241c78b0dc209341328e4e83c3192c1f684c90caa0d1475c8649173a2dcc19b80cd0882078423fc3b91429110630285f9047204b417d41e1837e01e40b381e10d9a1dac34f8ebf01410ede21a8059037e01e432c86570c920a040d683bd062e07ec22083b708fe2c7c13380c712ee09341dd8e0e88ff11fc18b83b70cb206b43248337019a1a5c50a88c104ce0eec58c862502662c6a23fc00516063a4457d4441862e10d4325864916ea2c9c06281871192231446083bb065a1894459812d16990ef60df80790c9619245ce8b2316e6061c0638337071b078446d88d50d9a0eec75342038d3e0282036c0590caa003c1a28eb9037e01e432480e9071a0ef418b83c9076212145c08337019a28541dd80a10d3e1dac3808edb00da080a1d8c655068a18142fc83b0879318142fc8bb5078f12141d8c01f076208e21dec0870caa0d1430285f9173a2dcc59b82238446007c1d8c13f05f50e3632c8657050206b41c6831707620edc2428b811d222cb21dbc64b141e25cc19b8267163d0ec63258b75164e2ed40c3848511890e363258b9d16462dcc5d38187066e121446a40e9800a192c5838b09160636bc18b80e886a314b42dd4313965a0b1624281fd829e007e30285f90caa0bcc1a08238801f192400f80ad0172003c5b386e51d1a07f41318b1d0032001458083cb1b5a2d8a10fc55b1df907fe0c388b2831f2d0448d412785d6039c14980590c960c5c0fd89b90456130409386d680cb0bac5aa400f8bf2007c05d86f30c0214c405c80ad0c0a1924162801f01761bcc2fc80a70166181400782fb06263b842fc86010a62019410f818f03fe2e62189c005162e063c5f1400f8bf2007c05d86f30c0a19540e581d3045204fc1798343001e08e2162cb9317b2396418982fb16a20bac4de8a03062e0cac2cd8ba3139e0b14502431383a63b7a0ffc2eb03fe0c5c5a5421f8c92087c15bc317078d01960028b07062e0ada00fc0650c92020c14c8263003e058c18980d70032365c039431384520c3e06f82bd87d602fa114c005162e01ae3338b1280cb01ac03281bf1d1901960df8bdf00c9049e3a386b3024d080e2428eb505d62e5a035c5f902c6180429882291d1a181403582fb062e080c5c98b5117b2396417589bc840708a40b18e8d00d6080c1f5864b0bf2180c15e42c191660cb446041ff8c920bac5a78b57076607fa15bc0050c922c1457f8af5162d080e047805d040508a60b18e8d0c0a17e403582fb17462e1c5a582eb043f) (ReplayFast.packedGroup 6 0x4a60078e090306007c32a83451dc60a3407e80970386015c03e8129019a0cdc705412980c2003c02086591c1206c40678073003e37dc2fc86031d8e2ed42238ec8812f01f400f8ee3051a003c6fb8129012e0f745a7412980b62d3a07ec07d1bee00145848e5d15fe2c0c02b81c3066e03f457e80e30252074458983df03c104a60028df715fe015c03e864b1c12060c0ee86cb0d9a1de43b586af0d3e0494050843507b60f7c2648b1281fb00145838b0915de192c32b8e8701de2bec1408de504ce3a544c181d112de155c2ae8165162503ae0078df70c0a17e417d8655003e0d1400286590c0603ac5878b9317622df45a8804102920bac19b8b3f02aa10bc5e989c7084236b45e140eb801e007c6fb86050bf20bec32a834504720ee475440979bee2d1c5a681b9012d01ae0718122803f007c030800f1bee18142fc806b05ea3a7a035c01f00c20bfc74f401f801e007c6fb86050bf20bec0e48e09033a3aa4302806b05c903a60028b0a80d70cec0a78239000a0ee4587401f801e37dc30285f905f6195400f834300d5010602080e880d701ac75440e9810219643258eaa803f007c0a480d7008636e418383fb0cb20b3c16880b904f606c4704406b977600c61dc8238803f3aa404080050c922c3c0b18b170ab62c1c14c8263005237940e8806a801f003c00f8b6716ca0f7401881711dc638945ac81b916ca016c5ae828f16be025e06680a10d321e24363833703c500c600f800f1dc63a340758b6c803f007c04b80e9029e04e430285f905ea08e4269803081d3007c04b80fd0881025e04b8317003e003c00280e9161608140028b0d0546018432585f90c0608cc17684d315fe36bc589844b066503f6007801f01fa04a4074c005162e134c07440fd801e007c07e8129829e018430285f91d3e04e417a40fd800a2c54075c29b0c92148c77c4097801e007c0028ee3160e053c5cf401f8caa007c1a2800f1dc6018400286570c92025c5878bb116fa2e8c0fe8337062e00fc0678a15056603ac5ec859b0b4e285c50983130bc903ae01f80610c920a8c1f980eb0b81025e007801f0caa0d1404b81b303960c5c0be81db00fe025c18b817d01b2018430085f90cae180c6d6807306ba0eac293851100c21814301820503aa08dc0178db5025203f20edcee30cae0a0406c80610c0236b403983ab0a220756102821a83973b8c1468bab1dc62e745b98337019a0f840df8e251742016c0f041b3801e007c32a8345012e3b8c030864905460fb42e085d117520c5c075817d8c961924020803f13522c6446283b9119103ae06c817c812f3b8c002864b0c922c1c5848b03062e130a00fc00f000a007c587851901d5007e0b1801f001e0a6c03086010bf2025c06b80eb0bc2149c11a801902fb0fec03940eb81ae0a6c32a817d059d025e771829b00c200143258649162e2c1c2ad8317104228f4100878b0e1e0c3c0e98aff161a0f84002834f012e178458a40978c9220740028a4f0b420e3c21d84cd1621007e00f8bd502c6079a00fc1bf001e0a6c7718e2502c6371c11480d703660b24167826503f607fc0ed809701d62f845d3855b062e007c12882e705da1b8c7448b5281d707fc14d8061090a08e417681d503960fe407541ff977a199c5e041fb87be0f845f041db9dc6371c0df8e250c92076c5f08ba70ab60c5c40e8e0f04a1076e7718dc7037e0a6c7128061090a08e417382ed03aa072c33380eb16ae3a0c1df41cb9dc63c420d9c65502fb0d0c03083031d3d05c65b08005029e2c02007c00f000a2c0406c8e2d16d9049e06c8e2c80db01740b8400f80da134c007408f942e0cc44e940658656270200fc649062e087a007c06d001e0014047400f80ca01b40078005003e11fc589401f8c0a17e4242801f044e08e2074c00500d5019632a800f068201b4032814f045101b6032800f1d7206fc03c86050bf21954324834500da02b405c80e917262ec45ec8b7d00b20cdc06681e717aa074c17d8b511d260bac4d883170b56166c5d18e05057503a603680b9001e019407481d31c7618142fc82fb0caa0d1475c8649024e05f45b88b73170a2d1c17582b682fb08e42408487037e01e419b80cd1d260eec1d9805701421a7c3b5870102fa156c2ac855315e62e1c17586251362187c71c417d837e2e6c5d582eb1db5049e32482b91dca3bf2074c655001e0d1400280e907922c22036c00f00ca3ae40df807900da2e4c5d88bd916fa016419b80cd03c61b343b5869f1cf20282036c655001e0d14032864b00da049c074817d03962ddc0d984c9000a2c0c23185f90c0604fc22341cb9d7206fc03c8337019a072c5cd8e6b03c61b343b5869f1c8a02820e5c0cd066e06fc03c805903960f840f041cb80b2033419b81bf00f2078c366876b0d3e02841ee8bd08367020c3248e4682fb3ae40df80790cb2192c0d68e3b017a132421a817d16e22e142ce8b1f00b2031c050869d0ef21c4471f8b7a82fb06fc03c8337019a06cc59081870f5205f20d9c1bf00f201640be818716620f84050869d16521de41a785170e220e3a0bec64b0c920e32074c655001e0d140328229036605f40748b96836719541a286050bf20f1c5c0417d8caa0d1430285f90366088c0df8079019a016475c83e101421a743bc87110caa0d1407483370902121c57b83e100b2))) (q (q (ReplayFast.packedGroup 6 0x1cd631882f48e4f0dbc21947258af6160444188850c921c4238dc2a5071a159237bc40b085d0e961d286f7095a216237bc3a50d83047425887ba874b03fc03c8077074a193c360819b0e6d1bc6318812d05e91b0636086f7074a193c03c807b0e3621cc03e87310de2123a1d2c3a502221c8637a87ba874b1c6c43980ff0c1e01e403e8077055e0adc39883a500b2066c392471b8c1e01f403b871b0e6a1c8444285910d9e164c43d8767071a1f641d8872705491cd638d84b30c9603fc39a86610cea20f4191873782221eea39ac60f056e0e9403c807703361cbe3dd87098e122062390c71b0c2a183c758871b00fa01ec39083b10e5e220c2cd85631bfe1db42e546eb8dd61f62397c07d00ee16342c7887b0fb21c9e1ec832506ce1c963dd811d10b11c8630a878509851c7644185638b36158a38dc5750966192c2c088850e2319c4330470d89da079a385c32d10791c2619887f7065620f417e87058cea07d41a1470186221c7a37fc36f1b991bf608987ba8deb0c7c40c46f38e5a1092378c5f50ddf0c6440c46ed8efa18da0f9c58107ad0166253805883d307cc0f480be8dd70c7440c46e58cc21b3e2ba86ce8dc701e403e84a5096612e4439805910b11b8625286608dbb05340d546d79d5e18da36ac07d00ee0f5a366c07d00f61b32369c77f0ec51b461f583ff017d1b3e03e807b0b22162c43d88830d9b139c2b246c58cea198202cc407091d0026726800900b11b0e03e83e1078d18960ee862501151ae602580908d6f064404546b389e6079a358c4bb03611abe01b8395071205bc03446ab8d5235141cc8d3e8d530e541cb8d408b7f0a742eb83ed0b7d1a860e780f502f11a7e045862503bd097e06b825e8d3b070c1758122874714341bd837f074612d4217469b882612cc26381fc8d33086c16b82e48b9316342e4469782f2381c07d81fc8d23136c330415589f6055213ec27d01251a3e19e86608caf034c32b467f81be3b9a33dce211c1919e627685108cef0a741644665807e02422f1c5e1080117762f185dd0cc1036e06d84010bba36c232bc0490cad1966009809084a70c5c147801f0dbe196400582528cc7011c0484659862e06fc0b5465784f6024a32ac5c30b82194e279821e8c770d2c1c346398b6202fa312cdf30d9118161aa837c8b9313b410f45ad8b16087a2b6c01f02d904162b681048b57039408245a981b236f22cfc03300cd00466e280108b3b177c2ec86608ae709fc3304571805a0dea2b7c1250adb3884352455d878e38322acc421020d155e2bf82b28a33082c24e451581a2024a1abc0d501250d561ab83550c191416024827f01250be60c1809085e30bc42ff82f88a0704546da450180f63b5a035c1b700d50ca60db832889ff00146d7406780aa019a034c05500d10e3e308850282d701e40b5424f80f6093a0b6c07902d90e2e02d838a8713016c1c4408b80ee022a1c3c05b070d089602d838e80b30164112412580ae0492091c0570245109e3098426884b184c212425380f6094a261c60f0c71128e307863a8847184c21144a19b1e3632134c32104d1127e3088504893b184427f44878c221402241c7810eb512063c0875085671e44159447f8f221c82220c7910dd510d63bc873487931de435443c78f121dda1e2c70b0e110f0e38586fc877f1c2c37743bd8e161b721ddc70b0d890ede3a5874087671d2c39743b18e961c9a1d2c74b0d850e363b9876486a31dcc3ae43338ee61c9218ac7730e350c4e3b9875286231e6c3af430f8f361d62176c7050e910b163b58744857b1dac39b42bb8ed61b3215cc7990ca50ade3cb865285671e3c32942af8f1a194a152c7950ca50a363c98652802319ec008426380ae386a0b1c1b502c509863148de084bf01441d2425d810a0f0a049c07f012508ce030823284b702141e242518c9215ba11bc061046d08d60308234849b020c13142398106096a115c08304b908a6041825e844f020c6d142238c96127a10fc6490ae5080632584a083ff192c25141fd8c961272097c05f025d024603f8090812b01fc04a41fb8c9215c20f3c6490ad901ce02e807282f702040bd4179810205e20bfc08102fd07861d7800e83b7001458941cb800a2c3a0d9c005161906060028b0482fb001457f4171800a2bf20b2c00515f5058e03c80e5030a05aa0aac4f9005d04a601a80cb1dd2396a07ec7730dd903ae0658e5a814314341bd40978b1e0a02020c0dd080100c609982e4803f1e2435b400f80822eec007801f008218142fc8df705ea3aa432a83410061010600f800f000a01040a78b0f00fa0724704819d030638646fb800516122bfc7388afb15fa0a2402b81c30072025c04586910f161a6c05083df09a62c4a04bc00504ca099c7458b06808303ac0308655003e003c0028659012e2c3c5d88b7d0292033419b815500820744270404197a637dc5a88b3f01c60014587805700822df473d86591c12060c0d881dd019e1b2c03987790d5e049421a84391d922f5204bc01f01d63b8c1468655068a003c07e814902aa025c0e886550cb2138204bc00f003e19541a28ee3051a03f404b81c300ae010403080810cb2192c70481810362038406780730722058c0948165024a1ac43b587131b5a2de45bd834d070d05965bf843508723b245c0416380c20f6c05f82a30ced) (ReplayFast.packedGroup 6 0xcc43d1478d8ee61e4409b81430f1a04f43ca478d804602b4097878d0f261dca3c8c7730f2202b4011812f0f1a1e4e19887f08f231dcc3c8878f86621e3a3c8c0ad004604bc3c886f70f121dcc33a81f709c212fc198860f0f461fac18f84ab02ce101c3c9848b08aa0edc3f482b707f616043ff479380fe02043c98c8a8f2b059c03f8081199e316c0c88c888f27334c0c88c5e8f170214041857d0b0e1e2c3fd47918f2202140078131026a19841a18575023202b4011812f0f1a1e4c098860f0f121dcc19887a30fd60c7c2558167080e0adc1db8e9b09151e4e3f8832d10691e463b983310cea1e3e19587e68f1b0214040841303fd06a60f781a88f1717243fa478980fe020425d81f1035906a608881a88eef18a432142d385a60b923b9c7730cea1dda3c2c68105491bce379828c8f031b3c21147798c1e1b5a3bbc7770d9a1dca3bbc7e1060e0cb44054775831231923b9c80b065a1f823b8c29f041a08d23b5c29b0ec11da602580928ecb252c1b1893e8ec3081411a475f81ce1c223aec07d07be0f1a069c0d304ea024a0e6c1cd017d1d6e14c82730ea7081c11c474d8afe1bba3a4c4e71b411d1624f873d9b3e130a39cc05f08911cbe273849c8e530d9c1b0884a8e471734390c6810f051c7e39687628e3b099c0458ec31da5156601e85588d4f0e6421080690d4e041a384c05717b51c0627a862f0c191bf60e780f5025d0b4614d82cc85970b4405482ca8df711e46e446f591860c8c50546ef89ca121a374c5a10b991b8e28e830f0e991b5623c84bb09c11b360fb83428d8312e433043d589721b121d2c4b908590c26209822284db03bc0bc40418e121eec37a826d074a1d9c0208769077601e403b87090f761cbc0cd80ff076e0ec41c686e306120a943098858874b010439783a507621b521d2c72f07aa216430980410d820ada020c3a5110e09b402086cd0dd219ac2c088848dd30e9444386fd0c8d1b361d288870a86151443d857f110917ae2ff8dd487ab0e9444384730bd60f541d28887008216142c0857b10f6221444184ed0a7e0dbc28845eb8e5e1b0415b86fb0d8201e403d85eb0ddd1b06384872087ab1c243dd85750e3a21ec30886cd0962220c15b858f064a1f621e9c5850e890e0621686070a210c26020807d00ee10cc393835f10f616141ec426d874a11e444341f588d61d4207ec58b0cc101061d288870cda0e9444380410fb203f419283210f7620f40fa8309068501064268701008209b443d85950cc21b04301842d10b109b6426870100fa01dc37486610aea163c441836307a903f6426870100820e94443826d10f618442c380fd10b212b41b286fd0d9e0f4a07ec42d0e721cfc07e83808dfb0e9418588868dd3010442686030dfa10b41b2885884db213438083a5110e01f403b807b0e3e18fc29f88850f92160c156826d0dd20c4438e875a8e3f213438080410bfa17e42c48661085a1c7442c838d0e17184c25682a48e0312e43ae88588dfb1924441857909ce1b3424e84810ec51b063ae83a5110e19b436088730c961982360c07900fa1cf402c43d39b96190c31488648703161c03b807b04dd010602083d30d820e021eac6cd0e020f521c0c04107a61c8c215835f00fa01dc1ec871f0e520c441dd838106da21ec36688830c921bf43ec858f0ea6198237ec0ff00f201dc37e438186be01dc03e804107a61c8c1ec871f062210ac027837b07021c2a37ec749064a1bf2385c3a5110e01f403d87530cc219242fc88830c7e158c3854753874a19b4443474983361bf2391c42b074a221c2ba85810af62214441866b0e910f4e020804f06be213403e807710b20de4256835307a601e403e87230e3e1cb43988dcb00b2219434d8872870301f403b85750e3a1c041ec437786ee006c1c046e5854a1a042e7430d86a60de2020c84d061a21643ae83a5110e01e403e866d0dca0164439864b00821982367c3b3056d0106426830d10b21d7403e80790dca016443984ad074a221c33680770aea0d841ec87230e3e1cb41888dcb0d9e2194263869b09c20fa402046eb8cda1982372c3a5110e19b418688590eba184c39e8873095a192c39f838d076e0e94443866d00fa01ec37288850ac61d7c44185750b1e1bac15b46e5874a221c33686e48e7b1cfc1c6875d074a221c39e835f06ca21ec38e87530ebf1cfc1c6807d00f61d6e2b1874911051cf6253873d0e5a0e943ad88868ebb0e94443865d094a1b8c39e872d06c21d6e6e588650c520c2c32147598c5237423a9c8850a7e14442fd863e861b12e4186842e8e1714fc442430d8bfa0e94443866d1b2a190c3fb830d0e151d4625a840d085d0e961d287258efa3a721d2c72510f637fc1d288830e9715e436643a5874a19c439d86e31bfe1b3c3a4c6490cc10e9623f872510f622142bf83a5094a1b523a0c72b0e9e12742f88422874b1c9443d88850afe11fc1d2807d00ee1d0442c8747895a1d161b383d88e831cec23f807d00ee1ce4218835f07a91ce603c807d08061034205887310ca124626084908ac715dc2b14737881a10c2392ce9d0efa37fc38e87250e5f12c4397471d80fa01ec2ba85910b1a1c7444247259d3a1df439d86e308fe1dfc1d2860f00fa01dc392828d07b20d7c39b86610cea20f418d88188e6f01e403e86030c9610c4439805910b1)) (q (ReplayFast.packedGroup 6 0x33222edc33b028e00141c880b7014a176c35587f50cc235242ef84008bb70a1c0a3823b0196076c0e2868a8003032c11d8287078e1c24341800100cd05c621e823b0f8d051e1c8805f00ba051c07485da828f076c0b884bf099219c40a3433d8e423a720b8c33b03b612fc39c839100be01740b88bf917fa2fcc5ff843d0726300c5fd87f50d8a0cf43dd87c6867b01740308bf717fa008400985d106f63014299884c86770e4405a805d03c20cf419d8bfd17fe0e4c601886317f50cee19e81e1072202d419d8395072e32ac64e88638cfe1fd4362433b816a017c02e8c99194e056419d867e909b145c431433d83c20e4402f805d067a21342edcc3118660e4c2ed8c2e909b07841c8805f00ba21346ad83990bb6354a426c39100be01741ca83971aaa176e3fa8db102bd0cf60ed85db067a078405a80a50bba0b3a425cd6f073236023f8c395072e35d22edc4bf028f051c27041db8722176c3f881db109a0e541cb88691095178e05b80a50bc635d2434c42b099635ca425c1db109a1fc44258397072a00141c880b7014a19843fa88031ae921363f8884d10d23602426c1db0732176c3f8884d0996212c002839110d235bc438c6610feb02dc05287f5080121a60ed85db0fe221342658865899200142ce485f88a6113c42f4859800a1982426c005072202dc0528d7f073235b46c1842b1005212e33884c9872202dc052840083b7176c3f881db109602941c880b7080221342648391014a02dc20087f509a12136426805d10a7311c1c98c3e909b132c264859c909702941c880b708021324265805d0b3a313241ec01306ae20662c98660899302dc059805f0c0617e432584470991076e1c8805d189631141c98c3d03b610ae010801308560de20edc05d189e076c1c880b7014a200a3f8c5db00ba1fc4266814d1869078605b805d00422e540f081ca8e531ca41b188528787129c1e147f18bb620643f8481d816e029440dc5d9080120661ca84cd10311fc626687f0903305346ae47f18722135c2368005016e02943f88d771007167420047ff87221fc22edc05d0bb61ffc65245db8722176c1ca8397100632a464f88058042004c2368378900701743ffc05f099a134c0ac45db80ba30042ed84d317e9176e02e8c0100be075c2668158800f1c4c7248dc51c9a001c092452f89ce15e424342cd816a02942ed854f0b2a0b32295c52f0bf614aa3fdcd57072a357a3fcc7f919a2062463147f98322061462e47f78d06388434e46698c2a19a23fac021002616441bd475f837a1d7a3f8c02100260de23f7c7ef17ce062460b47ef832206145f247eb8b16096a3f4c295050e30e42e98c288fcf164428847d98b0e127a3e6c2c3068d1f2e20284228f9318ac18086e686730ad419c46af86961aba3ddc82f056a21a238ec06100be0bc2373c06100be0b5417b4495816e008424a825c8ad715a42b585268d7f0d2c1c983868a030d4c12e44978516031c726416b892e378a001c31704ce000c0b5800100161c72001c6bf0d7a1b9c34a85010006022a38ec2850e391ea61ad860c8f4f02940518353009e00ba3d1c0cf00e51e860d686b101de378a3c6c38d0e7d1e2e02f805d03ee05623b7c6310c191d16207837a8daf0bfc6ee419989d60662186c51100a20c32337c6310885194e1b58373005d133e2c38321055609c21ddc46d0ea10ed604280830ca50d0e6118d0d072a343a175c5a70a390926240876e8353088468b40258c360d9c3a2401180221f84057802504660c1c3e8813b00fe06a43d3808918ae0bac634419b9a5e31ec1338d3c833314dc28841018c4e1902008c3310022200c183810103521e8c0b387a90f95040e2308776820319bc183808501021fc4259820103fe17f432184cf06850046183813b010a183c3c6831d03520cc43c587a30f761fac25780110fe21a6c3f7806b8c32114436b40118fd612bc3c587a1063a183c03f8075010602040b382b9055e0eec398805901120ed462c8c550336066412481030202004403547bb85a61fc40b387a980fe02040448c5a8f3b1df4261479b83ee0d1a366c675060e1b323cbc5910cc11e562d785e48f270acc3c8c77d09451e3619887ca8f1311a4216477380fe020c161848a8eb301fc04084bd023a06ba0d4c07f010206a232fc61b0985195625c85f588b21bda2aac60f1d61119e27384868787101c21242d3810a020425a840d03fd04ee3b9878f02761dcc01180ad025e15541e1846705a5155633782d287871dcc0568023025e04ec1e14553854a1a042e5448b8b260a021e1c75905a70cc4401413b82761dcc3c4878d0f220c7c252865f09161e54169855306620f0a2a9c0ad00461e6c09743c38c1e021404187cb0f160a9415c831307860c6412587bb0b92087c27987f50dde1fe2245c78f0ee504ee3c6877302761e5c3c7413b8f1a197c04187730f121e4418f84a50c1e02c40578085010219540fd879d0f521e4c3dd813b0916336c2aa82b7076e199c246448b8aa6156c15b82b9076e0f0c18c85f50cce122a09dc0810276323409a8ce08277020403f8c610322335c09d8ce08f770cc43fd47a9810a02b4011869b025d1e760568023025e1dcc3c487910f37059c3c980850d351e6632a81fa8f2f197c03f808305860a02169c30705a51e5632e8ea48f1b1e243b9878d0f23) (ReplayFast.packedGroup 6 0x3ae075839109a903ae03c807d00ee0e4402e816517ca2fb424a87fb17e1014e3398344801300240b84013818a1892004c4d7099207842ee4005801202841ca8171028e054c1c88061000a20146754005801202841ca800502e2051c0a98391016a004c3e38cfb0c7a19fc16684d70d1d004e0b887c7001202841ca800102e2051c0a980e319de1fdc075400981420e5400081710722014c0ae80090192038c05a8021002611b40ed8379036e038c34e8e290d96077c0f18191066a31f433f8c7283b706dc06480a500260be434e415d836e03240508395000200140b880e307220184266846d03b60bec06d815d1a390bee06480a500260be671486cb05f2077a0edc171099a06dc00080e3014201843ff8c6b1a3a064433d80da801306dc06480e301d608ec14386830d0e388470b8329070a0e0c0044171800203fc02f805d02e205620c0c191030a317a0b8c1db09a61ce40c080a1072a0e5c1c880611a3635cc2f181710d51076e26c84df072206040028870830300040ed80a10876051c07f806100be060426c84d30f161ce4417830b10d61154427842f0bfa182c17d832d0fd90bb63bf8e9c830303fc0c041db800203fc02f805d02b2000405080e30166029402e801d0026134c39c8c4b038a0f8c21e80db0d6a07c417687b5098a11f40bd8c1b031202445f7415d8fea02dc05284010ce20894330414789fe137402e800101fe017c0ae412989b6135c33040db838a10f409240a182521374000805f0142017407f815c814304a41c880210026036c0ed8147014235220a3c31503b604a400081470856032c07f839100c2014c345856f1a4635ec14380eb0d06134c2828d828adf0084009851b9b561d441bc4505838a1d72215c39100be146c664431582a604a2091c1c50245076e094814703b6054c42541db82520e4405b80a5103601740d98db081b701740d98391016e036a094c14700020c5467a812919e2076c13d80a50026024a0edc03518c6030c21581db0d26022c13280b5014a14120edc05f1966038c03081db19d910ae059801d030615ba094c001062a051c059801d0252060c215856f82f21fe2215c001028e0c54215812980be32cc0718061025233b2282c307059113fe00080ff00be01740ab431580020c5402e81b301fe0e4402f815909ab135c27f4315800203fc02f805d0d6213540ac844d08da118c23c87b10f6a1ef430c86370f060c541b0839a89ab02cc0c1801d000210ac3fc817b0966064407f839109aa207464044d580be01740d9866109b60562215c183014a19620a3c05d036600041c8805f1862303407181470856310c26a8c1f036e049471486cb09ae15bc06285048adf135c02e805f181a06dc0d981df0322141627f8bea89ab01742158153188510ae02e83910042004c215841f08420de461d442b80ba017c22680ff01660074225842b17d6135460c817b033e056226ac05d01fe112c2158beb014a004c048805d00be303407181bd024a1ab47008e1508562fac22680ff016e060c083816d007a30ec2808c41090a31140ac80a50a0a01740d981a709aa1982215c05d00be303407185df183206f42b7842a8bbf02cc00e8de28897113402f8751109e131c224442b8072062408342258042004c3dd41db9c521a720a3c14700ba311a0a3c4c9000201740d980ff10be051c0c0c05d00be05620a3c05d00be303426984dd188a10e462140018002051c0ed805d030208942158153183d10ae02e84dd1842136c22584d70722177a112c1810002051c02e84dd183906060c080011006051c0ed839100ba06ec21580e9186230bc1f18c370696135c11286a309fe2fa2351c0b7014a01740298077018a1a8c3f48400844b0174618805f181210f41f180b7016a1c5c11285130a2e216461c442b8002017421582e317f913fe26d80b7014a20f4200442b828e000426b84ff07220174215881d18051a461c880b7014a10042c883910e5113fe0a381db0d22112e25f80b70166017c02e8021003a180c2fc864b02fa2e546f2844b087a13fc43048598ba2170a426c39100be01740be8c1509ae1fee26d85de830300040a3839100c2017461384d709b6017403081810bbf20743304001828e000426d84d710b1000600083910bbe10ac40e8ca68bbf200c1c880b7014a206c3fd40018722076c0a38803072a2134000814d0bbd000602f8c87087a00022efc5df109a0e5440181db072202dc052806100be32fc686840102e2178469b45df88c6051a000c3e3000a02dc052806100be014c6438c930802177c0e284d70bc220f464a8c5100ee000242fc4d70b3921361ca8803028e1fec0a68ca09007051c3e3c39110091a2e1c8851b8042004c050442b829a051a19dc5a10a35051e1c880210026051c19d842b0d161eee25c83788d1701742edc5db18620e646a945db872e0e4c617442b8676051c1c8805d193630cc6ad842b072a355219dc1db097e1ce40a384b90722008400983790bb60b8c19d45db8616217c427845510d50cee02e8bff19460e5464e4147872202dc052805f028e00142ed83970676200c665433b8722076c19d8147000a176c1cb868b097e1ce43dd81711a9d1eee43281468d1702dc0528061100634aa2edc147000a0e4405b80a500c2176c4018d228bb7051c0028391016e029402f85db1006))))) (q (q (q (ReplayFast.packedGroup 6 0xcac4c64aed865a0cac4b042c9814602bc1644ae784b613bc186495b82ea256a14cc299053a0942571c4ed0b2216bc3ad825095c30a6411c47958b2214cc3ca4acf83de19cc7474aa1959e0ee456b4a999a4e312411d8d4c949f0fa412e4a4b81c60492524c55b049d219601680290c96378c05d8b95001d054e1ac825c816712f408e84310866182c206840f08220b946d481530166378a3b7c76f14662192523cc331a7608ec6894a0589da164450285048edf0b543b7417382e6088a51ecda905ae28f24dbc62f13aa18324d1c9a3136d28f608782e493670cac4d94a3b8b1209c20c7c921031d28c6538832b146128b6516832b14cd28ce31886a8940b087c1038a03843e16cc11c42d9821e00ba16bc2d705b200ba4f8c60f0f25275616d89d48c83012c1ab45e78c1e179a209c4130c81275616e802e92430cb4198892093870a8c11a49b794320cc44ea49ad986e34f4388c23b1a2d079625d8710835f06c40d781e51bc526ae19589b69353115450e49a3865a0cac4e14973938e1bae1988a0a81e712ec37540f181e203cc30648858c2a2212320c4b703f902360f480bf011a19024adc41b044519a62c0855485db0bb433446df8dbe1b1a4a5c94b08aa1144550494b9532114c55a492594aa114c53249118dfa0562461c6fd0355221e2cd8723094516662cc8270910b187c31089f09107189c33684751bbd21ee25484ad157d21ce25e842e90e318b4306817d89ea05f23c8c791005d21ae016821a8f13105427a878888cf1d3c233475784060b1426247158b4e1c522ccc3bf0ead147627486230b32088428e478d80b2157e3c6855e883b00b420e486987720f42394c57b0e51219620a8da890c70ac4156893090c30ad44be47f18b0616843f8485f85620ab449a4859855a1732427c4150c1921362cd87b490973804387483d86023772417c2b5122120a628a804b035d2076329851090370c1432246dd856217320a9c1530db920161b08dca90071e0c1a8851c8fff0a8c11947fb840e1fa228ac1ab0a2a06ba3fcc4071b311fde2cd85ca8feb006401683788fe30ab43da4445826211123f6c3ef0f99158627485990ac107b60f681b1019e05623f4c2990455041e0838e0303bd1f361a9825a8f5315ec3d447c78af616244d647bd8afa15dc4b647bb897a044c23884328f6b1c8c74e47b18b42172a1adc35b0a211ea62c0858913551e8e14d85e48f3f27ec1968a848f2318bc27b860c8f17164427585330a211e26316860c8eeb15e43ba476388e210ba241c7630906147239ec5790e7a1cba3c0c58705651d061b387408c8f19ac2a286468eeb15f44c2475d89ca185c6d047558c261e023a6c61709851d261ac87a88e7313a42d3855e8e63037c16447298b0a16244d147259b3a09ba38dc089056e1c361d883d88e07012404846f5896223ba371c4b111a11b563a087908bef0fa412d420b8416121a000c0011051179e27486170bee1e722b2c42707661d5226dc4db0bce17a42b2878d091d136e157871b0e62136a176c2ed0f3d105e20b802e8887181c2fd844282f7073c07a817a8d6f037c16746a9882e1832351c5790e91159e27485a70acd1a7e1958a468d3b072405f469385661c92348c4e70cfd1a3e30a85548d170ad4372467f8c2a368232cc6110cb119ee15085e48ccb083414f824c8cb315e4273871a8c8312ec3d040038512000a1d1c051074518f6062869e8677187419d449780ee125a312c0c903bd0c562bc831485f3186417c45e38fe2212a2efc1f10da9177601c86b68923102424845bd89721e222ddc1d100110b4633987cc81af035c168427d81aa09f22b7c66d1b75132603c807d16ce2d9403d8b5d1dc62d6c3818b6f0c0217e426445318c9605fc01586491c0e02ec525800e8a0b1634386416b83a205aa081c66d020513fe08886d689bf00fc3d14227853e089a26dc5f1091d135605480ab045600b412d43f387e60a8405f44c98a2e14c40204495840a08ca22dc45b0859112e234843f881a0e92215c5870ddd108e102823685ef182c17b438381aa0252194c6f506360c7c468431586ce1cba17dc5810af6161457642f988a2101421f418183021dd466942cd897210ba124c62f09d6149a112c2490b9905ae07d816a83c300fc1d587a283b7033c33241cb881a088a0bec4f7005d05c62868051043609e409441658cd60c2c320415d8976051e3388818816f16ec05e85bc814313943a685a10dc5007614d8234800b16146d04001816e0014050800100be017407f8159072200741cb805f072a33143fa805d02fa36c200ec05f00ba05f407f839118220e4c605856f0fea303c11281470e72304c21b801d0dd621aa00ec05f00ba3044059801d08aa112c4308159090a07c40bd8c06828f017c02e817d09a102de00280a10722051c1ca84d709b6017c02e817d016e029433087f51036331a0a3c005109904260cf809081d704943568e010211008625384070845001600287c702e1002624c817a800b00140b8814700020284004815d02a603ac0b28021016e2e5407184cd08da072c3488128839706dc030805d184a30ac61e8287019a10f41f1870882cb0e4402e8c21103a008405b8b95025105760b88005001e135c26d846d0cc20e4405b80a500ba1004348859d187d03ae05b805d004201f40758b950395) (q (ReplayFast.packedGroup 6 0x30c5a54b2b886e2caa591c18516452ca60308b288cf3163433c4b558b162d725a3c077168d2d4e0e78dfa840f035435c4171840e05c2035c61300d5280e2c58a02821303440844027818a009a11bc1bd16a5015e11b823505ce0a0c02b45f584ce2d52114c2a10ad208a217bc5fd05ed117608c85f4888f1614159426188ba111c13045cb8b02172a379c6130de52f06235842e977b11b46e947238e46130a588c46916211d06256874097770c8c14646d588c61122339c4550da90d063398340910f15dc44349a78e2a166c2d082b115191c5638a89a6977315e42c38988976f0bfc5a08115822a3772175c4e905d52e6e1928089096236741384225855a0892222c44509c11bde18b8d06888f102c37b8135088d1dbe16a876e928708840504529973614a244ec67301f906de0db81de8ecb1d9444f831b11391d96190831d118107f60bc817f03a207f221ac765086a0d844a14bb5809e181221ac3670ec9027622b8733086a38443658387013e02740ef4bb387c610dc1c38b6d96da115a387c70f0d0a0e1c04e806896430e645908e6f170d158607286a6850f015411d82871c3d092e12585608f230b543808790976319c407e446588ca111a4cdc9ab139119162c48585133518e61f88500844b160c2d08225085516662cc84868ad7162c5ae856b15e103f632480fc847b130c15a823c88f711ec3158644847f130c768823e8b6716cc31c438f86ce0e3a5d7c4f50a4d2eae258858105192ea6697831719bd2316191831b1189073604283ef03992e9e31782f4974b17f430582f49747270c12844838e7213a4241434185860d025d0c59308011c6e19285890e351c961928589011212c439245618aee15825cfc59716392e761af849e8a2b0c843c0410f802e043c28a4b9b8c1217ec1794b91819a2e425ccc65d03610d5e1ab801b0bed2e5e05b85c307e2087a5cac0a904652e4e286837697230a2c7264b8981be2e225c7c3ef093209725c4c29d1d012e1e064806894930a445244007800e0e1a510c32b14412e160dc8289078d171615083f10ad217125c1c27b0c81273e4e789cd066228424e7c32d065626ea406c9cf065a2032576caed12c60cc44b74173896e05ca5c0c0e300ad2d3e028837e967716bc59d49bd801a0e1a4d9c32d136509be2c4826e8bcb162c14c85b30bc9248e3ad821e9083065426748358656248a410c32106462282406c32b1379202e02280728faf0c341bb449389262d3a3dbc32b10191eb63d687d68b5b021404185ac86130b4c3d9808108a20c243db4425880a114421247ad8f5a210441a880b0496059e042807f010602040448c6f18b20ee40b3882096af19c4360418183022d5a22dc36f08b51f8625c872788d21c9a2afc4690599025e03f8083012d12261dc857b0abe12223c7c78f0fc12dfe3258b7d896619821dac58f07692dee2ff86090a4d2de603f80830915209e125882696ef12cc0ff4027830e077a00ac027002a0dea5bac59b16252dce2bd84b10565172604180850b912dc6161899296df15fc2e64b6d9c221cca0b7c16f164d2dae1f4840096d3139428c4b6789be05625b2c58f09e609422b8c0ef0b75006600c85708e6b1cd401746d586c212b42c286d496c70e6c38c802096c3015406582850405041e07181b7020d033e01f80ce96bf01241ab4af189e62bc222dc40b08b52d762d786b2939f284c19889ce96b7184c25782b296b334a46bd85171b0d2d5e6298c8b030e323a390c7210b9d2d56019808a96a7039c0924b5181ce05b25a7c3ef0a012d3621d845687130d3c1ee8388969700cc0344b4987d21f325a2c01716892d1e03d807918b12d16015837a853f163c079420d841a0a7c1194b4385aa0bf402682e4963b163458e44618cda11825a0c2d7005e042c1724b3f85aa1bc23a1c4c502da38543a14b3d85aa0bca59dc4f30a5116c61f485b103cd2cde17e8ddc966b0c7c15946938c1e0c7c258869296673a743c187b18d021ec2598c59b068a0a9c3da40538586014a3c9c60f09620c8c3c946f185fe1bc258ac451162a128a597c5171abd2cb601a80e5030a03240b68b0100d12cae1f186be9653020c14f80be964f0f741a78386964703940da816c964306ec31240f581ea16ea353c0350d4d2c7e06a83e90122006c12e4b1d89da09420e5c4b503951c6639587188fbb0cac3ee4b1b875e079a3b1c4bd02261d8a002c4e500092c6623887508e431c842614b17887a345258ac77d0e561f2a373c62f0dcd2c4e15685830f692c461b7843e961f0dbc0cc40a18c3a0282230c62908c12bc62c58af08e5f15e439745df8cda177a2eec0c50bb90c26259830892b712dc4ad467d8c56364a02bc0570cf9001e02b8006961b06dc525475f80f21d7a3c0c6110f012c2e30882b2961312a4146446188c218fa402c4ad100928ce23682cc93ab178c626473593aa28ca337c12d0cde182c39a40cf819e024a583c4a9095a299a001c0c700052c1652e85a714bd2c0e30485fb05e92c0670a868495ff101c2134afd8c5e14b22dac5af0b6a093257dce5f001d213e318884e947b086451e470185aa1c02492c92508a2115452b4309898e0c2257bc07302b12bce579859103ca192c0b48591001e079257ac11307752bce2c8864903c910c61b6840f08612bc62d782508d5318b43544aef92f6) (ReplayFast.packedGroup 6 0x1b9e1658d3c82d712f45de811308da07c4270816b03550fce30c8554800300041f940438002010a368c0010e0111960008464827f000409f469d80022f1a086c00102190846000821085270004149465b80022eda0e6c001039905f6000817c8ca70004438462d80021e422d9c0010b6517f60008e2a8bdf00045c445b5800226da28bc0011681140e0008a3c89f700043b742d780020b5a046c0010119125600086528917000478b41e9800207a2237c0010da1119e0008502883b00046d440bf800202fa017c001005d105e0008d8a87ef2084467832512f90eee3aa85ef0ef10e9e31686ec8703161c2bc898e868f00a420e42e1863a0c6c4be42d9953a0d9c555415580020552148c36714a908f61228b9e846704643a8411b8002046c16c41bf880a1bca0d4c585161100063668000829f0e9c68b4149856a2dba09dc4b3176103de25a873681af047403840b58b1e198202ec57b0aa9000602e82ff000102b630d8554814b12c43474061895e03da02fc58516d1017638e800180020cb43ee4005895e2c52000c00100be20ec05688470c2e001402e854710861f0c05a80a5059e035c03082170fa6160c1568d391a12145c39140ad80ba00143e1805f1076210c3e485430fc6250c41b405d800a035c05a80a500c201743e182cf1359017e06b86e7015900163e1800510760184000853b0a56035c02e85d713590016000805f0a8220dc09d86170009017e06b805f00c22cba02fc13b00be035c03082f10fc6165c30b8001029215043e1883704421d3427288028293017c06b806105e21f8c0d487c28277000442380d70a8a15ba097c57908cd03de22887ca81cf04641dd40d785fe02b63f18331100d023e24f83130f063a72039c54306de11bc31f865b0cba0e02038c4bd0865015e2fd85fd08de1bfa021c0810d39000e0c38002800f08140218007172a01cc054876117a2010c003820517922e5200ec01d1a960a44696401d850a0a2c69940078756001a009c4991bc5001e097811103b6379c07b812f028a1d7c0a48071040a00744e18423046a0a0c090810b017204440bc808f0ee22d1c0098b5d0cf206fc057805d008600bc1a482e10de20cfc1c88b01015a357c1f280570e2a001c0628c7480af053c06683e50876039c02b40ad99e633fc681843b0e29004e1328d69002633cc67f8cd518ce340c06383e50275004e00983371a79023e09782051bce01c4211814901ee048458181110ee20074021848a80e304bc102804300ba044406b81d5011e164c03880ad017212545e285d70b6a08f2038c04301ae07540478593025e0444038823307ee2ca45e7823d83b60a02119c12f0086035c0ea8149011e0b840578b7909f61252047c0f702422f44047401399be355c67b8c7b037a004a047c043025e08140a4875f028a03dc090806300ba08cc057841712be3b5419f808e81af04bc1028de702921d7c0a280f70242010c031805d03321e2c10b865b01ae0d1c11e8233015e105c3c5895f011f0874047475f829604ba009c03b030e004a38ac9a70e2a25641558a78825f04bc5bd473585560ad44d745258c22184c562431780f601dc03e8c6e854711a411fc4b9086508f607b812117a104be1fd805d0086081409782ff046602bc07b8121082e0c2c183821d00c6023e442808f134608f411f891a847b0cac196823d1231023e047832b065a27020a7cd4f0876352209fc84f0e6904be1d5812e827710ec3af412f840a1ffa07bc205008601741d5814f026604fc5e582e501ee0b54119813b168202e41518baf025d053e1d5820507f6053c00e84230ee208d44e180b9174e05140a484ff04da330c19f8cb91962149418b8a130b42285a5d3c14f16f71b5c2114525996a0cdc65e414f875614945bd814f028a2e9a5bdc2051bce0eac5e88ed504660a0c10685250a260e4465a81b9197a33340668cc7199232e41a5807b00b60f9472545258546149417a84948fff0b9436b87ff16f52f4631782f4979b10845d9448b83b61f9c24581d49797108c5e4c1330dad2f1e0428359176d0bd617f82f48e03192c306846588361c0220bc465082a105a380c419005d0d661ac8700978b18bc102852709ea2eda490c307067d246e490891a92bf36fc1828422922f257c48b82b112792e9e5bd82e485eb0b5417a40e781ce339a580cb01195a35a40a78d0505fe06e41068ed51a6a354419b80cf190a064401c826700252c061718d6889f71dac0998ba684af2c8c5808bc48387163c27d825704a106fe0e181bf037232ba1f9c08307e510e621c8236972b2e540394b2f9ad22cbc68b46f5895a1bd25e2c0350192019a5e0c07b050a39322ccc3210b0e0aac2cc47198ba62c721cdc44f1b961c641cd4a1d8c2215fc59a43c387861df240ec57b15910fc61f8825c8423084440e4741943a1b2a160c7410581287671482368e830cac19888b48b3f030c2cf43a588160e921e1c72b078518262d085ca8527182416e881c851f0a4c1478d0683fb07f40ff411786562872086c10d022e00ba013c1b5004d1b762c186dc8c5b16143a042eb8c3a0baa232c62d08c92cb60da8b2c964300dc5904af987d22be25b0c07b16c116c62c585b0800706fc001447b89722f02182c30508f52ebe3168bae978709dc6eb4b5d8086075233bc0df0ced0a7e324829e9697))) (q (q (ReplayFast.packedGroup 6 0x12c425488d486d3117403042f98c360172175c1f102221ac40d586fd06d22d9a174c3230642179c22888a4858f07c425d81110d620b1c0d542e1828e04441fd871483db12e408c81f1118607b2166c4b908da04643ac81f10dda06c40d582a3058f033c4884061865a0182140ca1b08a628aa0c6cab708a62a6a0c5c57b0f2504be44b87c880c3186c097818b00c20a04261877d0e56063410b8b0105f20b1c1668b5b100a0fda166ca6f12fe2dd449842c791ba2c0c4494197894e23520c6c61b09861e0c1a8877d0e5611dc163821716020be40c685370dc60e0c2aa8a6508a210940cb8c82831b2c040c68b5b0942228428e8986858f234c46888dd11260dd42288537042e227c16582ad1a9d0a0623680e70972046410b82cd086210443d6841c831b29bc535851d1261018630d82eb03160fec49286370efa04bc0c6878b06be1bac170872b00c20cc4460418d8c36249431b878306a21df40c68217050226042be82f88503186c31b877b058e1e0c1a8851f095e0a043bc83f705d222aa140c57d05020ba44be42eb831616442368119059a180c5ab418d91260bac46c418b965e29cc0c68a69025e235c257861b08a218dc3be872b084a1e0c340860f15aa062c2228a888317235c0a38a7d0e762dcc0c587f8831b04bc2368119097210bc21980e70c360d7c201860f09861cf43be88d713da29f439d847f16e615ec1dc818d1b31147e52a8a6b0a3e24c21bac89311ba147446c42e186622832097c61b025e0b84393857b095a15521b4c111097607c40d8847715ed07b625d81f108da01c40f687ca85470a8c107836885c3186c261812f0e4e0dd4579821705c229e44c08b7512650b863be872b100a0b8257bc159042e033a393c1130dd50dd625d806f83e211dc08881b103561bf40f68159042e01bc0494113897607c4089846d0e4e06ac03886fd06ea07b457b412f8c36130c3be812f139d2cbe30d86a2965304bc3be41478c9612cc0a34b15864e28ba581cb75113d0bae11082ea8a3f13a411083850a3d2c062be85771315092e4bf8a6f14d6092c5054ad590421dd45ad88d695a70e5461b48fd8b1212b41ddc36107750ba6202861b05d1179e191832111450be654b88fc85d313a42f383850a3e0ba417c4abb89622c2445d48b386460c6c459489b86460c8444d45298b1225da14dc29b0a5117d606185f4955715dc59940b38eb202ca02bc54300ad14963078524953f1844146462980aa387a130c62904c10a1e06582868907169c241471b89621c6a3a1c1c10e85258e0668b84891312a424448c992c60c9418e88c892c725dc18f88ac916b22d41928962952f260419288d2936326c418f88b4951b2a344c4831d14292a36190831b12ed29964bf832511a1200e4018989064a236a401c321064622b20ffc32d136902ee0ff825b017609b440145bd86d216f251eca3d095e129c45d4a3d93c212ac45b4a17917a12ac4f949ed91ae12ac53e48fd94ca2d6c469455f930a0cb43714371896212a447e436986e20da408684170abd232e307828d0aaa12042f686190c3612744f648c79196231c192897491970c7418f88a8911322244638323142122be50b88cb063a22ba50bc31f064a25e2444c31b063e235a440c8890e9622020c6c18d07b1246e258891a8fbb12c43ee4a13896212a444c48e9895a23a24e2c4b1095a23aa3eec4ad0fb923b625688ec9387278c22889ec93832b0c2288ad2936f15ec56a416182c203b40af48ed896223b24d9c371009a10ca4d7c4ad09522aea48cc4ad1231269e5a483ac923312c447348e9896223a2410c8211232235a446c8a111260c8444648ab930e22ac19088d8930f0c8c19289868237046c16b82e492c3269c190831b12c1269e4d8831d12c51b8e25686e2931f046458c477597721dd45434985895a12c445b484f895a213a4b7c4b111ad0a06546857d130d0346068828088bb12e422e495f83fe1d424acc5890af6263a4a1c4b1095223fa495c0d50e05246e25488f892330c944c248cf919e0c6c1908978919f262c18e8a1691430c94191890a83fb12cc0fe489788a61154559488581da2c0a40ec58110391b56024804d036104b609686d490e316244c546c58b2a1b12421c4171085213e25888968b83084c10c84170b7908462ca8210846308c42e0484787da0922421c10d14651eee3b88ba28f470dbc3dd4235846a270c3d1483b8b12228241bc7030501196e109865a90430c8419188a88f87001c1d647658eca1f0c18f832512dd201e016801b0435200e0e583ef03fd1ffe09882f08fc700b411c44b585aa3b120ffc40d096a07f407781fe8fbb12a447247d38c96103430647cb901605623e4ca9f08a22a5a3e1c3230ec91e6e5b98b0911c91e46195892a8f0316245cd476f81fe1b5a294c62f053a14a2117c22f15f9194e232862c88cf119c36b445986462d6a20ac4150ca511162cd85ca881712fc20584b908890e9622c83a4888b195422c84448ebf1614347452b863a1e020b5c67102d50836106852a8e9b19d43cd4745860e1c1239bc61b074d1c7636687008b7316dc2dc80be8e0326cc38089c48e2b12ec0f886b10356137c5a981588e0326cc1988a088a33184428c46ff85fe1bce08c8ddc8de310442078215041e00ba376c11d00e20b34028874485c30b84504832112e1) (ReplayFast.packedGroup 6 0x25e234dc8e911da2aac4e244f989f2245a167c5d10625025e05180af059e025a33fc3b9147d197e1aa8b4e89f31cd454a87350cbd12de2c184f882eb2a4c1dc8a84821f12dc0ba810e8cbf0ab44c646558b1225b231bc4b10952240216fc2df148d017e1b3805e8c2f16042c489148bdb105c51944f9855a1c8a0d7c1af09f220a218dc31b11be0c7c50c42d995722b1c1c28a9c832f065c16c435d86ba00ba18dc323063623320c5c18b0c2e23a20c5c60f0ef218dc4e284ad0efa1dfc0c5410d86da04322d9c5b304a10d76232835c831b0634228845515450ba631a85bd05d2114454b45af8bda082a27cc04b09f10f062d783c11319188e55885a7155d0f062d783c08c432ac41dc8aa68c0723a42d088ec8acb0d9c2b2838e800b0b040ff85e3000a268a0f3ca930646241a016c02d03cd047e08f857c89f306bc04980a71bc5079e27c81e68bcf006c01680850e921b4473045e393360cc44d58a0c85d30ba419083c1864622c21aec3c106b9065e1b18361158902b60cb80ac83fb00ac0fe45db934611540ffc973065607fa239c8270fb510be239842f0cba190a2dec5e714c916be192832111bd15f620b85bc8417184410541e78b16280c0f341fb8eb607ea2afc239080507f61e081fc867f1ffc19f452d86aa1f0c296451f8b0216142c489a48237083c10a811a898f18841108482894f14342a5449d864a022451d445d8c46088422e42cd859a25721b2c05106c90c4e18989d4882b1924279841488bb0ee424144158d52105401740eb81c603aa218c90d0b1210c2219c1ef1d1d08362d7820d15e110c64868945112a12c4192868e858f176c16344258c261e02201cb9704a10a86150823883f707ec6d98b9709f2370a0fdc25103f602140aa43a79d460bc21becd391a6e0e54614436992962b5c565844f15610d96435837c864f09cc3fd43158c5e0bca0f1c0c903c50c4e2f18852859b0ee44aa42c79aaa30cc1ca8d5a854b184c152831306ca12742f887548317194420141798962228a0b5ca6908a229ca0acc4b10952229a089c02b02f102b646884ab14cd01be55984af11e5018616987b9095621ba012c02500c201bc45f84b1015a00940308158815b009403089ff13a201bc45f832309621d7a037c061004a01bc25484ad13ee2bd44f2406f80c200940378113015a27fa089c061004a27442c286150aaa0c6c4df406f80c2009425d89ef02d6044c4f2845109461df4395880500de276a0b5c061004a27bc30a89ff062a0b344f24159842e0b1c4b5806b8b121a3a030c159004a01ac1938061015a26120acc0250af6056430a816a82b301ac03080ad842e0562035c0ad064e00944c2806a815b01ac256806b094a0184175844d042e02b41938025138e279c1b48964815b01ac1938061004a2bcc4c2406b874e01840128217015a01ac3de868e80d700940308327074e085c1fd80ad0af6062c03589c91172276422a879282d705ac2aa418b938e277c45b89d708a6062a1d3c061004a12ec175844d15e6085c3de896113e10da61588886864f01840128113064e039c2bd868f05c312c425488ba8227117c0894061804a01841708369095a278a1b4c06106af139c326867e85c3129432686510c1e11b4073811908660d7c1668a170e5e120455d42cd88ba0b32030c369004a0e9c030857b08c60d5c4e68323064222f44b482e11402247c2cd82b50f690e9e1b480250af60e9c4f885551196270c30c836713bd0e9e01283a7139a0c6c4dd43a786d200941abc6150e7a0d9c1ab4369804a11b425c811908660d7c22e857b11961174166816a86af271c18d89b4864f085c05642c7842e25820b5c8b3136102b644d88b480c315ec3474025804a05ac03080ad138a039c1b840ad82220cc405684ad145d02b632a8112804b00940308a8d058e02b41938528858f00940308a8d0c3626242c4855482d7009403082c7100605ac4818357095e12ac56080e715b50d5e39480ac82d7009403082c70c3605ac261877d0e9e1ca41b484a506ae0e9c58a84af05810e9e08c846d08660d7c3ec436980c20094163880301590d5e45684af09562654073899c858f01841988a4302d6186c261877d022207c419886b1010e1104012806112ee133c494416b80c22a1c012877500c2009430d816b14da12b41d3845114ee056440184c30efe2a7a0b5c061004a186c23680e708ba0b1c1ba88030aa900961968217004a018446d84b1150e161446d861b0c1e130c3be8b3514290096196821700c20d5c22f8a6d02d62a442c08025150d0d5e10b806114ee186c54382cd14da0c5622883a682d7018430d816b08be29b457983fb150e297c22a83a682d7018457983fb02d62a1c536894b0e6d0be626f8c22832f12bc0cb406180c20be418a815906d21ea430d855500c20c543b2815988c607c425d81110d6206ac067815916a60d5c34d42f9865a0184212843108ba1b8c17c443180c20c543b284258ce2118c0f884bb02220fec27084c70e29100e2bd879a86d311742af4315865a085c18a836905f21b8c0308369062a15ec30d8425098615ec2014425897607c4231867109c2131c58380ac862b085c21283690c361e743a78329062a2222212c21700c2118c170864f06d2197c201c77d0e9e100c53783151511100e3c186810fed0a461b1829086eb)) (q (ReplayFast.packedGroup 6 0x4cc61141f5826233a20cac397030d064e1cb843b030f05bc5a54171828a33a206fc05b1a1d03763508cb681ab0cdc0f140c1826232da055c6671a3100ce0a08cb6801303045c680df01aa037406c8d0918d233a46118077006601543148d19001201a42cf83910372029c3888a470ba2343c1a1837b0a1a05c46f9854f1a0e07d41428d1107ba3baa004c0d901ba33a406a8c6901be342434180090156308c02a80770eea258a055cc23014e133468940a7872e343a004c0dd19d206e43428df301b2308c06e8ce901aa31a406f8d090152002464881910bba17d43ce40098f4e344c3428df30d0638443148d1901b2308c06a8c690066037467480df1a12030405387b91a1e02ac0c9839f1a1a2cac68a8009011617d413282288013060c0c38cd901de00220c9c6851be61a1c6118055075a269c6d585691a0e2f042fa8775030e126466c40ab81be035463480d9184618a468c8689057603746748b8b032626b405541938ba20e042c08625032606542a940ab81be342406a8c6901b2308c3428df30f721e9c343805501ba33a406081610156341c5e085f50eea060c0c385bb19b102ae3148d19015615a472f8b4909aa10fc68684350b2a2b9a114c2291a0d1ee66888d0f0d060364611805501aa31a403b80dd19d2037c68483dd12c51eb61368cd88f4f0364611805501ba33a406a8c6901be34243d384cd0ee91e9e341807712c51e6e1a38137196d18a606c8c2301aa31a401980c10c520d0c3cd80688f3b341c13287528f371a0c06f8d0901b2308c02a80d518d201dc06e8ce912c60f94687462981be342406c8c2300aa0354634803300ee03746748d0f07ca18a46898397170e258c34146299a1e0f9406f8d0905160364611805501aa31a4019807701ba33a4060839d0f363bac6f9862906f70144388850d06f6201c13285dd192210a45c9479b81ba33a40dd8797899a34523c9c6110afe0aba080c66b0201119623285b48f17189c31f4785949a1b341958a8e8ccb03f457d8660864f199459b82fd064e0cfa0facdab16d600641bb8b450f4e07d239cc0c90ab9150630785411d3a256475746f3957e0d845534623890a1d0a30fc18718f5179600780bd1cbd10be08c85e5085d182e3368d908bef160c42c45498c4e15222bcc30b0de50e063668a610656289a05bc60b016e1b345108a5a816f17dc05b8597022e187c272862305da368426083810af2051c55246238d9a124a2fbc54b0bee0bfc6b4460b8d9a29741958a228bef045c30f862309861df43a785f7155214bc55645f78d9a2c142d3832b1449045e08b85f682cb189c29c81648bef1b3452b45e58c1637522eac99f0556254a25ec57b0e71124e531832b1451104641d868e8247038c09141cb810a16441f4835b09da19e4208850106a60fec33883ff0fae17940e585fd02ee1072237cd49188e08ec691435b8bee2d241ad4411810a13b420886710bca11ba208c6790926192420885d50f2d104605c84ed0b22094410b8752835f016c03e83dd1c9901c625e875110e601c420881ae8ad707bc012420d8a7615ac317820c8ef72b944fd822112a90f36340870a84e318442c4874f08820acc3ec83cd04e109fe5af827f09a108b63b8822d0f751de63668835125d0d1e7108e11087a0f8c4de80da84130d1c10447498e92097409d825a85330a6435b45c387da170a3bacd0f07c634523afc1190fc111ce239888a80c31ee4257806110ad0ac615882ab1bb10ac648982b112ad1c8e49e832b12591b9647189910dab0aac3c0461d8c3a3772068c0d1106d10b62c0887086db12e42368843082e0db421646998b06168434c43058a860c1234cc78510b1197610287ba8ca712c437242278c5e2bc41138b3a8c3b18ac3358643026e0bd202fc611095a017a0f5c12b03d6057a2d9c72308a211544a045af8b1616ca219c64b0ca502d632480b482a72d9410f85b702a507b622f81ec83df16bc047811103de10cc5cc827b124116be27e808f05c3044418381ef08661a6432e86d48417161c1054179865a0b82047c6cd004a187410a875f012e083c2c281790afa1c741b1808e82f3161430a8e9d0efa1d3c24f836702f20ca42d741798dc6213c47682b502f1187636687650c391d7e36680250b161924148cb57052118762c285af09620b02148c6cd07f6161474e877d0e9e127c1b3836305220cb44eb42db854e1d320fbc1f705b509161d78245043d128e260840887870f0c251448986ce109a0bcc5850e4101ce256817880af015c03942db8aee2cc2149c2db0525120e30e84828227044c2fb4409881212223a6c3070e991d66256836107a11d561988a0087ab19242c783d48b5f16bc2aa473786ce127a2e5c969066225d2100c081010a0802140c28108a226a21ddc4ad08aa0eea1e8c5cb07a2165c58d47358b1215ec4c4472f8b02207422889b68e4f2dd442744458aee213205dc95f0ea210fc1a980ba84472ddc3f6822288070c0c3a6422d845a100a19ec33d088919562c086548e4724fc22989468e03178c380838510190f6625883d8800b18d4002471985fe00922edc5db0e0107c60f881b08e2b19c45bf44a19156200c55584a08023172400880248a5315ec29446fd8eca2bb416080a58b120292376cae10e311bae28f868e84732c742828239017a1402354c5890b02) (ReplayFast.packedGroup 6 0x2e341f480451a2a021c0c181db01220e0c61180270036032412d8ce90b1e36c2043c0870936010c63480451a2a344c04e81730392076c1038ce918462c84686409d8012010c63485fd0e06021c0218c69008a34541f48d13010a0ebc0cf895b19d206ec04e825b0186308c064802681871544141803f019e00bc132825503f2070c683824f0dbe052a04ec01319220d241a98d0d1a1e10841c984370139021e0228d1507d2344c0098c910a0209746868d0f069210841c98bb2808b12640e88b8f0056378a021cd13002632440438039008633a40628191008a34540618cd9093236ac686842101d6041c65b40eb8d6203d2061c04319d2011468a801319220644689812503a6019c1e4814480cf1b2c0b1404380ce0ebc021809f89a63452033c0130342343c6898139196e0e4c68780131922108401c843b00ce1afc04f80ea80cf10845b64045875e010c0098c911a2603140dd819103be01143658d0d1c9206d2021cc230186009e6888d13002632446118035004e019c3418e11002a06d4686401587d2004c1a98dab16921d4402183fb002a1fac3eb84ed06ed010e0048af91a2d009e1f48c23002600240fa8dab0ea205bc57c89ad0cae343c6348043004e33620facd130026324401a8d0d073201a434181c19c2206d65958d0e82df0d4c1fd80150fd61f5c2838376803305bc0344015873e2e3428680150ce217640da8660802b14340288013073e0ddc00a8019082e11ec1d641b589720dda0d2c5ab19b1046e00486b9010a0d4c08d8768826732dc08281d7196e004c0ad8d0f099a2c5a082c0131922038c0c88039020a2c3206ecd0f07d200245c6813301ba308c1d484cd080234540218c69007e024c0ae81da81bb04cc68780131922018c06481a50d061a2415d81b5030606446348b1f040e12641a18d15068e03720dac4cd03be06ec68a41a58192004c648803500c601a41a183531b56345c24d83a28267343c0eb8013192233640728185036a069461180350192070436586c90d0e3854034816d02660d0a0e0c1d71a1e069461180c90026324466c81b5030a077a0d2ccd9002600242668d1509ae009c634803f035602420a2c013192206140728d13028a156461181a1808a34320b1c00907d2004c64886bb02c60684684848b0ded06860da80090bfa052c68c8d0f036a01e402d83e51721052e14e80ab1a1101161a980450742146a0a2c013192203242b08d0d1b56343c23e8397165904ce23e8daa824b075c009844d02b502ae06683f480870fa4004812519d213740e480430506071c6898077010a04cc0638d090bde02aa099c43707c6016c72687571c9211f45958dab1a19049603b83e300b6004c6488009037603140c8855d03be0a0c36585fd1c52073c65b843d1495009e0098c91007201dc1f1805b01ca07040c481251a26137467480c5004e18f42ae86c904ca0a0c70a816d02c611f41238a4f0fc6341a092c013192203941f184370e8611f46d58d0d009f2cac4258558806710dc21e80331a25004e0098d0e808f00dc5c34013809e343400980090cc631a402380ef87963442023c0090026198c63480471a26049465b843b01de1dd42698ce9026615c466c41338e82009a092c0471a26013c6868393002604cc6118b4b0d0638445958d1501ea07d2077c013008e344c0278d0d072610ec31d87131b8a0b1411b8cd901de16ec68a81c5098a11f40bf404f808e344c0098d0f040e31a40278d11024a05146118b4b032a1a2421b843b0576345465b84d303a633a401387ac824b343c0238d13072e05c2027cd0f008e344c6f38c23072e011c6f38c2306a60214009820718d2343c0278d1316961a0c3448e2105760af4092841f06fe107407680ef196e336421d8236824b011c6898013169a115c65b843701da04c468a85bb19b2009c674404788ee011c686842906f5011e26e8ce9099a34540a58c230192343c1ca803700d21e6c3414013824a34340098c69034a33a40d08cd9036a060c0238c23006e03240ef86cb036f1a1c0cec34300d1011e68781251a1a052c689801318d2069467481a119b206d4023818300122e34049815d04f6002468480cd03be1b2c7248b2b1a2a0fac1d58400824b004c63481a519d2068466c81b5030604940b8cde71845049606481df057619045c68b8304ee09fc6848d070eea2d82060c6571a11004e0608ce902e2308c0098d0d171a04946898429073a04a41bb85091a2d049606181831a1e0e5c5a581250d1103060098d0d0306067466c80c1037a134c26e8d151a2610e43568e1516a211f42428dab1a2105c60098d0d028b00240a583a102660514142403b9a320a2c68440138026030c06281711845004e0098d13007632dc0a5835f0306308c26e8ce9036e10d4365403b8aa6004e01d8cb7002608a40faccd907322d2c34482bb004e07d2009c03b196e03b40c181cf033a33a41e58d110266308c59080131a29049615d81b903bd00ee09287050306099c389803b1a1d099e0c18dc5057608dc0db8cd9033a33a201dc34b072600ec595838b070e2c9c68a8513013e0f9468884d31a3233a431e82650cee342413385c51a0d0eae1d58d168aa704dc68941258876343a006ce111c420e1c006812489ab10dc68744358d0e0d0c5a543ad8a9e345a1bdcb931a2d0a16405815e8453)))) (q (q (q (ReplayFast.packedGroup 6 0x2c94372400b8016135c5d8400b8ce203f401d853f00720fec3388795001613b42d88649096612e4366802d163a14143b88dab04ba00fc16a8749007a0bbc163403f8c66176c0c782df0bcd00f617f82f0805b12e425983fb059e18e4016403b8b2213b428883fb176212cc25c8dab005b0de410b802c807300e42e9875b163900e61fd80390b2213b428886490ce21b043eb403989da1644491400b87f6085c50281cb024e192427685c909f61b340c7803b0b2219240f28217070613b42e484fb0ce200e432e8a050d9a072c28682130dda118c2d883a5007a0b8c09d8bb104ba00ac0bf84d90bb6002a01ec5db148d00ee29f846080732b8c3ca400399be33dc6978d3d000631ea01ac22b0fd219ea019c5a712b9007e151820f023d006e315881a803319ac3bb401588460002009c4e504150036183802b004600a428b400b83020b02004c9cb150214745414001800233a40058139000233a40058d0f184600241cb813d1a2500260098c91006a00240c1800d002a3444687834f000233a40c3870f18d238040cf81a4801300340008ce9001600546888d0f001204e4611813d1a2606543818c68801b343c00c8d13086e345400084d319d1002e0098c91196e038c00a8d111a1e0f740008ce9001634341e58c69001a0d0c00d809e801b004c64880e3002a34441ee800119d200fc0ed810902a2060c66c8d13037a0e4c21d8559001a1a92005ccb71a1e0004674800b18d2007c61184d31a2a071401980c71a2e097c6844033800233a400f8c2302a2344c21d83a10026324407180151a220f7402d807d0012292c3848e291a2e097c01c8d090802125c1f68d18803f005468880190326344a00cc00109ba33a2005ccb7002a344468783dd000233a40098c91171a081c0cf8cd9037a002c6848de7184600d4065801909ba344a00cc397087601a400686828017012c13e8db0800300040dd80151a22004c648801f1a1a00f400c800b00660e441d48c231a1e03240348687035d00ce00c80131922007c686803d002a344400083df037601f401d8c69008a00cc6118055036e3932022c0c905f100ee00f8d0d002a03ba019c00b09be31a40a081328017344c019873300263244000801f1a1a108426a800b08ad00ce00f8d0d0382000200cc0190076308c6878033000100ee00c80010076343c21b814f1a2500ee031801f0686007c68680011a1e026c14180151a220f7c35785130512342401d85d70b8500ee68c85a31a2e00e41c040198136004c648801f1a1a00f400a8d110076308c6878343003100ee00a8d11003e34341a680010026324401d83910752343c5e68d12807700ec65b801f1a1a000425f80150026324402280e519b22d4c3508d0f0826045c1c98048808b0a3c01d8cb7051234240418047008901260a08d12808f0054688800107be004c64885ef039e33640c286228077007c686801319220004586803b1846041463484df0026324407180151a220f7c1c8801b1a1d00ee6e286890136004c648801f1a1a00f4031819c807317842e8803a803f075c009801f1bce055a00fcde7003e336402380151a22379c6118055007200041ef81bb00fa1ce2023c1cf0102002414180bf07da011614b8d18803f308c0648013192200d402a8039002a344400083df037601f4242825716461af400f869504061b1c14181dd066a0aa468487310cae09940458c688073004c64881830322081c6344001802a344400083dd1a1d00063cb8d130002029c0228c2280170e4c6874001801634640dc87971a26345400a8d1100fa004c6488009008a308c01a80c9170e013c342868905120a3c6f982bb1a12000401c81d118d2336413a81850ac219046864045801634643cb8d1503ae004c004804901be011414780470001012668a879703ae004c06280cd18d2342403f85ef008f074c0ad4045801634640dc80151a2201f47758df3078e1b1c02280398372004c64881910bba02ac0ee82651a120cd433b400b83720054688807d0026324414b800b1a1a011c6348039018a01240b8804f80aa013a024c7971a2601240538c228093049c68b40478016343468a8009171a01241c883eb008e1902024c29703720054688807d002632440248c2300aa00d4064804f9bde2e1a024c00b1a1a34540048b8d07d619041d0804797421342005c0df002a344403e87971a2606e414b80431846002c062804598d2078468b400b802a344403e81b9052e010c61180131922393477586c30792395436383cb18d200fc0ed80cf0306099405585591a12002c0698a491a0d010e02a8399019237bc02340278a72040200ac02719d2037400a402789ba005200dc0db087a1ad438b863a802b010c634801b007e002404880151a2a344c68780131922011466c80e5008631a40c1804f0236343200dc0151a2a010c63483af1846009c06580c0802b0fbc0098c91008a3364072804318d2344c00480151a1a012404a8093019e060c00d8c230ab2158412e86a5013211f42b64049808631a402480151a1a0fbc0098c91008a3364072804318d2344c004809103061564352801f00ce33a40d380871cbe11f40b68099037a1a9c65b81391845019e0098c911a26011466c80e50ab20f2403381d30249021e2a8818319b2004c00481ab039a09541298d06808b010c63483af0012) (ReplayFast.packedGroup 6 0xbb43c188e9086e0d44274833a80a7002c47684a5004a26143628095109d00a627584a50c5e0bb425f820100a600a400b82dd0da101be5948e9c801f113405d800f00de008e32686911389003e22680bb0c96002c00780c30046005c015841b018a213c4e2859b0d3613ac0cc85b50b2a261404ac09500e5031647b84af156d030e005844d0176030c029c0530a6e1a6a029c8ed138a014c275869a801f002c22680bb094a2714476850d0a0e166c0078053018712c4184405384221c9c039400f8836014c0bb82ed097e003a060c44d046502fe3bc8381055a2182055cccb1aca04d465540a78df6152430540a58642161c22088411615027e3088556813b16143a7873681370ad42224099973a035a02ac4ff00a9025630d84b6812312b4244408b8b5a16ba043c41903f901a627f81ec80cf13dc1174011842e004202ec4f50a59016e22a88fc80ab12ec17540538966088a027c4ad0ac9012e366879112750126180861c808f130c3be878308821a04134823d0db9011639282450e3500fe1b58198807b0c9401f403b856a173a01cc30b085d00de2d087b4806b002c200402d89ce1462010c2a10471007629a878a801f044c34b400b8b221c5400583fb001e0074579802106e200b43668217006a252c02389f1065614a201ac00b003a1b3459f8024805b1b3410b8802804300b45798035003a003c299800b0d9a085c3b280210c9a062a010c01d0d9a085c57987650c2a0082019cb730ef900b63388049005a113427084a5006a1784579801d0a1a013c0058345004a085c3b2854105fe0b1a010c05d003b003c01a85330a7e0fec005878510f62bcc00e890711c623bc480803d06c212f43b383b10065007601a853f15e6003c43d85330f0a002c00e804f07f60124016803700722ba45588acb070a0d843098ad70076011410b83830d9e2bfc010844d072e11240bd87ee808b1b340f3403b806a14fc005800f07f614cc3c280370072281c01687c7065a014c54940398af600e455f894d08ba27a201cc57b10f600e437983610772251426389dc807315ec01c877b13f6120c19686cd02e900e62bd85a709d20ee425e878d00721d9c0c4870c806f00d429f8533003a003c1fd804900161b3401b403987722bfc38f84bc806f1e1401b8ab1070a04b456b40378f0a13a42d38037025a00e201bc3230f0a00dc09682d8806f15ec385838d065619fc25e40338af621a200ec0350092002c00e83db1cbe1744022401d806a174401a853f0a6600dc3c2800f009e0fec024802d001605a42f0805b007601540198d431a8e33c46a5807d0c420b340e3801d0ee2342c11082950a1a34e472686ab028638a40a68cbb0246325a00ec07d1a96351c02a887b003a34b439c855b03062ba4565848506c20e6c5b1806719b900ce0168049006633f43338d00806700ec0058169006e00d4299853f009200cc6bc82cd047634846ae842306060cdc0ba4033807600b401a800b02d2003c29f80370a661e141fd8049038e012c6be80691a3e08ec01940698ee234c45b082bb01a9012e02a878500fa1884166823b00960a2c2d3873915d22b2c1b08068809734946b084230606012c0ba4069830612142608aa108c611240bd850d19c5019e550817b089a112202dc067183e03346164037806a0124016803b00b617442f08045006e019e06580c919e1011602283df07ce35f2022cd7907c2361201bc671009e06cc02d8087006a178401d8055009200b401b804519fa351c0dc833712c61b1c0f140378ce2013c0d9805b010e00ec0168049006a14342e885e100ce00dc0058069038e06e467e408780ee01f403c8c7f19ca24ac5af81a30ae501a61438069052a352a034c055078e0a1c34186c719e201a40f18d390d560cd40a68143004a325c65d82e7170101160168049006a143401d805b0ba217840338533010e108c579892b05fe0112043c0551a3e33b46858d2500fa06ec1458739030624ac1e58c6c80cf01546b58d6d1a7e33e46b880cd03760a2c36186c701a9016e00581688077002c0b4804f1882016c0d9803a80b700b40278049006a143461d867109c20ffc25d870307962faa022cc771ab20f2c6a9400f801605a42c8800f16ad00f648383b9120100d62c8803d006a11b41fd830d001e00ea01ec0350c0200ee2c88128806b08641fd85910ce2012401684e1097212ec005835b009e016c28887f5007601143668217004a00d417f81eb1c0e00f2022c6cd134616443388049005a138425c83fb00b614443fa800b009e12ec10b803506b60bfc0f58e070089016e01683fb009e19c402484e1097616441ff80910bf613bc278863f09d6141c189805b0886045c271800b06b608d40338785128a2a9c55883b916b2165c2df8409153210dc23740678d9a1c6202dc16102be00bc0bd87af19be187c67b404f87f60ffc036404b866e3402024c4cb0b2219c41fc8664808f1cd434740459752358c33f8a50807b19bc5d48d631aca359c66f8281090a20541b6403b8616372201cca93150a128c53d402d8b221c5433883f909b21992005c219001616a401d400b87f600ec29f800b042e164432481e5086200ec33880390b2214fc1fd800b0c92079410b86cd07ee0e0c016803d014a1b84208403f89621624146403d92fa0cac4b8402d9322238c53180890556)) (q (ReplayFast.packedGroup 6 0x13437f801b0c5e000c16a86cd05e6089c0ea84930b2213ac01185110f12015201ac03505fe030a01ac03505fe0b5417282ff026e0bc201ac0030c6218bc31585fb09fe0bfc16a86cd0ed61dc43b080a901720b9413680350116002c05b40358ef20e0469e8ba9056a2822018c62f15fa08c4293400385fe1b5c001806d058e135c07480350b3a00c201ac67d009a042c001806d058e04dc04080e902520144051850b108e00d2051c54f0061020603680e901460ffc0288ba50c59014603680030a9a00c201cc54b00161532018cd5715a6357a001c00305fe00e409082d500a22f2407486d701fe046409b86050c5618bc2a580aa800700e417f82d5006200e417f812105aa1b34074808100060d5431582e501fe04dc25380ab9abe30dc1cb80aa80071b34001803881030b5431783550005015628680550839000e17f821705aa0b9432d81310a1a0204041807f0592000a02ac2c900a900e617f82f105ea18bc31585f909fe0b5417286ff094e1d843b580a9017202f41368207007236c45d0850f06c900e617f82f10ee2000a00bc039023217aa006c017001903162ea8a8280fb220c56c407b90be20bc4c14079842a105a03bc221002b0c2c00a406d81b201b203ac6cd1459010610b87a300820b4c3ed87bf0b9221e4239816680830dbc2e04033864a004a00ec01d0efa031200ec07500ee085c03d8119018e1cec3a78041066a007431a807900fa00cc2c28811093e12441af80f71025031e068804080f70cac020407580ea01ec03bc44100ee0354020407b8082085c0684077808201dc03d832104dd01d623f807500820cac40740c59d3a0072020c6cd008101d603e80770b0a1d1a02cc62f01e20d640174041803a01dc03d8059108a01043ea85830f8a0ab474e877d088209aa020c809003a034c02c884500ea01e403e807b05aa085c41c86151d3a15fc3be86f90e76031418c8651041e08543ae8da10082138c2f8862f091e1b4441940c580b2211400e8217107215fc30a85f31b41016600588390ce201643d584bb003a03f441f8e9d0da61d2a02cc01d001620e42c2869310110076366801d018e034a00ec01d01aa0164063832d0f81016606380cb018a0c2c19680770ffa002c01380590fe5031615580cb0616007436685c70596031403b838318e1031e33e80ca80b301042728598803b085c00e80db018e016443686cd018e20cc19180cb0cda02d425c80dd10a1016600e80db019e01640688323095601f403b86110b0a0adc1d883d680b31b3403c807d00ee20e406b858500b20d9c066873e819f12ac065866d0d9a01e403e807709221cfc19980b50972033c41c83d31059033e195832d0cfa1f7a00ec0cb0cda036c063807900fa01ec0718767076e03ac00e80cf0956016424880d7064615ec26d40d7819619b4366882d01be20c2067c0c70d9a01f403d883310da0c8c2588658803b031c06d80e30ece0ec4005801d01ae21da00ec00b018e036c065866d01c61d9c1db80eb1bfe1db418886cd00f201f42558059091e17a4072846b003a033c304804081cb20b442e83230aee0aba071c0cb0cda031c03c807d00f6038c07585630ace0394020800b003a21dc235805910b903ae03c807d10ea12ac02c8491091a216c205886681cb01e403e807b0ac61d2c2b3888110da010402c86270a72373c42a40e3819601f403d83b7042e038c2b185671102059402040e3818e1b3441f887510fa0c8c25586110b0a0ada06fc4b904c1037603e80770b0a0d9c38580cd86660f62063c0cd0b1e032c06280c70cda2df2066c0cd0d9a051c06740cd80fa01ec06685630ece0ec406b80db818a1b343d2832b0f55033636680cc81af01f403b84b103e5032e41286cd06562122062c0cb018a13fc40040c58196031206ac32b0f9d034e40483310fc903461958816819f21141958822819b207c195883e819719b425d80c9053e032c2b9829f019e2d1c18b80cd02d20c5a067c29f019609e407940cd8932177a065c4c910ca192c71785e50499032608884bb16be07c2063c53109910316198882481870bd409b8ddc81771dcc04240b1823a11c403840af8b0e1a3a052c0a51d9d02160418085015e02c43cc40338dfe117c01940958b260b0c06882d0806700cc4d1406f84a20fc410f405580fe020c0408ba903361f42029c38f0be20242027c405009d00ce04789ce801f014c0198451001e0c1c382805500de23ac04a8a2e80df015401986190d45015600783070e0a1d34153803308a2008c3078ac111ce01543c08b711381003e019861908a2008c307802509fe130c3be800f02d62b04473832316e5003e037803308a2009427f800f14da23ac191858507e500ce01980bb156a030674e809d0ef902ee03780338d9a009427f80230c1e05ac56888f31d3a0c8c01940958b0a1a4a011c02300161cbc00782170d9a0ba434740558cea07da029c1190d9a1b5c012400f801e00a627f87450049008e2268054801f003c3ee8029001e1134011861906e21cf41af8119047d008e007802306ae00a60078029096212a44784029801e114422984b10952238447c875f11c9008e47a84ab1599003e2268635001e008c119836880471934348800f0d9a03042d98925025e026c005818c801f039c007864b0046271448c800b11da166c0298e9d0052) (ReplayFast.packedGroup 6 0xd433c80110432084c08685ec806b009c040858d09da085c366808b1d3a1df43c1847f0d0200ec0288035085a12b41b083bb07a2233a01dc0270016010401382170d9a022c01d832d0ca900ee74e87830d0200ec0218321065a016c4f34043932e233c1dd40419d3a1e0c340877d08fe009c10b80810c2a1634276808b006a012c30b80470eb2243a01ac00b004d00ce1968908804f0064047806901160064366867303fd006636689ce80131b3400c80091671006600480ba802b01bc01082590ea5002627f86cd0032005444180350082015c02180270012012453f80ad0066260a024c043006a009c004832d12ce27d451e80328087005c00c403580120064020804906020b2c0218bad002e18ac41e804d167e082410d402780120064020889911f2235445382ab065a22ec02482cb11fe089402a88fa8013006400a80410142002405b80270a2601f2013c04915ba16044a886cd14fa0ad456c85790b4201d41e685cc801300d40138019002a11d433686cd1bb6017c25c80b5014601dc02082fb0032005423a866d1bb61b34050806706ea002203bc019002a11d43368ddb0d9a02aa033c04105f6006400a84750cda376c05081790011017e00c801508ea19b46ed86cd004e028405d81ff00be29fa004c6cd0c221e4c187868b001229fa01ac019002a1514185856e804f00644418014803300d401386370031009e01a80410b0a2b7a00cc03500322a1416d803500322a140208adf002a028401383fb15d6027c3b685cd0b362ba41ea8abf06ce3702013c03500822b7c4d086110f02240200cc035065628fa00ac035012a022c020830b00f6113403b844f002a040c4a740158616000c05380270032019c00a822113d5029e18580a680ef0c2c00b800300ed01ee1858017000601ec03bc0770c4e182a03bc94913c201dc55e407b8d9a000c03d88d5065a22ea03dc4af011601ec0508585054901ee36680030082015e4f9832d14f9010e03d80c48083085c01a800b017e010c4d0890112aa2bac02082ad084a2afa021c0bf00161b3402183050145010e05f8057018602840638983126a010c3098699110629fa063c0bf06560cb418289b8818712b425888e4817f1b34001800b0146002c36682cb014201ec05f8983085a2354044865307062c9205fc00301770cb478d409580061b343cf4035812a185405d8035018605644a18a13055a1c8201ac0bb0c2a030c005891b0eba1a8c01a8371041a02fa061c0bb01421a3a05dc095014202ec32686150cd216244cf40bb812a002c3224095812a1614050868f094a025474e877d0e9e02ec5d8852f06e102fe25888fa817702ec050868f012a3a743be874f00060854107852f06e2163c042857d0fb9025610b80a1017a085c51c80950177085c05d40bd92361a3a05dc08f016f27cc1988a38812b0cac04a8a7c815724d4196891c81472a0c19689f881432314050831f0d9a283a02cc58f00b1028646286cd11a902560508217012902862ba80598176083c17e8b3716860d0402c80a1045a0bc419f80ed057e07ea050c88502a901663248b37168613cc3178059096a087c098875b1241025617e8327012a0bea045c0030e3902063668003004901fe2bd8a8680db160452240678d9a29d41958a348073014410b8a6900ce00e4537804314e23a743be88d10dc62874505406789fe07fa021c04314d6220c00181fe80a301444bf804314d607fc01c8a6f0596218c02ac301000614f469e4051807229bc4bf858314e23a743c1868110c6173a021c03914de16840288a69042e00e42898a6f12fe010c536824b1bfe1db4033404383fe010c538862b0072014453485130b1a13b4116805480873a743c18681007229bc021897f00cf17dc49840438086014601c8a6f00a229c405081ff0c56087402ac301167901462bf875c8087085c5344039808629c474e877d0e9e002c534803914d613942c28486808700e453589310cfa01dc4e34035800615ac2c58649006900e60058a6902ca29c430a86a314da19241fd858b006b000c148403180060bfc003402385fa0d0200eca1316ea0dc200dc01d0085001e011853709d62bf46af801b0722144c0038c3707da00c43e68d6307121c5c346803500fe2d2c63d40358a6e357c1c8851300360fb401180310f9a358c1c487131b8a0dcc1b584eb00ce2efc24a80350b6900c627587e7006100d617380e101f203ec660826319bd008e29b84eb00ce2efc317858d0b9219e4149849501e20b9200dc5370491000e17f8115003619f401c862f05aa00d400380e90006006c10280230a42183420b86d105aa2cfc33e80030d9a0b9407f80550656014202aca6314b224941e18a5480a328a450f8a1b05020f0a011c6cd004500d616a801b0cfa0c5401c40238f6e20aa00dc2ff05aa0b94085804d0dfe01540018023070200d400d87790d9a2efc6b28051041e01b469e82b51056298c0be813f124901b614d86b680ab008c01a801b05fe000c3bc82d50d9a2cfc0368051042a085c17280b70216025c0aa858f0cba0a644d64051859602fc69e40238006008c59f8117006a006c17f806d1aca002c0f580b70276357c78684371acd008e37f82ff05aa0b94317803500362efc6b28023041e085c34e8bb516aa355c59f800f032d008e01a82ff1aca2efc16a82e50216))) (q (q (ReplayFast.packedGroup 6 0x3647780058022085c002800d004e1d14508833109fe2732002c00f000a009c1958a40801f00440078649001a05741958033004e29142c082b5006d004600e8011002a003c0138019004226ec500831d0656273444e84a500d50086008800d004e0cc419682e11421006600c801d8022005401385ca8033001400a8033004e00443f88a41066227f2008c00d097600140078af309da16342e486490022086410980210abe02a405c80930032140c015835d1b621e8200cc2e303e1005627f800d801e00340028015008216342768217045a00643b2801d001e00342e48219042600442be82170082001401980450d1d0076216832b0d51006617e8b370cea0e9a006c00d0d9a010400286350a8e009c00a8e9d0efa0044007860f11120acc2ba851f00da021401e8b3f05fe11dc6b2832b02d500363668041000a18d42a38011004e2464030896f001a00f415882e30dcd00563668015042e1bf200ac0270031003648c8b1912350016013800500320b543668005002a009c006851f001e13cc3178e9d0efa183c27f8821003a1f4c48c82b2803b009c410891b0dd50056006800f044e14ec008400d801e0ed42c784f30c5e1924306800d003a1134008801507fa1acc23382ff0b720174095852305ed00360078005076a13cc31786490c1a009c378800d135d0076007858f002a1acc2db84f30c5e1924306800d02a609541da80051786007425d808d03d206c40d682e31b35007600784f30c5e1924306858f001a054c139800517860ed4378865f08060044013888913e20bfc23b8d55079e31e200ac00f0c92083c34e400d89e618bc324860d08360ed4107821508650016007858d0022085c01f8199002a085c008800f043217242c6803f042600bc08782d7006210540cc835f161e0034002400f8046002c30a8029006a003c012803b0f5200742aa8031094100760ac801d128500ee00780350052008c01980111622009430a800b006201143d484a10aa9003e30a8033004600a401a800f00161ea42aa88af0c2a00cc0118029006a003c00587a90aaa0b6c22288c8801f129432686510022002c023845b08d2003c01d404780e623b45ba89c4808b01cc3018b1311d900d610b8023808e0114011803500aa009c39480bc808f008c01a8027118d01160118035004e231c02280230066011c3478033006a008c01384af120622a45ba80411209011e013899315822dd40208ac2808b008c394404187f6004201ec01f0021008e01a8e9d0efa00f40118041004e240c56084af0c1e0bec59a8a42808300f400884b9004e21fc23489b3041e15f201ec033006a008c17d8e9d0f061a04013803d0fee291201ec2fb004e00f404d86930d9a235a01ec0270d262412011c0270032008c2c98715006a009c444891b0d1e010401e4035806a009c0228a4509fe009c3aa4045804e011419e8a42808b0cf427f8027066227fa020c027065601fa01ec57b148500d627f8acf004900ce01380350d9a00cc49b832d123d00ce01a86cd042e00f4019890a807b1854008800b009600942c68583007a066474e80470f061ec449c403d804a13b42c682170022183c1af8021008a224c196888e806b1b3474e877f09fe009c3078035126e224c10b803d121500d601380350656249a01ac4ff0022085c446875f0016185c427868e804f00d402080270c0e103c20680510b1e083c02b806e80a31b340294027808213f402880270ec6023a02bc08300f1014e01280518dfe010602081ef018207fa020ce9d0efa1d3c39580410ede014a020c4ff0b0a3a743be874f0efe00d4307852f090e1bbc2718215041e01040d482b3001212c44e288e90c96021c3d98464808300d40288e9d0efa1d3c2978651065201640204051806a014427f80c10b0a3a743bf860f028e00241948b0880a3008c01a4041945e23ac50e8ac8806b1b3406485850c1e010474e877f0efa1d3c01a8051093d00d601a805b113e1b8c02b405b806a3a743be804100b60274451405b9d3a1df402d82ab04e1016e74e877d1122213c29540359d3a1e1c1e2877d006a016c052884f0a29016e0398e9d0efa01043078446806b3a7401a877c80af01040574055931e0042028c35f06c62c24045844b0011010602880411d3a1df427f809d0b790106020896080a3185400884690c9e130c3be874f01321d92020c4fd05ce186c01381ef0ad6023c25d8bb109861df43a780410162147c24f82e706ce07fa020c61b05ce07bc04784bb0ad613f45d884c30efa1d3c0138097008207fc026c5850e6d0106234804080430dac27685c90b1a084c20e810f004201ba024c44f0115010e34f86cd1515010608e88730de201c201dc36f087e27c42548008806b027401c40118006004200ac58d09da0052008c0270016009c01a803b0a1a02cc10b86cd01160104021861509861dfc008889f0eca183c5d540118c2a130c3c186db0efe085c165850d016600443078049111a2eac4494049855a0122021c08b004e1b340408035007601040218615008d010e04580270d9a00d401d8041042e00cc10b82cb00220ad402483bd0f0e3a72020c011042e0b2c28680b30c2a012c26187830db6010c02482ab0081012628682130432090c031837d05c617b2021c61509861dfc10b860f131600f446e4041865a25b201dc0270102) (ReplayFast.packedGroup 4 0xc37f802e80071b34004801500560114001800f0021000e0018045006e00640048025000e0114012861300320a342408217009a0012003c0210066184c15c83bf0939000e02383230c260114012801908b22eec36c87070eda1cb401782d5000600f415a833903b20bfc59f832b00520cbc20281bf084e1ba401f862f000e0bcc002821d029209042d2801a801300bc27f800b042e1494004802f006e0064012802b056e0ecc10b8005080e1dbc0484009801600c433880091031002e00c803d008a009401a800b000a14940068023004200441b380130e3600ec00e4023808a008c007c32b001d008e00c8045006a00940058525007a001402082b9077e0cac02184ce801b008c01c86d500190066016858900321b34013402d8b0a085c00240278656008200ec02d00390056013832b0029011e07f86d7005d011627f802e8087022400c403b875e2d5401f400989660022018c64b0011009601d80e70061007600e86cd06560092002c005008501060028aee807f00143c2403d800a1c8a01dc0050c6d00de002831a806b00141e04033800a13e2018c0050de900be00289a2805700145184029800a28da013c005152900960028a92804700144cc4021800a263200ec00514a10066002897a802b00145294011800a237a007c0051199)) (q (ReplayFast.packedGroup 2 0x11d432386cd031e20344e7800104420024576800b00ca10ac3a7876d1b11002e11289d28013000c00286cd000e220c406818f08460004110878f0ade150c4e784e50206178c33684750c8617fc17280ff003e013c0ff40078006001436681030bc6005c23c860b03fe189c02487011ab5001633e80038d9a) (ReplayFast.packedGroup 0 0x60c2c00180070ade001444184230a86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27195 : (runProg 6 (evenMask 217) (s27195,get4 s27195 0) p27195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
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
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27195 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4363,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),Z5496,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6745,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4683,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),Z5628,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2304,(R (R Z7020 u52 52) u99 99),Z2304,Z2304⟩,Z3335⟩,⟨⟨Z447,Z5034,Z447,Z447⟩,⟨(R u90 Z1424 90),Z5968,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z7473 u99 99),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3610⟩,⟨⟨(R Z651 u93 93),Z5238,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1764 u102 102),Z6340,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R (R Z7828 u52 52) u99 99),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4408 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R Z5526 u93 93),Z926,Z926⟩,⟨Z2151,(R Z6791 u52 52),Z2151,Z2151⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z317 7),Z4925,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5676,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2345,(R Z7150 u52 52),Z2345,Z2345⟩,Z3388⟩,⟨⟨Z493,(R (R Z5102 u84 84) u93 93),Z493,Z493⟩,⟨(R u62 Z1515 62),Z6052,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2643,(R Z7615 u99 99),Z2643,Z2643⟩,Z3672⟩,⟨⟨Z683,Z5290,Z683,Z683⟩,⟨(R u104 Z1857 104),(R Z6468 u99 99),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u63 Z2830 63),Z3914⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4456,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5572 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2222,(R Z6863 u99 99),Z2222,Z2222⟩,(R Z3119 u122 122)⟩,⟨⟨Z334,(R Z4966 u93 93),Z334,Z334⟩,⟨Z1217,Z5775,Z1217,Z1217⟩,⟨(R u63 Z2413 63),(R (R Z7255 u28 28) u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3451⟩,⟨⟨(R u76 Z581 76),(R Z5129 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1654 u94 94) u95 95),Z6160,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2704,Z7708,Z2704,Z2704⟩,Z3739⟩,⟨⟨(R u7 Z720 7),(R Z5428 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1914,(R Z6568 u28 28),Z1914,Z1914⟩,(R Z2875 u127 127),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4590,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u93 93),Z5595,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u112 Z2274 112),Z6931,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨Z387,Z4994,Z387,Z387⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5828,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u112 Z2503 112),(R Z7361 u28 28),(R u112 Z2503 112),(R u112 Z2503 112)⟩,Z3519⟩,⟨⟨(R u76 Z598 76),(R Z5208 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u38 Z1723 38),(R Z6256 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2741 u61 61),(R (R Z7753 u28 28) u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3803⟩,⟨⟨(R Z782 u48 48),Z5465,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u7 Z1993 7),Z6708,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u104 Z2923 104),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4371 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z5509 u93 93),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u57 Z2095 57),(R Z6754 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u38 Z267 38),Z4711,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5640,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2316 u61 61),(R Z7058 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3355⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5058 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 Z1433 90),Z5988,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2598,(R Z7578 u28 28),Z2598,Z2598⟩,Z3619⟩,⟨⟨Z657,Z5243,Z657,Z657⟩,⟨Z1788,Z6408,Z1788,Z1788⟩,(R u62 (R u38 Z2792 38) 62),Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,(R Z5530 u93 93),Z942,Z942⟩,⟨Z2177,(R Z6829 u28 28),Z2177,Z2177⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z321 71),Z4931,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1187,Z5693,Z1187,Z1187⟩,⟨(R u62 (R u38 Z2356 38) 62),Z7167,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3415⟩,⟨⟨(R u76 Z522 76),(R (R Z5111 u84 84) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u31 Z1555 31),(R Z6076 u99 99),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2661,(R Z7621 u52 52),Z2661,Z2661⟩,Z3679⟩,⟨⟨(R Z699 u94 94),Z5304,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u104 Z1862 104),(R Z6488 u52 52),(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2837,Z4069⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4463,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1028,(R Z5577 u93 93),Z1028,Z1028⟩,⟨(R Z2240 u99 99),Z6870,(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z339 7),(R Z4975 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),Z5783,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2453 u127 127),(R (R Z7276 u52 52) u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3470⟩,⟨⟨(R u76 Z586 76),(R Z5149 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1659,Z6184,Z1659,Z1659⟩,⟨(R Z2715 u84 84),(R (R Z7716 u52 52) u99 99),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3757⟩,⟨⟨(R u71 Z733 71),Z5434,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1923,Z6628,Z1923,Z1923⟩,Z2882,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4610,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1098 u18 18),Z5611,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u112 Z2279 112),(R Z6961 u28 28),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z404 1),Z5016,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1355,Z5833,Z1355,Z1355⟩,⟨(R u57 Z2518 57),(R Z7413 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3527⟩,⟨⟨Z618,Z5216,Z618,Z618⟩,⟨Z1740,Z6280,Z1740,Z1740⟩,⟨Z2761,(R (R Z7768 u28 28) u52 52),Z2761,Z2761⟩,Z3809⟩,⟨⟨(R u112 Z788 112),Z5471,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6721 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u57 Z2936 57),Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4387 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z897 82),(R Z5515 u93 93),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u121 Z2119 121),Z6760,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z295 u102 102),(R (R Z4907 u84 84) u93 93),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),Z5647,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2321 u61 61),(R Z7097 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3373⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5065 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u31 Z1450 31),Z6016,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R Z2607 u122 122),(R Z7591 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3645⟩,⟨⟨Z663,Z5256,Z663,Z663⟩,⟨Z1818,(R Z6424 u99 99),Z1818,Z1818⟩,(R u126 Z2809 126),Z3875⟩⟩,⟨⟨⟨Z35,Z4435,Z35,Z35⟩,⟨Z961,(R Z5549 u93 93),Z961,Z961⟩,⟨(R Z2187 u122 122),(R (R Z6841 u28 28) u99 99),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z326 71),Z4935,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,Z5703,Z1197,Z1197⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z7186 u52 52),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3427⟩,⟨⟨(R u76 Z573 76),(R Z5117 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z6100,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2665 u99 99),(R Z7667 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3716⟩,⟨⟨(R Z704 u94 94),(R Z5418 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u38 Z1873 38),Z6512,(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z2854,Z4082⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4559,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1047,(R Z5582 u93 93),Z1047,Z1047⟩,⟨Z2245,Z6893,Z2245,Z2245⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z362 71),Z4981,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1234 u84 84),Z5803,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u112 (R u104 Z2488 104) 112),(R Z7300 u99 99),(R u112 (R u104 Z2488 104) 112),(R u112 (R u104 Z2488 104) 112)⟩,Z3500⟩,⟨⟨(R u76 Z590 76),(R Z5166 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1674 1),Z6212,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2719,(R Z7732 u52 52),Z2719,Z2719⟩,Z3778⟩,⟨⟨(R u71 Z746 71),Z5439,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z6652 u99 99),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,(R u104 Z2910 104),(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4630,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1102 u18 18),Z5615,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u76 Z2283 76),(R Z6982 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨(R u65 Z421 65),Z5021,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1388 u95 95),Z5878,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u121 Z2542 121),(R Z7437 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3545⟩,⟨⟨Z625,(R Z5223 u93 93),Z625,Z625⟩,⟨Z1753,Z6300,Z1753,Z1753⟩,⟨Z2769,(R Z7802 u99 99),Z2769,Z2769⟩,Z3829⟩,⟨⟨(R u112 (R u76 Z797 76) 112),Z5479,(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u71 Z2019 71),(R Z6729 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2945 57),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4403 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5519 u93 93),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u121 Z2126 121),(R Z6772 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z304 7),(R Z4913 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z5668,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2336,(R (R Z7130 u28 28) u99 99),Z2336,Z2336⟩,Z3382⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5088 u84 84) u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1472 u61 61),Z6032,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2633,(R Z7596 u28 28),Z2633,Z2633⟩,Z3653⟩,⟨⟨Z676,Z5275,Z676,Z676⟩,⟨Z1833,(R Z6444 u52 52),Z1833,Z1833⟩,Z2826,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4447,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R Z5560 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2196,(R Z6847 u28 28),Z2196,Z2196⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4957,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1205,Z5759,Z1205,Z1205⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7236 u52 52),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3443⟩,⟨⟨(R u76 Z577 76),(R Z5122 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6120,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2697,(R (R Z7690 u28 28) u99 99),Z2697,Z2697⟩,Z3733⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5423 u93 93),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u38 Z1879 38),Z6532,(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z2864,Z4100⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4571,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1062,Z5590,Z1062,Z1062⟩,⟨(R u112 Z2269 112),Z6920,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4986,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5823,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7322 u28 28),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3509⟩,⟨⟨(R u76 Z594 76),(R Z5184 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1703 65),Z6236,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2731,(R (R Z7748 u28 28) u99 99),Z2731,Z2731⟩,Z3784⟩,⟨⟨Z761,Z5445,Z761,Z761⟩,⟨(R u38 Z1949 38),Z6672,(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u104 Z2916 104),Z4235⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4644,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1109 82),Z5622,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z6997 u28 28),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3319⟩,⟨⟨(R u65 Z428 65),Z5030,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1392 u95 95),Z5950,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u121 Z2550 121),(R Z7461 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3591⟩,⟨⟨(R Z646 u93 93),(R Z5232 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1760 u102 102),Z6320,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 Z2777 62),(R Z7820 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3854⟩,⟨⟨Z811,Z5485,Z811,Z811⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6737,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R u121 Z2954 121),Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4364,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z830 1),Z5499,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2083,(R Z6746 u52 52),Z2083,Z2083⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4695,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z5629,Z1129,Z1129⟩,⟨Z2306,(R Z7032 u52 52),Z2306,Z2306⟩,Z3351⟩,⟨⟨Z458,Z5043,Z458,Z458⟩,⟨(R u76 Z1426 76),Z5972,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z7484 u52 52),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3611⟩,⟨⟨Z652,Z5239,Z652,Z652⟩,⟨Z1770,(R Z6344 u52 52),Z1770,Z1770⟩,⟨(R u62 Z2787 62),(R (R Z7830 u52 52) u99 99),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4411 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R Z5527 u93 93),Z938,Z938⟩,⟨Z2157,(R Z6808 u28 28),Z2157,Z2157⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z318 71),Z4927,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5677,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2346,(R Z7154 u99 99),Z2346,Z2346⟩,Z3390⟩,⟨⟨(R Z514 u12 12),(R (R Z5103 u84 84) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1516 62),Z6056,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2646,(R (R Z7616 u52 52) u99 99),Z2646,Z2646⟩,Z3674⟩,⟨⟨Z687,Z5299,Z687,Z687⟩,⟨Z1858,Z6472,Z1858,Z1858⟩,Z2832,Z4064⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4458,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5573 u93 93),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R Z2236 u99 99),(R Z6865 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u7 Z335 7),(R Z4969 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,Z5776,Z1223,Z1223⟩,⟨(R u63 Z2415 63),(R Z7256 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3456⟩,⟨⟨(R u76 Z582 76),(R Z5132 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1655 u94 94) u95 95),Z6168,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2706,(R Z7712 u99 99),Z2706,Z2706⟩,Z3752⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5429 u93 93),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1919 u102 102),Z6608,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z2876 u127 127),(R Z4138 u84 84)⟩⟩,⟨⟨⟨Z141,Z4602,Z141,Z141⟩,⟨(R Z1075 u93 93),Z5596,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z6939 u99 99),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,(R u63 (R u31 Z3229 31) 63)⟩,⟨⟨(R u1 Z389 1),Z5000,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5829,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2507,(R Z7370 u99 99),Z2507,Z2507⟩,Z3521⟩,⟨⟨Z599,Z5209,Z599,Z599⟩,⟨(R u38 Z1724 38),Z6264,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2743 u61 61),(R (R Z7757 u28 28) u52 52),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3805⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5467,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u7 Z1995 7),(R Z6712 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u104 Z2924 104),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4372 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5511 u93 93),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u121 Z2112 121),Z6756,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z268,Z4716,Z268,Z268⟩,⟨(R u7 Z1139 7),Z5641,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2318 u61 61),Z7064,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3357⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5060 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5992 u28 28),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u82 Z2599 82),(R Z7581 u99 99),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3620⟩,⟨⟨Z658,Z5244,Z658,Z658⟩,⟨Z1789,(R Z6409 u28 28),Z1789,Z1789⟩,(R u126 Z2800 126),Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z5542 u93 93),Z943,Z943⟩,⟨Z2180,Z6831,Z2180,Z2180⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z322 71),Z4932,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1193,Z5696,Z1193,Z1193⟩,⟨(R u62 Z2358 62),(R Z7168 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3422⟩,⟨⟨(R u76 Z525 76),(R (R Z5112 u84 84) u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z6080,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R Z2662 u99 99),(R Z7628 u52 52),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3708⟩,⟨⟨(R Z701 u94 94),Z5307,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u104 Z1863 104),Z6492,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u63 Z2839 63),Z4071⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4490,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R Z5578 u93 93),Z1032,Z1032⟩,⟨(R Z2241 u99 99),Z6878,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z340 7),(R Z4976 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1230 u84 84),Z5784,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u112 (R u104 Z2482 104) 112),(R Z7288 u52 52),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3471⟩,⟨⟨(R u76 Z587 76),(R Z5151 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1663 1),Z6188,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2716 u84 84),(R Z7717 u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3763⟩,⟨⟨(R u71 Z736 71),Z5435,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u38 Z1931 38),(R Z6632 u99 99),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R (R (R Z2899 u40 40) u52 52) u64 64),Z4196⟩⟩,⟨⟨⟨Z164,Z4614,Z164,Z164⟩,⟨(R Z1099 u18 18),Z5612,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u112 Z2280 112),Z6963,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u1 Z405 1),Z5017,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u31 Z1358 31),Z5835,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u121 Z2535 121),Z7415,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3528⟩,⟨⟨Z620,Z5218,Z620,Z620⟩,⟨Z1741,Z6284,Z1741,Z1741⟩,⟨Z2764,(R Z7797 u99 99),Z2764,Z2764⟩,Z3823⟩,⟨⟨(R u112 (R u76 Z791 76) 112),Z5473,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6724 u99 99),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u57 Z2937 57),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4391 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z5516 u93 93),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u121 Z2121 121),Z6761,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z296 u102 102),(R Z4908 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5648,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2323,Z7099,Z2323,Z2323⟩,Z3375⟩,⟨⟨(R u76 Z479 76),(R Z5067 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u31 Z1458 31),Z6020,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2613,(R Z7593 u28 28),Z2613,Z2613⟩,Z3647⟩,⟨⟨Z666,Z5271,Z666,Z666⟩,⟨Z1820,Z6428,Z1820,Z1820⟩,(R u126 Z2813 126),Z3876⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4439,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R Z5551 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2188 u122 122),(R Z6844 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z327 71),(R Z4952 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1199,Z5755,Z1199,Z1199⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7195 u99 99),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3428⟩,⟨⟨(R u76 Z574 76),(R Z5118 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u31 Z1574 31),Z6104,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2693,(R Z7672 u99 99),Z2693,Z2693⟩,Z3725⟩,⟨⟨Z705,(R Z5419 u93 93),Z705,Z705⟩,⟨(R u38 Z1874 38),Z6520,(R u38 Z1874 38),(R u38 Z1874 38)⟩,Z2855,Z4084⟩⟩,⟨⟨⟨Z88,Z4566,Z88,Z88⟩,⟨Z1049,(R Z5584 u93 93),Z1049,Z1049⟩,⟨Z2250,Z6897,Z2250,Z2250⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4982,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z5804,Z1235,Z1235⟩,⟨(R u112 (R u104 Z2489 104) 112),Z7303,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,Z3501⟩,⟨⟨(R u76 Z591 76),(R Z5169 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1692 65),Z6224,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2722,(R (R Z7741 u28 28) u99 99),Z2722,Z2722⟩,Z3780⟩,⟨⟨(R u71 Z749 71),Z5440,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u38 Z1946 38) u40 40),Z6660,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,Z2911,Z4202⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4631,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u82 Z1103 82),Z5619,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u76 Z2284 76),Z6984,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z422 65),Z5023,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u95 95),Z5906,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u121 Z2544 121),(R Z7442 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3546⟩,⟨⟨Z629,(R Z5227 u93 93),Z629,Z629⟩,⟨Z1754,Z6304,Z1754,Z1754⟩,⟨Z2770,Z7812,Z2770,Z2770⟩,Z3830⟩,⟨⟨(R u112 Z799 112),Z5482,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u71 Z2023 71),Z6731,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2946 57),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4404 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z5522 u93 93),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u121 Z2128 121),Z6775,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z305 7),Z4922,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z5669,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2339,(R Z7133 u28 28),Z2339,Z2339⟩,Z3384⟩,⟨⟨(R u90 Z483 90),(R Z5089 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1504 62),Z6036,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2634 u52 52),Z7608,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3656⟩,⟨⟨Z677,Z5286,Z677,Z677⟩,⟨(R (R Z1839 u40 40) u52 52),Z6448,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u63 Z2827 63),Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4450,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R Z5561 u93 93),Z976,Z976⟩,⟨Z2198,(R Z6856 u99 99),Z2198,Z2198⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4958,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,Z5762,Z1206,Z1206⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7241 u99 99),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3445⟩,⟨⟨(R u76 Z578 76),(R Z5124 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1649,Z6124,Z1649,Z1649⟩,⟨Z2698,(R Z7693 u28 28),Z2698,Z2698⟩,Z3735⟩,⟨⟨(R u7 Z714 7),(R Z5425 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1885,(R Z6548 u28 28),Z1885,Z1885⟩,(R Z2872 u127 127),Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4575,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),Z5592,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2270,(R Z6922 u28 28),Z2270,Z2270⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z368 71),Z4987,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z5824,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 (R u104 Z2497 104) 112),Z7337,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3512⟩,⟨⟨(R u76 Z595 76),(R Z5187 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1704 65),Z6244,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R (R Z7750 u28 28) u99 99),Z2735,Z2735⟩,Z3787⟩,⟨⟨Z772,Z5450,Z772,Z772⟩,⟨Z1977,(R Z6696 u52 52),Z1977,Z1977⟩,Z2917,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4675,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z1114 82),Z5623,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u76 Z2288 76),(R (R Z6999 u28 28) u52 52),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3323⟩,⟨⟨(R u65 Z431 65),Z5031,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1393 u95 95),Z5956,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u121 Z2551 121),(R Z7466 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3595⟩,⟨⟨Z647,(R Z5233 u93 93),Z647,Z647⟩,⟨(R Z1761 u102 102),(R Z6324 u99 99),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R Z7821 u52 52) u99 99),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3858⟩,⟨⟨(R u1 Z823 1),Z5486,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6740,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R u121 Z2955 121),Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4369 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5500,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u57 Z2086 57),Z6747,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4699,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z5630,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2310,(R Z7036 u52 52),Z2310,Z2310⟩,Z3352⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5044,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u76 Z1430 76),Z5980,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7488 u52 52),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3613⟩,⟨⟨Z653,Z5241,Z653,Z653⟩,⟨Z1773,Z6348,Z1773,Z1773⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7831 u99 99),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4415 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R Z5528 u93 93),Z940,Z940⟩,⟨Z2159,Z6810,Z2159,Z2159⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z319 71),Z4928,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1177 u95 95),Z5683,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2348,(R Z7155 u99 99),Z2348,Z2348⟩,Z3412⟩,⟨⟨(R Z515 u12 12),(R (R Z5107 u84 84) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1520 62),Z6057,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2657,(R Z7617 u99 99),Z2657,Z2657⟩,Z3675⟩,⟨⟨Z689,Z5300,Z689,Z689⟩,⟨Z1860,Z6480,Z1860,Z1860⟩,(R u63 Z2833 63),(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4459,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5574 u93 93),Z1023,Z1023⟩,⟨(R Z2237 u99 99),(R Z6866 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u7 Z336 7),(R Z4971 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1224,Z5777,Z1224,Z1224⟩,⟨(R Z2423 u48 48),Z7268,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3458⟩,⟨⟨(R u76 Z583 76),(R Z5136 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1656 u94 94) u95 95),Z6172,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2709,(R Z7714 u99 99),Z2709,Z2709⟩,Z3754⟩,⟨⟨(R u7 Z723 7),Z5431,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1920 u102 102),Z6616,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2877 u127 127),(R Z4139 u84 84)⟩⟩,⟨⟨⟨Z160,Z4603,Z160,Z160⟩,⟨Z1076,Z5608,Z1076,Z1076⟩,⟨(R u76 Z2277 76),Z6942,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u63 (R u31 Z3230 31) 63)⟩,⟨⟨(R u1 Z392 1),Z5013,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5830,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u57 Z2509 57),(R Z7377 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3522⟩,⟨⟨Z606,Z5212,Z606,Z606⟩,⟨Z1726,(R Z6268 u99 99),Z1726,Z1726⟩,⟨(R Z2744 u61 61),(R (R Z7764 u28 28) u52 52),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3806⟩,⟨⟨(R u76 Z785 76),Z5469,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u7 Z1996 7),Z6715,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2926,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4376 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5512 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2115 121),(R Z6757 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨Z287,(R Z4904 u84 84),Z287,Z287⟩,⟨(R u7 Z1141 7),Z5643,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2319 u61 61),Z7067,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3359⟩,⟨⟨(R u76 Z470 76),(R Z5061 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1439 76),(R Z6004 u99 99),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u82 Z2602 82),(R Z7589 u28 28),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3642⟩,⟨⟨Z660,Z5245,Z660,Z660⟩,⟨Z1790,(R Z6412 u28 28),Z1790,Z1790⟩,(R u126 Z2803 126),Z3873⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4431,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,(R Z5543 u93 93),Z954,Z954⟩,⟨(R Z2183 u122 122),(R Z6832 u99 99),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z324 71),Z4933,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1195,Z5698,Z1195,Z1195⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z7172 u52 52),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3424⟩,⟨⟨(R u76 Z529 76),(R (R Z5113 u84 84) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z6092,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2663 u99 99),(R Z7636 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3710⟩,⟨⟨(R Z702 u94 94),Z5308,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1868 u99 99),(R Z6496 u28 28),(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u63 Z2842 63),Z4072⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4495,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1044,(R Z5579 u93 93),Z1044,Z1044⟩,⟨Z2242,(R Z6879 u52 52),Z2242,Z2242⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z342 7),(R Z4977 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1231 u84 84),Z5792,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z7292 u52 52),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3472⟩,⟨⟨(R u76 Z588 76),(R Z5155 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1666 1),Z6192,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2717 u84 84),Z7719,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3775⟩,⟨⟨(R u71 Z740 71),Z5437,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u38 Z1942 38),(R Z6644 u99 99),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R (R Z2900 u52 52) u64 64),(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4627,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1100,Z5613,Z1100,Z1100⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z6964 u99 99),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨(R u65 Z415 65),Z5018,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z5857,Z1375,Z1375⟩,⟨(R u121 Z2538 121),(R Z7416 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3531⟩,⟨⟨Z621,Z5219,Z621,Z621⟩,⟨Z1746,(R Z6288 u52 52),Z1746,Z1746⟩,⟨Z2766,(R Z7800 u99 99),Z2766,Z2766⟩,Z3827⟩,⟨⟨(R u76 Z795 76),Z5475,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6725,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u57 Z2939 57),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4392 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z5517 u93 93),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u121 Z2123 121),(R Z6762 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z297 u102 102),(R Z4909 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1148 7),Z5650,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2330,Z7120,Z2330,Z2330⟩,Z3376⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5070 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u31 Z1459 31),(R Z6024 u52 52),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2629,(R Z7594 u28 28),Z2629,Z2629⟩,Z3649⟩,⟨⟨Z667,Z5273,Z667,Z667⟩,⟨Z1822,Z6436,Z1822,Z1822⟩,(R u126 Z2816 126),Z3877⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4440,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5554 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2189,(R Z6845 u28 28),Z2189,Z2189⟩,Z3071⟩,⟨⟨(R u71 Z328 71),Z4953,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1200,Z5757,Z1200,Z1200⟩,⟨(R u126 Z2380 126),(R Z7200 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3430⟩,⟨⟨(R u76 Z575 76),(R Z5119 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1606,Z6108,Z1606,Z1606⟩,⟨Z2694,(R Z7687 u52 52),Z2694,Z2694⟩,Z3727⟩,⟨⟨(R u7 Z707 7),(R Z5421 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u38 Z1876 38),Z6524,(R u38 Z1876 38),(R u38 Z1876 38)⟩,Z2858,Z4086⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4567,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,Z5588,Z1053,Z1053⟩,⟨Z2256,Z6901,Z2256,Z2256⟩,(R u126 Z3195 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4983,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5811,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u112 Z2490 112),(R Z7305 u52 52),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3503⟩,⟨⟨(R u76 Z592 76),(R Z5170 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1694 65),(R Z6228 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2723,(R Z7744 u28 28),Z2723,Z2723⟩,Z3782⟩,⟨⟨(R Z754 u95 95),Z5441,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R u38 Z1947 38) u40 40),Z6664,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,(R u104 Z2912 104),Z4203⟩⟩,⟨⟨⟨Z194,Z4635,Z194,Z194⟩,⟨Z1105,Z5620,Z1105,Z1105⟩,⟨(R u112 Z2285 112),(R Z6990 u52 52),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R u65 Z424 65),Z5025,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1390 u95 95),Z5930,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u121 Z2547 121),(R (R Z7446 u28 28) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3550⟩,⟨⟨Z632,(R Z5229 u93 93),Z632,Z632⟩,⟨Z1758,Z6308,Z1758,Z1758⟩,⟨Z2772,(R Z7813 u52 52),Z2772,Z2772⟩,Z3833⟩,⟨⟨(R u112 Z800 112),Z5483,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6733,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,(R u57 Z2947 57),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4405 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z5523 u93 93),Z917,Z917⟩,⟨Z2131,(R Z6783 u28 28),Z2131,Z2131⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z306 7),(R Z4923 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z5670,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2342,Z7148,Z2342,Z2342⟩,Z3385⟩,⟨⟨(R u90 Z485 90),(R Z5094 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1509 62),Z6040,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2635 u52 52),Z7609,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3663⟩,⟨⟨Z679,Z5288,Z679,Z679⟩,⟨(R u104 Z1855 104),Z6452,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2828,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4451,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5562 u93 93),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2207,Z6860,Z2207,Z2207⟩,Z3117⟩,⟨⟨(R u71 Z332 71),Z4960,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1207,Z5763,Z1207,Z1207⟩,⟨(R u126 Z2393 126),(R Z7246 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3446⟩,⟨⟨(R u76 Z579 76),(R Z5125 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1650,Z6128,Z1650,Z1650⟩,⟨Z2700,(R (R Z7695 u28 28) u52 52),Z2700,Z2700⟩,Z3737⟩,⟨⟨(R u7 Z716 7),(R Z5426 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1888,(R Z6560 u28 28),Z1888,Z1888⟩,(R Z2873 u127 127),Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4579,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,Z5593,Z1072,Z1072⟩,⟨Z2271,(R Z6925 u99 99),Z2271,Z2271⟩,(R u126 Z3202 126)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4988,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1277 121),Z5825,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z7346 u99 99),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3515⟩,⟨⟨(R u76 Z596 76),(R Z5188 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1706 u99 99),Z6248,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2738,(R (R Z7751 u28 28) u99 99),Z2738,Z2738⟩,Z3789⟩,⟨⟨(R Z779 u12 12),Z5452,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1990 7),Z6700,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u104 Z2920 104),(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4679,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z5626,Z1118,Z1118⟩,⟨Z2295,(R Z7014 u52 52),Z2295,Z2295⟩,Z3324⟩,⟨⟨Z436,Z5032,Z436,Z436⟩,⟨(R u90 Z1421 90),Z5960,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2560,(R Z7471 u99 99),Z2560,Z2560⟩,Z3596⟩,⟨⟨(R Z649 u93 93),Z5235,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1762,Z6328,Z1762,Z1762⟩,⟨(R u62 Z2781 62),(R Z7822 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3859⟩,⟨⟨(R u1 Z825 1),Z5494,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z6741 u99 99),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,(R u121 Z2956 121),Z4359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4370 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5504,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u57 Z2089 57),Z6748,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2961 121)⟩,⟨⟨Z247,Z4703,Z247,Z247⟩,⟨(R u7 Z1135 7),Z5639,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2313,Z7045,Z2313,Z2313⟩,Z3353⟩,⟨⟨(R Z462 u12 12),Z5052,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5984,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u82 Z2596 82),(R Z7568 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3615⟩,⟨⟨Z654,Z5242,Z654,Z654⟩,⟨Z1787,Z6404,Z1787,Z1787⟩,⟨(R u62 Z2790 62),(R Z7842 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4416 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,(R Z5529 u93 93),Z941,Z941⟩,⟨Z2161,(R Z6816 u52 52),Z2161,Z2161⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z320 71),Z4929,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z5685,Z1182,Z1182⟩,⟨(R u62 Z2354 62),(R (R Z7156 u52 52) u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3413⟩,⟨⟨Z519,(R (R Z5109 u84 84) u93 93),Z519,Z519⟩,⟨(R u31 Z1554 31),Z6060,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2660 u99 99),Z7619,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3677⟩,⟨⟨Z693,Z5303,Z693,Z693⟩,⟨(R u104 Z1861 104),Z6484,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u63 Z2836 63),(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4462,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,(R Z5575 u93 93),Z1025,Z1025⟩,⟨(R Z2239 u99 99),(R (R Z6867 u52 52) u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u7 Z337 7),(R Z4973 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1228,Z5781,Z1228,Z1228⟩,⟨(R u112 Z2428 112),(R Z7270 u52 52),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3469⟩,⟨⟨(R u76 Z584 76),(R Z5148 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1658 u94 94),Z6176,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2714 u84 84),(R Z7715 u99 99),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3756⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5433,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1921 u102 102),Z6620,(R Z1921 u102 102),(R Z1921 u102 102)⟩,Z2878,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4607,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1079,Z5609,Z1079,Z1079⟩,⟨(R u76 Z2278 76),(R Z6944 u52 52),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u1 Z398 1),Z5015,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z5832,Z1341,Z1341⟩,⟨(R u57 Z2512 57),(R Z7393 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3524⟩,⟨⟨Z609,Z5214,Z609,Z609⟩,⟨(R u38 Z1729 38),Z6272,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2745 u61 61),(R (R Z7766 u28 28) u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3808⟩,⟨⟨Z787,Z5470,Z787,Z787⟩,⟨(R u7 Z1997 7),Z6716,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2935 57),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4383 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z5513 u93 93),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u121 Z2117 121),Z6758,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z294,(R Z4906 u84 84),Z294,Z294⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5645,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R Z2320 u61 61),Z7078,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3372⟩,⟨⟨(R u90 Z472 90),(R Z5063 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u31 Z1449 31),Z6008,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u82 Z2605 82),(R (R Z7590 u28 28) u99 99),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3644⟩,⟨⟨Z661,Z5254,Z661,Z661⟩,⟨Z1791,Z6420,Z1791,Z1791⟩,(R u126 Z2807 126),Z3874⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4434,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R Z5547 u93 93),Z958,Z958⟩,⟨(R Z2185 u122 122),(R Z6840 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z325 71),Z4934,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,Z5700,Z1196,Z1196⟩,⟨(R u62 Z2367 62),Z7173,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3425⟩,⟨⟨Z545,(R Z5115 u84 84),Z545,Z545⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z6096 u52 52),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R Z2664 u99 99),(R (R Z7650 u28 28) u52 52),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3713⟩,⟨⟨(R Z703 u94 94),Z5310,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1871,(R Z6508 u99 99),Z1871,Z1871⟩,Z2852,Z4076⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4554,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R Z5581 u93 93),Z1046,Z1046⟩,⟨Z2244,(R Z6881 u52 52),Z2244,Z2244⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z361 71),Z4979,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1233 u84 84),Z5794,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u112 Z2487 112),(R Z7297 u28 28),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3498⟩,⟨⟨(R u76 Z589 76),(R Z5157 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u1 Z1672 1),(R Z6208 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2718 u84 84),(R Z7728 u52 52),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3776⟩,⟨⟨(R u71 Z742 71),Z5438,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1943 38),(R (R Z6648 u52 52) u99 99),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R (R (R Z2904 u40 40) u52 52) u64 64),(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4628,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1101 u18 18),Z5614,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2282,Z6976,Z2282,Z2282⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z418 65),Z5019,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,Z5874,Z1377,Z1377⟩,⟨(R u121 Z2541 121),Z7436,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3534⟩,⟨⟨Z623,(R Z5222 u93 93),Z623,Z623⟩,⟨Z1752,Z6292,Z1752,Z1752⟩,⟨Z2767,(R (R Z7801 u52 52) u99 99),Z2767,Z2767⟩,Z3828⟩,⟨⟨(R u76 Z796 76),Z5477,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u71 Z2018 71),Z6727,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2940 57),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4399 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z5518 u93 93),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u121 Z2125 121),Z6764,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z303 7),(R Z4911 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5666,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2334,(R Z7121 u99 99),Z2334,Z2334⟩,Z3378⟩,⟨⟨(R u76 Z481 76),(R Z5071 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u31 Z1461 31),Z6028,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2632,(R (R Z7595 u28 28) u52 52),Z2632,Z2632⟩,Z3651⟩,⟨⟨Z669,Z5274,Z669,Z669⟩,⟨Z1827,Z6440,Z1827,Z1827⟩,Z2825,Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4446,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z5557 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2194,(R (R Z6846 u28 28) u52 52),Z2194,Z2194⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u71 Z329 71),Z4956,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,Z5758,Z1203,Z1203⟩,⟨(R u126 Z2384 126),(R Z7217 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3441⟩,⟨⟨(R u76 Z576 76),(R Z5121 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u31 Z1614 31),Z6112,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2695,(R Z7689 u28 28),Z2695,Z2695⟩,Z3729⟩,⟨⟨(R u7 Z710 7),(R Z5422 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u38 Z1877 38),(R Z6528 u52 52),(R u38 Z1877 38),(R u38 Z1877 38)⟩,Z2863,Z4088⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4568,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,Z5589,Z1056,Z1056⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6907 u28 28),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z366 71),Z4985,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5812,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7306,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3505⟩,⟨⟨(R u76 Z593 76),(R Z5180 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1695 65),Z6232,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2729,(R (R Z7746 u28 28) u52 52),Z2729,Z2729⟩,Z3783⟩,⟨⟨Z758,Z5444,Z758,Z758⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z6668 u52 52),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,(R u104 Z2914 104),Z4204⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4639,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1108 82),Z5621,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u112 (R u76 Z2286 76) 112),(R (R Z6994 u28 28) u99 99),(R u112 (R u76 Z2286 76) 112),(R u112 (R u76 Z2286 76) 112)⟩,Z3318⟩,⟨⟨(R u65 Z427 65),Z5026,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,Z5942,Z1391,Z1391⟩,⟨(R u121 Z2548 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3589⟩,⟨⟨Z638,(R Z5231 u93 93),Z638,Z638⟩,⟨(R Z1759 u102 102),(R Z6312 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 Z2774 62),(R Z7815 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3835⟩,⟨⟨(R u112 (R u76 Z803 76) 112),Z5484,(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨(R u104 Z2062 104),Z6735,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R (R u57 Z2948 57) u61 61),Z4351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4407 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,(R Z5524 u93 93),Z919,Z919⟩,⟨Z2136,(R Z6786 u99 99),Z2136,Z2136⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z315 7),Z4924,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),Z5674,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2344,Z7149,Z2344,Z2344⟩,Z3386⟩,⟨⟨(R u90 Z486 90),(R Z5096 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1510 62),Z6044,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2637 u52 52),(R Z7612 u99 99),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3671⟩,⟨⟨Z680,Z5289,Z680,Z680⟩,⟨(R u104 Z1856 104),(R Z6456 u28 28),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2829,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4455,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5564 u93 93),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2213,(R Z6861 u52 52),Z2213,Z2213⟩,(R Z3118 u122 122)⟩,⟨⟨(R u71 Z333 71),Z4962,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,Z5766,Z1210,Z1210⟩,⟨Z2401,(R Z7249 u28 28),Z2401,Z2401⟩,Z3447⟩,⟨⟨(R u76 Z580 76),(R Z5128 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1653 u94 94) u95 95),Z6148,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2703,(R Z7705 u99 99),Z2703,Z2703⟩,Z3738⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5427 u93 93),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1897,(R (R Z6564 u28 28) u52 52),Z1897,Z1897⟩,Z2874,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4582,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u93 93),Z5594,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u76 Z2272 76),Z6928,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4989,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5826,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u112 (R u104 Z2500 104) 112),(R (R Z7360 u28 28) u52 52),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,Z3517⟩,⟨⟨(R u76 Z597 76),(R Z5190 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1712,Z6252,Z1712,Z1712⟩,⟨(R Z2740 u61 61),(R (R (R Z7752 u28 28) u52 52) u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3801⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5464,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u7 Z1992 7),(R Z6704 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u104 Z2921 104),(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4680,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1121 82),Z5627,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2297,(R Z7016 u99 99),Z2297,Z2297⟩,Z3326⟩,⟨⟨Z440,Z5033,Z440,Z440⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5964,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2581 u52 52),(R (R Z7472 u52 52) u99 99),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3609⟩,⟨⟨(R Z650 u93 93),Z5237,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1763 u102 102),Z6336,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2783 62),(R Z7827 u99 99),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3860⟩,⟨⟨(R u1 Z827 1),Z5495,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6744,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R u121 Z2957 121),Z4360⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27195 ok27195)
