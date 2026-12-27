import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s31091 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810742494416699403) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 8855274923874838855732) (lf 15235080355) (lf 15235080355)) (node (lf 15503777987) (lf 134700241125398) (lf 15503777987) (lf 15503777987)) (node (lf 62129454063665) (lf 118758262505508) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 614411) (lf 1026932871938015243) (lf 614411) (lf 614411)) (node (lf 102266259734699) (lf 8486529194683838267446) (lf 102266259734699) (lf 102266259734699)) (node (lf 1071971074416656582) (lf 1103486373450989606) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3129406)) (node (node (lf 46730922074131) (lf 810731502924365848) (lf 46730922074131) (lf 46730922074131)) (node (lf 3557072917) (lf 8412697198885266473044) (lf 3557072917) (lf 3557072917)) (node (lf 1794139) (lf 1130517868430622782) (lf 1794139) (lf 1794139)) (lf 3506477)) (node (node (lf 14698143899) (lf 8855256905078282829868) (lf 14698143899) (lf 14698143899)) (node (lf 4228341815) (lf 134702523547656) (lf 4228341815) (lf 4228341815)) (node (lf 9003074083391570215076) (lf 972867688861040652) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309929))) (node (node (node (lf 1597575) (lf 1116987273641295883) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 9150539922645040398388) (lf 11611185285) (lf 11611185285)) (node (lf 118761216065672) (lf 1130496975293464602) (lf 118761216065672) (lf 118761216065672)) (node (lf 2023669) (lf 1507376) (lf 2023669) (lf 2023669))) (node (node (lf 647185) (lf 1008926169741606923) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 9150503897146556252218) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079633) (lf 138000118186026) (lf 16175079633) (lf 16175079633)) (lf 3449251)) (node (node (lf 12147925125) (lf 7822338305145354944536) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091751) (lf 9150621005030519259220) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843421) (lf 134704671539270) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 87971266199692) (lf 918828889097732140) (lf 87971266199692) (lf 87971266199692)) (node (lf 17181425848) (lf 1130488178260787212) (lf 17181425848) (lf 17181425848)) (node (lf 1071983720075411622) (lf 828750302298767380) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391859))) (node (node (node (lf 9463472261) (lf 1035926877187244043) (lf 9463472261) (lf 9463472261)) (node (lf 11745419427) (lf 1035926877456089140) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921925) (lf 1130507970812559392) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 1071965575314260038) (lf 2040053) (lf 2040053))) (node (node (lf 927837191354318982) (lf 1117015860944044043) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 8486529196882861523002) (lf 11745452199) (lf 11745452199)) (node (lf 981901281160872082) (lf 16845832240) (lf 981901281160872082) (lf 981901281160872082)) (lf 3244303)) (node (node (lf 18143619768341) (lf 8412724187497681911832) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515703) (lf 1080983764853407834) (lf 1515703) (lf 1515703)) (node (lf 1153045214430625952) (lf 16846028880) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3375445)) (node (node (lf 12819095707) (lf 8412724198492798189612) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 1130514566540247052) (lf 14161600707) (lf 14161600707)) (node (lf 1630361895557480490) (lf 91269531746326) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408255))) (node (node (node (lf 1122439) (lf 1035927976698888203) (lf 1122439) (lf 1122439)) (node (lf 101166211170440) (lf 8855355989767643299894) (lf 101166211170440) (lf 101166211170440)) (node (lf 8707854109071898132620) (lf 134702523777060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1121531563521802424) (lf 13556842570) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1204243) (lf 7822194189957278826520) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 981896876067078220) (lf 3959857203) (lf 3959857203)) (node (lf 5570617367) (lf 134703463465030) (lf 5570617367) (lf 5570617367)) (lf 3293467)) (node (node (lf 119309428072601) (lf 7527082324569524437036) (lf 119309428072601) (lf 119309428072601)) (node (lf 4228341811) (lf 1080990361923174502) (lf 4228341811) (lf 4228341811)) (node (lf 15504007363) (lf 828744803935240200) (lf 15504007363) (lf 15504007363)) (lf 3375457)) (node (node (lf 1843361) (lf 7527091336166825705524) (lf 1843361) (lf 1843361)) (node (lf 125907840311491) (lf 1103486372243030036) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960527) (lf 14496743446) (lf 7449960527) (lf 7449960527)) (lf 837753097467133963)))) (node (node (node (node (lf 286731) (lf 954857688062918700) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 8265060178308352278580) (lf 1351717) (lf 1351717)) (node (lf 14564253893) (lf 1130512368188047382) (lf 14564253893) (lf 14564253893)) (node (lf 1657386792259289136) (lf 1071957877524906022) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 81000834017446539126980612) (lf 1080976068271767563) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1035927976967716918) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395921) (lf 1130512369261789222) (lf 53331750395921) (lf 53331750395921)) (lf 2105593)) (node (node (lf 10182836929063844724740) (lf 8043600154838469885976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296319140) (lf 9150566961834990714964) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 190221619118106) (lf 1103490773510832196) (lf 190221619118106) (lf 190221619118106)) (lf 3244337)) (node (node (lf 102815008776339) (lf 8043618180232095678508) (lf 102815008776339) (lf 102815008776339)) (node (lf 11732412989545260630046) (lf 1103490769484300296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029942616103) (lf 118756651433996) (lf 61029942616103) (lf 61029942616103)) (lf 3441003))) (node (node (node (lf 873787397950718084) (lf 918833285130780679) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281669) (lf 981883681927544884) (lf 15369281669) (lf 15369281669)) (node (lf 58829979639883) (lf 1130512368456482842) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007219) (lf 111057654333488) (lf 2007219) (lf 2007219))) (node (node (lf 647215) (lf 1080983764853276683) (lf 647215) (lf 647215)) (node (lf 129753983254668) (lf 8855392020763685584954) (lf 129753983254668) (lf 129753983254668)) (node (lf 8855446076609906966672) (lf 1130512369530224682) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3383707)) (node (node (lf 7822230218758660702340) (lf 918817893981454360) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 8412724223781565628506) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 138001997692998) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 120957017686156) (lf 8265096202707324796972) (lf 120957017686156) (lf 120957017686156)) (node (lf 1597507) (lf 1103473177566429196) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 12349243412) (lf 62129454243941) (lf 62129454243941)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 1080962874132037639) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 1116991671688314932) (lf 15503581351) (lf 15503581351)) (node (lf 1495239061920104460) (lf 1103496268653133856) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712130791) (lf 1769656) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 126450951569419) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 1035930175990972474) (lf 16040452263) (lf 16040452263)) (node (lf 186922681647124) (lf 134703730999344) (lf 186922681647124) (lf 186922681647124)) (lf 3195157)) (node (node (lf 1261025489527685140) (lf 9150593950447406153752) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16711622839) (lf 9150612004428334268512) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 2007256) (lf 6913040483) (lf 6913040483)) (lf 3490133)) (node (node (lf 53328528793625) (lf 9150593961442522431532) (lf 53328528793625) (lf 53328528793625)) (node (lf 8338874188302428700867) (lf 134699570495500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 882806692101259286) (lf 16175177901) (lf 16175177901)) (lf 98965106622475))) (node (node (node (lf 1122313) (lf 981886982408585274) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 8412670160794827784246) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 1103490771363348516) (lf 5436465227) (lf 5436465227)) (node (lf 2105595) (lf 130855843250256) (lf 2105595) (lf 2105595))) (node (node (lf 3422740499) (lf 8486276976612030644248) (lf 3422740499) (lf 3422740499)) (node (lf 12282405043) (lf 9150593979034708475980) (lf 12282405043) (lf 12282405043)) (node (lf 22951804950) (lf 134704134553680) (lf 22951804950) (lf 22951804950)) (lf 3195173)) (node (node (lf 7969822186296669536392) (lf 8412526040109193527340) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638576050203) (lf 1130480481410842632) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139264549) (lf 82472499068936) (lf 57731139264549) (lf 57731139264549)) (lf 3514795)) (node (node (lf 2617548835) (lf 8412535051706494795828) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 1130514567077117972) (lf 13758931077) (lf 13758931077)) (node (lf 132507192058063) (lf 909828290133966874) (lf 132507192058063) (lf 132507192058063)) (lf 981868290710913048)))) (node (node (node (node (lf 548899) (lf 1008900883591462956) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 8855355988668131672116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564253833) (lf 16442900502) (lf 14564253833) (lf 14564253833)) (node (lf 132507124990160) (lf 93465468076074) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 11610988677) (lf 1008922871206674443) (lf 11610988677) (lf 11610988677)) (node (lf 24741897609229) (lf 1116992771199942710) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 138003206160422) (lf 14027448525) (lf 14027448525)) (lf 3162371)) (node (node (lf 12147925139) (lf 7527109335172172431384) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 8855446078252865290324) (lf 1499191) (lf 1499191)) (node (lf 1126020867820175514) (lf 138003206406212) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3391797)) (node (node (lf 10805797005) (lf 837764095804915756) (lf 10805797005) (lf 10805797005)) (node (lf 12819292335) (lf 1130517864806744072) (lf 12819292335) (lf 12819292335)) (node (lf 61029808136231) (lf 12349177868) (lf 61029808136231) (lf 61029808136231)) (lf 3244399))) (node (node (node (lf 2483101701) (lf 954862082686615563) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 8486511179185817124916) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416455883) (lf 16845586458) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 130856380121136) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 1026943867054456843) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 981886980462428218) (lf 4228259887) (lf 4228259887)) (node (lf 745555) (lf 134704671309866) (lf 745555) (lf 745555)) (lf 3293449)) (node (node (lf 84022336846697872777953286) (lf 8265096191712208519192) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 9150593986731289870426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556703776) (lf 1130517869235929162) (lf 193520556703776) (lf 193520556703776)) (lf 3195211)) (node (node (lf 4228128799) (lf 8855392013067104190508) (lf 4228128799) (lf 4228128799)) (node (lf 6644342851) (lf 134699570036748) (lf 6644342851) (lf 6644342851)) (node (lf 13282196226605860044900) (lf 828750302432985110) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473785))) (node (node (node (lf 13221666949) (lf 918834388602028086) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 8412553067204515938358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 134700912672800) (lf 114912724082829) (lf 114912724082829)) (node (lf 2039929) (lf 15973417070) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 136347495776263) (lf 3288604689) (lf 3288604689)) (node (lf 1369121227842879504) (lf 1116994970223198266) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311307530389) (lf 16443441200) (lf 119311307530389) (lf 119311307530389)) (lf 3227927)) (node (node (lf 88520954929301) (lf 9150611964845915668504) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622745) (lf 1080987063388291168) (lf 12416622745) (lf 12416622745)) (node (lf 7181492323) (lf 2007144) (lf 7181492323) (lf 7181492323)) (lf 3490135)) (node (node (lf 10805829785) (lf 9150611975841031946284) (lf 10805829785) (lf 10805829785)) (node (lf 55531042021381) (lf 1103469879568367636) (lf 55531042021381) (lf 55531042021381)) (node (lf 1080994217999302828) (lf 101165136936982) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 774702701744422919))) (node (node (node (lf 1188963496369373188) (lf 1026922976333217803) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90068884478223274941366282) (lf 8412697182392592056374) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 16845668388) (lf 7449731147) (lf 7449731147)) (node (lf 2105581) (lf 15972810856) (lf 2105581) (lf 2105581))) (node (node (lf 14161191059) (lf 6715425574329711493144) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 9150611993433217990732) (lf 12550856883) (lf 12550856883)) (node (lf 16711885013) (lf 2056376) (lf 16711885013) (lf 16711885013)) (lf 3227943)) (node (node (lf 50029859659795) (lf 9150395803058917769260) (lf 50029859659795) (lf 50029859659795)) (node (lf 1126004372998078634) (lf 1130491476527284232) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13134550210374361710628) (lf 87970057289736) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3457381)) (node (node (lf 3422871587) (lf 9150404814656219037748) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 16845537300) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080995317645164718) (lf 101165808025632) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1026904284635267083)))) (node (node (node (node (lf 1335429) (lf 94565113888775) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 8412670159695316156468) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335753) (lf 1130534358420930582) (lf 14564335753) (lf 14564335753)) (node (lf 811091) (lf 14496907306) (lf 811091) (lf 811091))) (node (node (lf 918828891648401540) (lf 1080980466318344203) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3020201997) (lf 8265060181606887161914) (lf 3020201997) (lf 3020201997)) (node (lf 15101206733) (lf 137999850209318) (lf 15101206733) (lf 15101206733)) (lf 3252619)) (node (node (lf 12147957909) (lf 8486340027006813945880) (lf 12147957909) (lf 12147957909)) (node (lf 34638307581975) (lf 8855464092651374805076) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 138001863475268) (lf 14832853197) (lf 14832853197)) (lf 3408183)) (node (node (lf 14832328845) (lf 8043699245025388494892) (lf 14832328845) (lf 14832328845)) (node (lf 17248542905) (lf 134699302060040) (lf 17248542905) (lf 17248542905)) (node (lf 135805726941351) (lf 828744804740546580) (lf 135805726941351) (lf 135805726941351)) (lf 3441009))) (node (node (node (lf 4630618117) (lf 1008905279020367883) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 8486529193584326639668) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119860593524939) (lf 1130494776672829472) (lf 119860593524939) (lf 119860593524939)) (node (lf 1859795) (lf 13154844740) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 123152416636939) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 8486511182484352008250) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 138000118644778) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 819738705199775878) (lf 8412697165899917639704) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639157) (lf 9150612001129799385178) (lf 12416639157) (lf 12416639157)) (node (lf 123709622460577) (lf 138002266128458) (lf 123709622460577) (lf 123709622460577)) (lf 3457357)) (node (node (lf 10805829787) (lf 8486484153190006341676) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 1103486371706159116) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 828752501456273430) (lf 61030076604459) (lf 61030076604459)) (lf 3219847))) (node (node (node (lf 73735) (lf 1008906381149601846) (lf 73735) (lf 73735)) (node (lf 12416491657) (lf 8043699250522946633782) (lf 12416491657) (lf 12416491657)) (node (lf 130306155323533) (lf 1103475378200330276) (lf 130306155323533) (lf 130306155323533)) (node (lf 25233924200) (lf 14497136710) (lf 25233924200) (lf 25233924200))) (node (node (lf 10805715085) (lf 1117024657037197323) (lf 10805715085) (lf 10805715085)) (node (lf 1369155862660497424) (lf 954875278302806092) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002018649834406036) (lf 16442523696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3490073)) (node (node (lf 101715094446217) (lf 1116976278525526040) (lf 101715094446217) (lf 101715094446217)) (node (lf 2039993) (lf 9150621013826612281444) (lf 2039993) (lf 2039993)) (node (lf 7181459491) (lf 7231754255613330292744) (lf 7181459491) (lf 7181459491)) (lf 3440987)) (node (node (lf 1319065) (lf 1080958476085968940) (lf 1319065) (lf 1319065)) (node (lf 13758931139) (lf 134700106907668) (lf 13758931139) (lf 13758931139)) (node (lf 7584211047) (lf 891795196571336726) (lf 7584211047) (lf 7584211047)) (lf 810731499300257803))) (node (node (node (lf 1253513) (lf 1116994970222804999) (lf 1253513) (lf 1253513)) (node (lf 102815948431523) (lf 8412724203990356328502) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 1130496976098770982) (lf 16040730831) (lf 16040730831)) (lf 1941725)) (node (node (lf 12013756563) (lf 8043591147639215128600) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 1080976068272013388) (lf 12550824083) (lf 12550824083)) (node (lf 15101272217) (lf 1130511271360757822) (lf 15101272217) (lf 15101272217)) (lf 3195179)) (node (node (lf 10404368998033136959498) (lf 8043600165833586163756) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 483381) (lf 1130494775062216712) (lf 483381) (lf 483381)) (node (lf 130307497435301) (lf 101164197412872) (lf 130307497435301) (lf 130307497435301)) (lf 3424615)) (node (node (lf 12013838499) (lf 8264979113515059462196) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 1103472078725873686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974385) (lf 765702103586127908) (lf 1974385) (lf 1974385)) (lf 1080947482513244184))))) (node (node (node (node (node (lf 286725) (lf 837764092583575559) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 9150422829054728552500) (lf 12013887651) (lf 12013887651)) (node (lf 15503843527) (lf 137998776008726) (lf 15503843527) (lf 15503843527)) (node (lf 1657386792662138960) (lf 118759605190694) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1155085) (lf 1035940071326973963) (lf 1155085) (lf 1155085)) (node (lf 102266125508770) (lf 1026920777712959542) (lf 102266125508770) (lf 102266125508770)) (node (lf 1712209) (lf 1130507971215212582) (lf 1712209) (lf 1712209)) (lf 25636487230)) (node (node (lf 46732801122323) (lf 8855247886883911794712) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387137825643986964) (lf 8486484175180238897236) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 50033349713947) (lf 16443228222) (lf 50033349713947) (lf 50033349713947)) (lf 3522861)) (node (node (lf 12550627475) (lf 9150404810258172526636) (lf 12550627475) (lf 12550627475)) (node (lf 4228341791) (lf 138001058430984) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820014244) (lf 738667311682322444) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342697))) (node (node (node (lf 1335443) (lf 819754091852234759) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 8265123228703135580212) (lf 15369347237) (lf 15369347237)) (node (lf 118761216049288) (lf 137999044444186) (lf 118761216049288) (lf 118761216049288)) (node (lf 2056437) (lf 12348882992) (lf 2056437) (lf 2056437))) (node (node (lf 253963) (lf 1026940568519524363) (lf 253963) (lf 253963)) (node (lf 95119165653132) (lf 8265096210403906191418) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101206673) (lf 138001058709546) (lf 15101206673) (lf 15101206673)) (lf 3482023)) (node (node (lf 14295408773) (lf 8043699234030272217112) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 1080980466318524500) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832804045) (lf 16443293766) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 120957017735316) (lf 8855355984270085161004) (lf 120957017735316) (lf 120957017735316)) (node (lf 140750240546976) (lf 1130491476795719692) (lf 140750240546976) (lf 140750240546976)) (node (lf 1108012517094375590) (lf 972865490374623252) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424627))) (node (node (node (lf 10000343173) (lf 98963160465415) (lf 10000343173) (lf 10000343173)) (node (lf 12282290339) (lf 8855473082258443518004) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 1103489671583268896) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 13557497930) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 1035953265466703883) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 1026922976736215098) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 138001460478000) (lf 1744981) (lf 1744981)) (lf 3260687)) (node (node (lf 13745439023113) (lf 8486511163792654336024) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 1117012562409242714) (lf 12416639129) (lf 12416639129)) (node (lf 1153045214162190496) (lf 134704133898320) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3391829)) (node (node (lf 12819095703) (lf 8486511174787770613804) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1103496267310956556) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164155175485482) (lf 93468555034646) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3441023))) (node (node (node (lf 1237127) (lf 1080963975187660854) (lf 1237127) (lf 1237127)) (node (lf 12349390984) (lf 9150503894947532996662) (lf 12349390984) (lf 12349390984)) (node (lf 8707854107422429315212) (lf 138001058660388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153058410180837560) (lf 130855440597066) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1543675923) (lf 8043555118842196099096) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 9150566957436944203852) (lf 3959873587) (lf 3959873587)) (node (lf 22951903302) (lf 138001998348358) (lf 22951903302) (lf 22951903302)) (lf 3178785)) (node (node (lf 119309428007049) (lf 7822230229749414133804) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228341803) (lf 1117019159479009382) (lf 4228341803) (lf 4228341803)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331)) (lf 3408225)) (node (node (lf 10805780625) (lf 7822239241346715402292) (lf 10805780625) (lf 10805780625)) (node (lf 125908377182403) (lf 1130507970007253012) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449960495) (lf 10067181590) (lf 7449960495) (lf 7449960495)) (lf 918817891967762443)))) (node (node (node (node (lf 548875) (lf 954857684640038923) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 8412634130898297126964) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277897) (lf 1130514567211335702) (lf 13356277897) (lf 13356277897)) (node (lf 141303419363537) (lf 108862791794726) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9887797121270128132100) (lf 1117004865827602443) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288703019) (lf 8855473083357955145782) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192721) (lf 1130514568285077542) (lf 62128917192721) (lf 62128917192721)) (lf 17248952545)) (node (node (lf 10182981044251920580612) (lf 8412535036313332006936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1098979476296319124) (lf 8412724220483030745172) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1558295504352788506) (lf 1130514570298343492) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 120409073868947) (lf 8264979109117012951084) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325111) (lf 1103492968507588616) (lf 12819325111) (lf 12819325111)) (node (lf 57731273252903) (lf 76972793659404) (lf 57731273252903) (lf 57731273252903)) (lf 3457387))) (node (node (node (lf 1089541) (lf 918833289090400308) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 8855419039062914973748) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 1130514567479771162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 118761215098928) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 1117012563415990362) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 9150539925943575281722) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130514568553513002) (lf 1728595) (lf 1728595)) (lf 3178761)) (node (node (lf 1237015) (lf 8855355973274968883224) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 8486511200076538052698) (lf 135802505322663) (lf 135802505322663)) (node (lf 23623114832) (lf 1103512763877933126) (lf 23623114832) (lf 23623114832)) (lf 3227975)) (node (node (lf 1302559) (lf 8412670155297269645356) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1130494775330652172) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 111060607123476) (lf 66527500755045) (lf 66527500755045)) (lf 3408249))) (node (node (node (lf 11074117765) (lf 1080962874132037643) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 9150666023434607001652) (lf 15503646887) (lf 15503646887)) (node (lf 1495237412451287052) (lf 1130517866417356832) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130743) (lf 14497022056) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731785) (lf 1080990361923141643) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 8855473085556978401338) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 138002265882672) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227925)) (node (node (lf 1261021641035644936) (lf 8486529178191163850776) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1515701) (lf 1035951066711900256) (lf 1515701) (lf 1515701)) (node (lf 7181475939) (lf 2056408) (lf 7181475939) (lf 7181475939)) (lf 3359063)) (node (node (lf 53328528744465) (lf 8486529189186280128556) (lf 53328528744465) (lf 53328528744465)) (node (lf 1613893) (lf 137998105378828) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 936849887629803542) (lf 15906676941) (lf 15906676941)) (lf 123154362793995))) (node (node (node (lf 9739988966106397196292) (lf 981886979388424203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 8855392018564662329398) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 1130514568150859812) (lf 5436465223) (lf 5436465223)) (node (lf 2056429) (lf 1769576) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 774702705905336344) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 8486529206778466173004) (lf 12550840499) (lf 12550840499)) (node (lf 15101272277) (lf 138002669437008) (lf 15101272277) (lf 15101272277)) (lf 3227941)) (node (node (lf 7969822190145161576584) (lf 8486313016404165951532) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911276715) (lf 1103464381204840456) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731139018789) (lf 675614717875765256) (lf 57731139018789) (lf 57731139018789)) (lf 3375461)) (node (node (lf 2885984291) (lf 8486322028001467220020) (lf 2885984291) (lf 2885984291)) (node (lf 15369674949) (lf 1103496267847827476) (lf 15369674949) (lf 15369674949)) (node (lf 132507192058031) (lf 118759605092378) (lf 132507192058031) (lf 132507192058031)) (lf 981868287690473483)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900880973791243) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 9150503893848021368884) (lf 11611185315) (lf 11611185315)) (node (lf 14564335813) (lf 16845553686) (lf 14564335813) (lf 14564335813)) (node (lf 1153054011731837136) (lf 118759605223466) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13758472325) (lf 1026937269984591883) (lf 13758472325) (lf 13758472325)) (node (lf 3288703013) (lf 9150666024534118629430) (lf 3288703013) (lf 3288703013)) (node (lf 15101206735) (lf 16443031590) (lf 15101206735) (lf 15101206735)) (lf 3187075)) (node (node (lf 14295408787) (lf 7822257240352062128152) (lf 14295408787) (lf 14295408787)) (node (lf 34638307680295) (lf 9150593983432754987092) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224362949183415074970) (lf 16443277380) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506485)) (node (node (lf 14832378011) (lf 8855274919476792344620) (lf 14832378011) (lf 14832378011)) (node (lf 12819292319) (lf 134704671031304) (lf 12819292319) (lf 12819292319)) (node (lf 13208364209916567371846) (lf 101164465848332) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 981883683873701940) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1008905279691817012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410282221763) (lf 137999044902938) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 118760007991358) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 1035951068658057312) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 8855419042361449857082) (lf 7449485359) (lf 7449485359)) (node (lf 680003) (lf 138003206193194) (lf 680003) (lf 680003)) (lf 3326217)) (node (node (lf 100615985504407) (lf 8855392002071987912728) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 8486529214475047567450) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556703776) (lf 134704671572042) (lf 193520556703776) (lf 193520556703776)) (lf 3375437)) (node (node (lf 2080595991) (lf 9150539918246993887276) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 137998104920076) (lf 5033746499) (lf 5033746499)) (node (lf 1621357445551800420) (lf 972865490508840982) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3506553))) (node (node (node (lf 13221798021) (lf 954863185621057590) (lf 13221798021) (lf 13221798021)) (node (lf 12416508069) (lf 8855274924974350483510) (lf 12416508069) (lf 12416508069)) (node (lf 112713566560397) (lf 137999447556128) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924200) (lf 130854232637544) (lf 25233924200) (lf 25233924200))) (node (node (lf 5436088337) (lf 136348502524010) (lf 5436088337) (lf 5436088337)) (node (lf 1369155862660497452) (lf 9150666026733141884986) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 117112149942421) (lf 16846094384) (lf 117112149942421) (lf 117112149942421)) (lf 3277079)) (node (node (lf 101715094462613) (lf 1035911484293300248) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622837) (lf 1117015860944126048) (lf 16711622837) (lf 16711622837)) (node (lf 6913024067) (lf 2056296) (lf 6913024067) (lf 6913024067)) (lf 3539287)) (node (node (lf 1319071) (lf 1035922479409578028) (lf 1319071) (lf 1319071)) (node (lf 11953868503918561476612) (lf 1103472078591655956) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1957999) (lf 107762206408726) (lf 1957999) (lf 1957999)) (lf 774702701744422923))) (node (node (node (lf 1188963496839159814) (lf 1035930175722176523) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90068884532267570048622602) (lf 8486484158687564480566) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 134701181108260) (lf 7449731143) (lf 7449731143)) (lf 2105565)) (node (node (lf 10403111059) (lf 6862999526919656341528) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 1035940071595622476) (lf 12282388643) (lf 12282388643)) (node (lf 14564368537) (lf 16443179112) (lf 14564368537) (lf 14564368537)) (lf 3260711)) (node (node (lf 50031738740763) (lf 6863008545114027376684) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078618) (lf 1103472077786349576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1603336999258325028) (lf 91268592222216) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506533)) (node (node (lf 6644097059) (lf 7527109350565335220276) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289221) (lf 1130534358286712852) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957436039342) (lf 111061412429856) (lf 131957436039342) (lf 131957436039342)) (lf 1035911486239457304)))) (node (node (node (node (lf 1597573) (lf 94567060553772) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 8486457135990288580660) (lf 125905692565667) (lf 125905692565667)) (node (lf 118761216065732) (lf 1130491477735243802) (lf 118761216065732) (lf 118761216065732)) (node (lf 811059) (lf 118758665158698) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 1117009264881107028) (lf 139275) (lf 139275)) (node (lf 11068262641749675245580) (lf 8412634134196832010298) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16174948557) (lf 1103512761730449446) (lf 16174948557) (lf 16174948557)) (lf 3260675)) (node (node (lf 14295441557) (lf 837753100688637976) (lf 14295441557) (lf 14295441557)) (node (lf 1396149973036711974) (lf 9150611997831264501844) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1810651) (lf 1130514570432561222) (lf 1810651) (lf 1810651)) (lf 3424567)) (node (node (lf 10805747853) (lf 8265060173910305767468) (lf 10805747853) (lf 10805747853)) (node (lf 17248542881) (lf 137997836943368) (lf 17248542881) (lf 17248542881)) (node (lf 131407143297191) (lf 972859992816402452) (lf 131407143297191) (lf 131407143297191)) (lf 3457393))) (node (node (node (lf 2483200005) (lf 1026919680147488820) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1026919678201331764) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119860459299010) (lf 1130496975696117792) (lf 119860459299010) (lf 119860459299010)) (node (lf 1859763) (lf 107764488405060) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 1080987064931844192) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1008908578226700346) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 1103512761998884906) (lf 14295916691) (lf 14295916691)) (lf 3293453)) (node (node (lf 819742003801809030) (lf 981868288764755992) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416639157) (lf 1035947768177016922) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214430691536) (lf 1130534361910591562) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3490125)) (node (node (lf 10805829783) (lf 981879283881033772) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 1130507969470382092) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098570) (lf 738672809240461334) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3416479))) (node (node (node (lf 188423) (lf 1008906378532012043) (lf 188423) (lf 188423)) (node (lf 101166211170440) (lf 8265060179407863906358) (lf 101166211170440) (lf 101166211170440)) (node (lf 8707854109071898132676) (lf 1130496975964553252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153058410315284696) (lf 13288407110) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14026940557) (lf 6641602569237720039448) (lf 14026940557) (lf 14026940557)) (node (lf 1369155862660481040) (lf 8855392030659290234956) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9002984002601856041108) (lf 134706147213360) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3522841)) (node (node (lf 119309428007061) (lf 9150666008041444212760) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711622809) (lf 1080989262411546724) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 828743704423596040) (lf 15504023779) (lf 15504023779)) (lf 3473755)) (node (node (lf 15100813465) (lf 1116987273641803820) (lf 15100813465) (lf 15100813465)) (node (lf 14295802051) (lf 137998641790996) (lf 14295802051) (lf 14295802051)) (node (lf 7584211023) (lf 8781541974282720559126) (lf 7584211023) (lf 7584211023)) (lf 819738698689216523))) (node (node (node (lf 106507) (lf 1116994971229945914) (lf 106507) (lf 106507)) (node (lf 102816082649251) (lf 1008906379203444790) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 134701314867238) (lf 13893198023) (lf 13893198023)) (lf 1153058959936815324)) (node (node (lf 14161240211) (lf 8264952076524132401176) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 1117004865827848268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930329) (lf 1130512370872401982) (lf 136904298930329) (lf 136904298930329)) (lf 3244331)) (node (node (lf 10404369013426501148682) (lf 8264961094718503436332) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 483373) (lf 1130496974085505032) (lf 483373) (lf 483373)) (node (lf 1099008066820260036) (lf 14496628744) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178857)) (node (node (lf 15235063971) (lf 8412553066105004310580) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1130493676490096662) (lf 1630279) (lf 1630279)) (node (lf 62129856913489) (lf 118758262046756) (lf 62129856913489) (lf 62129856913489)) (lf 1080947480969019403))))) (node (node (node (node (node (lf 548869) (lf 918828891043889196) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 7822338320538517733428) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 138001058545686) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1657386792662138928) (lf 12349390886) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 42334217674757) (lf 112157300195339) (lf 42334217674757) (lf 42334217674757)) (node (lf 102266259726498) (lf 8855464076158700388406) (lf 102266259726498) (lf 102266259726498)) (node (lf 62128917192783) (lf 1103489671985922086) (lf 62128917192783) (lf 62128917192783)) (lf 17249018097)) (node (node (lf 29138736029701) (lf 9150395792063801491480) (lf 29138736029701) (lf 29138736029701)) (node (lf 99517816152213) (lf 981901274113589332) (lf 99517816152213) (lf 99517816152213)) (node (lf 190221619183690) (lf 16845881406) (lf 190221619183690) (lf 190221619183690)) (lf 3178801)) (node (node (lf 14698111123) (lf 7527109346167288709164) (lf 14698111123) (lf 14698111123)) (node (lf 4228309039) (lf 1103486371437723656) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 972870987395973132) (lf 1892455) (lf 1892455)) (lf 3359083))) (node (node (node (lf 1597587) (lf 819754097288069172) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 8412697181293080428596) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 138001058578458) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 130854232637488) (lf 2007267) (lf 2007267))) (node (node (lf 647179) (lf 1035947767908483083) (lf 647179) (lf 647179)) (node (lf 129753983303844) (lf 8412670162993851039802) (lf 129753983303844) (lf 129753983303844)) (node (lf 16174948497) (lf 1130507971483648042) (lf 16174948497) (lf 16174948497)) (lf 3514795)) (node (node (lf 14295670933) (lf 8265060162915189489688) (lf 14295670933) (lf 14295670933)) (node (lf 101717107859607) (lf 1117009263874359380) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810645) (lf 16845946950) (lf 1810645) (lf 1810645)) (lf 3178821)) (node (node (lf 120957017735308) (lf 9150503889449974857772) (lf 120957017735308) (lf 120957017735308)) (node (lf 17181425824) (lf 1103472078054785036) (lf 17181425824) (lf 17181425824)) (node (lf 1108016365720617126) (lf 87970862596116) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506547))) (node (node (node (lf 11074084997) (lf 98965107064884) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 9150620987438333214772) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 1130512368859136032) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 114361558171728) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 125351439925259) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 8855464078357723643962) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 134703462531120) (lf 46734814781461) (lf 46734814781461)) (lf 3293455)) (node (node (lf 18143619768329) (lf 1008889886529028120) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622839) (lf 9150666044325327929434) (lf 16711622839) (lf 16711622839)) (node (lf 9445746396616225063072) (lf 138002668781648) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3424597)) (node (node (lf 855771900802187414) (lf 1008900881645305900) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14161633475) (lf 1130517865075179532) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 101165136478230) (lf 16175177957) (lf 16175177957)) (lf 3473791))) (node (node (node (lf 1368199) (lf 1116992772206690358) (lf 1368199) (lf 1368199)) (node (lf 12349374600) (lf 8043735279319965663286) (lf 12349374600) (lf 12349374600)) (node (lf 8707854109071898083468) (lf 1130507971080994852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056411) (lf 118761215295568) (lf 2056411) (lf 2056411))) (node (node (lf 1812111379) (lf 8264916047727113371672) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 1008918473831350348) (lf 3691405347) (lf 3691405347)) (node (lf 22951903254) (lf 134703731900490) (lf 22951903254) (lf 22951903254)) (lf 3244321)) (node (node (lf 6789122479188201341064) (lf 8043591158634331406380) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228341787) (lf 9150666050922397696102) (lf 4228341787) (lf 4228341787)) (node (lf 1035953273856082082) (lf 7674521149379438624776) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3440993)) (node (node (lf 15100813465) (lf 8043600170231632674868) (lf 15100813465) (lf 15100813465)) (node (lf 14295867589) (lf 1103490770289606676) (lf 14295867589) (lf 14295867589)) (node (lf 7449927759) (lf 130851950936086) (lf 7449927759) (lf 7449927759)) (lf 954846692946640920)))) (node (node (node (node (lf 286739) (lf 981879282806915083) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 8486421107193269551156) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335815) (lf 1103496267982045206) (lf 14564335815) (lf 14564335815)) (node (lf 1153054011731837136) (lf 14496874534) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11611021453) (lf 981901273039798283) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131661) (lf 9150620988537844842550) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540220432) (lf 1130517866820010022) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2105585)) (node (node (lf 10268876947) (lf 8855256894083166552088) (lf 10268876947) (lf 10268876947)) (node (lf 1098977826827436180) (lf 8486511196778003169364) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1126020867820241098) (lf 1130517868833275972) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3277107)) (node (node (lf 981886983952621714) (lf 8412553061706957799468) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325103) (lf 1130514566271811592) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 909828289194442764) (lf 61029808365639) (lf 61029808365639)) (lf 3506539))) (node (node (node (lf 872488965) (lf 918833285130780683) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 9150566944242804670516) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385855918090) (lf 1130517866014703642) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023651) (lf 1769520) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 1117012562409111563) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 8265123232001670463546) (lf 3288719403) (lf 3288719403)) (node (lf 696403) (lf 1103496269324222506) (lf 696403) (lf 696403)) (lf 3211529)) (node (node (lf 3691192343) (lf 9150503878454858579992) (lf 3691192343) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 1008926170412744794) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 23623114784) (lf 1130534361642156102) (lf 23623114784) (lf 23623114784)) (lf 3293511)) (node (node (lf 2214846491) (lf 8486457131592242069548) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 1103475376589717516) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642343) (lf 14496727060) (lf 66528037642343) (lf 66528037642343)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 1116991672695062580) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 8043618185729653817398) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920055308) (lf 16442982432) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16577781943) (lf 130856380727406) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 1117019159478976523) (lf 3288473609) (lf 3288473609)) (node (lf 1071961176664260774) (lf 9150620990736868098106) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 186922681532436) (lf 134704133701680) (lf 186922681532436) (lf 186922681532436)) (lf 3162391)) (node (node (lf 1261025489527685128) (lf 1026904285038542872) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12416622745) (lf 8855473106447699329120) (lf 12416622745) (lf 12416622745)) (node (lf 6778806339) (lf 16443441256) (lf 6778806339) (lf 6778806339)) (lf 3408215)) (node (node (lf 1297054836638023696) (lf 1026915280154820652) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 55530505150531) (lf 1103464382010146836) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676909) (lf 118759605059606) (lf 15906676909) (lf 15906676909)) (lf 126452897726475))) (node (node (node (lf 9739988966106397196292) (lf 1008908580172857402) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831861283) (lf 9150539923744552026166) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449747535) (lf 1103496268921569316) (lf 7449747535) (lf 7449747535)) (node (lf 2056413) (lf 15973679214) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 8855211858086892765208) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 1026932872340865100) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930389) (lf 16443441336) (lf 136904298930389) (lf 136904298930389)) (lf 3162407)) (node (node (lf 7969822190145161560200) (lf 810742498040643628) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911276699) (lf 1130485978969063432) (lf 105015911276699) (lf 105015911276699)) (node (lf 1603338648727339076) (lf 828750301493461000) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391845)) (node (node (lf 3422855203) (lf 819754095341912116) (lf 3422855203) (lf 3422855203)) (node (lf 14295801989) (lf 134704671129620) (lf 14295801989) (lf 14295801989)) (node (lf 131957436235982) (lf 12349292570) (lf 131957436235982) (lf 131957436235982)) (lf 1008889888475185176)))) (node (node (node (node (lf 1106053) (lf 1026915279751708683) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 8043735278220454035508) (lf 12148056227) (lf 12148056227)) (node (lf 14027366537) (lf 134700241584150) (lf 14027366537) (lf 14027366537)) (node (lf 140753663541456) (lf 12349423658) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 112711552835717) (lf 1035944469373550603) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 7822338323837052616762) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948559) (lf 16845684774) (lf 16174948559) (lf 16174948559)) (lf 3195139)) (node (node (lf 117110136283283) (lf 8264979098121896673304) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680279) (lf 8486529211176512684116) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101305051) (lf 16845930564) (lf 15101305051) (lf 15101305051)) (lf 3522869)) (node (node (lf 10403094669) (lf 9150422824656682041388) (lf 10403094669) (lf 10403094669)) (node (lf 860289795624386718) (lf 16442785800) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13208364209916567371814) (lf 111060070252556) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3375473))) (node (node (node (lf 1409392645) (lf 981883680853491723) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 8855446060660679245876) (lf 1368103) (lf 1368103)) (node (lf 981897982156300482) (lf 1130534358689366042) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2056403) (lf 12752191550) (lf 2056403) (lf 2056403))) (node (node (lf 1302663) (lf 1035951066443415563) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 9150566947541339553850) (lf 3154468903) (lf 3154468903)) (node (lf 679955) (lf 16845717546) (lf 679955) (lf 679955)) (lf 3178765)) (node (node (lf 6715326495144419672198) (lf 9150539907251877609496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 1026940568922259546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890961617) (lf 16845979722) (lf 123709890961617) (lf 123709890961617)) (lf 3391821)) (node (node (lf 4228112411) (lf 8265123224305089069100) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 134702523580428) (lf 6644359235) (lf 6644359235)) (node (lf 1621361844068098150) (lf 87970996813846) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3539321))) (node (node (node (lf 7231862348606289805445) (lf 954863182198259723) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11208532105) (lf 9150422830154240180278) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871693) (lf 1130534359092019232) (lf 130305886871693) (lf 130305886871693)) (node (lf 25233924200) (lf 114362363281476) (lf 25233924200) (lf 25233924200))) (node (node (lf 5436219409) (lf 136347495776267) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 8043735291414593568844) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307415701) (lf 2007088) (lf 119311307415701) (lf 119311307415701)) (lf 3293463)) (node (node (lf 101715631349911) (lf 8855473066865280729112) (lf 101715631349911) (lf 101715631349911)) (node (lf 136901614280857) (lf 9150666047623862812768) (lf 136901614280857) (lf 136901614280857)) (node (lf 6913024035) (lf 16846274670) (lf 6913024035) (lf 6913024035)) (lf 3359067)) (node (node (lf 15100813471) (lf 8855473077860397006892) (lf 15100813471) (lf 15100813471)) (node (lf 11953940561512599404548) (lf 1103473178103300116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129856929895) (lf 972886381230080022) (lf 62129856929895) (lf 62129856929895)) (lf 810731499300257799))) (node (node (node (lf 1122437) (lf 102261695397899) (lf 1122437) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 8855419040162426601526) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 137999715991588) (lf 14027448523) (lf 14027448523)) (lf 2007277)) (node (node (lf 12013723795) (lf 7527082313574408159256) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 8855473095452583051340) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026649) (lf 16845832296) (lf 136903762026649) (lf 136903762026649)) (lf 3309863)) (node (node (lf 50031738707987) (lf 7527091331768779194412) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998013082) (lf 1130493675550572552) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1603338648727093284) (lf 118759604944904) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539301)) (node (node (lf 11208532131) (lf 7822257255745224917044) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 1130488178931875862) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080995317645164718) (lf 14496825376) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1035911484024225803)))) (node (node (node (node (lf 1204359) (lf 94565113888779) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 954862084163272756) (lf 125906229436579) (lf 125906229436579)) (node (lf 114362498449544) (lf 1130493676758532122) (lf 114362498449544) (lf 114362498449544)) (node (lf 679987) (lf 114361557975088) (lf 679987) (lf 679987))) (node (node (lf 139271) (lf 1117009263874179083) (lf 139271) (lf 139271)) (node (lf 95119232770189) (lf 918836585679126586) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432081) (lf 1130534359494672422) (lf 14027432081) (lf 14027432081)) (lf 3318163)) (node (node (lf 117108257235077) (lf 8855274908481676066840) (lf 117108257235077) (lf 117108257235077)) (node (lf 1396149973036711958) (lf 1035944469642133588) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 15101305045) (lf 1103496271203270726) (lf 15101305045) (lf 15101305045)) (lf 3522871)) (node (node (lf 14832377997) (lf 8412634126500250615852) (lf 14832377997) (lf 14832377997)) (node (lf 17248493729) (lf 1103464381473275916) (lf 17248493729) (lf 17248493729)) (node (lf 1108016365720846534) (lf 82473304375316) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 1026919677798285323) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 8855464075059188760628) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119860593516738) (lf 134700912214048) (lf 119860593516738) (lf 119860593516738)) (node (lf 1728691) (lf 13289062470) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 1080987063388209163) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 8855446063959214129210) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1130534359763107882) (lf 14698569923) (lf 14698569923)) (lf 3162383)) (node (node (lf 819742003734659206) (lf 8855419023669752184856) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107974297) (lf 8855473103149164445786) (lf 101717107974297) (lf 101717107974297)) (node (lf 1013430876934635680) (lf 134704671621200) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3178833)) (node (node (lf 12819112095) (lf 8855419034664868462636) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 1130511268005314572) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 828753600967917590) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359103))) (node (node (node (lf 319495) (lf 1026920779659116598) (lf 319495) (lf 319495)) (node (lf 12349391012) (lf 8412634131997808754742) (lf 12349391012) (lf 12349391012)) (node (lf 8117504253868195217548) (lf 134701180649508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153058410315284664) (lf 130855172161606) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14026940553) (lf 6862963498122637312024) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 9150539935839179931724) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 138004682096688) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195163)) (node (node (lf 101715631349897) (lf 6715425585324827770924) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 1117018059967381604) (lf 16711622809) (lf 16711622809)) (node (lf 15369789635) (lf 972858892499451912) (lf 15369789635) (lf 15369789635)) (lf 3490139)) (node (node (lf 1319057) (lf 9150666019036560490540) (lf 1319057) (lf 1319057)) (node (lf 15369543875) (lf 134702523645972) (lf 15369543875) (lf 15369543875)) (node (lf 7584210991) (lf 111060741341206) (lf 7584210991) (lf 7584210991)) (lf 837753097467133959))) (node (node (node (lf 221195) (lf 1116994970222805003) (lf 221195) (lf 221195)) (node (lf 837765199746654370) (lf 8855446061760190873654) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714443) (lf 137999849750566) (lf 16040714443) (lf 16040714443)) (lf 3129454)) (node (node (lf 7748434236364146507923) (lf 8412526029114077249560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 9150666036628746534988) (lf 1482805) (lf 1482805)) (node (lf 16711884953) (lf 1130514569895690302) (lf 16711884953) (lf 16711884953)) (lf 3309867)) (node (node (lf 85232590957989897410068490) (lf 8412535047308448284716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434221) (lf 134699301601288) (lf 434221) (lf 434221)) (node (lf 1099008066820260004) (lf 8781343810401557757964) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211625)) (node (node (lf 11476983971) (lf 8486340042399976734772) (lf 11476983971) (lf 11476983971)) (node (lf 6912794691) (lf 1130494776001740822) (lf 6912794691) (lf 6912794691)) (node (lf 62129856913457) (lf 90166933192740) (lf 62129856913457) (lf 62129856913457)) (lf 1116976279532273688))))) (node (node (node (node (node (lf 286727) (lf 918828887084204043) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 8043699249423435006004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027382981) (lf 1130507970141470742) (lf 14027382981) (lf 14027382981)) (node (lf 1657386792661942320) (lf 101166210678822) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 9887652990688889487364) (lf 1080976068271767559) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1417261) (lf 9150611981338590085174) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1103490771497566246) (lf 62128917192781) (lf 62128917192781)) (lf 17249018081)) (node (node (lf 46732801155093) (lf 6863008534118911098904) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 8855419056655101018196) (lf 101716973625493) (lf 101716973625493)) (node (lf 190221619183642) (lf 1130534361105285182) (lf 190221619183642) (lf 190221619183642)) (lf 3211569)) (node (node (lf 14698373275) (lf 7822257251347178405932) (lf 14698373275) (lf 14698373275)) (node (lf 4228309023) (lf 1103489669972656136) (lf 4228309023) (lf 4228309023)) (node (lf 61029942616135) (lf 765688909446594572) (lf 61029942616135) (lf 61029942616135)) (lf 3391851))) (node (node (node (lf 1597603) (lf 837768490630152203) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 8486484157588052852788) (lf 15369412773) (lf 15369412773)) (node (lf 58829979623499) (lf 1130511268944838682) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007251) (lf 13556596784) (lf 2007251) (lf 2007251))) (node (node (lf 385055) (lf 119853881704459) (lf 385055) (lf 385055)) (node (lf 129753983303820) (lf 954865382698156090) (lf 129753983303820) (lf 129753983303820)) (node (lf 132506252353681) (lf 1130511270018580522) (lf 132506252353681) (lf 132506252353681)) (lf 3547567)) (node (node (lf 117110136283269) (lf 8412634115505134338072) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841255) (lf 9150666041026793046100) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810637) (lf 134703462809670) (lf 1810637) (lf 1810637)) (lf 3195205)) (node (node (lf 120956615032972) (lf 8043735273822407524396) (lf 120956615032972) (lf 120956615032972)) (node (lf 17181376672) (lf 1130493675819008012) (lf 17181376672) (lf 17181376672)) (node (lf 9076870067985174806694) (lf 118759605043220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 98963160465419) (lf 13221568645) (lf 13221568645)) (node (lf 12282355879) (lf 1080962874132480052) (lf 12282355879) (lf 12282355879)) (node (lf 1495239061920104516) (lf 1130514567882424352) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007221) (lf 1071971072872398928) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 1080989262411497483) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 9150611983537613340730) (lf 12819226791) (lf 12819226791)) (node (lf 186922681647172) (lf 138001997414448) (lf 186922681647172) (lf 186922681647172)) (lf 3326223)) (node (node (lf 18143619751945) (lf 8855446045267516456984) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639129) (lf 1026943867457142880) (lf 12416639129) (lf 12416639129)) (node (lf 1859683) (lf 1103512764549021776) (lf 1859683) (lf 1859683)) (lf 3473749)) (node (node (lf 1318945) (lf 8855446056262632734764) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 16845471756) (lf 15235375299) (lf 15235375299)) (node (lf 16175177933) (lf 10066722838) (lf 16175177933) (lf 16175177933)) (lf 3506559))) (node (node (node (lf 1630343) (lf 954865381221548043) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 8265096208204882935862) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1103489671851704356) (lf 1695823) (lf 1695823)) (node (lf 2056379) (lf 1071975472529522768) (lf 2056379) (lf 2056379))) (node (node (lf 1812127763) (lf 8412490000317058220056) (lf 1812127763) (lf 1812127763)) (node (lf 92484965266054652776169490) (lf 8855446073854818779212) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 188021991850006) (lf 138002266783818) (lf 188021991850006) (lf 188021991850006)) (lf 3277089)) (node (node (lf 7969714099905612644488) (lf 8264952087519248678956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959775259) (lf 1117024657037197418) (lf 3959775259) (lf 3959775259)) (node (lf 1876069) (lf 972859992011096072) (lf 1876069) (lf 1876069)) (lf 3490145)) (node (node (lf 1335331) (lf 8264961099116549947444) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 1130512368053829652) (lf 15369609413) (lf 15369609413)) (node (lf 110620845065368920025317422) (lf 84669375053850) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 954846689523597323)))) (node (node (node (node (lf 548883) (lf 1008900880973791239) (lf 548883) (lf 548883)) (node (lf 55528894275589) (lf 918833287144243252) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027382921) (lf 134704671146006) (lf 14027382921) (lf 14027382921)) (node (lf 140753663541484) (lf 118758664699946) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13758505101) (lf 1008922873824018516) (lf 13758505101) (lf 13758505101)) (node (lf 3020251173) (lf 1080963973644107830) (lf 3020251173) (lf 3020251173)) (node (lf 12396716473473078771728) (lf 134704671277094) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2105569)) (node (node (lf 99516071190675) (lf 9150404799263056248856) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296204436) (lf 1008922871877861460) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1126020867820241050) (lf 134704671522884) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3375413)) (node (node (lf 10805797013) (lf 8486340038001930223660) (lf 10805797013) (lf 10805797013)) (node (lf 12819325087) (lf 1103496267042521096) (lf 12819325087) (lf 12819325087)) (node (lf 56631493189671) (lf 118759604977676) (lf 56631493189671) (lf 56631493189671)) (lf 3539307))) (node (node (node (lf 1409359877) (lf 954862086109429812) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 8412724202890844700724) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 16442933274) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 14496366640) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 1026943869403299936) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 8412697184591615311930) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1130517867088445482) (lf 6107603027) (lf 6107603027)) (lf 3227913)) (node (node (lf 3691175955) (lf 8043735262827291246616) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 8855446081551400173658) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556703776) (lf 1103496271471706186) (lf 193520556703776) (lf 193520556703776)) (lf 3342663)) (node (node (lf 2214846487) (lf 954857686116761644) (lf 2214846487) (lf 2214846487)) (node (lf 5570601027) (lf 1130496974353940492) (lf 5570601027) (lf 5570601027)) (node (lf 66528037642341) (lf 693636812966674454) (lf 66528037642341) (lf 66528037642341)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 1116991671687872523) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 8264979114614571089974) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 16845635616) (lf 114912724082885) (lf 114912724082885)) (node (lf 136356019617974) (lf 1507432) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 5435957257) (lf 131948912394251) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 1080966172667363386) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530437) (lf 138002668585008) (lf 119311307530437) (lf 119311307530437)) (lf 3211543)) (node (node (lf 1261025489527668744) (lf 8855464059666025971736) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16711622837) (lf 9150621011627589025888) (lf 16711622837) (lf 16711622837)) (node (lf 6778806307) (lf 134706148081774) (lf 6778806307) (lf 6778806307)) (lf 3424599)) (node (node (lf 1297089471455625232) (lf 8855464070661142249516) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 55531042086981) (lf 1130485979774369812) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906480301) (lf 12349259798) (lf 15906480301) (lf 15906480301)) (lf 136348502523915))) (node (node (node (lf 1188959098322862084) (lf 1008908577555300363) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 8265123229802647207990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 134704671260708) (lf 5302214727) (lf 5302214727)) (node (lf 2105589) (lf 130856380121192) (lf 2105589) (lf 2105589))) (node (node (lf 12013707411) (lf 9150359763266782461976) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 8855464088253328293964) (lf 12148170899) (lf 12148170899)) (node (lf 123709622493337) (lf 2007224) (lf 123709622493337) (lf 123709622493337)) (lf 3211559)) (node (node (lf 1269787) (lf 8855247897879028072492) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1130488177992351752) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603338648727339044) (lf 972865489569316872) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424613)) (node (node (lf 2886000675) (lf 8855256909476329340980) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 16442884116) (lf 15369543813) (lf 15369543813)) (node (lf 131957436235950) (lf 14496776218) (lf 131957436235950) (lf 131957436235950)) (lf 1008889885857349643)))) (node (node (node (node (lf 1204357) (lf 1035922479140667403) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 8265096207105371308084) (lf 15369281699) (lf 15369281699)) (node (lf 14564237449) (lf 137998776467478) (lf 14564237449) (lf 14564237449)) (node (lf 140753663525072) (lf 101166479114282) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 13758734477) (lf 116555346771979) (lf 13758734477) (lf 13758734477)) (node (lf 3288702989) (lf 8043699252721969889338) (lf 3288702989) (lf 3288702989)) (node (lf 132506252353743) (lf 134701315325990) (lf 132506252353743) (lf 132506252353743)) (lf 3219847)) (node (node (lf 10268876933) (lf 8412553050711841521688) (lf 10268876933) (lf 10268876933)) (node (lf 30239992635415) (lf 1026937270387376212) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853205) (lf 134703328591940) (lf 14832853205) (lf 14832853205)) (lf 3359031)) (node (node (lf 14832328853) (lf 7822338316140471222316) (lf 14832328853) (lf 14832328853)) (node (lf 12819308705) (lf 16845438984) (lf 12819308705) (lf 12819308705)) (node (lf 131407143526567) (lf 14496661516) (lf 131407143526567) (lf 131407143526567)) (lf 3408241))) (node (node (node (lf 2483134469) (lf 1008905281637974068) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 9150593965840568942644) (lf 56628540137507) (lf 56628540137507)) (node (lf 113263389532354) (lf 1103472079396962336) (lf 113263389532354) (lf 113263389532354)) (node (lf 2056371) (lf 118760410644548) (lf 2056371) (lf 2056371))) (node (node (lf 1433735) (lf 123154362876000) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 8412724206189379584058) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 134701583761450) (lf 14698586323) (lf 14698586323)) (lf 3195149)) (node (node (lf 711652314142883974) (lf 8265123213309972791320) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9076653868811560468630) (lf 8855464095949909688410) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345441489) (lf 134703731245130) (lf 141302345441489) (lf 141302345441489)) (lf 3440973)) (node (node (lf 4228112407) (lf 8412697176895033917484) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 138001058463756) (lf 13356277955) (lf 13356277955)) (node (lf 61030076801099) (lf 720658410730946582) (lf 61030076801099) (lf 61030076801099)) (lf 3187075))) (node (node (node (lf 1105927) (lf 981884780365135883) (lf 1105927) (lf 1105927)) (node (lf 12416508041) (lf 7822338321638029361206) (lf 12416508041) (lf 12416508041)) (node (lf 114912724033677) (lf 1130494776941264932) (lf 114912724033677) (lf 114912724033677)) (node (lf 3080313) (lf 114362497499206) (lf 3080313) (lf 3080313))) (node (node (lf 9731940489) (lf 1117024657037197319) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 8412670172889455689804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834406084) (lf 2056240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3408153)) (node (node (lf 101715631349909) (lf 1080947480969691160) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515673) (lf 8855473108646722584676) (lf 1515673) (lf 1515673)) (node (lf 7181459523) (lf 134706147213416) (lf 7181459523) (lf 7181459523)) (lf 3391835)) (node (node (lf 10805780625) (lf 9150620983040286703660) (lf 10805780625) (lf 10805780625)) (node (lf 11953940565910645915652) (lf 1130496974890811412) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211051) (lf 108861718052886) (lf 7584211051) (lf 7584211051)) (lf 810731504870522904))) (node (node (node (lf 1187977) (lf 1080966172666970123) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 9150566945342316298294) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 1103512761596231716) (lf 14027448519) (lf 14027448519)) (lf 2007261)) (node (node (lf 14161207443) (lf 7822230218754297856024) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 9150621000632472748108) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 134706147819630) (lf 16711950553) (lf 16711950553)) (lf 3162411)) (node (node (lf 10404224882845061103626) (lf 7822239236948668891180) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1126002723126591642) (lf 1103473177297993736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130307497681061) (lf 12349145096) (lf 130307497681061) (lf 130307497681061)) (lf 3359079)) (node (node (lf 11476967587) (lf 8043618184630142189620) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 1130491477466808342) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407076245678) (lf 972870989006585892) (lf 131407076245678) (lf 131407076245678)) (lf 83569997447179)))) (node (node (node (node (lf 1335431) (lf 1080958476085461003) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 8855392017465150701620) (lf 12148121765) (lf 12148121765)) (node (lf 118760544960648) (lf 1130494776270176282) (lf 118760544960648) (lf 118760544960648)) (node (lf 203416228479026) (lf 14497022000) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 253969) (lf 1008926172358901850) (lf 253969) (lf 253969)) (node (lf 130303739125901) (lf 8855355991966666555450) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178579089) (lf 134701583302698) (lf 132505178579089) (lf 132505178579089)) (lf 3350935)) (node (node (lf 117110136316053) (lf 9150422813661565763608) (lf 117110136316053) (lf 117110136316053)) (node (lf 1396146124410372118) (lf 8855473099850629562452) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15101305037) (lf 1130517868967493702) (lf 15101305037) (lf 15101305037)) (lf 3309887)) (node (node (lf 14832279693) (lf 8486421102795223040044) (lf 14832279693) (lf 14832279693)) (node (lf 12752191648) (lf 1130485979237498892) (lf 12752191648) (lf 12752191648)) (node (lf 1108016365720846502) (lf 675621314945531924) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359091))) (node (node (node (lf 4630814725) (lf 1035926879402246196) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 9150611980239078457396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 137999447097376) (lf 1679437) (lf 1679437)) (node (lf 9224480056518695862450) (lf 108864000032838) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695919) (lf 1117015861950873696) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 9150593969139103825978) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 16443179056) (lf 14698569875) (lf 14698569875)) (lf 3211535)) (node (node (lf 1253401) (lf 9150566928849641881624) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 9150621008329054142554) (lf 136901614297269) (lf 136901614297269)) (node (lf 1153045214430691488) (lf 138003206504528) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3244369)) (node (node (lf 10671579287) (lf 9150566939844758159404) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 1130512367516958732) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545428901930) (lf 972868789043773462) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3383707))) (node (node (node (lf 581639) (lf 1035927978913873974) (lf 581639) (lf 581639)) (node (lf 11141415048) (lf 918834386655871030) (lf 11141415048) (lf 11141415048)) (node (lf 8707800064226900869260) (lf 137999715532836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445854497302812229816) (lf 14497169482) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14027071633) (lf 7527046284777389129752) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 8412697194487219961932) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 134703329247300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277083)) (node (node (lf 119307817394313) (lf 6862999537914772619308) (lf 119307817394313) (lf 119307817394313)) (node (lf 1531963) (lf 9150666049822886068324) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 81372987424776) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 15100813457) (lf 6863008549512073887796) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289283) (lf 138001058529300) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960551) (lf 936831192845123606) (lf 7449960551) (lf 7449960551)) (lf 837753102634795032))) (node (node (node (lf 352267) (lf 954875276826345483) (lf 352267) (lf 352267)) (node (lf 95669055742114) (lf 9150593966940080570422) (lf 95669055742114) (lf 95669055742114)) (node (lf 16040714439) (lf 138001058676774) (lf 16040714439) (lf 16040714439)) (lf 25636487230)) (node (node (lf 1220629) (lf 8486313005409049673752) (lf 1220629) (lf 1220629)) (node (lf 3557187605) (lf 8265123246295321624660) (lf 3557187605) (lf 3557187605)) (node (lf 1117015867454554264) (lf 1103496270666399806) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3375405)) (node (node (lf 12550660251) (lf 819749697295401004) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 137997836484616) (lf 1564735) (lf 1564735)) (node (lf 1099004218327990436) (lf 7231844329804901122060) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3228009)) (node (node (lf 12013854883) (lf 837768493851426868) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 1130496975025029142) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856716849) (lf 101166076461092) (lf 62129856716849) (lf 62129856716849)) (lf 1116976278524854283))))))
set_option maxRecDepth 524288 in
private def p31091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ac3348f67082a10643078d190bfa3d94382869319221bb46224d199ebe34a468c8c9908e60eac7b5cc4507fe3da637a875f0e593d9e7af862b0c66169c159866b0cd2184c64a8c450dda1a4c3828f531ecb199c5b08acb04d20b527afc05d00be3222050c173183d027604f8d5519ae035404e82b30cce34340508f5f195e32341618f6384763d860f382849ebf01e402081c300c619ac31b86330c4610542bd813b026e0c44191802301d608f412e830b18f20a741194d3f989e34461cb8cf09a1b034404e82b30142311461c839718fd31160f7823a8143035406880a1013a1bd434e872d1a1a31141cb8ce29a1b0ffc1d58d0d082a10646884d0d9a1a105c69f4f5d87660ffa7adc43f0131114633284509eb309a45654f578cd20e9a7aac02305093d3602e866704723bdc0f38ca119830b0c1424c05832230fa5d1cccb1d56331a04fcd550cce0b1c6028f1b1e9a2e8c0d5839506820ca41258cc10cd20e9c0d5809f057201fc0328bb7051a0b4438287070d261a5c37b86b71eaa037c79f80c1031e11d40438003006a09c42dc8be89eab19ac33486131e6a3d4e2ff85fd1a893cd64ea85df13b12e8e6aa8f4d180a3c6c77d82c700ca199c5d181bd072e0e541948cc1176e001c233846d0182037c6a04ba38cd20e9c15c807f1e363bec163866704a60c8412b839503863d447a9800717462e7c5d38f3516d13d4e61f8c5f16fe3cd4601400780fe0a3406480069ea3199423884731e9f34d47558d249e9b301478d8efb19693d2e0738f2e9e9301ac000813085af0b5c0554f47810e0b447a2c6b718c71ee43834c05980a094c3348c631e8706f41d34f2f9e5e02aa7a0c7a70da13cce3d386c09e5f1b0c796cea30261318e1638f2f180a3cb40328d550cd2199c1ca80c1074e0ca40c88c63050e3cca16bc6c505ae1c2e34e870a9e673ccc79fcc311e7b06cc6094f339e66330279dc00507fd3cce7988467000e033412a8b96800f0acc33282d11de61c14003805b00be1a4c5ff8c090dee3aac13885b918153cc603e807f18412e4606a80cd1721318e0fa804b0cd618dc31a86330c4602640cd830b01fa08cc74f83e10af530161638f2d00ca355433586690cce18dc31a82a51e623ccc1ca832106523cbc1d380c10322066c07e8c63194630146608c25057206cc03e84670c6a18cc02d8ef301aa03346758b83008211d423b80991d3e115c1e44f39984206cc5ff4c639982318c1448ca29e6f1cc42154f3398e23ccc66b4f3580b600c406581451ddf01ac0558eef0d553cce6aa82c71e5a3cc465a81eb057201fc0de81ab017a019433286330c560a247998cf106420944168859d0e0a3aac34986f704e216e469a4f338cca027406880d51e66312c2288c468dbf1e4c36f4f33857201fc23885b904e21be434b86bf015603446274f31804e19ac1638f2d054a355433486670cca090c1228395017a10f43078cb51a6a16e479889d90bb2274a798ccd7051231c2797c66901b20e9a796c66703fa0a12795cea505a13ca6157805d1de53c9e14382d09e173c2c3764f258e0a0b42791c2d11d4a08e2790c7b70dd93c7e1a083a69e3b1ee436e4f1b8cd6199c15382a9058607dc1424f198f6e1ca278bc6dd1e2b1ee435f4f1383823b9a788c0eb02693c3e36987930de53c36098806b0d9b1b34785c7b70d551b263dc86c888a3114421c4f098daa07bc11c8f078d3a1bd2782c1e10a813c0e3e087878f761e1a780c0d303993bfe37a80ab0d3a1b1277ec6670cca3bd277dc6671df30b0c1404ef783de08e277ac0f303193bce16880ab1de31c14777c7b70d791e6e33380af01620e52351c6a30f353bb673d86529dd7120c22d4ee9844e3aa2773c6670cca063238ec66b0cd20e44307861708f217da353c64507ca148c26b42018d4e1c720ffc1ff040218fa762c5271d89196e32084f10cb53b9626486a58e92195c35287b29dc71a04354c6a90f793b863d587118f761c4276ec6471db91aa63548edf8f52195a76ec2e906153b6e32586410d120d1432f4ed98e8a13221aac11906a91c5e3df871686ab1904175835506153b5e29587430f761d8a76ac11b03453b4e25885069da312b47614ecf825a0c723d1c7a30c3d1d163d787448db31a9436c4ecd8e821d563df87549d97190432d46a18d421c6c18e4ec98e821d2e3df874a9d8f0814162827e9d8b077404781a49d8704b42724ec18c661894746427d858609f275fc2c104fd3af629185cb07e2116a1e9c3d300261c943db86909d7719f430187bd0f7e1e5275cc6531d6f14ac75ac7ad0f5e1d92759c6430af619e426b4eb1895a131a0fcc1f903ee0dda757c37306ee07dc756c2c304fd3aae23d83bf08793aa6323834b06112bae5758ea90b5216bc57b4ea995fa16ac57a4aeb95e22bbc2d68aea9d4f0b54752c6ed0f6e1c121bbc66706ed3a8e3c986d29d430bac1844e9f817200a20fdc1f903f618fa331c6890cc5198632486609d3b147c2324e9b89ee198a74cc5cf0cf53a5e32086629d2b1ca43db873c9d27191c11385829d2308c410e80289d1f18d43138e8d8a4e19ea745c1fd04f93a2621385be9d0f19542b78e858f561db63dd876c9d07147c33d4e81884e142a73fc4930946030273ec6550cfe39ee3d48e798f7e1ef273bc4b9097600a273ac1fd05820942739c4b10a09) (ReplayFast.packedGroup 6 0x19947558f3316ae3dbc78d821f08a23d4c565837914852d5e3328eab1e66311c34b82b316ae17f434e826919712d5e4658c910bc22dec5ff8f7f1e711a4e1678af5013a335c04f8d550cd619a4319862b0c1e167c3498c6b18ea311c2fe8589054a316c6488f6e8d2718cc311866b0afa097c6858693188e0a945ab85fd0baa32e41448f6e96af3cd4144829519522ebc65c859101ae01045ab80990ad6114c6534c478cce19941618285004e32625b4c34107291a4e0f4805d056619ac1698d3916d208ec7b785fd0dda0a9434982c30e0a10ac16a80d1188d342e3328eab1a7217f42c48b570ad6102c6854b91828a0e5c6234b69850e0a2477d8caa8d2f03340648b9108a22da2167caf5013a027c3338665059e1a5c6058d1117fd1a5e1678af5013a027c6aa86670cca18cc3158d351d56169c34b8c791a230b0c142842b004e3d5c64cc43d0682314e05e83948d2f18dc3158c5306663d9434b4c538cca3aac1ab83410d2e0b0c6548591151204b44a946978cca199c1ca80bd087a009c1428cb4859f2bd46298ce7013e02746298f57085602fc6aa8cd70cca10f40128f1318fe18ac31986651d56169c3358669059e184c2288f3f1a4a099c2398007176d0b3e1598c99181216445b08697059e0a345cf4c9984ce0acc6718c2508e616440d9800716c21a5c1678bb698a701fc57a809d19ae027c6aa866b0cd21994319862b072e183c2cf8c991ef63de462981af1a7203446888eab08e634a264cc6651916326475585fd1912161c5b04bf781a203345b84af599ae027c6aa8f5919e22bd42dc8bf701a23c925fbcd5515ea16e45fb8cf11eb211c40408cd7013e34440d78f25872e314a37bc2710dee1a4c7924c538cd619a4319862b0c1e167c7bc8c529a230a2c7944af597ee33c47ac805d1aaa11c40408cd705662bd477d8f7d1a2230ec0d780ab0d821a643788f7f16f6096465c8c5b0b1207a411d4f7f80ba06bc05586c10d321bc435e86930d56051403580031972162411d4f7d9df6034479cc39718752bd65fb8cf11eb201746aa84710102027466b82b30cd60a1c78d8af5054a096465c8b7b0bfa033416b81af1e72064461d4af59e360a1c5fb8f591aaa11c4040809d19ae027c33586690cce1994319862b05860a1421580231e263df479480d10c1e167c62985fd0b122cf45b08427012e2bd27bec1af0366306a5fbcf591aaa11c4040809d19ae027c3338f7d17fe0b0c140828508560a1c0118bf71e2603445fa81ad1e513df62dc8f7b8cd619a4319862b0c1e167c60b8f798bfa16245b04f7585122e9a7b9ca8f0bb22a227acc09f1eb231fa7b3c02f00d53d6604f8f59072e30e27accd55013e335c04e8bfd00b611c404082b301a206bc05586bd0d261c1464c8f378bfa0b62215c6670c6e18ac0de839706660e5204ec09f08560272169cc8b0b22346a04ec09d013e0b4c79b8f5919153d6e3dc86b69eb3027c6aa86651d5632242c38c989e6f355404e82d30cca162479b8eab1a713cde6aa8f338b2216246944d0d8cca307c61585911d5630a2169c09f192a355465a81c31dfa3cc404e8cd705160b4a2f3ce790ed50b4e0f785b9056609c437b86930e0a1764169409d813e027465a842b8386199c1618281050a0e54109832304b9027604e8d5519ae0acc04f85e7085616e464a869780fe01740f78c4504e21bbc3dc86f88bcf199475582b3050e0a2414685e70bfe1a5c69a4cb39e661bc234bc4710b721a5a3c8c1e1074d1a5e03f8bc718e232546a0804b00ba036c04c8c45087e115c3778d150d2e0eb479b45e7856610ac23885b90bce1e4434c86f1192a315e02e8c44885719947558d34859f0a24143807f1ebe0acc33285ff0d3a0b3c1348b3b1966176c06d8451085602ac0b98c30885701fc7af86bf0d821a5c34c87310de231146448c8b18ae0ecc215804b1eb532ce03f8f5f191a347c6168c4508e63dd43784c918cce3d645b04bbf8bae3cd2394c04d01311a7633385d7159102860208043034d027604f8f5f0c5618cc2d381c31dfa355466b82b30cda19ac33486670cca027478d8efb1e621a745d78c7919520324239872916f62efc3098caf0bfe2cf456580a11eca0e5c0d24bbf883232ca394c02d1a3201bc11d86ab00221a4c39483fe8d3b070c77e809d1e363bec798809f0c5618cc2d38d5519ae0acc3328f671a1a324434e84750872126c5df828d1edf274c2eb89d4977f3d7c5d58bbf16d231142398d189a1b03340648d0d16d13d9e7b380d501922f1204ec09f0c5618cc2d381c31dfa335c6aa809d1ede3cc47b98f7917223d9a7bcc69d08a311d4228469d85663ddc34e80cd172d3dde23884731a351a767af86670cca1a746448c291a3631142dc86f115922cec7bac69902e63dc234ecf75188a1bd468c869d171a1cb47ae4f758cce199460f8c8b0b720ecc5648b3b07fe05cc34fc72f01561a7c3634d198dda1bd4349869d0d561cb468c4f73813e3dbc65a4f718d8202aa7b7c1c30cce0b0c1408395053a0c8c12d4f3b81561af436086930d321aac3958d199e7601ba04ec09f1aaa335c03c809d192234627b6c7a70e553d961618ca28143070c77e8667072a0c4416c87050d261af437680ab047a028268cc6671a32097465182c3053a0a0268cc1c300c60c8c09d4c919ebe18ac31985a70566)) (q (ReplayFast.packedGroup 6 0xc464c8d4108f23eb264cc059019e11a461f80ab0b0a1afc2fb87b908fe1a5464c8d249f5f185c2f9449f893e03027d6c0c11f57036c1544fa98cce0b1414280270cca11f421e4fa78b0a30fa7c2c0590cce32ac6988f6b058a033c7c24fa388f218cc3158f6b058a342a7cfc2c505093e161428c8b03ee0aec6358c55815600c462a4f83978e11446a041ab83563dde0668cd68d8f1b1c0554d079896341a79dc0591dfd341e65282b91a0d3cc621f84389a77050c0364c7f950631fc61a442f8b7210ba625c2b71f0910ae3558f1b1a2906ae66b8f8308563dac79881ab017a02ec69d85f70be616142cd8c4b05623cec7b0cc4f1a493cee69286690cd6185c05e866508de3d8469a4c4f80b23cea625cc4b189e06f46824d3b9aaa3d44215809f1ed63e6c7c18f310356016405586bd0f6e1c1465a8cf104a631c414482d0989719a40e3842b017a02ec62585f31a753d9e0a28f669897071c2158669189634ee04f83a49a5b3ddc696846f1a75312e6258f9f05123e8a7d2c6bd01553e8e2158c7104a633c2357c6af0f4e3e8638482d89f3f10ac7cecf6b1969312e2158f6b196a19a4335842b0c2e3dac62582a708a217e4156842b017a02ec2fb859b1f063dac79881ab00b2349469a846f05ad312e0e3866918960e927cdcf8b056232927cbc1ef187d3bc60558ef105b13d267a482bd057e320a7a4cc9d0576341a215c42b0376070c7c04eff8156315635e87b70d5601ba620c5b9156110ae2158c12987f3bfc11d442b88560dfc0958f8303a60712215c42b1f2e074c6204c39855e02f405d85f70be616142fc823b1d4a0b62215c0bb02563e5c61c842b18aa0abc61f4c55817a02ec02c8667187e03347cd8c550bee17cc2c285f905b21c243d386f1047631147a44f9b8ba6001a3d0c7bb0f42187a61ccf9703a630e27cbcf97028a032c0d581cc9f1f01647c74f998d261c227cbc6e50f4e1abc7cac1451f27032c7c8c05900e53e3e018806a9f1b16142fb4f8b856e0ab46614f898b3617da7c3c059006601b27c2c2bf19793d8624d84389e933d8461d4f0d80b21b543af86f5047200340018f0c8dab016435886d51e9132ce659823c9f0706e40e08f818cd20e927bfccc30632300a78ac01301563c5434a46c58d8a09bc37ec75f0df91b860da807d0dc13df60fb82a69ef703ac379472f8e421cba370c38902ee1c7c3af86e09e2f0da40558f1702ed3de6650836919853dd61ee8e908d331a640e64f7387022a2a073c0e702613dbe03f826e9ed7199c7af4f6780b2032c0d781cd02623d043724f6583b2068a7afc1fd05820a127a9c4af1dc93d0e75a852c98371f043abc7bb0ead1eb63d787ac97c71b140554ac98ea21da43e347438f761d0a541cc1b1ea630c45418d049513330c33286690cce0e940dc818d0322008c0768bbb17c601ec0648035010e1adc3dc870705a20aac156828519492a0e69c86650c6618ac334866b0cce3d7c7a183a1074a0d640dc818d0322008c15382a9050a094c11182c50b3e183c564838115222a0c5448f730b5639c2564c66715a22b0c56485ab1aa53d7e31b862b1eb30d041984f5786820cba7a1c6671e8626427a9c71d18613d0e1c0897e98370dec60d8f3f0cce0d2c1be89fe9e7f19a41d04f3983c20e9279ac2750df61be43d387b90de21c1c799cc451d4f1614612c2d90bf217b260dc2870cce3bec65c871d184230941ab839718ea3a9c48d8c1b17ea05145b74f258cce3c92796c66719723ca60e083949e4b0a0c140802301763b9a78dc03300dd3bf62d58e869d4f09646118289183934e60df8efc99730b2c003471d83823bf431b862b0cce001c1658b69072a1c7419947bd8f7e1ef43404c7f984216e46154c4b989619a43338007059631fc653cf43072931fe77d8c4b194e001c16586690cd60c4463f847f0be6098c207861698ff32e463f80d51a2234a623c8d409a2318cc3158d0b8b4617da65cc2ad055e31e263fcf5f05a21c243d386f119723bdc63f4cb99ebe31e4654823d0b1632e2675c00300dd339e06f8ce388f20302653c007059619a433383a7037a0e5438ec24b0e3a17ba64cc3b30025312e625800705960e5c63a8b69017a17cc2fc8c9504ae2fdc16d87090f4e1abc6098bf7189e016c5cb814500e531d633381c306460e5262dc0ed1e25312e64c8c5b000e0b2c1cb82351df618cc3158b6918ea02f406a80d10bee312c651c40f0b45326662d8007072e3bec5fb8c7585962da40e08f3118ea32d25b4c66716d11bce03181c30de532462f785f70bf2119c16b4c7585960abc02e8f2908ce17dc2f985850bf23a9c6224c5b800e0b2c33381ab16d11bce19181348bcb3cb402e86c30de602ac2f2823e95eb2bd47ba8bae988f0b0c3338281050e3ca25dbc0ab172332cc77b4b7b8f4e1bc25abc14302612bd614a828d18b51a6637286938f4e1aba167c05d1ecd001e003809d813e3252003c09d1aaa335c159809f0cca01741678f57085602fc16186931d5610f401283a91e26001c6048bff08e616447b540079e621994755805d0566328c6718c2503de11cc2c881b30476001c3788bb70d3211443608ceb01aa02aa349c2cf15ea339a167c2cf15ea02746aa8cd7013e19ac33486330c560d5c34982590c1e167c5ab8c0b171a34e42fe8589172225525abc2590cce) (ReplayFast.packedGroup 6 0x33747b58d0700fa016405586bf0f721b7435e87b70d5632d463ac36918e933760b8809d07f618ac31985a7090619a4335861319ae3554603c5ff1e9905c613a84830cd219ac7b1848304ea0d9c395817086cf19a43358f5c82e309d403e81ab00b205c47c580ab0d7a1afc36087b70f721e9c35586dd0de231d41b48c831f0a3bdc0398585062204fc2fb80b7025a04ec603417199ae05c474a82af190505c666b827500fa016405583291f520b147c68170865301f402c80ab0d7a1edc3828c791d4e3e1213ac2750652027c3958366968333f42dc8b4086cf09d47b58329013e341c03e805901561af435f87b70f721aac36e8cb506ce31d604e807d00b23e5a638c6650cce3de466e8ab10bae2aca194c275017e06ac3338c710e560ca479e4c7184ea02fc0d5866718e20e541908cf098e3027403e805918e23e2c05586bf0f721b747c18d0498e311f413a8f6b017e120c03e80590cd219ac6528ca1056202ac0b885851723185c2f7427587f6120c04e86330c5619a43358b910c26169c13a8c71036a35547a685ff18ea330a7a6c6651682177c59e4c7580b231f47a685911a3131c65c88275192a01f47c285911aa909d613a8d54972302fc0d580590cce2e44053872b192a335c1ca831118e23edc65a4c71817e199c142828103ce0a1c7914b91817e01f40d580590cce31d41ca8311192a335c15780ab172202fc3338c7105020a1c02c80ab0d821e9c3788ef31e9b06ac05f8667072a0c447a68c7c98e301646508c79055e02ac7c28c710d7931d603e8c951a0a0aec63a8f849a3f11e423f8d1e988319943338d25196a35547558369188234d27d3c3b3085d3e5e0be800100dd1cae0da8d0482e31b043d3872b0d7e1ee436e8c4704e605c467e4f4f88d63d3a659ccb301553e2615a8ef69e9f19942348f4e9f0b016405586bd0f6e1aac0378003187d3e0e1b4817a801f003c0bc4171836a027403e800f076605f41b481709ecf19a43358f6385963eba685c6330c560aac685432986520e527b0c66508791a76333869d15953d761648fae9e6b0b247c44f2780b23e9a169c2d31f2d3bfe79382829de30c647864e9585620aec63e4d3f8cd219ac16285f302ea185a15cc0590cce322465482c51ec505c61fd8cab1f463e1204ec66502e23a547558d251de23cd477f8d05013a06b469f409d9aaa027415c847300fa01640f78591187d3bfe79a807d036a0da477f4f35818a033c7c14eff9aaa0ae43328eab1a4a11cc02c80ab0d7a1edc35a8cd7189e3bfc6a0845108ea05cc5e34eff8cd219ac33384830bfe184c2ef8ace9de305c46aa86651d2a3aac692847300fa32d47b58c95057a16447bb8ef11a0a06d43328eab1ec13a567bb8d351d2a34140b880069de306ac02c86671ed60b0c77d8c95050a0e5414382bd03ce0c4411c86ed0f6e1c141688cd69d2b05c46aa847100fa06d402c8cd71d2a17f46a94e95857e3bc20b9c28d02e5127624e80c082e73cc40b94d15819a313a13ac2b3057a31f2137c09708c905ce016808882e301f40d580590cca05cc0b88eab08fa10e47d4843d1a4a10fc65a83a90772345401982751a8211445e380c5093e0aac1648cd7192a0a340f7826f00de1a4c37d449f88fa199421e80210857127c2f9427580fa0164067846b04ea0aac1658d05036a3bfa13ac46b019e17cc2fb85f90b0a123474a827282e305cc03e80591a6a05c423c827505560b2416582c519ae32546828cb5019a07bc0da8f5d1a4a10ac2148f348857016405586bd0f6e101c2154f5d88de30fc63ac58b1aa509d60b884791a6a05cc03e81ab00d2199c66b8175196a09d40da8f3d1a0a31d41ca832904c509d615680cd0bee161402c8ea51a4a3e2464a81ef188a30fc37884290f4e1bec13a4ea5819a11bc62741719a6a01f402c8d41019e11a40b880bf05560b2416582c519ae32546828cb503de06d47d5417182e23d9a62ac2d91d4a3bda623c46900b23d72139c05907fd05c669a8d41016611fc69283b318aa34140b88cb504e6311c79e4fb79dee1bb468c8c718f6e16143828bb79f6617ba139cd35076611a4067817300fa016463883ff0b0a17bc2fc8bb708d202ac35e86bf0f6e1ee439e86f904e531c669a8469019e01f402c872b0f4e1b040558bb7855a335a0b8c1ab0cce0e541888d41019e01f402c8f6b050a32540f381f718e200c403786ab0f6e1a440098171176d315623f8d25076602cc23480cf02e601f402c81b518aa32d415b80ab0d7a1afc36087b70f721e9c39e86f90e560ffc2c285ef0bf209ce246843f084e110422182731a2a2f1c143872898ab01643338f6b050a32540fb82bb18aa31c27dac0cd018a2eca7d8c28b04dd3eb639e848c9f5702ac61f86bd0b0a1edc2f687050bf20a2c16a4f678be619a43358616993306ac23c8c99018201940338d1082eb199c142801f02e932661bf866901be0e9224fc665093e10e20bac66b0cce0a0414280c103ee3eaa0b9c17302ea3eb47b380b7059632646824f67982606ac3338fb11a0a0e541888f671a7d3ece2fc82d89f63199c1b48c99196a007c1424fad82ea05cc0318c991a0a0b2c623cc7519e12ede6a0807d08d2311c65a82b5176d311e6a0846900fa311c66b4c9980fa06ac335866706d232d47b582c505023ea41428c951a6a079c0fb82bb18e2))) (q (q (ReplayFast.packedGroup 6 0x19b4332866702f6063400e80ed013a0d9c16480c10d6b037c06d81a8813b00340bd8d390d6a0b3c3328667035606340768e95013a0b140548b919916302c5f48b578632050c78646b5800205d2167c0cb019a30147da40a9876611bc0408e9500b202ac35e86bf0d821edc3dc87a70d561a5437880a9192a199433381ab031a03b40708d3900b207bc009802f179e0c6477b40a98cca199c0d5818d01da34e45eb8bff015231e20bdc00d0002308c61582b1010205ec16485f70b0a05d4752417b8002308c0008c1f013a0b1461081ef08de020415880cd00b205d40558c3f0d7a16143db85ed0e0a3eca04ec3fb1a21003600081ab00b2199433380bf08ce11e423f800d02ea027469c818d004603b41428b4102f6346c6048be701021ad20bdc667017e19940d5809d031a008c1428b4101da34e4000817508f20b3c2c2817a96833e2c7cd8ca082f705ec6578d31199e01fc75242cf8cd219ac5c840a982860b3a04ec00102ea11e4006847f08ce02cc05f8059184630ac6168c2905620204054809d087e11042218585184e2e840268099050e3242434c059183232f464e81b706323c2443446d38cca199c0d5818d01da038469c80011506016404084710b7231e45eb8bff02860c6409886d30f261b0c05580cb018a30ec0c88bae9677000463f486980b230645f9849f193905ee0678467017e016404e817b18162fa4398c07f0d6b00bc0a18eee8d3f06dc60c8c0b0bcb16e45ff449f86322d5a228cd390cce02fc33281ab031a008c14280ed01c2033c0008175189601646aa8cb5192a304c5f8807f03de0c640a185e4885f0aec63c442d805e34ea194cf190d5505ee00081ab0cca199c6158cab1eaa06320bac1b7182634e461840a98102016404e80ab0b0a1af42f787b70bf23eb204ec05901021a7c62340019eee0002006c0cf019a333a000c00d000e003400084670356199c16583950bee17cc18885f902ea092c0548cd7192a016462a400d80020274332866702f600346828369156217846aa400d8002119c0d5800d06523cd4164849f193233ec2378cfc865334143338665013a05ec1b48869035619a464a8329149a0c641d08c1306ae04ea194c6370c563d5a006c00d1a8105ee000817b1ea2355213ac347065d05ee0008175835632d4007c4671a7d0006000800f000d05ce75585a6801f000400681ab0cce0b2c1ca800f02e611e42fb824b001e32520b9cc8d1a520d9a007ccd7001e0ab40d580010cce0b2c1ca8311001a016477b86ed0f6e1c1416c85f91a5217ca007ccd70356003400082cb001e11e40ba8cb4801f06ac3338395062201646578f6b1df60a14646828703ce0abc791400199ae027403e80590cca1cac0008f6b1f3602ac35f87b90dba1cc40bd842d02e609d46aa8cfb1d5633f4007842e84eb1cac13a4173885a05ec006872b00fa016466b80011ed63e6c05586bf0f721cc435e87b70d6a027433283291a0235547d38cfd08a211d40b98bba865310b4395807d00b2335c0008f6b1f360ca2216cf9d000105ee006872b00fa016466b80011ed63e6c05586bf0f721b74164817b085a340423c85f71e6a16146278cfa885b027413ac07d1f0505ee1648f6b195e11e42fb8f350b0a313c65440018e5605ec000417d85060a1c16b417b8e5601f402c817b02fa3e2c05586bd0f6e1aac13a842d19f6101c78d8cf8885b01f402c832981561afc3dc86dd013a3e0a13ac00d0e5601f402c817d1f1602ac35e87b70e0a05ec68f8cd7191a07bc7938c2482fb0034395817b1a3e06ac0be8d3f194905f6006872b02f6347c66b82b1167505ee0bd817d1f16335c04e807d00b202ac35f87b90dba09d47c18c8284eb1b043d386f10d7a1edc382847900b23cca0becf8b001a01f402c8c8d1a0207bc0da8c3f0b1635120bdc3fb19ae05ec23c8fa31a1632940da832882f7335c0068667191a32bc68082bb058a0a040da817a82eb0b0c0ba400d9e9e003204fc665174500360068007090619a4335800d0c26027c04e8cd702fa1cac13a42b98bfe0b6213ac00d00033d2403e805901561af43db86ab00de01f402c80ab0d7e1ee436e809d000205e20becf6b02fa19946aa8cfb194a17fc7558b4082fb3dac006809f013a31020bdc28700fa05c602c8ef2801b027c241800d1ece11fc692400d813e120c04e807d00b205c40bd8f6b06ce3e6c23f872b19f632a405583690d7e1ee436e86f902fa00347d8417b8e56027c241817104ea027403e81ab00b2199415c8cfb19063aac69f82af19fa329405581ef0d7e3c9c3dc85f70bda1b7439880b10bf20b5c143828d05122eec632804b013210fc216826902f50ae624186690cd6185c15c4b3b865206ac69f42b980fa0164241809f02e20ac405586bf0f721b7435e87b70d5631d404f848302e209d42f982c5065109d603e8059017e11fc3958c8919f60aec05586bd0d821edc3d387050de209d42c28bb684eb322402c8c45057105c603e81ab0cd219ac6618cc7036a11fc69f8f35194231f474a81ef1e4e185c2f6409f8906027433286330c5619a433583fb02e2184c13a809f1aaa169c6038f4d18fa16442eb8b3a84eb1cac0b88cdd1ed6341c04e84830cd219ac3098c7104ea01f402c866501561af435f87b70f721cf43988ea71aaa32942ff8fa7091a3cc467e4ea782e2) (ReplayFast.packedGroup 6 0x1ba63ce878a8dcf1e7439c46dd8f3a1dc234dc7bf0d351b563df87848da71efc3bb46d18e421e0a362c75f0f010b9e3c982e68d871e4c37346958f721a52360c7b90e4d1afe3dc86e88c3f1e9430f469b8f3e187a173c70d05cd004e34d80128d2b1a5400946918d22004a035c0cb00b201aa35ec05d1f1103860d680e08d7732e45b4465b8c92196a35cc6851d95198632086608cc71904331457d8c8615f2186c64706190946032825086e7199c1b944d98c8a1362287c6650a1d144633285108a271994289450d8cca143209ac063026904ee031813a827b018c09e413980c604e209bc063026d15ee321857a8b07190c2c1457f8c8615fa2c0c6430b01137e32284de89b7191426d44d78c8a135a26ec64509b90c2e323830a861f191c18743098c8e0c2232ec6410cb9197e320865e86eb199c1ba43718cce0dc20a9c1531ef51ade3238ea08d6b019473a400180022dfa34fc00116f11a760008b748c4700045b845e580022db224fc00116dd123e0008b9a88e30b2c67144518dca07320aac0630376055409a406b8d3201aa221c1bb00c6054478840e180fa0382217c5cf054910b615880d105a110a663186f881cf06d402e831901cd01ce0668072880b019c20242cf8ebe1c7a11dc673074102ae24d845a81173bdc1348f2a801b3cfc0558d39000200345c68cfd1996302c12b82591d2a016c6458c6b063207a411c86f50ebe1aec7c08191178200ee03d80c9052a00dc043400d82de2a0c69c86370c5619ac040809f04ae096419b82cf1f020644154818f1e4a003411d803b15ea2a240408665036e022c7798429192a0c644bc408b8c66188c335857d01aa03245d58bc517962e9c18c841512fa15ac5de403b801a19ac15482cf0c6e18ac19b80810cca31f45ed8bb318be32847bf803b052207a411c89790dea109c3af86bb011508ee1678bfd1806305c5fd8b9f179e2bd40f480c9006a021c35c86b70f4e1ee437586f10e0e084411d85a905a910ae071814102610d9e0008b8285a719b43118635082a04a420c84d6859f016c02e8bfc815702ac334809f04ae0e82140c1bb018102ae61880ab1a0907be16285f68357180424740ab8cd20e840558c951aaa335c319862b0cd219ac1a0860f0b3e354c2fe85891ee61a720b8c05d047502ae0d5866b01560b14319862b0cd202f42fb81710be506ae33580ab058a199c140828503ee0aa47c080d9003e030404ec47f08f218cc31586690cd6185c04e417b80ba30e20b8c09f1946185a055cd350c6618ac335817108f23e0406f8cb5035602ac04f804102f63cfa055c3691d2a06d403e86650cd6199c1538bc7051a03244c48803132210a464a80ab03de1b120d5c00116fe1064669417b84b2103c15285a30132126c2f641758d8602aa0b8cc951f02017474a81b502e232d41b48d4108d201f466b80d501561afc3dc86dd033603845f841718cda19ac1538461196a0da45e38d410cce110c4c2828d19ad03860728176815313e42a2409f80022e5a04ec5a30bdd003600682b7056a320a006c42f19490006000871d02f5000668280010356003404e8f6b1682027c0ba86650356016433380a902f60634167802501da10f421d846708ea10fc66b80e102e202ac0bec07f196905c635e87b70e7a35042ff848c81c3016465e8c190e622fca054cd3902f5027e032847d059210ac1b3409d800205d474a8665001a3aac21280010356199c04e809f185232240668d39031a03b45ab409d801a3a5404e86650356199c054818d004a10f422884751a8102a674a809d084a000402c8c351846307c6868473019a3e1468c8009047502763328eab000206ac02c847d1f523d8401283b91dce309c6118c29183e308401980cd00de1aac3db86ed188a162c619400d80022a0c006809d1ed62cec69c869f1a6a003404e8f6b1676199433381ab031a03b41678d391896016404080a902e202aa054c00115063dac05480590d7a1edc35580e10b7210b45eb40e18d7a1edc3558059085a2fca04ec00102ea003404e8f4902fa199433381ab031a03b41678d39172200347a4809d02fa0b4c070817188e23552070cf250102199433381ab031a03b407082cf1a72016405586c10f4e1b4424f808102e1127e02c8c0317b6127c63e42d38cca199c0d5818d01da038469c86d310d105f60008c351676308c6158c29183e02042388175019a000454180590cce02ac35e86c10f6e1e9c35587050de20b4c5fa8319196608e42ea81e702f90b4e066866705a6008c77f42d380ce000402c82d31f1e01ac60e802b006607dc01483b7184d0b4e0d5806700b204fc09a831119d608e204ec00d013a3dac0008a831a6a32d42dc8d548153179460c409d800205d464a800d1e92027416982cf07f634b40548cd71e4a05c6143817085a7020469a40a9813a0b3c1fd8d2d00b202a465a8d5500fe0b4a04ec3fb1a5a000461a8c2b183e05d42c8808100023454611400d800206ac3328667001a027436a806506ce0b2479a8c29031a030407686b48dab00040ba8c95001a02740bd8d3903560b3c3328667031a00740768ba3058a009474a8ba116ae101402c8585188a1bd46098bf10ebe0c640a186d4974706ac334866b0be6030435a861696af30245ab8be68d6b19b435a4ba197ae2d5c5ff417b800230c204ec00d0356)) (q (ReplayFast.packedGroup 6 0x1bac0ef88cd010201ec5db844b116a0f2c1e7889509ee21ce25b84d6902f077c466881706fa0dec4208873069e061c1758c458e721ada609cc130a3619946224c138a3619940ef88cd0c82304c46586850cf617246414c138a3619940ef88cd0c82304c620c6890cf5304e6208c13116a2edc6448882982731040ef88cd010201ec65088951912220c609844b102e0f3c2e688c2994313b45ed4c41810201fc39986d5188131160ef88cd0c82020403d8685188a19ea64ec1e10a7d32662b68c958e3e1e22648c6850cf532362e2861681b7036c04c4c8b9d9618b42be4c898b9e320e609881698171d6c373844a97b7145c25b84d883bf30640ef88c30f0e2eca5ebc7430eda15b430c84c6979f12b43e6c743098d077e040807f0cae1eac3c381df116a1f343458c4e8f9b1f3432b87ab0eae077c45a8bdb1816220c5e7878718e2190c33d4bcf80fa02043328bd7114a0fc45e74c7f896e1372605c6570f561e1c6058c71810201fc2e28c4e9817195c3d5875703be22d45ed871d0c861f34040807b08960f2c5bc8bd780fa020431a866509ba2f5a0efc6570f561e1c0ef83cb18e215ec2a38c0a98fb0bac1864c1386fa0dec420887305d6061c18581a3072e0dca0efc0810cae1eac3ab87cd03be22543c3874300fe304c2634c79830e069a0efc07d0102077c28488a50a2e0fac26e4c758d1a183a638c08100fe172c2e28883119623245db8c6b987216fa632c227061d318e345867a98bf1a2c2508544989f31044654c4b894214f2613c6e90b812ff61f885808f9b309c5fe88a50f9a22d407f8521189e21041bc88730cce1a3c33d86451895309e61388cb18be205c1be8c4f1081317e040807f0b9a232446185bf0b5e1e243d68652989f2ff445280ff024a312e6128894984f2ff4452807d01022e0c2e4878d102e1bd41be8b7518952ff6040807b184e2ff44658c458b8a2e0c2e385c911861e3444188170dd6313a613cc450f9a22d462f88730a2a309a62fc5150cca0de4420868f18ab191c33d4bfd988a1f3445a8515010201fc46485bf0f121eb428786530b5e230c2e68bfd102d313e225837d079e312e42081251129311607f84ab096e3b9444a4c41919216fe2eb85be987f07841d14c3b8a36309a61cc6d50e6530ce3ab8c318ec614aa3e6c7cd185b3adc32b4c27830e143a60bc3eb1d651f3660b889501fe1f3403e8081184e194c3d587a90f661c443ab87871cf21be40ef85090d0214b4452837f038e145c0898125024621041bc8873030e0694289837506e60b7431d82f7060600a41be82090772205c464829f174e16044614c278906195c3d587a90f0e39e433e85d30bf6232c5c1868d0c19077e03e8081095612dc0ef4c2580fa02045ba8c23895e3b643ac4c0b810201fc6054c1d8d1a0e9a60bcc1718331eac32b4c1781fe020403f87430f0e1324609c619181717044644c098d1a19ea603c12309b930162af855d0051300e241852a97ff020403f85be83bf142c45241d583be07540604bfd86f6061c4394bfb824a0c325fac11b09b12fce113830897e311242fd85be97d313ac29d4be780fa0204258850a97b701f404085150a3a2f5e4528bcf96ea22525e5c15b03452f1e373875a978b0bac1b846b989e21ae25dec5cb177723245d388c2976f020403d8ba097672e9c4644bab86961ada5d3c08100fe2dfa5d1c7ad0f112e862438448973f3b4c5cdcb8d0eb12e5e28d867a9723071c1d14b8d8f5a195a253c4a701812e0e040807f0b8a230c4648b7f8a9617025bcc68f0cf52dd6257850a8e5b0b0c1b78f28801301743968f6d1e0e3dc4004817081b303640604b7187662dbe1ff832900dd2db60198b69819a01ba5abc52103512d0601983ff065201b259dc5cf08c5150e27c853d8a8619cc29e406b836201aa57ac1b7063204c2544c5650c7d0f0e292867a87830f0c1e0863e950701fc15b8f1690d33c2c0b848038e4e1efe3ac85048f770ba4184428180c60a023dcc38f01811ede075813c88e3070c03184708f5f05c400883fe8f4f00cc03547a58d5601ba11fcf0f047d1e8e75180128f3f0a8433d46af8d5e3e422fac2cb0be91e7633883a68f27008c119478b822208540144785873219ea3c1c1fb04651e06018806e8eff0eac1ff447788ee10123bcc4a10c2d1dde24d86168ee3008c07a830b04651dbe1f385cb1d8215ea3aec6f10c3d1bee349806c8def0a34156807f0ea2000c37b43bd8d9a01b21ddc3bd077618fa138c0cd055a00c414481eb04e21d7437d47698d0a3a5a3b3c39b0cf50cd637c852a865b0cb431883348ebf3da41ff475d8d2601ba039c05900e5022e02e808a8def0ab437b475180f63d1a3a7c05d187d0b4e02182d28e93017c68c473b85620b6239cc6671d5d10ae0d7842a813b02fc04e427388d609ca39ac6411d3501be02c806e80e30164038406d80b201b20bbc07d02ed08e602e8238811301ec044427180fe09c20bcc07d02f10ffe02f83fe810f01ec043423f80ba08fa11ec05d047904c602d81308e63121c22347278f5e1e8a391c7af0ef11c863d7874e8e371ebc38d471f8f5e1dba38ec7bb0e691c563d3877e8d971e9c365470d8f6e3e92348c7b70d211c1639187148e071c8c38146db8e461b6a37cc7690ecd1bd63b4875c8de31da43a846ed8ed21d22375c7690e75) (q (ReplayFast.packedGroup 6 0xf2c3c487ad096e135c2788657109d18562758840853719c403e808100f601fc37f884b0b92171c2e28801108e20b441e8ba70f1e1e3438186eb05360dec224844b104e120c2b586151c52379c23e818708711bfe040807f108e16fc37f88470f0e1e5c2eb86048dff211c338808100f601fc7f1883d0b9a172c400882d0dfe0a6c104870103be3c942d6878d109e1bac1ac8bb70e6a20e2380c5cb105a020403d807f0ab615fc1e58c6b08951bfe040807b00fe1bfc38086d50dd62fc27f1c5a90b5e077c7ef884e9fc3135c3178eca9fbf192479e4841896e21027eecba30cad3f6e31d85a29fb3071c298406b828e00bc0354fd785d60dca3dbc13b0f6e05b27eac47d058a17c23a4cb6f0e913f4e2d785ad15813f461e78d069f9f12b42734fcd8a3a13627e5c4b70a1d3f262b180289f8f28fc7e2c379158d3f0e776867c9f830ddc1ca4ebf83fa3afa675c20305091bce07986f28bdf00bc67541f583ea09422f6c5ed017e17ba7dfc5491ea93dce2c88f729f7b1a1c33d4fbb8a4e06a27dcc4af098d1f3625787cc9edf1aa433e4d198dde08e237ecf6f0dfa34627dbc34710b114d629b85350cf51bee37d86e49f6b18e426e4e8f9d1e315e29384dc81130a5404442b5856a315a7d9c7bd0ca93ec638582d09eef061c7bb4faf86f221ea7d6c1f303e21a6a7d5c6530d361ea27d3c55b0af93bc615d8ef08b4b1a347a845a18b4a18b42d04eef805a3bba7d2c61d09c53d567aa865884df173c1374f9d8df214b25b7c01100062dba7cdc1c702c93e6632583451ded3e5e2e6867a9b63041c266442180ce01842104b4187562d026d0cf9905a936661bf83369af701846bd4d61828235826b8cd71028a051c6cc4d719b42050c6d84d5f80c601846b48d5f1ae139c61ac8e5c9abf05046af4e5d80ca01841314e5b9ce2396c2c48e5c9ce3162c2c88e709f1f17647344f8d8d020cd619a87c69f17146c0c381a29f133dfc76147df86f21f7a7c2c5cd0b053e0e03380651f03156c2d14f7f8e961d82764c4ad1ef63b247614f7b820e2eca3a4c74902e13de631c863d040d3dde17883729ee70af40b84f69872e0dc27b3c3c70c7d05460a881368c23184433886149d33191c74c4f6388fa0f1c21b4f5d8dd21d6a7abc34107453d563d5876d0ad93d46333867a88ef16bc32a4423883e11dc2114f4f89e21a9a30dc61b06053d362a5856c9e9314842a0433d867a3b727a3c5af1e8e1b742b7861b0caa3b8677083029e8f1ec432a4f45837a33e265accb50c323cfe2dd8f030cf932d665a85049e7b0d6477b4f358cf23cce0d281a300920262798c55b0af53cae37587729e53175c64cc54b193216ea793c2ef022a0c32792c5d50aa216ea791c5cf012e0a9a78dc3dd07de00a278bc6491ded3c4610f82a29e1f087c187465f8d1213d432f486990d201ba786ce171b260a347114f098e961392783c0ff09913bfe27e865e9df704b46e74ef78d121972772c7a308553b660f283a69d6f39e433f4eb38c3e3abe37684c69d4f1bb430f4ea5884e39ca751c74b1d853a8629384609d3713ac26b4e958cf20a9a73ac54b0add355631d830c9aa7109c2824d45895e13226a0c4270b8134fe25b85129a7719e40d24d35805a2dc62378b708d431a843e147b5863a080632b82010f6934c60ec83a29a5b175c7284d298e4e1f0a366c6cd0261349630c84e28407080c102863e9a3f39cc68dc7570ec614b268cc07f055a2f8a68ac05d03d21a42688c1bd01811ef63de87a89a1b12bc2834d0b9d0a1952683c54b0ae5341630286a30f6134063d58743099133f660d850699f7013c0944cf985860302675c0cd00d9338e2e6809888b3116406d4cdd8d2a1ab266bc56119a7193431f4429855a0b442148f6e999f11cc2c383fe99973d1416a4cc7837e03cc09e4cc38b7a32f61bf826706e132d637a87c71967175c33e4caf87160bc41b84cab8bc219f2654c3811dc5329629380970351328e27c853e994311042954c8997661d04638ce790cf9313e4fc837d13152e461bf8b909827230c5d9837f0e860e8c3b18bbd838e14b25ddc5490add2ece25684c8918712b44614b838d0214b4466c6f90f8d230e34084c9116b1d143e148a58d120e9a331c3590cc5225610f830890c304644304883823e21861a6830a9083147426b48178d0a1972276c5d70cfd077e40b88b50a42077c466868709da327240bc4ed102e22940ef88cd00fa020403f85090eb21d6c3a286e70dd2210444a84af110621844618b830d0a313a5c1c1df119a3b2c31688cb8af60f2c263488397062ef44658bb711052186040807d102e2294284875b0dd22eca420c08100fa205c45285090eb61ba42768525177631c41f587f589ae13ee31c857a89db205c45281df119a01f4040868909da22d428487590dea1d5c39087c70ec614b40e384fb112a13d43fa84b10d023b0c1bf8861068a0e8a27dc08100fa14243ab87630a5a1d6439084af184a077c46684e50282304a276c1df119a205c452868900fa02040f084fb09da1fd444a8b75184a1bd408387c710821a041a7837f0745304e27e87f4902f077c46686410cca146c40b8c40919312dc35348179826232c3388817118631c437488c90f8a175c0ef88cd06b20e84641c37f0cfd205e60988cb0a36020403f88170b9e232444185bf0f1a) (ReplayFast.packedGroup 6 0xe2c1b9506f8c9a1b52410c023004a2082836c5ab0ca541ae12585a2a0d30f1c1dc857aa0cf11d423e8612a0cb3c6c2bd5063897e062c287506188ea10da37bc3cf0ded11ee1e78eb0877f0efc23d8436a0bf18f41b94fe38cce146c7f1505d84460a9282dc3c501f63a7c21e50598a46113c23a84d7097212dc21e50578f561d5c7395055822600a2829c12d0f69414621e847508c93ad62968eb50ca5413e2eb8fc2a09b148c1f98c06a0970d0419650498046009414280bf0879411e0ec8ca4a08b0de455d5027817602f481350438d1e078424c8f48a083009400d8128a07f1ba45bf503d85be0c0a81dc097196940c60109030a07308241544fbd8c823ef281bc1071ea5405680a8a4a984f309c51f41d783ae04a281ac17f034940ce3338c098c863022818c0b9087940be06f81a4a05b126c1374fab8aa23eaa815c6ed0ee540a610281f70af9409e14280270879402e50a900b143940967ee8f24a0472e6c7fe4eed8b5a3bb480650218b5a194a80fc3e71e6140762ec85ad1cf9406e30e84c8a03316bc302501788fa17ca80acbe71459309e6138ffca0270dfc0b78372a013156c8044c2398463ff2808c787201f1e5c301500d8bb219f2805cbe7143d401e8038b22a01319242ce50078bb22c72802c5d70bbe2d32801c5d70bbe2c7a800c5d70bbe290a7ffc7570a093ff625785049ff312bc7fc8b749ff712bc2828ff99d9a131a648c64119213fde2848c278a96309c3ad47b78f6e05aa7fac107123531063208c409fc7061c7f145c38aa2177c2e14ff38bae16bc7e14ff183ee16027f7c49909ee14ea7f6c3e70b013fae2eb8e7c9fd30fa42324fe78b7e175c7f2c6e90f8a19fa7f1c50f0c4e30227dfc22f0b013ea624d83e708393c162ec867e9d37162c7e14e8b86860cb2714c2230b05325664a856e9bcf1eac3294cb584460aa2632cba30b7d30d63768bb2985710342d04c29838e30861bf83a4983f0b142f94bf18df21e323c5c2250f152a0e0da8a828ee303ac3b8475181921d4237bc5ab1f7d0ae606a82b88113032437b4037806e02225f3c5d7196900d601a80868ef31a2c3bc47778b8e1dda068c0d10e752ede28e8e9a8c2b146c30a47358a2e1cd2137c52704dd05460dd81508cbf0d6c32f48b18b522eea454c34b18c910ae02d842a8e6701f4332808118563aac614807f18423dac60f8fa9186a18cc31587329133018404f433d82320cf244bc2c11d15224639b8827013121fe0258232908307741d2482d88ea11f430848278032006c410c27f017e10da40fc5910e9118560c3851088930a6c2248614902b19e4406c1870a1e18f41bb480b8cf219c45f44737816202cc13f8027086d1cce2c885a703bd18561be87330c2a19e403e808100f61cdc40f85c5102a2e9c3c4878d0f5a1bac37a844b0a120f2c1e7880d101612dc26b84f10cae208239bc6150cf201f4040807b0b9a17244638ba70f121e343d686eb0dea112c28483cb079e22a444c84b709ae13c432b88d88e67233c2e4881c8e07121c2954477810239cc45344498536112430a870311722edc39b87330e8a39e43aa8813105a11dc4138679030e143c31e837310730dfc34044778cf201f40408477112e0f3c5ba88a7030e143c25584c6905b112430a8bb710261ccc3aa867900fa020439a8509114d209e1be807d01021424406481386f221d23fbc67107491c0e14d86790ce2327422484eb112e13dc27c88d50fee1bfe3528f7a8a17207423bc5cd1189112630a86790ce201f4040807b06fa204c2e6878f0f121e343d686eb0dea2edc22584490796120c41383cf0e06224423b84d7095612dc28588a088ef1bfc23b88c0902719e4338808100f601fc2df878d0dd62edc224881309063c12413c8b1100f07847a44735830e3f2a381c6790ce23c1237fc4f711620f3c27888908c2b18542e685cb0e05185630a88810b9e0df440a46158c2a1bfc39a85c710030df440f47358dfe1c0e1be88068dff17242e788888c2b0df430a85cf110a2e9c3c487ad0e8a1bfc23b888a8dff198c27884fd10fe3dec3f146158ce2201c40e8ba70f121e343d687450dea185423b88208dab0bc419746158c2a202c7bd87d306bb13f41ae8e968c2b01f40408f4f095612dc285880c85371bfc425829b104e20f430a882d0b9e20044238ba70a961e247f18be68c2b1854413883d010201ec22487330daa1c0a30ac827107a1cd437f884b010201ec5f8882d090e20e442086e708960f2c1e7861510612fc614d86ff109618042e78801108e2e9c2a5878917cf0a4c38f856e90831ec414d86ff1096180424186790ce22102413c6ff10960a6c33c8671010201ec2e58847105a209c3c4878d0f5a1bac5db84491072120c30088418a7613dc329884e904f1bfc425878f810201fc2df47358dfe212c14d808100f601fc41a8735105a1e3c3ad86e7089217fc37488268f1f2f9c41a47358f1e20e441a8735106213ac33c8671093214ea39ac07d01022dd43ad86e90e6a01f40408b750eb61ba437386ff10960a6c03d807f089217fc413ce89108d1e3e41a80810f1e1d6c739478f8dfe212c37386e9176e1cd641685cb107a1c0e5d388468e032e6c73946ff81021714423883d174e1e3437a86ff1ce620d237fc679108e171441e8ba70f1a1bac040807b0b8e20b422583cf1062))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1e1b88ec70c7d115639a8454a03f17142bd4fe1877210da7ddc42717ce0df44ee4f4b8c86199c17b855f0c7d390e2788fe0998730cc739481b80b63d2a22ac3eb08a91bf62a885df198619fa22ac81b0dfa1494333845506fa26ec4df8c411922172c87a445590361bf422a901f06fa43e47218fbb0bae2f9c21389a51e8a25d425882df0cfa1f043e187a10e421544761899f11be192432f4fbb9346277421386890cb63eea721c5250cce172c72187611cf232cc62089dca1f30df44ed90f789e2198a721cc031d79206e22a86fd203e206c721837d137643d64de899921df175c863c487066b0cd433e4e43a1de390c7ffc5d71edd390e1be89a3084e3eec72190c70ba619f479f87c10c323ffa863c55b0afe195c12987ad218e167a877c37d13b2268485bc487185938e6292811b09e6137a222ce431c7211146c850a78ce2012c42080989d7717642d68ebaa0cf046c83350858c9a092c2ad859e9037115480f85250b96206c231503386fa26f240dc81b06fa195c3d48e79213e19f42eb8f8f13a9206e04985cb06fa206c408857a9d5b171429284630af6160c31c863b1d5a1ce2648c5c519211bf637e90949dc30e2c17883370daa0d0c09b48118a4a18e42af855d20aa137237ed0ab0dfa407c408837d138e266c744c42717cd20467a7837d0d122722407c57b210a160a3ccc4fb09b91bf61f5901f08aa14941be89c70f32266c21385d7101e20441af8e8912f60b7c37e85ad1386156c2bf82090452085c73b84dd01fe3b8432b4e89995e099c7ee8e888f33172c75e848320662e343cc5033a0663cc44e1508fa0e20e2c0c8839e9a0b341432a50338bb216b4301501f8a4a1714819445585fa11527c7c5cb203d3d3e32185cb2145115622a8815084a1cd4755837d1e9e3e3c21c847d20123eec85f89b89f772f9c85f89d49e9f0df47a7873508aa20547dd89bd0bae3e3c21c899908ea11f42438e689f7710945f3870113b93e3e2e583f1078e15ea7a7c73508aa2054212837d136a2f9c4e34cab883a224612a85a08dfb175c32a8e7d0f561ec43d48385070e1e1c3518e790b7e16ec30286031956156406a86fc878f18e41e340d98a36069c0d188910862036272bc0ff1cab071c0d14455902a395c7a790ab20f2115485383c5077230ec21c90ef08ea0df44e689a1090e0f3c72a44559e9e41e4333852706fa206c22a8187101a10c42878ec50c7a0dcc1c78cf888ab0df429384251f1e276c620908f08aa03fc0838fbb03b223aa853c43b0a3620844064e579e9e395c818c51b101a20842e5808e9caf20547a784251d5642ac81890a7087210ec05f847508fa009c13f8caf21de41e485b848706fa26ec4ed897f095e3ff480482df1cae39a43ac89d30b1a1c9a853c6430cce172c293867b084a1a2459290a7168540c67a784251f1f0df44d7902313753d3e39a88150cce40c47c78f4f0ba242942928c409e9f40c487a8f4f214943d621290ed0c5e12ac1be89db1e8a197c282897f11d643ce3ac87211d8543c609683591b9d3e3e7c783f121d30ee421d4f8fa15643a421c847508fa43bc1be89a113b63f7c2438f8f13a543be1be89d8a1db0df44dd50e98a4643a426b837d09e2276a875c7210eb143a62e584faa1b305bc8385057a0ae1962818c42506fa1c044dd43c78a460fc426e85cb206218ec2af83c7105a10f4076847521b1439e2e38c90a1cb174c30750e38b923d42870c5c72145437e0b7837f0d02306c28450dd8c9a158c31f50db9d7e0dc286cc523209a00a41dc84651d5b065426e482d86ee3ab41b94815a1aa205486b882ca18f18c486350d78c8a171c29185a49e873d0c32b50d58e6a2052405c4a11015434e2af82170af943462e28f30a19f0f2c68350cd89e61362865c517096e014c864c04f09b9431e3ac87c30a12404e8098680a18b177c7f2907a9fe33fc413f50c3a17e286a860c0c104fe0e3c1b850698b8a41a421d4d0b9a163d3285fd07b1e06427a85ecf4d1d5f3abc3b950bb879e3fe285cc37d11cd42de1be89a0a16b11d4308506783b206a240ac81520ce171c416c82d087142ce3d58743099942c608384c89fe3157c7f850af9ffa1bd43ab87c70ec642b633e86130a5542ae1be89c4a15326ec1be8a28a14f408c852c37d13b5428e3338e8ca1431f1c84fc5df0cf9419e40a9066a13b0b7c30f509b86fa26fa84cc2df212f1e8460c509586fa26d2849c3cf17ad26de1be89b6a0df092c8375067a0ce42463468776a11f109461189baa11b3ff44df508b8c4218942ce508985ba0dda833c68d1fc7419c21c48159fc617242e38814a10f099c5bf5063895a1a6a7a2c2f1195e0e2c32583451d7e0cba14cc3cf05313bf627e8662902b19e441088148da71b4c3d443f58a923bf2047c51920c610c40c3880d0a1e18e431e873906e61604161845307ea09fc0d2808f003e3d12842c63b0e71420e3268332a0d71934835508193b6075e1be8a48811f023c0d281d7034d41fe34283488c1b126c30643498c960d2432e4f2b88963cac2b946138906174c309507d8c623cf2406c51b10193d9e1e28f66a0f715442ef85ba904f174c63a48219042209c4488187034a069c0ec8128a0f30df44d7507786fa26aa14cc7890f1a1c7c3758fd10532112a83ac51b030e3d44313850ea0e711f4060507185e2) (ReplayFast.packedGroup 6 0x8c609082310619031e10e82fd04fe031a52bc1292209031e10e82fd17363e641be80c7135e25fc77e8ec911d5031e1be8a57043a0bf45cd8f991dfa031c4708977134e42be21390a7896243cc73940c79f3242842138035895e3e645f38ffd217e1d64390803513023b0c47640358d123d3c32885670cce41a46488ead1cc206640cb81930b6236546d58df30efa031c7ad8034a14325e476488e2a0fb0d6460e4a57843a0bf45cd86891e9e3e641be899712ea3b2477e88de9243295c22a8920a0634414811c04d034d3f7612985a29f771bd48504f6987de15fa5e5c16117953ab62e2907d202931c663887949cab087413f4b9b843a09fc04746a581fe068a13fc1870a3640c4288417784ce16f2047c08f02ee1a945038a23145a28a413f90ef145509fe4198a290c86171440485a503262e6c51390d107de0f7413f90f906e232861bf8ee297371a342ef8c2111971aa433f46a582ee1a94524808f1426109c10e8a21109a3ab440490bf02de291486883cb1ff11a960478177043a2e6c6508f690d4a3fc42578a110bae413c33e85ad0f821f1c50687430eae1be42ad84c91196343429680ff0cf220ae0b78e548d4b171434686a5084e42ba352c82b101205bc3528d0d1f721bd41e587c721a2427c5064f69843a281441784272186437c8054ca1943a211450784af1942291c243852b1d761d8c3b08a410e861d5c73c855b09923ee44658d0d0d0203fc1e5867902de0dfc2bf90a7034d32862e2868d101242bc0b78d0d0eb21d5c3a2876319423ee25cdc21d142e12bc5198a09084e442c51988370b8a20240b78183220e1d6c374907b146243447d382171e35203e0838d449013171480a880f05ee0be478d42ffa0e20e2c8814177811e05dc84d821d06fa26cc4d289db084e3eec7fe85c50d1a42fc3ad89d70dce3cc41e584470906185a0bbc21d011e05dc1be89a713760bfc4bc82df0cae1ea473c87ab095a1d0c3d084c9098e151c2a880ff020e0f2c4dc88e31e6243440ec857f0cf226f40d485d71906429a17fc21d06fa269c4dd866705e232bc1338ebf05fe12ac30c8cd31372177c7ee85bc85ff195c1be838b0f561ea43a184c9020e0bfc471869b0686154436a864d13711f362d18255083d05de047880902ee2e6a392c6910e4a0f520bbcf6902ee2e3432b87650f56408c3e64f69a0e205bc7b450ff8ab615fa811cca1204542263ab8d0c9aa7099c8444b9b895e42ac1be899b1736354a83cc5c51f4d26b62e285829013445c10e9079084e2f9c85f837d136226b440490df8b8a43447d383ef07ba43fc87c827f03f2437c1b85117843a0df44cb51158dce1d1a0bbc4af06fa25d44d082df20462e3432b87c30f5619f42db87a0802705dc36f8012a22702dc39c882d0b02006433c9105834644140d35111895e3a02887c487221b175c301510383260e92847c04704bd405605b87390af9334e321855b19a53fc621390229ed32e6c6864f4b8452160a731c55f0aba43fa721c37d13510c6e16f831a816f18ec2af882c811f087405b85cb011e185205bc3e7016d347e7698b0684ff40a413f44c1804613047a549eba1f20dc213dc01f040e09ec060427f84fe43fa211c37d21f502de29385cb043a3e3c7219051012602dc4f58caf09fe193c68f8061084527ae2e58e430a4e41444f58f8f03b2398c3278d1f1e960184031835702ca06542bd863b1059390e2ae857a9a3f149c2e5905113d6024c7a590fe995741c41c5817f177b04dc19640b79fe202dc13d90fe93d718e431e84c10b021ef60c18738843b0fac10e4799998614ac21387650e4213ee48089ed08ab12c476143c78aa217542de421d8e6a087429284f11c86135c33884fa843b11541e38799043a046c09181251d5a442c3de863d0c6218ec847857b0ce22ef465585ad13d60dfc1d281c7031e44048818a41144e28342138d1e93d70bc431d863105ba18f44f5910321f127ae47f905313d532ae5cd87f6977b442c7568f690ca60dfc3d986f910232ef41d247f7942228ac7528a468f7b0f1c3cc821d0246044c3de908f0fee0e341c588110c86199c31f857f0c9e085c0148401079210e480b847519551fde091811306e6063c80a87f6a217288c5048a331d1228d2847c06100ce02b405c908ea20710042d1859d0792092480b50158abe15742ad88111d3e1014030910284ff02dc13f4f699f663ab23dec21d0c7a18e422a83c7024a1e6475686570f7a0dfc1b9818f0fef1fdc2bd421d8f32149426e863d097212ec884816f202a0c341858e91043a08c405680b7013209fc7b481a8a21320b40d181a7003244160ee8098a02b11541e3852509ba18e425587990af615fc80a86571d5940563d587b30eae1be488387bd202a44141bf8487214e14cc0e381a8a20f288c5048e81146544167698a06a20702b4847c4a90839416e0de81a2a02b3b4c5154ead949228b4509842720291e6629285cb0f3215ec2c1863b0aba1ce40ca90508f33172c29287989cc70d0c84743c788aa14942e290d1078e15ec31c855f0aba137421d8113024604940148e9f016e20cc4158845107e17dc2ef84271cc50f1e2e285251d5a0f1c40a8bfd05d6087411881250e72416c26e5101a1f20dca87fd0f9005243f60c1882ca1f73b4c4df50f985ee0be40145051a0a2118a87ac2290afd)) (q (ReplayFast.packedGroup 6 0x1efe258837d133625ec213835d0f7d0a664b38a09142e109c1e7850505321d645bf871f051e341a1aacf4506a91e664be8f4501b2199c29390e70f320d562a58dab06aa259c51a8ead0bae0a3c4db8d2c86ab0df44bd8355138d3ab651a8d2d0f821db47ef88b1146136ae84a8a228f33199c29390e712fa1a2406c82eb069e1e64185816f01fe04940c783a306fe20846d58aff0f8239863a18bb29cab008c87e435589620d526d5c4ed165d34b66598a3492fb146c0c38641006a1a243cc8f5112fa30ec2e8863d1d8a0dcc416838f071a007c6f980c0936f3c0c622497da1aa185227ac52509e90d7616f872686b705bc0d1435585be34b206ccf450d1200d41ae835501b2197c4db835b03b20e8c1bf86810f821d0c3ab8dab06fa27344be84b105be1e842a88fdf139536ae51d8ed31ce605bc2138a0b0a4e068c07f811b176628624dbcf450cce23e44db837d12fa43c447349b7947627a447e84b11d861d3437887570f8e14146598427147a3ab4505465f936e289206cc3550d1230ec317863d096e12fc06c835b1dfd03660c3882d003e00641b9838d071e0ddc09480d90c290d567a28689006a0bac1aa834f0f3223e4185816f030e063c1d1837f0cbe208634086838f821d5c769465f94e23bec49c435d9e8a1a2401a882119f21a0c1ae8e5506b607641d1837f0d021f043a187571b560df44d0897f09620b7c3d0854913a6192432f8e61135d36ae5078dab0a4a2874730c3cf1f7139567a288f91dd63d74730435d8d120d747ae86890c82174472a85251ea13d76344835920fa071c1d0837f170523e6663813900460be44164683904233e47a286890a4e23e4738868306b607641d1837f0d021f043ab8dab06fa25fc25882df0f4215247ef89d29b573b4c0b78ed51b551a0e333852721ce3d143418e611dd70df44bf90f111d5398652389ed09f624043788721025a1f1c3b2852b0cfa17ec6f148f999f21a24738835d1e8a1a0c47c4d2d9a5232ca47cc6670a4e439c7a288f906fa0d647ef85ed1a5a260477d88ec9cab3d1447c837d18e2175c1ac8fdf0bda39423c9c04f0f2531c64c088ed1d9226c247cc3591fbe17b48008e5091c7179c73a44f58cbe18bc27a4683998e04e409d8ec500460be405d80bd2181181e5f385d7084a1a0c63886070f82120c3b690cf08b920864108f450cce33e4854854b1cc2398c75688f90a4a39541be899912f20b7c7ef89b9217e427c3e087c30f8e1db43d0871b0e421be42558eeb09ea238a775c2df025a0c7c274852b0b1611042b64e5592ca281c7ef8a27213e42fc2ef87c10f8e1db43c386f9188a0a3c83e8d07038e110429748f991f2076483e48f991f21d343a18e551d8f285423d8a069d5b149c8734e619e8a32cc3e1872121ee1a24730837f11f20d6c6984e63a06628aa730c6890bae1a0c3e1872106ba23e272bc1d9074d23e647c8e5586fa42844d348f9942a279476888f899f31a24175834f0f320c2c0c783a69043061c61d87990c7a12dc1bb8373105a007c410838f030e3b1467c8df3886218526d5ca1d1b2b2e0c72b88c29a7f03fc104830c992b152c302828b0526325462244f5823613d426c4c919fca31162a585bc9043146c0c388210a2130c621990f8893b43ac272443d88fa3d9c21e449189221272609cf5d0b752e6e29281871a7d295e21383cf1f723fe43a3816f0dd2421c1bb49218962234e8798ed2880b0f042024833879e42f2404c9e711f604b46ee47f78032008c52b479985d60d3c622477d83461cde0d285b1809204a2260c0db0132035c20e43e1804e130213fc4ad1d6502de3338ec6806b02dc72a8034816f02dc01a82eb030e1ce47eb83770d6e190c10e40b7806a061c1758739016e066210ec51b030e0e641cb8f511e6a1cdc30a41998b963fb20cbc1950615031e07b8138811f3e242954085884a3baa01ac0350ca2021201ac0c7006a023c5198b5305d60d544a28f45069e29ec1848739025a331c6e7408f806a065c7a78689011e234c1f04197806a065c04788d31cc600d40cb808f05d62d0c10e8b2515f62d9c2438b9b1861065e10e80c7032e28a458282eb0d120d3c18580ff1825065e10e80c703321a142e28e711cc62874404816f2112065a0ccc0c71eea283c52384871e8a3bf43cc4035818e00d40cc8a231eea2cc20ccc03503323d3c344808f11560f820ccc035010a031c3338f75140e20cc8778a2b192220240c9907c832f1d8c3e090ac806b00d47a78689010900d601a8085811e0bac7744035818e087477e8921006a3d1413f8a0513c623dc8348ead084e04b46638ddc806b3d1433384af21be1fdc8348c911d5a06640b78193032e331c68687590dea1c843e3909f006a278476188f4806b159c21380351cc236546f98dab1bba16c4042814101c61df43648108a1bf2f9c21389e111ea32cc5648ec28fef240c4f790f30fed24867a2868905d60d3c184830b0e72063c0b783a306fe1a043e087c30eae2e6c3908509084e24827bac2eb2029398e17582311cc61714404901f1eea15f280ac35317e53dd60c18f749d23175c68243e185d6172c80a81830462398c2bd857d07c23a425c6cb8d0eb21f0c861cd0d0d0205bc1bf8fd6a01710941e5845a973712bc3a18757098e132468683cb01fe05bc889427f940a285450e84272015) (ReplayFast.packedGroup 6 0x1efc0c3907106ee099c1b987390a36152c4e490991cc219542d7821d14f927263df89c91b2a37cc5194d9593921cd43df8e8512ce3654145ca2309623fcc51a90d7102a282421385051c4e1d6c145903e9b331d2c73c84b109ca1a040958d989d0b37cc4e4cd950f7e3a145198b0f1e8a27245964e858f7e3a1477f8a169ea7061c1b94eff8f7e36544b386570f561d0c7568a350d1a1ddc50483cf14ae131c77f8a229d0b36543df8e8506960c2418582090e7203fc4db818f0b5e30747a98b109d0b365474287bf06963aa418582090e7226dc0c785af183a2cba800c4af1e113a160c3851b06ee099c7424ff787be13726cac7bf01b2365451b4ac9959213926cac7bf01b2065c092830d0a4a22fc72a8d948f7f1efc35484229fdb08144d84fbb840a26027aecf090cad31c64dc8c709d5b175c7564f098f561ea43ab8e792026141a781c5af040a291a27dc6570f561ea43ab874b1da6436427d49a79206202625888088e031c0450246a98d521a041bf837312f305bc5cf47bf88461efc4bc8735144e269a614c3411ee9289e854837d1fe626f44dcc6570d1a1ea43d98e790df21a04614852c934f28a435486810cfa427c659837f0ba6289c515837106e63afc34685250b420e94308818f080e103426f497988461efc72a8f031e1225e465790711d7e05fc770864d21520df47ae89b892f342a42a5837d134e25e47d2c4ad21313dd634683a09e1339545148f09195e41c475f817f1dc219345138f5d8bbe16ac7e14f09945227947848cc70d521a04659867d213e0dfc51585d3144e0dc475f8f5d1f12324c18c8c109ebb28a42a58a15095a281c76383cf0e823acc2d0874b07f63e92784ca1506e60dfc5c186811186071c3e080ff0e86068c2938ec69e07108c762c1871d4732841b94e858cae39863d5878716fe109428849c79e121ea2280c5df1889108e730850101b21efc72a89c7195e41c475f816f02fe3b843268e851d461bd42114ea38f8e0df44ed909f13ad3a165248a451f763b4a4e3ce61032e03643df8ea302de271c4108ed306fe1d6c1b886e904ce3a12751c37306ee0dfc13386810f821f0c3c38e8506fa276c4c1854b09620d72742ca490a96170478184271d0a292a4e3c5010962271a742d0d7142539860cb80d90f7e1cd468fce85137d1efe6f981971a3e1efa6f9c1251ee9365611282151a5239dc1ed84dc9a53085411280289a3f0d2c18580ff0cae39843d54c278c9a092c2b084010b45306e0c38739061a03fc32b87ab0e863bfc26447bf9e8a065c754834b04121ce4185816f031e307432b87bf0f552eae39c818f0615087675f8f89043a09724e4cfd71ea50d561048ea883af0b2c16385a0832f036401a819713a2075c1758eea83af00d406c8197163627445a481d716723bac5ae8ea30e821d846a2852d01fe071c186873902de343460d86f506fe1f1c6598b5f04f71a341d241d7832e036401a89d11eba3baa0cbc0d9032e27245d58d1e832f2eac06c819703ae25c44ed854b04f618f431482f1130630ec4df84af06ba1d643e1908d1966109c4ee8f89134909ee06c89db04f626fc2578c2702de34343ac875b0dea1d1437487c7101e1bf447789d706ba260c1c583430c9a0d52613d07106e6260c1bf82df1a521a0213dc1870a360dcc1bf8d9483af065c5d581d70c520b7431e837d01b229242a58c3b145a12bc39387590f861414659842714963e24509420586ae30720ebc1971756036410281d701b200d42a58df306fa41c40b78caf04ce28b46138d0d084e1d6c50986e90b7a174c2eb827b149537ce1be854b01b200d44f88a2d095e37cc0b78d0d18361d6437a837f0e4e1f1c1b883131966099c75f8a4b184e109c5098c931f1137ce2a5837306ee0dfc1338c271e0632442138a4b0ba6284c13dc68d0b8e1832102c18706ee3afc1b9837f105a1ce428d8205221203fc4614205830e0ddc1028373071e3b146f9827a97572eac655c2eb10c239546554ea39cf21d548614bab832e0bac7518bab0e7205bc68687590e8a35147ebc0ff1ee93a8e06c81971eba0bac53b8f7505d6218449f80ff17661d042568ea29eeb0d2c1854c1b9a1a306c340419781b226cc69f80d91eba065c5844cab995e0ce475f8caa832f191c592854b13663dd40b7819706fe2f141338f03164e3e2456e84271fed3c0e2eb8cb30c0f3c0c2de419782de0bac32386810f821d5c284842715ba149c7c48b270bae3244147828b0c0e0d2c0cb4f898d1a43827bac2eb0c8e2c947eb83770e720dfc13386b70d0232441cc87c10bae1e1c5938b7f21c2109c56e4f5d85d63d160c387391d513bfe2558c3a9dd70df451f4eb781aa10a2757c4af21313ab62d78c949d0b0df45164c95992a1e5c3b687871cea0a3c6224d3f86fa2882696c9c91a3f0df451b4cf986fa285a4e3c9c70a9642924e3c37d21f6260c1ae8758938b129430849b78ca63a1473a497d8eda1d0c73a8d3f09911c0621387009013195c761874b0f511efe3b687571a3e16bc7438e750c32141c5824799a0563f4224ec4b1093a141a14cceaf1fa1036614c80d9006a270467c879586fa28ba36aceb70f290a6606c8299138a33e41be8a3289eb3a9c265435585e2436c36a429992fa03643cc8cf91b560d5440a8f450a9612c43df8a090532109c27a88f91011))) (q (q (ReplayFast.packedGroup 6 0xde44c54d6f86f22ad26aecd6f1b4635740a28d9a9adf35bc6b381471b6535be0a081431add181e01380230cca063478980bd1ec200321b4c333065e070c09b42b7856e0da43034d3f859617da696c4bf0a3627242878437030a3a7a67ec4b1095a2c2265ec64d186218fa541c0e5150532ae25b89c8992b0ccc638c0f70c7d318e2be863b0aba157c1868c4b822200a261ac2ed05de00a260dc3e3183530c61798c30816702c405985f698630bd40144c1b824a3c9c18682ed00512f162928e770052044c26c4bab8a42318a52bc0971d41289e07780f10c7d27c60b78920939b149c59d49c98a3614324e1c0ed034926ae04681a4934f12fc28747b9871a1ee24bfc52116f123e65d5830887a30f4427648d3806a13ac47c429991a60a6247cc03503c2312a469c03509d600d440cc5210d1e3272380c63d209a061c38047f7998e068a3dfc5ab0b5e290a29ec52107ca126426f87390ce211940cd853c8e73148429d472784ce1c9a289c1870a251c9e21285c08e0318f461885128dc3152c2dd46a58d1e1284403436d86da0e9214cc0350d1e078414c86570f520e9473c88388c3f00d42e8c68f03c216de1c58f568a9f0d2c60e454d98423faa2a2c6570f621a8c2eb860309f7120c4034423825a37321e8ccbd18890a6601a82990c7a0b7431482eb05e213ec211868b21c20f4461d8545214a078484d84af0a963acc29083cf0b6e13e462f45459426292451683cf0a9612bc7594423853218a401a85210cce108c2e88b7889f700d4318868709ee3b2a253c9dd041a292a1e8cd3f13650d563b6900e853300d4290842309f607842a7854d05322bec5a184ad079e131c3a087550a0e05bc8388545152221841e88958853300d434781e10a42152c1aa854502de129c52b83cf137e0a6451644a795c6284c2588507094e1d64531874507163dec1d1834312590d5601a81e10a42218465585b7079e12b426387470dba0d547e845b795c624b41e88a628a8b00d434781e10a4220b40d287f70032036c1d38bcb0a89153601a84230d1e078429081870a99153e21184fb164a2b742a5854f02de061c58484b1084e3a043ac875b0dd22dfc1338caf14da234c1ae893510c228822a7c0350d1e0784290854d8e7220b488481a50032036c1d3854502b63aa43fb44fb806a14843338fbd0ba213260f0907c853312b41068298894f0d7416f87590c3e141c376816f0d4a132224bcac90cf9108e821803487a312b409688d309ca05bc3a681a30e863c1a145c34f074508762588cfd0cf906d624b84a68153126405441978b52175464a40d98a4a136201ac0350026065c4e681b501b20bac6f940d9806a0364009819716ba2c5c4e6821d006a0364009819716ba2c5c4e681b505d6306a10ecb35171a06d61be8a3a832f00d40da82eb05ba18f40cb80131876197c32b84b10f561ea43ab87a11cf239cc2db867c836b087401a81b50e6a065c00986a90cbd08766f981b5832e004c01a821d036a32ac838816f173e197a0dac013006a08740cb81b50cbe0a2c50c84ad1eb90a2e1be8657200226aa0dac21d006a004c0cb80d910c206d427f88f91bc23b8c1bf8319178a3afc706421d9d8a065a0daca69171a29c20cbc035002603644e88eeb05d637cc0cb4013843a0bac00981b5215628ca0dac1b507a2152c009821d05e21c9c71341b587a206d4009821d05d6259c393828a87a30364009821d05d634b20dac1970026087417887010e4e152c1be89a912f63abc4da4013843a108c00981b50dc20bc41be89bb103a20644bf86570f521ecc73c874b0df219f4340852d0a560e141c380d308da05d43618455039906d6009842301b24292009c0130846087417580d914921c9c1758a290a4a13ec08d81d912f2068a009c21d05e2065c211835f036a1c9c1be89bb103a20644d7897f095e426432b854d0a9e1eac3d487430eae39e47dc84c91a1a1a041e88103002506d610e819708460bac16e835f108e210c50e8727145212bc3df81d91e0619543d587a90e861d5c3d08bd71cf21324686854d0a9e0f4434080e5002706d400947bf843a0bac2118727145213ec0cb4727843a1b8631e8c3a8c0f039437044238c0e087417882eb05ba18f461d84230f7e0df4513854b1fe636ac4c090d7096225d439384270eb239ca3dfc423043a181c2a582f106fa3fcc63881d91f763e947f64423843a0bac31e8c3b0e020bc430387bf1fe626e42928b9f13de108c4d347bf9fe626e4515420583b20812380c21d0c7a30ec30382f105d618a416e87bf12ca3fcc3808f8912dd1efe2a587bf1d5a1c042938f8913851c062a58701095e425a4e1cb9f143e27bc4d3816f095e07640d1861f01fe30d23dfc54b142a3ab42568a2b0c3e3e243768ec68c0f065c292854b043a0bc416e863d01b230ec3038983137e12c43d087270e9a1d6476190fb084623ba303c0d9043a0b7417582f10a96065c31e8c3b06fa14944f88a2d09621e84393874d0eb23b0c7698905084705bc08d8f64843b1efc4e490ab0846152c3df821d0e6a272472a8e43195e41c41338ebf02fe3b843268e611386177c303867c9cc30df44e44e438a96389e1be89b512f636ae25890989b2b15847e440ab8b8e0f94055421d93921efc855821d032e27243df8e430cae0bf48008daa843b30ec31384ab032e) (ReplayFast.packedGroup 6 0x37846d688bb0576138444f80e3036e050c0988fad047d039e0ab810300ce0194031806100ae39c46bd8e591c1a37846d687cf005e13840a180e30ffa059c0e388bf11362f6c455852d0ec61d843ab8e791f5a39cc769868107661e8c07348bf89c214b43b187610e8639e47d68eb10d020eac3d18af490db30ec3efc18720bd055e07f806500c6007400a87df025204fc6bd8e711c1a378472481571bea032c0d78ef11dc6230c44d47e990da38123efc7df0fd239c40318e4902361ff46f0812d068221923f4c10300ca38340318de100ce3964270888f1af6046c45f8145019606bc3f48ee30576345245fcf4302051f7e25b85170a1e35ec3ef80631bc222fc0c787d7028a37d23efcd7b096e145c28788bf00c6378461d818f1bea05143ef4bcb8a36061c5e54d158cae1ecc37c87a90e961eac3ab84b1173e39cc29584e500fa11a440d4ca181c612d42724c8388e607a43af4bf58c5e22da45fc52517e922ee03280631c1a0c646f044e789ce22ec7b785d300ca139c328864f00ce168245dc4e700ca018c650904a8d331a647c848b78a4a046c86648b3895a138a457c5d31edd227e2c88e9a911f3b8c18c89c70cad21b603183191b9d139e27388599ce2213241bc06300c203fc0ec81648f973e1c6b944e789ce39c444d84ad02061f2c3f6c89b003a00543fe812909fe041c6d647cb80ce01843e587c10f8e1d0c37c84c71eba14aa3e5c06700ca018c340867d06fe174c2d08e8b0c9d139e87b84e68b1f0184032825f002a007c63a8fbd0b8a08ca273ce5d068221941ab87fd05be2194096862f00ce019432785a10ba619f424b87c309621c6c455831d0a2e143c1c0818710f509862ec8e50846f0d5c0b5410384c222cc081885900ce0194742834109cd040e081858f063208da2c7c06504c222cc03385a10ba639c446588be846f08dc2b8c0651c0909860818e71117e15c442c812d0fda21b42c7883705be098445787cb1f5622da130ce71117e21b403280610a923a1c104823704c1163e43681030ae2216409687ed1ce222fc033806500c20d441308209044e381c71f88af0b1e3a1a436c1030ae2216409687ed1ce222fc03280610b5622bc4368837044e0d44130486d820615c442c812d0fda39c445f85ab115e1f2c2d688bb05be195c3d587a90e863eec2a3869a8f9712b4258888f113e1e962798f608ae30d0472e44e780ca018c31d862d06650c4e1748ea8846f040c1ab83410fda04b442c41039ce222fc03380650cae1ea473c8103116616842e9823710b2320c7b9423780ca019c08188b30b42174c7388fef046e13fc3f688bf0cae1ea43a58570820739c47f7823709fe22fc32b87a90e961eac3a181031b7a019c03180610b5616b42c4858b115e22ec6ed84e71f523eec25584b11ec60c4a2b8c45511960e0444f873510d90c4e44f85170a1908de7f78e71117e195c3d4874b09e6223c25684e482073fbc6de8e71117e018c32987a90e9608dc279888f095a3f3c0818fb71ba1040e6b584f3111e39c445f86530f521f2c03180571ba20d440b0815b1f5a20dc6db8d9f2132032c0178103076a337211bce71117e36f48078f83116637642c88237062639f211bcf83116637641fe8dbd0b1e403c11b8e711fde13fc3f688bf0ca61ecc36c87ab0e221db403187a1095612d4258889f0a2e35ac68a85710196052407f84dd0826377a2b8c7cb00c6015c3d28cdd005e00cc1818571106e22bc1138dba9a2b1f2c033806100ae120c0a687a519ba00cc2b888af07d610723d2c0311a2a1e926b5c06300c235aa0a6c0cf01a605327c1ce711f0622fa807c06310b20d046e84dd980ce018c6ec4fef80c637826dec06300ca36f47f7834b106d3fbe73888bf1fda0d0442c4cdd99ba01ba7f6c2df04020c7a680cd010ca53f26622820904ce0a927dec5c918e93eee80f83cb07d63ac44474fa5979e1eaa7c1c06700ca16842e98fc29ee7019c03280630c9a3a1431d83369ecb17347da85809ec30fac3034f5d8796120c20e4f578b8a3cbe1f58f309cc3147c7f742b985660ae2721c51b1c85273604b89cc8a27146c28940ab8a4602aa403c68f100d2ff62e58bfc806f032401b49a78a36269a439c5cd1cc1181e28b887282a303ac0a8445f8cce181a135c05b1e5d022e135808a88bb117c33c845c8ebf16443af8f729bf737ec01a4f4589d614fa793c57b21a63c6a177c2ef06153c7610485749e270f6c1f690f89e0f0bd4179864d1f06156c6138f1b21ea30c2781cda71aea050c6e640bb817602f42f94eff8bd6184206bc0d701313b1e2ae83e30af53b160f08c1c8343068466381649d6718ec31683309d5f3c7435645998b3218fa5abc1e116ad3a8625784ca9d0b19342d14c1b87ee306a730c55f043615f272ad029050906e60dc818c9c2706a40d280ed19f5383e02881289ae334b40144d6d8c6615ea6b0c0290306440266bc2e919ad356e6b88d6d1ac2356a6fdc667175537de1f184b909b936262e2857c822f045c02a4d859c26387c1468d8e9b0336047078d89052237ea6c0cd8105120a546c24d819b020a346fb4e43822206140d349a7830a269a713c1bf026d0a0e0fb82829b670bac1854135837e03cc09a4dab8382063262dc899034a06a430380ed18b601440068da3877200a221dc43b0aba0ee42c04d9b86fa)) (q (ReplayFast.packedGroup 6 0x644f54ac9895a1f26564868081af14943e440418082035a5f4c04b01b52d062eb85bc95eb22c462249b98b96160a4d2c52509b926861628ce6933f10cc1e4499b818a01ba363c1b101a61b1a4ccc341049609724cbc52309bd1bee16585f2839f1bec0e749758a3a3d1247cc28d055a0b4246fc3b308de0ffa469c4751fc122fe4b788bb86f2264a458c1eb051210a2044c5b9011122ae0dd81a28e9f03cc7134011808604a2004c00907fe002c008874e911f11b4295487b8b8a31d2431c05b00ba0c7a42cc5c9054920960758138867f070c09d433b8e863dea05bc33f134a02dc4d185af133a16b44cf88251e622684338833b12c2195c1bc87a9130a39e401a81e1074a0dfc2764825867e269405b89a30b5e2162402c0cd1b4201ba05bc33b12c22094402868d10c6267432185c5203e31d430b86390c7618b424a84a506f226143dc80b690c70cec4b0833f134a081446f88050b56267c43189750682092c3268c2704c609740228c3106f20cbc1c5898490c704b419d896105be1a3419f89a504020c741bf89b9074a07844cd4825867e2694412899f0b5621664ce83eb132e21161e58130904b0cfc4d2833b12c2211442c897505be209431788b711be04b43da88d307022612412c33b12c2211440288251e26205a412c85912ea2114322833f134a218c412899890c70cec4b0833f134a12c432b90990f523dbc2a3874b0ba616741fd8d2490b321141ed83ed100a19341258c3110b2266419f89a51b323b7a42cc3db07da2014618864d0c8a0cfc4d288258cca12dc28b88250c7d21161e5833f134a04c44cb481786f226121a9c05304650cfe1ac86891d2e0cfc2788996867f1a2432e833b12c2192c4ba8e971d9213f446f433b867e2694344833f134a0d4c19d89750cba3a5c324899f09fa13c446f8997025a12b424b85df13410cfe19f899f0b5616b44ce89a30b8a3a4c86983cb07de0f741f58997100a195c3d587431f7235c44cc433f86760cfc4ce85af102e268a087cc350052043c1854817900a153c1a58f75037a205c2f5839505d623e240bc9c50c22125406082c70f77168420782628ee31474250868b17d10cfe40282270ab615fc1e583ef07ba0fac61a8997061a03fc859865686770cec4d2833f0c961eec76e804f102e268c1748805202a26742d4899f184e092c694877106650cee174833b10b221144cf485986760ba4402864d04960ccc5f98c27061208943b88d28902f0cfc40b48458b562fcc4ce4837823e13cc26d48258ab626742d789a30ac218e42868f63216a10da3f6c64719ad1fa62eb83551ce91f5e55b838114f11f3e2eb8d0b0dc2110430147cb8a4611923e4ce7709ad1e8e1c9839e8ebf089c18947498bae139a2fbc68d20f2185c307858308f217dc16486a1882a097a2f3cf050bce22c22d3c59b083d16967ef83591f32163e35a825c8ae30d0c0ec839e8a630ce476e44e78a961b743748fc90add0fa624d85c71e4609bc04b83e9055207dc01444d5a02216ea21ac0531b4509ae3b187c10a5617ec33e41798b9216920abc731222a3ac2098cfa50cad04162c885891c7d039e13b803481cb067433d406d805e039406581791d5e01b205cc2c1018102d628b8fca80af380c18c8e328043139c033806500c6008432b87a91cf202d43408f6f06fe174c02b8825066e18ec2d3883f213e211202bc0b50206039c01080570fae195c3d4874b0172187476140578cae1ea473c86811ede0afc3e487b30df21d2c3d5874300ca018402b813f09e620bc2568bb31d623d0c29584e509c632840d780d308d63dc41358693111e1f2a05ac02109ce02d40ab81050cae1ea473c900d02623dbc43185d30b1d04161a0885f1ede174c08243bd87d6173479841318cae1ea473c806700ca018c3408f6f06fe174c19b82dd1cb604c211fc0cb085600bc1de4157804202d416f8357017104c6033806500c6382c6e0858d09c21a6a05cc02102063dbc2e986570f5239e4033806300c202e408287f3201a163c3fc410580ce01942d040b98cae1ea473c8681070a3dbc3d986f90db21c5c096831f1ad2375c44f84730e9205340e58530816b195c3d48e79016a195c3d48e7900ce019403186811ede38f4702837f0ba6227c19685a110bd02d603287e90d01008642c8e710262055c09682df016a04fc05c806700ca018c03080210fda059c6b48dc11bae36741c08571020a21ec1f28dc70e6a10d46f180cd1bba162c5b84157816a04c42738e7110ca1354032806302ae0e5c11f833689ab018c6af84d51b4a05146ce44d58286051c6da40b581ce007400a8131027e04a426a84e71ce221342b888651f5e02d4032801d1dc115c6426806700ca018c16f812d1b82375c6e983ab02ce0e0443d8735115612c422a84970e9a11cc3af81f30f41059e350868082af018c0ab8efb10c9055e426806500c615c2098c0e709ce040c03280630262055c0ad8e71109a059c4328571866608fe1788fae82cf056c07f823f02ce230c3d183190ae1055e098835702ad1e8e256806700ca018c03084e5092e35a46e08dd70e9a11cc2c880cb0e862d0475841578262039c081806300c205940e3815702ce08fe279889a82cf14b43b18743106e2eca0abc4fd01cd04c673887fc81cf055c033806500c6039c32b87a91cf21a046bd8e591c1a) (q (ReplayFast.packedGroup 6 0x30e2e68580802718bc31880130186040c3548c3b0c620df46f98a22820718bc0618c3b02060c544da41038c62030c32b822d0c5e004c0618c3b0cae1ea473c87ab0f0e14943108b2d020605e459741038c5e18c461d81030c5a13b42eb837f06e2099c13c8c451652173474b8ec71ac10c5632b8631045b12c478440c38026131c3178585018608b448a812d0cae1eac3d987110db20ed418a8aba876b269407f81250292052c4fc80cb05be3fb418187b5057607a40188868862b030c1168915098e195c3d4874b08aa2ab43d5876d00261494081862f07960fac55b8d0704120f941ed83ed076a136420b83151ae10ed60618013045a131c48a812d0cae1ecc36c810301fe044c0a5802900d20c56122825e845b2fd400940c39952131a009c4c70c6218bc00985b918760fa40618aa306f626a41bc822d142d030e3178631098e004c2dc8c3b07d2146c31684ad0cae1eac3d48e790e961a047b784e309ca0e041c3838508e60c5409687a1122a0ed40ec886f00be195c3d587430b0a3e3c1ff8f6d1ee204c45d980c3079603fc2bf857b0352012c67143e9956e25f41f445b98026193431885b90cae3b8c49887d68b73195c3d4874b1cf21eac3ab84c71bf225ec25884550cfa1a0427185d307020fec2d08035122a225c1ab85051c2a16e455d497b936a0dec01a8aac92632c2c8008b2887d325044308379145d004e60c84c71952131c4bd893100260fa431884ad0cae2a644da8f0913152a663a1847b0eae131c54c86570f521d2c25686311dc6139418a87a10a963c245964a99895a2ab454c8a679f72141452dc3cb084a27321f4c4c70c6218bc2568c3b1576152c84c886113f1004e263897b12621e1c3a18a5b08f60fa4009898a87d3146c081862f18762a6448a80970dfe2aec4fc8e430a1a109421986e107d2175c55e4a5b8cae131c25687a90e9618c4272812d126e3c2448a493194b62bfc53388091261299e533837f03b22c3c13d8ff31621299e25886310d021f0c4308a1706ba152c5874a5b8c5e30ec551897d1262296c1bc8a1694b718c4430497d87020b8c829497b898e18bc1be897b142e25f461d837b154525f657f86310cae1ea43a5845510c224c24bdc37d12f60a1c1bd803513f125ee3a186311fae2eca263c64d1f0e19543d5876d098e29e452d897b06fa279c4be86310c5e04944d2830d07963c724bec64d098e29e47c38a5b12f60df44f386550f5618c453384ad12fa29ea52dc64d098e29e47c386550f561d0c3d88f6314ce11ec52d85cf14f61d246858a7d079640b27b1c64d098e29e47c386550f561e1c081862d0c6218bc7c883cb134a0494091811313ce0de45278a7b1f56099c13c8b7f005210947b14fab86e23ea61bf8fb29f2319342638a791f0e342c53d44c79f0e19543d587430c9a18b43178f8f14b6131c7d48a669f0f1934316862f1f0e3e4453c8fa987d626942bf812513ce088c01a8d9a9f233e1c326862f1f223ea44bd8fab024a0df44f34fab8a4a136420989a49f5319342d78a7d1f0e18ac7d24f918c9a3e1c32b87ab0f0e16bc53e862b1f223e962e4868d07853e464bd86110ba629ec01a8c4504d2293a7c3c64d0c5a299c32b87ab0e86131c52d8f8f14f216bc53e909114b53e0e1e582091a0d131e25684c707960f3c53c857b0b9a00d44bd837b149d3dce1bd89f88fef1fdc0b24f6388020f22708c5cf0069295e2e78a569bfb18ec316832e9bf317341118fa69a230b2c68847af80c2105c5e2445388a643a239fc73f1c220a446fe473f852a0a346fc42d5855a0b520d5c2af08d6162c0d5873f1eda2dec3d74f378e5a0e7a3bfc46b0efd16665b686b10e163cda11cc3190471165e2cb85989e6f0acc79b4f61838604f2785c2c908fe17c2638c0f518e108f6785823c9ebb00c47aac0cf00dd06ae06a81aa85ab0a2416a48d3889e234a79ac5c71e693d162e48e929e7707d41324de78962304a695c91706f223f264dc3ab199d16466ab8d270b22325a643c05307f1013602686430c8a0ee46f34589990e16242c58d2a990f326c2c38c869e53092c1314f13890e14ca65ac5cd19693c162758fcc916303544584c13884e304c2824e8d8b9e3a3277dc6310c761672778c63b0afd3b8612b85a29dbf18c47ed4edd804e009417d4eaf8b9615ea754c52307e23ed45fe4e9b897a1432230c46508c20f2c2128f288317062c13c89ea831700a40c591008ecf199c32281870e0206943b383729d2f17341fb8fbe9d27087c1524e3d9c7a28826dac6410c8a191c5258db5164d3a2e33786750c2d396e2d589549cb3190c3238e3f8f7e28e42d68a3c9c7b0f3c5094e27819e03346664e0d830e41c2705c0971259380e1be8df581aa0b4215ec2bd055e336a6f3c45307f1377e32186410c8a2c826eec5ad129d2c8658d8b270b522c826edc35704c514fe1ab81d902d9076e0ed853e9bb3190c3228dd90b5a16bc58a4dd98c8619146decb190b562c7a6ddc24704c536de25286169b6b041c4ad4ce78bd6339a6d6c5eb0c1d3696326833691c7238c2764da186963dd26cfc35907410f0e32283c29b33289c0144d7b8c8a35ce19783330386325409b4bd797ae379a6b5c27906ed357e2a38f549a530de448a4d2580924152116c5cd045a3e9a68ac22319af17342be4bf3805a3cea00fc027003e) (ReplayFast.packedGroup 6 0x18b431784f1182d38c62fd86011c613c2e7af82a48a7719bc33b853a930f19bc1d3481b86f2261a367c07d10350f5636786c107a93bd6275851d09bd3b5673b84dc9d772d7c5ae8be716711fb633287ec906f39dc41b47ed8c7e12fe25f84bd00510f161e287ec9d37173c2634e678caa1eac3c38d05051216f26ccd00516a103160a180c48b7711042dd4ba3a0422e8c1e34731879e1cc2021c06100863662715ce670bfa38aa730c9d713ba16a44e84dd98b9a37644398f1a9bbf18c431d859e9bb315ec602822f0b05374643990649b93084c11080289b7337446dc856b1b9133ae31886290c6e18f467540f581ea3d82101c63b0c6218dc31e82031ebe3e7c2cf4d2d8962138a665c3810d01325655a82f586f228b206fc0df1f6d03ce17a80f298fb089c63e406d835a01b211cc2bb0471316e2198e9a91f3032447c45f78b8a17da480c02312012f5e3338c5a8533159c14c453d89d614f208ec4f3023929262e7903a948f166c7854a418a463fda519cdd91bbd266e016899a945311f460f40b980ca02e250ec5c9055118362e3860c941f1a1c73041bf837e3bd24ffc62b0c6617b42d1847f0cca3aac37d800c93db0bd464a4901802e34b2380c5230e01211e0668b708153147c054484385e64372306c6850c191dfe79d82628ec3032466580868d8f048c0898d9489f70f3c5eb44db8ba6421218ac5c907850b8e01a85cf21450a5e2928ed484c33aec523826114920a5c51984fb141e0c547e1877f0f661be42ed85dd05c6210c4238eb90a5a122c3638f9d0e1a136c371813f0399098675d8a47052e28cc1308a0f090e14ac3b08e79201a3f22130cefd1202287451484b104c20d144f6852713fd098678b8ebb148e29042f68260943b28744f68edb027e136a50ec51913fe12b47df8a1c93ff04b43448641052e1f241c089ff1c223d42171c29714663aec5238a2905c6283c18a877f1d721eac24187571ce6109414b8fae85c70a5c5198ebb148e121c17145558a9215543924997825a265a171c29714663aec1714fb983a60e9218acfb906293ebe52b8fae9fb707741d34fd98d1a17146db4f879f7a3e1c6714fd7825a059a75dc2971d7628ca7e5c1f71f3d2e5e2418ce28d9719945cb44518c923e9c1298f80821312b432b8f430f561ea43d987430e961be45d98eb109ca3284295803d035e050408480d30d9611427dfc4f111913ee67df8a468eff40843298fbf148113ee52382971466121c171ceb909f63eba0b3c38105c6059a26dc77f09e229247dc84db148d3ee632b87b30df20a5c519852b0906121c50783e504de3eba26dc2971ede174c26d477f852e28cc50e84ff0efe3aec523477f895a0a5c51989010efe14ac3b287211d863e644f6477f852e28cc2438a0f0efe0a5c5198487141e14643328c408eff0a5c2e78fae8d8f0a5c51986570f661be429582971466195c3d4874b1ede17742ec85db1dc6210c4238487141e232450e84ad02623d0c27186c70e5e1dfa26dcfbd1f5d047608e83ed09b53aee7d78ca39f7a338c2e9848306693276308827b09063f6251dc24d040d271e27b866292db0b8c767480b938e194a304c5cf07850d6e07f835a89f7291c18a85af10150a5e3478fcb149232747ed86550f560a5c51d90431f72283a264c24b20950a5e27d84c9148e3f2c5248ebb148237e42648a471f96292427d8ebb14820a5c7c78a0e852f3f2c5248ca31202132452384fb1d7629047ed86550f621a8c30185d3210a27b43d4874b052e287422a897d14521cd44ff4297887e13245238fcb149213ec75d8a41194625b47ed86550f621a8c30487ab0e3a130c14b844d0a42201c0f083cb1fad3f6e2648a471f96292427d8c9d1d76290465185af09d628ec6fc8f8f0a42201c0f084131faf43fc7e7cbe91c253f3670982a89f73424c7dc4fcb89ee32727e4cfdf148132762908c9c9f7f16bc7c78a3a994714840f28ca29f77173c7a84f978c863e5a7dcc4eb14393ede23c8d10901737e451d44c9899229243bc85c50b8e202c32b8a3b141e28743d58fb5879e2f3a7d7c96d06f600d44ff4fad8b9a41727d5cf630d6a0dc2777ceef16ca177c5b34eef8bae17645b140c580f601640628eee9f3b06c47d94f91894213fa62ac5c9044641e40f7905c833f067c62a4f8788f23dd460e80df1a210d562eb83551e991b5636a86029ed3148c26b4f63858e09427acc20907e926561bc899483c7078c1d34f4b9bfa167a79aca4b1e4f0de4569406d828e01b2145c689051526e61f389b89e3b0c1c67d4f0988d60022778c68f1ea13b1e2eb8c449a630d0c6984db3869a36ca74ec1a50092068a74bc04f0096069a721c1ef1a7e0dc26f9c57b0aba41426c5c5af1cf9361e2e48f34991319f424b8c890f8e05047ce4d83980a15fa6b8c4870c05186e3b687110c3615ba434c12110d103ce1c5907101e63d626aacf2721a6301478d8f4a99c71a342e4861698fb3bc47744c3f9aaa15fa5fac3cf0ad92bfe2ad8f68955b19cc2324a998626013c29849b5871611ca4cbc65902921b643d9497b8b921de2498c21f062521be2e782a890d308ac63e473f80ca0b2483946a98e7e362c6c182891b0d16e633883a0898f126474e43318c5e18f419844738d1e30fa1f4c68907410ed603d82ad051a0b5a18aca410b5a291a081c3e5132d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25bc1bd861f1401100e42284c882673de413a883681e7100c07985ad02661bfc7ff8b1c8993173471441338266100e079837906fa16b47bc883704ea23a42018ce71f75100e1118f7684eb4214326824b1f0211fc37d89ff1e0e09d420140f39ef220dc07984c90b060df41bc90371fda2d322c1cf7909922c8c8018f6e899303cc099c13f1ef220dc321864d0ab6092c8428f8113fe02ec23f80210df61322079c37d06f203cc7bc88370c8604cc4768fbf123903ce7bc88371f361734111858306f20fbc7bb80f312393efe2e685211de123a647482231f7d3fbe17886fc9fdb195c3d48e790f561e1c3a181071b6236941e582090b0615fc2e6863b13b21bf44c94fc992d60dec01a89fc9f7f17342c183ef01e624627ddc37d06f200d44c74fb79f3625bc01a8faf86f628027cdc37d06f200d44c94f8794862c7c59e903712a93d2e11482170051369632b87ab0e861c4480d83028807156c32686431f02167c2018da481e303c47074d618afe160c31c8d60987f15fc61f855d0abe0452618c5cd186103ce2e6887319ae3d2c31680f29bb702c405f84a89b4b193405d86fb004236921fbc55b07ee376a7bccf61106d3dde03c834704c93d861a08e5999d639647ba4f4b8fca226c2bd4f4388fe1072127c64d0bd6093c2cf4f39881609547c04f1b8d1a0dfc87288ca9e1f160c2be83f711353b6625588b6825712b43e488c3170603fc0958f9a9dab0f6c41f4e778a2a19ea614c38b185120de41b837f1cee174c4654ea38d1a3a6606f83a6906f30a441b4e77906e39dc72c8610947328e44a586ff162939fe0a8832c9cef0d0473b418183a6146c0c08f329cef210441b4e7183a60e8a420c68d0b72183a39bd0410a3624040c0873686671a342e985e90bd6232c060837f1081049e09383329b5b1a346d680c0980f17a46034e5987260e445e74ddb8c8a1c4c4d04bcf892a12940604323979e1f02093c2e9064604dc075830a822b049c08a41a980c206a26ecc6790ce6183a62fc053211d301e2f580c083ab14840ea8c5e8f0712dc3c14b4d967a38345654837971a20dc2d585af1bb22d342a1c3411dc60dfc7a181c7073d06e6292863d0ffa0fb4603416b9cf21d2c33e85871a59045608a802882670d040f284f900f205ac09981b90fbe150a0dcc3910371360e2e98dde906f20dc5c6c3410f2125e61c989318fbe201a41bc9791b0614c40928b1912622b141c58b8d106e2cda498c93106f6273a6c1c979147a25e46ed8d828a7f01e408d84f30a7d376e1788ea31b2b05bc0c38b9f166d09ae5d9874304d525e64bc85ad0a6224c4189878b184e272c1bd80351fa525e64bc85ad1b2a3766125864d06823dbc77185d306fe3d2a3c1c6450cca432c3c14dd1822600524b4c9fb06f625a24bcc38b0b5a368c4bc4dc99ede17ec616497985e23ddc1b989791665368e1c5834120dd365651c83791fa5360e1bc8ac49ac319e426b4ce786ae339a175c2eb069622520dcc1e50371355604b8527034934963478f389a230d2c7874ce78d1e3b6265ec51f1d3131c618a80348f4f09a462241d1828a06bc3d3406780ce069a0b6c2451ef104f60b6816903a204f2631c1250a61312e0e0905a83b7149427781da802b005476a47ed802a1fb225fc015097d310600a8dc8986b00546ec4c31802a3742363c0150d8d037e00a80de983700547c34c05802a360a5e2c0151b2910d600a843493d70054688418b802a062a4d0c01519791d9e00a8766913700546024899802a349206bc01501ad220e00a8ce690cb00544d0485f802a27aa42ec0151aa9214e00a8d6090a30054631484d802a368a3dcc0150f7120fe00a8bc49077005461a482f802a306a0dac01503691ff600a8c308e0300543804491802a12423fcc01521f11fce00a91008fcb005478d41d5802a07523c5c0150f15030600a80c08fbf005473f4029802a00a2389c0151ced1bde7dd82988a73173c62044218906201a1efc7df0a2506e61ab839e815b00544068c3b04f212fa033c1b9035101961ef8f6880c300540908c4a804331c409b40159ce2005200ec68f03ca0e8a00ac01500ca01846ed401580ca018413187f906820054432802100c2019412f820910321ff43fc884d1106226c083903d0e261bb47bd401586820184032825f0ff210847b0888300421a3c29c86570f521c5c00a882f0fca214c16f8c211d9d00562108499002a1fe400e8883025222640568b5701320a8429a86210cae1eac388876d084214e424c84a10d1e1fe4104889900ce01941d2853506fe189432185a30dee1fcc41d883f1cb22eea3f9d03d020e1fca37bc85110ba1bdc42f4f619032008272ec4831d7134161a5879088431fe42104ceb8d1a3232210ce5d08420d5c441880709fd1fe603280610696098a3c8c68f0f211fce3fe87f9203a1fca63fc12517f618f44d245178a2e31fa4d5c5ad0baa3412437c09710dd220e275802080af015c6e6483785d63d4a2b6c125134a18f418545558baa180a1a6c5530aa90b0e2a485a90ad9078e0ee89aa823f0144811406389e6018a087c35703c5018e08f834d021e01840318168821f220c31e834d1ec2043a08ec2c319d5043e08e810f07b620da7b0c2ed11053b2e1f38eae81f703ec88247f587d613c476586710ce61fd279dc52509bd16ee2dd8602982f) (ReplayFast.packedGroup 6 0x80e1a5821f1b0e097401386b51ec616e47494177827a080c2ab82b50cae1eac3c3883b0302083c0bb89570a96426425684b112661cd449e4177827a080c2ab86570f521c5c15a87ab0f0e20ec0c0820f05be20dc0bb880910822c1a0bbc2df02ee195c3d487170b0a04b4767831f0576195c3d986f90f521d2c616852d09d2034c0e48f0882ef0b7c32b87a90e2e1eac3c3813d16a2004c2a5812d1d9e426418f837f096208d4597817717363d4c38083be841f04f432b87a90e9628d4481845514561cd40848a1e830304f432b87a90e2e1eac388876d0b0a1bbc16f837910c6247456788370a962aa484c84b509622acc3df903d041e0602377c13d120625f4500469b9a8a14b40708d0c856b04f410185570b0a2d6c4a785b3147a195c3bd82df06f21eac3d48f21158a1e1c38b812d1b2a3b3c18f837f046a0aec0b882b506e607cc6c185bc8aaf16bc34d82030b5e155c3778dc90fed2106767837f10d91fde37f8b0a8ddf28bc0848a18897b12f41bc8aa50dfe245a25ec4bd11f9155e10185af0aae1a6e6e489408aaf195c3d4874b0e2e39e43d587570b5e1a6c2ab86ee82ef3b7c2d085a306e2174c2a381768ddf14942d7823704c228bc8778a0b07ca173c04b89cd0ece10947398a248d37195c3d4874b0e2e39e425e855785be04b418f82350aae16842e9867c8aaf0fec27444bd92fa27ea11bc03512d1080e328864709420d2c27f82eb046e16bc101813d138223b41bd891c85d70bac01a42378696191c25e8203846e344444a867104060e9c0cd8f10897b270442043518b9e08da0d0c35703b21fda0c0c717025a3b3c18f81e9057605c437786950aae12cc34d41658ac210041ec84bd133d04660578180821f07640d081650132331c0878673220903d64308351023201e40ec839f01ea05924e0c0f31b0e108c0128138918f03cc37f89ee91531bfc71f483b919e2e9c463412191523ba463e81211075257640384131031239e09d833f03760e8a3dbce5b129d08de1a58647043e0bac44a82030549070e3db81c3046d20ee1ee883a91232a1423d8a60840f09e4103416d82da1c4a43dc22915fd02a634781e501511fce58c86ff129d1efe07f8301219e145a350c0f3150a16ac545460b859214ca0c4c7b9031117ce3df8a3c82db09e40b6454f81e629ac2d78a688a6711e42f9430d87d626b20f7c2af1009067e1f28464827b067c0f7813d01e6087c7a286b5069609720cfc13d033e338a118c1830051067e0f7813d05d6172410f82a91e8a191c3ca8f5f0406103c2d0830d1f46182c0cf41ef827a03cc11887f303dd08c62e48df9044638a47d686b50d42338a0f7c13d19c604f44bd8483092a3ef443d81ef1a7e195c13d87b3038e1be4299823106f2153a0f7c5c90f7207bc13d837503220a9a43dc495027a172450d485f881e22423f9c4a519c51e56785825e8313009400b885f0fe609dc0c480c08ec32054288454f945e16ac51842ab8f2a2702118cab70b562ae209ec2ab0b8a1de415585c504620aac32185c51bf603cc09e868d10f6174c6758483092a34fc1d281c70cae232c2a787b307021be42998c4e8a9f190c2e28dfb108912861a5856c85571a9409e803501e617e484884a10a9e0d2c6d081d3059a3be41ca804105560b2c3088419082a36146c78e1f1c6e00e43b04841922e0dec47344a1894221041c089810b561d7c4fd4841919626042d585df0ebe0982250c0f3108902ce05989c4859b099413181f505920b1c420413d859a04f425084eb184115b6092856d06160cce1f683db107504f60798333006a0d2c3dd411b823613cc45b84bb02790cce01a80f3108a0ccc308848312ba0dec1c083791f1a259a199c68d0ba62d34199495d92ba30b44fc495d985a366a422c84506f60de44ae4c098b8a30226c3cc07044a08545f44c3f86fa0982610ceff03aa17a430842cd8d4a0b32603c309061e048441d4be980c220ec18542cda12200d407980b10f76361c6108679180e0d2c1028611187e2f3c207824904be0a0c5f482cd072e384a6c3c0f3006a02c434680bd03a60e940e08d87143530fe2d0861104922f3a610cdad0bd231d23ddc68d1eea0e9c0de83950bd609243dd8efe969b232c58ec1d31841286e3468dad1e363ee24b4c75f12d102c605880af03ba0e5413d49df9bb208ec74c861690a32f3c3084231844e21446c4863b0461263688a844a93033eec7e4420184020c6a45dc97306fa22ea4b9cfaf12dd23a64c0837b14a502ee05d8394908b277c1be8972906f041c32b8da50f5615ac3a18db08ebf0de41be898c87ef078401a43e394a20de44f4432184ca0c8412f427587c60fda099c3f11d5d03ce41b8f7901e604cc1f584c9080609d43af85ad1089187e1f5861e8ebf20dc07983eb08063de409984c90b05100e1138c3e826703cc7bc8837026616b41f584c904ea149420184eb1f75100e6b0840309ad04ce7bc883701e60fac26481330cae1eac3d487871cf20df41bc89d91fde264a099cf79026603cc41b837d06f2275456585cd044641c40c18f0e8c3f13ac5db8d61080712e425d8f4a81e703cc7bc88370c3e16b4201875f04ea286a201c8370ebe187c2d680f3106e04cc20188459f9225ac1bd8341136a27f230fc0f31ef220dc30f875f143d187e41b875f106e3de407984030b07)) (q (ReplayFast.packedGroup 6 0xc3c07f8e4b038a0d2c35b825d112e191c18783090c6e18c431d82ed0626010c77b863d0492100477d80bb0406405c1cf83c903360f646c0881b016d09ae536826b14fd071627f85ed108213fc2f68e6f1c363804777828f038921060098840909b0d2c13248419dde39b20e2c1c5095a34023d7c7af13b908ae603821904562fa241bc68d13bd20be3338d250bcb02ec00341ad835a06bc24f8d390bc91ef601a87bc81bf0e9c06f83a0903726fc4c188ef215e276a3fbcac5129e25f454247f38ce2329c2dc47bfa0e20e2c196c74f065903260d980c8824f092c093411d8b720e9c0cd811d05450e8e2918462865f0d3c45241c383860e8a093c2e90c9a0cbc1c982e90c9a049a3dec91f06f623ba05dc2cb01751ede1318f630741031615880c48dab175c36a4131826239bc71785ff1cc91ebe1bd8ad28ecf02fc62947499efe115239cce411c12162c729454f9dde153a393c6650a363e5a369c6d30ca91c063b687871e9a402c37046f787ca145a21ac86f1e4609bc52b81f700a60ee421a8853134e4122377c37904c11a86117801485d7152c68582eb1ce91a2e1c08fea8be700940c3877c8b1f048c089889a8aff09bc4268a568aef37e411185cd0b1e0a92280c2690a01155e56184fb1539153e2f68e4c8a6717546b842eb84120f2c17544cd979e185a09dc13b198e20944554403844e100a260c66718e112f629386f6880720bc20144238d1e1ce2078c4d301e10fa628d8c7887c7146462d43e18d12367a012c02512010dae3368bd6823b0dac08e43b5897229021b6c34507d10d4629187668667016466e40c981920ed2023c0470f5d073e06581ce85df172c6f942eb885e1c9c4e642b58d16438a101c203067a03d4101c4a11a0a0d2c0098651025507164bb842311c104e641282ef027106067cf85a082ef07143ef405180a20fe20b5c6550e921ec209ecc7f06662fea095c4ff1c950486770841c821f287c1bc8aa881df0dec1be8a00802704ac009807906ae03e467380ee81f3088c13240ef80260d5c095812103b201e409e80f31f6e16b44c08f8f10f6043c086879d10b9004e09582030a421a3c17580130ca204ac090820301e6187c32781e10a4203bc42e877d12ba0ad409581210406187c09e801301e61a3c328864f01de14840f0895d03021dbc7c380f90afe151c31d855f02ee23a410084ad0cae42643d4816b145503e60f08521045203e47094203830204ac090813d01e63edc4398d15149213242ae83cb07d61f9448086570f561ea43a1874b1d622c1c53584551265060609581810a421a3c10182eb9a2a18cc7cb4203802619440958121030203cc30f864f03c21484077885d0efa257410182b5830e0bac10b82fb05690bae347876f0afe18e42ae880720c2272215ac643042e08a42bb87ec840704ac09081810c3e004c079868f0ca2193c077852103c21df44ae876f04060f841b6817790ba19ac7d58177180a01d412f41778c8608a40bb8e1307821302101c12b02420604290861f03c203bc3be8dab1a4903be347876f002e03ba0c0c5ad002604ac090813d01e6260411184c91f5a1ad412f8417082a17b4098ce311c55004e0958121027a37e40c0813100263eda098c87b1bf23e3c09080ef025203e45ab40ef81de03e606d880681df078429089c316ad004e0c0812b10f637e47c7813d0ca204c487f8f31042e004c014840109fe107c20d885f1bb614ca009c67902563e3c00980f901de4412009c12b1f1e156c32180fb1b92004a07dc6790cd618fc51380fa826304ac0908df903020f2c01a8131040308044b1837b13e908061be881a830304ac43d8df9024204f407983eb0c3e149487f8fb7006a082410b8845002a03fc32b87ab0e2240f47ff826082ef1ef47a5412b8256339c09e8201030204ac0bb87b7115206846de41818256339c09e812b040234140f0868f03420ad417586570f561e1c41d820303010bae079854f118e243215ac7f3147908060958201040f078434782039a4a0e341c787df1e91080607985af02ee0f8c0958ce7097a0686275881882ef3414095416d848a081a095c13d01e605dc0b686a114fa2a3c1008fb713de0de4529812b01e627bc1bc8a53121a0684101873514e9080e32b87ab0eae39cc7528c2d084a29842418a56840305dc0b6813d01e62a14547854b0d420d2c17584a111d2153c1a88895095a224416e8ea682db05dc07985af1b9229e2095c07902da07641ab854f073e0dfc09541a18dfe153a0bbc1770342076409e80f300f203d41ab853f04c60e7c11a837f040228d40958a1e82db38e445b83ed07b612ec620816c8343080c2d7817701e601e41ab853f03b20e7c1d3826306fe19cc11a81a1040203fc4618a188407080c0bb420f8e2622da101c0f301e905de09e8177041e1edc32b87ab0f521d0c3a582030b562d842a582b51c7e0de484c8acb0956115461d8b3c856b16ac09e82b505d62b2a15ac5ab0ca20dec4ea84a11a22087c6de80ff10de13341e78aea840704f40bb820f0f6e195c3d4874b04062b1415a8e3f0fe611546ca80b5166d0ad609e820f02ee080c1758ac4840703cc1bd8379139e080c2f9420f827a05dc2d785ad1296195c3d4874b041e3f4c22a8b33056a1cd451c42b582ee04f410782eb1fa5083e2d685af01e60dec1bc89cb1c7e) (ReplayFast.packedGroup 6 0x30458e8e7c8c2700d472e84648bef00d42ab89810bbe3dba286c6270a19179e32a87ab0eda39d42a587b10d461e1c4c9895f0bae3a445a0820b1d6e180a2ddc6550f561db41be82610a9639d44b985d71ccd158e2ba8b4a89970f3c265422781e6089a27cc7ab0f621e1c35185ba86c73ab413041e586c609820e1c1e506ae1a3c03c84f903850d8e2a586551d0e175c74887ab0f62362c3c386a31682180c1b181eb1d6d11966cd84648273146c09c416d8ac605b225cc5630bcd019625c80648b07305c3fa42f78086160a0b6c2f702d906ce0d986ce808f0f6c0234337866e28422f9c3f51695179628d85f28b1f0d0c1c58f748afb2ecc56d432d8caa1ea43a584fb065a29ac22a8b068aeb19f43098c2c866f13ec50f42758bae16ea0dfc68d0981045e1e7857481f73b747b340f18c86199425b8607108609d2061c091022d00860618043037e156c87f8aff1f4e193466b857d006a008477c85e707ba190c3fe80fb0fc902661a18e56804319e4338866b07ba19342ad86431a6226843fe80f101f640c404c87e50042093419b457d92ba43fa2aec6390b1e26920dfc0c3068206fc2e684c91f5a21cc2ae80db0bc906fe0618043002606fc1c883930bee24c429941bf81860d04239803504ca08ec2dc80750afa2174759802501d606fc88247299ebe0a140118bbc8d6f149400b812300cd18ee29290668aaf155c130460583c21484799428f85e20e2c6578ebf051d179e1798a3a8bcb3d7c66b8873198237f22aec39107163952299c0350cb21ec435185331f6d10ee1c58cc0858b074c3d1413184ce2e8a06dc3ef07ba214a061c43b01860fac30240c3818610ec2e680db1f5a17dc72a8ddb058a157426485cd0f2a105c098455d802619543d587430086043c26483cb1d61128673c8cb2818710ec33385cd0c8637e47d682a904f21ad404884a11ea21794061855d10a61e142bb410d821a068a2f2c3dd04ba0e6442944a18b9a0aa40098673033a3ea41d2443b81b600d42508043002619543d886a30bee10ec7db837906fa165c4c48e89130910ee2fb80350086004c21d89728a6717941bc837d1b363eec4c8853313091286009804301b6146c3328c091f6e19543d886a30941179613084650ada14cc7e444a1806a10ec1bc837d1b362644887881688770984232910f0ad9036e25085210c86036c2e685e708762de477885e50019179e06d85cd0c8603d22abc37d0b2d106e1bd89f681b7106c0f0868f0942004c32987ab0eae1d0c290804301b6155c319837d03c21a3c2a689bb135e40dc67388ea8aaf179c1be8a2b1422287c1ad826081b7155c0f0868f0026194c3d48e790942010c06d88bb0c660de41be863799662642319c54d04c1181629280c30b1e3d922fac3791311179e4ec89a313620d6c4de40db806a07842908025030e1df469d8e9d01b61e445e584228b2f0de44c8456d92c20dec4f9435ba2220d6c6a2455783c2190c4bf80f50c6610ec2c0800d06d61e6c39444a18b8a190c5d586331b1111967b98966886f32cc130441b87d613ac6b040f58d1e03d2010c0210e9e02f421b8510811b0234817404b867a019c0258098880b2ce45ae8ea515e10f262488464878317143bc43bb927e109c496434b95e22ce42138b5c83f707ec544433d9d2e4412197ca9f158a13ec554432d925624cc27d894e861f004c2ab8aa6861712b441943098eba115206ec41b083e11d406e430589e23b6a176c3ed0a2d0a3e1968372810b1554042902484fb15242ca426b89061c02113ca850b5a2a02112c88f1edd087e2e3849b042b0f943e54203916218120c0cf5f030104d609a81a2838b25642eb895a831b0f0474f8404827312fc287409980ce0264057818c824f400c80340dd81ba12a208ecdbd164d04462d4895a81eb199473b40c994aa0dec4c1405b9d7e098a021c043067a016a05bceef1ca1016e07a80439a0a0d2c021830b0c623bdc2b6805789fe3922021c043043e08541a580571f3202dc2fc8c1d1eea066c1c58393072209f40c7811d0222049427f81370182119c70c8de11bde365c716805b0191047603b8f29016502de09280571f3213fc05b80f30696049c08ccf990a9d02de1a580571f32049409540899cfe0e7a030c5ed000d015e0218305043e08541a5864700ae30747ba819b037a018401a80b104fa1d9c1ca87bb13d632e416686110832198c3278f670111015e021821f006a010c10a806100ae0c141128647016e199428d84bf0a1e063c197864f1ece2722044ce2d1cbe365c73680891c3102de1a58e49069604e40928043042a018402b80ff044e082427f86891dee0cbc3db83a10c5e18b40e3841708220dfc3b383c90bea109408e8b83016e046208ecb8314fa251c6cc812d1bc904665858c23165102de2f38b2b18462c3202bc043043e00d4250834b1e2e191c0218225060a04443c584ff02722f1407f821f04061ebc6a58e2d1cd602dc2fe862f1cda165c05d805704d502de20083bb0f99010e1a583130d6e0c2417680431b4209743dd8f6280870d2c18783090d6e010c12e8f0b0ce20472021c64706960c3c18486370c6218ec1768313109a010c03b863d04ba02dc28d81191ec60e7c0c7850e823318f42008efb02ca046439f89c8816f0d2c35b825d112e128418486311dee13fc1898139109a))) (q (q (ReplayFast.packedGroup 6 0x90c12381bb06fe0e4c193832b0182044c02380d70052063420c8f67075e3e641a09091183a066c0e38e4f01e611141e941bb9f320d047ba80fc82a3191403a81370486031426341378e26005420b84d8802f0d047948341002e098a062c62f0965005e7cc834100ae090c7cc8341002e031460d80fd816e03cc72740b78bda02da062c3cd04c9005e00b864506560c9c121838b0a4a031402a8713002a18fc1ed8564818b090c1a082650f0616ea00bc34104c60d041cf8f99048e005c06284ff1c66387c6ba8dcd019a0ac40db80fd03ba063c6f582c50182066c03e846717e6363a07ecdcd1aea0c447818da70bde038c36640c586820b1409b8341048e16e41cf80c5031e066c8388729054d031609b8341073e08ec12380170662099411084dd07b631043fe80fd0322077406084671aee38d46e78e211b5236440db80c4826f0d0411d80170662090c2f38264802f0d0411d874f073e06ec09b801702a2090c18882650466069c14e8e151c6a37b415b8da88e7f008c00b82328de703cc73e434b86963aea2c0c3eb0aba15ea2afc5cd0abe086c2c046cf9dae351229cc6650a3214e235bc86f00411a9613383c68d17190c34544df9f32137a345c64d1e0e092c2ad908513fe35ca313c28f08e9184e3268f071e5e092c2ad866b1af517de2ef82608be714ac466900c8bcf08cc1a990c88b7708cc43f86b686d319341b4457d9a363b4a26ac26f14ae0f2c2128ffa88370f9413789cd0906106a1aac35514b613522b1cf7f09c9155e2d48bbb09d31dac73c900c89bf26d423a436d87160db2263c4d9082e137221dc2a7055207dc21d41b9984e06e225ac3931ce10bb609182ec896718e431e8d7287e71e64265406580ca20fc1f9812309bd120652585a9148911d623a897106f6280a23ac37d13290c8e191867c8837109466143d397062ba21e6c04f04650da684180eb06d10ebe2f68480803f09e400f40558122088403a83ed02460152179c02305e6090c1b440d79daa035a112c0970a4e329411281a486ef149c0498fe886d7149c65281a501da383c74d433783060dda187c21304423744620426b808602c20f2c68d0b8e0f94747414b812e173c3478cbd03c20dac26340b1802602c2086c5d709da1b5413587c08173060c08640b182960794058830f0a7a02e2187c30f1e460cce0e983328173052c0f283e5066e07740e981c70296079405886590f661be43d58787139a09bc21284751e4621bc13380b9145208245bf9059185614b42f94337829607941f2814b016219643d589cd084a329407f87871e4621bc133820916fe186c130422581da383a0f2c14b03ca02c4112852703b2074c2e7809705523c8c1048221042619643d5876d1cea098430d80ff034e0cdc0c180e7092215fa19bc76d1cea098430d83791fea2a9a199cce310ca3ef2112c14b0162025c29381a5044a052c05880970a4e173c154839f06ae384a187c0970a4e069413d82258e5a3c8a105c5c70d1a3b02058c1e5006a082c0588fb70b76179c3458844841700d42ab4207883625920f2d043029507461ab8e56829719543d5814b03ca1ecc37c87a90e961c5c3b681d10e06081c8278a5f05be14fc4948f6f025a3b0c18f84e90c3212cc641856e840f19540e887a91cf210da0e8c0b103ca130c0e88a1114c222244438af90a96342c4db9099007e082c1d784b507a5074605882070caa1eac0a581e50f661be43c382250a7e0c3c0e886550f521d2c38b8a8f12ae0b7c771812d070e0e1418f84e91d723ad444f80d300110c3e32a87b30df21eac0a582070f0e09840e8cd0b1dc60dfc2b1414b83a202c40f286550f5239e419b814b0bee02c40e881e5066e052c199830f0caa1ea453d874b0a7e251422a873516590cce1879044829719543d986d915ce29f45a8854b0296426476c8946829729f445e854b1a1626dc84c803f079a082c180812d132e12d40a580cb06650cde0e880b10caa1ea473c843714690c3e32a87b10d461eac3c387ce83cb0c3c0f286550f5239e410381d1066e0d5c0ec8839073d0cde32a87a91cf202c419b857d0c0a413c41c886d15b219543d587431252203c5704605865e19522bec6550f5239e441c80b10caa1eac3a1860515b624ac083857c8c0b19543d986f90f561e1c8498b231a16158e4db82090ac619c440845638a960a941338eb90882170219bc6550f560cdc32a87a91cf2158c27d85f799662b922b1ccb3161d0cde573909316210c3e0f280b1061d0cbe3d986f90e050c3e32a87a91cf2159c1bc832f19660c3a0f2c207050e02c40f28336865b0e6c3be42078162074401a8465040e0df41bc8985216e264a103c4650ada21141038ca912bd081e85b80ee83a31a3c0f089751a4a17dc1038ce7016214840f08d250f22054c1bf868f0ace201c4ae88190832123c32c87ab0f521d0c73c81d10ac6097c16387df189603fc39b86050ace13b4196857c8c0b09841bc830e8ac71e7c70941d198a2345c5cc81d11829054e0a986f30345081e10385628bef0e3c1c689308ac7078434789751a4a339c0f085211032201c25184190c0a07041ca82c71f9e097a058c0b10b921a342fb8ce31f7a174c32a8e7d0f621ea41bf84e71cf209ec0e98865110621647ac85628bef25ec058c6a5006a02c434685f70c26184477f85d30bd2) (ReplayFast.packedGroup 6 0x25fc01a40f1816229244b940b1802e287c51e86570f561d0c23d84731421005e00b8a3d01e20adc7db401785ee28440788a351092212c2b380b1062203cc32b87b30df23dbc771852d185a223c15f8f9d09121c345f186e3059e3c041c4813f06ca2e7c5158665002d076e13080131a1503c624c8a2b03b612cc25a866501e213bc02344b58cae1eac3c384991456290c655842520f60982259c49914560bdc0ed8021096e147432284b31de215e45db44b3893228ac0ed89ef140225f43d2890283b728f4135849914561a3c33281db00ad12a65c6826a8933195c3d5875705ee2844247cea504c112060098eb920ae120c2128ebc85ef004c32a87ab0f0e1db41308481147a09ac17582f6890314f423fca491f6d11ce3c3876d00260984175896f05323eba222c1d90a4e025c0d283571e6e3c8a21ec4af14cd0ff6369859487db0ff42a985928037009c00d8232866338fc19843b7876e3f7c1ac8689087a26a414e865d07da18b468a8b0a876f2c4c1ea83b704d62c2a1dbcb13087a26a41db843d149226a21eacb13088a0f546148aa287ab10f44d485c90d1a0de450b83390a6230740cd83d4888b2c3c079904f16210fb65868b1107da3bb4589443d808633e21f6cb0d0b52176402183e1142e0dfc1bc8203161d0f6e0fa82c90c1d0dbe0098532820b3814082873886d70dbc6604111822237744a841118b5604420a8c4dd09fd052e2d982690b6902a60a581e1012e173c28f80a902a20daa1aac54b012e1184241835487af1a243b743d588760e821a7c34f1e2d01867ef829d00c20f821e9c04314310ede1118020875f167c2d1847f183d0ea64378fcb1e4506b60d6862284f3199c8138ee6815f0edc1d48acd015e1a3413c838f071a17242664279876e02bc7de8279015e09ec1d48acd08f234940e988651c860dd4314819284f302bc67183b6817b09dc15340af96ca0ebc1db80af07522b3413b8f2315ee0dd40c38b3f1d122d8a057c3af16ca0ea456683b70bda09e405780bd02fe074c6928b4f1aaa2bdc254848707ad09e65b182790c7a2d941ea842507a509e61d783a9159a0edc1b8837304f2060c1bb83db15ed0dde2e7849106ee15fa1edc3af07522b347a98b3f084e0f521ebceef1cd10f561d78b6507522b345f3886d167d0ebe5b283a9159a0edc1bf838d071e0ebc5ac8b6309da1f043c383d504ce3f9c5a08547084a2d8c1e68af7084e2cfc0128c3087ab3eb41db43d387522b341db8513167e3a2457b83cd8922295a1d7cb65075e2a341bf8043148a0b7c1db8b631dde152c2768c910f82099c3c387a10dc212ac1e68f2315ed0f3621283a9159a109c2898b3e840713b43e286a31922238c10186d487530de41d443b793ae0df41d443af87520ebc1bc8acc875f0d041d74193806a09ec0c98178875f30a405b43a9808629121c9c04304c10cf619e8c8c872328d42d48a2e86d323f447f85a912050cf634289ad0b8a104c6454331890228fa065c0cb0d310c5654980b11509077613d81dd01810c360918712858b12c440142b98c92197215bc2230d6d0a761ac8c1a8333156c0cc80208507004c743428180263a4210dc22f043600a20eac379123d017e02f808108de3dc20dcc671155905ce134804b84d6193413585250372012c0b984d7134a048c61381d4849f106430b41d584963a143228281134105ce021826b0ace18d43b88e39002d012e135824b02e606e42cf8e8508fe093c1db8283096e12ec26784d307da102c41f81d50a4a097c109803500950a0e135824b03723a143228c5f076e2684205848e837318e429286c709ba0f2c6af417384d605cc31c83e50d8e26920b9c3e50c8a092c0dc86350c7a12dc0b980aa8373092c7428f6903720a06208848e837319140dc863e82e710f40b9426981e609aa123c3cf1fa208246718fbd10b2287424185d304ce020c6228c39089908ee1ab83a6837705bc19e419f895a19f419184970f821f0c3e387430e421be45d984e30a5a00f421583fd07a906362568c8882a312640cf412b91de09a448f41198026195207ec02f16e103162e58e828113030414081bd0661011e1a080570c86011c0628791011103e64dc802081130d040448e5906823e6409580f309fe1a2c2a7408986821efc18883eb0c2613247b085ed00b603f40798e071ca6385c35e8b7b0e12098c71185250572135c20c8e4480b70a0c12e404780ae0d04125804704aa26e4010805b0f22092c7cc834109fe03f460d854e80b726e40108f9906820c3405b404780ae3e641a0804701f2016c04480f30f2204aa044c34109be3e6427f8f610111016e1a080f90486159c26183eb00b603f40798d791c2e38ec0198e23019a01bc35686b10d821c2c1eb88f9075222646c940fd9f320d0431340898682092c08c40478496091c02b8f99068203e404480fd01e604ac347804681fb0d0426f8f99068213fc72c854e8113015c12183eb01fa02241148713134903f61f5824b04863e641a082650452005433c8837016d0226754802080af005c02b839112f1015e1a08473002d011e25a8930802f0d047cc8057002e01d41a08047184e092c3fe83690a4a0542023c341002e3e642928151008e1efc044837f07220e4c07e868d062a21442e986f308e903f61a08f9901f9011e1a0801700ee14940a8864500ea)) (q (ReplayFast.packedGroup 6 0x4c451b810d146a0f9c15b8a2f077a09aa098c10d146a0a741f3410d84c20f9c0988a2f0a9605ac51b83910bae043436e86e90d46139c7a685cf04ea2822086c10d02d628dc0988a2f0e8e0c2c504830508f60eda185c3e702d628dc0988a2f072204e20b5c131145e04341f3865100260f842e7816a82630f9c6fc8a31021a0f9c7d68f9904ce2e8c51b410d87ce0434517830b146e37e47d6813114610c2e1f3810d145e0b0e7d682230b4904364f3826b146e0c2c320868907220434504854b0bae379c511865b07c60b0c518410d87ce173c2918f51067e0e04086430b87220c2c1fa8a088723159c2fc83911fbe28c21fac3e70a72288c77e808507ea1d3422a43f5876e0fc41f3430b86160eda1f8c7430eae10f21f3c03508c90f8651b8a0907ce0f8413043e78ace28dc0798341040a33d402b43e1946a03cc2eb83e087c70f2c278860687c3152c32a84f903b50da6838838b068216e41cf819105510cfe19f8ab706d2010c2328577056e0d6455f433f86d20f8c55f8efd06b20cfc1f043e384d60da60218465075a0da455b907f056e2afa1b4c3ad20fe2afc07983e306d2338c7de85d31cfa0dfc1fa827b1572074c44143e3875a010c4fc820d13160ef61a08c1a875b0eb47cc8abe875b2af4079904f15750da60218c4e858713a4161435b8d0a126c646433d8d0a0cf219fc915149e04b419f8dce850703cc198827d050602ba181c8ef12e2041c4d94283820e044213ec0f31641086e48f812d14a907562eb83348097012c51641c58e9214b20ddc03508e9012e2478a12804313cc01084f1008602140ea84eb037e012a095c37d11dd012e279802109e2012c4ac4095831623ba025c4eb09e613c4010894900961094655893f06aa106c3de404b804213cc278895b038a32cc5f390bf1e7e1f0449f80af0a961e1c39a89510b7e0ef40954021850613cc13e809506062434178804b06b6253c009865307d600842688c3b045a24f2010c55d0042149428b89a51bee24f425d8481173e086c0dd430389e6025413e835b129e004c32987ab0e220fac021808505be14942ae802104120df418188ed01fe157c350402197fa00821adc4f3012a09f413486530f561d5c141826b20e205bc7698e0d12790a0e279809504fa0d6c141894e86b713cc13e8095123a100c1bc8084850713cc13e8095123a0de40428c6304d509f6009827c822b0de408a427d815613cc13e828309d6318c0df8d2a850709f427584f3037e02ac48586571cf6332c48b427d84d613cc63181b3868233d4023418b86fa0452025c4f309d602544a3804b128202ae2e28580809713cc2758013012a251c055804b128502ae27584f3128a004c32987ab0eda39d41048787012a251c83d842501562494213813d126e02145cd8d28812b13ac27980951ffe25120b2c08506fa00d446e41158086021204ac4f3216e004c32987a91cf20254659900d12523e3c4a9409584fa004c32987a91cf242dc279864519661a04806837f0366199425b892912a609ac37b8165108603fc08a808506fa0de47a388eb123608240c585cf012906ce00986530f5239e47e185dd196609f43d5875709e609ac18881b3127509f600986530f5239e42798cb31299067e0ba86c31e0104be4a089270e06253a042c12f033e240c13e8905050623f404283e284fb43dc097c369120a004c482812f11ea067c48186530f621a8c1ed832f0c06108447d412f833e240c21f827d141e04ba13ec90505060d6c47e419f833e09f41b4c9c7025d09f60cf8905050623f41e0812e833f09f4482828311fa3d5c47f8013033d09f62c184f107ce23f2097c369025d067e2fb8fc2825f240c1f888f711f604bc141827d120904be21f84ad0fb21f5447e8f8f1d9623fc2a385d9201a0984191819f092e1f0485f812f0e861e841d68bb305ca00f439243f191f623d424383db06690da647d868d06d22414239848319c6236c1bd83f088e73e6447888fb066a3e342e983811f7a0fc601a88f286d30a0c47e80131d72120c646427d8ace23dc48184ad1fbe3e6447f836911e215242ec900d092e1f043e187a10e460c5c13e43e78506198c48242838ca209ac1f388ff04c2152c1418209133106ce75c8ed30962121424581b310150f9e482906d0f561e1c130854b00263a1c10483e70bbe16f413388591dda240a1f3c90511b609ac07986550f561db43c382611cea08241a0828f133223cc28088fe87c7004c30f88f50c0a23ea1edc5d704c10eee34781e10c650d6e47a808586b63e3c47f86530f621a8c1f385cb04c2149c042435b8b5a16bc47f8f8f11f90d261a483da86ab0eec4ac42f7871e0e92101c68d040614642e386650cf6191c40a42038b8e1464332867b0a3214320fcc27706ed04e62eb85270b9e0d52099c4ad09e903c62eb820281df20940638c56818b04cc1f8855c816303144b982b70161031613080ef018a11fc05840ef802e287c0778a2b1fe22842062c521002603bc05886430cce1a3c0628a11002e287c51581e10caa1eac3a1875706b503be058864305ee28d407880ef01ea17344b740f185ee28d428a80f1016200840c381f91d2e04e217bc0f10162008429482231f6d03c605882f701e10d9613b838d06e908be1c5822f07c6062a117c5cb045e025604a82a885ef172c33286431492) (q (ReplayFast.packedGroup 6 0xde419f836d10b6198c03e892109fa1fba03bc0890d12190403b40898086213c04488d50086146c4608035030e05c43b088d882e3061c03e808100f601fc2fc85d702e23f9c445837f012e0f7c1ba8a291af905c6040807b00fe31ac5d040b38086213a044c37910f901de02184490d9501d60218a0480b70c143d5876d062d011613583050f5239e41be8045050e00d4631837b0cfa098475685df140205cc4c04045808601141358287006a03cc1be820109f615b2022c65106fa42441b1830a80771a347dc81dc8037006c7628c1b0069006e09f801b007601d460d805b008a266203acceb082a4342022c0450c9a01d202dc01b00761a3402d860f0c2216e43f9840f03ad016e00d803b0d1a17ac3f986170832392201dc01b0d1a098c79482490fe631d430b8ea31ee9006e01d83671eea307434680b3059a36ec60d81bd099a098c193832b037a090c6dd82650cea171400d835303f602244288bcf1e8500ee346813f007609740e284190c2e1844335879d0b720b240de8047072900ee1798c1b00b64244020803b027e09543468c1d02e2185c308866b0b7201dc4f580470ecd05c62078495020a34fc7ba403b815e004c7118d931c2e3c3415688f9131e274c384870704da2dec7ad81711c0a095401d8dfe85e73c5c83f82cd0cc61a3405984190c2e18443ce85b90ece27aa02dcebf00b50aee0b5810c84fb3df4154423380521fe46b5422786f228fa00fc01f006907d65ee8bdf0cf5071612b8e4882cf1ee41b94141825a059c4fd41378542039209acbf50c32132a08ec37903e10366258808e81a7010c05840c780860c2a03ac23306820bca004c0ff0222010c1988107023a00240098075018e14940d1816f01a62d542be8b451f163c9a069c52503461d3c06940c7823a149405781110b52068c0b7874f018e2d24069cef509d6108c20a8d5c818f02bc2d48043022215f459c86650a2e015c06c8a8680eb03fc08880430662041c00980af0012034c06385a9025a01d454340c7822203fc0218331020e002400980d3025a031a069c11d022202bc021833101a604d45af854905be04dc5a287351e4d04de49090a70a060c2209ac0af023a04442d481e11692036428b81c51671036605785a900860cc41e583e515d63c4c24387630eca1c741bc8721088e2b1c22a842517362ce2069c11d01a603640f08b4881b3149406c84dd0956158c29640d996be02bc1f28aeb090e17ca069c0af0b52031e5498075868202da004c11100860cc4083811d01fe071c0a0814700ea03cc292800917b6031c0694009838e03cc06c8043066204440048517026a16ac2d6822710122cda09ac5170a4a034e0888269044e2ccc4f881a28013102420984171ac6359423580d304d2089c32b82df0f521ed438b81b1063e162c15d800881b3149409a4075838e02bc2928381018e04d429280af1ad201d420b8411083204dc1c8824104ae07d46e28dcb1b7218045af40c781b23cec063827c870302bc0e3811107020e0c79d827d9ace373412b827c87071494057838300ea104409b82430723375c2c58dc087070d046ad43818a4a071c3a781a284fb359c6df840b0b16375208ec27d023a2c8413585ad16290446088895512960d6e2d780ae869b041c1f9431784c2004c73a429d8b8a190c6fd41f183160a7432489191236177c2a8831682cb05940c5829d0c9224640f8891d0a92209c18bc18b053a192c48383830086021416f867d0f821e842568021122505961c0818b053a192448c81f1123a010c2e48164853b0e4448c831712220d340f8891d0b8e0e0419f829d0a4e19f43e087c70df214ac241835b122e1c0448d435b92320c5c48881f1123a0d6c0c5434d8ba60c5c488891903e22474306818a862f246418b85df12350c5e0c5891903e22474342831709061ae44898323079e323448b431787020cd419f41f18bb20e0c1c0833f053a1f843ee900d0f821f0c3e287c70e861c8439186a30df235c40108913176614b42568eb107da328401e8497069a1e842ca81f1062e3b921c1c66303150e064e3818a853b062c14e83810b06245a1c0c18b0706062c14e802106b21da214ec043010a246c14e891d12260f8c19f838107963ac425087408703062c34383e1122e0e043358d6c87c70f8448b852903160b0c0b2429d87c2245c0c583c100860a740b243e183160f841c1c91d0b520e0a1f0c91b0a96244c0c5804320fe021448384ad213a1bb4848847b12210e467ef818a87073f7c48c418b923e004c1c187a91cf2062c48e8cb31235062e0c5897b0722247a0c5c18b11b90e4619f819f12350e0e32a891e87030df41c088dc833f0e0c0098529072200d40cf43918722004c2e486550f5239e434685748723004c29483910086021432a87b10f521a8c73c83e10bae443c33f860306f20dfc241816507c610d449343e39fe60f8600983910086021460c83830eda23b44a7826b1cea08241bc836912390e4600986550f5239e46598383056e23b21c1c37b050e14a41c8419f91ba1f443e98fc31d723ecc75a85e30bc2034c1c1819e8723010c0b243818a423e5a19ec6ed213908fe0a1823e84f3199413c40658a4a0192109c5af0c0505b6109816c861702c45254231846220b2182c0f30ca90a76111833c84eb338c7de847918a905ae1bc833e821b) (ReplayFast.packedGroup 6 0x1cd40c5401192b200ac496801100ee256a008c0250022010c0428379037e062a015c0250086021401590d7023900ae4ac802b12a2152c4ad80250086021401086a7095618d465980470f860d74487402b802229243de4025812a00ac212804300a229241aa87270a36009408a818b030e0cb41ef405180c601441338f2280a3018c02180970a4e00ac2128b3b044a071c028895b12a2295c2418011129225647638bf10a5d018e015842506aa045430a818a80a3254402887730dda24d4021806308f624b2031c5c91e46149c04b83331f9901460158425126a2564123892d0a4e025c4378f83167500ae04a805112b600ac133893512b2010c042806312a22dfc1bc87890f1a062c38f86f5048e24b47fe8203127d018e2e4868d1fb230d40118ce30c1e12540c48f9e80a325640158267012a004449a89490086021402887890f1a1c7c37583790316018c13b8cb512a201ec398892c80f7149c2e7886f1c2608240e98d0707960f22031c0111292020c5d08e0a80a325645bf83c701022542015c095126a00444a4802b041221644ad805112a210bc49683cf02ad01467d68094805702547d68095126a2564021808512a2152c1bc818b1e4600ac49685c9079e0a9c0418f2a8057256c4ac8be7101a24fa008c68f002200ac3938094805700441e0895b00c601ea008c0a3011203fc4a881e10a42018c4968959126a0f3c0088083034a05bc015893f1d423b34888402b83c214840088083034a2544031892d126a0f3c021808901fe25642a58085030e07c41708132802302240318043208201444a8892d126a0f3c07f81e10a52026c01285b1002204a46bf8d590056073a04dc92d127e0d544c68ea0811325644a8854b00c624b404480a5013624d41e781f1126a010c04282e104fd026e29081e1034605bc5ab808300c6026c05984b71e0902ce4ac892d127e0d54258844b178e3a02052c52103c2068c0b78b570106018c49689590cce3e2c49f8355014a24d47d2807b12b502961e78c0b222102264a88043010a0de414c818a80c7010c042806310de04aa031c09500c603fc044809716ad02260218085023a199c044876b0eaa24b403180ff012a1a3c4ac852103c22d5c0d18f8b054205bc49f83c3222224d2031c2090d1e010c04281150316018c04487750e0a07842db903d121d018e08a818b0cce0254021851f0d1e07840314089811225444ac8209125a3f4449a80a38042206204dc3cb1de9022604a80890c863efa044c11503e102066fc80ae80ff0fc426a8763180501f6010810280f7256449680779d1224fa031c609012e384a005c00b02321eac3c3806300f620ec03b804300fa02cc0058e0d04d501f63468089089241d203bc7ab0eae002c03e8081008601fc0518c2904d601dc451407f8f561d5c3c38043001601fc04d826a80ff01f403f88a30112231486b88811d0218646a0409b8f0e2e9c614809a81471d5c03e8081014602fc1bc80a4817f1d5c4338379014501ee02180bf0f561e1c38e800b00f60adc14e407b909620042e6808100f601fc5248889119e112c2e083cb0aa205ca05fc6430f561d5c03e8081017e010c1bc86430016194418587ab06f21a3414d875700fa020428486cb106902fe43b868d0b8a1424365886a814b2dd443540a380fa0204052406381461eac07a800b04d62314005826b017e0a1c3d580f50a16190c031897f0f561c74040807b11722e84524888481eb1e1c3c740bf8f561e1c040807f0b7e02fc40e40a590622dd441a40a38f561e1c0518ba7014a02fe1be8392814b1eac3c380a3174e1d5c40e80a51c1a11da052c7ab0eda028c05280b38f0e2e9c04d40a580c6002c079807d010201ec54c8339062614c410c8209177615bc0ef8547014a37a40ca8d8c814b19343238a27078a00a2051c0430f56028c05282610f56028c321875710260df4285881d016622e407a847681671d5c38e807d010201ec5d08509110a08bc45340a58f0e002c03f8ba317fe136c0ef40a3918a002c040807f18ca0c1204dc6ef10e902264388379107901de5ba889280c7020403d807f0cce19943998063175e01dc5e040638e66117c3328667012e05f41b58285001a02fc21c400b8016271c0314077a09209e2031c8d50086213c031837f00160784347808100fe0de443e838f071a3f9c46c81b51e91018e692800b811201dc09880b310fa020403e88ad00c622745ba87570ec61d6439084af02e21ffc04d800b014a028c10e8c230a5a34b424e80ff1b66213c0e686e51eda3d041ff842b0b1a0d72059c077011204c41bc80b280c701dc044813102e21ffc031884f115a01f4040850906f221f43ad86e900fe07120b8c08900ee04c4456807d010201fc021884f02e22274284875b0dd20de443e81c5837e23642df88d482e3041c61241318086198c77e813102e2071427887e6838b05c40e283790cc60204278886706da429c42a41c58cc613c44184171889201f4040807f16ea3fe43ad83cb0dd205c41308ba7107a170c0b9cf3103bd05c6040807d16ea1d6c37387590e8a3fe41e586f5095e1a24320807b101e0de43f0836d05c61f6c3f190bb17421fc43fd901f0a8e4272098c835026220d477e87eb02e22234344866708920f0a0b8c37910d60db4764885682630de4435408980ee230445080430262))))) (q (q (q (ReplayFast.packedGroup 6 0x422c20e846b0ba60f2c1a98b6f18e600c45b486ab0d5a3c6435f88df1a6e013475f8cb70d5209c464c8210810f00145cc4071855231cc026803116d234dc1948c46806f3364002c037000a094c65f4037806e00145be803f199a161462e8f5d0d62092c3628142806f00145be803f199a033c2c286750bf6336c2cd8cc5083a00dc1298c5d1eba00c43568b711eb633240268bb105523afc03d8086806f32fc002c585007e01c400285fd0c02351c2cd803f1a3a1074713807300621e045b886ad1a5e3d6c23e804d178600dc21f8fe0800b01c42c2803f049603f4159816704a6050c71385850ef61b4478c86b300de1e04002807318ee09cc2cd8c6882cf03f4159858500e200fc1258ce902ce33dc3bd86d10b363c643598ce11eaa001413940fd8b0a01c401f824b01f9059e2c2814281fb389c07e81438b6a09ac2d940fd8e2a3e82039cc6d04a633a2038c24b0c82191c01f8b8f0c020c2c06a8585046a190c038826b0b662a1438a86570e121ea438b873b063501c65c9803f171e180432186410cea191c2da8b5f0ef63c645c0825316e6042c253840905522e2402688df171500fe0398b9300e600fc66840538b520d6a01fc05301fa00fc0668d5100de1ac4362870b00e6107c6378d0f0ad601c40a181670bfa291c6a741678c8619045af82d501e61ad465841438b0a169c2d985fd1a9d03f603988d31a6601cc5c98cd100a631bc0188b690d563c642038d2100e235441d98847199e161407e8d4e82172dcc2b58b8680e701c4305807280f701ec5d88ba505122eb2039c40d00e2354402986430c4a188432086450cea191c2ce8265021601cc15482a50d6a3ddc1908283064a2fbc0ca84ff033605da039c0531aa2103403886210c4a1674321864100263afc039410b8c82190c33a82c1054a004c039ce6103fa336c63b8289197501c6029825e807f075c5c3803f16e5014e039807104a6188431284070b46190402980af0bda02362c4859080a701cc03882530c42189402984070b46077400985ed1a4e34dc5cc8cd9192e355c15e846f019a207a038c20700e6354403882090c4a1884320808d1712094c2d1810b16ed02360468d0904121894310864104a6168c642810b828603b62c580ae811b082433b86430c82191432381fb04a600241988143015e059c78e806301da0a1c046810a82cf2f942c58bd4828728cc32386430c820cc40048da4821718a432080af0b1211e40b3810b198a162c63d410b8c8619040668b6d0d621c2c16d85a91f8901c66a880730c8619142068b9319a2343c0668b6d0d621c2c0388bed04a6018c6478287055e0b42038ccd116da1ab4364803300b2190c3208647001216141018c0f0286038c0088085021603cc13484c500e2242a101ccd10cee094c09d8c8f0622080a103c35700e507ee31286211fb9077632186450772113c1fc407383f62e0466f826319e6101c67080730b0a161c67b80fd88f20b242f8407399be101c6708cbf019a19dc321866f0c8a19d432381dd190e0ee467280fd11be07d439790410d6604fc03941dd997e033466f844f03ba34d46724203855e08f45b441fd8c823bba0fdc0df197e2e0467b8cf316da1aac78c8c9b19c2103467641df819a166206fc66f01bd077666f84571769075e019803118cd073e56985d715a107362f68cf6838b17b47778cf6837f146c2e7809708660f6423141bd81aa022a0dac5d70f121f0c1e841a59bf23eb435280ae83130dfc692417d92da0cfa0bac9fb155e2a9481b891682e709ac4b44171808625a206ec3bf01b904ae095837912da27a2095cac515823c945614071a1320ec401980710d5604ac2ac894c82d31a142e286170cc6106433185c50d0a185c20685c50d0a05c41ac816882e3114415c41698d0a098c1a4826482bf0d6400d4115822a0e220abcb050bae2c1a07ac34101e9052e1e083bb016104561678114826f04c468c400b80163c52098c00b0d2904ae0058690823b002c0ba411980161c3208ac00b17c5041600582d681ef002c77940f58ab6190c32680f501ee15ec335824b13da3e042008f4a81ef156c835864d01ea3ce41b383dd022a0fbc3fe8cd301e6156c32184090cc203dc7a540f5822a03cc2ad86430c9a362407a90ff1f4e2bfc1ee866b13420414204840b01ee1f9412683af097104562ad906b19ea19342ad8643210a166c4f68401022a102c79441159e9643fa07bc0f7144e3c0c0b48010820b156c83541038a6e14d43cf845880971d5c02540f5857219c47d340bf8086347a059c79908f5029655a80a380860bd204dc081040d00b601681ee812b28941bc8aae8113041c6d2408186fa17d203dc07b05220a5464f407b98b20a3462e40639e3a0c1c3c940578bf216140a540518086015a01cc689074e014403180390b4a0a8a01cc0431f32198c0af80391e2e306c12a841909e210442f6810500ee290c58f8a8b1d92255203bc0771c4a180472340778bf617f470e40639dee18c43158f990d1201dc1d0403980a2229477b86310c563e643318f170d12105c71d83a100ee364c01c806280ef06f432080e5026e064414f825d058e3f02031ce23050e364c0318f6303fa095415140639c0a0abc3a840519f323c5c344877f0f6e0904131402b876e2b542438b06804b0e343ef401180860214012801106f2) (ReplayFast.packedGroup 6 0x28b46b78031167200b4571835f168603c41bf8d25006f43bc598403380662cc4347803703a2004201bcb43008628b40188b39005a2b8c01b8b0919fa0d3201bc03303422cc2019c02d15c6010c516803306f22ad45a1803721de2d1201bc043145a29dc33380bf00622ce40168ae31f4a2c247e887750e0a40f40838205002100ce5a1802d15c600cc5a28487008628b40188b3906f22ad43f48da300a500ce0018043145a0de455a80bf0d1a0bfc0bc40318086000c05f85cd005a2b8c64a866704ea2d0c5a2897f1662121c1118cb5034a020c3c686eb089a0f2c7c2402d80662ad40168b4500620ea47de4033800600b47c48b4480630dec4df402d805a2ce452480be805b028c55a802d0ce200c43c38b430532152c5a0809704ce0a9a018c0bf012e173c15385cf012e00c4029852704ce00cc55a82771686152c5a087890e3e00dc01783c8806f173c04b83cb207215ca019c35f07523d7c2d08eab14ae101c4e64031814a1e5c0188097017d00c6018802d0ce2149c2308b428063120c8868b42805f074c81a402d800612f47a78b38801729c40b48a74801325940228a24800b0d644738dce8007000c00284191a9100160028d490006104469140059a92000c3208645000a13fc0b18cee800b19bc33b854119de0fec002908b0006190412b808d015e195c3d986d9005e3542002c003000a096400180310cde19d420c8617082e10440028163005a22bc33b86430c4a188432086450c8e04840048cd918e6002c18180fd1faa0a5422d80411791002e00180310cde19d420c8617005a190c320800502c6189420b8621082204840048cd904ae325c1578d271a2e0eac01e88af1b6a350c23580d518e60a941378fd50016110469b40319a9a22bc00280030066095c0184033915e000c207840b0cde19d430b86430c8233440198c6e805b22bc00280030c8619bc320867504ae00b46688c6f1a9a00c4207840b0c2e00ce69e8d0f0c0215ac5af4031991e353431286210c8234842d180ec805b001401686450c8213fc001841903c219bc7a4402d8006058c016402f8006105c001815d038e01a432186250c4219bc32086750832104430b81210012053c088402d82b22fb2002c0030c8219140028ced00f213fa002ccf3197e037c67480050a52000c32186410c0200b4208841719c2337c0d58e0504aa31842b5801316bd00b606f853a800b19d43bc400399de2e5402c8005000617e433786410c8a19d42528d49081a104c3078cd51a26348c6a880cd00660eac5b686ad0d621a4c38586c500ae00b46088f9102b605845f78c4d01c608fc0d780d102620c4468184e103ce0b941658251179e324c0e082af03e630bc02f880300d900b666a84710e76340a002ce8b000700b4001803f172a389c66a8005009200c4017806f0d621c2c32380370c02314464b8147055e380c04240378c8231246a181470bfa004403588ca80630124001803f172a33543228647006200dc6248beb19f603ac60681af028a032a024c03f0092190432281e109fe34f2024ccd5000600de3008d50805b19bc0e840038006261c00186410c8e0c2c01f8b951c4e335400286430cde191464982af06820d5c1d282d9062a0dfc38482df0d261e04037802f006640f43878717063a3e5461b8bd1188641040318225190d000e01f8b951c4e335400286430c82191c0168341072e0c5402682870006320415882d90e121a4c4cd806f005e00da001c6430c8e0abc16c87090d262dec3c0899b00de000c017804917a62f8439f831902aa2f32026ce2705b61c243498b7b133601bc001802f006e2fbc024c44303362e7411c8bb8806f2ea40cd8bd4805b00fc5ca8e2719aa001412d8e05055e00b409f86ae805b1904323830b0cee19bc33a802d03ea00bc1be81ee805b190c3228647009e04a439f819b050e00b45da400b83d2017432186410c8a191c1808a051416021471e8a0d020204dc0058387203900c612f8005800a00fc01b8ccd009201cc018828900f632b2018c03f0062389c00286430c8200dc6a1804900e61e04358870b04a6333432286750c8e021c15482a50d6a0c841a3828319fe2fac216819b1891012601f8ce9006f00c40028037009a01c4024807b86821ad2024c07b01fa033c1ab86430c821914323811100122f4c0cd8049025230dc075814517f1033e00986470c8619041988645041a2d7c3008105068e0c9414180cf0221041600986410c86191c198820d16be18042fd8cdb0592094401183570c8619043228647001216c45ec40fd99b231cc1448cb680e3013401b803f0062389c002867506821ad4152808719b231cc0388cb6819f2f64600819b028a30f2043c6430c82004c73040718f020ab4358870b1be9013601b8005006200fc7138cbf18c20a4c3c086b10e1632fc16d8cbf0bfe073201bc00504a633cc0098641038900c60188253170100c60028b99002619043218b7d007e2e3c3008b5f11ae191c19880d50cea09945b9810b094e083415482a5009a1ad45c58321064a11a45c28b6b056206dc0824005800a2e6401f8087006e00142c286751a8600c46ab859b1a4e1074679825300e1021e01b8005007e021c067859b1a86355c018c03118e6094c6794031806217fc15982931009033e01f80871c4e091401b80050b0a190c3238d431a4e)) (q (ReplayFast.packedGroup 6 0x3c7c417802904be0b1c3ef8c4b01521cdc3dc837f06b2086c340837900961f0202dc8190832201a026c04d00b501565cb8054809b018c0328b5d000a01342938097007a00bc5af85d717ce0874212816f06ca0f32026c04d16920d2c20286f50eae1f1c3b186810cfa0dfc2e98c9c80cf171c346802080cb018c033851b012e173c03281bf00d209f40d4406580ca3f1a034c065158e199401f839d044e06fc11540658b9e025c0268b4906a20192033c04d1692019c02fc68d00bd01365c68a870d1e0784290804316ba28fc16f805b009a2d7c692837f09da1f0c38d831d047604b44a8405b958e0de402d406796be2bc424381d516b9019629480410a4e019404b8005005e061c1b281e31aaa03041cd843107bd019603f8b1a80c727440218eea80bf1724027405b808628fa02ccea50009015e2938097005e199c0198371003e07e2019c5cf0a3e00ca014c0291c25015608386ce8007000c08140538006064a027c0030d95013600182b48093000c3f6404180060b8a01fc0031d1900f60018f888067000c5bc402980061e7a010c0030cf5005687b853d018a148c1f2802909ba12ec255807d006638e4077803d004200140f280670126025c00a803f027a07dc0208049019204b47eb8921092e1f240478d9d1b8621e4569846d09162a0a024c33f1fae29fa020c26b0cae1eac3d487b30eae1d2c37c804108aa29e2020c507105614b201fc021007a148c1f2802909ba12ec0198067012e013a014c0c5005204941f2803d006600fc020817307ca00a401f8041024a00f423a4041804e148c04b830f055100fe0928033007a173c01f402987ca008402485230082019410a82ef024a048c08983a308321034014803d0066013c001803d0066027c07d864f03023c8a020c03d0b9e04942e5804080930494019803d012e01242e5803e8093025c01e8123022600a4092830d00660bec1f2804d009215742b08ec104160e640b980b6809b000c0928097007a066c01983e5074a19a4026863f0aba013e0b98474809b049404b8033007a193c7c78173024a06ea024c125007a044c04b830d00ca00cc17d80490786027c6788257049e27fc0034049800600f401986690c7e193c7c7803e807b008429e803d07ca384429183b5009100f629e803d0a4614f4010804d022600d4027802f06ed013e70880e7054d01361f28e110a46009c024d051007b025c01a4021807a0082023cd691bca378c6e981df1b8d008646484eb006a0f9428b812500423e3c020c033007d008646484eb0066010c0628021012e00d401fc1730375008606280330c9e2324010804307ca145c275821f007a00d43c1803f016a06e422e818f084a0e941bf81bb0cae09ac3d587a90f0e1c5c095403f80060f9428b811305da232425b8665083232ac12f843303fe00a201ec0970b9e0f9428b81bf05da044c13e8028806f03cc02181b280670f9471c8043068233c4023402b8aa20c143d886a306222e8c2ea8555135607ac1fe80d5005500c64e98eed13b100ae04584288017249c197894080131a342e48574800b002400285831f320f5c3318efd09ee00240188169001600cc0c6802b066900ce0048031076e29bc0198b2b0086043401b8551165900de256833d1ef500ce1a7810d02d60b0c01a400b801205a40058b2f0bae2cb2005c00902d2002c3a686f10e421d0c3e387650d0214b4295837f038e00ac1458f7b14561c0c503400b801205a42b38033006e17640058ed1160d00de5398ed1160500ce2e9800902d240241fd88b302ad00c60048169126e24f4491848703aa24ea002c009138e010c0018031001200cc33186891dfa13c40028085142a27947eb812d095a27dc27284bd0e9a3ed450340058006002433184f11dfa1a240198031000a29bc4848a65031a3dec08383790ba61d0c4618a4d0ec60dfc25e852b193a29642438a74800b002433184f11dfa00cc01880090d120014764803706f2059201bc0031d920b7c25e8923079e09fc2a5893a800b0024344892f025a0012019cf99001100c600486631dfa13c449c8b0100862894764837914e20db4557402d8d0222d423d4009808600c40198095005a09ac1a08791005a00cc0188043006e02040044037805a09ac18287b30df20d040218037021a00f4104886f140e306c3818a2a807b010c016805b04d500de016826b060a1eac3b680f3006600dc10483791cea2ac201bc02d04d60c143d986f9068200cc4378379067e2a5c60d8703156500ce3338043005a00cc135838b0ae2011a019c02d002619543d48e79006600c4599909f166900ce018802d0066000c0168da304d600c459a801314e2199c01b8277007a413c59b81791bb217a478d803a807b00b432a87a91cf200c401e4037805a19543d48e790f621a8c3d58711006200dc01ec5c919662cda01bc0031e462b7c0218a2512fe0a945948209221e40f459b82051f4a24e40838b008067010c6d1826b0cbd00c601682b7008600c404d829d1cc500c601682b7008600b4009809b006a0fdc347814b0a9a43b2016c003017e010c5168033041200b45a285c9054a0aa41bc8ab50d1a199c13b80e505ee1332016c03300622ce40218a2d041202fc01e856b0ad2014c4cc8a7705be0de455a816d16860c0405f802d15c604cc584805501ae13ac01b403d8086) (ReplayFast.packedGroup 6 0x345ad8b470e062bb2007c00d0006195c3d48e790f561d5c00a800919662bbc39a80588017000c0d08003002a0034021800b001e005c85b8a0a801f000c00a800b001a0df44e790b71339002e006804305550026006800b001205c2005c00b001e002400180ab01ea000c021801506dd003e00780028017000c005800f8012187c025400b8016000c07c8229042e1c4c004800f0006004c32987a91cf21eac38880f904120fac02189a5108a3edc07f903d086d003e00180ab0017012c004c003001a002415b8015001600a401187f70cae1ea43d98e790e2e1be4097800f0056332c3818a5c801f00343eb817d14f1002e004800306ae01e408d4009806e339c02185430575000e00182b70006002400680010016149c43780670412004c32c87a91cf2003c0448b1919662c5a007c00f003600344a0819f1299002e006800f0036007401e83050076002c4a7403b807a0c143d48e79003600743d5803b0f0e003402382f11b46011458b86fd1629011e18287b30df200341d68a9b0e062b1201ec01d001a003c32b87ab007a011c4a780451631011e01e800d001e006c32b87b30df21eac00e8047008a04ba023c00d0036195c3d986f9076e1c0c56b40458e86002408390b11a8a12ac61d8004807b0034007803b001229445528ec9122d00ee1bc8008803b003400780030012010c2e4868d009e338c6db8495003a0de40ba401d8b92000434680210f720e9401d819d0179006e0148002801f000c1ab81d9002604fc14380791af2388c6f88f930196033435880a71f61000e00e804501f20824004800300860df41bc80890026006c827800f1f6d00760248003807a0114004837906fa004c1e0868f000600744c985451321000e34780f9041208a429081e1074a20644038da501fe2d5c0d18f2d000500f6022803d033208a410b80431a4a0dfc46585d30f22094c6ef85a1080208c4100403d808a0f04093803c808b0024006804520ed00761a0801c808b002402280470386003437f90b88097010c0068968808f0024022800d0ba21d7a022c009001a00d43af4009808e0adc02280090093010c01a8200808f00341e980458012010c084810c8013002402180b104c2175c01ec189119500260048029001a00241e080130caa1ea43a5804312d208140f08c29007a02142f289e908aa0012004c043021a0024675848318590026021810d001a195c3d48e79001208da015c00d0e062a6a00dc26106fa00d44c8400d801a0004135801b0ace14fc028402380023e9200dc26b00560c143d587430eda03cc00d8135079e045c07f83010a62076a00dc0450046006c0068047060a1ea473c8369153a32cc54f4047803603cc18287ab0eda00ac0228757041239d454e907102de343402340458036008c01583050f561db40798045009608241bc8317022e14c407f800d04322a6417480f3060a1eac3b682090ade151c3a18af91dda2bcc32680491a8a0012025c3130ddd011601183050f5239e43d5876d01e639d4104831306f232cc058402b8056006c0118adb008a2a541bc8074808b0c143d682f1036a2b62015c02b008a011e7068004808b00ac178822d060900ae0218023060a1ec435180f3001a1944087802907aa00ac887826080570c143d886a301e6008c021810f0ca2003401483d506f2443c5534023877a003200dc023001a411c006801b04d60c143d5809701e6173c07f90390c35008e00d826b060a1eac079800d0056011407f80230c3501162938097034e00c60bf8183012e173c791827d03f100ae0068015003609ac18287ab06f21e1c3b680f30ca2062c175802b0c36041c553402b801a008e104886e8037010c13583050f561db4006886f04120c5a006c00d04d6006c01180431852165c1304023808630fc00dc26b01e60c143d5876d1cea0824189800d0682006c2548045001f08140cf88e4801b00341358043001e008c6d188be8047010c007826b060a1eac011800d0f0e2efc6228267195e22fa011c00d13b2003e006826b001e00c40238da31321003e13580f3060a1ec43518023001e4432011c00d04d60c143d5876d01e616145dd802b0061003e00783790045011e1bc800e804709ac1a0800d060a1eac3c3876d01e6008c00e89911cea3b1c4588280803b0e2c00e828e804700341358043060a1ea473c89811b4618da007c26b0682010c0068eed12d6092c6d18e0512be098413583050f621a8c3d5878701e60c448868ec7037a0a02006c37d001a003c02183da801f0df4069400d86fa1944063804304d60c143d886a32032084c06a87ab06fa1e1c3b68261062e1e9c57a400795262a447448a62800319ac334866d00960a9400081d901320e941d3872d0346056404f4001809619ac1528f6b055221bc0148061000209740cd866d0cca19a43358635072e00342298fe302a20372000c04b0cd6000402182a50cda19a433383a7074a3c7c66080070d7602ec671802305a6312a000c04b0cd60a947b582a910de19a4143800106ce1a7434f805d055e07a402381ad074a2fdc00380f702f6003a023c665072e0644006849f08721a5c3958046809719a404f825504b20e9c1d08fdb000e02744f5404788ce03da014c1e10d1e25d4692837f1dc634944bd88070946124c37d895d00b61e44673852103c2054c023868f0086))) (q (q (ReplayFast.packedGroup 5 0xf42a58e890bf212c402387c10f0e1e846a98b408007001c01e816f002e007402180090016152c018800b00060b7c02285d70439011600c842705890076003803d003a012c3ad86e9008a32ba025c01d1d4a002a00ec01702de007400a8683008d00761788017030605bc003803d003a0e2c02b401d85e20074686875b0dea1ba43e3800b0032013c1e8402f806e0012011c527012e00bc0208d5506ca0e6c2488434803f149c04b802f00920d940f180c10096009a003c007099209d42c2801f0016154443980db0fca0dfc01182671fca16f2013c049006e0132012cd25100e1a3c0288027004901464e3802900a10116022800a80a3010c015404f8bae0062002c50f000901362888004809710c40024049830e001201bc51b0009009e0e982f68037010c0af4013804e00da004c04900120014014801302190026004801b0a32173c04b82a9037e09f41108c41097e061428740098bf2002401490c70219004e005804b00263a2403f801a80973a2400a801a8093005c1854047803232cc0054027802e00aa011c2f9066d005e0058fbd002e338c34685c9092a34fc13d800100423ee40ce88651d29005e13a803d0a961a342e4897b19c63ef43bb8db7090612542e985eb0182008c02f8fb906fe00140138c131f1a005a022c54b04ce3502003cdf90065000e0018006807b000c026403b8006073a008c003002100de0018f348067000c057402b800611d2013c00319f9007e0018eee803b000c56e401b8006284a00cc00315f9005e0018ae88027000c510400f80062a82006c0031555002e001800b0006004c57d800f000a00340148b53002e0064008801b16ce121c06c401b80060064008800f000a00340148b530086098434684c100aa2c9200cc1d1000607640098afb001e003401480050ce61a3405c8019003605bc00e8b250c760244107401d80062d4c5b384871866343200dc003001a00a45a9801315f61a345b384870ce60764007800503460a5c07f86cf164900660078005001a00a400c8027003e08cc1bf816f1041004e3338012802f000c5488017002241c40b7838b06be0034014805316a6000c007800516ce2344410857d043a072c0e485db0bba045200bc0030b1e0d0c6d180b68027000c0078005001a00cc00a8b5300fe2c92007c003001e003428d81871c1a2a44009801710d20244050811f04c20fa4061812300223b245924017801a02b400740138a36061c74b80ac801f000c005400d8086000c840400b95a2010c377400987b60c2a001c0030012002c15b861f0069002e004800300161a343b884c08017000c0058029002a195c3d986f9001e) (ReplayFast.packedGroup 4 0xc00080430d12271c020909112e6000c00380431dfa02144e3810d000209840068963001625ac2ea818c801b000c02189c707ae0004344804112d2000c02189c70d120104130819706f63f7c4fe400180061a24000803e80173f7c0014009800618ac79e4007a1ee000a002c003025a0b7c344810706761b5c38c814917220c72001c025000a010c015800700060054002804300120de4009833f0076008c19a40078086005c00c4003800e010c015801d0042009c014800306f20cfc0058a491bf2008c2f980328017009c0018379001a00f4005800f005e00441ab81d9073e0dfc016402f807a009c0018379001a002c00783cf004200a419f8db10e861d8c381400b807a009c0018379004217e400082fd007e025c293886f1e4608240178e13001600ec1d48f5f073a155c09c8e4d006630ac03b402f8b9e025c1ab81d9088a10ec1cf402785fa0062011c33f090e003a010c0430027001c009401f806e008200ec043001100660158007804a001601a80038052000c00f80170006009c002837f000601241b2800b084a0efc80b90c5006600bc31786390b390016001803700920dcc31e80048007005c0058023003a000c00c8427000e00f42a580450c3a0b7428283730dea0dfc3e386808047000c011401d8006008c001800b000e)) (q (ReplayFast.packedGroup 3 0xe1c3a187570db61d940a68119023a1cf436f848d0d3600dc5d9852d01c217ec024813b1b5d002600180431dfa02144e3800b001205a483f89e9001a00d40a040098006002402189c71f6e000c0218261138e43bc08640098006010c13089c7021a43bc001800b0086098477e80850d1228f47cc85cd13de0024857801e8017000c02182611dfa02144e3810d000e002c8778a1f001a41fc4f180351fae27d2006c0030086271c651810c8017010c130800308f61d0c3b187410e96010c4e3810d1f320f3c05984ad0a963bf4042802d0646418c2958ec30a5a139415f81b10bc20d8407481ed05ce1224411811c8003) (q (ReplayFast.packedGroup 2 0xc01c800700860804001803900020de400481d90002010c0f880051089002645280028003000c02180070002271c77e810d010a0024502818d00163c5c50685d900362842005c003008600240008efd010a271c0868007140a06342568829068a27840968fd7011e3b0c56489f308da1d343a98721070a) (ReplayFast.packedGroup 0 0x306b2000c01c800107ee0022000c0031f32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31091 : (runProg 6 (evenMask 217) (s31091,get4 s31091 0) p31091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h47 h63 h64 h69 h78 h84 h88 h96 h100 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u107 := (R u43 Z2189 43)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s31091 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4191,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z5337,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1794 100),(R Z6190 u88 88),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2897,(R (R Z7562 u44 44) u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4531,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5494,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z2024 u111 111),Z6414,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z444,(R Z4795 u117 117),Z444,Z444⟩,⟨(R u30 Z1305 30),Z5762,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2295,Z6584,Z2295,Z2295⟩,Z3533⟩,⟨⟨(R u78 Z629 78),Z5219,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u63 Z1566 63),(R Z5990 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2611,(R Z6955 u44 44),Z2611,Z2611⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4247,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),Z5380,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6248,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u121 Z2949 121),(R (R (R (R Z7694 u28 28) u47 47) u88 88) u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4623,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z5540,Z1121,Z1121⟩,⟨(R u100 Z2073 100),(R Z6452 u88 88),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3333⟩,⟨⟨(R u78 Z483 78),Z4849,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1372,Z5781,Z1372,Z1372⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6638 u44 44),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3613⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5264 u117 117),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z6040,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R Z2662 u116 116),(R Z7072 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4295,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z944 84),(R Z5408 u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1925,Z6316,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4667,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1167 71),Z5572,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u107 107),(R (R Z6496 u28 28) u88 88),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3385⟩,⟨⟨Z547,Z4883,Z547,Z547⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5832 u117 117),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R Z2504 u111 111),(R (R Z6680 u47 47) u111 111),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3707⟩,⟨⟨(R u71 Z745 71),Z5292,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z6080,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7224 u47 47) u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4351,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5461,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1974,(R Z6362 u28 28),Z1974,Z1974⟩,⟨(R Z3121 u116 116),(R (R (R Z7840 u47 47) u111 111) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z387,Z4774,Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5728 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2204 43),(R Z6542 u28 28),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3447⟩,⟨⟨Z591,Z5197,Z591,Z591⟩,⟨(R u30 Z1448 30),(R Z5863 u117 117),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R u121 Z2547 121),(R Z6754 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3758⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5316,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1744,Z6134,Z1744,Z1744⟩,⟨(R u63 Z2839 63),(R (R (R Z7287 u44 44) u47 47) u111 111),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4214,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z5366,Z864,Z864⟩,⟨(R u100 Z1846 100),Z6208,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7596 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z270,Z4543,Z270,Z270⟩,⟨Z1077,(R Z5499 u117 117),Z1077,Z1077⟩,⟨Z2045,Z6424,Z2045,Z2045⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R Z461 u14 14),Z4805,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1336 u94 94),Z5766,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6602,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3547⟩,⟨⟨Z637,Z5227,Z637,Z637⟩,⟨(R Z1574 u32 32),Z6002,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2620,(R (R Z6988 u44 44) u88 88),Z2620,Z2620⟩,Z3805⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4269,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z906 84),(R Z5393 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1885,Z6268,Z1885,Z1885⟩,⟨(R u121 Z2953 121),(R (R Z7721 u88 88) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4639,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5548,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2080,Z6468,Z2080,Z2080⟩,Z3341⟩,⟨⟨Z490,(R Z4855 u117 117),Z490,Z490⟩,⟨Z1384,Z5817,Z1384,Z1384⟩,⟨Z2454,(R Z6648 u116 116),Z2454,Z2454⟩,Z3642⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5270,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1659,Z6050,Z1659,Z1659⟩,⟨Z2667,(R (R (R Z7134 u28 28) u47 47) u111 111),Z2667,Z2667⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4301,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R Z5413 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6330,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),(R (R (R (R Z7763 u28 28) u44 44) u47 47) u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4695 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5577 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6510 u88 88),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3413⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4887,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1429 84),Z5841,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2509 57),(R (R (R Z6690 u44 44) u47 47) u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩,⟨⟨Z765,Z5296,Z765,Z765⟩,⟨Z1706,(R Z6094 u116 116),Z1706,Z1706⟩,⟨(R u126 Z2813 126),(R Z7249 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3911⟩⟩,⟨⟨⟨Z141,Z4390,Z141,Z141⟩,⟨Z1032,Z5467,Z1032,Z1032⟩,⟨(R u7 Z1981 7),Z6374,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3195 126),(R (R Z7847 u47 47) u111 111),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4779,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1265 121),Z5736,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R u43 Z2214 43) u44 44) u47 47) u59 59),(R Z6550 u28 28),(R (R (R (R u43 Z2214 43) u44 44) u47 47) u59 59),(R (R (R (R u43 Z2214 43) u44 44) u47 47) u59 59)⟩,Z3489⟩,⟨⟨Z596,Z5202,Z596,Z596⟩,⟨Z1461,Z5956,Z1461,Z1461⟩,⟨Z2564,(R (R Z6761 u47 47) u111 111),Z2564,Z2564⟩,Z3763⟩,⟨⟨(R u1 Z814 1),Z5321,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1751 100),Z6148,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2857,(R Z7356 u28 28),Z2857,Z2857⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4226,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),Z5370,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1853 100),(R (R Z6222 u47 47) u111 111),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2927 u88 88) u116 116),(R (R Z7641 u88 88) u116 116),(R (R Z2927 u88 88) u116 116),(R (R Z2927 u88 88) u116 116)⟩⟩,⟨⟨(R u78 Z290 78),Z4563,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1082,(R Z5504 u117 117),Z1082,Z1082⟩,⟨(R u100 Z2057 100),(R Z6436 u44 44),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3317⟩,⟨⟨(R u78 Z472 78),Z4815,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1341,Z5771,Z1341,Z1341⟩,⟨(R Z2345 u111 111),(R Z6616 u44 44),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3564⟩,⟨⟨(R u78 Z680 78),(R Z5231 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1584 96),Z6012,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2632,(R (R (R Z6998 u28 28) u47 47) u111 111),Z2632,Z2632⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4275,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,Z5398,Z910,Z910⟩,⟨Z1899,(R (R Z6284 u47 47) u111 111),Z1899,Z1899⟩,⟨(R u121 Z2957 121),(R (R Z7729 u44 44) u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4651,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5562 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6478 u44 44),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3357⟩,⟨⟨Z514,Z4861,Z514,Z514⟩,⟨Z1390,Z5821,Z1390,Z1390⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),Z6656,(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,Z3663⟩,⟨⟨(R u7 Z713 7),Z5274,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1669 1),(R Z6058 u88 88),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2687 u36 36),(R Z7192 u28 28),(R Z2687 u36 36),(R Z2687 u36 36)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4326,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,Z5425,Z969,Z969⟩,⟨Z1954,(R Z6342 u116 116),Z1954,Z1954⟩,⟨Z3071,(R (R (R Z7767 u28 28) u47 47) u111 111),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R Z4713 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5582 u117 117),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2166,(R (R Z6518 u44 44) u88 88),Z2166,Z2166⟩,Z3425⟩,⟨⟨Z573,Z4892,Z573,Z573⟩,⟨(R u84 Z1434 84),(R Z5847 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2518 57),(R (R (R Z6702 u47 47) u111 111) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩,⟨⟨(R u78 Z785 78),Z5301,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1732,Z6110,Z1732,Z1732⟩,⟨(R Z2821 u117 117),(R (R Z7255 u28 28) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3981⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4399,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1046,Z5482,Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R (R Z6392 u47 47) u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3201 126),(R (R (R Z7852 u47 47) u111 111) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4784,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z5741,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2282 100),(R (R (R Z6560 u28 28) u47 47) u111 111),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3501⟩,⟨⟨Z612,Z5206,Z612,Z612⟩,⟨(R Z1495 u94 94),Z5972,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2584 u58 58),(R (R Z6790 u47 47) u111 111),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3780⟩,⟨⟨(R u1 Z825 1),Z5325,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,(R (R Z6160 u47 47) u111 111),Z1755,Z1755⟩,⟨(R Z2874 u117 117),(R (R Z7451 u28 28) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4237 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z5376,Z895,Z895⟩,⟨(R u100 Z1862 100),Z6232,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2945 57),(R (R (R Z7682 u44 44) u47 47) u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z296 u69 69),Z4579,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u30 Z1093 30),Z5535,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u100 Z2067 100),(R Z6444 u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3322⟩,⟨⟨(R u78 Z478 78),Z4821,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1358,Z5776,Z1358,Z1358⟩,⟨(R u126 Z2382 126),(R Z6624 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3574⟩,⟨⟨(R u78 Z687 78),Z5260,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1639 96),(R Z6022 u116 116),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2657,(R Z7043 u28 28),Z2657,Z2657⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4287,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z5403,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6300,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2961 121),(R (R (R Z7745 u28 28) u47 47) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4659 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5567,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R Z6488 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨(R Z543 u107 107),Z4877,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u96 Z1421 96),Z5826,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2498,(R Z6668 u116 116),Z2498,Z2498⟩,Z3675⟩,⟨⟨(R u71 Z733 71),Z5287,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z6066,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,(R Z7205 u28 28),Z2735,Z2735⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4342,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),Z5456,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1966,Z6354,Z1966,Z1966⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z7827 u44 44) u47 47) u111 111),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4723,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5713 u117 117),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2185,(R (R Z6526 u88 88) u116 116),Z2185,Z2185⟩,Z3437⟩,⟨⟨Z586,(R Z4899 u117 117),Z586,Z586⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5855,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u57 Z2525 57),Z6723,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3737⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5307 u117 117),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u100 Z1739 100),(R Z6126 u88 88),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u63 Z2830 63),(R Z7276 u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3987⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4413,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1054,Z5488,Z1054,Z1054⟩,⟨(R u71 Z2013 71),Z6404,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z430 65),Z4791,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z5747 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2286 100),Z6572,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3519⟩,⟨⟨(R Z621 u14 14),Z5214,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5980,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2605,(R (R Z6846 u28 28) u116 116),Z2605,Z2605⟩,Z3787⟩,⟨⟨(R u65 Z845 65),Z5333,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z6178,Z1763,Z1763⟩,⟨Z2878,(R Z7510 u116 116),Z2878,Z2878⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4197,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5338,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1797 100),(R Z6192 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7593 u28 28) u44 44),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z247,Z4535,Z247,Z247⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5495 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2030,Z6416,Z2030,Z2030⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z450,Z4796,Z450,Z450⟩,⟨(R (R Z1312 u28 28) u58 58),Z5763,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2313,(R (R Z6590 u47 47) u111 111),Z2313,Z2313⟩,Z3534⟩,⟨⟨(R u78 Z631 78),Z5220,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u63 Z1569 63),(R Z5992 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2612 u116 116),(R Z6957 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4253,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z5390,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z6252 u88 88),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u121 Z2950 121),(R (R (R Z7695 u28 28) u88 88) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4627,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5544,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u100 Z2074 100),(R Z6456 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3335⟩,⟨⟨(R u78 Z484 78),Z4851,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1373,(R Z5783 u117 117),Z1373,Z1373⟩,⟨(R u126 Z2391 126),(R (R Z6642 u47 47) u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3620⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5265,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6044,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R Z2663 u116 116),(R Z7078 u44 44),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4297 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z945 84),Z5409,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1928,Z6318,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7756 u28 28) u47 47) u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,Z4675,Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5573 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,(R Z6500 u88 88),Z2136,Z2136⟩,Z3386⟩,⟨⟨Z548,Z4884,Z548,Z548⟩,⟨(R u96 Z1426 96),(R Z5833 u117 117),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2505 u111 111),(R Z6682 u116 116),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3708⟩,⟨⟨(R u71 Z748 71),Z5293,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z6082,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2745 u61 61),(R (R Z7235 u47 47) u111 111),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4358,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5462,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1975,(R Z6364 u28 28),Z1975,Z1975⟩,⟨(R Z3123 u116 116),(R (R Z7841 u47 47) u111 111),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4776,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5730,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R u43 Z2210 43) u44 44) u47 47) u59 59),(R Z6544 u28 28),(R (R (R (R u43 Z2210 43) u44 44) u47 47) u59 59),(R (R (R (R u43 Z2210 43) u44 44) u47 47) u59 59)⟩,Z3469⟩,⟨⟨Z592,Z5198,Z592,Z592⟩,⟨(R u30 Z1449 30),(R Z5864 u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3759⟩,⟨⟨(R u96 Z801 96),Z5317,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1746,Z6136,Z1746,Z1746⟩,⟨(R u63 Z2840 63),(R (R (R Z7290 u47 47) u111 111) u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4215,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,Z5367,Z873,Z873⟩,⟨(R u100 Z1848 100),Z6212,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2912,(R (R Z7615 u47 47) u111 111),Z2912,Z2912⟩⟩,⟨⟨(R Z272 u14 14),Z4547,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u30 Z1078 30),Z5500,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2050,Z6428,Z2050,Z2050⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z462 u14 14),Z4807,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1337 u94 94),Z5768,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6608,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨Z644,Z5228,Z644,Z644⟩,⟨(R u96 Z1580 96),Z6006,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2623,(R (R Z6990 u88 88) u116 116),Z2623,Z2623⟩,Z3806⟩⟩,⟨⟨⟨Z35,Z4270,Z35,Z35⟩,⟨Z907,Z5394,Z907,Z907⟩,⟨Z1894,Z6272,Z1894,Z1894⟩,⟨(R u121 Z2954 121),(R (R Z7723 u44 44) u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4642,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5549,Z1129,Z1129⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,Z3351⟩,⟨⟨Z493,Z4856,Z493,Z493⟩,⟨Z1385,Z5818,Z1385,Z1385⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),Z6650,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,Z3645⟩,⟨⟨Z705,Z5271,Z705,Z705⟩,⟨(R u1 Z1663 1),Z6052,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R (R Z7160 u47 47) u111 111),Z2668,Z2668⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4303,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),Z5415,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6332,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3048 121),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4699,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z5578,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6512 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3415⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4889,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5843 u117 117),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u57 Z2512 57),(R (R (R Z6692 u44 44) u47 47) u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3716⟩,⟨⟨Z776,Z5298,Z776,Z776⟩,⟨Z1712,(R Z6096 u116 116),Z1712,Z1712⟩,⟨(R u126 Z2815 126),(R Z7252 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3947⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4391,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1038,Z5470,Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z6380,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3197 126),(R (R (R (R Z7849 u44 44) u47 47) u111 111) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4780 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5738,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2279 100),(R Z6552 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3491⟩,⟨⟨Z597,Z5203,Z597,Z597⟩,⟨Z1484,Z5962,Z1484,Z1484⟩,⟨Z2576,(R Z6762 u116 116),Z2576,Z2576⟩,Z3775⟩,⟨⟨(R u1 Z817 1),Z5322,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1752 100),Z6150,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2858,(R (R Z7358 u28 28) u44 44),Z2858,Z2858⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4227,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),Z5371,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1855 100),(R (R Z6224 u47 47) u111 111),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2928 u88 88),(R (R Z7648 u28 28) u44 44),(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R u78 Z291 78),Z4567,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u30 Z1087 30),Z5506,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u100 Z2061 100),(R (R Z6438 u47 47) u111 111),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3318⟩,⟨⟨(R u78 Z473 78),Z4816,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1352,Z5772,Z1352,Z1352⟩,⟨Z2346,(R (R Z6618 u47 47) u111 111),Z2346,Z2346⟩,Z3569⟩,⟨⟨(R u78 Z682 78),Z5232,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1585 96),(R Z6014 u44 44),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2634 u59 59),(R (R Z6999 u28 28) u116 116),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4282,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,(R Z5399 u117 117),Z915,Z915⟩,⟨Z1902,(R Z6288 u116 116),Z1902,Z1902⟩,⟨(R u121 Z2958 121),(R (R Z7737 u28 28) u44 44),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4654,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z5563,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6480 u44 44),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3359⟩,⟨⟨Z525,Z4865,Z525,Z525⟩,⟨Z1391,Z5823,Z1391,Z1391⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6658 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3671⟩,⟨⟨(R u7 Z716 7),Z5275,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z6060 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7198 u44 44),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4330,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z998 84),Z5428,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1957,(R Z6344 u116 116),Z1957,Z1957⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R Z7768 u28 28) u116 116),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4714 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5584,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2171,(R (R Z6520 u44 44) u88 88),Z2171,Z2171⟩,Z3427⟩,⟨⟨Z575,(R Z4894 u117 117),Z575,Z575⟩,⟨(R u84 Z1435 84),(R Z5848 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2521 57),(R (R (R Z6704 u47 47) u111 111) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3724⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z5303 u117 117),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R Z1734 u36 36),Z6114,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2825,(R (R Z7269 u47 47) u111 111),Z2825,Z2825⟩,Z3983⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4403,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1047,Z5483,Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R Z6394 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z424 65),Z4785,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z5743 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2283 100),(R (R Z6562 u28 28) u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3503⟩,⟨⟨Z615,Z5208,Z615,Z615⟩,⟨(R Z1496 u94 94),Z5974,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6815 u47 47) u111 111),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3782⟩,⟨⟨(R u1 Z827 1),Z5329,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1756,Z6168,Z1756,Z1756⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7476 u47 47) u111 111),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4238 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z5377,Z897,Z897⟩,⟨(R (R u100 Z1865 100) u116 116),Z6236,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u57 Z2946 57),(R (R Z7683 u44 44) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4582,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1099 u54 54),Z5536,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u100 Z2068 100),Z6446,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3323⟩,⟨⟨(R u78 Z479 78),(R Z4822 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1363 u28 28) u59 59),Z5777,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6632,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3575⟩,⟨⟨(R u78 Z689 78),Z5261,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1642 96),(R Z6024 u116 116),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2658,(R Z7049 u44 44),Z2658,Z2658⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4290,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z5404 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6304,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2962 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4662,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5568 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6490,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3378⟩,⟨⟨(R Z544 u107 107),(R Z4879 u117 117),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1422 84),(R Z5828 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2501 u111 111),Z6672,(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3677⟩,⟨⟨(R u71 Z736 71),(R Z5288 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z6068,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7213 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4343,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5457,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1971,Z6356,Z1971,Z1971⟩,⟨(R Z3118 u116 116),(R (R (R Z7830 u47 47) u111 111) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4768,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5714,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2186,(R Z6530 u88 88),Z2186,Z2186⟩,Z3439⟩,⟨⟨Z588,Z4901,Z588,Z588⟩,⟨(R u96 Z1439 96),(R Z5857 u117 117),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u121 Z2535 121),(R Z6738 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3738⟩,⟨⟨(R u78 Z797 78),(R Z5308 u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u100 Z1740 100),(R Z6128 u88 88),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u63 Z2833 63),Z7277,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4414,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,(R Z5490 u117 117),Z1060,Z1060⟩,⟨(R u71 Z2016 71),(R Z6406 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u65 Z431 65),Z4792,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,(R Z5748 u117 117),Z1282,Z1282⟩,⟨Z2287,Z6576,Z2287,Z2287⟩,Z3521⟩,⟨⟨(R Z623 u14 14),Z5215,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5984,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2607 u116 116),(R (R (R Z6878 u44 44) u47 47) u111 111),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3793⟩,⟨⟨(R u65 Z847 65),Z5334,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z6180,Z1765,Z1765⟩,⟨Z2884,(R (R Z7518 u44 44) u88 88),Z2884,Z2884⟩,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4210,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z5363,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),(R Z6196 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R (R Z7594 u28 28) u47 47) u111 111),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z266,(R Z4539 u117 117),Z266,Z266⟩,⟨(R (R Z1075 u69 69) u117 117),Z5496,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2038,Z6418,Z2038,Z2038⟩,(R u126 Z3301 126)⟩,⟨⟨Z454,Z4797,Z454,Z454⟩,⟨Z1322,(R Z5764 u117 117),Z1322,Z1322⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z6592 u47 47) u111 111),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3545⟩,⟨⟨(R u78 Z632 78),Z5224,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u63 Z1571 63),Z5994,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2613,(R Z6978 u44 44),Z2613,Z2613⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4254,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),Z5391,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,(R Z6256 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2951 121),(R (R Z7696 u28 28) u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4631,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5545,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u100 Z2075 100),Z6460,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3337⟩,⟨⟨(R u78 Z485 78),Z4852,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1375,(R Z5784 u117 117),Z1375,Z1375⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z6644 u47 47) u111 111),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3632⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5266,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z6046,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R Z2664 u116 116),(R (R Z7079 u47 47) u111 111),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4298 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),Z5410,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1931,Z6324,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7761 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4679 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z5574,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,(R Z6506 u88 88),Z2145,Z2145⟩,Z3388⟩,⟨⟨Z551,(R Z4885 u117 117),Z551,Z551⟩,⟨(R u96 Z1427 96),Z5835,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2506,(R Z6684 u116 116),Z2506,Z2506⟩,Z3710⟩,⟨⟨(R Z754 u111 111),(R Z5294 u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1703 65),Z6084,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),(R (R Z7238 u28 28) u88 88),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4362,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5465,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z1976,Z6368,Z1976,Z1976⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7844 u44 44) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4777,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R Z5734 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R (R u43 Z2212 43) u44 44) u47 47) u59 59),(R Z6546 u28 28),(R (R (R (R u43 Z2212 43) u44 44) u47 47) u59 59),(R (R (R (R u43 Z2212 43) u44 44) u47 47) u59 59)⟩,Z3471⟩,⟨⟨Z593,Z5200,Z593,Z593⟩,⟨(R u30 Z1450 30),Z5866,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2556 u117 117),Z6759,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3760⟩,⟨⟨(R u96 Z803 96),Z5319,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1749 100),Z6142,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u63 Z2842 63),(R (R Z7291 u47 47) u111 111),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4223,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z5368,Z882,Z882⟩,⟨(R u100 Z1849 100),Z6214,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2925 u116 116),(R (R (R Z7627 u44 44) u47 47) u111 111),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u78 Z287 78),Z4559,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1079,Z5501,Z1079,Z1079⟩,⟨(R Z2053 u36 36),Z6432,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u78 Z467 78),Z4810,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1339 u94 94),Z5769,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2342 u111 111),Z6612,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3559⟩,⟨⟨(R Z651 u69 69),Z5229,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 Z1581 96),Z6008,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2625,(R Z6995 u28 28),Z2625,Z2625⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4271,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z5395,Z908,Z908⟩,⟨Z1895,Z6276,Z1895,Z1895⟩,⟨(R u121 Z2955 121),(R (R (R (R Z7727 u44 44) u47 47) u88 88) u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4643,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z5559,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6474,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3352⟩,⟨⟨(R u43 Z503 43),Z4857,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1388,(R Z5819 u117 117),Z1388,Z1388⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z6652,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,Z3649⟩,⟨⟨(R u7 Z707 7),Z5272,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z6054,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2671,(R (R (R Z7167 u44 44) u47 47) u111 111),Z2671,Z2671⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4306,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,Z5423,Z958,Z958⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6338 u47 47) u111 111),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),(R (R Z7765 u28 28) u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4703,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1177 u88 88),Z5579,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6514 u88 88),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4890 u117 117),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u96 Z1432 96),Z5844,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u57 Z2515 57),(R (R Z6694 u44 44) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3718⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5299 u117 117),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1718,Z6102,Z1718,Z1718⟩,⟨(R u126 Z2816 126),(R (R Z7253 u28 28) u44 44),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3955⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4394,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1041,Z5471,Z1041,Z1041⟩,⟨(R u7 Z1987 7),Z6382,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3198 126),(R (R (R Z7850 u44 44) u47 47) u111 111),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4781,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z5739 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2280,(R (R Z6554 u28 28) u44 44),Z2280,Z2280⟩,Z3498⟩,⟨⟨Z598,(R Z5204 u117 117),Z598,Z598⟩,⟨Z1485,Z5964,Z1485,Z1485⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6783 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u1 Z819 1),(R Z5323 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1753 100),(R Z6154 u44 44),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R (R Z7359 u28 28) u47 47) u111 111),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4231,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),Z5374,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1857 100),(R Z6226 u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2929 u88 88) u116 116),(R (R (R Z7649 u28 28) u47 47) u111 111),(R (R Z2929 u88 88) u116 116),(R (R Z2929 u88 88) u116 116)⟩⟩,⟨⟨Z292,Z4571,Z292,Z292⟩,⟨Z1088,Z5532,Z1088,Z1088⟩,⟨(R u100 Z2062 100),(R (R Z6440 u47 47) u111 111),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3319⟩,⟨⟨Z476,Z4819,Z476,Z476⟩,⟨Z1353,Z5774,Z1353,Z1353⟩,⟨(R u126 Z2377 126),(R (R Z6620 u47 47) u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3570⟩,⟨⟨(R u78 Z683 78),Z5233,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1605 u127 127),(R (R Z6018 u47 47) u111 111),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2635 u59 59),(R (R Z7024 u47 47) u111 111),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4283,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z5400,Z917,Z917⟩,⟨(R Z1919 u69 69),Z6292,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2959 121),(R (R (R Z7738 u28 28) u47 47) u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4655,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5564,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R Z6484 u47 47) u111 111),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3372⟩,⟨⟨Z540,Z4866,Z540,Z540⟩,⟨Z1392,(R Z5824 u117 117),Z1392,Z1392⟩,⟨Z2491,(R (R Z6664 u47 47) u111 111),Z2491,Z2491⟩,Z3672⟩,⟨⟨(R u7 Z719 7),Z5285,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),(R Z6062 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2691 u20 20) u36 36),(R (R Z7199 u47 47) u111 111),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3864⟩⟩,⟨⟨⟨Z87,Z4331,Z87,Z87⟩,⟨(R u84 Z999 84),Z5429,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1960,Z6348,Z1960,Z1960⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z7809 u47 47) u111 111),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4715 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),Z5709,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2177,(R (R (R Z6522 u47 47) u88 88) u111 111),Z2177,Z2177⟩,Z3428⟩,⟨⟨Z578,Z4895,Z578,Z578⟩,⟨Z1436,Z5850,Z1436,Z1436⟩,⟨(R u57 Z2522 57),(R (R Z6708 u47 47) u111 111),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3733⟩,⟨⟨(R u78 Z788 78),Z5304,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1735 u36 36),Z6118,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2826,(R Z7274 u44 44),Z2826,Z2826⟩,Z3985⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4407 u117 117),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1049,Z5485,Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R Z6396 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z427 65),Z4788,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5744,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2284,(R (R Z6564 u28 28) u116 116),Z2284,Z2284⟩,Z3505⟩,⟨⟨Z618,Z5211,Z618,Z618⟩,⟨(R Z1497 u94 94),Z5976,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6844 u28 28) u44 44),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3783⟩,⟨⟨(R u65 Z840 65),Z5330,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,Z6172,Z1757,Z1757⟩,⟨(R Z2876 u127 127),(R (R (R Z7483 u44 44) u47 47) u111 111),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4239 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R Z5378 u117 117),Z899,Z899⟩,⟨(R (R u100 Z1867 100) u116 116),Z6240,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u57 Z2947 57),(R (R Z7692 u28 28) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4583,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1108,(R Z5538 u117 117),Z1108,Z1108⟩,⟨(R u100 Z2069 100),Z6448,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3326⟩,⟨⟨Z481,Z4823,Z481,Z481⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z5779 u117 117),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u126 Z2386 126),Z6634,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3579⟩,⟨⟨(R u78 Z693 78),Z5262,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1651 96),Z6034,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2660 u116 116),(R (R Z7050 u47 47) u111 111),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4291,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),Z5405,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6306 u88 88),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2963 121),(R (R (R Z7751 u28 28) u47 47) u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4663,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5569,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6492,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3382⟩,⟨⟨(R Z545 u107 107),Z4880,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1423,Z5829,Z1423,Z1423⟩,⟨(R Z2502 u111 111),(R Z6674 u44 44),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3689⟩,⟨⟨(R u71 Z739 71),Z5289,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z6072,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7217 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4346,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5458,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z1972,(R Z6358 u88 88),Z1972,Z1972⟩,⟨(R Z3119 u116 116),(R (R Z7831 u47 47) u111 111),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4770,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z5715,Z1235,Z1235⟩,⟨Z2187,(R Z6532 u88 88),Z2187,Z2187⟩,Z3443⟩,⟨⟨Z589,Z5193,Z589,Z589⟩,⟨(R u84 Z1440 84),(R Z5858 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2541 121),(R Z6744 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5310,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u100 Z1741 100),(R Z6130 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u63 Z2834 63),(R (R Z7280 u47 47) u111 111),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4415,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u69 69),Z5491,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2019 71),(R Z6408 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z436,Z4793,Z436,Z436⟩,⟨Z1288,Z5750,Z1288,Z1288⟩,⟨(R u100 Z2288 100),Z6580,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3524⟩,⟨⟨Z625,Z5216,Z625,Z625⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5986 u88 88),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2608 u116 116),Z6931,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3794⟩,⟨⟨(R u65 Z849 65),Z5335,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u43 Z1779 43),Z6184,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2885,(R (R Z7520 u88 88) u116 116),Z2885,Z2885⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4211,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z859,Z5365,Z859,Z859⟩,⟨(R u100 Z1845 100),Z6200,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7595 u28 28) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z4541,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1076,Z5497,Z1076,Z1076⟩,⟨Z2044,Z6422,Z2044,Z2044⟩,(R u126 Z3302 126)⟩,⟨⟨Z456,Z4799,Z456,Z456⟩,⟨Z1328,Z5765,Z1328,Z1328⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6600,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3546⟩,⟨⟨(R u78 Z635 78),Z5225,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u63 Z1572 63),Z5998,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2619,(R Z6980 u116 116),Z2619,Z2619⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4259,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5392,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1879,Z6264,Z1879,Z1879⟩,⟨(R u121 Z2952 121),(R (R (R Z7720 u47 47) u88 88) u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4635 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5547 u117 117),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2076,Z6464,Z2076,Z2076⟩,Z3339⟩,⟨⟨Z486,Z4853,Z486,Z486⟩,⟨Z1378,Z5786,Z1378,Z1378⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6646 u116 116),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3633⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5269,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),Z6048,(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨Z2665,(R (R Z7133 u28 28) u44 44),Z2665,Z2665⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4299 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),(R Z5412 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6328,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7762 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4683,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z5575,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6508 u88 88),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3390⟩,⟨⟨Z557,Z4886,Z557,Z557⟩,⟨(R u84 Z1428 84),(R Z5839 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2507,Z6686,Z2507,Z2507⟩,Z3712⟩,⟨⟨Z758,Z5295,Z758,Z758⟩,⟨(R u65 Z1704 65),(R (R Z6092 u47 47) u111 111),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2812 126),(R (R (R Z7245 u47 47) u88 88) u111 111),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4383,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z5466,Z1023,Z1023⟩,⟨Z1977,Z6370,Z1977,Z1977⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7845 u44 44),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4778,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1256,Z5735,Z1256,Z1256⟩,⟨(R (R (R u43 Z2213 43) u44 44) u59 59),(R Z6548 u28 28),(R (R (R u43 Z2213 43) u44 44) u59 59),(R (R (R u43 Z2213 43) u44 44) u59 59)⟩,Z3472⟩,⟨⟨Z594,Z5201,Z594,Z594⟩,⟨(R u30 Z1455 30),(R Z5869 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2560,(R Z6760 u44 44),Z2560,Z2560⟩,Z3762⟩,⟨⟨Z811,Z5320,Z811,Z811⟩,⟨(R u100 Z1750 100),Z6144,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2848,(R (R Z7351 u88 88) u116 116),Z2848,Z2848⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4225,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,(R Z5369 u117 117),Z884,Z884⟩,⟨(R u100 Z1851 100),(R Z6218 u44 44),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2926 u88 88) u116 116),(R (R Z7639 u44 44) u88 88),(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨(R u78 Z288 78),Z4562,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u30 Z1081 30),(R Z5503 u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2055 u36 36),(R Z6434 u44 44),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z469,Z4811,Z469,Z469⟩,⟨(R Z1340 u94 94),(R Z5770 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2344 u111 111),(R Z6614 u44 44),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3563⟩,⟨⟨(R u78 Z679 78),Z5230,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1582 96),Z6010,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2629,(R (R Z6997 u28 28) u44 44),Z2629,Z2629⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4274,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,Z5397,Z909,Z909⟩,⟨Z1897,(R (R Z6282 u47 47) u111 111),Z1897,Z1897⟩,⟨(R u121 Z2956 121),(R (R (R Z7728 u44 44) u88 88) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4650,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z5560,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6476,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3353⟩,⟨⟨(R u43 Z509 43),Z4860,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1389,Z5820,Z1389,Z1389⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6654,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3651⟩,⟨⟨(R u7 Z710 7),(R Z5273 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1668 1),Z6056,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2677,(R Z7186 u116 116),Z2677,Z2677⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4307,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,Z5424,Z961,Z961⟩,⟨Z1951,(R (R Z6340 u47 47) u111 111),Z1951,Z1951⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R (R (R Z7766 u28 28) u47 47) u111 111) u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4711 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,(R Z5581 u117 117),Z1198,Z1198⟩,⟨Z2164,(R Z6516 u88 88),Z2164,Z2164⟩,Z3424⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4891,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u96 Z1433 96),Z5845,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u57 Z2516 57),(R Z6698 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3719⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5300,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1729,Z6104,Z1729,Z1729⟩,⟨(R u126 Z2818 126),(R (R (R Z7254 u28 28) u47 47) u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3967⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4395,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1044,Z5481,Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z6386 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3200 126),(R (R Z7851 u44 44) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4782,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5740,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2281,(R (R (R Z6558 u28 28) u47 47) u111 111),Z2281,Z2281⟩,Z3500⟩,⟨⟨Z599,Z5205,Z599,Z599⟩,⟨Z1487,Z5968,Z1487,Z1487⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6789 u44 44),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u1 Z823 1),Z5324,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1754 100),(R (R Z6158 u47 47) u111 111),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R (R Z7392 u44 44) u47 47) u111 111),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4235,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z5375,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1859 100),(R Z6228 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2930 u88 88) u116 116),(R (R Z7650 u28 28) u116 116),(R (R Z2930 u88 88) u116 116),(R (R Z2930 u88 88) u116 116)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4575 u117 117),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u30 Z1090 30),Z5534,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2064,(R Z6442 u116 116),Z2064,Z2064⟩,Z3320⟩,⟨⟨(R u78 Z477 78),Z4820,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1355,(R Z5775 u117 117),Z1355,Z1355⟩,⟨(R u126 Z2380 126),(R Z6622 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3572⟩,⟨⟨(R u78 Z685 78),Z5258,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1638 96),(R (R Z6020 u47 47) u111 111),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2652,(R (R (R Z7031 u44 44) u47 47) u111 111),Z2652,Z2652⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4286,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z5401,Z932,Z932⟩,⟨(R (R Z1920 u69 69) u117 117),Z6294,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2960 121),(R (R Z7744 u28 28) u44 44),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4658 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5566,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),(R Z6486 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373⟩,⟨⟨(R Z541 u107 107),Z4876,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1393,Z5825,Z1393,Z1393⟩,⟨Z2497,(R Z6666 u116 116),Z2497,Z2497⟩,Z3674⟩,⟨⟨(R u7 Z722 7),Z5286,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z6064 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2731,(R Z7200 u116 116),Z2731,Z2731⟩,Z3866⟩⟩,⟨⟨⟨Z88,Z4339,Z88,Z88⟩,⟨(R u84 Z1004 84),Z5454,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1963,Z6352,Z1963,Z1963⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z7824 u47 47) u111 111),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4721,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1206 u32 32),Z5711,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2183,(R (R (R Z6524 u47 47) u88 88) u111 111),Z2183,Z2183⟩,Z3433⟩,⟨⟨Z584,(R Z4898 u117 117),Z584,Z584⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5854,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u57 Z2524 57),(R Z6710 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3735⟩,⟨⟨(R u78 Z795 78),Z5305,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1736 u36 36),Z6124,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2827 63),(R (R Z7275 u47 47) u111 111),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3986⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4411,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1051,Z5486,Z1051,Z1051⟩,⟨(R u71 Z2010 71),Z6398,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z428 65),Z4789,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5745,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2285 100),(R Z6566 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3517⟩,⟨⟨(R Z620 u14 14),Z5212,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1498 u94 94),Z5978,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2593,(R (R (R Z6845 u28 28) u47 47) u111 111),Z2593,Z2593⟩,Z3784⟩,⟨⟨(R u65 Z843 65),Z5332,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z6176,Z1758,Z1758⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7508 u44 44),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4035 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4243,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),Z5379,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6244,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R Z7693 u28 28) u44 44) u88 88),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4622,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1112,Z5539,Z1112,Z1112⟩,⟨Z2072,(R Z6450 u88 88),Z2072,Z2072⟩,Z3328⟩,⟨⟨Z482,Z4824,Z482,Z482⟩,⟨(R (R Z1365 u28 28) u59 59),Z5780,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u126 Z2388 126),Z6636,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3611⟩,⟨⟨(R u78 Z696 78),Z5263,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z6036,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R Z2661 u116 116),(R Z7051 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4294,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,Z5406,Z943,Z943⟩,⟨Z1924,(R Z6308 u88 88),Z1924,Z1924⟩,⟨(R u121 Z2964 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4666,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5570,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R (R Z6494 u28 28) u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3384⟩,⟨⟨Z546,Z4881,Z546,Z546⟩,⟨Z1424,Z5830,Z1424,Z1424⟩,⟨(R Z2503 u111 111),(R Z6676 u44 44),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3691⟩,⟨⟨(R u71 Z742 71),Z5290,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z6076,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7223 u44 44),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4350,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5460 u117 117),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1973,(R Z6360 u88 88),Z1973,Z1973⟩,⟨Z3120,(R (R (R Z7837 u44 44) u47 47) u111 111),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z369 71),Z4773,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),Z5726,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2188,(R Z6538 u28 28),Z2188,Z2188⟩,Z3446⟩,⟨⟨Z590,Z5194,Z590,Z590⟩,⟨Z1447,Z5860,Z1447,Z1447⟩,⟨(R u121 Z2542 121),(R (R Z6745 u47 47) u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩,⟨⟨(R u78 Z799 78),Z5313,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1743,(R Z6132 u28 28),Z1743,Z1743⟩,⟨(R u63 Z2836 63),(R Z7285 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4515,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5492,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2022 71),(R Z6412 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z440,Z4794,Z440,Z440⟩,⟨(R u30 Z1294 30),Z5761,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2291 u107 107),Z6582,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3527⟩,⟨⟨(R u78 Z628 78),(R Z5218 u117 117),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1553,(R Z5988 u88 88),Z1553,Z1553⟩,⟨(R Z2610 u116 116),Z6938,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3795⟩,⟨⟨(R u65 Z851 65),(R Z5336 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1788 u36 36),Z6188,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2888,(R (R Z7529 u28 28) u116 116),Z2888,Z2888⟩,Z4043⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31091 ok31091)
