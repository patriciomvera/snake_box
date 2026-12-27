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
private def s28478 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15034171527) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 15034171498) (lf 15369281699) (lf 15369281699)) (node (lf 118761216065672) (lf 1103490773108179006) (lf 118761216065672) (lf 118761216065672)) (lf 9445854497302812229816)) (node (node (lf 106507) (lf 1026943870544150552) (lf 106507) (lf 106507)) (node (lf 3020201997) (lf 1130491476795719692) (lf 3020201997) (lf 3020201997)) (node (lf 14698586323) (lf 7010429357724455305228) (lf 14698586323) (lf 14698586323)) (lf 3178785)) (node (node (lf 46732801122323) (lf 1080958476085968940) (lf 46732801122323) (lf 46732801122323)) (node (lf 1396149973036613654) (lf 1130514567211335702) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 106993846205060452603936802) (lf 118759605059606) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3318163)) (node (node (lf 12550627475) (lf 119858982109238) (lf 12550627475) (lf 12550627475)) (node (lf 12752191648) (lf 138001058676774) (lf 12752191648) (lf 12752191648)) (node (lf 62129856929895) (lf 14497022056) (lf 62129856929895) (lf 62129856929895)) (lf 837764092583575563))) (node (node (node (lf 1597573) (lf 136354475335800) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 1117018066946818148) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 138001863475268) (lf 42336231399437) (lf 42336231399437)) (lf 17249018097)) (node (node (lf 139271) (lf 7527082324569524437036) (lf 139271) (lf 139271)) (node (lf 4228243499) (lf 1130514566540247052) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 8781343810401557757964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3309867)) (node (node (lf 7822230218758660702340) (lf 9150422829054728552500) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 1130512368456482842) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 130307497435301) (lf 101165808025632) (lf 130307497435301) (lf 130307497435301)) (lf 3359083)) (node (node (lf 120957017686156) (lf 8855355991966666555450) (lf 120957017686156) (lf 120957017686156)) (node (lf 15235342531) (lf 138000118186026) (lf 15235342531) (lf 15235342531)) (lf 62129856913457) (lf 119858847449099))) (node (node (node (lf 2483200005) (lf 981879286967664664) (lf 2483200005) (lf 2483200005)) (node (lf 101166211170440) (lf 1130484879457419272) (lf 101166211170440) (lf 101166211170440)) (node (lf 8707854107422429315212) (lf 134704671621200) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3547567)) (node (node (lf 2214731789) (lf 9150404810258172526636) (lf 2214731789) (lf 2214731789)) (node (lf 1369155862660497424) (lf 134702523645972) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1117015867454554264) (lf 7453340366678639755276) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3522871)) (node (node (lf 1261025489527685140) (lf 1117012566435889204) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16711622809) (lf 1103489671583268896) (lf 16711622809) (lf 16711622809)) (node (lf 127008828350631) (lf 909828290939273254) (lf 127008828350631) (lf 127008828350631)) (lf 3252619)) (node (node (lf 15100813471) (lf 1026922976736215098) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182403) (lf 134702925594672) (lf 125908377182403) (lf 125908377182403)) (lf 203416228479026) (lf 123157517230134))) (node (node (node (lf 188423) (lf 9150404799263056248856) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 1103489669972656136) (lf 102815948431523) (lf 102815948431523)) (node (lf 16174948559) (lf 675614717875765256) (lf 16174948559) (lf 16174948559)) (lf 3260687)) (node (node (lf 1204243) (lf 123159933452332) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1130491477466808342) (lf 1482805) (lf 1482805)) (node (lf 141302345441489) (lf 101165002260500) (lf 141302345441489) (lf 141302345441489)) (lf 3260747)) (node (node (lf 119307280490633) (lf 981886985562439734) (lf 119307280490633) (lf 119307280490633)) (node (lf 483373) (lf 134702523777060) (lf 483373) (lf 483373)) (node (lf 1621361844068098150) (lf 130854232637488) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 15033491467)) (node (node (lf 11476967587) (lf 1117012568583372884) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 138001461477438) (lf 15503777987) (lf 15503777987)) (lf 9224480056518695862450) (lf 1116994970222805003)))) (node (node (node (node (lf 286727) (lf 126458467762187) (lf 286727) (lf 286727)) (node (lf 12148121765) (lf 125358956167268) (lf 12148121765) (lf 12148121765)) (node (lf 1486246156249423882) (lf 1130517868430622782) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 2105595)) (node (node (lf 1155085) (lf 1117015863091724312) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 1130494775330652172) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569875) (lf 7674512144379207122956) (lf 14698569875) (lf 14698569875)) (lf 3195173)) (node (node (lf 10182836929063844724740) (lf 1008906384169156660) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 134700241584150) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007363) (lf 8781541974282720559126) (lf 15504007363) (lf 15504007363)) (lf 3391845)) (node (node (lf 981886983952621714) (lf 123157516992566) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17181376672) (lf 1103490771497566246) (lf 17181376672) (lf 17181376672)) (node (lf 7449960551) (lf 118760812642378) (lf 7449960551) (lf 7449960551)) (lf 119858310512651))) (node (node (node (lf 1335443) (lf 1080989262411497483) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 131956428636266) (lf 11745419427) (lf 11745419427)) (node (lf 1495239061920055308) (lf 1130517868967493702) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2105585)) (node (node (lf 1302673) (lf 8412526040109193527340) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 137998105378828) (lf 7449600047) (lf 7449600047)) (node (lf 680007) (lf 738667311682322444) (lf 680007) (lf 680007)) (lf 3178801)) (node (node (lf 10256632912558071889926) (lf 918833287144243252) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1515703) (lf 138003206062106) (lf 1515703) (lf 1515703)) (node (lf 9003074083391570215076) (lf 972870989006585892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506539)) (node (node (lf 10671579287) (lf 8855392020763685584954) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1130512369530224682) (lf 1613893) (lf 1613893)) (lf 1657386792662138928) (lf 1026919680147488820))) (node (node (node (lf 10000343173) (lf 8855211858086892765208) (lf 10000343173) (lf 10000343173)) (node (lf 12349390984) (lf 1130491476527284232) (lf 12349390984) (lf 12349390984)) (node (lf 16040730831) (lf 1103512764549021776) (lf 16040730831) (lf 16040730831)) (lf 3227913)) (node (node (lf 3288473609) (lf 8412553061706957799468) (lf 3288473609) (lf 3288473609)) (node (lf 3557187619) (lf 1103489670777962516) (lf 3557187619) (lf 3557187619)) (node (lf 9224362949183415074970) (lf 118756651892748) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309887)) (node (node (lf 88520954929301) (lf 1080987067951743028) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959775259) (lf 1103496268653133856) (lf 3959775259) (lf 3959775259)) (node (lf 135805189808295) (lf 1071957877524906022) (lf 135805189808295) (lf 135805189808295)) (lf 3449251)) (node (node (lf 1319057) (lf 8855473085556978401338) (lf 1319057) (lf 1319057)) (node (lf 15369674949) (lf 134703462531120) (lf 15369674949) (lf 15369674949)) (lf 2007251) (lf 1116992772206690358))) (node (node (node (lf 1237127) (lf 8486340027006813945880) (lf 1237127) (lf 1237127)) (node (lf 102266259734699) (lf 1130514566271811592) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027432081) (lf 118759604944904) (lf 14027432081) (lf 14027432081)) (lf 3195157)) (node (node (lf 10134659219) (lf 1080983768879988780) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 1130494776001740822) (lf 99517816152213) (lf 99517816152213)) (node (lf 1013430876934635680) (lf 972865490508840982) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3457357)) (node (node (lf 119309428007049) (lf 8855274924974350483510) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228341807) (lf 1103490771363348516) (lf 4228341807) (lf 4228341807)) (node (lf 1630363545429098570) (lf 14496366640) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 837753097467133959)) (node (node (lf 12013854883) (lf 1080987070099226708) (lf 12013854883) (lf 12013854883)) (node (lf 14564253893) (lf 134703731900490) (lf 14564253893) (lf 14564253893)) (lf 2007221) (lf 1026932871938015243)))) (node (node (node (node (lf 548875) (lf 125359359058020) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 1080990369036763238) (lf 15369412773) (lf 15369412773)) (node (lf 120410416439491) (lf 138001460822078) (lf 120410416439491) (lf 120410416439491)) (lf 2105581)) (node (node (lf 9887797121270329483274) (lf 9150611964845915668504) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 129753983303820) (lf 137998104920076) (lf 129753983303820) (lf 129753983303820)) (node (lf 186922681647172) (lf 6051207673089068548108) (lf 186922681647172) (lf 186922681647172)) (lf 3227943)) (node (node (lf 14295408787) (lf 7527109350565335220276) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 1130493676758532122) (lf 135802505322663) (lf 135802505322663)) (node (lf 57731139264549) (lf 765696606027989018) (lf 57731139264549) (lf 57731139264549)) (lf 3539301)) (node (node (lf 10805747853) (lf 8855464076158700388406) (lf 10805747853) (lf 10805747853)) (node (lf 5033746499) (lf 1130517866820010022) (lf 5033746499) (lf 5033746499)) (lf 131957436235982) (lf 94565113888779))) (node (node (node (lf 1089541) (lf 131948912394251) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 8855473108646722584676) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871693) (lf 1103512763877933126) (lf 130305886871693) (lf 130305886871693)) (lf 3195139)) (node (node (lf 1433735) (lf 9150395803058917769260) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 1103469879568367636) (lf 12819226791) (lf 12819226791)) (node (lf 15101272277) (lf 972870987395973132) (lf 15101272277) (lf 15101272277)) (lf 3326257)) (node (node (lf 819738705199775878) (lf 8486457135990288580660) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16711622839) (lf 1130493677161185312) (lf 16711622839) (lf 16711622839)) (node (lf 61029942616103) (lf 118759605174308) (lf 61029942616103) (lf 61029942616103)) (lf 3375473)) (node (node (lf 1318945) (lf 1080983769819512890) (lf 1318945) (lf 1318945)) (node (lf 55531042021381) (lf 134704671309866) (lf 55531042021381) (lf 55531042021381)) (lf 140753663541484) (lf 1035926877187244043))) (node (node (node (lf 11074117765) (lf 8412526029114077249560) (lf 11074117765) (lf 11074117765)) (node (lf 58827026571307) (lf 1130494775062216712) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071971074416656582) (lf 138004682965102) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3178765)) (node (node (lf 5436219409) (lf 9150422824656682041388) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 1103496267847827476) (lf 12148170915) (lf 12148170915)) (node (lf 1810651) (lf 972865490374623252) (lf 1810651) (lf 1810651)) (lf 3227973)) (node (node (lf 88520954929289) (lf 8855464075059188760628) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911276715) (lf 137999447556128) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108012517094375590) (lf 118759605223466) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3187075)) (node (node (lf 15100813465) (lf 8855392030659290234956) (lf 15100813465) (lf 15100813465)) (node (lf 117111747289221) (lf 134704133701680) (lf 117111747289221) (lf 117111747289221)) (lf 2023635) (lf 123157785034759))) (node (node (node (lf 9739988966106397196292) (lf 9150503878454858579992) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 134699302060040) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206673) (lf 5534689831825006821388) (lf 15101206673) (lf 15101206673)) (lf 3277079)) (node (node (lf 10403111059) (lf 1117015864433901612) (lf 10403111059) (lf 10403111059)) (node (lf 1098977826827436180) (lf 137998776008726) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9445746396616225063072) (lf 738672809240461334) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3244369)) (node (node (lf 7969822190145161560200) (lf 918834386655871030) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325103) (lf 134701181108260) (lf 12819325103) (lf 12819325103)) (node (lf 16175177957) (lf 118760410644548) (lf 16175177957) (lf 16175177957)) (lf 123155503964184)) (node (node (lf 8338730055520019054755) (lf 9150611997831264501844) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564253833) (lf 16443441336) (lf 14564253833) (lf 14564253833)) (lf 136356019617974) (lf 1117004865827602443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033491562) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 1117024663613931632) (lf 125906229436549) (lf 125906229436549)) (node (lf 119860593516738) (lf 1130517868833275972) (lf 119860593516738) (lf 119860593516738)) (lf 1941725)) (node (node (lf 13758472325) (lf 1116976278525526040) (lf 13758472325) (lf 13758472325)) (node (lf 3288719399) (lf 1130507969470382092) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 972859992279531532) (lf 119311307530437) (lf 119311307530437)) (lf 3162411)) (node (node (lf 12147925125) (lf 8412553066105004310580) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 138001058578458) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13134550210374361710628) (lf 101165405372442) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3178857)) (node (node (lf 87971266199692) (lf 9150666024534118629430) (lf 87971266199692) (lf 87971266199692)) (node (lf 14161584323) (lf 137999850209318) (lf 14161584323) (lf 14161584323)) (lf 1080995317645164718) (lf 918833285130780683))) (node (node (node (lf 4630585349) (lf 6641602569237720039448) (lf 4630585349) (lf 4630585349)) (node (lf 12416508069) (lf 1117019159479009382) (lf 12416508069) (lf 12416508069)) (node (lf 8707854109071898132676) (lf 134704671572042) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3318163)) (node (node (lf 1695919) (lf 1008906383632285740) (lf 1695919) (lf 1695919)) (node (lf 62125695672337) (lf 1130494775867523092) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564368537) (lf 76972793659404) (lf 14564368537) (lf 14564368537)) (lf 3522869)) (node (node (lf 18143619768341) (lf 1026940573888315444) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416622745) (lf 134700912214048) (lf 12416622745) (lf 12416622745)) (node (lf 13208364209916567371814) (lf 101166210220070) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3482023)) (node (node (lf 158331889188880) (lf 123157785428026) (lf 158331889188880) (lf 158331889188880)) (node (lf 13758931139) (lf 1103512761998884906) (lf 13758931139) (lf 13758931139)) (lf 140753663525072) (lf 1116991671687872523))) (node (node (node (lf 13221798021) (lf 9150395792063801491480) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 134702523547656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 184725470322704) (lf 7231754255613330292744) (lf 184725470322704) (lf 184725470322704)) (lf 3326221)) (node (node (lf 10805715081) (lf 1008922876306948140) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 1103512760522489876) (lf 12282388627) (lf 12282388627)) (node (lf 14832804045) (lf 828753600833699860) (lf 14832804045) (lf 14832804045)) (lf 3227975)) (node (node (lf 119307280507017) (lf 9150620987438333214772) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004372998078618) (lf 1103475378200330276) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66527500755045) (lf 1071950177185366058) (lf 66527500755045) (lf 66527500755045)) (lf 3383707)) (node (node (lf 2886000675) (lf 1035940071595622476) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 16442523696) (lf 1630279) (lf 1630279)) (lf 2056371) (lf 1035930175722176523))) (node (node (node (lf 1188963496839159814) (lf 9150539907251877609496) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 24741897609229) (lf 1130484879725854732) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 6124985642184786214924) (lf 1728595) (lf 1728595)) (lf 3162395)) (node (node (lf 14161240211) (lf 9150611975841031946284) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 1130507970141470742) (lf 34638307581975) (lf 34638307581975)) (node (lf 6778806307) (lf 828755799991205910) (lf 6778806307) (lf 6778806307)) (lf 3424597)) (node (node (lf 155035032051722) (lf 8855392018564662329398) (lf 155035032051722) (lf 155035032051722)) (node (lf 860289795624386718) (lf 1130496976098770982) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15906676909) (lf 1071965575314260038) (lf 15906676909) (lf 15906676909)) (lf 1080947482513244184)) (node (node (lf 55528894275589) (lf 1080980466318524500) (lf 55528894275589) (lf 55528894275589)) (node (lf 14564335753) (lf 134706147819630) (lf 14564335753) (lf 14564335753)) (lf 3080313) (lf 1035944469373550603))))) (node (node (node (node (node (lf 155653) (lf 15034171403) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 131956429504624) (lf 99517413499043) (lf 99517413499043)) (node (lf 118761216049288) (lf 1130512370872401982) (lf 118761216049288) (lf 118761216049288)) (lf 1153058410180837560)) (node (node (lf 221195) (lf 1035951069798907928) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 1103472078054785036) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916739) (lf 7231790286609372577804) (lf 14295916739) (lf 14295916739)) (lf 3244321)) (node (node (lf 29138736029701) (lf 1116987273641803820) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107957927) (lf 1103496267982045206) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504023779) (lf 101165136936982) (lf 15504023779) (lf 15504023779)) (lf 3514795)) (node (node (lf 14698111123) (lf 1080983769551077430) (lf 14698111123) (lf 14698111123)) (node (lf 17181425848) (lf 1103486373450989606) (lf 17181425848) (lf 17181425848)) (node (lf 7584211051) (lf 130856380727406) (lf 7584211051) (lf 7584211051)) (lf 918828887084204043))) (node (node (node (lf 1204359) (lf 136354475212811) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 126458870448230) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 1130534361507938372) (lf 44535388872717) (lf 44535388872717)) (lf 17249018081)) (node (node (lf 385035) (lf 7822230229749414133804) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1103496267310956556) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 7231844329804901122060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3375405)) (node (node (lf 1237015) (lf 7822338320538517733428) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 1130514567479771162) (lf 12416639157) (lf 12416639157)) (node (lf 1099008066820260036) (lf 8781541979780278698016) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391851)) (node (node (lf 10805829787) (lf 1008922877246472250) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 138001058709546) (lf 14161633475) (lf 14161633475)) (lf 62129856716849) (lf 123157382332423))) (node (node (node (lf 4630683653) (lf 1008900884731887640) (lf 4630683653) (lf 4630683653)) (node (lf 12349391012) (lf 1103464381204840456) (lf 12349391012) (lf 12349391012)) (node (lf 8707854109071898083468) (lf 138003206504528) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3383707)) (node (node (lf 3288473613) (lf 7822257251347178405932) (lf 3288473613) (lf 3288473613)) (node (lf 1369155862660481040) (lf 138001058529300) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1126020867820241098) (lf 7453376395475658784780) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3391803)) (node (node (lf 1261021641035644936) (lf 1026943872423198772) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1531963) (lf 1103490771094913056) (lf 1531963) (lf 1531963)) (node (lf 135805726941383) (lf 936849888703545382) (lf 135805726941383) (lf 135805726941383)) (lf 3375481)) (node (node (lf 10805780625) (lf 8855464078357723643962) (lf 10805780625) (lf 10805780625)) (node (lf 14295867589) (lf 138001460478000) (lf 14295867589) (lf 14295867589)) (lf 2023669) (lf 1026920779659116598))) (node (node (node (lf 319495) (lf 981886983549173784) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 1103490769484300296) (lf 102816082649251) (lf 102816082649251)) (node (lf 132506252353743) (lf 972865489569316872) (lf 132506252353743) (lf 132506252353743)) (lf 3293455)) (node (node (lf 1543675923) (lf 1026940573351444524) (lf 1543675923) (lf 1543675923)) (node (lf 3557187605) (lf 1103472078725873686) (lf 3557187605) (lf 3557187605)) (node (lf 123709622460577) (lf 118759605043220) (lf 123709622460577) (lf 123709622460577)) (lf 3293515)) (node (node (lf 119309428007061) (lf 1008908583326662710) (lf 119309428007061) (lf 119309428007061)) (node (lf 434221) (lf 138001058660388) (lf 434221) (lf 434221)) (node (lf 61030076801067) (lf 108858631045168) (lf 61030076801067) (lf 61030076801067)) (lf 774702701744422923)) (node (node (lf 12013838499) (lf 1026943874570682452) (lf 12013838499) (lf 12013838499)) (node (lf 15503843527) (lf 134703329247300) (lf 15503843527) (lf 15503843527)) (lf 2040053) (lf 954875276826345483)))) (node (node (node (node (lf 548871) (lf 14630600711) (lf 548871) (lf 548871)) (node (lf 11611185285) (lf 1080989269525135460) (lf 11611185285) (lf 11611185285)) (node (lf 1486246156182241290) (lf 134704671473726) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 2056429)) (node (node (lf 9887652990688889487364) (lf 8486529178191163850776) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 1103475376589717516) (lf 130303739076749) (lf 130303739076749)) (node (lf 981901281160872082) (lf 972858892767887372) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227941)) (node (node (lf 10182981044251920580612) (lf 8412535051706494795828) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802102669479) (lf 137998776467478) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007331) (lf 936831192845123606) (lf 15504007331) (lf 15504007331)) (lf 3424613)) (node (node (lf 10805797013) (lf 1080987068085960758) (lf 10805797013) (lf 10805797013)) (node (lf 1597507) (lf 1130512369261789222) (lf 1597507) (lf 1597507)) (node (lf 13503521126143666995246) (lf 118761215295568) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 123156845395979))) (node (node (node (lf 1597587) (lf 126450951569419) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 136354475212906) (lf 12282290339) (lf 12282290339)) (node (lf 114912724082885) (lf 134704671539270) (lf 114912724082885) (lf 114912724082885)) (lf 2105569)) (node (node (lf 1433745) (lf 8486313016404165951532) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1130534357749841932) (lf 11745452199) (lf 11745452199)) (node (lf 679959) (lf 828753600296828940) (lf 679959) (lf 679959)) (lf 3211569)) (node (node (lf 100615985504407) (lf 8855355988668131672116) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 137999044902938) (lf 12416639129) (lf 12416639129)) (node (lf 1099008066820014244) (lf 765702103586127908) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539307)) (node (node (lf 12819095707) (lf 123159933567034) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 1130514568553513002) (lf 55530505150531) (lf 55530505150531)) (lf 1657386792259289136) (lf 1026919677798285323))) (node (node (node (lf 11074084997) (lf 9150359763266782461976) (lf 11074084997) (lf 11074084997)) (node (lf 12349374600) (lf 1103472077786349576) (lf 12349374600) (lf 12349374600)) (node (lf 13893198023) (lf 1130534362313244752) (lf 13893198023) (lf 13893198023)) (lf 3260681)) (node (node (lf 5435957257) (lf 8486340038001930223660) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 1103490770289606676) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 828744804740546580) (lf 15101305051) (lf 15101305051)) (lf 3350935)) (node (node (lf 84122774184073) (lf 1117015864970772532) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576115755) (lf 1130517866417356832) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108016365720846534) (lf 972886382303821862) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473785)) (node (node (lf 15100813457) (lf 9150620990736868098106) (lf 15100813457) (lf 15100813457)) (node (lf 14295801989) (lf 138001997414448) (lf 14295801989) (lf 14295801989)) (lf 2007219) (lf 918836583665713159))) (node (node (node (lf 1368199) (lf 837753100688637976) (lf 1368199) (lf 1368199)) (node (lf 102266125508770) (lf 1103496267042521096) (lf 102266125508770) (lf 102266125508770)) (node (lf 123709085556881) (lf 101164197412872) (lf 123709085556881) (lf 123709085556881)) (lf 3227925)) (node (node (lf 10403094675) (lf 1117012565899018284) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 1103475377260806166) (lf 101716973625493) (lf 101716973625493)) (node (lf 1153045214430691488) (lf 720658410730946582) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3490125)) (node (node (lf 6789122479188201341064) (lf 9150422830154240180278) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228309039) (lf 1130514568150859812) (lf 4228309039) (lf 4228309039)) (node (lf 1630363545429098538) (lf 130856380121136) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 918817891967762443)) (node (node (lf 15235080355) (lf 1117015867118256212) (lf 15235080355) (lf 15235080355)) (node (lf 13356277897) (lf 138002266783818) (lf 13356277897) (lf 13356277897)) (lf 16712130791) (lf 1035940071326973963)))) (node (node (node (node (lf 286739) (lf 125359358771211) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 1117019166055792742) (lf 15369281669) (lf 15369281669)) (node (lf 113263389532354) (lf 1130534361105285182) (lf 113263389532354) (lf 113263389532354)) (lf 2105565)) (node (node (lf 11611021453) (lf 1035911484293300248) (lf 11611021453) (lf 11611021453)) (node (lf 129753983254668) (lf 134702523580428) (lf 129753983254668) (lf 129753983254668)) (node (lf 186922681647124) (lf 6272568601973985820684) (lf 186922681647124) (lf 186922681647124)) (lf 3260711)) (node (node (lf 117110136283283) (lf 7822257255745224917044) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 1130494776270176282) (lf 135802505322647) (lf 135802505322647)) (node (lf 57731139018789) (lf 84669375053850) (lf 57731139018789) (lf 57731139018789)) (lf 3359079)) (node (node (lf 14832378005) (lf 1035927976967716918) (lf 14832378005) (lf 14832378005)) (node (lf 6644359235) (lf 134704671277094) (lf 6644359235) (lf 6644359235)) (lf 131957436235950) (lf 1080958476085461003))) (node (node (node (lf 872488965) (lf 136347495776267) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 9150621013826612281444) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 1130534361642156102) (lf 114912724033677) (lf 114912724033677)) (lf 3219847)) (node (node (lf 1695879) (lf 6863008545114027376684) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1130491477332590612) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 765688909446594572) (lf 136904298930389) (lf 136904298930389)) (lf 3375413)) (node (node (lf 819742003801809030) (lf 954862084163272756) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1515701) (lf 1103473178908606496) (lf 1515701) (lf 1515701)) (node (lf 57731273252903) (lf 101166076461092) (lf 57731273252903) (lf 57731273252903)) (lf 3408241)) (node (node (lf 158331889188880) (lf 1117012566838542394) (lf 158331889188880) (lf 158331889188880)) (node (lf 11953868503918561476612) (lf 138003206193194) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 132507124990160) (lf 98963160465419))) (node (node (node (lf 13221601413) (lf 8486313005409049673752) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 1130496974085505032) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 134706147213416) (lf 1712209) (lf 1712209)) (lf 3195149)) (node (node (lf 9731940489) (lf 981896880496148524) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 134704671129620) (lf 12148170899) (lf 12148170899)) (node (lf 15101305045) (lf 6272631656766815633428) (lf 15101305045) (lf 15101305045)) (lf 3342661)) (node (node (lf 101715631349911) (lf 9150611980239078457396) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911276699) (lf 1130534359092019232) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108016365720617126) (lf 101166479114282) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3219847)) (node (node (lf 1335331) (lf 1117012568046501964) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 138002668585008) (lf 125907840311429) (lf 125907840311429)) (lf 2023603) (lf 123157785665594))) (node (node (node (lf 9739988966106397196292) (lf 1008922874964770840) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288703019) (lf 137997836943368) (lf 3288703019) (lf 3288703019)) (node (lf 16174948497) (lf 5682263784414951669772) (lf 16174948497) (lf 16174948497)) (lf 3293463)) (node (node (lf 12013723795) (lf 8486529189186280128556) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 134702523662358) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1859683) (lf 828753600967917590) (lf 1859683) (lf 1859683)) (lf 3342673)) (node (node (lf 1269787) (lf 1008922876978036790) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 137999715991588) (lf 12819325087) (lf 12819325087)) (node (lf 16175177933) (lf 107764488405060) (lf 16175177933) (lf 16175177933)) (lf 123155503054859)) (node (node (lf 1351717) (lf 1035944469642133588) (lf 1351717) (lf 1351717)) (node (lf 14564335813) (lf 16846094520) (lf 14564335813) (lf 14564335813)) (lf 2039929) (lf 123159530078215)))) (node (node (node (node (lf 1106053) (lf 15033253899) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1035953273654001764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 134704671522884) (lf 1679437) (lf 1679437)) (lf 1153058959936815324)) (node (node (lf 13758734477) (lf 9150666008041444212760) (lf 13758734477) (lf 13758734477)) (node (lf 4228259887) (lf 1130511268005314572) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 6125012663782550487052) (lf 119311307530389) (lf 119311307530389)) (lf 3195179)) (node (node (lf 14295408773) (lf 8486340042399976734772) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 1130507970409906202) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1603336999258325028) (lf 828753601639006240) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3228009)) (node (node (lf 120957017735316) (lf 981896881435672634) (lf 120957017735316) (lf 120957017735316)) (node (lf 15235326147) (lf 1103512761730449446) (lf 15235326147) (lf 15235326147)) (lf 131407076245678) (lf 954862086109429812))) (node (node (node (lf 1409392645) (lf 6715389545532692463640) (lf 1409392645) (lf 1409392645)) (node (lf 11208532105) (lf 9150666050922397696102) (lf 11208532105) (lf 11208532105)) (node (lf 8117504253868195217548) (lf 134703731245130) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3350935)) (node (node (lf 927837191354318982) (lf 8412535047308448284716) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1369121227842879504) (lf 1130496974890811412) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711950553) (lf 909828289194442764) (lf 16711950553) (lf 16711950553)) (lf 3359031)) (node (node (lf 13745439023113) (lf 1035947773143072820) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 137999447097376) (lf 16711622837) (lf 16711622837)) (node (lf 13208337187768711561254) (lf 855785095410728998) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3359091)) (node (node (lf 10805829785) (lf 1080987068354396218) (lf 10805829785) (lf 10805829785)) (node (lf 14295802051) (lf 1130534359763107882) (lf 14295802051) (lf 14295802051)) (lf 811091) (lf 918834388602028086))) (node (node (node (lf 7231862348606289805445) (lf 1008906382290108440) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 138001058430984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448525) (lf 7453115184498247565320) (lf 14027448525) (lf 14027448525)) (lf 3162383)) (node (node (lf 14026940553) (lf 8412670155297269645356) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 1130534358286712852) (lf 12550824099) (lf 12550824099)) (node (lf 1810645) (lf 7305658332095684329492) (lf 1810645) (lf 1810645)) (lf 3293511)) (node (node (lf 119309428007063) (lf 1080962874132480052) (lf 119309428007063) (lf 119309428007063)) (node (lf 1126004372998013082) (lf 1130496975964553252) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642343) (lf 114361557975088) (lf 66528037642343) (lf 66528037642343)) (lf 3408255)) (node (node (lf 3422871587) (lf 1080976068272013388) (lf 3422871587) (lf 3422871587)) (node (lf 6912794691) (lf 16845176880) (lf 6912794691) (lf 6912794691)) (lf 1859795) (lf 102263641948218))) (node (node (node (lf 1122437) (lf 123159933288472) (lf 1122437) (lf 1122437)) (node (lf 3288703013) (lf 1103464381473275916) (lf 3288703013) (lf 3288703013)) (node (lf 696403) (lf 6272559594774731063308) (lf 696403) (lf 696403)) (lf 3195163)) (node (node (lf 7748434236364146507923) (lf 1035922479409578028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396149973036711974) (lf 1130511268676403222) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 7181492323) (lf 101165136478230) (lf 7181492323) (lf 7181492323)) (lf 3473749)) (node (node (lf 1270046982567772170) (lf 123159933534262) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12819308705) (lf 134701314867238) (lf 12819308705) (lf 12819308705)) (node (lf 15906480301) (lf 111063023288394) (lf 15906480301) (lf 15906480301)) (lf 1116976279532273688)) (node (node (lf 10773348923200854310916) (lf 9150666041026793046100) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118761216065732) (lf 138004682702958) (lf 118761216065732) (lf 118761216065732)) (lf 25233924200) (lf 116555346771979))))) (node (node (node (node (node (lf 286725) (lf 125358956118023) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 136354476015736) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 1130514569895690302) (lf 1663051) (lf 1663051)) (lf 2056411)) (node (node (lf 352267) (lf 123155503726616) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 1130493675819008012) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 7305577262904345001996) (lf 14295916691) (lf 14295916691)) (lf 3277089)) (node (node (lf 46732801155093) (lf 9150666019036560490540) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 1130517865746268182) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789635) (lf 972881983183503382) (lf 15369789635) (lf 15369789635)) (lf 3195235)) (node (node (lf 14698373275) (lf 1117012566570106934) (lf 14698373275) (lf 14698373275)) (node (lf 140750240546976) (lf 1130507971215212582) (lf 140750240546976) (lf 140750240546976)) (node (lf 7584211047) (lf 130854232637544) (lf 7584211047) (lf 7584211047)) (lf 954857684640038923))) (node (node (node (lf 1335431) (lf 1035953265466703883) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 1080990369439416422) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920104460) (lf 1130514570432561222) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2105593)) (node (node (lf 1215997189231296518) (lf 981883686356418604) (lf 1215997189231296518) (lf 1215997189231296518)) (node (lf 4228243495) (lf 1130517865075179532) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 7453223273088327909388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3506477)) (node (node (lf 3691192343) (lf 981896881033019444) (lf 3691192343) (lf 3691192343)) (node (lf 12416639157) (lf 1130517866014703642) (lf 12416639157) (lf 12416639157)) (node (lf 1099008066820260004) (lf 828753601907441700) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3441003)) (node (node (lf 10805829783) (lf 8412670162993851039802) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 1130507971483648042) (lf 15235375299) (lf 15235375299)) (lf 62129454063665) (lf 123157383012404))) (node (node (node (lf 4630814725) (lf 8412490000317058220056) (lf 4630814725) (lf 4630814725)) (node (lf 11141415048) (lf 1130485978969063432) (lf 11141415048) (lf 11141415048)) (node (lf 14027448523) (lf 134704133898320) (lf 14027448523) (lf 14027448523)) (lf 3178761)) (node (node (lf 5435957261) (lf 981886984891351084) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 1103486372243030036) (lf 3691421747) (lf 3691421747)) (node (lf 1126020867820241050) (lf 909804097522712588) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3211583)) (node (node (lf 1261025489527685128) (lf 1035951071677956148) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4228341803) (lf 1130512368859136032) (lf 4228341803) (lf 4228341803)) (node (lf 135805726941351) (lf 118759605190694) (lf 135805726941351) (lf 135805726941351)) (lf 3408249)) (node (node (lf 1319065) (lf 9150611983537613340730) (lf 1319065) (lf 1319065)) (node (lf 15369609413) (lf 134703328297008) (lf 15369609413) (lf 15369609413)) (lf 2056437) (lf 1035927978913873974))) (node (node (node (lf 581639) (lf 1008908581313396760) (lf 581639) (lf 581639)) (node (lf 837765199746654370) (lf 1130512367248523272) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15101206733) (lf 828753600028393480) (lf 15101206733) (lf 15101206733)) (lf 3326223)) (node (node (lf 1812111379) (lf 1035947772606201900) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 1130493676490096662) (lf 3557072917) (lf 3557072917)) (node (lf 141302345441441) (lf 101165002719252) (lf 141302345441441) (lf 141302345441441)) (lf 3375437)) (node (node (lf 101715631349897) (lf 8412553067204515938358) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 1130507971080994852) (lf 1564735) (lf 1564735)) (node (lf 61030076604459) (lf 111057654333488) (lf 61030076604459) (lf 61030076604459)) (lf 810731499300257799)) (node (node (lf 15235063971) (lf 1035951073825439828) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 134703463465030) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007269) (lf 123158993141767)))) (node (node (node (node (lf 155659) (lf 14630600715) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 1117018066544164964) (lf 15369347237) (lf 15369347237)) (node (lf 120410416455883) (lf 138003206357054) (lf 120410416455883) (lf 120410416455883)) (lf 2056413)) (node (node (lf 9887797105876965343236) (lf 1026904285038542872) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 95119165653132) (lf 1130496974353940492) (lf 95119165653132) (lf 95119165653132)) (node (lf 1744981) (lf 666609717644263436) (lf 1744981) (lf 1744981)) (lf 3162407)) (node (node (lf 10268876947) (lf 819754095341912116) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841255) (lf 1130534358420930582) (lf 105015642841255) (lf 105015642841255)) (node (lf 1035953273856082082) (lf 1071975468637208598) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457381)) (node (node (lf 10805797005) (lf 8486529194683838267446) (lf 10805797005) (lf 10805797005)) (node (lf 4765294659) (lf 1130514568285077542) (lf 4765294659) (lf 4765294659)) (node (lf 132507192058063) (lf 1071975472529522768) (lf 132507192058063) (lf 132507192058063)) (lf 1026915279751708683))) (node (node (node (lf 1597603) (lf 1080990361923141643) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 1117024664016584816) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 134703462809670) (lf 114912724082829) (lf 114912724082829)) (lf 3162371)) (node (node (lf 1695889) (lf 810742498040643628) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 1103464382010146836) (lf 12819226795) (lf 12819226795)) (node (lf 581655) (lf 7453232280287582666764) (lf 581655) (lf 581655)) (lf 3244337)) (node (node (lf 6715326495144419672198) (lf 981901279079596084) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622839) (lf 1130534358689366042) (lf 16711622839) (lf 16711622839)) (node (lf 1892455) (lf 118758262046756) (lf 1892455) (lf 1892455)) (lf 3244399)) (node (node (lf 12819095703) (lf 1026940574290968634) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 1103496269324222506) (lf 55531042086981) (lf 55531042086981)) (lf 132507192107217) (lf 1035926877187244039))) (node (node (node (lf 13221568645) (lf 6862999526919656341528) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1130493675550572552) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 16443441256) (lf 16040714443) (lf 16040714443)) (lf 3293449)) (node (node (lf 3288604689) (lf 837764095804915756) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 1130512368053829652) (lf 12282405043) (lf 12282405043)) (node (lf 14832853205) (lf 972859992816402452) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 101715094462613) (lf 8486529193584326639668) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576050203) (lf 134704671227936) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108016365720846502) (lf 118758664699946) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506553)) (node (node (lf 1843361) (lf 1080966172667363386) (lf 1843361) (lf 1843361)) (node (lf 15369543813) (lf 134703730999344) (lf 15369543813) (lf 15369543813)) (lf 2056439) (lf 119859250782266))) (node (node (node (lf 1630343) (lf 8855274908481676066840) (lf 1630343) (lf 1630343)) (node (lf 102266259726498) (lf 1130517864806744072) (lf 102266259726498) (lf 102266259726498)) (node (lf 132505178579089) (lf 891787499989942280) (lf 132505178579089) (lf 132505178579089)) (lf 3162391)) (node (node (lf 12013707411) (lf 1026943871886327852) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319140) (lf 1130496975025029142) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1153045214430625952) (lf 6272631657866327261206) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3178833)) (node (node (lf 7969822186296669536392) (lf 981896881167237174) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1432179320012849198) (lf 1103496268921569316) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1630363545428901930) (lf 118760007991358) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 954846692946640920)) (node (node (lf 12013887651) (lf 8486529211176512684116) (lf 12013887651) (lf 12013887651)) (node (lf 14564335815) (lf 134704134553680) (lf 14564335815) (lf 14564335815)) (lf 16712130743) (lf 112157300195339)))) (node (node (node (node (lf 548883) (lf 126458870685798) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 131956025983082) (lf 125906229502117) (lf 125906229502117)) (node (lf 119860593524939) (lf 1103490773510832196) (lf 119860593524939) (lf 119860593524939)) (lf 2007277)) (node (node (lf 13758505101) (lf 8855473066865280729112) (lf 13758505101) (lf 13758505101)) (node (lf 1433647) (lf 138001058463756) (lf 1433647) (lf 1433647)) (node (lf 1531270608053633044) (lf 675616913140924428) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309863)) (node (node (lf 12147957909) (lf 981886985428222004) (lf 12147957909) (lf 12147957909)) (node (lf 135801968320663) (lf 1130496975293464602) (lf 135801968320663) (lf 135801968320663)) (node (lf 1603338648727339076) (lf 909828290133966874) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3408231)) (node (node (lf 14832377997) (lf 8855473083357955145782) (lf 14832377997) (lf 14832377997)) (node (lf 13356277955) (lf 138003206160422) (lf 13356277955) (lf 13356277955)) (lf 1080995317645164718) (lf 1116987273641295883))) (node (node (node (lf 1409359877) (lf 1117024657037197319) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 9150666049822886068324) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 1103496271471706186) (lf 130306155323533) (lf 130306155323533)) (lf 3252619)) (node (node (lf 1433759) (lf 7822239236948668891180) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 1103472078591655956) (lf 16040583343) (lf 16040583343)) (node (lf 123709622493337) (lf 909804095509233676) (lf 123709622493337) (lf 123709622493337)) (lf 3391797)) (node (node (lf 819742003734659206) (lf 8855392017465150701620) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416622745) (lf 1130494776672829472) (lf 12416622745) (lf 12416622745)) (node (lf 56631493189671) (lf 118758262505508) (lf 56631493189671) (lf 56631493189671)) (lf 3441009)) (node (node (lf 158331889188880) (lf 1026943872825851962) (lf 158331889188880) (lf 158331889188880)) (node (lf 11953940561512599404548) (lf 134701583761450) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1153054011731837136) (lf 1080962874132037643))) (node (node (node (lf 11074183301) (lf 810731502924365848) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 134699301601288) (lf 58827831894059) (lf 58827831894059)) (node (lf 184723389906960) (lf 138004682096744) (lf 184723389906960) (lf 184723389906960)) (lf 3244301)) (node (node (lf 10805715085) (lf 918828889097732140) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 134700107366420) (lf 12550856883) (lf 12550856883)) (node (lf 15101305037) (lf 738671705970737172) (lf 15101305037) (lf 15101305037)) (lf 3162439)) (node (node (lf 119307817394327) (lf 1035926877456089140) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015911211163) (lf 1103473179177041956) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870067985174806694) (lf 909820590197129258) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 2617548835) (lf 123158993387596) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 16443441200) (lf 125908377182341) (lf 125908377182341)) (lf 2056419) (lf 123157785034763))) (node (node (node (lf 1188959098322862084) (lf 8412670144302153367576) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 1130534357481406472) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353681) (lf 5903624713299868942348) (lf 132506252353681) (lf 132506252353681)) (lf 3408153)) (node (node (lf 14161207443) (lf 1026915280154820652) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 138001058545686) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 972868789043773462) (lf 6913040483) (lf 6913040483)) (lf 3375445)) (node (node (lf 1270046982567772170) (lf 8412670160794827784246) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12819292335) (lf 1103512761596231716) (lf 12819292335) (lf 12819292335)) (node (lf 16175177901) (lf 118760544862278) (lf 16175177901) (lf 16175177901)) (lf 1035911486239457304)) (node (node (lf 55528894275619) (lf 8855473099850629562452) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027366537) (lf 16443179112) (lf 14027366537) (lf 14027366537)) (lf 25233924200) (lf 123159530496084)))) (node (node (node (node (lf 1204357) (lf 131956428824688) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 125359358820452) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 138003206406212) (lf 44535388921925) (lf 44535388921925)) (lf 909375)) (node (node (lf 918828891648401540) (lf 6715425585324827770924) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485359) (lf 1103490769752735756) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 7305604284502109274124) (lf 117112149942421) (lf 117112149942421)) (lf 3244331)) (node (node (lf 14295670933) (lf 837768493851426868) (lf 14295670933) (lf 14295670933)) (node (lf 9076626847213796245654) (lf 1130511268944838682) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1603338648727093284) (lf 7305658338692754096160) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3309929)) (node (node (lf 120957017735308) (lf 1008918479199895610) (lf 120957017735308) (lf 120957017735308)) (node (lf 13624729795) (lf 1130534359494672422) (lf 13624729795) (lf 13624729795)) (lf 1974385) (lf 954862082686615563))) (node (node (node (lf 2483134469) (lf 6862963498122637312024) (lf 2483134469) (lf 2483134469)) (node (lf 12416508041) (lf 1117024657037197418) (lf 12416508041) (lf 12416508041)) (node (lf 8707800064226900869260) (lf 138002266128458) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3482023)) (node (node (lf 1187857) (lf 819749697295401004) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 134700106907668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272217) (lf 118759604977676) (lf 15101272217) (lf 15101272217)) (lf 3408183)) (node (node (lf 18143619768329) (lf 119858847891508) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515673) (lf 1103486373048336416) (lf 1515673) (lf 1515673)) (node (lf 131407143526599) (lf 882806693175001126) (lf 131407143526599) (lf 131407143526599)) (lf 3391859)) (node (node (lf 1319071) (lf 1117015865373425722) (lf 1319071) (lf 1319071)) (node (lf 15369543875) (lf 16443179056) (lf 15369543875) (lf 15369543875)) (lf 811059) (lf 954863185621057590))) (node (node (node (lf 1105927) (lf 8412535036313332006936) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1103486371437723656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573325) (lf 972858892499451912) (lf 123709085573325) (lf 123709085573325)) (lf 3211535)) (node (node (lf 14027071633) (lf 954857686116761644) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1130488178931875862) (lf 12550824083) (lf 12550824083)) (node (lf 1810637) (lf 765693303735009300) (lf 1810637) (lf 1810637)) (lf 3342663)) (node (node (lf 119307817394325) (lf 1116991671688314932) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126002723126591642) (lf 134701180649508) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66528037642341) (lf 14497022000) (lf 66528037642341) (lf 66528037642341)) (lf 3441023)) (node (node (lf 6644097059) (lf 123159933780052) (lf 6644097059) (lf 6644097059)) (node (lf 1468229558381068294) (lf 134706147213360) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 1859763) (lf 102261695397899))) (node (node (node (lf 1187977) (lf 1080983767537811480) (lf 1187977) (lf 1187977)) (node (lf 26941055082509) (lf 1130485979237498892) (lf 26941055082509) (lf 26941055082509)) (node (lf 680003) (lf 666609713886167052) (lf 680003) (lf 680003)) (lf 3277083)) (node (node (lf 1220629) (lf 8855473077860397006892) (lf 1220629) (lf 1220629)) (node (lf 1396149973036711958) (lf 1103490770423824406) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 7181459523) (lf 118757322522646) (lf 7181459523) (lf 7181459523)) (lf 3490133)) (node (node (lf 12550660251) (lf 1026940574022533174) (lf 12550660251) (lf 12550660251)) (node (lf 17248542905) (lf 137999849750566) (lf 17248542905) (lf 17248542905)) (node (lf 1080994217999302828) (lf 114361558171728) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 810742494416699403)) (node (node (lf 11611185315) (lf 125359359737956) (lf 11611185315) (lf 11611185315)) (node (lf 114362498449544) (lf 1103489673596534846) (lf 114362498449544) (lf 114362498449544)) (lf 1153058410315284696) (lf 1080980466318344203))))) (node (node (node (node (node (lf 548869) (lf 125358956118027) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 1035953273251348580) (lf 125906229436579) (lf 125906229436579)) (node (lf 1486229663507824650) (lf 1103496270666399806) (lf 1486229663507824650) (lf 1486229663507824650)) (lf 2056379)) (node (node (lf 614411) (lf 1080987066072694808) (lf 614411) (lf 614411)) (node (lf 130303739125925) (lf 1103473177566429196) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569923) (lf 7453151215494289850380) (lf 14698569923) (lf 14698569923)) (lf 3326241)) (node (node (lf 46732801122309) (lf 6863008549512073887796) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091735) (lf 134704671146006) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789603) (lf 891795196571336726) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 120409073868947) (lf 1026943872557416502) (lf 120409073868947) (lf 120409073868947)) (node (lf 17181425824) (lf 1103489671985922086) (lf 17181425824) (lf 17181425824)) (node (lf 62129856897071) (lf 1071975471858434118) (lf 62129856897071) (lf 62129856897071)) (lf 119858310512647))) (node (node (node (lf 1597575) (lf 125351439925259) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109417990) (lf 1117019166458445926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495237412451287052) (lf 1103496271203270726) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 17248952545)) (node (node (lf 1187975) (lf 1008905284120641580) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 134699570495500) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 972867688861040652) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3522861)) (node (node (lf 3691175955) (lf 1008918478797242420) (lf 3691175955) (lf 3691175955)) (node (lf 101717107974297) (lf 134704671178778) (lf 101717107974297) (lf 101717107974297)) (node (lf 1099004218327990436) (lf 7453250307880231714852) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457387)) (node (node (lf 12819112095) (lf 954865382698156090) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 1130511270018580522) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1657386792662138960) (lf 123157382332427))) (node (node (node (lf 9463472261) (lf 8486276976612030644248) (lf 9463472261) (lf 9463472261)) (node (lf 101166211170440) (lf 1130488177992351752) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027448519) (lf 138002668781648) (lf 14027448519) (lf 14027448519)) (lf 3211529)) (node (node (lf 2214731785) (lf 1008908582655574060) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 1130507970007253012) (lf 3959857203) (lf 3959857203)) (node (lf 1126020867820175514) (lf 8781559983183671934988) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3277119)) (node (node (lf 1261025489527668744) (lf 123157382774836) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4228341787) (lf 1130514567882424352) (lf 4228341787) (lf 4228341787)) (node (lf 131407143297191) (lf 101166210678822) (lf 131407143297191) (lf 131407143297191)) (lf 3424633)) (node (node (lf 15100813465) (lf 1035930175990972474) (lf 15100813465) (lf 15100813465)) (node (lf 13758931077) (lf 138001863180336) (lf 13758931077) (lf 13758931077)) (lf 2007267) (lf 1080963973643681803))) (node (node (node (lf 1122439) (lf 8412553050711841521688) (lf 1122439) (lf 1122439)) (node (lf 95669055742114) (lf 1103492968507588616) (lf 95669055742114) (lf 95669055742114)) (node (lf 16174948557) (lf 7305658325498614562824) (lf 16174948557) (lf 16174948557)) (lf 3178773)) (node (node (lf 1812127763) (lf 119858311020588) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 1103473178237517846) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1153045214430691536) (lf 8781541973183208931348) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3391821)) (node (node (lf 119309428072601) (lf 837769593363054646) (lf 119309428072601) (lf 119309428072601)) (node (lf 4228341815) (lf 1103489671851704356) (lf 4228341815) (lf 4228341815)) (node (lf 58830516477995) (lf 118761215098928) (lf 58830516477995) (lf 58830516477995)) (lf 810731499300257803)) (node (node (lf 11476983971) (lf 123159530258516) (lf 11476983971) (lf 11476983971)) (node (lf 14027382981) (lf 138001998348358) (lf 14027382981) (lf 14027382981)) (lf 2007253) (lf 123158993141771)))) (node (node (node (node (lf 286731) (lf 131956026171504) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 126458467795046) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 134702925938750) (lf 120410282221763) (lf 120410282221763)) (lf 2105589)) (node (node (lf 81000834017446539126980612) (lf 8855464059666025971736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129753983303844) (lf 134699570036748) (lf 129753983303844) (lf 129753983303844)) (node (lf 46734814781461) (lf 8781316788803793485836) (lf 46734814781461) (lf 46734814781461)) (lf 3211559)) (node (node (lf 12147925139) (lf 8855256909476329340980) (lf 12147925139) (lf 12147925139)) (node (lf 105015642742935) (lf 1130491477735243802) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 828753601236353050) (lf 1876069) (lf 1876069)) (lf 3506533)) (node (node (lf 10403094669) (lf 1026920777712959542) (lf 10403094669) (lf 10403094669)) (node (lf 6644342851) (lf 1103496269055787046) (lf 6644342851) (lf 6644342851)) (node (lf 132507192058031) (lf 130856380121192) (lf 132507192058031) (lf 132507192058031)) (lf 1035922479140667403))) (node (node (node (lf 873787397950718084) (lf 1117019159478976523) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12282355879) (lf 1035953265735155812) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 138001997692998) (lf 112713566560397) (lf 112713566560397)) (lf 3187075)) (node (node (lf 1302663) (lf 8855247897879028072492) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1130485979774369812) (lf 16040452267) (lf 16040452267)) (node (lf 188021991850006) (lf 7453250294686092181516) (lf 188021991850006) (lf 188021991850006)) (lf 3309873)) (node (node (lf 711652314142883974) (lf 1008922876843819060) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416639129) (lf 1103472079396962336) (lf 12416639129) (lf 12416639129)) (node (lf 61029942616135) (lf 90166933192740) (lf 61029942616135) (lf 61029942616135)) (lf 3285391)) (node (node (lf 855771900802187414) (lf 119859250544698) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 46734412128261) (lf 1130517867088445482) (lf 46734412128261) (lf 46734412128261)) (lf 141303419363537) (lf 1035926879402246196))) (node (node (node (lf 10000375941) (lf 1008905282778464280) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 1103473177297993736) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 134706148081774) (lf 16040714439) (lf 16040714439)) (lf 3326217)) (node (node (lf 5436088337) (lf 8855274919476792344620) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 1130514567077117972) (lf 12550840499) (lf 12550840499)) (node (lf 14832853197) (lf 675621314945531924) (lf 14832853197) (lf 14832853197)) (lf 3195205)) (node (node (lf 119307280507029) (lf 1026919678201331764) (lf 119307280507029) (lf 119307280507029)) (node (lf 11584834533905444192282) (lf 134700912672800) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1071983720075411622) (lf 93465468076074) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539321)) (node (node (lf 10805780625) (lf 1116994970223198266) (lf 10805780625) (lf 10805780625)) (node (lf 125908377247941) (lf 138002265882672) (lf 125908377247941) (lf 125908377247941)) (lf 2023651) (lf 119859250151435))) (node (node (node (lf 1122313) (lf 9150422813661565763608) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 134704671031304) (lf 1417261) (lf 1417261)) (node (lf 16175079633) (lf 8781541966586139164680) (lf 16175079633) (lf 16175079633)) (lf 3227927)) (node (node (lf 14161191059) (lf 123156845903916) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319124) (lf 134700241125398) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1153045214162190496) (lf 738672805482364950) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3211601)) (node (node (lf 7969822190145161576584) (lf 1008918478931460150) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325111) (lf 134704671260708) (lf 12819325111) (lf 12819325111)) (node (lf 1630361895557480490) (lf 104465953521726) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 123155503054855)) (node (node (lf 15235113123) (lf 8855464092651374805076) (lf 15235113123) (lf 15235113123)) (node (lf 14027382921) (lf 138002669437008) (lf 14027382921) (lf 14027382921)) (lf 16577781943) (lf 1080976068271767563)))) (node (node (node (node (lf 548899) (lf 126458870415371) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 136354072559722) (lf 125905692565637) (lf 125905692565637)) (node (lf 119860459299010) (lf 1130514570298343492) (lf 119860459299010) (lf 119860459299010)) (lf 2007261)) (node (node (lf 11610988677) (lf 1080947480969691160) (lf 11610988677) (lf 11610988677)) (node (lf 3288719403) (lf 1103486371706159116) (lf 3288719403) (lf 3288719403)) (node (lf 186922681532436) (lf 828744804203675660) (lf 186922681532436) (lf 186922681532436)) (lf 3326247)) (node (node (lf 14295441557) (lf 1008908583192444980) (lf 14295441557) (lf 14295441557)) (node (lf 7010591510958326464662) (lf 137999044444186) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1603338648727339044) (lf 118759605092378) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457383)) (node (node (lf 14832279693) (lf 9150620988537844842550) (lf 14832279693) (lf 14832279693)) (node (lf 13624713411) (lf 134701315325990) (lf 13624713411) (lf 13624713411)) (lf 131957436039342) (lf 837768490630152203))) (node (node (node (lf 2483101701) (lf 1117024657037197323) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1080990361923174502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 1130517869235929162) (lf 130305886822541) (lf 130305886822541)) (lf 3285391)) (node (node (lf 1695903) (lf 981884785868062764) (lf 1695903) (lf 1695903)) (node (lf 1071961176664260774) (lf 1103473178103300116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711885013) (lf 118756651433996) (lf 16711885013) (lf 16711885013)) (lf 3506485)) (node (node (lf 1253401) (lf 123159933517876) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 1130496975696117792) (lf 16711622837) (lf 16711622837)) (node (lf 61029808136231) (lf 828755801064947750) (lf 61029808136231) (lf 61029808136231)) (lf 3457393)) (node (node (lf 19327623184) (lf 1035951072080609338) (lf 19327623184) (lf 19327623184)) (node (lf 11953940565910645915652) (lf 138000118644778) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 140753663541456) (lf 1116991672695062580))) (node (node (node (lf 13221666949) (lf 8855247886883911794712) (lf 13221666949) (lf 13221666949)) (node (lf 58827831861283) (lf 137997836484616) (lf 58827831861283) (lf 58827831861283)) (node (lf 1513271052884082704) (lf 5460866824533992112136) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 3293453)) (node (node (lf 14026940557) (lf 981901278542725164) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 137998642249748) (lf 12282388643) (lf 12282388643)) (node (lf 1843421) (lf 828752501322055700) (lf 1843421) (lf 1843421)) (lf 3211591)) (node (node (lf 101715094462601) (lf 8855473082258443518004) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998078634) (lf 1130494776941264932) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 62129454243941) (lf 118758665158698) (lf 62129454243941) (lf 62129454243941)) (lf 3359103)) (node (node (lf 2885984291) (lf 1080987069562355788) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 16846094384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056403) (lf 1026922976333217803))) (node (node (node (lf 1188963496369373188) (lf 8855392002071987912728) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3020251173) (lf 1103463281961631756) (lf 3020251173) (lf 3020251173)) (node (lf 8855446076609906966672) (lf 6051198665889813790732) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3490073)) (node (node (lf 12013756563) (lf 8855464070661142249516) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 1103486372377247766) (lf 34638307680295) (lf 34638307680295)) (node (lf 7181475939) (lf 765694403246637078) (lf 7181475939) (lf 7181475939)) (lf 3391829)) (node (node (lf 155032951603210) (lf 954863183674900534) (lf 155032951603210) (lf 155032951603210)) (node (lf 12819292319) (lf 1130534359360454692) (lf 12819292319) (lf 12819292319)) (node (lf 15906676941) (lf 108864000032838) (lf 15906676941) (lf 15906676941)) (lf 83569997447179)) (node (node (lf 55528894341157) (lf 9150621005030519259220) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564237449) (lf 16845832296) (lf 14564237449) (lf 14564237449)) (lf 25233924200) (lf 123159530078219)))) (node (node (node (node (lf 1335429) (lf 131956428636171) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 1080989269927788644) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921869) (lf 134703328591940) (lf 44535388921869) (lf 44535388921869)) (lf 25636487230)) (node (node (lf 139275) (lf 6862999537914772619308) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 1130512367516958732) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 7453178237092054122508) (lf 119311307415701) (lf 119311307415701)) (lf 3260715)) (node (node (lf 117110136283269) (lf 8855274923874838855732) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 1103490770692259866) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 130307497681061) (lf 118759605141536) (lf 130307497681061) (lf 130307497681061)) (lf 3342697)) (node (node (lf 120956615032972) (lf 918836585679126586) (lf 120956615032972) (lf 120956615032972)) (node (lf 14161600707) (lf 134701583302698) (lf 14161600707) (lf 14161600707)) (lf 62129856913489) (lf 119858848129076))) (node (node (node (lf 4630618117) (lf 7822194189957278826520) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 1130480481410842632) (lf 12416491657) (lf 12416491657)) (node (lf 8707854109071898132620) (lf 1130534361910591562) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3514795)) (node (node (lf 1140957193) (lf 8855256905078282829868) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 137998641790996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711884953) (lf 101164465848332) (lf 16711884953) (lf 16711884953)) (lf 3424567)) (node (node (lf 18143619751945) (lf 1080983769416859700) (lf 18143619751945) (lf 18143619751945)) (node (lf 2039993) (lf 1130507970812559392) (lf 2039993) (lf 2039993)) (node (lf 131407143526567) (lf 891813892429758502) (lf 131407143526567) (lf 131407143526567)) (lf 3506547)) (node (node (lf 15100813471) (lf 8486529196882861523002) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311491) (lf 16845832240) (lf 125907840311491) (lf 125907840311491)) (lf 679987) (lf 119858981683207))) (node (node (node (lf 73735) (lf 8855256894083166552088) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 1130507969201946632) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206735) (lf 972859992011096072) (lf 15101206735) (lf 15101206735)) (lf 3244303)) (node (node (lf 936836693155217544) (lf 9150539918246993887276) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 6863008549520194945170) (lf 1103469879702585366) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709890961617) (lf 828755799856988180) (lf 123709890961617) (lf 123709890961617)) (lf 3195211)) (node (node (lf 101715094446217) (lf 9150666023434607001652) (lf 101715094446217) (lf 101715094446217)) (node (lf 483381) (lf 137999715532836) (lf 483381) (lf 483381)) (node (lf 1621357445551800420) (lf 12348882992) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3473791)) (node (node (lf 11208532131) (lf 1080983771564343380) (lf 11208532131) (lf 11208532131)) (node (lf 13893165251) (lf 138004682096688) (lf 13893165251) (lf 13893165251)) (lf 1728691) (lf 1080966172666970123))) (node (node (node (lf 1253513) (lf 1117012564556840984) (lf 1253513) (lf 1253513)) (node (lf 3288702989) (lf 1130488178260787212) (lf 3288702989) (lf 3288702989)) (node (lf 679955) (lf 828743704692031500) (lf 679955) (lf 679955)) (lf 3293467)) (node (node (lf 46730922074131) (lf 9150620983040286703660) (lf 46730922074131) (lf 46730922074131)) (node (lf 1396146124410372118) (lf 1130512368188047382) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 7181459491) (lf 82470351798294) (lf 7181459491) (lf 7181459491)) (lf 3359063)) (node (node (lf 14698143899) (lf 1035947773277290550) (lf 14698143899) (lf 14698143899)) (node (lf 17248542881) (lf 134702523793446) (lf 17248542881) (lf 17248542881)) (node (lf 1957999) (lf 1071971072872398928) (lf 1957999) (lf 1957999)) (lf 837764092583575559)) (node (node (lf 12148056227) (lf 126458871365734) (lf 12148056227) (lf 12148056227)) (node (lf 118760544960648) (lf 1130511271360757822) (lf 118760544960648) (lf 118760544960648)) (lf 1153058410315284664) (lf 1117009264881107028))))))
set_option maxRecDepth 524288 in
private def p28478 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21413a80c3001138860058de31bea0ac4128860717460c1471083789c6301c400181289c5f0afc0524e2d81160aec715c6531c531d4c355424f888a02ea005c00b047218241278e27834e0e22712c7410cdd2d8e3a0865e849f0ac4708800b0d2601ac12886090c0e0de405d8389061e0634127826f16c50afe33182bf0d5f18e43574b6396c62efa70bc00707b92d8e598800916c6111c11d83be96c7032430586090c0a08ec1198a650b6229cc2d0852f1421002614e860505763794354800900c201943178aed15fe1a646dd825b0aca2c02598c083010a2c521dfc0d1019229b2127c1df00a2182c2ec85d70baa171404e819105de03ec10d8db1077e148a005c2b10d2601ac128860b0c12181c2ec85d7051e002c1278379060a0c3c7088389017606340c880fb16622e8c57a8bbf16320a8c04185d70baa01846f280d101922fbc52d8047088a111c04e8db108660e9a598cbbf16c609c45d1466d8ea219b2127c2b10d2609440d681a71c420214151824f16be2b9459880cd1c2e04f45b1823d1499093e12882b10d2638841518085034e06b41278b3b15e2388c7128a569c2f018470b4e25847a2efa711c061006e031c09e8de980e2379e0528de90c89093e12882b10d26002c71081d7054602140d381ad016e182c147806b0c0a17542e68271049e388c18282370576152c3548dbb0c5e1a6412d8565160201846f34e239c46093e30280cd01a2093c5a58e03168d388e15180851c461aa4317865b15ea01840524e238546181415e85a317de093c7018bea9c43069c0d581ad17422c545768b37053a020c03080cd014a196c31786a9053a0b042d08bb69c3f1cbc33e424f8c0a387a005c0291c2600b400f860b05621a4c14782510c12181c302822b045a37841bc809d016e06b40d3841b08320e2411e85b10016093c5788ae5160209c470fc56511cd093e0308de70aca093c480858511f5093e2b28605049e09c45b985a11429093e59d8a57027a031c127400b80162bb2708c60901aa0e226f3c2a3010a2f3c5b58b4704e2379a005cb3717422c545d580cd053a020c073800a8d27181c70842518c16181c12886931be20ac41478e1183ce09b26dacdb5057537c65ef8693173a0944137860b0c0e0a3c156826d0052384c59680831c1a03346f84e0d8532018c6f246938d2638341288285177602145ef8297035a2c3403081a716a60334052865b0c5e384270dc26f0575381e703868c9c2309bc6edc6a905751a4e6f886931c3e29d2349ce1b05622e740588bdf1c2238341288bdf050a2eec0ec829705ea1a4c6ed4e1f847e2fea70ec2bb1b6a088a70dc1b10c12181c1bc8e1986520e2270ac7530cf538361288de38c16181c1488293055a1e1e0f0826c8dc31d4436a46378ea61972005c1770cf619f431986370cba1b84052800b080d09463c38bfa849f018404286070c0a3854052824f04a226ba555c5d90b9a01a4035831d1bc51e1e6fa8bbb0f0e019c0588a7506f62d4c7068bde8f0f0dec5ef8df517761e1c1388b7715562d4c11f8a751c1b017c0668297010a38340d68b0d027a385e0528e158cb618bc34081b49c1b181c1bc8307060a2c345ce813d1c19384e0d58ddc95571e1c6fa8bbb016a0ac45ce8bdf04e22ddc555837b16a6384411f8a749c23383409b813f027a2b6c5868e0f81d204b2706c0cd00c606cc34186350c9201e2555cdf517761e1c5ef827116ee09d455582b1173a076414a82f5060e2c3411f8a750d262d4c0c681911c191a4e03182230d1a18bc32280c90d2604f400180708d27018c09e8129044619c439786929c1b2cb4073806315b608fc53a813b006a0324705c12900e238263368e078ea21912334c7530cd11e1e6fa8bbb0c0a181c46288e704aa1e1c0428bdf1bce37c2702c7590e75380e21684149c0306345554dff8ce607641118dfd8c721a526fdc1cd09d91c8e3aa87229bf31a5405286390cc537de30386051bd937d63038df3855a09a26f8cb5306f62fea6f7c1d90445376e6ed8b0c9bdb03c40c44deb8d5237a63a8865a9bcf03346f2c2bb0d5230fe317865b014930ce6198dbb187d378e30380af01620de26f0c6070e6f02a405583788c7b18f439b4ddf842236e26eec6070c0a06226edc30717f53766305860906ea16c42dc84490b351b062f383c309b21282320c6410d81372e0f481eb0bc11d5e26e8dca8bfb178c25b85fc8c7f1bf42fc863f0e99190e32187568d6b1d5435a4dd58bd237526ebc4730175190e32187430bf1375616682ee8c0317b42f18625065a180235dc7590d75374e09282fc8df31d2437c4dd181f203dc2f04dcf81ba0e2233bc63f0ced37362f185fc8dff1d6437f4dcb839202540ce4dc98baa171c6d14265855a09926e3c2ab04cd37162f285230c3212826e1c47b0921078e0f181e106b937061ac835d1b7f07846dec2ad04cd36ee225839d083136e62f4833305d936de15e8db58d1a1d44354435d8c0e0d726d9c2cf05d936c6059802e83cb078c0f285e08c0718943014daf89aa110a6d6c4bb0c0536ae2bd861a9b53178c3014da78ea21bb26d2c219040e00ba6d1c4dd0c35368615782689b3f079c1324d9d8bee145c6cdc7450e131d543844d998a8e364222fc45f08e202ea6cbc5f70c3e1d0c6cac7590ead364e2418485005d36460f382ab046d) (q (ReplayFast.packedGroup 6 0x9440438a2f053a2e8c7198a95031a2c64073872d0c66032452d83f917e518ce03180a50cba18cc33d81768e5b094400580a11c9e202c1568ba30aca28bc30586090b6a2fbc2d1872c9ceb09c45424e6f801639bc5c04e73806a01c2737c00b1cde0dec59a4e6f84a2002c51780a115d20184043829d019a029432d862f0d522e64735c5a10581202e30385d90b9a069c1bd831d06f10286005880b01410ae65c6853718490286050800b057239ac7378b8c9ce31d4c3294e6f801609443028dbb171614bc5cc4e6d81a2030c5c88e03151139ae12880a1057218142988e6b1b7630f2735c251185f14dc2988c2e9cd31aa41604e6785ea37ba732c60516262c8c29b8dbb16410ae612882b90142159430586090c0a16142d88a149cc736543834e058a2e170470287069cc30d244d742b9835a37dc59880a104a228bc14e800b16f2018c29b8ba91cc2029432d862f0d52161416040a1835a37dc1288a2f053a002c30280a11b760ae44058b79162a2eac72fc08700c6397c0528e6181a203245d783ef14a5397e04380630cba197c31986350cf61a44112801302ed202e0d68607055a09a4136837903fa0c1c121458b810a018c0ec8c1904b61a3c3a9869a857309440058a2f014206b415c858b0aca18142ea85cd0a9a283a2c5c0850c0a36ec5c68e0d01a2032461b83ef14d10ae604286051b760a742c585a10572202c5c68e5b80c638ea5b1cb630d21202e30285651016021472586350d2230645cc4e53839a0e222c5c58b0aca394a72ac0631831394e30586090b621cb63028a148b1709d404286051b760a745508b8d00c6306434786910c6618d433d865f0e5a162c12986051b7637dc591829d014a05d406680e5168e06445674e518c0a0afc1298a0e983b181c7288a36972b160c540463980a6027215fc6070b06271a050c00b178e17342ea855504a228bc14e860b0c1218140508de31bea0afc5468b791752030c31c8a53172a16d472a4b9587f22eca31cc033184201d41128645002e18bc36a83dc857f02846f1800b0b9a17542aa8251145e0a7430282bf183a2e5431c8445082a119c72982751cb323ec2c188fc9ca72f1c5448a9f147e308460c4c1d8192030c60e8a3e857f0afc06880c31549028600585cd0baa155451782510142396472983bf057d394e31c8e03888a380a31cc29d0c0a18e40648e5314d118e65e386050c72394c61246399cb6306434a8c210c7229a436d8e4c9cb718147298b8c8c771b74052863b0cc9308634686950c5e18e432286db184139660058e59178e17342ea855504a228bc14e8b791752294c0648e5b1cbe02e47018bab07220f7436a86db0c5e18e4322869500ea00141124e5f835a37dc598860706f20bd472ecdf9044d396e30586090b6a395a72cc1ad0c0e0ab41348379050a0c1c1204e578c0a39565d785a31421385e052865b0cbe18bc31a86450db2308670b80748143002c1288a2f00fe02845ca8c209c931d0436c4c43855a2e8a610c6071842090c5d182ad050a09a2610c1ad00d20c1c0994b95978e17342ea8555053a182c30482bf07ea0fe42d88c210b42310c354862f172a1a3460c4c21978e30bc6108b99071a30641ee8e3d8d2a1c0436d42bf810a2f1c2e685d50aaa0a7430586090b6a0afc71dcdf91831310e3038a371392094c15e42bf810a0a743038b910b4628dc4e480a504a60afa5e3c06300ca2e2a050c00b04a228bc06880a1053a181c60e8bc718862ebc5c882ad1c73089471bc1d304d9310e03f8047035a01a430585d90baa17141fa8523026604bc17a8307005203a4113824305de2de4142821a983b0334050829d178e306459a837b170130660ec8224978f034406680a10d2a18e436d8bc7168a0dec5f34bc787ba0e345e383f507f230725e3cc1907ee310a517c00b04a22df403182a71c7238f451781ad1c922e840ec8e371c76089434a86390db639545e583dd071a2f1c1fb8bd69cab2df471d86050baa17346dd8bcf0a9a394e2b28a0e9c9b0e441ee4e3794ae031c59d837b0491380e3028e02945f38f45178a57018e38da517c00b04a238e47268e491c7a02f45df804716fa2e840ec82a700c6182c30486070baa17342e2823f0b6215345ed8b5f0a4a0a3c298809d044a1a4431a872d145e2f4c2cf88fd0b16394612989c8945f10cc2168bc7179e144c2b28a2e9c9b2bc471e81a71676033c0638bd31c9a295a727c609071139361f78e47895a2f2a71ec25100162df415380630c0e38f405a81ab162e020c052865f0c6a1a445ed8531044a074c0ec826d174138f60058b7d04a2391c71e4e4b8cbe0292724c607055a09a414283790652090a723c6070106021458b8ba11bba0ab4722c02904d938f615380630c0e029432f86350d22390c17a8379055a2e840ec8e3c9c87018c30382231bde074c5d08e41855a09b271fc18d167538e6128800b16fa0a9c0318de3152237d40408ba11c7202940ec82a700c6197c31a86911c7b089471dc53117b538e654880c11c6f2cec1bd8bbe9c6b2f3c6dd8bca9c43168c2d08c46950323f42c4890080170944710800b1bc637d415886071502069c1bd8379061e2efc711ce3315292a063048389054602146f18df50562181c11c8305047a0de40d68e351c662a0453e8a851c4628fa71acb3b16be295c7118af09c67) (ReplayFast.packedGroup 6 0xbe456e812d005209b458a828f0b160834595855913810efe5f58c17162e30bc589829900c60efc6f180091c1a18243038b0f155638441c481a706f202ec17a844d08922c8c592808701a23a0415d8b150d5a09b43a081d30d22088a587cb130532018c7068605168e0dec05b8b0f1c9e03346dd8b23010e3792617c3bf1c1a182c3498c2f04720a3a742c36711792fae1b08beb1d06181c199836312393a0e30483829cff07341c34e7b983239d62968e73858216742c84e278b3a164a5f5c26f0c0e37d47068c17162a2c6419e837b17d6389c4358b0f15ba04f45234e698c0e39a2737c6071c1a39b60d583789cd309ac1348029016a377272cc03900e939462ac8d9c9c4f08fc58b8271162137de0d48df69c4700cc01a8a99031e2b1a706c2b50011305e0d58df70bb217343038009056a2d1c1bc8c1706392ace09e813b1566063453c4bc7886602725a5cb150aca2c8a1dfcb4b0c12181c00482b5077e1b8e7138378877f37d45a58c2f00120ad455585d90b9a182430582f5063a06b41df844f0b2e09241f785b8877f37dc5988e21178e383405e80c301a2388c727844d08920efc5c88aa5186e30a46f78047013a0e4434a841b0e021b8c2034e4f8baa1734719c5510b35388e61e8bae9c430a5c14c8b789c1b2f1c15d86ad0e821a447068def170138365e38b791752089c2998bb69bb3001403a4c4381ba30f622480ba985f002415a86090c0e0e240d38379182f08cc6ec8592969737d45a58009056a0dec5f58b47016e06ac2cb8b310b3a305c11e8a4905861ab43a08649185e2bb4522829700be38ba617ca4900c230f46178b36987b018460e8c2f852e38ba60ec06114a604f403c4c1795d22de459a8061052e03347174beb8c0e06b41838378974f03ac7094b4b97d6002415a837b043a37d42ea85cd168e2e9c05b80d1019a166c5a58bef87de15425f5c00906f637d45248ba7856a0a640318b47016e165c2ce81ab166238ba5a3c607168d2d8e03481ad16c52e662c98b738b3a38ba5b1c30702592d6e3a886988c6718cc73a8a8c952b18145d58dbb17512a06156860704d209bc7064a2f96c637ba449c7410d211cb609d81288c6b03240618a3e8c6709f413a8b5a8c5f1a0c15fc7410c9102860318e7280130afc0058633171a094451780a10c5e310c5bc80850c0a36ec5c585cd0baa1554736872d0c16182430380090b622e6412985a10a5e2722317cae900c239b414e8e4f10160ab45bc8e33010a2a240528e030cb62e4431785a31cd10afe0508251145e002c30282bf1c9e202c05c82ad112610640158e13166218146dd8063053a2e8c5f381d90a6e08947198691152a18d4701865f17de28de06880a491270afc3198bea857f1cb431980a104a228bc005860b0c1217542e6833d146e08fc2d8854d057e2c045348c3d0b4214c47118894857f08fc30386051b7630bc15f8e591bc608247018e2113920d7c4ab42bf8c0a36ec6178c4311260a7454085a1057e094c5db4a81905a30745298aed1d0a39fa51bc72d0c660284517800b04a2182c30485d50b9a16c42a68a3716d62dcc62185a10a620a3c5ad8c1d1cb128de2ea85c50c1614941228c17146e310c1478a810b4216045db82711cb12a06540827104fa2ea45468bb70a6e034c0238a31013a144c2178ba69887181c30282ad04da00b46214b4786520de251bc1d500c60a7430582b9187a28dc1128e590b421a34147862f055a1aa440582bd019a2d1a60bc6051b7630f42d085311462144c1f58c169c4704f41bd8b46946f09bc1388df51755224e06480c3077e380c51f472d8c66028400586070c0a1cb44498b011c462bb2449c72d0c660284517800b04a2181c30285d50b9a28dc6dd855511262de4711c2ad04da202c0168e4f188710641948993816e0de2449c5d90b9a224c18e8c431c45224e3028dbb067a0ca471182ad175214dc4c981251125388e3028dbb0c0e0de405b8419005a09b45f9c4ad175128de3038bab171a0ab4134826d101609bc0148b471c26033459180831c191cb6319872d17d6002c050872d04a228bc5c085cd0baa18146dd85550c16182451b85b51c0609347114a37853a2f9c29b8a371ca2162a396c0850c6628bc00582510c1618242ea85cd06f616c42a68bf30e5a033473d4a9f8c0a36ec20a8a9f085a30a25f9c605171a2e646dd85a1171614bc51b4a49819a03245244633945e002c1288e6f0c662fcc2b28e87019a3a0a743cbf31cde021c73d8a2e9d070dec3964e8183b2376e12d8b518d3218bc6ed472d8c1618242ea85cd0b6215343968b509cf709cc7064bf397e618cc737806304a2021c517829d1cf637d47408e83166e029432f86350d223a14529823f176e2d6c29881d504493a1603180a50cbe18d4348865b0c5e191409e8071000a2edc29882249d070dec3194e819bea033473fc37b166d39ee3198e6f00c609440438a2f053a182c1378e7b051e08fc5db8a530b4239f60648e2e9cf709bc7378251010e0284517800b0c16182430285d50b9a0ab44058e0d019a16c42a68b510b4214c45084bf39cde094404380a1145e002c3038bf315da0ab4134880b04de2b840668e0c97e715945f94e798d3639de71482bc97e7182c30485d50b9a16c42a68b0b0e5b16842988a368c67028457a800b0142393c40582ad1cde))) (q (q (ReplayFast.packedGroup 6 0x2bea619c605186530762b28c0485472e941518c1297f712b45764bdb883610525bbc13b00e52d2e2568b00968b0efc5a58b2c881715942054b3f85422fea598c2bf0de1097605780b7016a2cfc12e8bc3035a002c5788e991c8d09760578c2f167e2e841508e97162e0d3459880b7016a017c30280a50cba1d4c33d869b168a2f2c6dd8bcf1d322f7c2b2825d002605d25a2ce97015e30bc5988b3f17420a8402f80a50cbe1d0436c80b70c0a2f6c5a283dd07160e447474b45816e02d4296852f1d3d2cfe74b80af185e2cc405b80b516ee166c2968547167e0a6c5a281a51c2e3a5c0578c2f16620a6c02f80a50cba1d4c33d8b2117522bfc1a680e702f52d1659f829b016e02d45bb80af0b36151c2968c1d1d2e30bc5988b451c2f017c70b4b3f96ee02bc05b80b50b36151c60e8e87167e2d140d684ad15c13a1e5bb80af016e02d42cd8547034a069c7438af896ef307474b80af185e2cc402f800b1d662ddc59f8b1b174a069457c80a501ce19743a9867b069205ea5bbc0af001630bc759861d1d2e02bc6178b3100be2eec052865b0ea21aa45bb82710575307630481b1015e02dc05a8c1d0b2e3aea5f5c13d17d53aee00583869d7319243a08eb78d5a0b0260ec59d1d2e02bc6178b3100be30746f58eb39d360a6c5d24c1d815e3a5c6178b3100be307414b8dea983b02bc0d68c2f00de2bb409e862f183937ae0528deb05812cd659a82a705522e1259acb9d054a304a057c0af034a06b474a4afb814a198e32d87510c8a01d2057cb351d2e02d402f860715ba2ba40418eb315f62bb4136802d1d6e2c341538663016e02bc296853707ca2bfa75bcb351d2e2b7405b80b515d23acc041805f0b3614b47308eb505322bc275acdf904492bee59a8ae91d663a5c56e8083016e02d402f829f15f62c342cd852d0cc7089434a87010cc60294730c0c915e12bee59a8ae9053e3a5c56e86050c0e2bec58085651cc12bee7598e9715ba020c05b805f0c0a36ec20c8aff07160e5c29b8afb00720f7436b86d90ea61d04318865f0032029407280c7017e2abc570819114f93ace05a860703a607641368aec966b2cd41b281231d2e06f40d741c18c0a07044bd4e0b84de09a259acb351d5606f459f4b35816a048c7558b351016382c14c8b3a9c1702dc05a805f0c0e2cec0648eb316a6166c2cb852d0b3a0b0435687410d22089460c8e0a9d6715fc004473d8eaa1cf42e04b359d5606f459a4eab9d563ac609e80c703653a8e02f8ea29d5f0d341b64ead857e1ab2755c6830e821924754c13d1d4f031c752c05f00f13a8e01b80709d4314b42cd4e9f8b362f7a54ac085010e12b454a4a4980de292274ec05f1bd13a6e150829717853a662a3859a9c6f00cc01a8a89031e2ae2718c05f007201ca5fdc2a917752dde5bb823917f529260638a491675382e71b8b368ce7017c33987010d2a088c00980051c1519ce02f864d0ce638c2363c72f0d8d3a5e0d181ab1d2b18241c34e9397860be457846378032029431b86308d431c0435047878c0e2d7c3c38ba09d232cb41a68bba9d1f10645e7467f810619fa368c7410da13a360f082909d1703a45b146dd8d961b7233fc36d02ea1b24380867e9d1319740524da7814a11646d3865a9d0b2e841a68bc28c5f18bc0d94e81860a0e1a712c05f017e389273bc13b1585389604580731c230afc32a4de3810a0962617c60715e91b0e3aa86c297d7017c06381b3025238943414ab38c1a377407581a1011237dc5598aaf027e2b825b9c6f30d9619625a3c6a10e02195a57ac1e7055609b23a3c7490e8d1f6e33180a48def2c6c6fb8af88d332bd46fb8b188d271d5437b43bf8c0a181c5f583bf0fb637dc5a38bc315f2018434c8b3f019a384405a80b716e62e941368693005a2e1420c8299180a021c717859d0b2e30bc6094b73819a021414b8de318262dcc2cb4e119bee2d1c57c8699167e01845e1860d0c0a181c0c48029004603ac0d08e11174a39dc7428e809bc70a5c04280cd1bc53a1657c8e85089e3a1e2568c029d0b182430580bb0b2e035c2dc4e7797862e9414b8085019a02e474282b3170a162c0ec852d04b6164434d859d1ced3a165e18ba51d030a5c04280cd1bc6304a708cdf715f2033403086050c0e39a4136809b01720a541578415182630140438de39c5e30be2d08c108d332d1c6fb8af900c22f0c3028607034606240c6802901d62a645638081018600ec04586530ca21d4c3a8865d0d3230bc1368295014930be54c808117862e9414b825b03b2075c5c28b6504722f825a8cbc30c0a18243038387034606240c6802901d62a645638081018600ec04586530ea61aac15d8295052e09b45d24b479bee2d1c5a8860506ce26025a8c6050c0e26ba5a3c5d90b9a2c3e194831a8fb72fac1df8b1b185e2c3c58b829b0c12182c1c187db162a2cc45a3828f162608fc0ec8a4704b603245a847db877e2c6c3ed82af12cd30be3ed83bf0bb2173411789cf86520c623edc3bf16362fac3048c2f16261f6c1c183870652273a617c6090d262d1c1948382968f2c6c3058b0f051e08e458c4b0f8c0e3a1446647db877e18241c18329067e0cf43ed49cf8c0a069456e82f913011f6e30287db1301259e30e8b2c8fb71f6c1df836716351f6e58b83bf16360a6c5f5860b0c0e23343ed8967139e) (ReplayFast.packedGroup 6 0x2ac2ce8e2f04de09d41388a9916ca014404e841b0812094c0bc4bdb88a6182430585b917b51c5639e87149897390c0578ece97b7020c02f845304ba198c14d80a50cba1d4c33d865b0ea21914713825d08a6198c4d78597055e390a4d7c08300be02e42278b8b18060a94052865b0cbe1d443a086a90d2226bc2968ebc935f2e2c02f8c191c71198e04180af0c12182c5e18bcb089e3b3c71d8ba116fa3b440ec8c0d0b72164212ec4530c0a17542e686090c160f6433185b504ba002c6f885551c8e19245be85370b06283a12ec663189630bc15184530c12182c2da89af04ba020c02f8605014a196c32e87510ea61bb436f8e7504a22e942d18eef08ae2f6c6024e758cc6312c61782a30106017c052865d0ea619ec32d87510c8a395e5d98e27869a389a625c6630106017c59a80a507b217342ea8555166a114c304860b0b6a196c32f87510e8219143488bdf1c8e3a1c0348c4a9c8f168c3244c4b815e017c5ce8e8700ea01e4002813704460bd40994bdf978618745ef466384ba114c304860b1896114c12e866315f318243058ed48cc7097404180af00be198c74d80a50cb6197432f87510ea61d04322867b0d22389c1a68b851dc637bc03c852d05ea04dc2cd80b1024a04cc57c4a158106017c74d80a50cba1d4c33d865b0ea2191412680af0c0a181c74287cd02f6038400180e700e6391c5784663942a198c76882991709198e50a825d0106017c0528e43183a0abc75086629c87020c02f80a50cb61d443548b791cea3b8a50acbc3174230741578ef08dab30142b28a1484bb097461786d500160a8c041805f014a196c32e87510ea6191433d8c230692389e041805f1dd526be30286071d0a2f7c4d785831361308e5d28bb38c3a2eea36ac44d04ba30bc05c80af0c0e2ecc1bc830f17f61b5414b8c128dab1b545a54c13895a2bc25f9cbf315d92ece22680b90106017c779844d04ba30bc05c84530106017c304860b174a2e8414d80a50cc614b45abc5b90b2519263028a150b12284212ec25d001209743c38649049a1e1c5ab8b850c3a2e725abc08300be029432e87530cf6196c3a8864502e63b8c03a853700060944748817a8f0f2cd46098df08c93182c05c860708a609743c3826904da0784149802d07b2020c02f80a50cb61d4432286ed0c9211443028417083610bc22b85a318451e1e1ec85cd0baa1554304860b0b6a395c5dd464996fa1e1c5ef81d51d990976324824d04ba1b66710829f16f9097632480af0172181c12e837905ea1134041805f014a197c3a086910daa3b1c5c646d58106017c052865f0e821b6432d87510dda39342968edc8c93181c05c825d089a020c02f8bb304da09a401481d303c209bc7218ebf05322e345ab803700ea191432487510e821b543568e4d058614b47134ebf817202cc04180af00be2f3c3c38391006e01d432287510c5a006425680e515e22f5c55f814f025d390e05c8607176609a4137805f014a197c3a086911bca02bc05c860706f20bd47218b7c9767017c5d08b79053202947718ebf0cb5097622680b90106017c3038ef5176609b40f08ef1170a2f0c5b2829904b93bc6041805f1da23bc277ac44d0172020c02f8ef39d363bc6052865b0cc61d4429686ed1dbb164c2ce84589767020c057805f17422e9414d80a50cba1d4c256867b15da3b745d94c298892113c6144be7889e2f9a777c39108153bb6302860713553bae0bd800300e9198e32f87410db219743a9867b1c9a3b043318c049dd30a7c6f74ee78ea61b7a772c083054a3b8e02f80a50cb61d443228075000a3ad2770c34d02f13b7e00a81769dbb02cc2ec85cd1dba04d4097815b06313b7604180e102ed198e0418015072205ec1a686629db718243058c4b856a312a719c5d50b9a0a547194ed9861e0de276bc60508312aae55580ba9caf2e845bc85371cad3b561598c4a9c770acc74c4c0d80be303215cc2b91c75386e70d826a9d9b017c7664ed385f219ca768c29b054a2df2767c6090c160abc2cb8c370b7138e602f860717162ea41578e388cc70f645d58a9f0cc53b3629b8eb49d9309d4764446988d202ea764cbdb1d91304e14e82a716f909461288c129d97026c2214c2380be39646114ec98066023a763c05f1bdd009e22686050832009c236c46d0b2d3b160648e169d8716442ce82731c5d393602f8e4c9d83017c1ee4ebf8ea214b43548ebd98a2164a75dc0c9017e2a4274fc27304b13a5e052865b0ea239863768456986f181c1368025186d11b6302846d082930de305860704d209b405d81e1186d391e09b812e98a316741604c4b8b72165a236c46d017530de06b8292983b181c157826d005a18142268418981b14b475a466380be181c5d58c37185e0abc0658662953f11242ea85cd185e0abc7194a49855e09b2331c26d171a07841528b6b04bb029401b8662815f3a5c12e80c9162e391c12e80bf019602dc7308a9f1492069c3028607181a26bc057861d183902be3038605181a02d405b80af04ba03240658e611d1e29246258c5109c626aa606ce471492069c1a68c0d1492069c12e80cb1cc2391c1a68c0907da300a723c0af04ba032c7308c2f1752391c5d74e8f9d322f2a743c4ad1619398652481a504ba12b47304a4994920972723c3ed1765199633280a485472cfc1514afb80be)) (q (ReplayFast.packedGroup 6 0xac7688bf30ce60f940ec808518192b3605786090c16165c05d8be70b7119ce57f867315992f9e3068be697e72aec3398aec94ff3b440098b231626004c0578ecf162a07640438b170192017c6068ec2942b05e4057860d0c0a181c53f8189004603ac50a8af9056602ec5f3c0dd01ae068250ac17914fe37dc5c886050c0e02bc0c480eb1da2285415786df17972e345808acf0ce70be409d86729723031c0648e3f1d751b7e1c880871da237dc02f80a50cb6197432f87510ea61d0432286310d221b7c5c88b99895a2ba25c8c6050c0e02bc0c480eb01c237dc02f81d9003200d455782f91bdd1b7e3028607015e06240758df715762bb436f8b7894ff05e40098b1716460a6c0438a7f0566166c2968ec494ff004c58b8013162628541578b1503b2021c14d80c900be029475a865b0a5a1d442c886a918a128561ec8e4e82f302bc02f86050c0e02e4224844f142a05e46fb8189005203ac1368bbf14fe309457f8acd010e2e4253fc607017218140578179031200a41368bbf01d637dc2248a7f0a5a2e625dfce9b1d662e825cccbbf175e2f4c0428ec494ff18243058b568dbf04ec05041798026112450a844f015a02e402f8b1716462c94590829b010e1b7c0bc841b083a107c2968b1d14fe014c04e826f17312cde02f8b0d17762e7417c8dff179519c63028607015e062407580e11bee004c1df805f010e15945bc8abb15da04ec17c81290ce21cbc33080a5018e02fc59b818d15192aae3028607015e062407580e11bee017c5dd8bcb010a19c43978661014a031c05f8aaa968b004c5a24bdf95da2fac59b4bcb80be2c3456d872d17392efe06580b900be05e44b08b01159e2ea60428b91806a2dde09d8de896a71594576472d85f21cb259dcdf707b2181c05c8605015e0624014826d167e00ac065845300be114420b841b17f60214052865b0ea21bb422a4aab9c022d4a54cc2a516f128be01a8b76939f1b8432247cd802602bc302860716361f345d24961802602bc302860716462eac3e6ce4503111b7e043805f02f20294296865b0b261d442ce8e6082f3017c043863b1c99004e0578013017a031c06480cb02f22cec5e98009056a11241bd8aaa82f3004c0648bdf145e112400980c9015e02f43038605019605e45e1834d0f9a02ec1598b7d0c121b7c4b08383139e3a4a36fc0af145e112400980cb019205e45e1834d0c0e181405e87cd01760acc36f4a2f8026285606580c917a5273e19e81328dbf17642e689ce8dab09d4462440b865e0c620bccbd317420abc61b40138816004c00440279b761552009c40b056a004c057860706f205e401382970daa1b7c22485970b3a020c02f8dea8dbf2e441878af9160a12b461446d582f2009c14b80af0816181c15a837905ea020c02f8df91bdd009e057840b0c0e0ad41bc817900261b542248a15004e3a641878bf2804f05e4057801308160ad436a8449142a166c2968027175617542e68b790aa2388472f46d5815e181c1bc82f500be2ebc6178df504da2e4413781d305323872205c1790106017c30286d5185e3acc052865d0ea619ec36f8a2f177e2a645d48251180636ec6028edf08152a665df8a2f0026020c02f81790daa30bc75980a50cba1d4c36f865b0ea219443028bcb181209447778c051c0611147648a9897972efc041805f02f21b546178eb317952efe51786d5185e308a517c0130106017c0bc86d5185e3acc052865d0ea619ec1598a2f17523024224859b1c7614b470b8c029753020c7704a2f856630bc5d784490b3638ec2968e1717511b5636a8a2e935f09ac1378e2e8dab020c02f86d5135e3a6c052865b0ea219145df8be718060f9c72c8bfe97cf020c02f8bcb814a19743a9867b1dc12efe009808300be26bc74d80a50cb61d4435486d5185205e45c881d9181a39ca4d7c0130daa30a405789af1d9e2e924d7c0130daa30a40bc829b18951b5636a89af1d3605e4041805f014a19743a9867b177e3b845c24bbf8cbe1d04348865b0ea21aa4224805f1cf526be74d80130106017c5c881d91d6a14cc62346d587b205e436a8449153e38cc72146d582f2004c3038b91175e302415282af135e09a20bcc1790daa002250ac2ad186d1b560bc801317a6020c057805f0c0e112415a8c3706f2166c5d082f50a5a1b547478b7d053e397236ac0af056a11242cd860706f217542e683d90aa20c145df417997be05e461786d482f3004c5e984491786020c057805f1da2029432e87530cf63b3c74281788dab28545d04409869a0be44b0425d8c0a38d2009c0130012114c304860b002616d412e84090daa2f2a5edc5a305812f2e0098a2f966a020c02f80a50cb61d4432280750106017c052865d0ea619ec00181768dab30bc1518a2f0c0a09446018ba50b4636ec36a4a2f8106017c052865d0ea619ec32d87510c8a30bc0098e56935f09bc041866380be3792204cbdf0027097422980af0c0e004c15a837908122be41828be68813102476d80af0c0e0ad41bc82f50106017c2278b8b05322a040528a2f175110265e5844f1db5004e12e84530106017c3318409185e2be4759844f18062ea4052834d0cba1d4c33d869b02f6004c74f440984ba114c33189af010602bc02f860517b6300c5c28dbb1d9e0a646028ba5014a076432e8c0d0ea6166c2c8867b0dbe) (ReplayFast.packedGroup 6 0x182c05082af0c0e09a413681e105263a5406a80250176113c22485d50b9a182430585b9015d028605080b7016a165c2cd85d90baa1734304860b1d2a069419081c1014a05e20e0c1a516f22bb40bac2f9038102965f785b8814302845d5834d1d2a02941a68b8d1da205d43a986c5001629a4033860907063abc0b282f505f204cc5804175810619ec0c88175159d02965d58bcf0c0a182c30382910daa2a82050c5d50b9a182c15184491d2a0374052865f08da0284023865d1d05028606e8ed10106002c528817903b23a0c05081530ea61b14034834d0106002c2e285d50c163abc17a812d00520074070817b0cfa1cbc34f825904de09c404e8a4d08660ccc291821a88db0d34302860b0c0e0a4433086d508d9198600586050c0e1b5451f465f8016295c1fc8bd6814b03742248ed1001617542e6860b14a62e845bc80631d060294023865d847e0fbc1478551013a119c2c840a58016294c0418a8d0186029432d865d0ea21d4c328867b0186020c0bb823f000618cc04543bf8cc20292151c2a3077e3a543318b78877f0a8c74a8063077e197c331c34d077e011c06c860d0c12182c741823f051e027421c83f709ce3bb232fc04701b23b44041860b17422ebc06880a51d06196c11f8751051e1bb404e8bb7083610262d28456877f1834302860b0c0e0a4421f83bf069a11b420486d517a511b630582910c0a181c54888c50c6608fc74144098c0a181c20f899a877f182c14886050bb217343038ba1151a2ebc20f88d3133618cc1b3823f063225b2151ced10106002c5288a6d14a6295c03180d1069a0764052865d0ea619ec34d825904ea28fc1518191148205d6072817485470d3415142b9897a13c2151c6090c1a13b4776425d888e02ea0bcc5d90b9a0c8400586050c0e2944522840914bd02be2a88592814319ec0058ee114bd004e00982a1053e2e12009ca991749002e05080af02f20a8c00983bf0015004e0bc80af0c0a181c00981890056106405c844d0f0e0972009c1790142004c5898b1705320ae40044179854602840bc8c2f08da305c0098b15052e2c5a236c0a102f202bc30382b100be18142368189174e038432f80a5010a021c4b0465f814202bc30382b106f20c1417a805f0cbe1d0433786631cee04a2331c0a1015e181c1588379060a004c34c446d814205e4057860705620de41828013163105e60bc82a3972203240098b1682f3028405786050c0e05e414a837905ea0a8c6fb8189101600a4070826d0db22f7a151c01316260a6458b4179814205e4706825d8c0a181c057818901c200a46fb80a100be0de4405826d05ea2acc5ef8085014a196c32f87510e821a0433781b302522b820bcc013162e2c4c0098b23010e0284057805f0c0e0294540865f168a2c543a082b50d22399c1bc40a1802602bc02f86050c0e05e458d8bc31bee06245c88029005602846028dbb0832105c60180b9089a111420d87cd04da0a8c12880850cc60292050c01302f21bdc58d86050c0e02bc0c480eb158e04ec5c88e23010e02845c28c2f177e3a72050c1791786004c37b8b1b0c0a181c057818901d62b1c09d8b91014219143a8865b0532021c02f80a482f302bc0bc825d185e2efc1df840508da1874619446d8c0a02bc02f860708da19c40c48b91005603ac20c8417088a106c60986730cc60294346c085152a2bb2331c65b0ea21bb433185a308ad19ce02f8bbb161a2ea456d4671802612b456e446d9bee004c4b343bf80d61134159846d15f10976768860502f236ec2028013015e181c1df825d16422e2c0648df7031203ac33943bf82f23b4415c8605015e181c1df8df7031200ac20c8b3b088a198e2568b04877f3b4415c84050026017c5968b17162639940648ee31842003c11242b98c0a36ec00980af00be113460e8ed700560e5c6ee8b1d162e2c845898b150072032403a86450ea21a3460c8533165505e60bc82b9185e2d143028607015e06240758b911bee2cfc02f83bf16022b3c5d48baa877f05e415c8c2f168a181430380af031203ac5c88df7167e017c04380a500260efc61786df00be196c3a886450cc615945178aba8cc7196c3a8864500be28bc56d42b982f20ae459a89af0c0a181c057818901d62e446fb8bcb02f22cd415c89af0ce239a404386050c0e02bc0c480eb01c22e446fb805f014a197c3a0866f0e5a021c331472d80be2bc455f872d16f919c63028607015e062407580e11bee19c459b49af80262cb45a28b1716462c8458980870192004c1df805f0c0e029432d865f0ea21d0432286a90d22285456e82f91cba088c2c081d3135d28560648607142a00a470d4a1580da004c02f8a151d4601c4588803100720784017839516392856057806d00be04dc09682f51bb2088a15cc179057230bc5a28df700260efc5a584ad0dbf2d4c58642b982f22cd450a8df7173205e459a8a151bee1b7c5c882b9182639a4331c26f0cc51b7e0438b4a857328545c883d900be1b7c5d98aab010a0ae250ac013165a2c8c5898537010e004c7628b1682f3004c05786050c0e05e450a8a7f00d62be41598e3b1642062405d80eb17cd29fe0bc8a7f1bee02bc5c886050c0e062401180eb159a0abc768805f15fe2de471b8ae9157202145bb4aff82f2285453f8df7015e2e4430286070312008c0758acd055e)))) (q (q (q (ReplayFast.packedGroup 6 0x132c4044acd82c6066a563c1e104cd2afe4158abb810e02145544ab98e8e1c92559c4d10c352abe0d8838488eb11d405d4aab810e02142b8882510562aa627b856e954b18ac30d4a9b855a0d547364a9980c61b6c7248dfd1c96003c0524a9581aa02ea38ac7150a712a461c88a8987ba273c03a4a8580722a0606480748c6b1f6c31a836c94ff135c0d04a7d998e14dc6614a758af61102277c4bd09d313bc30984e894e70be4094474184e2075c3a04a6d8a1a17821d0c4db0c350e7e1d0839f0bc129a670380a494cb381c1114a5f8066108c0398a5b9c220232151c0690545295e05f803300e5294e1b980ba94a303a409a4663835a01a43314a4d814a005c1ee4a47807201c2522c423011929063228074947f0a2c30d4a378b4a3ae403a4a319d723a92517c2990a6216846db80a4942b0ad42cc49af8c220e224cdc0290435260e08781ff005d25fe2d282c092db0e541f249678a5a0f924b0c34302f5234e1be861a9017079410d47cd80ea381c3454787806e01d23acc5330eab0e341ee4753888e0f923a8c46f0b711d2623385b88e830a5c73c825a8e7f0f142bb8dc90a451cee06b8bc68e7304f4038471384ea0a5c042870d000a1c4a397c08504e2075c389472d9c1201ca1ccc39b07321782393c051051610dc04e467d80e6382433e469d81920a5c01b827103ae096c38b869c8e430dfc30d471f818600f413e870c8e3b1c5c356431f827a19f218bc3170ba60c7a38dce3d07b91c5e15f807480f3017c03c40a180c60282389c2971bb51c360408e2c8e17018c75a470580c639720e0c04903811c0e0438ec48e03019461046fd8196115237bc29b05811bce0408e248dd7181c6e0458b853e162a324c5e31b5901d602f807480ef017c03b407380be01ca111c0630445023e040808e84b7021412d4177810605da0bdc08302f50f7603283dc81170204045422780c6089a203c087080d0236040808c81230204048415382a6192235fc7490d7d1ba63a4870a8dcf1d5437346cd8e821c6a335c7410cd518b63a8862c8d731b3435c46a78d9a1a9a36fc7030df91b6638186ea8dab1ce439346d38e721c5a367c7390dd11b2e39c870c8c631d6431846c98eb21c82362c7590e251a7e365871e8d371b2c37946998d961b4a34ac7010e391a1639786848a031d4c28040198ea60062348c7530d9d1a263a986888b831cfc2e046318e761702280c7050a01006631880188c5b18b400c4071818e017c038468b80c63ba233ec0e70253018409445fd8bd617f2301c5e30c0514962f2852485e317a4178467b80d6366211bc06b046d0d6630383588947179c25144c58c0a1312263c605098d132630284c889871814261412d80d204b2099c069026504d60348134826301a4098412f80d204ba291c5e50a4514ae2f2852a8a4f179429345298bca14a2253c5e7094d12862f384a0894b179c25242ef8bd20bba179c5e905e50bb62f482ec8bff178c2ff435b8c0e0d6a1abc60706ad05360a68e8a8cf317a46d9467380d63642005c00b14c919c60058a448cdf002c5394663856a30f2330c069034a054c09640718c5e01c232fc1a500d20524707415180d206940a8812c8cbb15ec14746578536033415d46539c521a6a03cc0c900f10f9603683e48c6b1c0436446338c260e0a2e2c467087108963a88678814337bc1298db480273a0c0508df70016004c5348c05179e2c0411e823f1da201845c68b6b05f2075411186950e02195c74a818d154205d604080c304fa00f404540139bee17642e6860b010e18d411e823f064205d474a818d0526062c7348013044a194c3198b51010e37942ea85c50c16149406880c315122a945548a8505f20fd445d85131535194e30582930bb21734190860516fa2a445af8ba11d2609e445b422582ea2ba45788b0b15ca29f4557863303aa030c01d808b0caa194c3a087530d161a4435581fb044a155c15e46358016182452f8387010e062c0c68df70016295c5228635147e290414d80610076197404586530ea63a2232ec00b04de09d47348a528cb700ac1eb446d8016296a0e0c60d0b8a175c1fa812107f212820bac06100c62ba2050c00b014205d4523823d163105d6050800b038202843048175047a0e0a0bac46d069a0284617800b02ea08e452d41758016295c302860b0c0e293414781748c9301ac0d28309025911b60508c2f0016294c11e8ba28547069405d4251805a0f5a0e0ca5f047a2f82050c0a11646021c0e0800b148e0fe459441c196362c4c7688b25162e018c51b865b0ea21aa406882c10b4a2caa050c0a104a22e140418be10016297c2e285d50c1608fc15183f517fe14a40e08b65178618143058ba5051e09c4471851318210a8e5e1800b14be08fc5b281d50532018c304860b1812034475a852d05460abc5ab42a3978603445b28ba504e238bc2d28c1084a309445e185d50b9a182430585b10a9a30442d0864884b30abc2cd41c187de2a7a0bcc5a508b1028630483831d2a028430e800b0b8a18142ea85cd0c12182c53a8b9d02ca08fc19485b10a9a149462a81c105f22c340d28178838325fc4c1855712f905e60058a7500ce04ca0bac271118902be2898a30814b018c11240a1815e182c05082af1d2a17642ea85cd0c1202dc0d2859b0b2e0c8405281a5001629440ba8a44815f) (ReplayFast.packedGroup 6 0x1a9630c8087010215cc2b887b30f321eac55d87290db2109c75787a68d4712c440b42838c22020c0438081010a1a8c3da85750ae615c43be87b30f321eac55d872b0e521a9c36c828306c21094213879708a6144c2db8d651a2611340c284148d47021c04287b316361a8c3d987230e66160c2d446a38f66184404080851d661eac2bc85770efa1e64351828303e61a94259855b0f720cfc32487a68d4b15dc3cc808701020214281852707522c4421346a3810e020404286a30d4a1b2436c8adc9d67155c2ae84b31bd61ee2757c3a9075a1e742588eaf094137ae2f58dea9d5f12043d048178902205a750cab90bf13a7e2f7831d1d3717742a84e99827e00d40384e95859e0d62528c13314a205c2749c2710cad3a462268e8f855e1652380ca890e0135ee6bd8d850aca354a745c3ad17dd3a1e23d84ae9d0b134c25146f380661bca741c1d5054a088a73dc481098939e6285802e938b0d7c4e24e7786ba0de26e3c1e71b8d39d60f6826c96c703c45b14bbb806a2eea2c9c1df046d16462c880b90b2539ce14d80d10b4a369a736c4f51c09388e29b8e229bc7188c30d4c099bc61a846044cad8102021c6564e69865e1f0226fc4e109be186a733c08503b20062732c5db094919c60348067095a19c2730cbdf0b4d023e13e808e9cab075411141dd853e39520edc1dd03b618c272fc5f50c621d0a72ec5030a4939661528ed28aa718a4701454f8aa6173c2a74e57806637a2702ce050bf5393e2bd8eca9c8f07547154e45899a186a544c017000a2a22196c5ed065a3142721c5790c35125e08284969c7f01b403384009c7b3ab415e4e3b867e38e60358067049138de2688185033538d6036806b1c67140c2a84e2d820a2afa715c2990e151c0638080a49c5309b416a83589c4f06a40ac812e9c4b0754711c2a701492c1658281208e2f115438b86f09c430ac476c4b47852e2d1a70ec37b06ad0e961d285e0829305240974e1b80ae0f5c24f84008b6716cc30885b69b5717a46d54e11889a0e942094e0f86520e12702c7450e121452701c6070c3538062ae85f68ea70ffc3a984029bff12dc36045bd8b7a0b9a6fac4f70a2937c626b84ec864f0c9c6ea4def834e2efa6f5c33f18a1376e30c8dd9833a066c027809c9b93140c2914dc58b062df627b8b7d0ad137062c084fb0ad136de2bd809b052136d61de83cd005d196e00e865a8e6b1ba439a4db38bd631426d6c6b505cd3666104828c9b2308241794a6994d201d262acd53197e09d46af4c518c4a17fa625c1d10711311e6ca861e986f1704619c6df092130a636f85c0984b137421f4c2389621282610c3671b2d306627b8516982f17741784c1389021322608c619033930360198a908e9f0bf4320c5f90c821d3a094ce09025107b60f681ef0bc1302604282970fb5301603181d50c59300e1528e4a97ff069c05d4bfb997e00ec6724bf39b3617da5f7c4f70a352f9e20f841d19052f862d48bdf8c7a1d2a5ebc7450d26124a5e9c0dd01aa32225e7c5650e812f2e019841f01192d1e13a8b46978f01540904b4781162d1c6f14bc38a8e08da5dfc2ad01752eee0648072976f038c0738c72886b10d404e857508ed2ece21a8b6a975f00643234bab80b200ba5d4c509174b17bc2f04653852e0aec3298de297470a5c0eb827104b52e8629783dc973b38ac15e4b99835203c409a4b9186aa09925c6c56b06ca09341ab4b8b86de0b541ab4b6589ba026c0d04b5f897a13aa5a5c91706c6231a557c365155d2cae27a8516957f11ec249482f89ea3812416c6250711180e19f8602905708241764335822a0cd4177482589a62a9240bc4d3094120262c1861e8ff312843f5c5db0a4512ce4048abf105e178c30284d109662c723c7c4810d8112ce259882d0c221e3c4128b2b0daa20ac3af8583157e20bc19f83830fb30d9430f478f896620b42688087010a1e3c2bd882b0fd62c6c39486d9157e20bc0438081084e205c1d483ad0ff212ec3d8c48109411e3e55f882f0f1e0d8c1b087b10fb20cdc0c282cf15571bac33c44b3896613443028aaa896713443028abf105e178c259882d0c42186c2ba8b5e896713443028abf105e178c2598b1d8c4a186a259c817163a2afc4178087010212cc3fc8b650fd62d2c213878f075a15e441244b389662b3a58ec087010a1b943648b1c95572afc41785e3010e02043108aab0c352e160e684ea96fb14545bcc6e90e492dde2b885b896d7035c04e4b658af62d7e5a5878e959f133424084a2957f2bfc56788250e462afa5abc6930e1214542dd849096a711ec349849096a312042524acf8bf21d143918acf1657021c042857116552b3e40b8acf0bca2a94302880896970d8c1b087b10fb20b3c0c282ef03360dec1ac4b458c5216c2588cb1116352cfe10882f2967718ac2734b378c4e186a59ac62708de13c2595cb1d10592c961e78528955715c455585730aea209439487eb0f1e1b645924b298bd2186a592c42706c60eb43d8811d0ff12c764158b1b8b0615b258cc1cd07092c5e2688b0c96231b243724b0d830a1312585c3c91b892c1626d84a0960318a41c44aff8e8a17e257cc6290c352bc610482f095db046c2524ae98a0e141401741cb810e02142b641bf839606fc05d4ae5823a0bc2570c21105d92b76212859f0ad92b6e25884e6959f)) (q (ReplayFast.packedGroup 6 0x1b143a141c389ea39420c3c4cf030e10340c28777098a176c2ef86eb06b214a4156842f07a6099c0ce81c3004a37ba481c5ef06391886481836312b9070e04a819d0386067a198c6210bda0cc42ff48dd91ba0d8c499477789a21dda1d2c3a307491e3627d85890ad11e262bf8b4484d31e243c68269030a06740cf81c502413b0e1b188da9d7f13440c28e030b92131275ec44d01753aee16a836f06b13ae62f786a28f1300a401587889d6b15642fa4eb388263abe222844d0b6939b66da8522830f12240c384c49ccf111420947e9875a1fa272fc3ad1b85393e1ce844b08252be630384d115f1389e106828e9c43136421584450942120c24084189c0304440174dff824a1d3a6fdc419088a110a1e8c4d907a22bb26f1c329062d36a6014802b04da02e420c4da1838a2d926cfc35f137132b605a80b71959359631581cd08ca37c26aac02b00420482503c589140d349e16282e69307026c4c14d1383e60a4a663c5e31bc5070e0e18120998b05f40ce4cc381ba0672660c4670df132d627d8e5e995f1b7c38741ef83de07842924cad84da00b420c4ca59d423702650c55b0be9327e1e28dc8993b16142ad8d968b7f16fc2494c9b8aba16a262dc44d0b2d30be3918c238e66169a60ec9f90b0a27ca601c5830b1228925edc5830b1227d25e1c0d11d2d2946528816e96f304144354b1d8bc62c7257cc18515f12d1e0f08528967f0f142944b2d8b06365a591c3c708852c8658d8583162b1b543af861e95f313142e48af8842f085c2944b1388ce0f141fe4b11958a187456c4b0d8b0a187a56ec1a3017529f6106852a94bf2de428b4a458e8a17d24c1c20d0525205e15785b290272ae458d47fd87da153a3fdc365070d1fc615785968e2f032c38b47ed841e260a386c0c30e191fa62ac8e6c8fc7030c5a347b381a22f6a389c0631805023e0618712807b00f4047479d80c6399a21ac0d708691e660628a448f2f00ec04547518c4e1d423a4c5730e911e560628a5e8f17033c22c4783819a1bda3c0c4d318451ca6268878a8d93133436446f989ba393a0a4c1a502911b660d68e208d4b03c471346718aae2caa324c2b3178515561998b3e884b188c3244341810618140438b231b762c840428b15185e2c4c60e8b2d0baa17342aa400b80ce01b4338800a864f045419342838556367a134c7630f1a0272051c0510435027e35282830df21e0c212809f0d9e02040428087195e0d042bc82871052329455d87290db2109c2898cc4813f1e0c0418081010e109464f8085195e15d46e38cad013e02e413483551982028c30e8cc68147021c040858d089e331425985331985027e3c18425010202140438caf0aea371c6568283013e003c3c080a30b5a331c6628cb506c628ba3c0c081010a021c65785750106327c30880ab04d20d542dbc1c9070d028e04080870146330c03686110f0216da051c081010a021c65785751b8e0f6465680870102028c62d80670f0229f42a784b28f0315d40418081010e327c0428caf0c22368415783550176068c1c340a3813e028c04380810e0214cc662442585061a9421286cf0f021e4e222844d0b651e063c1861905060d0420d86a5084a1e4c3c084148f27020c0408dc70f2602e4226844b04ce09a401681ef082e06142628c9b194232742e885548f271054209802d07462c34135478d803e00843c4c2670172104a3c2c5370e011e0e14186a50f061be43c2861906c61d1c3c4878b830a131a3c2c3410c321854308860b010e020404285790aea28fc14488291a4e2aec39486d9084e144c6aa478385061a941a0841b0f0602b420a80930ec61e023c1c3410836109404e801f0042105c20980b904ce1e063a3877d8c321dde0c284c50bbe0d72212c6f90682021c04085790aea20a455d87290db2109c21283ad08a61ff43b5881e8df30d8c37c476b8c32184456d4763815602b4133802d0825155629b855509651be641885750f211a9614186a50df2206a3a3c35f06c61e0237cc2830c3218445c286a509621fec25d84bd10661ddc31fc63f1c591a9e3c88579104d1a961a086190c22021c04083630ec615e439587250e521d1c36c8427084a0ea422986f9075a1a9c3fb86a50942120440146a58d4a380441147638c3218440438081010a2c6c39486d9084a1e2c2298dfa8df3204c372c1cd1be11b260c28e7a8d4f18643088dfa8d4b12ec40983ad096e1fda1a0c3410af215dc353434186821fa42bd83630f190d061a086a50d9215cc367c3630f251b2635286a786c61e0a352c5750af61fba1a0c363068215ec3f68abb0e4a1d1c37c86a51c021fc2352c603096e12fc3f18e2d0ed50d0630887830f222aec39287470df20d0470087948d470b5418c43418d461e147168763097e0d046d446a39bfe12043c442838d4a1ed414187970f561a8c3cc857b0efa1ecc55d84f70e4a3acc56e46a38d461e5c3d580870102109437286c90d4d1a8e3cb87ab0f42021c0408b110f321e9c40b86cf084e0ea41d686a30f392c4614186a50f6a16942bd877d0f662aec27b872515bb09ec3748516902f1d2c14186a50f6a169422986190c22205a3cbc6a50f6a0a0c30c8611010e02042bb87b30f321e5c39287290e8e1b6421287a708a6169440bc4e7097617d43dc47978d4a1ed4395c087010a2c6a353cabb0f65) (ReplayFast.packedGroup 6 0x134427b87491d9e3d342fb855d0676262a171c50b05c51d263a486c9126e3cf43a4c749128e3ce4500474995f21d244974dd7830a0d623a4cf27114e17e43a28693127625243148749124e0eb42488f37126d2be67938af9066636e417781f30dd632bc0c5855d1602280a57cc18509a20d741268f4e94bf3d0449a493b8b06297a492c29b0f3f03446f2478986ca0a0430a860f0f3e2cb46cb87891e051e7e1b983710f3e15642ae893b127e2d142c68dd70b710a0645282810bee2cb43a28f0316ae3bbc1d689248503157449f8eef124a0eb42fc87450e861c243738d951d16187c140857f15f210a246bc3291ea122de46b88b708f63b3a7a8c62907053d3e2fc8f4d8e8a1c8c5548405098d3d2e2c48ea09e5b3cb44754f3d823a3cf27a4c1ff041e00ba7a3c5ef046614241f085508927061437582f101fa17e43a286931e6e124a19dcdc71dde0cec1214f4583e636e27a1c2b50562153a79dc629070d3c9e36288f11e763c9a7a0c33d16013cee3628f3b14093cfe07e8f3d86660bba777c6291ddd3cee1678f39830a1bac6dc4f3788f22c5a79acb7308a93cce068865294bf157452f4f2d86c6250252fca5f0e661c243918c1904ee3a82604c29718113ca64788f2786c6252a78bc363125d366e23985b2995f17d46cd8c18988f1c243498c191e4e124a614ccaf1d151c3e3878e8a95570d8c4a14731988e1cc23abcc2909291b163628f2d1d9a24da394c0291e2d1b1626881850bc6061c3128aab1c061b1458b857d0bbe1d5c1ac8eeb06e60dc40128f2901751b16362872891c7238c49c499b80aa266a798ce6318313c0e781893e9e5f07141c44f2d8c4a0b3c19b8aab05de3cae0c5838884d30d741ac8eeb004a09a41b981850eae2efc794c40d0e513c9e07e81f305e13bd677a895a94bf13dc2d4827304f6297c7504b15962a3a8627b856a84d313440c28269098d11a62078f14883311341d2841888b7116c2344c1389b606146094e95873e0f92619c3ad18651f8e0ec87e2986f007c0148ea095570b3c19b8aaa967f066c570c19d11cb013c090476396d6027406983fc891700b4245426388f630da0c3c26311ca061a131c263030e0b3c0c286eb1d2a0d7433c85e50675098e0c38185059e1bac1318206867713440c2837d06f6380c6ed87630e51081e2bb8b3e830f081c2f98186840f081c49b833b1409061e0c382cf1bbd0cee167833b15c13be62c18be09da3046410c82f09d43048478c420785c2081a5efc33f16012e9611c8550959b0f34293484182ce2b32103c20706c6210447048e5840e21060c284d11df2131a369c24d0ad5061e0c389368d473bfc5ef8ca08c871d2c36985388b6f190c30f4187830e3b42171c22d0aa1061e103818706c6235c47382e3116e0b142fc87431b2a1d1423d86930e7a124c24884f309f603f408283a911ca21046e48ee1038a149c30c88e90342160c3ec85b685c7081c1b188d711ce181c16a8b8b049a371c17184790b762e9447285891d4215aa171c5f906c60dbc3a287430d26124c08282e3108218c419584fb0d4617bc4724f258a06149a790c5711cb93c7e2b8852a9e33066c790819e9e17160c2d34f01809a09125d2c5e50a062e926fdc2130a551d4e16282fa84c717742838eea830f081c1318577030e1ca2131c3c504c5122e014848b1e15098e26e8577040e327c7928dfb0132098c7808b8b098217c478c80670ea53c062bb8f2509ba37ec78f8c9f038a3c042f88f191e16019c034833d02d6063c29185dd1dd53c9628285229e3313742bb8dfb1e3e02647858f18968f04bc18b4263968e02c41318f189e3f176c2ef848b0a523bf60c086ea840f0f241034e1d89f616042b542078d92081a3f5c5510a9608c42cb42079dfa081c08e8936840f1fac26d84a50bbe120c2428f1f05e20bbc6d282070432029c058809d04ce38740d04f239dd6066c0cf801f1e43072404e4f1f9dfa24da78ec1a703351fae26d85770fd6148c29585dd0a0a1bac0c78dfa8fd715dc26d87ea9e030cac7804f1b9e2a0d6278ccf15005e3c5e0c08eea9e2b0b6c16e802e9bf737ec2204f138426149a788c3a7005d3c3e2b885229e1b0e5c2094f0b8bca181c16d85070bc1398673085f6971b13ec2c48b8d0c3d3c2625b86029e0f136c08b84b9094d16de30880510b6e0272782c5ef0466140c2a64f0386c623a23f5c7eb09493c0675d836f031a0e025f0cbe10bed3bfe2c2855b0b4d327e2bb8c9e9b4717942bb8da29dfb1b247664efb8476153a77cc4d10eee09a42bb81869def0e5c20b4ef586c62402779c36311cd3bc62bf85b09ddf15cc6d14eed8bde142c2f04eeb86ba36f41ac46c58d921b123b5c46f0ed53ba628382010a493b862b88dc89dbf0ea45f74edd8972128a76dc4cd0902016476cc05509493b562c48b150f192d1e5a382669d8b0d8c45a4bf397e637d2619cdf50e1f30cc387479386c62112362c6c51d8a15cc3c984149da704142494b478a0e2d1a477c36311dd368e3038da29d8b1b1476245c1858a1702768c36311d53b3e162873d15fd3b361b188e09d970eb45ab48e386c6238a75cc2331d713b167628ec98c521d22763c5c30b8e152a762c6291d5f3abc20a4af988a616ca362caf90aea15cc3624e518d2a1b6a3bec47b0c6112fe25f86028d8b1864134877c87a7))) (q (q (ReplayFast.packedGroup 6 0x31c0a080fd094a0fcc68545198ec201a402e8a41175e00d401c82e70a321e94408821119e102c63b0806d00ce017422980b114822ebc01c851910220f241fe4a41806e301452040b380d2019c63040b18196033c0a240259c76208405980b100da01ac01285970a9d326603487c10652340a62fc06d00d2341a0dbcf91067a3e44199806700d23c3c7c88c990f4a317c67480c70ec2017419487c1199a0a940db8c3f0d0133361628e3b0e9e208264cc06900ce317c3b8876106f60ccc1948d050f4a1f0467e82f7054a032464c8ccd006a01d415f8712993306c407e81910282326433a871f1b593e460348d009e1f01a40358cf31e1e0ccc3d24f0f9c76208473e83290f812ebe5d780749cfb0b1432082fe97af2f5c2fa4e359d4207cc126828e99ff15d45a24c6d9e1e0ea41e48dc30fe911ae5a98744804b16743b080b100da01ac034806700ba00942a7857f103217dc6cb874506ca1c8c7c787c118420dac3e9846b0ba60d5c1338c6d04de39f467f446b80d601b42a7857f0aa238d42ee846b10213e3e036806b00d217bc7b985dd06413dc62bc8e650a5138a60688c089c470f2421e4e1387923722592c2af03da38a23d9c29d0f65043e268810e94eb026c53a449389a2124a2e2c4d90b891b9631586e48f2f15dc592403d818600f2060c0c10f2d23a626888e88f6315e47b8443d899a1ec20a4c0e9029109563038e1281430954050443b887a186421d471b8a6e1c6c7114d299a52061a7c6c4b109d53e2e2918ee91b693e2616982ee9f0f07cc28e4f1385b20b5c2f78e350a063d1c6da8f131ac53e166718c69027634027c1c0b5016e165a7c0c58f0b653dfe069809c9efb14141e085229ef707345804f7983322e640b54f778bba173c18d4f758a8a178253fc1cd14fd3dce2f785509ee3141c102852483df07bc1364f6f8346062278dc1a1033a03ac5e34da580ae04826a6cf5b005d34b601781811e35086610c8da497530b345d44d298c0e2cda65bc5710a4932c66a88d5d04ea32f2653cca71a9a32dc13c8d2c994f329c138827d1961329e65382751a51043e0878183033d23a60c188e89edb34c465e827d1ab93dae0d4812e8f3300fc3cc4f6983c209aa7b3c2cf05dd3d960d480f102593d8e0d58188974f002c0ce81a11c2603ac5d3805700263d861cb802e9daf105c28283970a5133461b1835f118d318e1af89b298bb318c6688c5d027a3332631cc6318be04fc6744c63827204ec6314e13805a00a430281891c2602dc76b80129ebf0c7418c81ad025d24b6150834d12593d7615a859a9eb712242688e79098a104c0c18db09eb311ec4f04f5582fe13126d2cda51e6e3d527abc5ef1ac617827aac10f05dd3d4e2408e789e9f0c747a6c0f50bc13d166ae8d3104e235427a0c5250bba141428382f11e73043c0174f3785a20b4c0174d6385ae358a39dc0530e753c9e05580ad0b35358e16c802e98db31842568c6c99ff33fc2568d629deb060c2644c2589b6364c017811109452cde26b8b368ebb026c61246bf8d7e1d722f6c5ed1de93c8e07680ef0bc13bd616c831894eb137453a4ecd8c26066a73cc4d109852aae16382c512c5297e075819c94a7024c0ce48e98912131246ec37114a5235626b8aa484d309a40c384b1030e11a626b862b17090f462ef83d1030a11a245bcb9903351e262ac855d12ad1ca626b83c308ca129c2be861108860644274457d89ae139a23ac24d08e9124e0c284c888eb10142b744698bbe11a4264445d89ee15a2134c269030e0a06315846f0dc909a6134849305023bd42ae85f50e8a237423a8b57075a23541b189288503061c31584d70c0e2ca46b2857c84d3061c31581cd092609a42ef85cb059e0b5458b878906c60a021a9c353070d09a6249845d04d223a466387290f1313dc45b88a48e5309a4394818714be18ac0e683630f120e1a52fc59d0c56073426b83630f36297c59f817d070e0dc423186e491d3117413481870c56073424988e904d2061c31581cd1555383e1b1890e95570d8c555893e998f061c61bc62b039a308e1b78e0e84d30614134445d830e073422e8bdf86662c0222ecf39030e135c303862b16520734249857d08ba23a64748aab8aba203e3fd8b2c88bb24ec0c3862b039a203c22e48ed8bf21d2c31e85830b4e1bae22986e488bb36e4375838702fa0dc422e4623824a3402235c46b06ad124e24985df059e188c58b8f2c8c47061c2e9862309763732387c90503ee257a278c7091845124e23a870f11da13c450b8aab13a60eb4475849312812aae4e983ad08f6124437d86cb1e8a3a2a278c18708ea18ac0e684d7030a13c2476c4750e1e23b40c289e091db061c31581cd09ae13c63758eeb1e46067400f8b6b071213c40b18db9186d1c3e0c384d70c0e331c2be86c5839a2f7a249c47b03ee1c3a23acd65030d11ae1268ea088c7118c23a445d88ba1b9215cc46505711176235845d0175061e19d818711da1b1419d818711da2aac79e84928d8b0b3c55544938676061c4fe818706761b1451089e311da2aac167849291df23bc4a3433b867639e4766433b86760b3c49b8e798676177c58b492d81ca19fa140c92d0ff60a0257cc1c51e811d262848e788b8b15cc1e185c486771d24477833b1d9a1d2219dcb170b9211e479381851d760d7412683590dd6) (ReplayFast.packedGroup 6 0x31c27fec53319193fee01b8ff69ff304d46384ff7819601d20bcc0d102f10af613882bc9feb0c2463f4e518a5e39945d08e510abd3fce0d18c749fe30c1463f4e5b810a396a708c2a70f09382e2158e109b7b16842988dbd010a020c0078c7b18e628bc1aa82ad1c1536f614c80630e1638bc0e981d904de36f463d4fdd8a623fb47ee4fef847e31fa7f6c001001e29a27f5cea518ad1ac63d985a301a21ac434d84589fd308e463f4fd18b4231f26edc5731bb533be2ba8fd08a773ad41e9853a992b164c125453b89ea14ea648cc9104f209c464a4c91992209d46774f5589a23d527f3c02d03d632dc1eb4fe5871a2e827f1cc53185a14dc5cb4fe180b20f5a7dfc0530bca179c1cb8fbe9fbf107422b4fdd854e3b8a5cdce1f02ed2e265c485310a6630c25c4cb9b0a5e2e225b9cb7308ad3f6e11982489d0b12c47424fd981a236b266ac27904ea33527ebc5d30bba152a7eac5dd0a4d3f4e11e85509d37174c74d4e6598ee144c6414dc58aee148a3cbc4d9079e39943cb443f888610fc1d484051b89085e2bc83d5042d3f46104828e9f9f183c30a85b89f9b156444a494d8bca17a43c4c789129a156c4a84fcb819603245e84fc9830a3aea7e3c3631f8b034415d4fc3854e0a645ee4fc1939e01da7dfc42f07ad3ef60658e309f77107c38b4fb98bca178c2f389f093ef156c44749f193e227ec2ab89f69f6f0cf41244fb5867a07140b841c7838e13aa7d9c5e50bce3ecc2ad855d13d93ece2f285e713eb27bc2ac89f49f6308bc1244faf8b1e310a7d6c58f0b610c862f783209e633cc44044fab86663d427d4c33f07050e862f383a09f4f3c8c0174f4f8bce2d5e18c831d035a3d3c0974a4596ae2912702c4f31c093e961af88649c03013c70042158af2085472e4fa3841a3e862bc85249f3f00cc57d46998192169434c4f9d80be032414b83be9c6b38d47514e458bce18147224a4189b629027bfc0471efd3e6e0288b6a9f33160c2b54f979b5a3a827cac5770a553e4e216804f16d53e4626d84a49f1f0abc6214f8d8c2e066a7b5c40f074d3c3e29980109a2302140418d109dbb02fc03a4ead865208cc1214e9f89b2129a38dc1d5071a1c6a73dc2b50b2d39a62698f8c9cc709d414b82ba9c6b3ab415d4e258a661c02711c39107b938462228f0c9bcb22bc6eac35f119d36e635787829b5b075c13886528e5f31f463b872f18f5342e042829704e2379234cc2970581196634c86589a1306940cd4d0781e23daa54cc04902411a5e225839d07c9005e2988e250d2e1a7c2af401195320f7400880170e1534162b88b4499fb018403182fe99e31844147453b8ab214ea675c575051d33a60748130999f06b40994ccd8d2638b265ac0c91c7a01d264cc3a908d5094602c8251043531b602c821a95b7153c1f782488c4f134c237862715b531862ed84c4975317a45d44c5f8b0a156c61047358b4e1cd428a4c2f936a0d9c4c34c058b062fcc22e841d0b4d2c4e26c84429483364c250484186ee0e02410c211016120762c187c090330dac3cf48158c523c842dc85b10a5611242cd82b310230fd41224671961a398c33848018a8e0ffa3facdeb067e0cb43ecc67304850cae19581c507011f4e1918dd48f8313dc36586d51c6a145a1e3c4670ae636dc37c809b078e0a4c0f0802e8f4b30bc2b445538aea154a235c46b0bf11dc629b85311aed1d8612f81868c3f065430d4535855602ea28cc4cd1cf512be268818510810f6e2e88068836f18bc752406989b6045c76e405d867a05ba012c1b7102a00943e0806d00d63dcc1948068804b00941ed82f900b90f6e03581b7102a01b42a7857f1c7616dc410405d804a0174036806b048f12b469f41b7804a38ec41081b70f8204943b884af0a321e94162824710220f6c65a8818848f38ec41084af00d6019c27a8d9d03e601741234519895e00940db87c1024a1dc471d882100da01ac0338339048e07cc1088d471aee204429a8d9c895f00940db87c1024a1dc471d882100d6019c2ac8811095e1e941088339048d12be01281b70f8204943b88e3b1042156440883db0ab6207416285f90e8a1d0c3498c6d09e618c21edc47b0fea200410fc4b91c4506de1948e3880d301ac03480b38bba173c18e40b1859a36e202ec025067a0ca43b881250f81009671d882100da01ac2fc87431b2a009440a854f0afe01743e087d91f1d0176035806d004a20542a7857f1c7606dc02e84c101662082012ce3b036e017426088210bf21d0c37f87450d260094787806d00d2019c2ac855b0a6214cc408881d1a1212bc5898c6d08f2384405840b38b6e0d9c40086c90fa502c640084cd098501760128f0f036e38ec41085f90e861bfc25c87f51d0e14cc40a805d0f8201ac036854f0afe11ec05885d10b6e0d9c4008b170fa502c6035806d0a9e15fc6ca855109e618c417b861e80bb01b40358069065e3a7a012c1b71e1e38ec41080690bea1d0c37f802509721fd423d8e8700ba39a4681405d816612e43fa8e3b104217d43a1876100d20174681833902ce058c0ed87a519d6333c76780c7006a04041c98bae804b38ec4108f0f1932009440a8c5f0a6e02c417b8d968163009440a8c5f07b63c3c29a8c99043e38ec0db84c10ee220842fa874d0cee1d1435a870900d21cf423c847f1002133405980b10a32)) (q (ReplayFast.packedGroup 6 0x7640bd8c710a820f94008834d0a920a8464485370a5a29e453b8c7f047e31f463b8c8d1c8e36f40418c8f18e6150c29e8dd08a9314b411882ad18fa31e463d8e351c55150664082f907cb310c63c434d80560f942238c890a6e05ec6388061016a112c6438087187e19140ec812519160fa41f88c831c62315a0ecc17b18e2018405a81d90896111c2278c871912323c04385370cca1a6c64583e9190632342cf8fde86932a1464142a99502001411141d9816a00ac1f2852d201a315c64583e907da320c6448c8d007214dc0ec8c7d18f216942a38afb0b6608cc3e341d99fda1c120ccc2f9044505ee0158199191e0aa40bd9013190905ee0bd8199191e0acc63c8349055e31ec0ec80b51ffa02921a4c17b0332323c1598c7900c603c46398c7d1c6a020c05a8df8855305ec0cc8c8f056631e41578c7b18fa38d42968540833331f40cc8c5700be03c46398e35010602d43ed86af1c6a39ac646419981e231cc0bd819918f20ac464082ab18f60d3471a8dad047631da0ccce3501e231cc041819918ae14fc71a8e47200506667ee8c8c82f70aa463c81990a9231ec03180f118e6020c05a80e1077e387c1a4817a833303c40cc902718ad06667e881988a9303c46398083016a0aa463c8063077e387c2a4459987d2322a2a4c0e1005240622a0c0b51cb514fe2988c8c85533fd407a80f3005229e453b82370552321418ac5410a921782154c029046e03c463980b51886315c8138c4318ae14b40418e168543008c06d825c816b02d480f8c8e816b0aa42278c85201200a45d58295054208dc53c8a7701e203d418a830f19022c9405a42a18552113c642844d190e0e445d580e1005600740118a7914ee14b41ee86d71c2a0a841a18f1502f614fc07c8c7285430aa42278c8517560a54014826d18f60a8464086d920110aa614a8029055209b463d829718f90aa614a8023175600ac00e8a7914ee3c54154859b0a7f14fc7ba42a997560a5407a8c712036166a110c37b18e9000e09e800300e102d61508c7a802f02141388e2e8023004462b80b5201a3212008c01718ea00446448537055231e411080830002003463981a9035631c4640813d0e5a29ca110c011191214dc11082a918f23b8c1528c81035a06ac8118c7118e62edc75281a39736192a00bc011191214dc11082a918f2005c0d181a718ae31cc7728c808a6f032c067867c844302d46428221201a315a110c537055231e415282211902408c70490248a6f14b464580b5190a0fa4641803915f6021c38e40b5855231e42568c71035a320415280111912069463a80cf0eb2315c3808537191e004464484ad18e2069463a80cf035231cc04182a918f2018c0d68c81054a369c2ce80b7016a14b42cc4759802232242568c71035231cc04182a918f2018c0d28c75019e06b464082a51c96392464583f7191a1d646414bab975631e2008cc7d191a004462b8fd118ea0aa463c8299019a0fbc787cf0f19093a0e17c8e828023323400880c718ea069463884ad204100461548c79200a32142998011054a3fcc6404e099c123a92811c1a7035a31d409e8c709fbb0a9c7ee5021a00a321280cc96104d91c7634b8c8685530aa463a8fd10346069c62b8c731902020c63f823918fa31dc064829b20510aa681582a9027a31c463f8309047231dc01b81a918e6020c63e81ad19020a6c8108c8f018e1c747498c7b0ce619ec2968e1719090aa663e82a91c6b0334064867d98ea3f4462b42a9816a31fc11e823918ae31dc71a864d0d5e406464082a918e2069463a8e930cae31ec1379022855331fc11e901919020a6c62b8e350c9a1abc33e823918ee0aa464782bb095a09c4642867b18f5406633e81ad1fe631c464282a9191e40643244ff3835a4022735c29d1cd538d603c8c7c8cfb3fa463b8c7d1886315c01b82f5019201cc322866d204a31fc1848c710cfa38d47f98c72a04b069c0d681ab18ea40946385021991a408463c82a70a6240b46388c8b027a31d40d181a718e6320404182f90e0a032c64484ad07da3212816c2a7034a31d40638fdca043017c154901f18e206a40d28c7318ea020c0638e9d987e1aa481042a98552069c63a8e9d027a40ae6218c568553310c62b82a9010631cc0d18c75027a38d2154cc5719020aa463f823918fa31dc0649029806e2bea813c0c918f93a7662181ab18e6315c063901f1d39409618f8c729c6b02d463e8c5719020a6c0638fe918ee38d4137827118f6408e0f38266a04339ac63e4e9d895a3a74642501f853a31f274ec0831d3a00e464583e9190540760658afaa033406480dc547202d40660169013202f12b464250158a8e404e22783e4a02306b409a500f8566113c2ca4e5199060e347284fd1802e310e11e8c7e802f322c00b83f11909005e64583f71906005c63c8c8d01b2019c299838d07ba1b6c7248dfd0de2077463d82af095a31c40d282a3188611346448c8718fa399606885a51fbd005e00b83f71915005e6468c79191e39947f780169ccb3f44646401798ee399400b500d87e2322a715c08503b238aa5e1c5a31785402e1878c80a01312b46384f4d81e63d32803c137027a04b46384ff9895a3fe2802c3ed1915400e7f78c769c0f381c6455001853630fa703c15b18fd089e703822697570a6463e439987322eaa7ffcc7f0612) (ReplayFast.packedGroup 6 0xcd448b410f83ba0c0c1a687230d260f9472f810f0676231a087c4d1004a174458b899d10ca026c31f89b9122e043c2618405081e11741e3858313750f962e9887b11c218fc49b8693157e03f4578434d93ba174458b89a3061621cc1a4835f125d0d262e9833486170d9c1658dfe8607174418189dd162e0d844d1430386c60c0c1378361030e245a181c6930ba63cfc55f42bd866a21920eec5ef060617dc3a28709057a261c0ee88b906c6242418585d30ba204747c882f107523e1a185c5ef057a261c18181dd11720d8c48485f70e8a174c4b9847b188e26220eec5ef057a261c18185f70e8a1a4c3a581dd12e6397c4b7857b131220745f9898b075233020eec5ef057a261c18185f70e8a1c8c01285cf0ba6174418583a91f22047408d811112120d7c4b18989069209341308aa9005e10140ee434986ba06144bd430b8bde0af44c3830317e6262215ec3030bee1d1434985ef0b9e174464f896f057a0d244b943038bde173c2e883030616261c1a4c3c91f22149c08e8909041a061c668430b860617bc2e8830b069222e41a6811d06c624221a6c4db09460fcc7c843498bde15744c583030b9a0d22185c5ef060617e43a287230aba262c2e6830b069315d431483a0861722e42d9857f1312061c750825312c50c0e2f785cf12e617e43a28693057a25bc64f89870aba262c764896e857b11ec24883a9075a261c29185790553061c45c836112c509767668388849f0d8448b4221916e05aa0eec3e1074d07662bd875c82f717742e7831882af15e41068e5c825b0ad45ff40b580ce0fdc6124017802e353c13c8d2e802f09f413a8d2a8023033c61f400f80a63d82006cc7d049e31c480b800d0536320414b8c7b053a323c14c8c791fe219ea006c00d025a315c1278c71001e31fc09e8220801f00341278c71025a315c007864b00221a1412e401186f631fa007c017017a04b47f5400d98fa005c05e812d18ae017c1278c711902003c7258893187e19140068c7905f20aa2006c00d025a315c02f8017017a003c61f86450022320c0ab8031006e31dc0ef80170156029c0968c57016a08dc296802f1ec20e5464387031909055e0968c5700be005c05e800f187e19140bd4011825a315c01c8017017a04b462b80b500220a840398bd302ad003e00b800f18ea2f4c0968c57000202f451b8c8c801f04b462b8001049e1ce4638400d801e31e40068c83049e31c464583e9202d05ee0968c5702f6005a006cc7d03ba003417a824f18e2005c0968c5703b22f4c5f58c7483b3005c05e82bd0c9a1abc0ec42bd825a0a8462b41dd802e02f40968c5700be30fc3228681057a07741508c82857b093c6388017025a315c5e9825d9d6231d20eec12d18ae005c05e80a7016a29e453b8c7f06060c2c0ee902918ed07760ef8398801f0bd41278c71002e02f40968c5718fa0774000800f14ca2a02127c0b50022381c0974017857a31ec1278c8500da31f400b8c79053204b462b8e3500be004412e8e4b010e321c22580bb055e323c1a4852d1fd90d2600b8c790a7e12ca15ecc7d002e31e414c812d18ae38d402f80851c9609760968c5704ba322415f82a11906093c2cc8c84854300e47fb425da042093e00b8c791ffa31f414c812d18ae38d4380422382aa04ba0eec05f187e392c57d86451126001475281250445005e00b82b3191e31f40ee86b11911077600b82ab18f60acc6478c7d1c6a04b462b8c8d0b423fa463b874103a615943568c87057e382c1a4401780d6004400b8c89049e321c12e81dd1909097600b8c8900d6004412e41dd802e32240358c8d18fa04b462b801101761124647852f053a1c0a00bc06b18fa004464680bb03ba0d3464286b1002e08dc2568ffe83bb04b462b8c8d18fa38d405a81dd190a151c2258c8f190e08b415041dd8a5a04b462b8c7d0b4a38d43588c8f089a321c72686db0d5e1a641618c7b04de371a0e9c2970579055e8038c74825b31f47f7812d191e019c0e98c8901b600440ee8447017631dc1f28c8d0b420a5471a8fd118ea14c40ea80a5145e224c13886ad18f61e0c1568c80825b019c0e98c8901b600440ee8447017638d405a82b3055e0ad463c8c7b19023fbc63b82430e5e36b405082f505f231c40ab812c83bb074c64480db1fa231d40338011190a14dc29e8c8f089202ec15982af056a31e463d8c8103ba224c3568e93200514f664281d3191232342d08fef07ea394229bc0db191a019c00885330a5e31e464782b31879074e0e983e489531a6c3c5434b853214cc0bc86f11c92224c52641d3853238d46468f0f03a60a640318c8d0b4a38d46d341d385323234043800f190e0e7422581790de2224c4b380a4802f323c2268c870722021c0e980650a6e02d4008821d03be079c63b8c7b052e09c400b87db1c9630242d286a11c922e8c1ee85671ff212a4256871518e20d2c805434d98fa169471a844f0896323c643834d03be079c63b8bcf18f50d362258c87089e323c71a80b520560a8602f8087053a2f0c57d8be700620e546d8417b817a01d205ac17b18e202d480b41d992fe323205ac17b18e2018405a8a7914ee0d340ec8c790a8e323c64682a118e6020c74e834d03b231e41188023002202f429b80bb088e3222150c0f701f20c520eccc7d03b2315c1a6852d016a38d47f68ee283b3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24f66508ab91c3924ce03380491f4d24a66c287711a8d247666a800c920b36342d08d6691f323fc482855711f1243601a80c7027e01ca470c085052e392a46dc5d30bba153245cc7b11cd922de0fe820b005d22b62e985cb0bb2177c73a40f381e640420f6c5dd0ba617642ef81ed15ea29242a6487393661a661af8940875f037434c42d985b20eba1a6c21106990666152819890ab030c7314815810a3e723f8c5711029136601484d88f8f181c5d342698a1e09a2394c4b10e511e2e2bd89828a0318a4280476b8a8e403a111c1a504451d767d98fb88eb300cc76e474f889a1fc229ac06b0a6906a60d48dec8e9317342ea85910aa2113c3028dbb1cf6004a26cc01d1eb50f4626c83d08e83032454842b989aa0ae239cc2d71dd91cd664a82488e6306ac5df472f81862e74045472d823604443a443c589aa15dc23283c508711c761d68a448e2b15fc78247058aea0e8217bc12505ed1c060de83868dff07241c4461d99fe18741a744298852251a375c1e114911b163028ab28807100c4b684008d4712ec30142cb8596374a350c57b07411a061948172885318ac380895d0dfe1c542fb87450852253c6b286a1125116ae1198de288531bac340895b0e022574351895502ae1a044ad870112ba1bac35189550852327c49444298e02257436288550d02256c37586a312aa1c542fb874b0c7a169c2bf8f05121a10a4499830b127a1b2448e442988361a044ad870112ba1bac35189550d8a22b438a85f70e9618f42d587450dce123413f842909ae1b940e683a90e091c56340895b0e02257437586ff0d462554362855d0962253c0ab8c9f09ae1b940e683f30e0b3c94381cf9b1e351a8676586a08e0312ec37fc4d717091b6e2c285ea8d8b135c0e88b5e8d8715ec70146b18bca390a350c4b112651a66224812c8d031b144ae87510ae215cc3b585f9129e24a44998745075a2d4a33ec5791c4d19ee2cc867306ad199e3338a3b0b1228f2333c5830b0a28e2332c08100be02fc72b465988de130231dc197165118762248f511602037409644f18b0613c46fa45eb8e62169a093c585024d16f626c84a08a9315246488c928b37346c679813d18c9166615882368b1707cc0e1456d86be23420e7c1cf07110ece01f83b30cb202322b3c10511b5124603284908ac7046c24f8f108aa70f147ca454981123244676827d19ed15161758bc68a8718ac70145418b063a8229fc19d009e066a29ec05500a2067a29bc05f053237a2280c5751c8912ae2ae8d96892318ec7f244478aea376a1f2cae90a4d0f6e38486b50b7a145a1d8ca0714110ebe1b78ebb01e22c3a1c9cf8b1dd22ba46da8dfa869f18a42ba85b8869b3f546ef4349982e149a19dc3ad0a290c6e2818acc8607184c2214301816201543e942fb86de05ca17bc5fb028219dc3a642bd8aea1d4212dc57b0525089603582b31d79005e00b8cb9195209c465942158c220e0a0eec4651b5d076e4dd835f129105de2e885df063505ce3158b18824f155c27a8734821f0f0c74f41078af214a2080c5d10202041c0878b170ba60d8c79e8936821f17440838b1711c217440808107162e17e43a18d950e8a1c8c26d85c31402043c2a98a02821f17442e98b17004a173c404858306ca0d5c12682611d4227f42bc82171efa34b2083c10103ba17442968107021e219409285f90e8a1d3435a867702e6049c4dc41739f2203f408e81410286245c06382c51cfa0b9c3a782a503aa00dc5344127820e17e44d587450e12040426d80250ba20ea41e489b517de07cc1e183bb079605cc25183f7024e35320b9c1070202043c0ee8865024a17e43a68677004a03f40888143005e01bc093c22d0489043e1ed8100820f0774185810710f60d241af8936820f040428c817303ba0d9c165852d0bf21d3c2db87450e8612ac361873d0d760d841a782fb0ac6162a080c1dd0ba617440878177162e049c08089a306c223641af8215125d04062fc87430dfe1aec3a287230d2611ec2e885d30bde07740878177162e049c26885eb0a5a23a42618f55080a04d411283670c3a096c2a18545020e0be417b81db1d0e1cf41c98c9f02020f744ce89170dae0cd4280846b157e21942b683af01fe1e72080c3930bf21d1439186930a5a327c1ee899d0dae14042358abf0ada0ebc080879c820f0af419a81c5122e0b1417f84ad1a7e34746a5816302d2336c0838c66857b1304432812519e9096e112861d03ba0d9c0bb88e90bde17447aa813509a2130c2fc87430d76174c0878b17024e17ac2e185cd04b6087418a82bd098221940928d0c857b0cd40e28917058a0bfc2568d231af2361c0b1816919ce31bc083c1070e7108960bb84d10ba213140b984c30bf21d0c35d85d303ba043c58b81270b6e15fc112825b043a1d4c1808917024a0af212dc54f07c20f8c64f8412844b16dc2fc87450d8611ec2e982cb06160d7c39e834f0ac6221419a8946824f26d4185812682ef043c4fe815711c20d840c389aa824f220419a835f1285043e57f81dd0d861a4c181834d021e0b2c1b3847b061617e43a785b70e7a1d0c09384f709f21aec17d82a706be2afc23583b10212199c5ad822504b605dc1a7410f83ba0d34087833b08f607742e98a0109ee3b3c19a8936878f0ea42028a74867707742e985d108f62c5c4dc84f71d9e) (ReplayFast.packedGroup 6 0xc84205c8af06c2331c48f432199320c92053cc5705b204aa011c321014e156c01185f90e86365431f89f310120d9434089e4864b15e453e402380460c86053835f06c6156c62b812b05b2211c1908b0f18e90c861068c4a85b33c142f782331c66113c73d87491e26102c19040a798ae04ac05382d90a560d8c1af8c79064914ae62b82d913f22f6c4f485b706ca1a0216cc0a7004704dc62b812b0bca17bc28182331e0a38cc3a48f83089e008c73d85aa814f0d8c1af82d918ae04ac2f280a7109231ec43642d998ae04ac6218579041a14ac1af83cd18960b644364c7b8af221a626b8542908f211c1068868971b0b545c64c798bf21d0c6ca87450e461a4c082849705ce0ea40f9852b0a4e15e42ee8901171a233a63bc8ab06c2061c48d48698af214ac1e682d910d131d61b1835f030e232a639cc43115e061c638c361123d310e1b1835f030e233a2dfc213040200ba173c5f90e8a1a4c35a85bf05cd0c8628185ef0bca38cc2a683e306412ca60778da48693149c29585db1651044e29383490a0a141c08948b98af222e216cc5790f623e8462185cf05b131be05580b908ed0c862f78f831cf6008c1904aed95da149a59ac50307aa2cd2633cdcf08ed315e623812a989701fc197824a988f0ca45d3caff174e3d4240bc81704cd310e3d4894d0a4530f622783fc984b3e1443d42358bde163c11a854c982f18a41b28ef10b6d300e295852507aa25325ffc47900d12fbe1dd87bc977f132c30d48d786de235a095c12b06ca2efc2bf85b697cf18a45e9c3af071104ae46b812a977f04ac5df8ba70b652f3e0a48316977f0ca45df4bc3837a13440bf8dd8977f2eac0954bb7837a0e125d5c629042a16c2570cd5509a213640bf8ae0863b047c18e4ba98c523eb405d47af8b1a1eba5d3c37706ea284259ac5e70eea2902576c23b07f92846230847301750c1e26186170bc1047e1668307025e03a41774113823e044a04ac0950175202e30c86130b61016602c8f008f5f163c05d41bf89ae06fc59a44ef8902202a192ca111f922722095cb9d064a15642ae812b1449076e0d8838082570c942ae812a82df136c2ef87b707962bb2095c3290bde08cc7a387af16a6076a089c113005d029e19481d1097a01fc0b7812b014e117c27740a786ea029a5d1c5db0a990c961928b9d86521de25c2c37716ef117c3724325943e156c50d832512862d4c526c35f1369256e0c1895a864b17bc19382cd149a0c941198f5e96bf01fc08b84b91f69202e2f386051db6202a5adc91906c222a25a9c36f06523ae23d7c2cd0fa61ebc074831c96a30ddc05d47af8f5e02c2594c619094118d62d3829b01a218d2587c33d161d0b3e16783331055029e0e880a6964b026c26e819c963b18ac73f4b1986663642587c62b18952bc626a8daa95d31c140c34add84a63a8255cc77b051906ee3ba84a282e30a5c69b416d827a291a035c06b033d04d60b8816d037604d254ac11d0fa526260d58f1c838f136c25a81c68017002c4c44a7380162b724c1c00b130512260058488916f002c45b48b9801622e2396c00b0e590ebe00583ae8e63002c398461d801618722b1c00b0ac50f9600583e4801f002c007439980160e62096c00b025929060058f56929b002c57448dd801638023ffc00b14811fee0058fae8fdb002c7c7439380160e4a3f4c00b1a591f260058f408f8b002c7b04219801608623e1c00b11b91ef60058c248f77002c79b44638016118a3dbc00b1ac50f4600583d088b7002c22d47af80163d223d4c00b1b691e6e0058dee8ef7002c54a41bf801606fa3bbc00b0fd902ee00580ba88bf002c22f402f801600ba3bac00b1b25037e04a80de8d871b0c134476d8af62c7235bc4530dc9029e19e838080db002c3bb8b1704c21222035cf6f0341019e00581191e710096074812e80473d34097400b9c76002a00dc62b03a20e12005c00b00d6019c7db400b80d6019c124832900161f24012806700d609140f984690ef62ae43db8a730ffe041469386b70dbe38b2005c32900ce01ac1228ab915e22c3c53980250c56138c2fc87430d76002c3cd876d0f7a0b143fd8dd280172bc4232801b1572008c53981210016029c53f809d0516137c2e185f90e8a1ad43848af109c61194237862b157207cc005806d00d60e1c26f83650b8e17942a887bb0eea1ea43d7894d16551dd669381050ee91eee3dd87c30fd21f12587c46900492c2e199877895ff18a45bb4af19c7238fc19e8a730dca1302566c63d0f3e169a55cc06b00ce0ccc1244ab38c260e223bcc62b1ca51dd63bd8779193a1dd253cc11d15ca177c7c844cd899a2d4253bc55b0b022f8212dc09b04b529ce258802494d304747c885df05dd190e27a864294a716042d3451589ea155c28a48ad8392294a0e7c33d039d0ab615688ac81f303e478c47f9879212dc6e686110c261fe24a3c9470b4d29962e785d1096e2c2a526c02b00461f4c3f680b0948b35dc2568d02947b167c2d28d6a946f2bd41474a2f8c1e185c2734a078c1e0e22461c35f1185267625884d3094d26266c984a4930718142f084898912121c01743a387462ea24bfc57b03b925b62d1845892cf17dc3a2872317c209c42b5495d980628a2332c13b0cc9104e226841292b7122407d4955810630fa4a7c0c91c7a2a124a3c41d0ad1)) (q (ReplayFast.packedGroup 6 0x3dc01783e109820ffc1fd8ba318de165a07bc619022a327c07c80f701da3c6207cc115193e140c2f281010c32182c2f08f2301f10f4608a811902ae0b3c1d4818708d60b6616c88a306c2244a16cc36311850b3e08a831b02ae140c08c85e500460f2429584db1c263c940c3860b04021dd4005811105be04042f041f99dfa16fa08ac115161e0bc416781f9022a0f444478555088e27d20fcc115161e0bc408a82cf161607343158447092e13f42fc87450e460d3416c81f889fb008c408882910bd125e4f78950859f0454167847d839a18ac16ccb1d06e20dcc22f8df0859f008c2ae83d105b2045458782cf088f12c423443d1961604520f8c22d03e104561788023022a262c08a80230aba261a0f6c22109ba073a08ac11503da0714178802300fe03cc19e8249070208741b28641129107b60f6855d022a01fc19e81c5070209241b2821d143a250c3a986bf101107b608a802301e50456178811503da2a7a1abc2970e1907b608a855d0ab6286a08ac2f103da111c27e85f90e8a1c8c1a681f908fa045444b84f71d9e11ec43b86c910f9045617881ed088e17e43a184fd0e8a1c8c1a681f908fa045416285f90e861aec3a2872305e228a408081251ba60bfc1b2821d14060d5c6098dd707a2393a23ec2f1129107e617885f90e861aec3a286b50e1214b428482c506be33f443689cd092e13dc4d48ecf08fe26c453e8d2703f211f2284c2f110ae0c2c48f44fd85e2287c223c55d110207b42ae8447128618fc4f142cf859e0d7c4d2863f10cd0b3e1678850888f07b42ae88810aba111c36489fc86af3a6c2a7855106ae15fc27986d2888f2934167c30b123107b62f985e90b260ccc26082cf09fa15740f682f1088e21241b0886c859f0b3c0c344fd866617a427e81ed94a22c64415861103da0e240c88d9889fb111c59a4221867a0714110447d8d7604946e982ff03aa0a94052868f003213f423e8630867314241f083b9090e3daa19ac0a91785073e0e28f7902d602745cc81cf0c263c6208aca29143e27a44a484f7058a1df2079c3350672045403f81c5070203cc0b544478046111c311802b026120a6011863f121d155631f8788869b20c455d8828823315546ef834d02322e325d5c6e507e611a25d4c133199e06941c2488f9f9a223a528c3330bd20824167882b03da0a3a02eca51035a01725c6c3bd0f7507c613081f08637084c18d42b98c56074415c49ef93de18fc4474a9f943e15645124a7d81fa0b9476f84cc932b0804109848892f3008c4c88559132925d615985969023008c4bc855d12e9165e22485968f930f2478f472f853232d2380c3c308850bc61788701016e008c1048cef0ce60ccc12142f1816e0bc41a7463b830200ba178c701016e0b3c2ba8209052633bc2f48b5b15ea07b41f7854f05e22a7c2d7863a8e0302dc011872f171a1c02397c57502ae083453e867d0ce620441a74701816e0d3c05b82bd08c233fc3808ba90e5e0d7c3e44ba98aea1f0c12c8f3b06b60634148470188c202dc2ba870097470fbc77d4b8d88e60d3a5adca3704891f264a1855912891cbe4da8559136d02de05b85710ea202dc2b887c9016e17942b88d29004634142bf85b70e5e0d9c5a5472f8bca15c469486808b270ccc53440b7850202dc0c380230b3a3b242c98bdf06663eac0de81171be60de47bf8295056a16cc1fc83f5196232f46ae8d71007e1cba59ac86706c221122c9c593166a0d9c48385590b56246259ac5b7120e15642c485ab0851164e01186808b1b3c9c6cd4117849609242c982b305622eaa05bc0b7022e11bc258858c94d3047453482ef026b0f2c1dd87ba822f008c56d8187066627ca034c117097201a4242813495b7061c44ecb4b06c20d7c45346818d020d841af889c888f1ebc10781ff088d27e61b184289393153c72789c88b1b3e040df858d0b6502de14080b68f5f0bb417981190f75111e03387bb05dd02de7648187004625944f980b713f218643d7833315f216cc56d8a1107de08c41228f691f360adc1bd8f1a816f008c0c389650c5202dc0de83870356111c3804adb8a9e16cc1188a1093f32ea42c68b4493e718a47a88389034e0de42c7823115b63e024e4c4c30ba22e8a380c6291752305c38049698b562d6a4b2c0ab015207241bc8f3a9017202c3198bd30b7124c650885b28f9308443e48cb70bba3b4248dc1810fd20dfc0cd490798ea31da45fce0f117d1906320875291fb22cc1b18dd4916731c44574847917e0d844b448219f060de2340c90706c622ca24bc1050bf20b9c3a285130d26125a2d5c35f06c62322190c1cd030d0b664b2835f121504ae12583050489044e1e08b34814f0f3c6e240238256315c01180a707920c9408982d90642156c2d5452b879214aa190c12b00460f240898c57014e0c9420541138422044a053c02318ae04ac053855b07920c9416c84db064212c463a432186920c8425040a798ae04ac01183c9064a029c2fc87450e861c8c6ca836306be24045c688ce814f315c053802302560d8c1af88fd139215e41068ebb0302300a295c4b10f020d24190c483090a16fa011c02318ae04ac295855b0642208416c8930864304ac410852b0ab6008c09580a7064216ae63b88ab06c20ca417d891a8a57008c62b812b0a56208449a452b825620840958c570046) (ReplayFast.packedGroup 6 0x83e24484c4831301ac04e80a9031108265ed8c1c83ff036c23b41cf93ea27ea0bfc557113503ce3028bbe816f371c124406780ce0c9c0798066812b09dc501406796160ccc11281ff0412083c03387d305de3d9c2e98c51012a3b245808f510392099439f89f3013a04b408b85b307f2360405b8cb111e10256199806705de174c62882d3044a08243e9820f0f7617742ec85df1ece07fc2f480950e7e05fc2cc8a1514d21304124807d039e0fbc1ce82cf1cf2280a0e7c1cf1cf20e5c207847707f5073e7b1825d06fe073c26e8c67059e280a0e7cf631e3201ac39083b905a105fe39f85dd0ba60f843f540958666019c3e982df05de174c62882d3044a082410787bb0bbe3d9c0ff8a69098205fc04a839d07be09ac2c883810c6606f40e480bb056e130c11d8c24812b13041c08633037a07241358591012a02e415b823b08060ffc1dc8c6e812b130405d8095013a073c035417f8bba174c1f08fd71d361fac224823b0801019e11282090666019c196817f16023d441bb837503160ba408e81930982360405b8a11017616cc22684c714090ba603e8fdb0b1905fe08e8067065a13040bf802306660c64108c32d0ac505fe1998067065a047408c40958772116c1fd869707be025421d408f979e0e02033c22505d208240ff83330bd205fc5808f510322069c033818712ca064c0c582650e7e0de44f9812d1c1a045c2d983f90c0617c41d284c7140a02dc6b48d5719921594047417f844a07fc033817f05d2083c2f482110c0a134424484c503161ebc2f883a51cf10846199822502fe08441798a0304ee3602179c333023a08940bf821103e61304312838306ca280c4fe867113fd0bc61fb824882ff08941048187044a1ddc104833305e21344243817f067213140c583810f520de415889c885e30ccc6d9831b14090bb61f183fa82ff121c268817f09920cd2168c431074d0ab66358d21027a340a13bc9ff0aae27f2112c333016219e417682d1044a3eac12189f30b31089619982f305da19e41128243146e184415642258bd20ccc17982ed0bb2174c2ee82d10162202c499807d0bbe090c13b84d1044a16641c0828383161312112c5df07c23f5c19c8335044a39e213bc3330cf2090c141859305da174c62884c101620b7c40582f301fa09dc199867904860a0c2f482f305da17642e985dd05a202c44998c5107c23f5c3d4831b0702064465388ea84ef204426085911b1e355c69a866704ee0bc2408c0f71409202e199824a85e30bc423d8bd6854f18a4405429f854e0a7c6ac47d98c0e2c74004c7a9001115966c485651aad0ebe1c483af07051b8e30886e304291f1e75d836f0f8b341c18b431984660c62156c21507120644156828c8a631f1429885331af11f1669f852f1a911ebe19b882c80bb01741c245658aca363a18ec0f71b010c6616685ef06320ddc16685ef06391ea615a88208efb00d4019800c8ec709242cc83828bd7160c2f542cf859e363c6b485a31b151cfe05c89928da735e46a485331b09158e33385628d63181426886b087a70f4c2fb46c386be10a21a9c4f717e60d4c60c46bf824603ea1b3c3671659132620784c88d1f00ac0c28b3e8cbb046c088894c8c471be43e281d88b7f055c10685790fb20a3a129c2531e95165e2c18ef9165a24942d3457d93821c744cf45638b22360a2aac009002514de1af8dac86a707cc1d483528a4f28442dc451f82662e646748d088a13181c574450789ba1b0a0efc0d112d9007e0ef801e89fb18ac2be44d9893a2ca224dc6251f5100ae01584d886a318343e342ad86a20ab224bc49b0ac5122e02f8bae88eb032429b446b81ce2e6a05ac04d01690f460669000803f007c7f3421984321eba1a9c65d08ea29d218dc31b064e03cc18dc59316160ccc07b85f302310bc645a8623107d0b7e6748f89026106be0d7845e80af015c1eb41f98bee20743a541cf8822130a09aca79026a2b9208cc4c11b0104567e983fc821b24d41af89a881f30d841b1891e81ef045407b807f067a040458780f88203083412540f981ee0cf408a8119038a01fc178802318e6156c4838c9f0636073c08689af072503de08a83d109ae18ac23580f70be6045408c83d1004614ac2f881cd09ae03e41c98b3f17560b7c08a811907a214ac17880f7004618ac2f985f101f2135c0e68bab06a61cfc080852709e6177428381f9108e0b6423d8ecf127d04060e684d70426040478d43d186a6045408c82f118e61ec47d1878b064a14141d483c90f5213642fc87450d26370c4ef4353822a0f4426b862b06a611ae7d185d50d610d4e07b85f3022a04641e880230a5617c40e684d701f20e4c59f8bab06a60b7e0c2848b04020b7c235448b8c561cfc29385db0a0a1b947338e7888d7179410082130a3e260a1a9c11502320f4429580f7004618ac2f985f101f2135c0e68b3f17561cfc235848b06a607e61c9860b0cf607e41f2807b048907e62f2821303f23c6c1cf876288d7045408c83d109ae14ac0e680f9167e3d8c58e40f98c561cfc00e80f887a3156c07b811502320bc40118907041a0c9433e8673048a0fdc1fa8591059f28f448240f7822a0b3c07b831b02ae327c08c80f90242040453f40f981f204065b586e481f3073426b8a5f14fd03de16781150636055c64f82f10be60f447928dc90402))) (q (q (ReplayFast.packedGroup 6 0xb563848c1908520f6c1af8b79134d0b3e1a787ed19fd0a060a681d1013613740ce8281029a074404d84dd0af60a4c1c0833d1e350abe04d84dd033a3cec140ca9b1b6d07460e0818711de0744639840108160d9c34041ef8a7e22920e8cec9029907066b2814c82db0cf4797414d829a07040e885f70e9618f40b6826f05020b3c0f787e70fca0aba0f7c1c1029a074414082cf05aa07bc3648a0085ab07bc6cf42cf8bee1d3433b89d7131628a427b82cf1d9e2ffc44342cf9316207c27b8bf3195e3b3c02283ab03ea0b9409282f708fe050c063848a850305340e085f70e9618f40b6826f12921e8c3d3839c83df17dc3a5863d0e8a1c8c60241d183a205b40a681c10bee1d0c35d874504de143c18d82c519fa07bc2fb874b0c7a0a0438e87e7055f165c4ea42818fee165c4f341ef93ae3b2c4f441d182da09bc0e081d1059d05b656d814d8c5607347348b1d050207bc58781c109ae073458e8779029a0d94315850f0dca2eac23483f90cde17ec3a287430d2636540b682af048a0ac422f898901fa2b84179880905aa0b72179c42906be0bca157ca3f1e3505b65a78c1f14e205b4584414d829a2d8c0cd41ef88fa07ba140c37306e22dda0f7c1cd0c5639a458e8b0f039a135c23486e508e20fe415781ab06f20ac4381824483830a0426d862915f20c640f784430a0215d43828eaf002638341bc898902220d3c0e0866e88870a0418c81ef11390c663138281850215d4314834f19fe15fc2fb8d9706321d2c1b28ebf0f823cec0de87ed0ff633ac2c58a0e863315fc28785750bee365c3a583650f823cec18c81bd0fda1fec6108ceb0b16271a140c28115b5102e2fb87450e12306427b874b0c7a1c8c467889f0b063be47cc81f51e66169a200c5f70e8a1c241b1842909ee306445983d58b06259a1e6c3ad092909de011827687831d143a587230c7a251a1a2c93b085107461a2842880bb074419e862b00fe12f402e43bd8f362ae21a2c4f70bee36742c18ef90e8a1d2c25587230c7a3e642d3834503ae3cca107c4d1041d07c628581f0823f06b408f43a794ca1fe20f6c33d03d90e86030879e873f044424b439380ce102a16dc0cf1b4d07c616d81f0823f047c66743078c0a0c1a05ac3bb01690b3e167892a86fb070c511433989a21a3a16ecabf13a10b5638e89de859f1c7449a42838b06251a0f7c6290a1106a61d6851c822717943028481087a1ce4089417b89020a0c266410d8bb619747c8400980120ca40d48579064a19f43d881ef021a05ea0d4c00900ce06a41ba837716ee2b6a0d4c009065205cc0c3824b0c66085403d852507263ddc01580e903523c6215bcaf504da00a45a3406b89b6007408d806a855f073426b8dd885530b541b78b8b1b8e0ada130c1a5062d05ee57a8fa10f6239040bd41ef86ea0dbc0f7410786de3902036c1bd108100260338107001201b415782a90af2181c13042af8f920e7a036c10700ce0abc19c800980ce041c004806d055324241af896284b3093449e406d820e002412c82a900da262c1a180f70bf61d143a587230c7a260477c8b2d0b060a6c0e585a706da034436387bf077d096612c82a9820e002415442af830e1a02004c5e509ae0e9c31582af059e15e45528e031dae0022167c3a7039a18ac083806701ee22fc16783630a510b3e40788bc855f18ac08380670bca03cc35884430d0104361e683bd0fd1041e2aa810707921322083c1070aaa15e4200867d0fe207bc63782af021a0c942bc8b5b07ee0b3a086c0f70bee1d143498067021a0c941d48dc284c30e8426483c107aa1594130828e820f041c2008555095e055c33e8673064a19f4126815701ee17dc3a186bb05ba24f44ff42dd8af20a4c04b867d04c2181c03385e508520b141c983bd1f42090c16e81810fd2176c4698365032e1afc17e41078802155430385790bca055c33e829304c219cc04b85731c060df408385050fd2234c2df437d877a090c1be87e88ae715e412c829302ae03dc3098195070e0d944ae8d968acb136c3de802f093e246a12ccf2104b233aa257c555005612bc7d0424f99a2061c033824e8aab019c56d8401874e135c2f284010af2155476b8aa50a86002600480128aab10042bc85e501e514fe1b0891488030ce40e6862b074e03dc03384011e0614a41b181cd0c56203c47344018802073431580f70bea1d0c35d874b0c7a0e9c033844311fa14a41628cfd06be0d8c3a38597119914a640784288993136c083865d1ee112be2bc894d012e0a4a243c35f1189110e0c381cd09ae00ac0c28b3f182214fc5b58779095e13f2218c35f119901b6268818518c2041c1e6806c880722841b08910880307342f288d501e6175476b852900260d446f0863884b333fc1a7844904b10e9e2b885e5166e175465b424f849e229a1cfc1570af2179441280f31dae16442aa439d8b2e10a219cc3c909620d220c4c449167503ce31580f28127024c6614051864e01ac0288188866b116c22143338ae21d420f2c1e514d90c9e29e8f188637261c4b9871d12dd0c6607b898f12ee1c744b842f381ee15f44d342ef88f630ca0ffc3fb07fe11140ff42e9896e180216fc3c906910b4e1e584cc85a3247466942b78f8a0d62156c2ad10f509de4c8855b131909ae2b9846707862c4a12ecfd90b5108961cf8db11d29) (ReplayFast.packedGroup 6 0x1cb47c840278786179c119816f0bae177c24080270b8905be1198f730b7a05bc0bdc3f10cdd05be2f3816f0bc1009e20c802682ef008c0e84173940a05260e889fc828b07840a2846f102d05160c38f68825f1194380412381ee17da083c0c905323892080c41d0df903ee01a8a90816f03447178e9704de106c7bf40b3947e0c9a04bc0bb0546069c0bb400b8652023c2f2800b00d61de404b40a38aa6002204bc329012e2e9c194832d0232008c26084510ac5025e19487c705ea0f241c28325188e164403680a30046351c6c28d530d16224c35682491abe136c3d984a107f235f2036cf690485002e0478329045601b411d807b0aa60024005877904660cb419484c1014618742b1400b8aa60024196852b07921dd426d800b07ca281407584c480db023c196832900da0404059809700461de408c409786520bec19684c1188e025a059c329020208ac287848d079202dc051802318d6354c6b980391abe032403a86470c9a1a4435783b710aa0e2c46e8cbe81470cb41948442812f0ca4119821080db08cc117808f065a0ca408080970146008c08c862b00d9028e19482fb065a0ca42608ba70ac5025e047822b0792028c04b82130eea3e42051c3c90a5613341968a04812f1e5c004408f8006023c1ba8b84811f0ca40b9800280db0d9c5bb4003865a0ca4001808f098201b454c80ef01d602540518a04812b1344262406d86520cb404784c119c6000c03d806d06520cb426084af17e217bc7a38233059e1edc4c184d1073901b6194832d011e1304001807d00de01b404a837506ee02ec04b8ec90c3a24c4508824304a2113c1fd4097865a0ca426080970147008c6c04097865213042b1409597e201ac3198381062e06c40918d07098a281401185f510f61d3433b814480db0ca4196808f0982338c5f8800300f608ac117823b1b02008c036809506de0c3418886d9140a256c4c18225005e0e6c1fd8a110ac5025619484c11a62357417a8d6d07020a6c38f8cbd031a345c07283470cfd023e001807b0652023c7a382330f6e0b5c26d8094811f0ca4001832d09b6025405187c7011e0d941ba8377012e18a438289310afe125417b40978652000c196807d09b6025408880a30486023c1bb802501660dd405d87c700f62b6c1378097116e0abc1ef83f9020e16441cf84111ec628140118d471abe340c6888d7d053e0e82051c329000601f426d80950bce01ec115822f01f60ddc1b7830d06221b6405d8111016a0abc017822507f20e9416a832d06522c040bd80a282530a5c38f40fb845601ec196832907020524157818b07e21464051c129140902562f3807b012a08ac035840a812b1dd400583f70945000e1948fdb0652000c124406b8ba20d42001c09506de0cb419482f504561b6403584c11aba31a468080a301f6000c68f40fb8192062c0c88d17197a020c0198afb053a0a5c6c18a491aa1028e0518d5c80d702541b786d906220c34115832d0652179c07d806b0236044401783a51ea6281401182ac8253008c52240fb8bce0254188830d04560d94196832900d6062c28c80fb0496187402a8111073208941fe8453140a008c1be40fb85ba092a035c0950bce0c44186822b06de136c035805b0eea002c2f083bb0a1901ae1158329049613bc0354095865209241948381065a04bc04a84c11ada357463480c90536028c0c58d170322020c7cf8cbc8147340463482f51f0a338c5dd80e302510256194806d01460ca41178215070202540c581911d760adc148409581460ca41c08633025e05dc125820b1ea212941dd88b70f6e03ec0c6895b012a35bc6af8c6b197e340c672829b0cc9028e1948633025e05dc11580a3049512be43d8937020a2772097c3290c66341c1c081a5025e03d4262801d029208ac125821b1ea2067c142809505ea35bc6a98ce5125a346224bc029003a086a24ac0231b2d11fe1e4810d0a45000e0018bea842f176c10b877488fb1814267876c88e3096c00444518bca114217dc32d05f511462f78f130466140c782874916ad110e15482f6870b17bc7898e130466140c3058f4e8147086c6368ed880d7086c051806a84c31894130838485af17bc16b43c789e20f1c3d243ab801a247413e8cdc84c309841d542fb85f60bda205c4a307ee1292200c29105260784083416f9e8e05ba1d5c5ed168d0e762ed80b31a0e13121bec9ff0db6280a1b4c3690f3d0d9e1bb8bb685a7046c16943518bb6177c5ab431b98520f3218cc95f0aae256217bc2f711620d8449042f786c615b2179c61307090b7602a821a85af240c0748f5e85ab16442284097845607f4121405b812e082c03d83cb0236016a167c02905ae08ac7af42af97de1ffa140c09b09ba2d94140819c8133137404c8b2283bb13745b2819d01d636944bf41d180ce05320e0c09b0af618ac57881cd06a207720a6c0f7029a07040e882af0e520b52157c2af1b6e06f416742d5829a07041e182d5039206f40a681c103a217ec3a2872314ea1be420284451b6e096c12685350e9e07cc5548e210ffa0df216ac14d03820f0c0a681d10bf61d1453a840516ca03f43918db704b609340f98aa907b610a2140c0eb1b4907060a681c103a20a0426e81c5037a15ec04d82931b6e07cc10581fd0bf61d143848c1908520f6c07e819f05aa06043b0845b0c45)) (q (ReplayFast.packedGroup 6 0x53c06b40519a860304028819518ca0fc469f8067153203a406b41b7819e01ac0dc80ad0d0e32ac34d817108a906560db8d3d00de065468d41b79a3604ce1fb8c65019e01ac0db40519a86014469e83f707d2350c63280cb1a7e01ac0c88cab0066295c3238e71011a2f2c20d8d41072e386c10c81df01ad01461308c6507e234fc6a3838d032232ac01f84230f3204e409986550eaa1b44028426180d606443ca8caa832b01ac0bfca4718c904ce72486f11a720344204411f823e27dc448411f8ab205fa073cd3f07de319206bc4ad19e503066a2806b1a8e12dc25c80f7111102ce1f6824680d709240358d43013b0fe46a2406b84fe34fc03280e701ae346c09b8b7f170206440c6819519b2343c0598c65027600d46798d45034a0274060811f026601ac13084a50981047e0d281370266047c00540c198ca032c0418b7f170203043908d3b1a720a6c80e40c180021c9c21b8d250c720a2469c8d0b1a6d027607380d71a3602cc6328d450196065413f8d3f00ca00045bf8b8109ca186c15c8d3d00a61c9c21b809d018234e414482bf11c234da15cc0e701ae346c0c68d0f032233640598c65027633cc0d2803504fe03940418d3f071a032c03a8afb0e2e122c3278295083a2a2434d877b1a82116422685871a9102ce07380d704fe351c68d8d3f00ca34e40c68d0f010606540c885a501660dfc69d829b016d02ce1218d3901a2336468780e516fe2e04059841b038109fe124826587e235120f0c13300ce002a0efc0e905a1076e69e817987ee351209cc0c516e60232073cd4501ce0bc469e40e79a8e32ac21180c51a72169422b86ef1ce21e6206bc0d718ca35141fb83f91a7a350c06780e7015a32aa07acd390d363992073c0f519e604dc09c8cd901ae31940248d4507ee34f41fc8d4307e234fc1c68067019e05e468780e7010601840e081718002106c04e8d471a72090c2d280b7050a05c20e0c0831a8e34e412185a5016e115c14d82970dde34ec69b8e1503c20a144b0826482f303ac090818f091a32ac098c423076503d609b8d0701ae319409b81311a8a036e06d83f11a7e01941fc8d431a8e03d468781b102f234ec667831307ee3e440cd861309ae17fc2604179810639cc69c413181d204dc06dc0671702002c09840d780de06c42cd80d7035a076a06bc06f03620702069c067024102f602f88e1057e3a9a056c4231e6a1e62055c3f11a7d02467538c64804b157c0bb85608003000469f80d31956024468d80d9004a035c6a0402581b2319401980251a861c5c0128d43015a106c2118f0d1a7902460408065004a350c04882db01b634e2048c1df004a350c69c82971a6e05e43778ee71ce202446a08391083e101a048c0251a8602f4055827f007a3494563826f012109fe20d84231a7a0e5c20941df9a9234e40408065004a350c05e829d03be30fc37640db8b4a351a069c0d3049103066328ffb1a490006060800081ab18bc52b40c181821bc437782bf1ce234e40128d4305360a5c69d80d519561e6469e875907d6319206acd37004a350c0698c651ff634941428dbe818300946a180db1a7100060128d43018232ac06980d51a72036c632805f1a3600946a180bd0dda00044aa81370b3600466838d0e8003017c37886ed057e0044000807282f3009406d8d42818300946a180bd0182346c06c8c651a7200cc03a864f0d36036e0bc8d4681af319401980251f76350a060c081004a350c06b80c10021035e0128d43017a1bb422a84231a7a0fa46a240c180be01f463240a982b233ca012c0d701b632ac63282b914ae351406e8d1b01ae32ac69c80a919b20fb401240a98c8e39c413f80c0804b34fc05484ad19e6053c01242b981b6319406e8d1b0152070609b859b027e009466c412f838204ba0eecad715aa186a097c1cd013615ec26a82b9025e0772192c4f7013610fc22983c6863310041c14317866e36ca182c4891dea00ba181c20d00110bee12d86eb1b6d0b763038cad1bb90b5e17d82d713960b74314830306e60dc42ba852685bb0b74181cb1d144d02662bd845b0132188a16eca3b05ae272c17d836506e20dcc16e8a33147220243ad8723060a09345908f9909e610141818a13005622e2182c67d05f50c0e22d81d885bb28ec16e899706ca019c4ac82c51472199c27b88090eb61c8c39e845d08f2101416b89cb0926284a12ec8090ebe18f458a8f3104ba17aa16bc35f05ad0bee47f836305ad0b7616b82dd06be272a16ec32906de019c75d86070016006c0c28a0485af019c4ac42d580ce10a2168c49f1b490ade4a4855712850ab6182867285470c644a9429f8c863ad2128c3ab05a108d6324802d202908be06381b6829b26640a6899083933cec0e480ba844b083423842118ab216142d384ab06d22f82105c33f0c39081e28181bf840e00220d0c0f71b3905ee07b8ef882df1df4039411b8532395202cc611060501462ab83b4804f06840ce80eb1531000e0e885ef03a2136c0b78027000612847c8811b1e8e08cc7b985e702f62902001c06703a2143c2eb86271e0e000a013c1d10466009c0b7854d1ee6113c11a839500b212042428499093a0f2c1f587bd037e136c12281fd030e014202cc1d1046605bc7b985e700b20e5452083eb0cdd05be2ed84db0e5a12941d48e04804f074401385db0786) (ReplayFast.packedGroup 6 0x2442c18ef9101221ec229829b01a23d4c61f84050dda329422e856908aa220c44084f308360f2472780db15da3dca072c06701ad036e25884b910b622042fc83c900121d140f986b500ce035c693836301fa210c7c88205042d035e06d885901ee216406b88570bea1d2c31e80d50b4e1adc42740d781ae036e351884e81af216406b88510666213a06bc5f303a2035c429842909ee06840f98eac81af216475a874b0c7a1d14391842909ee03dc6ce81f303a21d9c3b280d70b1209bc2b5824d19d62e2c42b82111099035e42c883903a2008c2fb87450e121c8c2148c1903e60ca41548ead109a094c42940d58b0610a2067c62b039a14a2066c373070d031629889288133097c04c40c18b0613742bd8324816711ec3ab40a98b060972053c0a7079e043204ec93f013a17944a480a901f203cc2bc88ae8153252426580a9013a00240c281e30a7a083a054c09d016602a205fc25f06e20d6a059c5770c0a17943c588d5030d02a604e878b11650276054893512a217e43a286931cbe027449540a981522522056c42901ee2fca054c93f015a02a40598605022612d400540b38bf21d14391893f12ae3d4c202878d085102a649f80a9015a002424084d30bce02cc2a185210f0102ce49f80ad121e247c185821f10ad02b64a881d1127e18ac30281c7011d02ae5ce81d0815303dc2fb87450e461c2421480a912a207441a9839281531ca43c58c72813b1c8c38480f708520d4c457826918e102462c18e60805b0f4c29c4021805a008410d406b8f120a8a029c0911bd60cfc312806b11b2082c2ff80530b9e3e8c4f1409193d601cc04881d113c502464f5806b11b20c0c035878b11b101ce4f580730122235c4d1409180d623642ba862906be24bc19187d31602064418c407393ce008c17a87f30fee27a42fb817b0b061d2c24a863d0536169c06883bf0d8e0db41af8067125d014e4f287f30fee27a42c2855700d6014c4f58ca117c20a7c3a58299159901ae0338f1680a727942ab858500ce126c497836506be09744f34051889e11241fd403b80761dc436940119a8a000601d8c65002200046a0806b07da0fa46a18d471a7a3ef407a864e807735141f880119a8a004468d80b3034a2e040aa81e0802b0d5472040118022350c0008d4100d600ec69f80151a7a02441328c64807700ec69e8015802a351201dc0011a8200446a1806b012200ec6324015802204cc6a1400f8f060f4435440018002346c00a8d43019e01ac0da800f1a7a35140358683057e3ef463280ab00d6003c69e8683057e3ef463280011a3600ee6a280510152027425680db19e500560008d1b002302b46a2400180a233640078d3d008635140008b7f170200446558015088a10b427183ed08ee34fc1fc8d4700a6352401d8fe480a716bc2d6861e807731940358fc0802b350c1248011195635141f88d3f00ca005406a8d3901a206340e08d0e802b35140088cab008e0fc469f8065031a343c041817080233514008801507f20302008cd45002233cc01d824707da351201dcd45002233cc0288cd900c202040078d3d008600046a180c5095a34fc2258a7307e20a546f38160801f003c655814b002900460788222801f0e5c6a2805119b201ac217805302f2319401a83f31a86032c03986470cd2003c1eb848d0972042c07180e5002233ca007c001085e18e43d8800f085e23a477b40158492014466c801501ca343c0718cf300fe341a00acd45002a31946a180c500a2336401d808900d605bc05f86f2802b0fdc6a18d3d0f321954335806b0f2a31940288cd90076351400a848f01aa042405587990caa1b4472486510846020403280cd071a1d541da862d03ea155c164882e81ab014466c80e301ca33cc3528d0e802b1e6432a866b018a00ec09880150215033621181388183014466c8d0f18ca039403581a314ad02fe323866906c60422056c0ad07f23192056c0bf0c961a1403580ac817f01444868cd8815b34e406681b2815312b404e8d0719e5027625680a91a8902467de8b310201014603580ad1956013c0c8818f1a36343c04180511a7a02446a180cf036a1a0c15f8fbd18ca35141f88d3f00ca06da048c0511a7a02b465581911a3601ac04e817e80a302b465581911a36014404883f518c9024603580c7036a1a0c34282bf01223a8c69240918e760a1469c88151a6d01460568cab0322346c0358d43019e06d434182bf012202b4655819100a20fdc27440ad815a31940608d1b017e01ac06a40c1839a0142056c1db015a030c69c40ad80a2351406083f9015a350a060c06b18ca1e546a184e301aa346a059c0d71a7d0146028806b0182106c059842d1956057469e803f01ce027463240e794ae02fc52d40c180a202cc222800108ee0304655806b1a8a0fe463286f304de34e413e82751a4a051469b40c18b3a0144059844502ba34f45bf8b81009e065c7c98191031e10d41378d1b0c36343c6a385af1a72020c6a480cd053a253c24880e68167057469e80c10166034c63280391a8201ac0a78cab14ae02fc2108a5a829f02cc6a280e9029e030403388e4816733cc6a280b300a10586632806b00ed0576028814b87e63512028c0511a89034e07480490296034a028cd4300a205740b08d1b18ca065469f83e91a7a01ac7de864b0d0a033c0dc419580a2)))) (q (q (q (ReplayFast.packedGroup 6 0x2e446ae8d31197a04a46a8401f803e3dfc72e805103a2338c7b688450ace22a2028c6031efe338c7b68108808f2b04561861a8083010430c86130c1a185c559861f0525010623485bf0c0601041478293008e05cc234848900a20e040c6814880a32a6c04a404188d2014429686030c2208544d7809f0dfe262407b83bd00f60f8c28f8ce31aba34c46808d750082018407180b507160f7436b8e71003205d40eb8cbd0512354205ac02f00562812028c60308d2046400fc4db01690036024823d0c0619cc00f800d0cfa03ba00fc23d1ea23b2400f400d847a0c740768673009208f4033823b0c060034764810f00a233946708cdf19ae09c447c405181f204246998d5f04e2354a006c0ed0ce6012411e80670476180c7bf800d00a203e400f8f5080a3005c65f8d5f1aa62fec1ab401f81ea08a411e8629028a2c0406c81a7017624c40288189003e142439f400d84a2338466f8cd7001a22c4061853681db03d40f58673009208f4033823b0c0606fc16f80ec81eb19cc024823d00ce08ec3018599070618cc7a880b519e203d405180ec81eb180c077cce301f23602076cf450212338a05ac4a7009a06ea024c23d016a2c0411e80b5140e26bc55980ed0092019c11d86030712182431580f505260a3c04d81e70ce616fc1578d5515320f5c077831503fe0c140b8ca0501ee046207ac0b5047a019c11d8389043a0e041b280f5056205c454c802904ce3d120b8c23b00920abc0f38f4481eb18ac30188f10c06028c0e881710c8222a205ac0ed0092019c11d86030cbe03640c880b501de1364090843d0692120c0c581bd005e08b411481e701760d741468051126203d40b881db11d503d61468549002e01ac08f819501e902d611e8067032203b411d80b503162a640c98029039e19cc33d85991ea20a343018ca703be028c2b141df82e20bdc0edc1d111e6232462f88f6839f11a40a4c603098a28141038148816b08f406c84db09420eec11d82df0d8203b403381910c0611a40c581bd016a08b411481e701760d74146873f1ea2164428c8417039e23c40e880f71af623d20e7c01706c601aa076c04900ce177c0f480ed160a012407680b50241071e3e1835883830a2c30f41b7867616ec1e641b586be02420d9c0670139068e033814a8343086c19482ce81f303f408f806700d6041407c80f7034206cc51684db0336341c0d141b381f2136c16b811f0aae066c6838a210347267425884fd07ea31720d0c0f70342073451641a185ae155c0e68a20832f18145024195832a15740928978832b049413b40f981f2073c4f881d10ab627b208fc11f112a222c0bfc55d05ad05e6082831a82e322ec0e888c082df10a407b8c1882c315c42f28d2881230004351800990de03dc004886702c21d2c31e87450e461c24048886d10de1da443584f70b0630642a08c9b02aa0f540eb8e28801305843a5863d0e8a1c8c048886d10de1da4004816f10d6160c58d817b0ad2169c06884ff181105be435809110da00240b0874b0c7a1d143918583163609cc2d4400990de10140008863078a132c26189950011024604882bd00010246048883c82c317dc437415d8dbe17020abc60505b905562ae85a6829f07f40f8414b813a257a0a2c619054d04e631d8eea826b008c2fb412786be0002060c103129603044a48adb044a250c09881d0820703044a4820b15b503062148adb026a250c27b8127129605142c180c10d961b5431e87c11bea15ec14189268183040c093894b026a250c37d80c1124e0ba472f805281832b6c093894b026a250c0a280c0824f04d44a1810315b617cc07b81270af607e209acadb02ae25140818adb0cfa0cb4126893d1295040e56d8103128604d44a581570cfa09644a2413595b6040c4a181338cfa08343fa4103921207444a581350c4a051456d826f0f461e9c49b85fd0266040c4a24135828a04d409c8926828b143c2ce82b71bd6251209ccadb08fa24da09ac2ef00a5049e4a58927026a049c21441358a1e252c011832915f22fdc04741279292008c2c1812682670ea425b843c824f13dc2fb83c10159044e75d836f065208541c0818d0525000600089b50226019c44e85bf044a0cfc4de400180ce245c0898127137a12fc19f80010935049e0e8811380ce22740938113136a0cc411289bc8227049c19889bd004604cc089834f19fe15fc6cb836503863cec4db81bd0ff504ce0938067122e07dc463813186521872093c127065a26f2093c9bb00460bd43e887d5137205ec2fb85830e96365c31e86348227019c5a541038a2a1c2439987071b2a16145868127103216a2000caab10ca258c0928365199e374c35e8ccd00a61cdc39f86251356120428c8f551e561cc405d838919962b3c67c82b119f6063408180010fc6325a086c5850ab62f82080c02300d603e408082d68213212c458810511bd0406082811e81f3008c4f840f586be23442a4886f024a25aa06fc0bb08b601f406f40f186c6212a073c0911095000e25884b9096e000c44440e586be039206dc32917ee002a048c36301c9000e25c84b10122221c00188810ae211fa001c4b9096203dc048888701b6000c44140db896212e444280f70bea1d143848c1903e61c8c3c68405026a21ec06b8c131f49024625884b9110a03dc2fc87431b2a1d1439187730ede) (ReplayFast.packedGroup 6 0x2ef406486170bca183c2f386150bd2046c7f0839717d203ec71180470dba3554327813700f1046e5de80c917c610ac08d8c0d17d1055e14c8227150105262f18666828b048c5de8a5917f22fd454286450dc23f94094cbe507da2fc2091c60f075d046e5f184331525046601c803716cd045e2c88bf8821f17942f18172821b16443338bf881eb3d9459f40f389a215ec04d840f07721102078c0d1014103be1b28b1c80030b2c00040ed83a225a2067ce4f03fd0296052835f0596242a052c9c3137e37044e040779d9e0e3c01c80770c8a029427f888c812b034404a40b98b0a155c27a82f5026a00b408681c3092a1d2c08d863d11263bfc06880b880270ccc067809c801f004c00740b7802602da073c0130b2d0396009847481bf004c24840d9802618da062c01315f5030e009879e8173004c38940b580263a5a00cc01300310296009862c813f004c7444097802630fa04ac0130fb5023e009870a8113004c717408789c2137c51f8bb2810b019c796408393660206033869880db01b40f7407d80661cba03dc93906be26b2038c10505cd01b61b1848680a3014413c827d173d01465ac827516b901362a282eb133500962ce852d004900fe033808e807718941c4804d00a200ec3fa828c8077180c01f8db30c3a08ec1fc842507e2164401d8a2500da35842d28d7e80db167c2d08d5a80a331442e985cd065a18940368382807f01344168c510ba6173419686031b6618941fb8d73070601b465f803f00a101b60d385e30c3e07040c6828904860ac473b40519abe09bc65f80510b32079c11d828c80a3004414c870c809b0cb46d986250e6a1d8c114824880570dc422f4015911218ac00a887f0d62039a00ac05110fe073426b802b01120674448801510e221e41d68067009a03f444c84f701ae061404882c7016500ae026801500ce355402b889110e221e41d681cd10fe00ac4728a990242328c62c803100e1013644c889109ee0054438804d00da21e41d6809110f2019c06b82c704c501b643f84811d09005603380d7002a096c078401580ce035c0da801501fa01360e68e3710fd00560f9862b00ce035c0728009002a013438886b9039a308c6938860802b0394004860701ce019c26a862b039a0052026c04d112222640f988711d1621e4028c00308d10136073804d0bca31ea026c0e501210056350809b1e35004e02681230e8a1c8c0098051069a01ec033801500da01347e481d0802b18a400a809f1d7d01ee026806700f6235c0e8880680f71e841af87ce80a3019c03d87450e461b9c0268051044a0582028c7b50d9e15e40438081010a1e2c3f78831084e15bc1d484fb00a101ee03d806706be01342f9814b06660d7c060407b8fbe0ccc000401380f61d14041804d03a2209c02681d100fa09bc3a280830d4e179400988d51035020e391872a80fb1d143918087010a2c6c041879080f71d14391807b157601f4041c36305a901f63a2872300f62aec3c8807d186e206a03ec7450e1201ec03e806d8e462aec036407d802601340118083010e0204180832301621f4c10181f31656145c25984f300fa34540c78cba80fb17bc2f48f23074600ba03dc0670e8a01ec03e842900f617941b186a7103603cc406407d8e460134042893d03961c54259407b904e01340438085102604d2036c6c30fb900563eb835f0f55004e0438081010a181c302834100262a3403d8aa080270d0412a86050c0e026c036801504da004c05c841480db0d046fb868c809b0134351806c80f736a40ab406d9066019c3dc806d06ca01340e6862b010e02141af87e106e60dc4590883708c637c2036cb1d009901466e484b2809b200c41186250bc6019c04f86c480970744025826f152a2b6a025c06700960744137818700460d8c16c871d0805012e2f983631d920d140a5404995a22af42d18ad8801b00347bd861d030d00861ba8b50801b04dc02480510096187400680211d59012e57f83f51dc1008602585ef0341003602480510c5200342d885b3042a1b8c1f78f42801b01240a280510c3a013431481370b1e1b8c2dc83f51dc20034121804b00423b241fc846f07de086c75982e30ba212842618170801b014409b83f900190146024862904923f6c11886e3168a16e45f38f50809301242368f51160218a42c681171f6218740d3852704920c3418881a704563ec412586150ae2008463681e5012e24c45088c3c809318a409b8049048600341fc85b90b66182c4d782150566069c00583788093013430e80491d923dfc0288137047618a4580806d0b7216cc305821500fa04b4005873e80db0fbc23080c51eba3d42028c2d701ee357c65f8d5318aa0a5c42a88cb11f61ab43558257112639c40528011047605d4699404d9b660cc408b86030c5216341fc85b90b6626bc10a873f025901266e3806c8083049c060401f9d1a0a4a006c629003e16e4305823b001a02c4005401f803e18a40de823d07060ac4508401f8c5200347408388801b0034024823d003e08c4020805107022acc4c4804d01bd014606c81bd0176013622d82ec8083007c02683b90092043c11e800d045a0144017846903060102028c469047a007c024804d021e0ee426e800d045a067c21783050083180c0b8401f801a012411e8067047608c411680411efe007c30c8215033e)) (q (ReplayFast.packedGroup 6 0x29547e5800716f600a400b80fd177a00f412285e70bc600542f480d70bca07cc5ec817705ce21d201ec16317a9005e03b8bd114aa001c5bd8fcb002e0cf45de40178052005c32586850c8a017c01e8aef1cb22f045de81b906f62ce201ecd07177a00f47c64029802e191c738864500be2ef40148abd027e2ce401ec37b17820a9404b4029826e17942f385e91aaa00a454780330f3202345e2841b00ad00a609b85e70bd223940c880e9167204f457740178bca179c2f482a1178a1e1c3ac80751d4a2d745478035026e2af45de804d1aaa026c02b4007800e01dc0148bd1007a03ec00b8271009e2eb200bc077002e3f2c00385e50bc600a4622803d01f61e1c32686af04722f442f386150bd203d4149828f0ce604ac1978101180e2b4432b8191169100f603b8bed0053005c003803d0116032c014804f865219ca014c051021a00a419e85e50bc6179c2f4811f01f22ad40c8804f02422cbc074813d15c500a607b85e90bca178c03585e703ee28d42d28029065e0c24080810b023d00a607b85e30bca17a403581f7146a16942cf8bdd056608dc014833d0bca178c2f385e901f2239455e410d97b22dc41388bb48197022c01e8077002e3f2c0038615065219cc14780f517b22dc40658bb482172af45778191027a2ce207ac5e50bc603dc47c40cb8f0e0a5c32686af1f89022e01e8007002e01dc7e58bbd16c209ec3c3864d0d5e2ef41618bbd0b46045a01ec00704722fd407b85e30219005e00b823914b1005e0038a7101ee178c2f28a5500ee29ac2d28a35106a17a403580d10c2a292c38781f7051e19cc0958a5d05360222003c00714e201dc00b803d000e14b430a8c4501ea314c2a38c2d07fa2fd411c808a802f00f400380770196005c2a38c4518a603d607a8b7104722fd207ac0370b460a7413d8cb4802f01dc0658fcb045a00f4003852d0bca17a46168ec707fa15fc1d48c6d15122dc401b8a810c8a191c37086891c4630ec7df8dc7176a005c34e8b7d03f5032e0038a7081170a4c5b88fbf006e2a0461d89cf1c9900f65ec8007807a001c11c8bbc807b00f40038a5500ee2f442968b5d1ff619341198695023100f60038a5500ee2f44065852d0c2a167c5ee854717920ff401e823916ba3fec01b8647152239c45e68fbf151e0a4c6e38051011500f65de80078a5a01dc07a80070b421694624854700ee309c1fe8fcb01f600dc3c38a910c8e30d4738844d1f7e2a8c01e841b1e19001e07a852d00ee08cc085829d023608e408c8fcb0a5a1c6434f86e10c9e01d43c3800716ea3b042a38b688237042c14e852d01ea01dc1198bed02362fe438c869f0a8e1b843278be51fee001c760410b8a5a03d403b82330215046e296811882173f2c08581198ac207442af410b8d9a3ada07dcb6d04722fb207ac2330bc617a403b8a6b0b4a052c068852d043a179407a81d10abe264436685f90d5a1d0c35d86f70ea503d6537807714d616942f285e30c2a17a42b08a350e321b8452c82391496046438783e90526298c7df8e2314cd01de0858a6f021601dc5ea40938aae05fa03bc0770236024c06480f500ea193434a86af02160ffc5b78c1b0a2603ec09d81450b421dac62741458bca178c51a81d3004619cc5d8413b8a5a20042af85a1189d046e0858e0b1872042c5378bd500ee2dbc01b8a810c8a1b841f38c2b01f603d41c88741174214b408d8c4e8233292c2898a60821703ec4ba810a80a301445478a8304e22a2a085c3ed01f603d403b85e50b8e170c2f185e70c2a17a42a5824b0232042c149828f0ce6312c095810106122c440c784c1032206ba085c07701ea0fb407d85c30b8e152c2f285e301ee371c08541198bc6179430a82ab051e03dc085c8f902922f745ba8271177103ee03b824481eb3134538807707e6024c5ec8a810c8a1b8407a83ed185a0fcc60f838d0bc6179c1ee84ad161206b407d82b508be13040ad8bf481f706b429685cb01d60ac41878b990ce639da07ac07714e22f645b88c0f019200dc062c29b0189024e08c8a61008a292a03bc0fb00ee08e42e185c707ce15442f1809305ae1644075cb891fc5024e07d80770472170c2e383e70aa203dc2c88c2d14e22f645cb8c531f8603243c2407782e203ec07a807703e6171c2e185e30126298c11c855101d6293a049c093182a07cc2e385c30bc608e42a88b8701d7042c071c53305ad024e0f986170bca178c2f385e9028a08e407c806b02160b5c09d8545009a03ac137809301c504ee5658533156d042e3ae85e90bca178c03580f905cd038e2e585e305ae2e2422481c701c62f242998b7a81c717942f180c9150a193435782c30aae271203bc0f501f617942f383ed14de2f5460d80c9150a1934357807715a608e40268b9304de0a6415d407797aa2a1432386690072017c2f285e30bd203e42968157160e04ec071801501ae042c0118177091e01dc42e415797aa185c11c851f17260bd40ab4171867a03ea07ac0f507da313207ac0fb14e20ffc5ec8c1f185a00e41c681711612056c11c80f50c8e2a0207acbd9019230b430b85c70b86179c2f48551172e38446298173176a1f343ce82f501c2198407a417388923a3a0b8c4ad185905162e385c3174903ee0a28a5917c609245fa83e717ca03ec296852f17f2046e22482b30b2903ee5f183e717ca) (ReplayFast.packedGroup 6 0x8f42a680f8802f001400c823f002d0066003800507e23b1c0ac86170bca183c2f185e70c2a2fd407c80d3008d005e00283f107ee001c00c801718a50066003800507e23b1c1fb83f902b217942f185e701f208f406980eb00922ad40578ac8802f00146168c1f16e208f438d8b96801f001400783f9000a003c58383ef0065003e0078017000e00141fb83f1182a30b45e48c3115fa309c2d0829d00c2034405a8423016e2a7200bc00f000e183c30a85b50b86001430b85c70b9617246278bd5160e139c6208c2b053a01842d180d114060c1c1f580b50836033a007c00f095a2c1a007c0050bc6179c1fb8017098205a40074017800a0fdc307861709da003c1ec80071d8e00142f1823d01d60b5c2fc874d0cee005c01e400f800e2fe45f68bf517c62ef414e80d101bd001e0028007047e0014010860f0c2a0fe42dc83f707e2001c0b48019001e185c2f285c70b86178c2f385e9022a03e45ec8b71004a04240868e9104fa10e47bf8aa6804b0014010860f0c2a0fe42dc80190bca178c00381690b8e0fdc2e183f1022a03e45ec823d172e0a646168c1f071a010c62280d116e20a3c37c8e91009e107461d4021989a003c0038005004a08f40104025801e00141f783eb0c1e18542dc85e50bc62f540128b6e8033003c00380050bca183c2f18615047a00645ea8b6f189a00841f783eb0b7200966208c1b0b4a144c51a4021972631342e385c30bc630ac2a880e28033001c00c85e70bc6130400283f9039a183c6f84019800a05a4012400f800e003c2bf85b701ee001411f823d189a2f645b88b9707ee0fe41f8829b00c6075460f8c45185a01140688095071a027c6fe80191d0639540708b0905ea054200bc00507ee00140b281b100de17942e385c30c1e178c30a83f907e216e408a80f9028e047a007c007000a178c2f3800f002e00842f380050c2e17a42e48031004e2b4c0c784c5189a008c087402582be2b4a00bc00f0bce001c00285e3002e00860b484c0802f185c07e819b001e005c00283ef189a008c5cc8036802f1794307861517aa31042dc8c4d0b4a008c0e88a1e801f001430b860f09da0fe42754007800a178c2f3800717e201fc260400797ea2ef40918bed000e00142f285e30b4a003c1f883f717ca2f8c1a5801104762d8428980f71469003e0918a2e800f18543a840058042005c0038005001e178c2f386590c2a183c2d883ed0b3a04dc0ad8167005200d403c864b0c9a1abc34a802500722bf45a1878318020ad450881ab08d62c7a01cc0790c9a1abc15f80c900be041c2568ae715be1e0c4708af7055a2baa01ac03d185900a65e484ad15dd003e01c8029000e00142338021002e017c2ce85e50bce17a45ea8c0b1856032414d80970c8a0ffc626865b00f2041c03a800f026e2e4c01a84ad169a36940a98aac807b12b458440398052001c00284730c1e18542d88663006f2c1c019c4ad185500a600b8007000a0f9c01480331836185430785b1056a1184239812d142206ac5ea80390c2a183c2d88a850c8a19b45838b4d164e04f418f80e505ea08d45c940338066302a014c0050c2a183c00385b108e6198c002859d000e005c23986150c1e16c401483e708c200cc5fe8bc1167a032454281a50c9a07243578295058100ce0038017006600e45ea80c9018900ce1f38c1a80530f9c60d8bd5150a198c3268db91815008600380050052281c0e28461140e0374307838300422ea2014caf3000e12b4094401794de005c521800707da12b45314017800e00142f185e7002e1964537401794b2056c53740079f9e0016002833d006d00160028077007a3f2c00b8007006600a401a80750c9a1abc2f4804d0b4a2d3c5cb813f05323f1c06b404d9d322d22014c033006e001403b803d1f96005c2f385e9005201345a48ad1178e03a47558b02809b185c2f2860f0bce18542f485a5169e07745e3804d1e3603a41428b09176a04f405e403380ee00cc2f185e7039a13046204033802e00142d28077007a3f2c00386170c1e18545cb80330c8a1d6403a8aa7006a06440ee4033853200ca01bc077007a3f2c00b800700220a6430b860f0c2a281c01986450eb201d454980350322011a019c05f012d00c6307816c800b001450380050bc617a40a58077007a3f2c00b80070bca183c2f3803105320ca419e8387058205341b286ad058a0afc3c38075006a00e469386b30d760bf47548b2f15622d046aa804d05023f82018cfcb171e2ccc19e803100ea12a432740318bca179c2f48031006a00e40198037156e2e1c5438b550242063c0268b250cb5001603b803d1f96005c00385e50bc617a4028832906f60534035826f000a2e0c14d82c10d5a0afc3ac8075006a0152002c5e50bd20a6416086ad057e224c3c3875900ea001401a8057156a2b1424b82f90cc22ab2035cfcb00be0b0c35686a9057e1d6403a803500aa0a6404b40578cbe064453d8199152d01565438191156d014603b803d1f96005c003824100220a640288137146101462f185e90296185c307861500a2011c01a83630e5d01462f285e70bd201540908497032209bc03e8a92807b178c2f4803d0296005c0038a4f0532018c03b8a6b01a20d8c044404f83aa018c2f385e905ca248c06b80ff01b100f600b807714d616945384029800e091200bc07717a2))) (q (q (ReplayFast.packedGroup 6 0x19c58e83650b6e15fc3bc823911b6153c1f0813905b1005e00e83330412005a00ec00d00060074761401b8652006a00ec00d003e007402e80030c7e1e4a011c067000625a200ec00d003e000c61b85aa802701fc0e2833d02d607b4110801d0025007e0068003030e16aa008c067030e0b62006c00d0022019c04e84290b06005e07785b6802300340058003001a0ccc033896915f207340128339000d003603380c0801310a41b181871199001631485710052001a001c03103a2000c2878b5f007d000e0e88011026a1d1434987090046000c0db83ad035203f417287d30159000e00b8009026a1d1438480230006003400f81f3000a30641438b8b133d007e09a874b0c7a008c1378113133e26843e580e6800b000c01181350e8a1c2400b81f31832267c00289d4802f000c0048011026a1d143848023002e007c0f9835f02de06a4006820306020b3401181350e8a1c240f9851709e6276c05c89d90bde009c003401f81621b0a00bc009026a1d2c31e87450e12008c006826f183207cc058835f1d5a027400b80e6802300342f9800b00e50026098800c8007000c0068da1001a00440e881350e8a026c011857b01fa344c1ed40038022074409a874500460034001800901fa00cc1ed400989ba026c0cf817d0302026c2bd8db7003e0262001c00d000600440e881350e8a0d7c3918709004617cc0048353006a0f6c08289a6806b0034019c1f304b5005e03180650a761eb2008c06703a204d43a28709001a096c0f9816e801b00440e8800d002e019c46b84310851005e03389f9001b074401181350e8a1c2460c81f301620044194800d0156012c00acaf91085004601981d100ce004400a8b531bc90056033801103a204d43a2801500661c8c5ca8ea1049a2e2c6f2401580662404008c03303a2143c0088017006e2d4c466401183a2008c09a874b0c7a00540088f0a802b00cc0e881350e8a1c24011850f0a5a2cac00a8016802300441af8034806f0d7c008403583a20ca401981350e8a1c8c3848023006a006c4668c190a823f640bd401b86de006c15440358066074403381350e9618f4011890716a61dfc07388cc802307441948067006602e4455823316a6004444f842903a204d43a5863d0e8a1c8c01182f51e161504078817a80670d8c019803500ce035201ac363036500ce1b185f30346019c0e881350e9618f464d815501a21d141b187230e1210a40b78add1f2d00c63028006801707343158e6909ae18ac0e68b0f00ce0af470c80310fb2002c0978b1d0dca0914158845f13122b84003403188d20fe4372402f8c5215d4014400b80163c6a002c00510d100b60028086805300143624027800a260a012c0051ddd002e0028a3e80073c2400380250f1e12c40c383c3099a04740018c9f0016009a001c78f0962002c03380a70006026c0c3802781da3ca2001c0a7001617c43c7800300ce0f0c26684b104d600940c384ef004e146402c843b031610141c383651e5217e40e887450e861c8c35d80a4804f00141e184cd02220b4c3c784810c0a0fe47a98245081e372c0174025813615ec1e184cd01e60b4c088801f005d002e1e18f0700160086011806701b5002e1e18f0705d21ca403381970015005627d81350e9618f417a893d0b02294c53b81d7005a034400a401791f6240405c88f4802b02843294013a0220bca003c00700260e9c1968603097e12ec003887b00a625ec00a89ff00ce030400b84fb1401005e23d815d1c59005618b80c1024e04cc0c34013800e1a8c0338007020600544bd80070c0612dc25f8013058a21ec4ee81251c5a041423d8ccd0dea19d435e86310282050c6e982ff09f213d4063836b011d005619680068027001c30184bb13f9001e0338013002a01ec00381d106521de403380c1024e00563038067000e00540e8836f0656002a00ac00701ee005400983b11b2e0d9458e89fc802b004c0038015000e2d4c0e88013141203dc4be8607002d00662fb87431b2a1d2c31e8018802f09bc00385f70e8636543a5863d0026201400b857514160066404817b1e160dac0614017800a23544fe401580ce2d4c0e888e28027001c1128067002601b40b08f028027001c1128067000e03dc0368187064218ac009880f1de5001e002808500ce250400381f3002a28642ba828f05260d7c4d986290c0e097c30f80cd0a4d00560038017141a019c4a081f3010a0054289851101263ab44c282c506be26cc0a782e5010a02cc4f0805b055e12c4502401580ce25046318017141a0d0c50b80a906ca2c745024007940a18ac003816d0029001e50b80671282005c506800713a600644f08f5902f100662238a04802f019c00280850af221cc30388d51409001e00c89b3000e286400b82fb19fd006600280071dde286200bc36111d5001e0038a0d0f160212003c0811366001c30880170e46285c13484f71f32026c1268290802f021404d857b052215ec04d80170126137412680191366097c50b84f71f321c943748021001e0cd2010c57b01360ea4689851a80330d0c17d8af50a9e36ec0ec83e714e9005e0418733002e026c0424017802e001c30884dd087e285a00bc4531e16285a007c1bd1989001e00285071b462832002c0070c1e18542d8800f000e00142f285c70b86178c2f38017189a01fc0698bf115a6) (ReplayFast.packedGroup 4 0x640038365002a02fc00184051c9e316c76a8001002e17442ed854a800f004c00a83590bbe001a00bc013000d003e26e809b001e005405f88ad0176005c00cc01500260062008cb1d0dca18ac00d80110055006e351800b00ce0012003c4c5000d00662638006802f10340034015830a001a009c4d1000d00460de80cc801b002c0604009805e001a000c00105ad001600082f680070004001800b1455000e03386210003001400086c9000d00060028003000214ac0114003849e00060018009044a003400585f90e861aec4408003185e00044c3400d8012001419e807f00d100260108b0f002500160028225002a000c00480110bf21d1400b800d1101005e0088052801b1a4c0068ed308f22c5c00340158022004e03380408023002c0024009867a071407b813700fe31ac1178d20800b004400e8005014607cc00682c5002e019c1b1835f0bf201c43a186bb19fa03dc0048019002a31ca002c0f70026005c0c38135001a0d7c00b806700120d8c3a5863d003a1dfc00280e718e5004600b801080270034762801d014607cc006836300e20b9c41d80fd0025005e00b801d001a0d7c1b180f7066618ac00f801b119e23b4466401f8c56028c0f9821309ae07341c384690dca0b9c07e8a7f033639bc0164017803a005c10382130402)) (q (ReplayFast.packedGroup 2 0x419680010076001403382d9000200ec003835f0012071400380670122000c3404009905a0002003c00100ce1a8c06040059e120002001c001024a0b143128105199a19d435e8141155e0bf2000c00300ce0014004800700160004093400785c2001a004c0670019001e00280038022061c000c00f0012) (ReplayFast.packedGroup 0 0x419f80010076000c19080088007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28478 : (runProg 6 (evenMask 217) (s28478,get4 s28478 0) p28478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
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
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h47 h63 h64 h69 h78 h84 h88 h96 h100 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u48 := (R u63 (R u47 (R u43 Z2407 43) 47) 63)
  have u45 := (R u63 (R u47 (R u43 Z2413 43) 47) 63)
  have u39 := (R u63 (R u47 (R u43 Z2418 43) 47) 63)
  have u15 := (R u63 (R u47 (R u43 Z2420 43) 47) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s28478 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4622 u45 45) u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),(R (R (R Z5819 u45 45) u48 48) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6574,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z3120⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4883 u48 48),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1093 30),Z6044,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2115 121),Z6892,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3469⟩,⟨⟨Z450,(R Z5307 u117 117),Z450,Z450⟩,⟨(R (R Z1366 u28 28) u59 59),Z6212,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨Z2530,(R (R Z7253 u28 28) u44 44),Z2530,Z2530⟩,Z3756⟩,⟨⟨(R u78 Z631 78),(R (R Z5484 u45 45) u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),(R Z6412 u28 28),(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨Z2826,(R (R (R Z7764 u28 28) u44 44) u116 116),Z2826,Z2826⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4666 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R Z5841 u48 48),Z935,Z935⟩,⟨Z1931,(R Z6624 u116 116),Z1931,Z1931⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z303 7),Z5197,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1143 7),Z6080,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,Z6931,Z2183,Z2183⟩,Z3524⟩,⟨⟨Z490,Z5338,Z490,Z490⟩,⟨Z1393,Z6268,Z1393,Z1393⟩,⟨Z2605,(R (R Z7451 u28 28) u116 116),Z2605,Z2605⟩,Z3801⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5539,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1701 65),(R Z6452 u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2885,(R Z4283 u45 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4776 u45 45),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5960,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1975,(R Z6674 u44 44),Z1975,Z1975⟩,Z3339⟩,⟨⟨(R u7 Z336 7),Z5220,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z6130 u28 28),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2291 u107 107),Z7003,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3579⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5395 u45 45),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1440 84),Z6318,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2655,(R Z7591 u28 28),Z2655,Z2655⟩,Z3854⟩,⟨⟨(R u96 Z794 96),(R Z5573 u117 117),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1746,(R Z6498 u88 88),Z1746,Z1746⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R Z4342 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4811,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,Z5998,Z1054,Z1054⟩,⟨(R u100 Z2062 100),(R Z6762 u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3386⟩,⟨⟨Z387,(R (R Z5285 u45 45) u48 48),Z387,Z387⟩,⟨Z1288,Z6176,Z1288,Z1288⟩,⟨Z2497,(R (R Z7118 u28 28) u88 88),Z2497,Z2497⟩,Z3666⟩,⟨⟨Z587,(R Z5423 u45 45),Z587,Z587⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6362 u28 28),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2691 u20 20) u36 36),(R (R Z7696 u28 28) u88 88),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,(R Z3947 u48 48)⟩,⟨⟨(R u65 Z843 65),(R Z5766 u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1794 100),(R Z6536 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2964 121),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4631 u45 45),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z901 84),(R (R Z5824 u45 45) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1895 u39 39) u45 45),Z6584,(R (R Z1895 u39 39) u45 45),(R (R Z1895 u39 39) u45 45)⟩,(R u126 Z3195 126)⟩,⟨⟨Z247,(R Z4887 u48 48),Z247,Z247⟩,⟨Z1112,Z6052,Z1112,Z1112⟩,⟨(R u121 Z2128 121),Z6896,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3489⟩,⟨⟨(R Z461 u14 14),(R Z5320 u48 48),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1375,(R Z6226 u116 116),Z1375,Z1375⟩,⟨(R u121 Z2547 121),Z7277,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩,⟨⟨(R Z651 u69 69),(R (R Z5490 u48 48) u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),Z6422,(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R u63 Z2836 63),(R (R Z7838 u44 44) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4223 u45 45)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z944 84),(R (R Z5847 u48 48) u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6636,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u71 Z320 71),Z5202,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z6096 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u47 (R u43 Z2200 43) 47),(R Z6957 u116 116),(R u47 (R u43 Z2200 43) 47),(R u47 (R u43 Z2200 43) 47)⟩,Z3545⟩,⟨⟨(R Z514 u15 15),(R Z5369 u117 117),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z6280 u44 44),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2611,(R Z7508 u44 44),Z2611,Z2611⟩,Z3808⟩,⟨⟨(R u71 Z742 71),Z5548,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,Z6468,Z1712,Z1712⟩,(R (R Z2900 u54 54) u64 64),Z4290⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4781,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5972,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u71 Z2013 71),Z6686,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3353⟩,⟨⟨(R u7 Z340 7),Z5229,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),Z6138,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2346,(R (R Z7032 u44 44) u116 116),Z2346,Z2346⟩,Z3611⟩,⟨⟨Z573,(R Z5400 u48 48),Z573,Z573⟩,⟨(R u30 Z1455 30),Z6330,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2659,(R Z7596 u28 28),Z2659,Z2659⟩,Z3861⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5578,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u100 Z1752 100),(R Z6506 u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2952 121),Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u69 69) u117 117),Z6008,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u100 Z2069 100),(R (R Z6844 u28 28) u44 44),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3413⟩,⟨⟨(R u65 Z415 65),(R Z5289 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,Z6184,Z1322,Z1322⟩,⟨(R Z2502 u111 111),(R Z7198 u44 44),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3675⟩,⟨⟨Z592,Z5428,Z592,Z592⟩,⟨(R u63 Z1568 63),Z6374,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z7728 u44 44) u88 88) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3993⟩,⟨⟨(R u65 Z851 65),(R Z5771 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1846 100),(R Z6546 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u126 (R u121 Z2998 121) 126),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4650 u48 48),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),(R Z5829 u45 45),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1908,(R Z6596 u116 116),Z1908,Z1908⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z271 u14 14),Z4892,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z6060 u88 88),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6903,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R u78 Z473 78),Z5329,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1385,Z6240,Z1385,Z1385⟩,⟨Z2564,(R Z7341 u116 116),Z2564,Z2564⟩,Z3783⟩,⟨⟨(R u78 Z689 78),Z5496,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1672 1),Z6432,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2872 u117 117) u127 127),(R Z4239 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4711 u117 117),Z35,Z35⟩,⟨(R u84 Z950 84),Z5854,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1960,Z6650,Z1960,Z1960⟩,Z3319⟩,⟨⟨(R u71 Z328 71),Z5206,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z6110,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2279 100),(R Z6978 u44 44),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3551⟩,⟨⟨(R Z543 u107 107),Z5377,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1429 84),Z6296,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2620,(R (R Z7527 u28 28) u44 44),Z2620,Z2620⟩,Z3826⟩,⟨⟨Z758,(R Z5563 u45 45),Z758,Z758⟩,⟨Z1732,(R Z6478 u44 44),Z1732,Z1732⟩,(R (R Z2926 u88 88) u116 116),Z4295⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,Z5980,Z1027,Z1027⟩,⟨(R Z2024 u111 111),(R Z6700 u44 44),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3372⟩,⟨⟨(R u7 Z344 7),Z5233,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),Z6150,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7078 u44 44),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3635⟩,⟨⟨Z577,Z5405,Z577,Z577⟩,⟨Z1484,(R Z6344 u116 116),Z1484,Z1484⟩,⟨(R Z2663 u116 116),(R (R Z7648 u28 28) u44 44),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3866⟩,⟨⟨(R u96 Z803 96),Z5714,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1756,(R Z6514 u88 88),Z1756,Z1756⟩,(R u121 Z2956 121),(R Z4393 u48 48)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4857,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1077,(R Z6022 u116 116),Z1077,Z1077⟩,⟨(R u100 Z2074 100),Z6884,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3427⟩,⟨⟨(R u65 Z424 65),(R Z5296 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1339 u94 94),(R Z6192 u88 88),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2506,(R Z7213 u116 116),Z2506,Z2506⟩,Z3691⟩,⟨⟨Z598,(R Z5460 u117 117),Z598,Z598⟩,⟨(R u96 Z1581 96),(R Z6394 u116 116),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2809 126),(R (R Z7744 u28 28) u44 44),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4022 u48 48)⟩,⟨⟨Z859,Z5777,Z859,Z859⟩,⟨(R u100 Z1853 100),(R (R Z6554 u28 28) u44 44),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R Z3069 u107 107) u127 127),Z4547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4658 u48 48) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,(R Z5835 u45 45),Z910,Z910⟩,⟨(R (R Z1923 u69 69) u117 117),Z6612,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u78 Z291 78),(R Z4899 u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1135 7),Z6068,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,(R Z6913 u44 44),Z2164,Z2164⟩,Z3517⟩,⟨⟨(R u78 Z483 78),Z5334,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1389,(R Z6256 u28 28),Z1389,Z1389⟩,⟨(R Z2584 u58 58),(R (R Z7360 u28 28) u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3793⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5506,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1694 65),(R Z6444 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2876 u127 127),Z4271⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4768,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z998 84),(R Z5864 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1971,(R Z6658 u44 44),Z1971,Z1971⟩,Z3326⟩,⟨⟨(R u71 Z332 71),(R Z5215 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1198,Z6120,Z1198,Z1198⟩,⟨(R u100 Z2283 100),(R (R Z6990 u88 88) u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3570⟩,⟨⟨Z547,(R Z5391 u45 45),Z547,Z547⟩,⟨(R u84 Z1434 84),(R Z6306 u88 88),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2635 u59 59),(R (R Z7578 u28 28) u88 88),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3830⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z5568 u48 48) u117 117),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u100 Z1739 100),Z6490,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R Z2930 u88 88) u116 116),Z4307⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R Z5990 u28 28),Z1044,Z1044⟩,⟨(R (R (R Z2055 u36 36) u39 39) u48 48),Z6723,(R (R (R Z2055 u36 36) u39 39) u48 48),(R (R (R Z2055 u36 36) u39 39) u48 48)⟩,Z3380⟩,⟨⟨(R u71 Z365 71),(R Z5270 u48 48),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z6166,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2391 126),(R Z7097 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3645⟩,⟨⟨Z581,Z5410,Z581,Z581⟩,⟨(R Z1496 u94 94),Z6354,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2668,(R Z7687 u116 116),Z2668,Z2668⟩,Z3881⟩,⟨⟨(R u1 Z823 1),(R Z5743 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R (R Z6526 u88 88) u116 116),Z1765,Z1765⟩,(R u121 Z2960 121),Z4403⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4866,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1082,Z6032,Z1082,Z1082⟩,⟨Z2083,Z6888,Z2083,Z2083⟩,Z3441⟩,⟨⟨(R u65 Z431 65),Z5301,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z6200,Z1358,Z1358⟩,⟨(R u57 Z2516 57),(R Z7228 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3710⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u45 45),Z5470,(R (R (R Z623 u14 14) u15 15) u45 45),(R (R (R Z623 u14 14) u15 15) u45 45)⟩,⟨(R Z1605 u127 127),Z6404,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2816 126),(R Z7753 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4038⟩,⟨⟨Z884,(R Z5783 u117 117),Z884,Z884⟩,⟨(R u100 Z1862 100),(R Z6566 u28 28),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z4571⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4623 u45 45) u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R (R Z5820 u45 45) u48 48),Z895,Z895⟩,⟨(R (R u100 Z1870 100) u116 116),Z6576,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4884 u48 48),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1099 u54 54),Z6046,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2117 121),Z6893,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3471⟩,⟨⟨Z454,(R Z5308 u117 117),Z454,Z454⟩,⟨Z1369,Z6214,Z1369,Z1369⟩,⟨(R u121 Z2535 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3763⟩,⟨⟨(R u78 Z632 78),(R Z5485 u45 45),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z6414,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u63 Z2827 63),(R (R Z7765 u28 28) u44 44),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4667 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R (R Z5843 u48 48) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1937,Z6628,Z1937,Z1937⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z309 7),Z5198,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),Z6082,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,Z6938,Z2185,Z2185⟩,Z3527⟩,⟨⟨Z493,Z5363,Z493,Z493⟩,⟨(R u96 Z1421 96),Z6272,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2607 u116 116),Z7473,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3803⟩,⟨⟨(R u71 Z733 71),(R Z5544 u48 48),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R Z6456 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2888,(R Z4285 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4777 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5962,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z1976,(R Z6676 u44 44),Z1976,Z1976⟩,Z3341⟩,⟨⟨(R u7 Z337 7),Z5225,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z6132 u28 28),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2342 u111 111),Z7016,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3591⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5397 u48 48),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1447,Z6322,Z1447,Z1447⟩,⟨Z2656,(R Z7592 u28 28),Z2656,Z2656⟩,Z3858⟩,⟨⟨(R u78 Z795 78),Z5574,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u100 Z1749 100),(R Z6500 u88 88),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2949 121),Z4346⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4818 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,Z6002,Z1060,Z1060⟩,⟨Z2064,(R Z6789 u44 44),Z2064,Z2064⟩,Z3388⟩,⟨⟨(R u1 Z389 1),(R Z5286 u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1294 30),Z6178,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2498,(R (R Z7133 u28 28) u44 44),Z2498,Z2498⟩,Z3668⟩,⟨⟨Z588,(R Z5424 u48 48),Z588,Z588⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6364 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2732,(R (R Z7716 u88 88) u116 116),Z2732,Z2732⟩,Z3983⟩,⟨⟨(R u65 Z845 65),(R Z5768 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1797 100),(R Z6538 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u126 (R u121 Z2992 121) 126),Z4515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4633 u45 45) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z902 84),(R Z5825 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1897 u39 39) u45 45),(R Z6586 u44 44),(R (R Z1897 u39 39) u45 45),(R (R Z1897 u39 39) u45 45)⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z268 u14 14),Z4889,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1121,Z6054,Z1121,Z1121⟩,⟨(R Z2131 u107 107),(R Z6897 u44 44),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3491⟩,⟨⟨(R Z462 u14 14),Z5321,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1376,(R Z6228 u116 116),Z1376,Z1376⟩,⟨(R u121 Z2548 121),(R Z7285 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3778⟩,⟨⟨(R u78 Z679 78),(R Z5491 u48 48),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1659,Z6424,Z1659,Z1659⟩,⟨(R Z2848 u39 39),(R (R Z7844 u44 44) u116 116),(R Z2848 u39 39),(R Z2848 u39 39)⟩,(R Z4227 u48 48)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4695 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),(R (R Z5848 u48 48) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1951,(R Z6638 u44 44),Z1951,Z1951⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u71 Z321 71),Z5203,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z6100,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u47 (R u43 Z2202 43) 47),(R Z6961 u28 28),(R u47 (R u43 Z2202 43) 47),(R u47 (R u43 Z2202 43) 47)⟩,Z3546⟩,⟨⟨Z525,Z5370,Z525,Z525⟩,⟨(R u96 Z1426 96),(R Z6288 u116 116),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2612 u116 116),(R Z7510 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3809⟩,⟨⟨(R u71 Z745 71),(R (R Z5559 u45 45) u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,Z6472,Z1718,Z1718⟩,(R (R Z2904 u54 54) u64 64),Z4291⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4782,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5974,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u71 Z2016 71),Z6688,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3355⟩,⟨⟨(R u7 Z341 7),Z5230,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),Z6142,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),(R Z7043 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3613⟩,⟨⟨Z574,(R Z5401 u48 48),Z574,Z574⟩,⟨Z1458,Z6332,Z1458,Z1458⟩,⟨(R Z2660 u116 116),(R Z7614 u44 44),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3862⟩,⟨⟨(R u78 Z799 78),Z5579,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1753 100),(R Z6508 u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2953 121),Z4377⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4822 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6010,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2071,(R (R Z6846 u28 28) u116 116),Z2071,Z2071⟩,Z3415⟩,⟨⟨(R u65 Z418 65),(R Z5290 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z6186,Z1328,Z1328⟩,⟨(R Z2503 u111 111),(R Z7200 u116 116),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3677⟩,⟨⟨Z593,Z5429,Z593,Z593⟩,⟨(R u63 Z1571 63),Z6380,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7729 u44 44) u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4007⟩,⟨⟨(R u65 Z853 65),(R Z5772 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1848 100),(R Z6548 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u121 Z3046 121),Z4535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4651 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z5830 u45 45),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6600,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u78 Z287 78),(R Z4894 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z6062 u28 28),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6905,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3503⟩,⟨⟨Z476,Z5330,Z476,Z476⟩,⟨Z1386,Z6244,Z1386,Z1386⟩,⟨Z2576,(R (R Z7351 u88 88) u116 116),Z2576,Z2576⟩,Z3784⟩,⟨⟨(R u78 Z691 78),(R Z5499 u117 117),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u1 Z1675 1),(R Z6434 u44 44),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R Z2873 u117 117) u127 127),Z4243⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4715 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),Z5855,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1963,Z6652,Z1963,Z1963⟩,Z3320⟩,⟨⟨(R u71 Z329 71),Z5208,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z6112,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,(R Z6980 u116 116),Z2280,Z2280⟩,Z3563⟩,⟨⟨(R Z544 u107 107),(R Z5378 u117 117),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6298,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2623,(R (R Z7529 u28 28) u116 116),Z2623,Z2623⟩,Z3827⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5564 u45 45),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1734 u36 36),(R Z6480 u44 44),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2927 u88 88) u116 116),(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,Z5984,Z1032,Z1032⟩,⟨Z2030,(R Z6710 u116 116),Z2030,Z2030⟩,Z3373⟩,⟨⟨(R u71 Z361 71),(R Z5260 u45 45),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),(R Z6154 u44 44),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2386 126),Z7083,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3641⟩,⟨⟨Z578,Z5406,Z578,Z578⟩,⟨Z1485,Z6348,Z1485,Z1485⟩,⟨(R Z2664 u116 116),(R (R Z7650 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3868⟩,⟨⟨Z811,(R Z5730 u45 45),Z811,Z811⟩,⟨Z1757,(R Z6516 u88 88),Z1757,Z1757⟩,(R u121 Z2957 121),(R Z4394 u48 48)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4861 u48 48),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u30 Z1078 30),(R Z6024 u116 116),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u100 Z2075 100),Z6885,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3428⟩,⟨⟨(R u65 Z427 65),Z5298,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1340 u94 94),(R Z6194 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2507,(R Z7217 u28 28),Z2507,Z2507⟩,Z3696⟩,⟨⟨Z599,(R Z5466 u48 48),Z599,Z599⟩,⟨(R u96 Z1582 96),(R Z6396 u116 116),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2812 126),(R (R Z7746 u28 28) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4023 u48 48)⟩,⟨⟨Z864,(R Z5779 u117 117),Z864,Z864⟩,⟨(R u100 Z1855 100),(R (R Z6556 u28 28) u44 44),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z3071,(R Z4561 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4659 u48 48) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R Z5838 u48 48),Z915,Z915⟩,⟨Z1924,(R Z6614 u44 44),Z1924,Z1924⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u78 Z293 78),Z4901,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1137 7),Z6072,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,Z6919,Z2166,Z2166⟩,Z3519⟩,⟨⟨(R u78 Z484 78),Z5335,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1390,Z6260,Z1390,Z1390⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7413 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3795⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5534 u45 45),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1695 65),Z6446,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2877 u117 117) u127 127),Z4274⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z999 84),Z5866,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1972,(R Z6666 u116 116),Z1972,Z1972⟩,Z3328⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5216,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6124,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u100 Z2285 100),(R Z6995 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3572⟩,⟨⟨Z548,(R Z5392 u45 45),Z548,Z548⟩,⟨(R u84 Z1435 84),(R Z6308 u88 88),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2637 u59 59),(R Z7588 u28 28),(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z3833⟩,⟨⟨(R u78 Z785 78),(R Z5569 u48 48),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u100 Z1740 100),Z6492,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u57 Z2945 57),Z4326⟩⟩,⟨⟨⟨Z87,(R Z4806 u48 48),Z87,Z87⟩,⟨Z1046,(R Z5992 u28 28),Z1046,Z1046⟩,⟨(R u100 Z2057 100),Z6725,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3382⟩,⟨⟨(R u71 Z367 71),Z5271,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),Z6168,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z7100,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3649⟩,⟨⟨Z582,(R Z5412 u117 117),Z582,Z582⟩,⟨(R Z1497 u94 94),Z6356,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2671,(R (R Z7692 u28 28) u88 88),Z2671,Z2671⟩,Z3882⟩,⟨⟨(R u1 Z825 1),(R Z5747 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u43 Z1779 43),(R (R Z6528 u88 88) u116 116),(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R u121 Z2961 121),(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4876 u45 45) u48 48),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u30 Z1087 30),Z6034,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6889,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3443⟩,⟨⟨Z436,(R Z5303 u117 117),Z436,Z436⟩,⟨(R (R Z1363 u28 28) u59 59),Z6204,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u57 Z2518 57),(R (R Z7238 u28 28) u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3712⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R (R Z5481 u45 45) u48 48),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u96 Z1638 96),(R Z6406 u88 88),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u126 Z2818 126),(R (R Z7757 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4042⟩,⟨⟨(R Z887 u20 20),Z5786,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6568 u28 28),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4575 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4625 u45 45),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R (R Z5821 u45 45) u48 48),Z897,Z897⟩,⟨Z1871,Z6580,Z1871,Z1871⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4885 u48 48) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z6048,Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6894,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3472⟩,⟨⟨Z456,Z5310,Z456,Z456⟩,⟨Z1372,Z6216,Z1372,Z1372⟩,⟨(R u121 Z2541 121),(R Z7261 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3767⟩,⟨⟨(R u78 Z635 78),(R Z5486 u45 45),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6416,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u63 Z2830 63),(R (R Z7768 u28 28) u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z5844 u48 48),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6632,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u39 39),(R Z5200 u45 45),(R (R (R u7 Z317 7) u15 15) u39 39),(R (R (R u7 Z317 7) u15 15) u39 39)⟩,⟨(R u7 Z1146 7),Z6084,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,Z6953,Z2187,Z2187⟩,Z3533⟩,⟨⟨(R u43 Z503 43),(R Z5365 u45 45),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u84 Z1422 84),Z6276,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2608 u116 116),(R Z7491 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3805⟩,⟨⟨(R u71 Z736 71),Z5545,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z6460,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2897,(R Z4286 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4778,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5964,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u71 Z2007 71),(R Z6682 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3351⟩,⟨⟨(R u7 Z338 7),(R Z5227 u45 45),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),Z6134,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u111 111),(R Z7025 u116 116),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3608⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5398 u48 48),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u30 Z1449 30),Z6324,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2657,(R (R Z7593 u28 28) u44 44),Z2657,Z2657⟩,Z3859⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5575,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u100 Z1750 100),(R Z6502 u88 88),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2950 121),Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4819 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u69 69),Z6004,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u100 Z2067 100),(R Z6808 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3390⟩,⟨⟨(R u1 Z392 1),(R Z5287 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1305 30),Z6180,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2499,(R (R Z7135 u28 28) u116 116),Z2499,Z2499⟩,Z3671⟩,⟨⟨Z589,Z5425,Z589,Z589⟩,⟨Z1553,Z6368,Z1553,Z1553⟩,⟨Z2735,(R (R Z7721 u88 88) u116 116),Z2735,Z2735⟩,Z3985⟩,⟨⟨(R u65 Z847 65),(R Z5769 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),(R Z6542 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4525 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4635 u45 45) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),(R Z5826 u45 45),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1899,(R Z6588 u44 44),Z1899,Z1899⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z269 u14 14),(R Z4890 u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1123 u88 88) u94 94),Z6056,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2136,(R Z6899 u116 116),Z2136,Z2136⟩,Z3498⟩,⟨⟨(R u78 Z467 78),(R Z5323 u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1378,Z6232,Z1378,Z1378⟩,⟨(R Z2556 u117 117),(R Z7289 u44 44),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3780⟩,⟨⟨(R u78 Z680 78),Z5494,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1663 1),Z6428,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2857,(R Z7845 u44 44),Z2857,Z2857⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4699,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),(R Z5850 u48 48),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1954,(R Z6646 u116 116),Z1954,Z1954⟩,Z3317⟩,⟨⟨(R u71 Z322 71),(R Z5204 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z6102,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u47 (R u43 Z2207 43) 47),Z6965,(R u47 (R u43 Z2207 43) 47),(R u47 (R u43 Z2207 43) 47)⟩,Z3547⟩,⟨⟨Z540,(R Z5374 u45 45),Z540,Z540⟩,⟨(R u96 Z1427 96),Z6292,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2613,(R (R Z7518 u44 44) u88 88),Z2613,Z2613⟩,Z3821⟩,⟨⟨(R u71 Z748 71),(R Z5560 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z6474,Z1729,Z1729⟩,Z2907,Z4293⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4785,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5976,Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R (R Z6694 u44 44) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357⟩,⟨⟨(R u7 Z342 7),(R Z5231 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),Z6144,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2380 126),(R Z7049 u44 44),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3620⟩,⟨⟨Z575,Z5403,Z575,Z575⟩,⟨Z1461,(R Z6334 u44 44),Z1461,Z1461⟩,⟨(R Z2661 u116 116),(R (R Z7639 u44 44) u88 88),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3863⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5581 u117 117),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u100 Z1754 100),(R Z6510 u88 88),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2954 121),(R Z4390 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6012,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2072,(R Z6867 u116 116),Z2072,Z2072⟩,Z3422⟩,⟨⟨(R u65 Z421 65),(R Z5292 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1336 u94 94),Z6188,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2504 u111 111),Z7203,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3689⟩,⟨⟨Z596,(R Z5456 u45 45),Z596,Z596⟩,⟨(R (R Z1574 u15 15) u32 32),Z6382,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7737 u28 28) u44 44),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4010⟩,⟨⟨(R u65 Z854 65),Z5774,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1849 100),(R Z6550 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u121 Z3048 121),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4654 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,(R (R Z5832 u45 45) u117 117),Z908,Z908⟩,⟨(R (R Z1921 u69 69) u117 117),Z6602,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u78 Z288 78),Z4895,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1129,(R Z6064 u28 28),Z1129,Z1129⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6906 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3505⟩,⟨⟨(R u78 Z478 78),(R Z5332 u45 45),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1387,Z6248,Z1387,Z1387⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7356 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3786⟩,⟨⟨(R u78 Z693 78),Z5500,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1689 65),(R Z6436 u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2874 u117 117),Z4247⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4721,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,Z5860,Z961,Z961⟩,⟨Z1966,Z6654,Z1966,Z1966⟩,Z3322⟩,⟨⟨(R u71 Z330 71),Z5212,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z6114,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2281,(R Z6986 u88 88),Z2281,Z2281⟩,Z3564⟩,⟨⟨(R Z545 u107 107),Z5379,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 Z1432 96),Z6300,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2629,(R (R Z7562 u44 44) u116 116),Z2629,Z2629⟩,Z3828⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5566 u48 48),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1735 u36 36),(R Z6486 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2928 u88 88),Z4303⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4795 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R Z5986 u88 88),Z1038,Z1038⟩,⟨(R (R (R Z2052 u36 36) u39 39) u48 48),(R Z6712 u116 116),(R (R (R Z2052 u36 36) u39 39) u48 48),(R (R (R Z2052 u36 36) u39 39) u48 48)⟩,Z3375⟩,⟨⟨(R u71 Z362 71),(R Z5264 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),(R Z6162 u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2388 126),(R Z7084 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3642⟩,⟨⟨Z579,(R Z5408 u117 117),Z579,Z579⟩,⟨Z1487,Z6350,Z1487,Z1487⟩,⟨Z2665,(R Z7676 u116 116),Z2665,Z2665⟩,Z3875⟩,⟨⟨(R u1 Z814 1),(R (R Z5734 u48 48) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R (R Z6518 u44 44) u88 88),Z1758,Z1758⟩,(R u121 Z2958 121),(R Z4395 u48 48)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4862,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1079,Z6028,Z1079,Z1079⟩,⟨Z2076,Z6886,Z2076,Z2076⟩,Z3433⟩,⟨⟨(R u65 Z428 65),(R Z5299 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R Z6196 u28 28),Z1341,Z1341⟩,⟨(R u57 Z2509 57),(R Z7223 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3707⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5467,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1584 96),Z6398,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2813 126),(R (R Z7750 u28 28) u44 44),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4030⟩,⟨⟨Z873,Z5780,Z873,Z873⟩,⟨(R u100 Z1857 100),(R (R Z6562 u28 28) u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R Z4562 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4662 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5839 u48 48) u117 117),Z917,Z917⟩,⟨Z1925,(R Z6616 u44 44),Z1925,Z1925⟩,(R u63 (R u47 Z3231 47) 63)⟩,⟨⟨(R Z296 u69 69),Z5193,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1139 7),Z6074,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z6925,Z2171,Z2171⟩,Z3521⟩,⟨⟨(R u78 Z485 78),(R Z5336 u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1391,Z6264,Z1391,Z1391⟩,⟨(R (R Z2586 u54 54) u58 58),Z7416,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3799⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5535 u48 48),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1698 65),Z6448,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2878,Z4275⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4770,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),(R Z5869 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1973,(R Z6668 u116 116),Z1973,Z1973⟩,Z3335⟩,⟨⟨Z334,(R Z5218 u117 117),Z334,Z334⟩,⟨(R Z1205 u20 20),(R Z6126 u88 88),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2286 100),(R (R Z6997 u28 28) u44 44),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3574⟩,⟨⟨Z551,(R (R Z5393 u45 45) u117 117),Z551,Z551⟩,⟨(R u96 (R u84 Z1437 84) 96),Z6314,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2651,(R Z7589 u28 28),Z2651,Z2651⟩,Z3835⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z5570 u48 48),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u100 Z1741 100),(R (R Z6494 u28 28) u88 88),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u57 Z2946 57),Z4330⟩⟩,⟨⟨⟨Z88,Z4807,Z88,Z88⟩,⟨Z1049,Z5994,Z1049,Z1049⟩,⟨Z2058,(R Z6744 u44 44),Z2058,Z2058⟩,Z3384⟩,⟨⟨(R u71 Z369 71),(R Z5273 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),Z6172,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7107 u88 88),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3651⟩,⟨⟨Z585,(R Z5413 u117 117),Z585,Z585⟩,⟨(R Z1498 u94 94),(R Z6358 u88 88),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2677,(R (R (R Z7693 u28 28) u44 44) u88 88),Z2677,Z2677⟩,Z3883⟩,⟨⟨(R u1 Z827 1),(R (R Z5761 u45 45) u48 48),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z6530 u88 88),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R u121 Z2962 121),(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4880 u45 45),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1088,Z6036,Z1088,Z1088⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6890 u88 88),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3446⟩,⟨⟨Z440,Z5304,Z440,Z440⟩,⟨(R (R Z1364 u28 28) u59 59),Z6206,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u57 Z2524 57),(R (R Z7244 u44 44) u88 88),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3713⟩,⟨⟨(R u78 Z628 78),(R Z5482 u45 45),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u96 Z1639 96),(R Z6408 u88 88),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2821 u117 117),(R (R Z7761 u28 28) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4191⟩,⟨⟨(R u84 Z891 84),(R (R Z5817 u45 45) u48 48),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6570,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R Z3118 u116 116),Z4579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4627 u45 45),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,(R Z5823 u45 45),Z899,Z899⟩,⟨(R (R Z1893 u39 39) u45 45),Z6582,(R (R Z1893 u39 39) u45 45),(R (R Z1893 u39 39) u45 45)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4886 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,Z6050,Z1109,Z1109⟩,⟨(R u121 Z2126 121),Z6895,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3475⟩,⟨⟨Z460,Z5313,Z460,Z460⟩,⟨Z1373,(R Z6218 u44 44),Z1373,Z1373⟩,⟨(R u121 Z2542 121),(R Z7276 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨Z644,(R Z5488 u48 48),Z644,Z644⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z6418,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨Z2832,(R Z7829 u44 44),Z2832,Z2832⟩,(R Z4221 u45 45)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4679 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),(R Z5845 u48 48),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6634,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z319 71),(R Z5201 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z6094 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,(R Z6955 u44 44),Z2188,Z2188⟩,Z3534⟩,⟨⟨(R u43 Z509 43),(R Z5366 u48 48),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1423,(R Z6278 u44 44),Z1423,Z1423⟩,⟨(R Z2610 u116 116),Z7506,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3806⟩,⟨⟨(R u71 Z739 71),(R Z5547 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,Z6464,Z1706,Z1706⟩,(R (R Z2899 u54 54) u64 64),(R Z4287 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4779,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5968,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2010 71),(R Z6684 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3352⟩,⟨⟨(R u7 Z339 7),(R Z5228 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),Z6136,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2345 u111 111),Z7026,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3610⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5399 u48 48) u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u30 Z1450 30),Z6328,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2658,(R (R Z7595 u28 28) u116 116),Z2658,Z2658⟩,Z3860⟩,⟨⟨(R u78 Z797 78),(R Z5577 u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u100 Z1751 100),(R Z6504 u88 88),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2951 121),Z4359⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4820,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z6006,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u100 Z2068 100),Z6811,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3412⟩,⟨⟨(R u1 Z398 1),(R (R Z5288 u45 45) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6182,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2501 u111 111),Z7157,(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3672⟩,⟨⟨Z591,(R Z5427 u117 117),Z591,Z591⟩,⟨(R u63 Z1566 63),Z6370,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2738,(R (R Z7723 u44 44) u88 88),Z2738,Z2738⟩,Z3987⟩,⟨⟨(R u65 Z849 65),(R (R Z5770 u48 48) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1845 100),(R Z6544 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4527 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4638 u45 45),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),(R (R Z5828 u45 45) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1902,(R Z6594 u116 116),Z1902,Z1902⟩,(R u126 Z3200 126)⟩,⟨⟨Z270,Z4891,Z270,Z270⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z6058 u88 88),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2145,Z6900,Z2145,Z2145⟩,Z3500⟩,⟨⟨(R u78 Z472 78),Z5324,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1384,Z6236,Z1384,Z1384⟩,⟨Z2560,(R Z7322 u28 28),Z2560,Z2560⟩,Z3782⟩,⟨⟨(R u78 Z683 78),(R Z5495 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1669 1),Z6430,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2858,(R (R Z7851 u44 44) u116 116),Z2858,Z2858⟩,Z4235⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4703,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z948 84),(R Z5853 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1957,(R Z6648 u116 116),Z1957,Z1957⟩,Z3318⟩,⟨⟨(R u71 Z327 71),Z5205,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z6104,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u43 Z2213 43) u44 44) u59 59),Z6976,(R (R (R u43 Z2213 43) u44 44) u59 59),(R (R (R u43 Z2213 43) u44 44) u59 59)⟩,Z3550⟩,⟨⟨(R Z541 u107 107),(R Z5375 u48 48),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1428 84),Z6294,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2619,(R (R Z7520 u88 88) u116 116),Z2619,Z2619⟩,Z3823⟩,⟨⟨(R Z754 u111 111),(R (R Z5562 u45 45) u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1730,Z6476,Z1730,Z1730⟩,Z2912,Z4294⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4792 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z5978,Z1025,Z1025⟩,⟨(R u71 Z2022 71),(R Z6698 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3359⟩,⟨⟨(R u7 Z343 7),Z5232,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1268 121),Z6148,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2382 126),(R Z7051 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3633⟩,⟨⟨Z576,(R Z5404 u117 117),Z576,Z576⟩,⟨(R Z1473 u61 61),(R Z6342 u116 116),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2662 u116 116),(R (R Z7641 u88 88) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3864⟩,⟨⟨(R u96 Z801 96),(R Z5582 u117 117),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1755,(R Z6512 u88 88),Z1755,Z1755⟩,(R u121 Z2955 121),(R Z4391 u45 45)⟩⟩,⟨⟨⟨Z141,Z4824,Z141,Z141⟩,⟨Z1076,(R Z6014 u44 44),Z1076,Z1076⟩,⟨(R u100 Z2073 100),Z6868,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3425⟩,⟨⟨(R u65 Z422 65),(R (R Z5294 u48 48) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1337 u94 94),(R Z6190 u88 88),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2505 u111 111),(R Z7204 u88 88),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3690⟩,⟨⟨Z597,(R Z5457 u48 48),Z597,Z597⟩,⟨(R u96 Z1580 96),(R Z6386 u44 44),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7739 u28 28) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4021 u48 48)⟩,⟨⟨(R u65 Z856 65),Z5776,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1851 100),(R Z6552 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u121 Z3059 121),Z4543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4655 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R (R Z5833 u45 45) u117 117),Z909,Z909⟩,⟨(R (R Z1922 u69 69) u117 117),Z6608,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u78 Z290 78),(R Z4898 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1132 7),Z6066,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6907 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3506⟩,⟨⟨(R u78 Z479 78),(R Z5333 u48 48),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1388,(R Z6252 u88 88),Z1388,Z1388⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7358 u28 28) u44 44),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u78 Z696 78),Z5501,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1692 65),(R Z6442 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2875 u117 117) u127 127),Z4259⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4723,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z5863 u117 117),Z969,Z969⟩,⟨Z1969,Z6656,Z1969,Z1969⟩,Z3324⟩,⟨⟨(R u71 Z331 71),(R Z5214 u45 45),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1177 u88 88),Z6118,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u100 Z2282 100),(R (R Z6988 u44 44) u88 88),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3569⟩,⟨⟨Z546,(R (R Z5390 u45 45) u48 48),Z546,Z546⟩,⟨(R u96 Z1433 96),Z6304,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2632,(R Z7568 u28 28),Z2632,Z2632⟩,Z3829⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z5567 u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R Z1736 u36 36),(R Z6488 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R Z2929 u88 88) u116 116),Z4306⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4796,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1041,(R Z5988 u88 88),Z1041,Z1041⟩,⟨(R (R Z2053 u36 36) u39 39),Z6713,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,Z3378⟩,⟨⟨(R u71 Z364 71),(R Z5269 u45 45),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R Z6164 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7085 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3644⟩,⟨⟨Z580,Z5409,Z580,Z580⟩,⟨(R Z1495 u94 94),Z6352,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2667,(R (R Z7683 u44 44) u116 116),Z2667,Z2667⟩,Z3880⟩,⟨⟨(R u1 Z817 1),(R Z5735 u48 48),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R (R Z6520 u44 44) u88 88),Z1763,Z1763⟩,(R u121 Z2959 121),Z4399⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4865,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u30 Z1081 30),Z6030,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2080,Z6887,Z2080,Z2080⟩,Z3437⟩,⟨⟨(R u65 Z430 65),Z5300,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,Z6198,Z1352,Z1352⟩,⟨(R u57 Z2512 57),(R Z7227 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3708⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R Z5469 u117 117),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R u96 Z1585 96),Z6400,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2815 126),(R (R Z7752 u28 28) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4035 u117 117)⟩,⟨⟨Z882,Z5781,Z882,Z882⟩,⟨(R u100 Z1859 100),(R (R Z6564 u28 28) u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z4563 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4663 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R Z5840 u48 48),Z932,Z932⟩,⟨Z1928,(R Z6622 u116 116),Z1928,Z1928⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z302 7),Z5194,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),Z6076,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z6926,Z2177,Z2177⟩,Z3522⟩,⟨⟨Z486,Z5337,Z486,Z486⟩,⟨Z1392,Z6266,Z1392,Z1392⟩,⟨Z2593,(R (R Z7449 u28 28) u44 44),Z2593,Z2593⟩,Z3800⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5538 u117 117),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1700 65),(R Z6450 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2884,(R Z4282 u45 45)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4774,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),Z5956,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1974,Z6672,Z1974,Z1974⟩,Z3337⟩,⟨⟨(R u7 Z335 7),Z5219,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u32 32),(R Z6128 u88 88),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u100 Z2288 100),(R (R Z6999 u28 28) u116 116),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3575⟩,⟨⟨Z557,(R Z5394 u45 45),Z557,Z557⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6316,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2652,(R Z7590 u28 28),Z2652,Z2652⟩,Z3840⟩,⟨⟨(R u78 Z788 78),Z5572,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1744,(R (R Z6496 u28 28) u88 88),Z1744,Z1744⟩,(R u57 Z2947 57),(R Z4337 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4810,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,Z5996,Z1051,Z1051⟩,⟨(R u100 Z2061 100),(R Z6760 u44 44),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3385⟩,⟨⟨(R Z386 u88 88),Z5275,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1282,Z6174,Z1282,Z1282⟩,⟨Z2491,(R Z7108 u28 28),Z2491,Z2491⟩,Z3663⟩,⟨⟨Z586,Z5415,Z586,Z586⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z6360 u88 88),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2689 u20 20) u36 36),(R (R (R Z7695 u28 28) u88 88) u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3884⟩,⟨⟨(R u65 Z840 65),(R Z5765 u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1792 100),(R Z6532 u88 88),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z2963 121),Z4411⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4881 u45 45),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u30 Z1090 30),Z6040,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6891 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3447⟩,⟨⟨Z444,Z5305,Z444,Z444⟩,⟨(R (R Z1365 u28 28) u59 59),Z6208,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u57 Z2525 57),(R (R Z7246 u88 88) u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3716⟩,⟨⟨(R u78 Z629 78),(R Z5483 u45 45),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u96 Z1642 96),(R Z6410 u28 28),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2825,(R Z7762 u28 28),Z2825,Z2825⟩,Z4197⟩,⟨⟨(R u84 Z892 84),(R (R Z5818 u45 45) u48 48),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6572,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R Z3119 u116 116),Z4582⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28478 ok28478)
