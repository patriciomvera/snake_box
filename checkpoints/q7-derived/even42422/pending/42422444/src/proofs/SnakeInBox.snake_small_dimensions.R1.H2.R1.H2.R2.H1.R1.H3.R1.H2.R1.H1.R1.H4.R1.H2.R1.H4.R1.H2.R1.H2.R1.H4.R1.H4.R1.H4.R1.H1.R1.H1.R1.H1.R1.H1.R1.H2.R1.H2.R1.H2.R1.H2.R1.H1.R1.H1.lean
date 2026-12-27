import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s32889 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864785695783780396) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 100061329932340) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 107762206408726) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458690218) (lf 130857454469230) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7527046280383705464964) (lf 1117004867103031372) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 136351656640566) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 108864402407486) (lf 14966989007) (lf 14966989007)) (lf 136904835801273)) (node (node (lf 84023517438318590189256710) (lf 1035933474257109016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651826838) (lf 8486421118188385828936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354476007624) (lf 7305631310497920057364) (lf 136354476007624) (lf 136354476007624)) (lf 3522857)) (node (node (lf 10805829783) (lf 9150566931048665137180) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 9150612001129799385178) (lf 106115691389089) (lf 106115691389089)) (node (lf 195719848542276) (lf 6494001601647080685604) (lf 195719848542276) (lf 195719848542276)) (lf 3359083))) (node (node (node (lf 1335443) (lf 425991) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 918844280247222324) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 96767761055776) (lf 1663051) (lf 1663051)) (lf 16040943823)) (node (node (lf 1433759) (lf 136347495612427) (lf 1433759) (lf 1433759)) (node (lf 4362477615) (lf 105565599039546) (lf 4362477615) (lf 4362477615)) (node (lf 101553310987325458780586000) (lf 118761215164496) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 135255903944894)) (node (node (lf 85232590957989897410068490) (lf 1026940568519524376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399648939) (lf 119860458373196) (lf 103916399648939) (lf 103916399648939)) (node (lf 794701) (lf 999900282278887444) (lf 794701) (lf 794701)) (lf 3408183)) (node (node (lf 87046201075363972919787536) (lf 8043600165833586163756) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6644359235) (lf 16443441240) (lf 6644359235) (lf 6644359235)) (node (lf 9003074083391570215076) (lf 1044953871812329508) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375481))) (node (node (node (lf 882795696851353733) (lf 100064618528822) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 26941055131661) (lf 123151745466420) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 96768163708966) (lf 1679437) (lf 1679437)) (lf 2007251)) (node (node (lf 14027202705) (lf 918820090991050776) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 126456320278586) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 7305631306099873546252) (lf 6107586579) (lf 6107586579)) (lf 3293453)) (node (node (lf 2214830107) (lf 7379517370382741323804) (lf 2214830107) (lf 2214830107)) (node (lf 864795044787617948) (lf 9150621000632472748108) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1843297) (lf 7305658333195195957270) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 2885984291) (lf 8265042159511796252716) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 12349177868) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 1044953872214982698) (lf 131407143526567) (lf 131407143526567)) (lf 85770966892568))) (node (node (node (lf 1155085) (lf 105562176667712) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8043645207327418089526) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 108863462883376) (lf 130305886822541) (lf 130305886822541)) (lf 7986798647)) (node (node (lf 14161240211) (lf 5771788312) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 9150503900445091135552) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769431) (lf 1044943974596919308) (lf 66526963769431) (lf 66526963769431)) (lf 3408153)) (node (node (lf 720662262378037388) (lf 8043699236229295472668) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309487) (lf 136354475212896) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709555343520) (lf 1044946174291296278) (lf 123709555343520) (lf 123709555343520)) (lf 3178841)) (node (node (lf 55528894275619) (lf 1035922479141011500) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687883331) (lf 107762072190996) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108541542600) (lf 127556101013566) (lf 128108541542600) (lf 128108541542600)) (lf 125353386082328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543863340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 900822184887795764) (lf 100617059360931) (lf 100617059360931)) (node (lf 119310502125765) (lf 118757322850326) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726117) (lf 1044957172494745668) (lf 15906726117) (lf 15906726117))) (node (node (lf 81605370723245044590002182) (lf 15033491552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1035927976699150390) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 114362363281476) (lf 16040714443) (lf 16040714443)) (lf 2007277)) (node (node (lf 100065692762246) (lf 13690830872) (lf 100065692762246) (lf 100065692762246)) (node (lf 136352328261814) (lf 119860189937736) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 6493992585651732906004) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 12819095707) (lf 864785690750517292) (lf 12819095707) (lf 12819095707)) (node (lf 106115557105825) (lf 16442818572) (lf 106115557105825) (lf 106115557105825)) (node (lf 195719848296484) (lf 828755800930730020) (lf 195719848296484) (lf 195719848296484)) (lf 3539307))) (node (node (node (lf 1089541) (lf 9060401204) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 1035937872303685684) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416455883) (lf 118757993938976) (lf 120410416455883) (lf 120410416455883)) (lf 1076488969238724782)) (node (node (lf 1187857) (lf 1117012563415990362) (lf 1187857) (lf 1187857)) (node (lf 4362477585) (lf 109963645616186) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556937) (lf 130856380121176) (lf 123709085556937) (lf 123709085556937)) (lf 3260675)) (node (node (lf 102814874558611) (lf 774704901304713244) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 128656551526476) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 1044943975133790228) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 106113677893777) (lf 102266124582956) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235326147) (lf 134702523645972) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 127555698212902) (lf 61029808136231) (lf 61029808136231)) (lf 3473785))) (node (node (node (lf 581639) (lf 1035927978913873974) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 1035947767908483124) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 42336231399437) (lf 111061815083046) (lf 42336231399437) (lf 42336231399437)) (lf 2023603)) (node (node (lf 5570207763) (lf 1035913683047514136) (lf 5570207763) (lf 5570207763)) (node (lf 12282388643) (lf 8486484160886587736122) (lf 12282388643) (lf 12282388643)) (node (lf 119860928987282) (lf 828755799320117260) (lf 119860928987282) (lf 119860928987282)) (lf 3244303)) (node (node (lf 2214830101) (lf 8043600157037493141532) (lf 2214830101) (lf 2214830101)) (node (lf 35738356211743) (lf 15301640278) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288977) (lf 855785094336987158) (lf 6510288977) (lf 6510288977)) (lf 3211591)) (node (node (lf 11208532131) (lf 8043699245025388494892) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 114358605185036) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266394310) (lf 936849889374634032) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 100059182202887))) (node (node (node (lf 81000834017446539126980612) (lf 1116998269764829248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 8265042165009354391606) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 15570698288) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16712130743)) (node (node (lf 29139004497941) (lf 864791188308672536) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091763) (lf 125357211287616) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882073) (lf 6051207677487115059220) (lf 66526426882073) (lf 66526426882073)) (lf 3277083)) (node (node (lf 846764701413179532) (lf 119857237147676) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819325087) (lf 128658296356966) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 7969714100451206758426) (lf 7181492323) (lf 7181492323)) (lf 3342687)) (node (node (lf 29140078338053) (lf 8486484153190006341676) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768159698950) (lf 118757188632596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 127556503666756) (lf 61030076604459) (lf 61030076604459)) (lf 774704906874748956)))) (node (node (node (node (lf 1335429) (lf 1026915282100977708) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 1035930175722176564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 90170288537626) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676909) (lf 1044957172897398858) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 16644104312) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 8412697182392592056374) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 114362497499206) (lf 1712209) (lf 1712209)) (lf 16577847519)) (node (node (lf 48929945346069) (lf 15033171992) (lf 48929945346069) (lf 48929945346069)) (node (lf 16644571321) (lf 128656283091016) (lf 16644571321) (lf 16644571321)) (node (lf 120410684874907) (lf 7969732111551181389844) (lf 120410684874907) (lf 120410684874907)) (lf 3522861)) (node (node (lf 14966841503) (lf 981879282806980652) (lf 14966841503) (lf 14966841503)) (node (lf 869299194305052832) (lf 16443031590) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 125909316706469) (lf 7010555471708161441828) (lf 125909316706469) (lf 125909316706469)) (lf 3441009))) (node (node (node (lf 2483200005) (lf 125353386082356) (lf 2483200005) (lf 2483200005)) (node (lf 129205167022243) (lf 704564) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314784459) (lf 96768029491236) (lf 129207314784459) (lf 129207314784459)) (lf 202317522141232)) (node (node (lf 3288604689) (lf 1117015861950873696) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 112162668904506) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 7305577262904345001996) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3449251)) (node (node (lf 120409073868947) (lf 8412490002516081475612) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 1026932871938097228) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 828747003898052630) (lf 123710025195727) (lf 123710025195727)) (lf 3309887)) (node (node (lf 864779649745649808) (lf 105564659515436) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161633475) (lf 81373255860236) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238163494748198) (lf 1044953871946547238) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3219847))) (node (node (node (lf 106507) (lf 12483387450) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 1117018059967332404) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 15570616358) (lf 130306155323595) (lf 130306155323595)) (lf 1108019663920054450)) (node (node (lf 10134659219) (lf 11543085080) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 7527172407557188288576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232641470487) (lf 7969786150348663422988) (lf 52232641470487) (lf 52232641470487)) (lf 3195157)) (node (node (lf 88521223397517) (lf 7379535384781250838556) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405487) (lf 123159932829786) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025179345) (lf 972878684648833046) (lf 123710025179345) (lf 123710025179345)) (lf 3408201)) (node (node (lf 11476983971) (lf 119858310889516) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 84672327663636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 7969885249331675054128) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 105562176487448))) (node (node (node (lf 112710479126669) (lf 1008916276754251848) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 8265060179407863906358) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465223) (lf 13289062470) (lf 5436465223) (lf 5436465223)) (lf 2039929)) (node (node (lf 10470203538) (lf 1008906378532012056) (lf 10470203538) (lf 10470203538)) (node (lf 105015777091735) (lf 981890277923536960) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426767385) (lf 828744804740546580) (lf 66526426767385) (lf 66526426767385)) (lf 3244321)) (node (node (lf 6375612447) (lf 128653330300956) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1026940568519524438) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 1044931880908357658) (lf 15369789603) (lf 15369789603)) (lf 3391845)) (node (node (lf 125905692565667) (lf 8486511174787770613804) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 84672461881366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407546245347) (lf 127556637884486) (lf 131407546245347) (lf 131407546245347)) (lf 10470121500)))) (node (node (node (node (lf 1597575) (lf 102263641554996) (lf 1597575) (lf 1597575)) (node (lf 3288653861) (lf 1008911876090232884) (lf 3288653861) (lf 3288653861)) (node (lf 1044949476249747652) (lf 108861986488346) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7449960551)) (node (node (lf 1695883) (lf 123154362794070) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 8634103147273783115830) (lf 12819226791) (lf 12819226791)) (node (lf 6510223437) (lf 130855172161606) (lf 6510223437) (lf 6510223437)) (lf 16510730462)) (node (node (lf 1269787) (lf 16643981336) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629402) (lf 8634085142770878251080) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410617757850) (lf 828759098391920660) (lf 120410617757850) (lf 120410617757850)) (lf 3473717)) (node (node (lf 53330676293661) (lf 1116987273641361452) (lf 53330676293661) (lf 53330676293661)) (node (lf 5570601027) (lf 16443277380) (lf 5570601027) (lf 5570601027)) (node (lf 130307497435301) (lf 1044931881579446308) (lf 130307497435301) (lf 130307497435301)) (lf 3359091))) (node (node (node (lf 13221601413) (lf 900819990092513334) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 15435874356) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 111061680865316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 811059)) (node (node (lf 11879456909) (lf 774704900767711256) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 12482953274) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229187940496) (lf 828747003226963980) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3178765)) (node (node (lf 8043618172539877081226) (lf 10469408796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 8265123241897275113548) (lf 12685107357) (lf 12685107357)) (node (lf 15101321375) (lf 1044923084546768918) (lf 15101321375) (lf 15101321375)) (lf 3440961)) (node (node (lf 1008911880453079184) (lf 9150449846254446313516) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530505183301) (lf 90169349013516) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 8191147095726255112234) (lf 131407277777095) (lf 131407277777095)) (lf 94567060045835))) (node (node (node (lf 1155211) (lf 1053944576446644282) (lf 1155211) (lf 1155211)) (node (lf 130303739125925) (lf 8043618185729653817398) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 118758665027626) (lf 130305886871693) (lf 130305886871693)) (lf 8121147495)) (node (node (lf 10403111059) (lf 1116987273641295896) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 8633977051981774651456) (lf 169328347742228) (lf 169328347742228)) (node (lf 65426780905495) (lf 909828289194442764) (lf 65426780905495) (lf 65426780905495)) (lf 3211543)) (node (node (lf 103914386186381) (lf 105563585773596) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691372703) (lf 136354072559706) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958062288) (lf 1044942875756363798) (lf 123709958062288) (lf 123709958062288)) (lf 3178833)) (node (node (lf 15235113123) (lf 128654404042796) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 93468420816916) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 1044946176036126768) (lf 136904835915977) (lf 136904835915977)) (lf 1138712))) (node (node (node (lf 112711552835717) (lf 13691347020) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 14899675230) (lf 6375989319) (lf 6375989319)) (lf 25233924184)) (node (node (lf 47830836387863) (lf 1116994970222805016) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 8634058116775067467840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034163400) (lf 7969687075554907602964) (lf 15034163400) (lf 15034163400)) (lf 3326247)) (node (node (lf 4228112407) (lf 1035913683047989276) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 1053967664244621398) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 891813892027105312) (lf 15772442819) (lf 15772442819)) (lf 3359079)) (node (node (lf 1026915284114751620) (lf 9150611975841031946284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 93468555034646) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 127557308973136) (lf 131407411962059) (lf 131407411962059)) (lf 1116978478555529244))))) (node (node (node (node (node (lf 286725) (lf 900814492802809900) (lf 286725) (lf 286725)) (node (lf 3691372583) (lf 1026920777309929524) (lf 3691372583) (lf 3691372583)) (node (lf 1477229061188665412) (lf 108861718052886) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1071986469458493610) (lf 1044953873557159998) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046286980976582794) (lf 1106006) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 981884780365398070) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 118760007204926) (lf 16040730831) (lf 16040730831)) (lf 1121531563521933528)) (node (node (lf 84023517546408279781031942) (lf 1116998268757737496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 8633995070778330677320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 7969714097152671875092) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 12819112095) (lf 8412724189696705167388) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 9150621008329054142554) (lf 106115691323553) (lf 106115691323553)) (node (lf 195719848542244) (lf 7305658340891777351716) (lf 195719848542244) (lf 195719848542244)) (lf 3391851))) (node (node (node (lf 1597587) (lf 1105972) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 13422362676) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 12349341728) (lf 58829979623499) (lf 58829979623499)) (lf 16040943791)) (node (node (lf 1695903) (lf 1026940570868416602) (lf 1695903) (lf 1695903)) (node (lf 4362477613) (lf 8043645209526441345082) (lf 4362477613) (lf 4362477613)) (node (lf 114912858317001) (lf 15570960464) (lf 114912858317001) (lf 114912858317001)) (lf 3162371)) (node (node (lf 87421711769747) (lf 1035947767908483096) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276715) (lf 123158993305676) (lf 105015911276715) (lf 105015911276715)) (node (lf 794653) (lf 127555698065428) (lf 794653) (lf 794653)) (lf 3522871)) (node (node (lf 106113677910173) (lf 8412535047308448284716) (lf 106113677910173) (lf 106113677910173)) (node (lf 13356277955) (lf 16443490398) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041038983332) (lf 828759099599880230) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408249))) (node (node (node (lf 1105927) (lf 981884783385329718) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 125351037157428) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 12349390886) (lf 44535388921925) (lf 44535388921925)) (lf 2007219)) (node (node (lf 936845490254913676) (lf 10469212184) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3557187603) (lf 128655343566906) (lf 3557187603) (lf 3557187603)) (node (lf 12470404365078690807826) (lf 7969714092754625363980) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3326221)) (node (node (lf 15944730714125) (lf 7527091322972686172188) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 9150639015030982262860) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 1044926383081701398) (lf 6510338081) (lf 6510338081)) (lf 3227973)) (node (node (lf 2886000675) (lf 8486403088396713525292) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 107761535320076) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 1071984266072408106) (lf 135805726941383) (lf 135805726941383)) (lf 85763786211339))) (node (node (node (lf 42334217805837) (lf 1008911878707740736) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 8412580088802280210486) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697860) (lf 111062486171696) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7986667575)) (node (node (lf 7748434236364146507923) (lf 123151745187864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 12885606464) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348761) (lf 1044953870201716748) (lf 53332287348761) (lf 53332287348761)) (lf 3162395)) (node (node (lf 846764701413228692) (lf 8265060165114212745244) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105015911309471) (lf 126459138850916) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 1044949472826228758) (lf 1859683) (lf 1859683)) (lf 3162463)) (node (node (lf 3557138469) (lf 1116987273641639980) (lf 3557138469) (lf 3557138469)) (node (lf 98530627489893313900199942) (lf 108861583835156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093896) (lf 1071961177267748926) (lf 136355080093896) (lf 136355080093896)) (lf 126452897726488)))) (node (node (node (node (lf 1106053) (lf 94567328825388) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 12482723892) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147973) (lf 122055857782806) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726093) (lf 1044946177512521798) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187979) (lf 15301927012) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1053942375477067830) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 118760409858116) (lf 14966972615) (lf 14966972615)) (lf 2007229)) (node (node (lf 100066162565254) (lf 112155958018072) (lf 100066162565254) (lf 100066162565254)) (node (lf 136352328261814) (lf 123158724870216) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 828752501322055700) (lf 122610245066955) (lf 122610245066955)) (lf 3391789)) (node (node (lf 14966579355) (lf 900814488306352172) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 16442884116) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474425541) (lf 7969759141945038684196) (lf 128108474425541) (lf 128108474425541)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 9328836660) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498147) (lf 13690830900) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509478091) (lf 15570567200) (lf 129206509478091) (lf 129206509478091)) (lf 7449747505)) (node (node (lf 2214731789) (lf 1117012563684425818) (lf 2214731789) (lf 2214731789)) (node (lf 532529) (lf 8265042167208377647162) (lf 532529) (lf 532529)) (node (lf 114912724066449) (lf 15571075166) (lf 114912724066449) (lf 114912724066449)) (lf 3293443)) (node (node (lf 120407060603027) (lf 6715389547731715719196) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221098) (lf 136353133035596) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913153249393756520526) (lf 1044949472692011028) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3473723)) (node (node (lf 123705863938193) (lf 837764094462738476) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 134704671424600) (lf 13624729795) (lf 13624729795)) (node (lf 65427854647335) (lf 7674737338654227218470) (lf 65427854647335) (lf 65427854647335)) (lf 3506553))) (node (node (node (lf 1237127) (lf 1116992772206690358) (lf 1237127) (lf 1237127)) (node (lf 1351106279510409228) (lf 1026943867054456884) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388872717) (lf 114360350015526) (lf 44535388872717) (lf 44535388872717)) (lf 1859795)) (node (node (lf 1812127763) (lf 94561490010136) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 9150566947541339553850) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 7969759128750899150860) (lf 52232775721031) (lf 52232775721031)) (lf 3260687)) (node (node (lf 2214830093) (lf 8264961085922410414108) (lf 2214830093) (lf 2214830093)) (node (lf 11732417495893667069982) (lf 15435874390) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510288929) (lf 891813891356016662) (lf 6510288929) (lf 6510288929)) (lf 3227975)) (node (node (lf 11476967587) (lf 8265060173910305767468) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 118756651761676) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394278) (lf 972878686393663536) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 100064618266648))) (node (node (node (lf 86321394720901) (lf 13422878792) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 8633977046484216512566) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 130853695766576) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2023655)) (node (node (lf 10182728842672787832836) (lf 12214255640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 126456722931776) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 6124994653782087483412) (lf 66526963769417) (lf 66526963769417)) (lf 3293467)) (node (node (lf 2214846491) (lf 123155772080156) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 136354877866086) (lf 12819292335) (lf 12819292335)) (node (lf 15504023779) (lf 6493992588950267789338) (lf 15504023779) (lf 15504023779)) (lf 3490145)) (node (node (lf 55528894341157) (lf 8634058105779951190060) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007083520195) (lf 122055723565076) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098570) (lf 936857586492899398) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85770967089180)))) (node (node (node (node (lf 1597573) (lf 1035922481355735084) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 900825483422728244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 91269800181786) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906480301) (lf 1044957173300052048) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 16644137080) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 8486484158687564480566) (lf 11745452199) (lf 11745452199)) (node (lf 5436465225) (lf 118760544075846) (lf 5436465225) (lf 5436465225)) (lf 16577847487)) (node (node (lf 48930482233367) (lf 15301640216) (lf 48930482233367) (lf 48930482233367)) (node (lf 1531963) (lf 136352864600136) (lf 1531963) (lf 1531963)) (node (lf 122060489244874) (lf 7969741118750436147220) (lf 122060489244874) (lf 122060489244874)) (lf 3375413)) (node (node (lf 1318945) (lf 1008900880973856812) (lf 1318945) (lf 1318945)) (node (lf 869299194036617376) (lf 16443064362) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 130307766132933) (lf 7305703376888051138596) (lf 130307766132933) (lf 130307766132933)) (lf 3457393))) (node (node (node (lf 4630683653) (lf 128651921014836) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 14630469684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416439491) (lf 12349374500) (lf 120410416439491) (lf 120410416439491)) (lf 24696717360)) (node (node (lf 5436088337) (lf 1053967666190827620) (lf 5436088337) (lf 5436088337)) (node (lf 105564995961004) (lf 8043699252721969889338) (lf 105564995961004) (lf 105564995961004)) (node (lf 941365585509941392) (lf 7969660049559096819724) (lf 941365585509941392) (lf 941365585509941392)) (lf 3482023)) (node (node (lf 6862900449933387776138) (lf 8486276978811053899804) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 1035940071327055948) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321435) (lf 828750302432985110) (lf 15101321435) (lf 15101321435)) (lf 3350935)) (node (node (lf 1008894837821505680) (lf 864785692227010604) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235375299) (lf 82472767504396) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 828759099868315690) (lf 131407277777123) (lf 131407277777123)) (lf 3416479))) (node (node (node (lf 221195) (lf 102263641784378) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 7379535399074901999670) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 96768432144426) (lf 114912724082829) (lf 114912724082829)) (lf 2040053)) (node (node (lf 10403094675) (lf 94563771711512) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 109964048269376) (lf 169328347856932) (lf 169328347856932)) (node (lf 47834326425623) (lf 1044931879968833548) (lf 47834326425623) (lf 47834326425623)) (lf 3227925)) (node (node (lf 103914654638235) (lf 102265050841116) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691405471) (lf 125358956118106) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179297) (lf 999900282413105174) (lf 123710025179297) (lf 123710025179297)) (lf 3490121)) (node (node (lf 12013854883) (lf 123156845821996) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 87970862596116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 8191246178216592326704) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 109960223064088))) (node (node (node (lf 112711552868493) (lf 1035937874518523976) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 9150503894947532996662) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376005711) (lf 13557497930) (lf 6376005711) (lf 6376005711)) (lf 206716307161176)) (node (node (lf 10000416900) (lf 1026920777309929496) (lf 10000416900) (lf 10000416900)) (node (lf 101717107859607) (lf 8265123235300205346880) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498056) (lf 1044917586854330388) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3277089)) (node (node (lf 2080595991) (lf 136349911810076) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 1035947767908483158) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 999900282681540634) (lf 15772475619) (lf 15772475619)) (lf 3424613)) (node (node (lf 125905692565637) (lf 9150593961442522431532) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035937878814244998) (lf 87970996813846) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407546245323) (lf 936859785516154954) (lf 131407546245323) (lf 131407546245323)) (lf 85770967367708)))) (node (node (node (node (lf 1204363) (lf 105562176487476) (lf 1204363) (lf 1204363)) (node (lf 162730942447652) (lf 1026926274868150324) (lf 162730942447652) (lf 162730942447652)) (node (lf 1044953874296258756) (lf 118757591285786) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7449960527)) (node (node (lf 1302663) (lf 125353386082390) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 9150611981338590085174) (lf 16040452263) (lf 16040452263)) (node (lf 6510223433) (lf 114362765934666) (lf 6510223433) (lf 6510223433)) (lf 16510730430)) (node (node (lf 50031738724379) (lf 119852807929880) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 9150593976835685220424) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794715) (lf 882806691967041556) (lf 794715) (lf 794715)) (lf 3506485)) (node (node (lf 53330676293657) (lf 7379517379178834346028) (lf 53330676293657) (lf 53330676293657)) (node (lf 6644342851) (lf 16443293766) (lf 6644342851) (lf 6644342851)) (node (lf 9003074085041039229124) (lf 882806693040783396) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391859))) (node (node (node (lf 11074183301) (lf 918834388602028086) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 15704342580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 114360215797796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1666396739890462770)) (node (node (lf 14026940557) (lf 85765396856856) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 119859250413626) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 7305604284502109274124) (lf 1728595) (lf 1728595)) (lf 3195149)) (node (node (lf 1286173) (lf 85767678754844) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 8412697194487219961932) (lf 12953559213) (lf 12953559213)) (node (lf 14967070927) (lf 6125057705276382412822) (lf 14967070927) (lf 14967070927)) (lf 3473729)) (node (node (lf 1008911880453062800) (lf 7527172396562072010796) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 11953832472922519257092) (lf 91268860657676) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777063) (lf 1044931881982099498) (lf 131407277777063) (lf 131407277777063)) (lf 112159246352395))) (node (node (node (lf 1269899) (lf 900825487650652224) (lf 1269899) (lf 1269899)) (node (lf 103915460059277) (lf 8412553067204515938358) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 15570649130) (lf 130306155323589) (lf 130306155323589)) (lf 8121147479)) (node (node (lf 12013723795) (lf 100059182432280) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 112163071557696) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 936849886958714892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227927)) (node (node (lf 88521223348365) (lf 109961632350236) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575607) (lf 125359358771296) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976446263456) (lf 7969885235038023893014) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342673)) (node (node (lf 8338730055520019054755) (lf 136350985551916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56629748359235) (lf 96766955749396) (lf 56629748359235) (lf 56629748359235)) (node (lf 136904835899593) (lf 1044953872617635888) (lf 136904835899593) (lf 136904835899593)) (lf 9060401176))) (node (node (node (lf 112711552966797) (lf 981896878013235276) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 125356540198966) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1900728) (lf 7449731143) (lf 7449731143)) (lf 136905775456473)) (node (node (lf 47832447000599) (lf 12885426200) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 9150566950839874437184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644833497) (lf 6051252713483388846100) (lf 16644833497) (lf 16644833497)) (lf 3408169)) (node (node (lf 6375596055) (lf 8265123215508996046876) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 1117018059967332438) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442787) (lf 127555698163744) (lf 15772442787) (lf 15772442787)) (lf 3408231)) (node (node (lf 125355399856260) (lf 864791188308672564) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 96767089967126) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 127557845844056) (lf 131407411962027) (lf 131407411962027)) (lf 94567060111404))))) (node (node (node (node (node (lf 286739) (lf 918828891043889196) (lf 286739) (lf 286739)) (node (lf 6912663591) (lf 1035927976698888244) (lf 6912663591) (lf 6912663591)) (node (lf 1477229061658452036) (lf 111060741341206) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1062978719843958954) (lf 1044943978355015748) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7527046286980775231620) (lf 1138774) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 1008906378532274230) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 108864805060676) (lf 13893198023) (lf 13893198023)) (lf 1121531563521933496)) (node (node (lf 819742003734659206) (lf 13422362648) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 9150503904843137646664) (lf 136902151184567) (lf 136902151184567)) (node (lf 6107586635) (lf 6125057704176870785044) (lf 6107586635) (lf 6107586635)) (lf 3195179)) (node (node (lf 14966595743) (lf 9150593952646429409308) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171377) (lf 9150639022727563657306) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603336999258325028) (lf 7969741127546529169444) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441003))) (node (node (node (lf 1597603) (lf 425995) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1008916274136809524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 108862389141536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040911055)) (node (node (lf 1695919) (lf 1026940571136852058) (lf 1695919) (lf 1695919)) (node (lf 401453) (lf 9150449853951027707962) (lf 401453) (lf 401453)) (node (lf 123709085573325) (lf 122060286967896) (lf 123709085573325) (lf 123709085573325)) (lf 3195139)) (node (node (lf 102815008792731) (lf 1035953265466703896) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 125358016593996) (lf 105015911276699) (lf 105015911276699)) (node (lf 630813) (lf 1071957876316946452) (lf 630813) (lf 630813)) (lf 3359035)) (node (node (lf 123705863954589) (lf 8486322023603420708908) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624713411) (lf 2007272) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 891813892429758502) (lf 1892455) (lf 1892455)) (lf 3424633))) (node (node (node (lf 188423) (lf 1008906381149601846) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 126450683002932) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448843) (lf 107763280150566) (lf 5436448843) (lf 5436448843)) (lf 2023651)) (node (node (lf 1543675923) (lf 85767678558232) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 136351925076026) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 7969732107153134878732) (lf 14698569923) (lf 14698569923)) (lf 3162383)) (node (node (lf 1946378261) (lf 100066027552796) (lf 1946378261) (lf 1946378261)) (node (lf 35738356244535) (lf 14630469718) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 6494019608349008805910) (lf 53332690018337) (lf 53332690018337)) (lf 3342661)) (node (node (lf 3422871587) (lf 8633977040986658373676) (lf 3422871587) (lf 3422871587)) (node (lf 125907840344261) (lf 108861046964236) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941351) (lf 882806693846089776) (lf 135805726941351) (lf 135805726941351)) (lf 94567060045848))) (node (node (node (lf 80999653353768227677749252) (lf 1026926277217255488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 109963377180726) (lf 103915728511117) (lf 103915728511117)) (node (lf 936861435992506508) (lf 114361021104176) (lf 936861435992506508) (lf 936861435992506508)) (lf 2040055)) (node (node (lf 1220629) (lf 125351036878872) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 119859653066816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 1044957168736649228) (lf 66526426882121) (lf 66526426882121)) (lf 3195163)) (node (node (lf 846764701413228684) (lf 9150503880653881835548) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325111) (lf 128658162139236) (lf 12819325111) (lf 12819325111)) (node (lf 6913040483) (lf 828750302701420570) (lf 6913040483) (lf 6913040483)) (lf 3277151)) (node (node (lf 6778363941) (lf 8265123224305089069100) (lf 6778363941) (lf 6778363941)) (node (lf 98531217785703672605851654) (lf 111060607123476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080077512) (lf 909834889216999492) (lf 136355080077512) (lf 136355080077512)) (lf 128651921014808)))) (node (node (node (node (lf 1138821) (lf 981879285827190828) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 981886979388424244) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035271) (lf 15570485270) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726061) (lf 7969930297422576746566) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187975) (lf 15301959780) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 1116992771199778870) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 15570862148) (lf 16040714439) (lf 16040714439)) (lf 1941693)) (node (node (lf 819742003734659206) (lf 704536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16644513974) (lf 125357748158536) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066907) (lf 7010501419716539875348) (lf 122610245066907) (lf 122610245066907)) (lf 3440941)) (node (node (lf 12819095703) (lf 11543150636) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305118384) (lf 16442900502) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474425509) (lf 1044928583044513828) (lf 128108474425509) (lf 128108474425509)) (lf 3375473))) (node (node (node (lf 2483134469) (lf 119855827861556) (lf 2483134469) (lf 2483134469)) (node (lf 129205167038635) (lf 1026932871938015284) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410282221763) (lf 91270471270436) (lf 120410282221763) (lf 120410282221763)) (lf 24696963152)) (node (node (lf 3288473613) (lf 1026943869403299936) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 8486403096093294919738) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556881) (lf 15973810286) (lf 123709085556881) (lf 123709085556881)) (lf 3318163)) (node (node (lf 120409073885339) (lf 7379472334386467536924) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221082) (lf 981896874993303628) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 1044953870738587668) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244351)) (node (node (lf 123708011454621) (lf 8043618180232095678508) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161600707) (lf 16443572408) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 7969885243834116915238) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539321))) (node (node (node (lf 1368199) (lf 918836587625283642) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 1035951066443415604) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448781) (lf 118758396592166) (lf 5436448781) (lf 5436448781)) (lf 1859763)) (node (node (lf 3422740499) (lf 819749693805658136) (lf 3422740499) (lf 3422740499)) (node (lf 12550824099) (lf 8412724206189379584058) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1044928581433901068) (lf 52232775720983) (lf 52232775720983)) (lf 3293455)) (node (node (lf 1946329101) (lf 8412535038512355262492) (lf 1946329101) (lf 1946329101)) (node (lf 11732412989545260630046) (lf 15704342614) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510223393) (lf 909828289865531414) (lf 6510223393) (lf 6510223393)) (lf 3260743)) (node (node (lf 12013838499) (lf 9150503889449974857772) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878649893058) (lf 15570403340) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8781695141208057757862) (lf 127555698294832) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 100059182202891))) (node (node (node (lf 112709673787525) (lf 13422911560) (lf 112709673787525) (lf 112709673787525)) (node (lf 6936768500368374268044) (lf 112162400469046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 12752191550) (lf 1695823) (lf 1695823)) (lf 2023607)) (node (node (lf 85771907383428) (lf 100061329932312) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957911) (lf 128655746220096) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287234073) (lf 6272568606372032331796) (lf 53332287234073) (lf 53332287234073)) (lf 3178785)) (node (node (lf 2214846487) (lf 125354795368476) (lf 2214846487) (lf 2214846487)) (node (lf 12819292319) (lf 136355146301546) (lf 12819292319) (lf 12819292319)) (node (lf 15772459235) (lf 7305658335394219212826) (lf 15772459235) (lf 15772459235)) (lf 3514795)) (node (node (lf 55528357404677) (lf 9150566939844758159404) (lf 55528357404677) (lf 55528357404677)) (node (lf 127007486189767) (lf 15570468884) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545429098538) (lf 972886383511928902) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 819740903148535836)))) (node (node (node (node (lf 1204359) (lf 1116987274648551468) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 12885426228) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668971721) (lf 96767358402586) (lf 128107668971721) (lf 128107668971721)) (lf 1067481769849749676)) (node (node (lf 1302667) (lf 119855827861590) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 9150566945342316298294) (lf 12819226795) (lf 12819226795)) (node (lf 5436448841) (lf 122059079008326) (lf 5436448841) (lf 5436448841)) (lf 16577716415)) (node (node (lf 48930482233365) (lf 15435874328) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638576050203) (lf 8486484168583169130568) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244826) (lf 6494019607249497178132) (lf 122060489244826) (lf 122060489244826)) (lf 3391797)) (node (node (lf 35736342732825) (lf 1026915279751774252) (lf 35736342732825) (lf 35736342732825)) (node (lf 869298094524989600) (lf 16443113520) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 130307766132901) (lf 7674638258362913259556) (lf 130307766132901) (lf 130307766132901)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 136348502523956) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 15033172020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 107763145932836) (lf 129207314800843) (lf 129207314800843)) (lf 974947)) (node (node (lf 5436219409) (lf 1117018060974129252) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 8412634134196832010298) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322190992) (lf 828744804203675660) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 864776894657495068) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559227) (lf 1053954470104973388) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195679) (lf 7305631311597431685142) (lf 123710025195679) (lf 123710025195679)) (lf 3375425)) (node (node (lf 1008911880453079196) (lf 8043645201829859950636) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8338874188302428700867) (lf 84671790792716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643271) (lf 7305703380186586021930) (lf 128108608643271) (lf 128108608643271)) (lf 3383707))) (node (node (node (lf 352267) (lf 1026922978682372154) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 102266795671606) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871749) (lf 12349423658) (lf 130305886871749) (lf 130305886871749)) (lf 2007269)) (node (node (lf 12013707411) (lf 1026915279751708696) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 8265042170506912530496) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 882806691430170636) (lf 52232641372183) (lf 52232641372183)) (lf 3277077)) (node (node (lf 86322065875085) (lf 8043618171436002656284) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575611) (lf 126458467762266) (lf 12953575611) (lf 12953575611)) (node (lf 123710025113761) (lf 127555698081814) (lf 123710025113761) (lf 123710025113761)) (lf 3162443)) (node (node (lf 15235080355) (lf 125355869110316) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 90169885884436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835916005) (lf 1044943977012838448) (lf 136904835916005) (lf 136904835916005)) (lf 112159246352408))) (node (node (node (lf 95118293049477) (lf 1035937874786959432) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 12214517814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747535) (lf 13960151120) (lf 7449747535) (lf 7449747535)) (lf 25233924214)) (node (node (lf 85771907383428) (lf 12482723864) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 8412697187890150195264) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930377) (lf 828747003763834900) (lf 136904298930377) (lf 136904298930377)) (lf 3227943)) (node (node (lf 4228112411) (lf 981870486714236956) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 1053962166686400598) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 127555698114586) (lf 15504007363) (lf 15504007363)) (lf 3457381)) (node (node (lf 94569074278532) (lf 8486529189186280128556) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177416278150) (lf 90170020102166) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407546245291) (lf 972891881070067792) (lf 131407546245291) (lf 131407546245291)) (lf 981870489734168604)))) (node (node (node (node (lf 1335435) (lf 109960491499572) (lf 1335435) (lf 1335435)) (node (lf 19864535076) (lf 1035933474257109044) (lf 19864535076) (lf 19864535076)) (node (lf 1044953874766045382) (lf 90170691190816) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 7449960495)) (node (node (lf 1433735) (lf 126452897726550) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 9150639002936354357302) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 118760812511306) (lf 53331750363153) (lf 53331750363153)) (lf 16510599358)) (node (node (lf 85231410240267290920763402) (lf 125351037157400) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559979) (lf 8634112164368642523208) (lf 105016045559979) (lf 105016045559979)) (node (lf 745549) (lf 891813891221798932) (lf 745549) (lf 745549)) (lf 3522869)) (node (node (lf 87046200935750735069642768) (lf 100067101294636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 16443326538) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229092) (lf 127555698196516) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424627))) (node (node (node (lf 13221666949) (lf 12214919222) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 16643981364) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 118758262374436) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023669)) (node (node (lf 11879587985) (lf 819740897712504856) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 7969687071156861091852) (lf 6107619411) (lf 6107619411)) (lf 3244301)) (node (node (lf 18143888236565) (lf 1026906483658752028) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 9150566957436944203852) (lf 12953559197) (lf 12953559197)) (node (lf 14967070879) (lf 6493992586751244533782) (lf 14967070879) (lf 14967070879)) (lf 3522881)) (node (node (lf 1335331) (lf 109962706092076) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 93467883945996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 855785095679164458) (lf 128108608413863) (lf 128108608413863)) (lf 9060401163))) (node (node (node (lf 1400971) (lf 12886007872) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 7379562420672666271798) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 12349472816) (lf 114912724033677) (lf 114912724033677)) (lf 8121147447)) (node (node (lf 14161207443) (lf 102258474123288) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 8043699256020504772672) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 999900281742016524) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 103914654638221) (lf 8486403079600620503068) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575599) (lf 126458870415456) (lf 12953575599) (lf 12953575599)) (node (lf 123709958062240) (lf 1044943975268007958) (lf 123709958062240) (lf 123709958062240)) (lf 3277139)) (node (node (lf 1351717) (lf 981879282807259180) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 12349243412) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 891817192172601406) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 119855827861528))) (node (node (node (lf 6346382602072256233604) (lf 1008918475777507404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 126456051843126) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 15973417070) (lf 14027448523) (lf 14027448523)) (lf 136905775456441)) (node (node (lf 47832447049751) (lf 981890277923356696) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 9150639008433912496192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644776136) (lf 6125039689778361270292) (lf 16644776136) (lf 16644776136)) (lf 3424553)) (node (node (lf 6375858207) (lf 8412697168098940895260) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421857) (lf 8412724223781565628506) (lf 106115691421857) (lf 106115691421857)) (node (lf 8634112179769926238370) (lf 7969885240535582031904) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424615)) (node (node (lf 1026915284114751620) (lf 900819985864507444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 12349259798) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 1071975470918910040) (lf 131407411765419) (lf 131407411765419)) (lf 819749699241558060))))) (node (node (node (node (node (lf 548883) (lf 11543830572) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1116992771199516724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 114359276273686) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071985919098699946) (lf 1044946177378304068) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385041) (lf 14630838362) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 1026920777310191670) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 111063828348996) (lf 14966972619) (lf 14966972619)) (lf 1121531563521802424)) (node (node (lf 86871553228934) (lf 109956934729752) (lf 86871553228934) (lf 86871553228934)) (node (lf 12886417590) (lf 13422477384) (lf 12886417590) (lf 12886417590)) (node (lf 6107521051) (lf 6272631656766815633428) (lf 6107521051) (lf 6107521051)) (lf 3260715)) (node (node (lf 10671579287) (lf 819749693805723692) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171361) (lf 9150621013826612281444) (lf 106115557171361) (lf 106115557171361)) (node (lf 1603336999258325028) (lf 6494019616045590200356) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 1138740) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 1026930672914726964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455107) (lf 114359947362336) (lf 113813212455107) (lf 113813212455107)) (lf 16040911023)) (node (node (lf 7600842271574581133446) (lf 1053962168632688730) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477613) (lf 7527172404258653405242) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573321) (lf 15571026008) (lf 123709085573321) (lf 123709085573321)) (lf 3227907)) (node (node (lf 120407194837147) (lf 1117021358502264856) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 126457528238156) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1044942875622146068) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 123708011454623) (lf 7379535393577343860780) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161584323) (lf 16443621486) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 999900283486847014) (lf 56631493189671) (lf 56631493189671)) (lf 3449251))) (node (node (node (lf 319495) (lf 1026920779659116598) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 1026940568519524404) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921869) (lf 108862791794726) (lf 44535388921869) (lf 44535388921869)) (lf 2023635)) (node (node (lf 1812111379) (lf 1026906483658555416) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 981886979388653626) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 1044925282898968588) (lf 14698569875) (lf 14698569875)) (lf 3211535)) (node (node (lf 18143888187405) (lf 819740899860201500) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 15033172054) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332689952801) (lf 8191147084731138834454) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 6644097059) (lf 112161729380396) (lf 6644097059) (lf 6644097059)) (node (lf 112713432342661) (lf 111060070252556) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143297191) (lf 891813893100847152) (lf 131407143297191) (lf 131407143297191)) (lf 9060122648))) (node (node (node (lf 81000833945388945089052676) (lf 1035933476472012864) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 8043681236124437119030) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697804) (lf 118759067680816) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16712130791)) (node (node (lf 29139004465171) (lf 126450682724376) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512780695877238806) (lf 123158187999296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106505241) (lf 5682272796012252938260) (lf 48934106505241) (lf 48934106505241)) (lf 3244315)) (node (node (lf 846763051944411276) (lf 10469687324) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819325103) (lf 136354743648356) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 7305631313796454940698) (lf 7181475939) (lf 7181475939)) (lf 3318163)) (node (node (lf 6778429477) (lf 8412697176895033917484) (lf 6778429477) (lf 6778429477)) (node (lf 98531217821735768226848774) (lf 114359142055956) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1925227) (lf 936856486981271620) (lf 1925227) (lf 1925227)) (lf 136348502523928)))) (node (node (node (node (lf 1204357) (lf 1008900883859898412) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 1008908577555300404) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013061) (lf 87971265249306) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676941) (lf 1044949476047454278) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 8265123229802647207990) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 111063962566726) (lf 16040845519) (lf 16040845519)) (lf 16376496316)) (node (node (lf 18143619768341) (lf 14630469656) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261814) (lf 126457259802696) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 7305649324896429572116) (lf 122610245001371) (lf 122610245001371)) (lf 3457325)) (node (node (lf 14966579351) (lf 94563771777068) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118368) (lf 16443015204) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 130307497681093) (lf 828759099465662500) (lf 130307497681093) (lf 130307497681093)) (lf 3408241))) (node (node (node (lf 4630618117) (lf 123154362794036) (lf 4630618117) (lf 4630618117)) (node (lf 129205167055019) (lf 1117004865827602484) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 93469494558756) (lf 129206375243971) (lf 129206375243971)) (lf 24696963120)) (node (node (lf 5435957261) (lf 1035951068658057312) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 8633977048683239768122) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 828743704692031500) (lf 123709085524113) (lf 123709085524113)) (lf 3326211)) (node (node (lf 120409073901723) (lf 94568469331996) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 1008918473160179788) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913153249393756454942) (lf 1044957169273520148) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277119)) (node (node (lf 123708011454609) (lf 7379562415175108132908) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235342531) (lf 134705745428568) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 1044943976341749798) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3187075))) (node (node (node (lf 1630343) (lf 12483354682) (lf 1630343) (lf 1630343)) (node (lf 103915728511147) (lf 1035953265466703924) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082885) (lf 122056931524646) (lf 114912724082885) (lf 114912724082885)) (lf 1728691)) (node (node (lf 5570224147) (lf 864785690750451736) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 9150639005135377612858) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 828759097855049740) (lf 48934106488855) (lf 48934106488855)) (lf 3326223)) (node (node (lf 88521223397525) (lf 8486322014807327686684) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405495) (lf 16643981398) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738332016672) (lf 936849887629803542) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3342663)) (node (node (lf 15235063971) (lf 11543429164) (lf 15235063971) (lf 15235063971)) (node (lf 918844288368394372) (lf 82473304375316) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076843046387410583718) (lf 7305766433879904206896) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 102263641554968))) (node (node (node (lf 95118293082253) (lf 109960223178824) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 8043699250522946633782) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465227) (lf 13154844740) (lf 5436465227) (lf 5436465227)) (lf 16577781943)) (node (node (lf 85771907383428) (lf 981884780365135896) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091751) (lf 136352327729216) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769369) (lf 6493929535256949604372) (lf 66526963769369) (lf 66526963769369)) (lf 3211553)) (node (node (lf 4228128799) (lf 126454307012636) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 1008926169741606998) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789635) (lf 1044928582373425178) (lf 15369789635) (lf 15369789635)) (lf 3375461)) (node (node (lf 55528894275589) (lf 8412724198492798189612) (lf 55528894275589) (lf 55528894275589)) (node (lf 927851487757353094) (lf 130851816718356) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1630361895557480490) (lf 999907981276201030) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 10470088732)))) (node (node (node (node (lf 1335431) (lf 100064618266676) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 981890277923356724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211819716) (lf 12349292570) (lf 972891882211819716) (lf 972891882211819716)) (lf 1957999)) (node (node (lf 1433739) (lf 119856096297046) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 8486529194683838267446) (lf 16040452267) (lf 16040452267)) (node (lf 44535388905489) (lf 15570878534) (lf 44535388905489) (lf 44535388905489)) (lf 16040845503)) (node (node (lf 10330573015638421454868) (lf 15704342552) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1414164371814629418) (lf 9150566955237920948296) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489179290) (lf 828755799856988180) (lf 122060489179290) (lf 122060489179290)) (lf 3424565)) (node (node (lf 53328528777241) (lf 1035922479140732972) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 2007224) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 7969786163542802956324) (lf 128108474179749) (lf 128108474179749)) (lf 3539313))) (node (node (node (lf 11074117765) (lf 837769595309211702) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695816810634) (lf 15301640244) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 108862657576996) (lf 129207314768067) (lf 129207314768067)) (lf 974899)) (node (node (lf 10805715085) (lf 1117019160485757030) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 9150503897146556252218) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322158224) (lf 1044917586317459468) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 900805692213329948) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107373) (lf 1117004865827684428) (lf 12685107373) (lf 12685107373)) (node (lf 15101321423) (lf 7969714098252183502870) (lf 15101321423) (lf 15101321423)) (lf 3408193)) (node (node (lf 8265006124671624773776) (lf 8412580083304722071596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1613893) (lf 87970325725196) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 7969786166841337839658) (lf 135805726957799) (lf 135805726957799)) (lf 9059893259))) (node (node (node (lf 614411) (lf 1035930177937129530) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 837769592020877366) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 108863060230186) (lf 112713566560397) (lf 112713566560397)) (lf 2023543)) (node (node (lf 14161191059) (lf 1035922479140667416) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 8486403099391829803072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65427317907479) (lf 891813890684928012) (lf 65427317907479) (lf 65427317907479)) (lf 3162391)) (node (node (lf 103914386186389) (lf 7379562406379015110684) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691372719) (lf 128657491050586) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709622460577) (lf 7969876227838769135638) (lf 123709622460577) (lf 123709622460577)) (lf 3260747)) (node (node (lf 12013887651) (lf 126455380754476) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878649892996) (lf 91269397528596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608659657) (lf 8781541988576371720240) (lf 128108608659657) (lf 128108608659657)) (lf 1105944))) (node (node (node (lf 112710479093893) (lf 13691314252) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 119858981978166) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 14497022040) (lf 5302214727) (lf 5302214727)) (lf 206716307161176)) (node (node (lf 10470203524) (lf 102260353220632) (lf 10470203524) (lf 10470203524)) (node (lf 105015642841255) (lf 8486484164185122619456) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354476007624) (lf 7305604288900155785236) (lf 136354476007624) (lf 136354476007624)) (lf 3309863)) (node (node (lf 6375596059) (lf 1026906483659030556) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 1035953265466703958) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 1044953871141240858) (lf 15504007331) (lf 15504007331)) (lf 3539301)) (node (node (lf 125355869642914) (lf 8634103141776224976940) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177349128326) (lf 91269531746326) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307900137643) (lf 999913478834339920) (lf 130307900137643) (lf 130307900137643)) (lf 1026906486007955484)))) (node (node (node (node (lf 1597579) (lf 112159246352436) (lf 1597579) (lf 1597579)) (node (lf 19864616996) (lf 1116998268757737524) (lf 19864616996) (lf 19864616996)) (node (lf 1044953874766045380) (lf 91270202834976) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 16040943847)) (node (node (lf 1695879) (lf 136348502523990) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 7379562422871689527354) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 15570911306) (lf 5436416017) (lf 5436416017)) (lf 15973728446)) (node (node (lf 85232590831888008332066826) (lf 126450683002904) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 13690912844) (lf 105016045559963) (lf 105016045559963)) (node (lf 745501) (lf 936849887495585812) (lf 745501) (lf 745501)) (lf 3359031)) (node (node (lf 87046201075363972919820304) (lf 819749695953223724) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5570617411) (lf 16443375696) (lf 5570617411) (lf 5570617411)) (node (lf 9003056068993060733092) (lf 1044949473765752868) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 12214951990) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 119852807929908) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 15570599972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007267)) (node (node (lf 14027071633) (lf 864776894657298456) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 125356808634426) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 828750301761896460) (lf 6107586627) (lf 6107586627)) (lf 3260685)) (node (node (lf 18143888236557) (lf 1035913683047710748) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 9150593979034708475980) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 828753600967917590) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3547567)) (node (node (lf 2617548835) (lf 8043681230626878980140) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 96766418878476) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526599) (lf 127555698245674) (lf 131407143526599) (lf 131407143526599)) (lf 85763786211335))) (node (node (node (lf 1663115) (lf 12886040640) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 105565330604086) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 107763951239216) (lf 130306155323533) (lf 130306155323533)) (lf 7986798679)) (node (node (lf 12013756563) (lf 426008) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 8265060184905422045248) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 127555697999884) (lf 53332287348809) (lf 53332287348809)) (lf 3326231)) (node (node (lf 103914386137229) (lf 112160655638556) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 128657893703776) (lf 12953575583) (lf 12953575583)) (node (lf 123709957996704) (lf 7969903249436533407766) (lf 123709957996704) (lf 123709957996704)) (lf 3359063)) (node (node (lf 55528357404707) (lf 1026915279752052780) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687899719) (lf 104463537258516) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093924) (lf 999903583229689918) (lf 136355080093924) (lf 136355080093924)) (lf 123154362794008))) (node (node (node (lf 7526974222789667537028) (lf 1053954472051294284) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 128655075131446) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 107764890763326) (lf 14027448519) (lf 14027448519)) (lf 136905775325369)) (node (node (lf 84022336846697872777953286) (lf 1008911876090232856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 112163608428616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007624) (lf 828750302298767380) (lf 136354476007624) (lf 136354476007624)) (lf 3457321)) (node (node (lf 10805829787) (lf 8486484144393913319452) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 9150593986731289870426) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 1044953871543894048) (lf 1876069) (lf 1876069)) (lf 3457383)) (node (node (lf 125355869642884) (lf 12214255668) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 104463671476246) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458690250) (lf 127558248497246) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 837764097751072812))))))
set_option maxRecDepth 524288 in
private def p32889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c21d4217809a085a109c04d042508460268210842b013410a423b80ba08ea119c05d046508d602e8234846f017411b4e3580ba38d211cc05d04711a0e329868287e3013c1f8410d8096043203fc05900fd01f602c807c8107016404141078096041a2cdc6550b35168e32a85a28b3f19542cf45a18caa1682342c6530d091a1e32986869c4b016c712413580b604d2099c05b02650fce02783f287eb013c1fa4e5b8756396a70dc04d1c353d9614e8edc9ec7183c3474f6180a6031c09e811c9ebf15e40134f5d88ba12ca7adc7190e1f1e543874f598d1e183c0fc4f578c260cec1374f558302042a7a9c33b1c593d4630984629c9f15547274f4f8d1e0cec0d84efd82b600d407b4767830a154c0d943f7809e0fda374cefd0dd11cc605f84b28e5b1d9c39846f58dea1e7c39646e38d721ebc3714f4d80a202b4122802d00c93d2e062810f01fd3d2613a80b905713d1e01183d49e8b016c0c58f409e87079c7194e3780ba38da774c48b0ba5022629780891dd21d92365c6cb01113c260238f089e83030479fc481014d3ca60048f290d793cf6053801b020d3cee14882b88dab1e2c36a4f39817605a279bc7970e7e1cf41bc4f35809a10342de83f481df00f40774f3380ba0a2c053443d80be10f2762c0891d8a040221fc05f087d3cbe0ba80531e5d3cc604980a505693cbe06582df1dad3cb604982b89d973b2c0324f2b8aae12da367c6cf01113ca63cf86a69e4f023c05082b48d8b1b14044479b8f661e6c31d4f2587460f3a791c03b01d91cbe3c5872e9e43028415c4f1f847a0ac2784c0cb02e6015418a82df023a3c2478ec6db0dcd1c263b387088213012c0844f1b8096063c0834f1981d2282a3a1c79f0e853c5e0e58272820b03440824f1580960604083474f8e661d3a789c37f05713c467548ede9d973b2c0444f0f806e095c786c1cb03e91b1e36380889d7b0c540448ebd02393c2e1bf83029d8707247614f09819603fa112c31504493ade0268eb69e0f028477d4f0580aa089238ac7b30e293c0e06981689e030a8c1bc4eff8e7a19e439f87ac8e4f1ecc3934efd8f161c1a77dc08f05713be61608eaa9def1a04188475b817a0ae2361c75b0e661b0a1f7c04f08fe0e8c1f74ef5807603ca360c7090ece1b02779c0b904c20ac2778c7a50e713bbe51d891701d225c2355c70900121d9c3554eed851a083a775c7190dff1e5437f4ee98f161b2a773c04b01a2042275bc28d1d6d3a6616081e31d313b9620684b29dc70aac1ba47a58f4e1e92366c6cd01111c9616082d48d6f0dd435b87249dc306b41c84edf85820b4a76ec483014d0416025818d02093aee1608e988e0b089c0448ebb0e091c0e3d787029db71e7c37a4ed9831a0bc4085c04b02153b5e02280891d8a040a74cc2d31d320c6276ac7b50e493b4e05f855703713b461698ea90ce91c5638a82d28d771ec435d4e598c7639643b74ecf8f621c12766c1ad07293b2e36287af0d711b2636480888e971e7c3a54ec980be3b1e23e80a68dbb1b7404446db8f3e1b6a762c6db0f3e1b2236ec6cb0dba03fa36bc7af0dad3b0e14c804d05de083a760c78b0dd13afe1c081b08dcb1ec437247478f5e1d1a75ec6e51d771ec436347578dd21e2c3ab4eb98dda067209bc05b026d1b463d886d09cb31ed43cc41ff80ba07fa37bc05f1cb11ab635686f68f071ecc3c1410585e204120ffc295046d07de0fb801103fd04e602d80d902713ade0e4820e8f27013414c81c904211ace35987929d6b013c1d183f29d67004c01281f49d63016c09c47238916156235ac6b50e453a6674c87249d5f074c0ea86509cff0cf473f4ead80e211aa746ce8d0e493aae16a8ea98f463a9e3d987148d631e94358873906e93a963348653060a1a1a751ce5d004d1ade35b87349d43066c1bb4e9f85ca3a7639a871f8f6a1c7a74dc19906ed1c5e38b83770d621ce274cc7b50e253a5e07d82e49d2b0afc10282e28f3b1e7431d4e938cca1a6a08bc0fb022d3a462738c089d1f00ec0fc4e8d8f6a1e82745c1ad0ac11d7e3da875e9d130cb419782cd04693a1e3d387169d0b0084011857c9d0701c40d581649d03076414b82349cff06a403881649cfb18fc71c4e7b852a08ca73cc293046939de2608741877600243a087af0d4512e6305843108c512c62588093097139d60078023079d39ce196833100ba072c14a82349ce3072c12a82329cdf0d541964e6d81aa03b2721c3ab1c8539ae076802103f539a619b83309ccf023c049853e9ccb0cec3474e6387fe325a730c04f07dd1d363a686dd8f161b7272fc099013e009a72ec1cd039e194272dc04f090a0fba72cc487087d395e02786830cce0fda72ac6810a01394e24780a69ca3035c2644e4f890239360c2853e9c97008c07a47638f5e1d8a0ddc08d013606da0dac1bb011e06d2724c6530cca1a1a723c555090212da722c0bd07160ae2721c05f090a10e2720c05f074a113c23e84389c7f184c3208e3d867e1a3a71dc6411c730cf43474e37852e08da71ac1d1046538ce33a85831c631e8c3b8c7b30ee138be3208e2d8c261a3a715c0d701c2058a714c4a7095e029a713c65b09d219da712c0e10269388e32e86769c4319dc31b82d29c3f0a9c3194e1d858a0d1418b4e1b83a20a4c10b4e19854e091a70bc2050435385624a849b167d) (ReplayFast.packedGroup 6 0x209a442c01b001a03b4847805d00b61f644288827058a0b54389871f110a198c07d82e519da0c546734e978cc63a5a849c0590036003402d80f302c14246006801d03e9423e04a801b021942362d98650a1170cec02c800d00ba007473287799fd209d2395c223063617b43bc872aa113003400e81fa8d6b0b9435a8674a10f1c9c39046b58d6a1eb2842c4b708cd03d600d800d01e9420e04b808b0569330e0a18cc2a1030a4c0e88210a0ff0a3483c507d8072020283dc1d703b2194283cc1c9042141de816833f00fd41d606084b48d47011c0df86a29f6f0e8c7db507387160ac21f3c5a907cd41c60c48327026541be05e906d8306029a835c4550d1d41a605e9067830a029a832c48d07e9418e14582b4a0c3072c1194e2183060a3c1c1836e9b9f0e2c1c08dce87c3032c0b980450d8e1b2476b86a51db60f84103473986ee1cdc39c8ea70f4a388282fce310ce9417601f8f8ea0b74134053805b0661416680085eca0af18bc82ac6b30f512a662b2856915313c16303860b08711a1e18386868d83090403286c11e09414e0b980cb02394146147836ea09f00cc075504d80ba0a54053504b8532083a824c45f0969411e22f902ca08b037c7584ec5808a3b122bac575208719bc3285041855e0cec309807304e5070613d81c1047e089a81fc18701b20432817c485205d40f60c48327052a0dba15dc26701720202159c2bb01220aca81dce870e7140e61a782c7065540de03d8168a06b0e547ce8560a06715942c140f781a604ca078c0f7001e03c2818c2971ce140be1d583f08b0f16043aa878487af18e42c343cd879a004c1eb502d81760202815c3a5079d40a603d812d02cd409e325859d0b3600fc1d383cea04b08b4734502380e6119a810c56d0bfd407e0d6838ea03b10c4289501b825a145280cc571004d405e1e2846aa02b19547b150138ae215bc01350118c8e144a807c3370d1d40367788376834b06ac0d280a6a0170d0c1bb5009845a1802803c22d06554016160831aa007015c02a8ffea0031e943c24fff8ace17ba7fec4890c513fee02c80b7014d3fe600781f49fef39fc19e80a71feb01640b24ff38d1a118a7f8c3a3081239827f7c03900fd3fb621e843f074a11aa7f5c03b03f51d2635d87489e7f061405f8f3e8daf00ac02280ab1fd61df436b86b89fd7051c0324fe98caa07ea7f3c5730bfd3f961488fe3890618a27f0c05b0a6e14cc053801502693f7e0c380d902653f7630984689fb714347124fd9851e0ad27c8c0651f22067207fc17905be03fa7ebc0d302fe053c0994fd5815e00bc22580689f1318247c44fd3826604dc07085129fa30ad47e7c0a509653f3601a80f29f9706340834f5f81820ad22e1c57b1ebd16fe2df85c30ca13f2614782b69f8f19b434c4f219e4206c27e2c4f506210ebe1d783ad0ca13af602a82831d793f0e147837f1f713f061d483ce87130e243474fbf82ba1a3a7dec47f07e13eee14780bd07060ac27dcc0c105713ede20583f09f6b15540dc4fb3870a1a3a7d8c60b0c093a7674e83749f5f188434c4fad8ada166a7d5c29105613ea614882b49f4f02840d84fa5818212ca7d1c383051e1d6a7d0c19106dd3e7e1a980a69f3b0a3c0c88f409ca706447294f9b8ae618127ccc39707c53e5e01f83ce9ecb06340258f649f2b041c0118e609f2706740338f918d761bba7c7c3a907a53e3624583f69ca70a747294f8b89160fd27c4c56d0c093e1e2458e609f0b008407947a784861e9a7c1c2c1062d3e0622580669eff0b6c1b74f7d87a6183c2334f7b88fe39827bcc2d31d4e1cdc1ba4f778b720fda7bac0b7036109ae13582690d1d3dce1d18e609ee31a0427e4f6f8ca61a3a7b6c4d502053ae63628eb89ed7064429f4e779cee0dba36ac6d50d513da61d183f69ecf005c0fa4f4b891a0e8c1f84f2f8c761c4a73bc29d0d3109c61cb83e484db09c4346826c9cd700dc05b826902ba01f272bc60b0d1d392e2cb83d28f6b063408547b3804203d23d8c0bb08ba02023d7c60d04e51e9e01681c100ca1b0411343a987520e9c328479f806e09ac23080808f3b05dc36247998e3e1c4a068c0d1020d0c0634085e285f30be432483008f2b004c725478b897e39da112c05504491e1e1428f2e8f03194c72b477f807639aa3bec16d1e950476029811c80d30144034422780aa089a08fc053023d0486029812087cb01241f2406580a201921f1c04907c50fa602483e887cf01241f34207808e081a081c04502050406022810081ff011407f442580ae1092033c05100cd1dce3d3879c8edb1e9c3be46fd8f4e1bf23aac7a70ee51c2e3d9870a8d4f1e7c35346d38f3e1b4a362c7af0d891a8e3d786a28e7f1ebc3aa473d8e7e1cf238ec73f0e391c4639f87108e031cfc380476b8eda1daa3a9c76d0ea51de63ca87868eeb1e543bf47698f2a1dd231dc7b50c751d963da87808ebb1ed43bc47338e661da23a2c7330e89130e3c584c28de71e2c3b246af8f161bca352c7b10d4918ee3cc863a89871d7426140098d5e0022354c6a900111a9e35380088d4b1a9400446a38d4600227b0c16b1ec13cd623f8f349ddb01347764e8180ba3a0273cc05d1cf139ee02e8e7a9cdb00ec7364e7180ba39c2723c0bf1c8d10e602f8438810b0164042408180b202022cec6550b39083e026820e8877)) (q (ReplayFast.packedGroup 6 0x21c61838e4890c3452c430809d01360234026800b002e313472486650d0621cc0dc8c29225a176c15c887090e73a940268c4d00963024005801710e607ec61e821918ce0dfc64182df102e079c423514b90c2153c027804d0032002c1fc86650d0645847528c93189a0fec645914b07a54586046809d0936218c15c90758556319a437c5d908392186430854f0922013c43784ed083a19f4724486f9d4a1a0c276886f20e921862a78491009e002c00b84ed22c610748b085db03f621828b1c7c7105e138c41451618922013c20e85db111521860f3808d013a0ae4618804f00962fd44308c369ef30afc7bc515f85560de28a5c5d510e6126c8a5515d9036079c4324861899e21828adc04d1895456679782d2a2a7079c61348738baa176c43951518432319a613d03311374264169454f8a9e1f5a438cc6703f6086461e454f813621c404681b90a9e012c00a800b1136454c6138113022a03cc5e74c278cca309c8a88682a2a732848a88ca6913721c42a7809d0016005c0fd889b22a630f465082191f72319a8abc3430605454e44d800b002e07ec025801522a603cc8aacbd502222fd28a9c09d011a012c00a800b043203cc15c914797f604445ed489b8016005c0fd9147185a226c271882f03ce22b28a3c04d189921c633291470a9e0134182868310e241d46265151813e02348a84d858f8e0134005801703f61f840f38d84a29b01340258bf7009a04445eb4c2d809a30b283ac04f009a012c005801709da176c0fd889b20ea1f1c3f081e71a76133c6c150758016005c0fd804d0096138c422882f115a03ec0f38d3a9137002c00b81fb009a20a444d81e7185921c62a786650d06451c182907509da21be2ec914d228513b68a98871113213b4437487189c6139c43851538fbe1f4c26f87da911f223c102883ca0eb153c04f808d0016005c650866520ea1a0c6338219187a07ec8a8c5db096d453e3328682a29b44bc271914b908a0814457512fa25e1f2a8a4c04f0096329460584cf192921861558860a28f153c7245145899e21ba8a1c89d040a21028a0cc2317ba012c89fc10f17f944f600a800b01e544ee04d808d03720cf40d95139843231a281bc33f206d44de0968162a25b21c43e9819b10b5448689283d28a9f44b4340854f224144be10287e2a243027c04684b71945412612f91208a9f44b434084dd1946103c2a7471b813a023415c454f99461994329809f0136023400a800b01e644bc18290750e36153c1aa83350d3a0e4429f81b3066a027c046812d21b241240b3471b9112064c38d913586aa449e19a83908e371c6c89388228e371c6c411476ba1c61f5a38dc1930fae220c41e884f032e198c07d82c51dbe1fbc389833d0e3e0b941a190750721153e42788231112449c76f871b0ed6153a893c1dd03c6079c4039127111544ce0f181e7102144be04d808d037244bc6155131809a012c1b282c7060544be3eb888903362172896c6650d0a13e420a8c74a2571f8c3e983df0fb544a6619821918b921ce41c820510e5449e30885a2a24b013c02691238ad6173a890c2630d1d447e0278c70a23b002c00b81faa237027c04684b6a2330134025835b05f141d6329809f013a023415a8f5320e91de63458778a22f192c32781daa22b08ec11a82c722270cdc19646e3830e041a360c0af02ee050c2848f810dc61b02888c48d07e1443e2b98606a21b115c384c3a508711b060638143023d0476336869a800b143475840039d5e083a000c3150482000c08e8001000a1b02001c6eb1d821c2435f822500060192885c07d22130ce434741218a120482144c17d05120d32360c27b0d81441e0b980cb0205441605b815100f9440e1d98650a203023404583a5007a009a87fc281040d43f601e83d481ef055407b50fba01a19e287cc1af095a157a87bc0a7034a02ec87ac33f21e705940b480d31d6143c624485f9076610ea877c1a50abe12b405350ed834a157a875c7650e2543a60838302a1cf046418c5039866a40e2872ca3712da03a448950e38fde43860748822a1bf07940f188309a1f343c68884cf19d13cf60258f3ca1bb0134108801d014d436e3d187710b01436619a868ea1af19ac34c50d58ace1602869c66d06b61a72868c6370ce93b863468ee0a19f060c82650318ada3e2481885fea19b10c423450b98ad642e2815c59d0b3600fc81545878ace161c2f550cb8c3215a42f550c9867e184c03d8272a18f12b40388e830d1a119a862c3c10792009a7a3c00f1e8d430e01c80849f37017c02e8f9aa1831d543c850bf8cce1a1285ece8705a542ee6df8cdf048237327bec05f00b2007c0068f7d08c942e62eb859aa16f0d0c34d50b5848a3322859c1e50b1142c602f805b0a2d42be14086c4a15b0b4432850ab89521582854c05f00ba3e2402c801f001a182c8544cff8c2e1a7a67ac53f0d3d32be67f8cf5027e32ba854c46908ce12a41e950a785aa429638e87ad0ced428e19d90a18caa1844347509f80b20174139826d0c22422284ec65d1c65426e2c190998ed21c6284bc2bf01d20b5284ac2bf05a9221619e805900b62212847c1e31da30afc7684ced8ace160a673c05f00b614cc28b4885835a05923ecc7d9067a209a41fc4230bd5209e02c801b001a016c3f8c0f302cd1f663ec8885107d1f663f887d901d2) (ReplayFast.packedGroup 6 0x1a34027804b180603145cd808d00160c4c19b910b178a00ac0a1905301d61b4c3734121813600540904289809e012c601809b002a05e40b98c81183204860a9831f026503e60278b9b17c103360278753192213b4003804b180603146388b9b07f2006400580cd01f6043c07c8c250aa6325426882dd0d1e0484309861107a217948d5412188e601340278c47013a0234353812104fa0a146308dcf056d04867b0804d009e311c04e8043002e1b2c3648ec10e5e3b6c26b8c57046608d418985f70bea323c64c8121051230641938c809ec30274027801700aa015c62b8c8f0bee08d2353c09d011a013c05a907318c1135e0e1828107f2081c2d285e322c913460278c910aa63254239804d188e2e6c1fc809d0136023402180190016005c34091ab07420f3c3478441070e06c409d815d06720cfc5e2823300a200ac057806718ae100e85786b8819b13740278753192213b40258c0318e23d842a98c9502f6135c2688473019a0e6e3408c96819b03343f342dd870e0c42066c7b70806013c64880070096300c062804d188e31c404e8043006619cc72287a118c2033413e80b50d921b7435382dd073618ea7b0c04f0ea63244276854118e2001c61280b30dde3d823eac4950fa93d860278b9b07f213f434091ab17c30e8434746c180661b02377c04f0096300c0b680c5009a311c04e809b00862f840ce86f10dde1b6c372877d01fe0b6c640837b06de0c4c18f8f6118312f860278147178a026c046804f002a002c09d813d17c201f27c9c1471f251d4e003804f0096300c2768753184a043c3eb4753809e012c60185550aae32542668c9289db013c2768c70880719cc3a9840289db013c1fc84ed192613fc340912ca35b31c463783fb18e946ae02791a9992e469e64683fb19451b3e028827d015a1b3a838d071182d001e0278007227a2f8a8d2c68f2347027c046845f0965001e003804b227a2f3c8d0c4d51105467e0258c0107f6301a1cfc3f900962e3460083fb180e3034340868f013e02341cf519d8aae446a8cdc56b0b3546663d48678a32f13543ed51958e661b7a8c9c04b02e205ec5f95177a2ee46467d9871aa31f1a048c6c3f909f9462e1bf871aa313088c70e517d813600547588339026945be28b8509112944c663883fd18dd3aae75586749e272e843474c9b8d1e0e1c2ae4bef9cca0ad25f5cca707fe328a5f3d0990b11116e04f808d08b52f960278c7118ee0ffc63a4be198322f4619b81329793325c1fe8c8c916b0ff463048ad813a005c11e8233115a2ee411f8bbc915b09041228c2e8d9b187c34d46ad8032002c32a83d288b7116c25945ab993611245e445a78c1a10ea26cc12d058e0cb2269c66d2261001e89e800687d3429439243a18032002c1e9860f079d0e7e259860f0bc9071e3d18ea72129001e003804f17c506861fc80cf8032002c1e7400797d645bc1fc80070a9e13b427f8be8800f01345eb804b179e2f7404f804322fa2f4c0b6918317d215445f38be117da11c41fd80b30d02001c1ef84d309b206840e380cf00a2015c0298bb117ca2f44287910c838f01345eb809d011a0a1413e8bdf1e262f6a067c16d0d961b3435786ad019d06865f48bdd0d0201345eb81bf038e03345ea876f0f42165c2c286731169033e0b6820705b603ec1878371034103360e381c50c75001e0268bd700962f3c02187bd113e0e7c1d0828505be1b2476b874b000e033406783e90b56169c8c343a1915a2fba1cfc5a9050e1b243a583e9000e0e841cf8ed705c20b748c3c673230b18ec3d051838226460626787daa2fb154c2aa8be907fe2f9a456c69717bd16061db85630b161604456516f8a82153c8b7917ca2ff1c6437f821ca2fb153c24d83f9013e023425b84ff194144e62b5859c8f5744e462847538ea61eaa8bdc7f9033221a28bcc5e50bc615ac2d05177813a02342f28611056945d62b285808ba33a9c16c45cd8ba219142e65173813602340dc4e4b8032002c7254d678b2e4472660c59704c207e265dccbb1ace050c6604cbb828e04f465d5171886217fa132c265056145be27584df113d45b6026804f188e0a1c1428c990d2e32028b5c61300f611aa8b4c3810371458e1ce8424a253205441a81eb1169447e38a87a29df3079c76f4da39df219e25dbcbb717a62ec4607c13f17a12ede6d18bb70286303a6d1c147027a2ed2430c09b011a06e48a047bb80a2015c3dd8bc108ae31ca33dc7bd1d89153e2a7886122c645a4340867b223e0fe404e808d009a006400583fb188631bc1e98597057244a233dc86122c645a48b5867b10d61a0404e808d009a17643e882b9225e0aac6d1467ba2d621848b4867b0d02013402582ff057a21ac2ed85d90f8e1f848a987e2a2d721848b4868122c6026c0468015001606e407991408e2f1c5c39251698096303404d9163011a06e461587d7002a002c08780f317d9459e0258c0ca2cb013c1ef8c96a26f0ce489b5163a24a1f5a5f0c04f17c60fec5f05125a2c6218489286812231458e892916310c213e42ec888ea2c721848928681009a310a892d14b10c2458433f9124a2871844732512580963034892804d18a1449600a800b01e6005c8a1912503f62fb461f810f043230ac1c58c68a287450c07d883ca2c31994342514b8cd20c14342512d809e325a439c5d9225d))) (q (q (ReplayFast.packedGroup 6 0x6de04e80b5093904861fc80cd09ae32841fd8c8b02e6306c090840281fb135c65080fd009a313416f8c830ab21a5c22781b718cd113e26880fe836f18ac65440fd81fe033426b86a7000e03141018ca108e216041fd8c8b013e027404d808d008606dc09d867b089e320c24b86bb05b60dbc18980fd0d963b1476084d52292414c726812d183503f626b8ca10d7603f424d88988d7703fc06684d717d632841fd8c8b000e031410184710b02125c227809b011a06dc33d86a703262e840268c4d07f2010c36e817b0936153c43188b122ee20bc63382190e711a9e0268c4d013a09f424ece4518cd125e5d0849d092e02bc05a887d1796319c2309190889f026c0468581036e19ec5d0804d189a010c14282df02f2113c36e80b52322319a33dc05100a62f2c0a88c1a8b030134626804307160e046338c8304fa02d416f81790f6e1b7226bc203019a0fe404f808d096e15548cb8ca48407033400383f9013602340878c290406322c1fd8ca109ae06e42aa91a11949135e26b911a889f0fe41d042e18c8e193c181420387f2001c07f810f18522e84101838717c1080e1fc80cd000e03fc0878c290406328404d808d03620b84201c3a11e250b8609d8471009a3134062809d0136010c00b815d02a60cfc19c8bcb183608cc028802b015e05cc62c828103863af41f08f7f1905080e5d0809b011a113c22d8c9d223615543478ca5193613540d8815322de306a07fc00701fe080c170811118ed0b860258bfc8407012c5fe800701ca03fc8a080cd07f2026c04682e10406135463c85530372449427f42e1800e039407f9141019a0fe463783fb233a31d2101c20301fe001c5cb80e5228203341fc809b011a467463a847105c221840d8855318f205ec06784410f762f8409d804d18860274021801702ba0cfc19c8bc1046602bc033840318a90b8602680ff000e310c1fc80e52282467463a8581186606fc1018019001619ec17083ce8cf703fc00380e5228206b43f980e910510b8607f800708821eec06280e52282033404d808d008606cc09d82e108c211545e08c73015e019c1ce8f288b030fe47258c7a85c303fc0038b9701ca450415bd13b0d1d080e07f8007172e03948a0808d005600cc0188bc118de30cc73582b681ff0334003804b0016005c5fe80c50dce31d41fd847118f631bc170817b09aa160462e80ff005600c45e08cc1186503fe35384410cf60fe4003804b17fa03143738c75019a11c41fd8c6f05c205ec26a858118ba03fc36c86bb040631ec0268c43172e027404680430742392c61981bf0d4a0e74639845707122f040578f1f00d11a9e1fc86e718ea03341fd80cf18dd19ee06686e718ea0fec63783f90f761104067458180962ff40268c4304fa02d433d42e1840603343738c7507f631bc63d8be509ba0134621804f009631e42a9849b05c2211417c86970d2a31f417f85a90c9a174c45742e18a9e22c463c804b17fa0134621804f05be0b8463686730f461a5c34a877118fa16a445785810ba503fe10180cd0dce31d41fd8c6f18f62f9426e800700962ff4062804d1886013c07f8c6d0d4e31e42a9849b0a9e22c434b869518fa16a445785d30c9a160417f8769108a1ea4170867284071b9c63a80cd08e2001c0258bfd018a027404d808d0086308c3db816d0166126c3ef86c90db61df408084d518f2080c36586af033a04ec09e8fe1182d080e026820318851b260258bfd02da01346218043002a1bc4364819d050a0a0409d813d18da41c462a46e787f2027c04684b70dce03342ab855518ee31e426587da8dcf012c5fe80cd1846460c3ed8c7709aa154463c46d3813e02347ae46d188b61ab404e808d17de3ee2353c17b09aa0402227c0190016113c1e744ed8136023400581b100fa01fc2308e6489af06b43b544d187161c6a16ec09b011a3efc0d842b78f3e1a3a144c09b011a0054005815917a201f2132c00b1ecd03ae7d982b0819b013c00383f9013a02340258b9b18e2300c06280cd01d63094087816d02021b6c37884ed0512324415b80ab01622f1463091a523463ecc13242b78a82013c0258c0302da043c5cd819d0dde051c8d28bc485131504027804b180605b4062810f02021b6c3788b9b011a002c059819d0dde04ec0a38bc500fe38b403e40f980aa070c35240eb809e03ac649804b180603141fc828901f2446c64840f9a2e6013c0258c03070232040bc804d188e0e2c630827d05be03e405a84931dae1e1c0288c1902a22f12144c04f01d6324c2ab804b1806154c64a817b09a2031407c81ad062103e6026804f188e012c601809b011a1d9c0d881b3192a0e2c1c0855702f631846408c9104fa02d416f84730f7a3b5a075c04f0096300c08887da819b001c027804b180603140268c4718e22e6c1fc809b011a006400a800b09da1d4c64880cd192604442668401192a32142b080f90d1a0a2464080ff0db21b4415b80eb183245f4099850f066e442c23383ce81d7013c0258c03018a013462380ff0db21b4415b8ecf050a023400580eb178a39ac03e825b186e08f462b81bf044903ae015814301d50ade027804b1806031409d815d01d600ac5e2428985120e1c027804b1806031404e809b0086048460c8053056e0dbc16d916d0d2e326416e847502ba1b740578bc485bb026c04681b0856f) (ReplayFast.packedGroup 6 0xa5c76d4ef18cd6174a0ecc1d903961672378c6170de13b6e11d8025087d1aee32c86bb21953b5e1e290b89d8b061c06c81349d7b447c33c4c1986aa3062748c7a30ce93a062ea856b1cc539e62ea919a9ce31e0c3c7862c9cdf1a046114e6b8ace1d4a731c6670b91392e38982d29c6b03ec7484dcf9dfe0de26b4d03b06f1359e77886749987004c0fd4cc18c7a1a3a65ec17f072132ae00b809d047532a615782768b5b0f7c2d64c9f895213d42ac4c9d878a168264cc4ab078e11aa0e3c1c71c4532568068e22991f0f2c0f985a098fb05fc0534c6385160ae262dc00710d5315e26f8b4c98730744149823a98331a7c34e866b09d9302e048808f047600840994c058cca1a72600c4e11219000613f800097df02ac7c847798d121de25f5c18b1fc11b6e32686da85bb183416e46cf808e1b3a23dc68d20610f9e23d83e697cb02bc7c046d3851e41ba141c33920510896141822483a7074c369412183160482144c0b905112f861488e448dc703643714bd1866a39ba5e2c609204100160c5800482030a540804bb583163f6a5d9c5fb1d0124c61498e348fbf1f7c4578080916310f421d80250762406c11c48af8022004c456c235014a10ea44cc6990d3e191c193851490fb04b428b48638d1a211609685150c9e0cc2417c05300aa40123efc091012608d4012843a8fab123c14b80a68f7b30e410c8c628f77122c7f847b986863b823dbc64906551e7e0d6855e8f0f175434286830b96172414c82ef09163fc42cf877d8392083a3abc2c705f51d4e0f385828e730d5434d472f86b60472378c34302391bbe0f290328dcf0a3410a421d843a40cc3b886fa8dbb008400781fa8db70cb419983371d011b4e17582128da3072410946c988723e2235dd0010ced1ab62b686090b391a9e78286008d4718cc82a86788cf7193c17f45818176020a276c489052e17f431444d7838643fa067c0cf198635a2268c90f0a3e230a24ec66f0ad6172224bcca31cc6329a22dcc2b179a303436b8bec889f4304317400581c20012212c1d11cf1100e7e3836e87c3182c2bc842f0bfd0f761ee892903ce24c21eec1e303ca24f21d0cae709c22bba1cfc1c9042d0b76116826e85130944101c03900f906de27184e916c103fe32c856521b619d2066c88909c2220a02bd1850ce9001e0038057019a012c1fc804d18122fdc1ff83fd180e300460686d117f6359c075400780ae03fc1fc80071caa459a075c21917e9001e0db85510aae012c02b80ff019a001c1fc8b8d17e6302c8c982030d1e0a240758bb2851311e4025808d00161b4c83b8289180211042298bf1072e3014063813d0a1210943ab811e81d7012c02b81b7171a033407f82030d1e155c2a88c0b23262fcc2a08007005602ac0a380eb047a0cfc8718f9081d7015c025804d17ee2e3407f809d011a09945fa821901d62fea101c3f90d1a116c1cf41b780ae012c8b380cd233e06dc6b38bf4836f012c02b83f901fe03348cf86ad22ce1a048bb8bfb009a03f610c8bf680af03f402b800701fe03340db810f0406463215bc15100fd080e1fc86810406469a0dbc057019a0fe415b81b709fd0ade07e805701fe033415b87e70d02469c3ed855109aa32aa15bc05707f2068633884fc81fb015c07f918f01fa0fe402b81a11946080e8ce8c2a836f465c2a741a1800e043c02b80ff019a0fe400c800b034219fc890912a83430fe427e805681fb001c0d0810f0faa0fe400381a1021e126c3db80b302da033435680ff013a013422082b704062f34628845708c2327c07e8c69036e3ecc0188ef3187d03f6087827d01f906de066839d009a3144003810f02da02cc24d82b7179a1edc06280ff013a31a47d98ef3187e1a8c37681b6856f00ac7c9420380ae463c07f41a187f2015c07f820303420adc72a8c2a856f0064005917322760f3c1c586ad009a002c00b868f08c2184c5dd8bbf1eb208645dc41a1840603341fc86ad00ae03fc00383a103420adc5e684ed08c206b416e42b78d5a1a046b382b70b26179215bc68108e2026c046804d0d1e0adc1c381b105ba0cfc19c815317762ee45df830b115a2ed401881bf016a09f416d87b907c10e861fc8f711855080e0668057000e080c07f42b79f660c42101c02b07f23dc41fc86ad07420064030820300160f3c15b8441015e0144238809d013602340268043002e30ac628855320d632ac1c3817b036204ec19f833900ce08cc35c90af18b50ade1fc85010d020adc615420389220fe400c800b079e0e8423340fd816605b4062804301fa06de0a4819c82f31ac433c41218a1e04d2080c31d1ce103f637886ed0db61b141ee810081f3132432840cf828e04f465e4057800e015c06681112301015e066820300ae0f743ed40578406001c02b87b71852013462680ff019a0fe406782df190603e4650849b0ac21f7a07cc16d009a3134062809f011a010c7e18c6704fa02c43658ec50d5e13548a484b7013a026c0468541033a04ec09e8fe11835033e3db816d009a313406283f9013a0234021877d0db2033c36e80b3015602c46508bcb18ce1b4c6458397006603e462c82510569033e0268c4d04fa0a14633918b1905015e10180ff019a001c1fc84d719420fec2388c8b0d4e03f40db805702f204846414057818a010c36e805100ae2f2c64e8457019d)) (q (ReplayFast.packedGroup 6 0x149c26d525d8d661cea3c3c56b0f0d496e052829719e9496615586a2a4af123c29f525581ba0422929c66b0d3548d630b83431d2548ce15589aea43b0a943175209854a1a8a7c2ca351b2b146c51947df867236548eb9233025a1f7c90e8af3241200447c2521d825a0ce432782cf0a32121c21d801323b303cc9164d95a46a19949198d95229e13e48f1901b23b2149c2a751e3825a0ce48f14d95a43a48d48eb85db0caa0ce4347859509620acc290922715b6271c24d81e305463652928c2a713a1493e916803902cd4936862859aa4971094924c2ef0655491e155862ea48b0a9c317521b8022008490d524380420094264521da46a0ce490e91eda3d604b48f652418792167a90fc5271809487691a921d22c2472418351e38c9e131c57980112435476619c9201025a487c32a865123c6406c16791d9218a47d477a859ea43b176c90e51c986ca472290ed1d709620acc19c86550d1e165459189d315ce487458582a7092a365291ec75d0f19485e0129216a46b48f48eb9235247f1484515523da46a28d291dd23d16c148d69199235067204b48f5c35523d548d691a923b23ae48f62908b2aa47748d45b05239890e10ea91ad233025a475c19c91d1246a48de91b84e10a422c7a91bc12d067214844e38adb14da0a9c15f865d22d948d619c9233025a474454289d315ce2d1c53c82a7057e45b40db8910a2db19dc85387ad01ca1cf48b681628fbf04b43ef8516a467475c8ea523183c638628f7c1cb23dd48be2b5859ea4530ce48e88125025248a2916c16302ce02dc040522b802200941e75229a072109433690e8a3ab4754290851b1641410e32a856b2085489e57f85211615416682c8674a44b197432c8a7ca34b0a948d25223854a091a910c2bf0cba0b8a90fc64d0ae22bca90ec1e313a5486e0799206a3b302548ec508580b2017c04580992109486600387d2a42f008426491e2a42347ec1954907a422241c48c9215836e2d3a909c51b16b148465a38b6109ca2c2a907c05b003a2bca8f6c66506aa479c749848f0a7e02548f6520d887a482e243848922cd29062b486190bd9238e05083691d11238647088e309d22902470c4ef09c22382904c33915e6058c0b3801103520202903c33923ea0cb40c18162a40b0cb4197805d23f5480e02d805d065d39362478e4c920f13bc27084eb120d480604580950372424a8ffc33923f6009c8fec12915e546ee19c91d102520ce48e891bb024a041a8fdc2cd059e009a8fcc57103b547ae197832d00ba19248f55029a052479a8fbc355071d47d60b18167016e06e28f9c5210a3629ba7c9cf9308d147c61538374a3df0a2c11a51ed831647628f5c3551d120cbc8f4c2970d352a1632d865d150946ee16383650cda46ec1814bb386562ecc32851e786aa1a728f2c3a50875478e32a82cd0ae219428f0c1a9072143a61a782c721d1477e0f182d2a3bb173c2e591db891a39828ecc0a103223a2276bc60f1dad475e32a860f221147565a8851d164529c6547851d14e1472633482c7067247223f8c7f1014d474e70c870f0e760dd28e8c2c706ca0cb28e7c221239b0b1c1b2832aa397078c457497192e22d7a8c0c6170c5d25c629189708fbf21143ef860f23014726196832b024a04a421290e8a38f2d7c8c9c51b16ad45be81c834f22dd306619a8c192325471615381eb1ef1470e71987a30c721c528e0c637113546fe84c9032970f15a45c351bd8a4626028ddc42506552bce198832d052a08d256fd1bb15be147457951bb8a36148456e51b98c9a0caa8dbce310ce546d601e83d0a367426c16c4b3f858e0d841954985967e25942908984967f14942918b3ea3632d5428e8b26a35f194c16386690ca146ae53b851b14f1469e4e8851b13a546960f18246a34712f44e751a1a342146c28f896aa3432d4429189688d631ac433a519f858e0cca82fd05f21a9467614f916ca33712f45a75197807e0f4a8c3c2bf230d22c60108234913302dc03e486390c622c42448898a3270d543db412f825e0da428a91918c8e1a728c7c75d0f41402e0c9900aa31b159432c8e32a3170afc330863aa033168c2ce83cb203146164578a7ea307426416c5181867240c4214812d108a1454325864f1ce60cb42d0829508ae0f2c11a81650fe2005c867517d8a2219428bbc1eb1f8f3f1c711512d867204b489647f180e21fc28b9d03b05b145be2128756a2db064c1bc51678cca1a628b2c6590ce9440e0f588af857e0b4a422c339108922b61d891028fbf22b445787df067204b43f8512d8a2a44ae320868ea24b12240535121866a0b1c1a7832ca23f191c28a48ad8042008c456511ba236257c290896aa237148c2928b22a21700dc03f50ff95b614944ac50dba1320b5a857c47d0ab141de05d807ea0e7429484a507186860dd2837c1dd05a540c626381310a2940a63248bd0a04311f421d500186ca3f86336869c8aeb0b1c2ba47b78f6e1a727edc6dd04dd3f1e15f911e9f87199c2e94a5b8e4a0b5415f8a5a9f2710fc23e846a9f230cec7b7485b800e216a7c0d1790b453dfe145823a9ee3008c7b3c01301e53d860108eb09ebb146c5734f5982ce039416a4f298956029a789c0191e253c7e14f83788ecb1d943c64f13813e10fa782c3b3087d3bfe05f81649de7124431640578ad2196402b4edb8912) (q (ReplayFast.packedGroup 6 0x13043c5862f06ea1a94249849f0c3a0d2436351fd946645dc53b51bb942a26c48bb8a5ea30b27648bb8a7e90df218c166886f230a28ec4ec81eb1d7a18e454251858ace46144e8898d234636548dd899ca30b159c153918503d62a128c2ca310cb619cc3d487ad0d661cf431786170c3228e484dc66b20e21a6a74fc365023921be1668a1515da26c40f583a0859b21bc1668e9e9da704b49324e9f858e193c08b878d147a1a1e5a789db16da2a0474f8b58859b3b4c343811706720b1c16782cd0c9a19247b381ad06aa426a7b3caed13b228ec53f82a703d646147bc871906861acc7b34687822e0ce416382cf059a19343248687035a47fc192909b871e0e4477691991d2649c41488629056a01c425681690ac203cc340801323b91e36299901a8d0f0b1c15e86870ace1e344e891a3139e26344ce86630c761dbc3a945ad8c3216b23c6c5670e6b49f484d8a31142a27fc15384bd0cc618ec39a878d23f949f62b3909b14653a7e25e8e9e8d0f045c19c8f6f058e1924327812d2036146422c81650aa61a1a93cc1e5089d48de25484fca3eb199c8fa51ff822e06b419c9264a3eb13d48e4c5d90d05466627a90aa90df218c4378ed323272d6428e8b2a90df21bc8cc919b232628f28ccc86316b121be431811722060ce490786530cca49ac8c3865100ee005c00c804f0afa21bc62d40778672194c332919906ce0d5403b86509d3f159c74f4e599cb240ca8e0c33906d204941965193969e276c5b691bb0ace3a7c5404077824a194c8e488630672483c08b91c100ee47a42be801107a6464a8f4c4f510e13b4e19c86151edd01de08b81251d060ce42bb91ff00ee47a429b81a51e0a05a401e8ed2a3d31a642af8625034947061d483b31da521be27a84a910dd46665d9869aa3273b4c905843ea30f049419c8647099200641d483b11da645b61b391e906553b4e741846502a201c42af8537014d3a0e25684a5014d218e08b8339241e04b4299832d15e604bc43e912d06ce005c4318e831da6029a8acd1c10b052a1654285829e5f13844e74ea1854e387c2a683789d3f07ac15f8f2e8fbf066c07d8d328d970a9410f41178fbe045c5ad87df022e0ce436591eb025a4942365c6cb022e1f7c19c8ae913aa494409691d1169229ec32d84e1146e0afc153916c8d97045c36587df16cd3a2636184a096a347b470c4a858ed246621d0d27d0cf1045e19c811723d604b41d092290d962d7c5b089d3168e2d4453c8567150a12f48ac8a349b2b19748c347f18442185c2f643a1822e0ce48f5812d0742365474487f123253a2628d8b448fe3196c270928124f10e8619c91eb0d964a1a08bc1170d962d7c5b089d3146a1fc45a341178d960e8494481170a3636548c991a7168a1fc60f585670cb638ca08bc6cb07424a2419c812d23a248dc750812d0fe2193c28c805f203614f416782cd067247448fa92651d1201c405f910108d6045c74f5237a46e48fa3f8c12d0fe14a2619c89db147a07ac94382a725094a1e0969212a50b47445408f79115e0d0c38c832f0e1e4a0e110824687432bbc5718a1513622bb41d0865b250307ac93fc67324fb38c46764ea189de300270bc19b18511bce8f080a68dc31ddc3808e168d971b2c37087df16b51b2e3708ea116bd14b636586f30a59113e155844f19d949ee3bb87710e7a1e3c8fec375246a18ba8acc1eb057e456284dc1eb2135440e19c802123f93cbe3318f2f115d3a8637085671d424724881521b89f2453a881cb51146a2d1c53c9103097a198c15f8f2ea207274c8818a789d4304b419c91eb1d41480618391609d4349ec370812d0672486c90082bd059e3a847449265065e03940c9834305aa3a9c39b837715cd49ee3708a348ee70afc3318772a4f3146c4e851f583724992744c33902c647d405081831d1149de0f39098a3db33b438887768dc30ce48f686e0a4d3146c58452518a362d4a84cc8af213233b28f1c1eb1137226c6764f379e6e18ca8e2c2a71c3e49741ba5181a18218ca7b3d1811d253a86166832324d1238e14b8e928dc31b848e4866509f21a1a370c8e31ece194c88491c910e213743ef81170dc2146c8d591a7121e2d4c928819b03d60de481d88ae8dc3146c5724117867248043ef812d23c6486c28c901b057a0b3c22c853d24ca059c0c981b901ca02447448343022e1b8446888eb238a244a370cea120760b5208bcae913622b8c0f5811705b23a9c37052758ad2198430c9273840a16ba471c8e3025a3652938ce93091e30123f8ced30672483c5798331065a004400b8021052a0da43f84ed38a7610a428b48e39ece472419c920110e2486c1678e9f11c649948fa81b91da603cc0ad809300260f1c21f84649d3f0ce490d82cf24ca064c15e864f2402406c29e81b901223a241a188df146228544ff80fb06ee198c74f521b8672486c579411794be045c47d4f29891222b421f44a389463ca27b3c33923da3d9c8ea509ba1360b4a8c2c1eb230949be88189c6a40f04b490351d983ce0afc6134f67867204b48f191d920361464579853b0a7a0b3c21d8f6723e949ae5798331004249aa936c3af07ed49ae01284c920f549a6749829704694766008802123b1499e1528630a4cb058c7e68164a4c70a6c00152618b3600fc0fa47df8fbe28d43ef91d7247d497e2ed914e89b7) (ReplayFast.packedGroup 6 0xd1440c901b0a461faa3f7c7ef2036206428a82c521cd1fbe74d87ea8fbf013c0258d4909aa37723e8c671019a1f44336830b0fbe21843ed47df8fa219b432b80e5105241cc42047d18cda1fbc32b88890ce2033433b87a10e3e0c2c046809b03721924027866b0fbe1f1c3e887e30f9631e429182bf0d221a543e090a701ca481c3e7834505c6378c2d48ddc8fbf195c33886770f463a9c185864900960054005914101ca03b43ef8c790e4a1a543fa8837025a0ce419647f581f62ff23efc04b10361f7c40b47ef819a026c338809f0a7e19b41858c788b4f1c9c98340cd8fea22249818823019a026c04f853f0b4e148c3f745a78cae19ac33686770f461dc431e833d0d1e169c424880d0ffa148441d860f108e07ac819480d8c26148441d45a78c7a0cf434786910cae19ac33b87a31d4e192432385a70a32209408c880d109a184c421484d8ffe45dc42a860f10871484426480d8e4e191480282210a42181c406884310fe088c40248438c1e201c8bb82231165203630988768b4f0cf404f808d0032002c210850f17a2203439280e502ce11642d38080901b203442b47f58cae4c0c44488230cd619b406686770f461c9c31e864726161fd428985152602108408c93050d3e0d0c9838857106e203635d88590c1a18243ff917710a91fd6406833d0a36148c3fa480d8cda18f428d85210d1e210c43d82bf0c16183c30988a71146478c406530d813e02743068628a6172224984851b110d4c263238c190a254c1e1608318a60b027c04e85f30c514c0e3328890a603026c00a90d90d1e0cf40995055a0aa19d297fc10f18550b8e162834505c5401e19b9006a5fb110c26052fba01208b48dc50098c1a402297cc0cd11214bde2e392909fbb01ec7ee4c8f8c26323a76dc5fd1db50b7619b82dca19b182c86652c98c224b223c3c6670f0d35a66b48724a5eb0abc15680a6a5e7199434c829d18094bc6309833f1edd4bbe73a9280a5db19ac313869a9fcb3f9434f52eb807a0f3a974c5390abd4b9e05f8edca5cb1a6c14b916d065e037c09a52e3835e4b6a806d00d0ce94b862148512a5bf0e3496ec29120d14b6e1af835d014d3b861ae869b05223b8296cc5330abd47de19a91f6a5af09dc13a82ad047532a60378ca8a5ab180449885d2a5a7016402f8468a5a3016c02f8518a56f4adc5724001815a0002967c5a30b3a15bc1e752cd821e2fea2e2c5c50ca14b2e19e81ad02d14b262b881f10b3907660ec823aa58f05fc75852c582d205940698ef4a5870b2c75852c183060582902c02702524812591c4ef16454afe1118246a57b28cc28e8a2aa56f147456d513f984644fc5ee50eba1d617b2954c1e325514aae11f8374a16b08849554f6180b601741984d899b6642d46c44d8b9ec208ca668c05f256d332e0c8832c998b33146db8cd10486365a662ccc5047e09146654cc5998a09046c551fd825647f295dc28b046d4a5e1118316a4c315b42ce929717cb00fc2cd402f805e2f920e6c64d039a498295cc1891d613fe60108ff8a56f0e9401352b597d24ace60492b1821e30a2957c29504754ab61d884389f970bfc7e582fa8d4b193c32686a4a557185c300418185320842091c12302c6060407152a9a3e240ec76f52a7885a118a72fc4c70256397c91c85189cbf144c28a843b0256397a8cdd19b16b14a960938514a547191c8ee52a18cde4a54328528da51a30ca94fc1e304354a760f18edea5370bfc94cc0dd0ca14a5e2b686051e1a167294ac2c925291ec601c87b09d1b3a3433c528da51a317294ac2cb004d4a4e63084d517f54a4614d8210a51f370470183151aed4a3610c8c42a5173d9c577528980f6119a943c64f05f54a1616883a8a50300f4079527d824e146206ac0d501ae1942935c3070d0948a616582faa41f01bc0b251ff834a029c03790f48c630dd492e8630a3fb131c28a45d18ba21e3a8f4c3451ef13e7e32a868e86a30d447cf51bb8c1a39928d1cae315a6139c47d5185a03621f425fc4c5087501de03b922903be01dc26e8117035a1584256833906aa0e448c284bea30f0a4434d51859f523a4a84ec48b08393d9e57184e911f50b3648784e9168901de0ef84dd00ee0ce4163920f022e47341b2811d23820a5c166486388ce3fb421386f680ef01dc43181de89e313c4486486390c638ce4e784e911a1218e43185671bfb2d34274891690c7218c5188a7503d64272431c65b09d2237c0f58e328e6b273c27289bc8d0f1144347407780ee27644c69277133901de03b8339147a2bbc0f582a7250a04b434340779ece159c08b91e918b601dc32782bd0f1a1cd203bc6650ca60ce44318dfd00ee49aa881cb4f1232139c5894dfd90c6440c19c920f022e191c8c3926a90df2f9c16945ef844217ba412c12d0a3120866e58df50c5637f22f7c4210bdd1e2e18882f8859b0b3474186c78ab2158429b81a48d4b0ed48fd44c18ace17aa25fc117093f0ce40d6835503d9124e14f861720ae19e2166c0170469077e08b81df035a0b34338833906aa48a40f6c30d071d077e166886f058e077c8c28a3a83bf0b3443781df0c860ce430a868e83bf193c15e82c7088246ec2b381170f1a077c4e8898d133a468c6ca41dfa3fa478c2b38825104227fc153865d1c4649fc82f86a30f461ea43d681ed03be1e6c359873d097e))))) (q (q (q (ReplayFast.packedGroup 6 0x714169514983ce2d9a768c65d1da1264e52581e5132527be0f381e313dd44ee13081f6a1cf18e416950b7a16e28c432a8b490ca6206c5a750e38caa194c2f250b78caa2d240f38a30a15f19545ad81e71469429e09691208de74bd4379484d88a602ec4265073835a157222bc45707a9416620d841d20b2117622e8feea01b197480650598176107282ac66f060540a630685730c01406e8698d3f0e5d3e7633092729bc336a46aa82df1bc13db62b4861920b13b1e775929e9d3706140bf90289ce30d549388c051d260cd4738432986522ed45d94e71a5be47da713c5731c47187c3004e17a3da4afa6f6c2a724f52d461118b509bc7079467643b18762142c21f4ddd85f60bfc0c6929b020d375e1ba8dad8c2e42da6d2c1eb103535f630f85c89af30a6417780029adf079c40d4d658c3e1cba6a8c6110b391e1e749878722cd34fe24792dc9a73187c8b34d37a302162269ac43110f934ce24784871fcd332e0c58cca9a0719ac30f85ca8f571eac61f4049808a01246014d0188e211d46eb419f8a8e067a67cc68d02c933de012801d002e004419c9210997f459c7ce8e92997300dc8164887a2fa0cc243fc65d0ce90486306822d065e0cac32680df024218120a3c14710fe221a2d1c60f0b4532ce06980d70a29051e0a388869963191c9434a5180aa014c6b749a38c52123c34e48b7852e08ea459c661040a0b8a454c47f07e9229e70e83450d6d228e6ce8dcd043236a244fd2db0d39222e2ac80bf0ab922264448cb0827f32cc67c813f1a052226680813f19ed221e65f813d197121fe0a18d6490f7078c0f28a5090ef4154319487390e6280c0f189a290e7079c0f2898690d32fec0898c6690cf30f40898bf485eb085410882f51d5d219619e816490c341ec119485b83120c9c7e94859890e1c2242bcd2f09aa34a242ad07b1cf5214e33885e4909b11f425943e5880e0fba1cec39d08ee0f92425c08f014612ca424c2c50631211e79990390619210e0c58132831f063c0854841a59a2f6a41dc591103120e60128023250920de6d282df1bb920d619f860d1edd20ce2b585d50b3912160e88293041d0eae24283ab07ed1136226824a8603104c18042e58c120b92418c045008e0b9a416c4310a3120a6299851490470a6c10a481f8a6242bc289481b903618d48ac481ba38619d240cc03f03f9205e10581f4901b192c28a8519076648e2403c48708711ff646884ef13a51fce71989da8fdf182c7b741e983d23b7a3efce710bd51f4e27a86828fa316a46f8454382fe016c05f8ec687130e240d8452982fe04ca293c6130565138e0e983f724da009417a821287c711dc1ce83e289a70df4347445982f63db21f4c0bb08fa114c03f801308710b962b686008377169c39b419b86b60c32066c883019a2224027804b03360b941f4854f229e3924293869d08b206ec2a782db000e013c02684d301f613543e988731b59134e0258c0888b3026c046916887d322240cd845907d203ec3eb445989c2138c3f343e985ca066c16d804b061a3542172c19b09f6208c3eb80fb019a153c293869d068622242948663057e0b943908ea70e4e0b6c89e8887212a03342a785270d321a7404d808d21c60fa442791e7037244da1f4c343013e027404d801906264c1c1b78119067a059c28b8f6f08b217cc21d419b9112026c046819b0a4e153c1f481b909f61f5c02580150016138c3fe43e98336149c3e8883d0a9e0334444804d00961cbc1ad86170606190c3eb83e9106a389c3d187a90ee21e0c35985230fd60cf42a143e989a6213c3eb80cd009a012c1ad83030c86224444484e30096389c1f487a325663a9c89d8edf03ce078c347888b0c22201a3e8c19b0a4e1f7a2a1c68f0a861fec308860d0c2620c4419881f0c5a4bf486a45438ee2148440f860b0c1e20cc41890df19d9066e0cd90d31079066e3f788890a861fbc046809b0372013c3e887ef011a026c0dc87d70336012c69983110d0234e23e8c4d51849066e44484e30136023440687d1102e434c40d81b903361fca406c0cd101a479c8698836901b2224271809b011a012c00a800b03721ff607992b48fe7013c025880c8fa3222427187d1019a026c046804f00961fcc3fe81b925660fa4434819b101b34dc26a8d7c87d3196c1f447fd8096434c34e884b0702196c95983e88fe70b04003914f0fe61ff4752883924be1764423915310911ff68a782c110b6497c2ec886522ba309c43347f39112026c04683710372385a3f7d1490fbf153c27d47cf8ae640222a2c2db061906ee26684cb0a8a34d2066c66525f203342a787cf112103363e780cd0cca227a066c6650f9e19b4066866b116e191c184884b111214a44548527013a026c027804d00961fbc6a58da505be1f7c1b7901b22f606ec6bc47ef809a012c26a82051a7d1f46027804b1bda13546a847cf819a21743e787d111121fbc3ee85290fb51fbe33688890ce2033404d808d033606e41858c228f9f195c44487ef0cee1e8c39387d10a4e191c28a81190ffa066440687cf0fe60d1498347cf819a1f4432385270ffa22240cd8199101a0b6c338809d01360c2c3e0901b06de1f3c1a287de901b19b441e47f38fe6406c42947fd8cae19dc3d6873d22bd1fbe3e885271112191c33688171c461e8c3d687270e7a20a4294882d0fde) (ReplayFast.packedGroup 6 0x4e4e1b5811ca72301cc431538f840a36ba9c6c53322cd4e2e2ea914aa713222c2598558a70f00fc40c538583d6309a9c1c60f085a0f0c23444b7890612da350c53d0a2e144c0c486470d414e069c080a70a7a227a9c0c53b1f5d4dfe30f8fe70c0e1834498537d8cda3f2a9bdc5730aee08ea9bcc27704da0cdc45b44f1a6f213942785379920a13a4583470580aa1c129bbc03d07a506e605e81b8a6eb47dc1d7537386aa4dc630f8e92a6df194c86c42d785820b5a8c1d183206546ce0f391b2a6db0a6410b536b8b2617829b4c2ab1b994d4e9a9869ca6c73abc9484f2f8c16442226fcf2f26c6137c4de85db0bb227544eb856526d2152431953698f1e1dc43a9898ca6cf148c497536586aa4d4c8f351578df61cdc10d83750402455a987c609261d1db63c8876d1f394d8e26f84dd137a0aac4d88f2f0bb6176475289d513ae26742b28661040a23444c681e70ea60afc3b787770e3e1c74173811105ad3cbe79789da89bf137c4e7536183d64d7e3b88ea721cf439c2c1535da642192c416535b8a1e119a0cec16d03394c7e074895890df0b044374389817a0e2212bc56d2642183c98790cd039600dc12b931ea6b316ec41153578cd614dc3128698a6ab0f142d15353871e0e3469f869aa047121c8114c879912111c6435351807a3dc41e94d8980c209046c4534f875e39823d9c0110f653e8614c8fa09f4f02447d3534d80420094915901907a54d2e01e8f8ea69325bc48a80e914714d1e05b8082a68b19ac34e4e779cee1a7201ac165006a058a9a1c03b006e059a9a0c22314814cfe3068f90a67b034c09a5077806a41da99dc03500fd0a2e052829105161a9a99cc535254945c63059170a48318f47a943e1804a08cc11c829707c1308660e8c210432307a90ac60d045a0cdc13a4d69893218b25bac35524e12dbe1a2819520192cb62b585d7248127ce0ca80e91ad1225632d8b6f063327cc32d865d0c6e195c34c869b1506225444b85370a720d0c1b5836506b62b1c5788b2d16e20aac1ba87370e4e0c5c18c822105ca2dd411189dd23fe25d40a081451ad228fa596c65b1ade28fa4f9c65b13e636345968b6ea24b184c1368277066e3b6c23350f788d6119c811c3a5087d2cb630b86270c4a2cb416686790f521acc9234b2d8cb619745418895112e2dd457890d30a72029c0d790f7059a196c5638897112a197454190d30a72029c1ad86570cf228fc3d18ea720464a7459650f786b60cd48909039058e0e4497a86e320cf109482a4b2d8d3a14e444a889713ba3a0c87b8b2d0a4a25d2811c65b0c6a19e43d187a90f061acc2f585ed0c5a1084111844513ba2cb430990229b1b196c32c8b7293e7196c32c861f16e513be4f98499139906de0db921509de2d1a669c05f009a0a6c8924ccd80be121c8334cc79b1a334c663823f19994cde254846a9803300448c533583163ac2961c2c725854cce63b8bfd02222f72600cc0112214cc69488600a03f0cf480f532f9916324a996c66926571b8c17e53298c2612ca993c6110b414c9630b82e49f5b182411890c51f594c8e306822d0c094c862188fb0a63f01f404880bb097208d298ec9730a462d8298dc60b0c26045a909d21316c14c6605d807ca513184c944506d853a41b298bc0f1227d4b0619e83909b1b36346dd82431b31363612282411b19418e0c492c084a302e41289062a62b138457153139ea612ca988ceaf042109c623883fb04e14c3e2b685a09e5702fc2418f2aa617183413b4edd81823b72982c5f90a2a10fa3a6c6910ca11716081874d07c517062e085c4a227444c2128332a60710347bd52fd8522029c15c848f21a53b761488edc9f330fec7cc5299a0f608ea883c5730bfa172a795c4151e55423606d92988763121c1d85053867205a281dc31d067e39ea78ed1071e3a414a2dbc5b7211932be19f806f02d132868f8903b23bd322e64583fb19412fe62778b5a828f051c6574bd997b204445fc52f98ffa276a5cec8d1125e03a44c644579732115c5ce52f7891a4bdc2e3802507ed2eae27d8baaa29300fc1ea4457807219541d28456a15f42dc3299149215e138451e5149a15e195432984e122914b7e24683f6a5bb194c1848b96a0ff420483f8274a59b194c1888b96a567037c0994879a0560f3240cc3d3004a20622cdc525164d101e203859a827f148443c40cf819e04fa887c31105f9006e00f801b0991342612182411a113d8619a8f609f3718347cd50858c2638f265dc05f00ba443a2e4c6490c9a1722607c19501d233ea5dfc60f210a0f149694bbd981e2f4a444ccbb11112ee65de92b3177208fc5df52b38482090c6185287812e02543ec836ea50b017402d8365233d49ce02e805b185f0cd41974bbd977a30bc1228c529afb19ac2b98d7ca4730ae413650198c1e40628bfd17f05ad481e8178fbd08cd47de012802305a147b6307859a9e6709d413b8cab1e65470e4a991b78a462af28c0c023098a14644218512a2fb2b9c2918958a2f746dc86a51778a4625b2379c33f0de545a655d851f12a5457621485310a2539a630982ad25ea3a0c2148466826315b4011822d059e40247c48e69091204c421c515980ba017c7c4513b845a0cdc16e82d584ea0b0e05c807e81cf0b0c07382d48e2b195489d43d78c861a2c7b087d8838b0f5c38a41bf837e)) (q (ReplayFast.packedGroup 6 0x1d6c04681b102b6053c09d82b1013e504402787c10432318460a84cf02060b6c102830f0bb22272081c0cb02e6013c630800702063c742e286d90dbe0c4c3de8ecf0dca1d3c08f83e70a0631ac7898edb0bce2ee41138c528f8302742f4854f0eb621741558c308033006404e804b229a1d6c3e0821922a91f0602591468a9f005c158800b03f6027c2a794108bd30ac404f80192822012c00b87c10bd24edca0f47c18e360064026804b01fb3084434811301fa219a2f4cfeb0a9f176c18842b18e36001c42e804f00960ac41558bfb228a3182158d07510b9027e00b800b013e0134046809d056207d43d5409f813a023415c80192822217402582ab013e0c442a78c2b227a21022a7c09b011a1336a0981b0813f013404e808d057244743d5401990ba027c04e808d009a006400580171f8a1f8426682b90a9e1eac0ee81f904b2183430987e508760aac2278dd90bd236ea2a7d4211f8a1f8490c885d0bb21f8c155854f0f8a49ec377454f90ba4864a1082ab0bb21f8c04e808d099a0ae4986860d0fca186463544cda842486426683430a9e1f043ee87d28a9f487c2a747dda4323f14a1084cd06861f8442e85d90fc60aac2b2869b0c2e18bc3c787710ea61f1a266d4211f8a1f84a08921910ba0274046804d0096002c00b84cd0f8a0ac40fc82a303ca1eac6c08d910cfa17643f1912f20660ba43b89156899b03343ed885d009e012c266871b05564a4a3e0c6652841133690c942109ea1f6c42e804f00961c6c15587c1194a13346a347c1a84214cc3ee8f6f067e147c3e04fc5819a504490c8fc524be0c427e2d4111f8a4862a11c6192489136619c84d8989f013c0268c4f08f2311aa10c3112821507e0258bf302222f4a955c34525563872a0ec6710621506e0268219189950662ef87aaa82f196430c9056a78b0afc9e25415867e01ec3098276a8270cfc3088f6ea823217404e808d0572503e1558c5ca81b13d406648b598be22d4633540b8c3218b2a04c573280f187c7785405a2e2192c80e520f8352483aa01c60d204a190c34741879fbe036481f818721d14d9619a835524064d92931d2db26a5172632686490c9e173c93185c8a65f0a549975401a1021d5a6cbcd8f0d02365a9ffc20105cd4ff630f8786a7f7063c3da8c04a7f30f148f653f781c248b291ed275247a18ba3ccc79905cd07262b881c90b39372661c8425063a09da4f7c1690d1a11aa4c9c9ef132531f602d8c7c815b02b466d80b5199d02b605680af1b9138361e983cf0c1e44e26e9c6510a17142c24392ac98030cdc19546c3a7ee3832237c4d50b8901a6237844709421b0c03441b7836e3002266c4cf099a374a9fbc62b1ba14fd625e8ae4a7e7194499bc4c7098a009a5f7c613266d00ae0158beea7e30e941e282e508754fbe2b081850ab14fb634e855d25621562077cf2301de16823f8c68d06ca47343f8869a9edb19647b653eba6461224804488987be2222113c1c30502089a9f4c60d0af608ac3004f99866e08b43d7449d8bae12723a4cf990e923f523eac05d0fa91e76029879ca627062419292b29f5303047d4848326263cea788cf110ce54f9e1aa93e5866a0caa9f1cf1b06054f8602280471a854f7e292895aa7bb149448447d19c021f446d453db91d629d42748a809a1334245d853d98a62145a69fc69b1a7e1a729ebc35525813bae775821ea7ab192432685caa7a701ec3098f92a37f079c77cd1bf1df14f460f3886ea79f19b4299869ca79b188c30053cb86d64bb29e4d34f0ba506ee08c81ba9d3b1ab41e285e291670d1474e88b2a1ef1a3487b53c7831604da9e2c65d1d554f0e24c8632a783187c7f353bf8bae44e20ddc1bb06ed4ef61e2930ea777122421c53b9830639da9dbc115179f044c5e753a580b209b2391c47f0e4549361089081051a09b278cd2c92499101e20684068003050c00048dd9e324e9446e53b5911606c42ae53b3923225cc0748a3c90930d1442453b185824ebe0f3889aa75b1934165924c901b1a342d0930f10194e964a980e911e94e562d0840b0b3943c68788512a6ff15b4346859d205611ea997c6490c86193c94c52e58c9a19242e582f70d354b5e2b9937ea56302fc9ca51819e5e4e92216c42d2301048619b8120a3c30cf48f04fb5830a3ed272fc0211cbd32a619e8ca8a3d7192c8f551638c1e405a03bc57f00ed077e2bf81dea2070284881400182ea000223bc47722c512de06084b69f3311c47cc43198a820c62681c0c11f5520ee2b98d02839f073c41d4139830e04e222ec0bb08b94a8e1b392e4a40b0ce4902529b85964a6a92dc33b25ad397e0078e5ea3d71314951510386ba496a751c1112561362e278910299330cd48f5412f8a7a04ba036c06d19310fbe72d83ef08cd324605b8fee856f02dc15b4c8b80763a8a644c327011e024495c8d8b01a632ba376c52f0ec61bb233dc6470cf532166428c8b07fe0ff46444c85a65e32142008c90a757183c25483c508c54ea614c8214a74f14640ac84669d2f0d1474b53a5822e4e8e3099108a74315fc2ef539f853e415a9cec1a907294e6e0e588b6a733199c740912322720a6c3be4f6980de030a20ec41f1ed2107285fc5d9217d076e10581da9d2f0b1474b5035867a40d480f5057a0ae19d29cbc613201d32561a28849027a32529cac48320d9) (ReplayFast.packedGroup 6 0x2aa4394881111062c3425d884f161621ac40a89bd10822c441118a23058207ac85e870d244512ee586888310222aa43948717161612ec435c52312b512ee5698653210a26f415384bb1622288c0f58e16897742144de84310c16395c9e08b07161e288c2b282c103d62b542c184bb0ee24e9c3c784911c3d1c5e569881115521ca433285330d3a0d0c482886b12b6288c0ca80e90e2d21ae40886650e5214cc34e8883271a185c9798ad3161a21b43299085137a21ac93c8b1090d7001c299886b0c420db4877484f99ce213a56ac5650cbe396244ec4310a2d215e42b8cf291233f4c28b488f800e1e7c76e815a91072c344088aa90e52489c2998aff27be288c1608883106a34e44de9385161d220e9d78b1090d714cc21887c1203a145c9908647207a1a72434c37504420a7c864481f8a661ef49c48647103d217627e907290b7001c3359357113d213e00386650a664bcc60290f906be227c741920b27b21e7c7e94845800e43e43cf901f094a4b6a402c1e70aca0afc8c58e4a8fbb08ec45b82950d351ee62b992d48e531f74408880515522c345118b09102a26f4394926916151ca6394851f12b51ca60f582c1067a3dbc4208b11044642f43868729257e3e0c14f87b890830cf43f7483d8c16388a40ac6131f21201640886530fba2c245548b0d15a6288c160851f12b642144de81eb1dbe1c640f58c27161e226c588860b0c3e2012409c60b278120463ff8b0c900b1c3c3b48e190b0608842b186008fff2c4c6b78a228ff7184c03d82748ff3001c9a9835f24c64bd49ce47f7800e19ac86b93570d3a185c14e8ef321d91fb66be883b1c864b5a3f5c647255a142c7d747e986760e523f3c5e122c11f9631091668c0f15cc30f86068fc74f7c57f47e1817612ca3eecaff0a3a2c223edc33728051f5e11691b926451f3e3e7832710591f3e30584310d2e180a3e5d01d1a6a192c3e24321800e182488491590ada395c19082568f8f1e3c92247c588624c8442d851686434c841e5823106424fca3e0c5330c96191428985f90e3517de43e912d0bee21122e1c0070b851ef6003853319ce4fb438d476b89aa14b23a4c61f0f9d1c6e29986988dcb0d9c36fc6230d351b6678086c5a4ba4912360c55322cd17a611093248b8b4c248f345ad8862182c80e85171c76131c099454f9ace3c022a2c5330ab90f9e306868e862f0ce419f89a6856319ac9a286990686185c18b86390bd90a8630f90d6819b4b1c0b440538a662b52027c2ef090901361938136809713543a44019817a318a00ad08d020d002e6438bc2800f033400580150032013402582b1060a001c3e387db243247d4897804f00a6133c69d81e70fc2176c6a14053803200541588305000e033490c91f5225e0a840268d850bb636c2027c00b002a013c0268d8303ce1f842ed8dae800f0f9c15880070032005418280530bb221aa1f3c2a10032005415883050d06199c02942b18542392400a42a1802a503462d42658ad216b20adc33d1d99005600a8c5a81d71264351409d84322e4200bcbdd182e2f046378c730d8231e2005c00b002e0ac40fa409b8c1a180200ac015019902365ea8bd704322f6a00ac09d011a002c00b809b056a07d400a87c50f8e0a940f18c30802b03ac132809b112200543b580e5009a005c00581f5013a023415a8019067a06b496081631842056c1a1834f023204544278e8d260d005600b800b03ea027404682b5003200541f381ad01e6056c0268019035a308419e808d00164b2c5ea816305420204899860f26010f9e00b800b03ea00543f480ed0fd6078c5ea409b81d60064026804b01363994321863d06b60c0a150c04b171a043c5c5409b8032099400a800b0c22026c13382a101e64b2a150c7f90fee35bc3f5409b803203ac158809b035a0d6c960409b8c2201343d585df0cde184c30680190136023400a800b00fe09b48748caa81d703ac13287ed003206b418687cb227a4502132c2a1061a09942a283e70fc21f9c6b787c687cf099415083e70a8a43840058019002a04ec076808d0a9e01fc3098b8b1cc9153e00c80150276026c026804b0b8a18342a7813320720b1c1a7825320aa50622a7c00b0032005409d80ed1762027400b91210476153c13645c580320cec026804b1cca09dc321863d1e15153e1c58bbc8a8b428c00c43e784ca0ac600b800b1fd200648a181fa854303ac41e91190031099613282a10562027404682b5102a44a41f342b1813a023415a82b121be0f9e1528c3085631fec6b788108543027404682b504ca0a84005813b00fa006400b8655277e43641198bb9102a1fec40987ff0cb20b043e282a981d23aaa150c13b002a002c00b81f501da0a843b58bd485430a840f191330c1e1494402415b813a023415a804d0096002c00b87c703ea056c4208c20854304ec3b5813b013a023415a80150016056c0768bda82b70a943fd41038f7a3122075c5450fae012c3fa8882813f0f7c6d54053911e220c41e804d009603ec5fb4019a822027c77b854f003230f4a0d871b18cd006604e85e90a9e1d6c026804b00322fec021c0eb17ed006604e85e90136153c00c875b011a06c40ad814f0276033442e804f009a010c0818c41188e304c5dd8c2d05520a8402981731e9a1ae43628471189e15548ad4103813a17a404d854f0032))) (q (q (ReplayFast.packedGroup 6 0x1a629c0c65b0cba2a1a9b9c64f0c92000c9ea53718cba196454b45c98c8617229b2c5690e552c96592851d16a54d4e53d8b6513aa462457450eda1da2d6a8c5d18b12d9166e2cd896e97f32fe4489523fa47e28d29a6ca790a4229b275bceb70b994cde53c852312894cc60d38534a657004c03e532594da14944a25177a2ee2d6a8ffc58123fd482e905826ea1e319148785315816e09ca989c9bb0a3a26fa986c5332619407e186901ea61b4c4c34e4bb3866a19ac1aa8c990b8a479c34d8acd83162eca537c5250a3e29ba55acacd0a422ad2984d06d024e14cc73b530790720f3a980c0f117614bf674587b125954bee53b851d14d94bd637b8698a5cf1b8c9618302a5c733542ad50f18c9614cc878871aa5bf14744e852db867e428296ac537014d4b1e96f8f8d0d314ac61e191eca55b0b947c4862108710a36840828c84d3184432a83c50d1e09a45f752a19ff23acc0fa84c91cb94a5633693e321a54a4e6c181af06760e4201dc037007605a2891c56b22460e8c8ee5279a0f20c0a934c9390a4628d2932c66d1be61a6c14d8302964f2c9c5ae40d781ae4a0276dc6111db5498e0488fee851b0844146826ea4bb0acc061437b86f61a3a29ac5350abd495e8409330a43f024c20e52199572138455e5211a62a2b9a905d10b04e5073632681cd0b39481633691cd084a44b2834c66d06da41a2894d129169147fe861841ea3f72d2c2748914a373146c5aa4b278a422c9a805d00b09b14676012801303f1462e2928b24a2e7003c040515b83460cf40939157806a02044325155867a05a2762c2c7069e3b12833c67109fd3b1689090391d8a419a1b1c36b014d0d861b08363014d453616387572656444a8a2c51d12d1450646f84e914611b6e37186daa27b11fc9a74f1d96163c740535133a3fa4992805d00b226d44be869848f0e5d44b6163836520020c0c29c86e3020e0ccc0109114a25313a448944338a62144c8ae879f086610d4810511d8dc60c0a88cc36509b1443e24786f2a1df189c31280a6a1db148459250e980da34ea1acc359014d438619b92fa944b148c51250df8172056a58ccb190a422c0a867c219244124b6496851f137d431603d816495572aac2908aa6828305048064fff835a4b02764c1ad110a3b248394fe79fce256a57fc51d15fd3f9e28f8b088e531ca47f34fd9a0f608e2370c6e10ddd0ca61aa83350cda434c39783292071141e2838ffe9dbb088c51d4df393461a6a6f8c66b1ded37a676e869894d30aac4f949419282148c5344de79282147c5334de5909639da66dc69f0306100a66ccdf119be37fc6fc8d55009637a266ac093014606c260ec1251b051fc633687f0944f078c0f28a2690cf219c60e438f9fb20e3a5e3c3831a7d16ae2b291b28893030c6be4447889216ac223844319a916ae6f2844b19b1002e00585ab0886112c5e3444999b637cc2248de6a17b0d6c9438d7ca11b1a6c1488390a0eb14e4314869ea0db4ae475890698a721a72066c0cd02cd393634e8e4d0d35416e960819b072941367588864a06b14dc29c901b86ba34d280cc30d02b5404e6a186c69ff722bc84a81dd01ca3eba7fbc2c706ca4744371910e8ecb088c30c8a410eca49127f5c83907a13f163328edd22cd204e21888129f5f40dc8ce94149f5b0a7ca0a4f4990363d161d08a3a8ff70cfc3fd4f399cee418c34e4e719e9209ba586d1f7269d2996325864f279111be0bd80c508dd204672c81a51e72029a3ffc6170556415a25dc8110ffe12ec1aa92731ce20c145868a2314ca079c15f8c2724ee2c3c9b98b109e8301f42324f3f86aa479c92b869a9e3b06bc2b04bb3976a04d41678bb29aaf41cc36385391779171629985c4810702e404147d581f6355a003c0070fa931f60038c7c9e33001c9314f13800e4fca785c007266d3bde00393649dbb001c9f64c8b800e322a69fc0071a7d3b6e0038f189d9f001c9d64e71800e39c2766c00725613b2600390349d57001c9c04e8d800e4d4a741c0071f5933360038ccc9cd3001c9a64e59800e43b2729c0071d91392e0038edc9c53001c97e4e23800e41b26ecc0071cd11bce00386f29b77001c9504db1800e404a423c007108d36ae003901a913f001c44f4cbf800e32fa6c2c0072421360e00392f49afb001c96d4d67800e4b8a6afc00725cd150e00385429a8f001c90246a5800e1a92668c00719a10d4600383509a87001c7414d3b800e4a5269ac00723fd128e00384a29957001c8fd4ca5800e4062643c007218931ae00390ce98c7001c8344c5b800e4132629c00720b51b4e00386d2989f001c7fd41a5800e0692624c0071fed31060038f3e9827001c7294bc3800e3d125dec0071e81029e00380a69617001c7144027800e009a435c7830ef51ffe3ff8b0b10d612ec408865318251ffe5868ad309762ef43ff89050ca6256c0ca8a2301d24f7c57f9397137a07ac8b98f00977b2b4c40884bb06723dbc5868a23177a20d45e189bd14ca07ac15382bf1ef2309c1a19371161d2ef6329884f15fe14745de8b0897772eec6af419983323c02616c2ab182b06541bc4c13a302489a5e1c365239a17d47494bbd8a6621f49059184977735843408d4c9107170c804486d8a664072363c0070d8d213e9cb8f2f00ed12fe2998829097e145a394ce5b0ba51c5e808871a8977) (ReplayFast.packedGroup 6 0x4b6c4894347806219d43d187830ace400c82f81e10f3603241cc86d5209d0b9e05983472282197433a87ad0e7a1e8438f87a31d4e0afc457909502220454173821906f10d1e7b380b3816629fc32e86730f463a9c059834714763bbc84a4347868e197433987a31d4e02cc51d91cb13b10d1e0598a3b067e428432e86730f463a9c059814916c9077e30783c3254d05260f388ae816705241a388e90cf21e8c3d6870b0e7a077c46682a31e0202cc45e814b0496078c46d40b382920d1c47486790f5a1cf40ef88cd23e23c040b787a90d661f343e4813b24b24914059854d09b5077e0a4834711d219e43d6873d0556496424881df117a148c1bc851f11e2064c96c88ee83bf0cfc0ef90a111e5077e0ef88da868f0d1c0a48a5f081219e43d6873d0f521acc4c391f1248a508c1a1861724a62812204c6790f5a1cf43d486b30c360aaca0b862f06ea10244d2461b8cf2110e3d486ff0546078c10f4347888619e43d6873d068e052461686790f5a1cf43d486b30556505c31783750812253a221c14914bd0d1e96d83468693124492c4347868e05241a48a030cf21ea435981df150e0aac32d94170c5e1ac454b84098c2e50821a4c1df13fd0d1e0a4834725b6298a1a3c9fb03bf159c0f38a848293186c204814903be197433987ad0e7a1e8438f87a90d661dd43d18ea7068e0aac93a862f11ae185c50e41df8cba19cc3d486b30eea22fc4679275054a23fc480862f0a3e19ac30b871b11f90526204861b03be23ec30886550cba19cc3d6873d0f421c7c3d486b30eea1e8c7538347055649d4317837506f2185c1a18149212a494c508434791761f0c3df915f13660aac92c854d01660d241a384430c5d1026338830f19da293c676861b03be184432e86730f5a1cf43d486b30eea1e8c7538671061e0aac93a8c150c5e185c6a694250bae42e49df8dfb26d2102475b4d4d927e4d2484a4ced8c36197433987a31d4e256484b8a14949f0acca074a1da84247c446589b38cba22bc86786b08c37077c32e86730f521acc3ba87a31d4e19c418789b30c360acc155927526d218bc6e58617143a19c45278a38943b19748e586b12842275a4d9c1df0cba19cc3d487750ce20c3c30d82b3136649d43388989143a0a946e58dcd149f175c27e49b38cba19cc3d18ea7057e18768ef89b08c374b6c0ef45ef854a26ca00cd41500321fea0efc1df0bde244c32e86730f5a1cf43d18ea715d243941559095182a24f22f7c1df284e197433987a30ee233b40f387a90d6619c418782ab0c5e185c32e86730f5a1cf4338941f2136177a0efc1df2856197433987ad0e7a1ea435987750f463a9c15592750c5e185c2f7861b2136293a30dd1cb1ff627522f7c1df2856197433987ad0e7a17bc1ba8345157d17bea15865d0ce6077c3d6873d06720de459281931cbe3b4a26dc61d0887186c75c41df8cba19cc3d1877119da50aca0587a90d661dd43c18d6f0556496493a862f0c2e077c2f7844311bd077e92c84911ade07940ef84db132d110e32e86730f461dc486a8671061e28c407d8a391456461486b9357088610f40c78d4ca857509c57454298a661fdaa13c65d0ce61e8c3b88ced03ce28527bfc2751efe09daa12c67109fa31da98fd31f11f5502e33884fb0ce24f661878c76a74f079c0f2898896532ca42908b5ea68326c457593411541126e24d940a91ff148c47f4445a1961114a05527f965214745ab517b9b4a2672473cfa7189d17be93f856722f607741db85ee8247042408580db0245235e47388d7038e2dbe0a48f0092c34e9c4b04a11943a239c49f8b6f201e28429cccce727b142f61aa90bca41f0cec9074e69803a39a21d9c64b0765067e059819e994b4ac4652530d8c924c32026c18900991f5e19b87d6a65f0e9c7284fb5817e3ed272fc0231cbd4ac62b792b086470c8c997532d860a4cb2951c0a125454c162ea93989d0701747414d89853e3622734c0111cd10ece1d99304a277183489d5261a3f62daa0cfc171033d3616304926089d713ac4ed465fa4063612132c65f04c950861a192528bdf1fec2f78fdca83f03c46918939029205340a28d7b19be35d47d38cd502fe313a275c9bd09d6274aa0dc60f0b39506647a84e9157150463238a64a61b193c98688288b9b22dc2e650fd875243f2a06c3b912114d4e3128f189baf259c28f8b44969b146c291897c929b29dc28f89448ebf141c33a454f929a147c54845078f5a1cf43d486b3054e375c92244db8cd64fdc2a7865d0ce61e843af871f0f521acc3d187830e4e503426d93530a0e2bb448b8e971699141e162918904460c6c2838ae489b72ae455d88f510a212f407d84db0fed153e32e867109ba4a2c71985610326153aa06c9b11352273c74b88d0a4a32aec28d8abc96b749445ad540389f637ea629c36906ce314a9fad3f515c54fde29992d927734ee434e53f386aa37ca9f6c1ad2596034c43253df8ca203549fb5185a6ae19ac2999185097e049c73b515b811e456a9e4c66b27914f66299935721ae189c72c53d581a603ca715d38d1c564b6426453c98c4e172a9dbc66b0f7929e61aa934489c329e42708a74a28b4514292851f16414eb65ae852312dd4e9e28d8962a73b24e42928a2aa28b45144af4fe59fca0e429c6c4a7095e35f442d853925da2c2a9c4c4810906)) (q (ReplayFast.packedGroup 6 0xc0432c90810f861ffc3005425812a022c04b809921ba1eaaa10c4a308d53abe9218eae84731b7c11c523980ba016404580972471507e00e801f0af90db633680a106da37caa0ccd4323de313c2b0540b8c3e0b929edd159254d4e361b68362a6bb15446a1934786d61a722c0d3470b0215829a1c5e309762f247de840109754d0624184810d3d42ee1298ffe988f311c10c8c6099b342ec66c47298ae61ca24dcc2ab1371441e2b686090cd6187c8838728a6774a9c301422f845e029a995c3c301654bfe73f80a6a45b4d0c91652a78c46188405352a593a6498629089c69ed722140d6879f271a12bc2538c4b217a3ffc34f862305691a9e335861f05421a6c1f68f6a84a314dc32286951ffe094415d80130d4d4966335861f0dd24f0472185d2a3e741ec3ee4b3d86ba4bb235ac65d058a1ad2211c42323e526e615289b892cb2cf44c0851d12c92cf6292851f1679441e1728bc50bae121488343ed8c3e15cc1f64dc18bae2b9a1f6c3ed090e4b5c77845cb854214e4335861f0e36494c2b985cb0dd20dbc2f285d3052a0fae1f58dc0a3e7432c4359274a3e30ab41c58e9d96161582616ce9d261d30561878c2c8fe71fcc9309419182a37f284dc5e30d590c069878301150941d61529056a0530d7c099444988920e425a6c0a101460d7c83a4745969a1d126e9c61f20520a8492982292135172e33592531f42172a492c66b0c1a15cc1508dd32781231e9d6861912e122264638925111224728f7cd4308cd12ae2559376a37303e42d04fc99f921a7a8c7c7bd0a66151432393b502fe145284ed09d0839461697986289b97372c589480d8d1a20342d0805b1b6145e62448698a2a318142ff862320c144c633682fd1e361a7246bd2ad074a3e2210bc21726da235a867c5532771426e29c836ea0ef38dc0ff869a9cf7060c34e46df846639ec36f504fa5723ac40c5869ea05f004c00886230c4208cc21c8604a00704dc0c4818b0d3935ce29e92a49a0f4cec83b80931ae5201e6848d0681f30ea407c46918d22201c2ff441b88362f2425d4c45988a0cb2201c0a308053ff632d865916ed3fee1db849109713f969a08aec9fa324bc28f89d090db4f3c834853311fe0dac7fe889086f30de423146e98c3e19ac1508fa10d3505ae4248fd11c39032e0b580cb023e1ba411347c58a661f0443687c523212d768dc8b5c9fa3088408c935c9ecf0edc8ba45cd987217327a5d339014d3bb6195818906612c6e3058b1a9da7029410b4eb78d1e1544228851298af315c5f64e6f88221582640d3ef03621582391c72307e931fe63f8c8119053346668846699030ff46404e15819a02040478eb09c0704b426284370a3126965b689a515890ed632783b49bb7140424b43e18af20f8421742d585aa09ba6e5cdcb16cd25ce5ac851f12e52ae63058fb1157217fa6e5c3b91655126670a84989b8712a4305846a9673148c59c4d7387ee105a5c3c17b1ae513062608b870bd510be2178fb09b830fb42b986a69b4f09b413b860d2531287650e84009aef17946164d699e96125a6a6c3b9138d34b62ee8c7a985b14046164ced879a2a5a671c2870502370a597cb2f1899287650e83d2994715842ae80c1090212ca5e4cbc9194d00066ed8d771b82380c696800119c5232610288c88803329c646840119452c6e231902f23512c1601183d289332c1424c8b1a98af4bfc6064c4b9afa3f92622c6e305f130b64838dfa985312149ac82e4982b088c7b643d1807e0f425e5d13118ed2df662383fd18892d7e9878cd11f112cbe625840118892b9e72d85b917892ae614b8232952f46a425d4a8f9dda412c1c84a85989a454461e42439796090c62c4a718b8e4192537c3cd235920662cb881894c709040254a4f98960ffc6234a259bbe354c16f8da6943b0e8c24b41b3812202840d9424d849a47ba4f1c8d909ce278a508c4810ab928160608fd0876b19341da49fb9f1641948b349b38f6a063c34e49a58446276a25ac0bf0969261e148862893072c4462b8b5e85ff060417f476d8eda35a24bdcc2b1cde30a24b7c66d0f79259e8c7867492c7148428e852512f5126e24d8265165d253e4978525138d252e9f78f74928741a433689010a661c6c4488489087612fc495c0230265244649c851f146524061b293ce91ff19b438d48fd92b2147c57248f396a6147c4b648f18a3e14744b148e994de250c28e894891b7369449548d785361a6a466c94b0a3e2a3a45dd1f314e11f3602e805904e91f261dc8ad28f872b6c2908ae68f7f192445b83230d351e6e1a28ee28e8b2df428f898289cb288c2728a308dab2aa42728ab88d53141c4c6461b8ce2178a2d1c96712de0f7c4ad44db8a422ac2261c345109204f48064409944a24da1ddd32b08c90de61d58416868f14cc86b40b38c1e45e42d14009801237f40594009816619c49ed80b3001219c43f9914105cf197484742a9a5be271a073c5231221002617380b30552450432e86750f521dd43d18ea70ce23b4484a81dd001243943088d8b277e49d448a40098cba19d43d18ea7212a3b4401887a10e3e0afc41887830ace400c82f81e1068e1e6c07385250a3e0e64354800909861d1427283ba85530b9c05984e90cba28c44b382bf05510b9e059914105ce197433a87a31d4e425409d82bf115e1e8438f8831068e) (q (ReplayFast.packedGroup 6 0x1e0c3598b29164e11144e38ada87832ca459382a5282d0c06374866d09360f241e08293046619548ac856d1a761944180861b11ae272c92186de939745641b28d468c3744643fe9219247e2c9c4e5929c8603126c2b680830d5a104c149830118ed126e30d82930ce2241c33c87a30f521e0c3ba86b309351fce73380068db71964788429384660a4c96d86e920d219543388b2d0db61fca596c23325b60a4c04186790f461ea43c186b3165a4adc93f91b1088a271ea1189c6965b020c11992db0caa1ba414990690db619e43d18783279e2cb41a1819321f63f92643c6991fc6157a596c8ff279e4b641b58fe294cb0b1c88e832c9423104c1888c76851b39c414640af86220acc4104069815e01a2407c4fd101d0a4e11980830dd219c435685e30cda15b498791590d5a1954209841107820f24188896f0d8e34ec6ee829311ad211e50885608db719b41638365023a499436d8014901f178c1888dfa8e9b19b419b83652802473225bc4b7223508ce88d86e9096e446c98786ad0dd2186c209866d0f7a451206bcc47186d020e37482330106211c19e874d0ad63aa42eb8b2d0cde3544407811701ae07fc0ed88270782195469d93df190d035e1e0866f0ad60cf432a88271b7634ec06b93df249e3854643942b04160c0a407cea907822cb42b5833d0caa06b44428e2b1b751d36374835b0e9a08cc3748a65055a203a532c74d0c22211c19e865504ee3efc1c8474d8dd20d6c11986e914ca211c19e82330dd219c47ff90d3225e0e440c281b70a7e397c33c8f1b0f461ea49328ea70f061acc15e923f16522c9c8ef82d324c21d321b6d0d3225e0db429f4847908e446a662cc5709a1211e11986e9096f250c8a240838ce2362c32a9143010504fe897866d224204944238ef681071ba41198083027e1cbc1488671198a12dc86982b5035202e473386710a021cbc72f91551ee24a048ed90a4998b06b46624575867a481408b4243a57207668b9904c830f13f42b040ef835a0cf48ab4083827e08cc37481870ad6020c308833b055e0ab49938fef04ea0174915823b0e5e434c71482c71995020e041911a819f035407740838caa1ba411981870ad6463c4a19069026e04fc95d80830cde19c48418dab01e213f400a80cf048630f20c3c13f04661ba433885750c220cec1568f810bc609d483f8d5103b21934322834f2242061c1814cc589fa328a532c35b0cda1cbc14889a2901f19b46f94575846604fc3748f31130e1cba09fc2330dd21954883856b14ca0cf409f861104de09dc9938075074f19bc91583cf074e0e8c2ba8c39116e174a09fd10714ca1ba4338835b0e5e434c8978b3d1ffe4b048f085010346001c62780a7198a04fc40750a5990a489a7ecc50118ed299637491070ad608cc32a8a650c220cec1378277264e00e491583cf24b60e9c2ba4a65a2361ba407886550466441c8c78671084a13f42c090a483b70b240ed44258cde109411b8e371fb20294532518f8cde0b1c1a79039224210940c39054819f033c95a88b889372ca49138b27088a126a7c0c5e31f0200e496742f9a4523c6c17c513b854a2e72883c6710bc613f4653504d835a4fb482650a5998a2e745f44d478462351a119c2331f3f0cf47cf42338466446a78ec35b0e5e44bc8349293254d08ce30486551cca4c3c8ac86ad0dd23e7c19a835b0e5e44bc83493cf0466188c2098f1c9f3f18247cf4e6f86b619b47464877882639ba374c877269a21dc97d86e9220e002419e867121423daa6a3c3c90782351a847c56d24c6501a3a6d4171eda11143a6502f84420b92573c4110826156243bc87725b61ba243bd13b23aa44ec374902f0012429432e908f0cba2b9c26e8e8b092219d443b87a30f420a7c753871f1ffe0d0c9108219115d2b9e96f8ae6a277429432e908f254a19c4374902f00123dae19e913b0a663daa817c6710dd2182432a8e39205d429637491070012463c30890a4a31f48fc88380090dd20cf48c78f6b0a664af28c7c6e90ce24af489dc1ad25b2281480c5107a20e19c437486090caa38f4817d02f0d59441e30486e9214b195471c4ae795ce271a374d3250dd24e7432e82bf0cea1e8c75390a50a4a477c85189c6a14b1ba432e86750f463a9c32a91432859426e9ab861f0cd64f0438d87089d53175c9174b5f8cba19d43d486b327852b9e32e90a52395272e75491648e9b08fc4e546e980121ab4338930f0dd230a41e291070bc5037e2189171264208ac0138f0b0a32407406f874c903f14e405346e980124c3c84d8b5f0c121ba426e881f277e451491286750f5a1cf48c7921924221e6c270481f8dd213743388ae7103e241a573c009261e426c5af92588dd30024987909b16be19c457386e896bf44ec01c921495cf1ab4987841327b11ba600486ad0ada2d7c57386e9280d186e30d86aca4b31ab433885e30c1215b492c542d927224bc8e58944a13700243568671205f0c24614943096bf19c484d800884671824987856d245639d4a168623205e08cc5af4e71a102082473852638b72390c5e2525ba4b6498c11d5433a0e610543cf5249a1024922a18c2b3251950be2928952a85b0b945e28233014a1c22a15c0150dc63c6c051843b0a2d3bfe0378efea84f16dc2df87fe8837030c2a8841a8fff46a420c84ba86031ab430482b3164e) (ReplayFast.packedGroup 6 0xe423f6c7c512211f3e7538148850f10c499187d70c960a1a1a8c22d200e4fac82083508a372334291851b12911f2e2bc89108f7f008c09a4363a0d219b49538699023a14dc1b14199927e265c0cc8a4c8de71d246e946eda7ba230a2d3d40d120915e66d28fd08aef38cc8948da5228115d64b1896083af075c3df41db8aee076a2a3c5731079127e28d88f0876712241d9442f8af210ba249c66b26a5111604592928643195419043d786b64a52194c32922410e9e4428d5685bb221442242878f9e1f2a13ac13b11b909461648ece8487322402641719a9a03fa09fc92b204100b6016824301061d341288171055e1cbc1488671027e0cf48698275050e06dc2494287a25e22148348d3484eb14f44138e2882e31cbc30f829121a619c415a86151e4e15d405c82dd0e5e187c1ad93cf1c7205c427d81b70b762eba128c02d0e5e090c148912f01061d3419e86710bbe261c128860d050e36ac0d18c4f00ba09d2143d0931e3a13ec0db8ca684a300b4121872f05220d6c3a690d30cda0cf415a90831e4e02e47468251050e0b768268e66850f0d6c336833d058e448492492e684a300b41ad80830e9a0cf4121872f05220ad405c80c10352434c33893cf22aa059409585df09f63dc4940909d2685090e016835b0e9a44bc19e92c123c2068c1218b3d104e029a121c0830e9a00b41ad91e10e5e4b040d1912f0ce2177ca1280a7033f0a6c3d5417186b6397c71c8643252900b6041874d048609441aa82871c4219c4016817106fe1a5c1af87d9111e47520b8c37f055e1a5c349835d06be0cf409d83710a060b7485886f31c964d4c23685df1bfe35ec6fc81710a8e1bb40cf428784a200b434982430e9a0cf4338909f07ae189418687f882db0cf41d3402d8e9a090c1288355005a0a1c710849f02da0d7c86b85a7088a1bce1aa835f067a35f402d805919f23cca2d3c60d1f3634cc6c1449f81061d34121825106aa00b4143837f06be19c42ef8bad23aa41341338e38888b4d5c8ea42878ce21d34016901923a905b619e81a9195201bc67c80ab82d2034c95c402d84a20d541ae835f0486020c3a6833d0ce20b7472f810d088a0abc710802d21ae14ec6be805b1fe900b6710837f047a04ec2ef93a90fb24f846bd8bad1b3a36a47008d551b0638e4143816d08da094c1338dbf19be015401680ab1d9511163a6825106aa0d74121833d213e0f5c33590d70a7635f4654920f00de1a240028da687af09449d486710106177c18688a2874f0c341ca42dd8c1a32a4732908b0c7a3aaa128c6710e9a090c24d82ad04a20b741d3901f23a90e9e19e83a7268a189429e88270de50e9e31489a30912123c80842dd8ce21d3424d8243055a0e9c16e91d4874f1a6c323869f0a7a14ec96886f285bb22142224251848619c43a6849b055e0cf416e82510fb24a9c0d181ec84a3183435342438e9a090c12883a707ae0d7c1aa869723aa413424f879e87af0cf4338849b21063cc44c3866b0b4d094612180830e9a19c48ad83a70c2a38e41eb87ed0d2e09441e047ed8c2a38e41eb863d067a19c42d3c30d1d190e9e04182430ce2187c18685a684a30c344474243874e475433880830e9a0e9c128861504861a9e19e8cc10d3509461d380830e9a19c4128835504860c344ca87ed0d4e17924cac0830ce2169a121c355250e0d7c826849f0f3e14dc18690df0485127e05d902d01de003c95c4251867a126c34d869f1e4e3cc431e853f093e4134128868e874f020c3a683a70c2a38e431e871b0781169e2ef8c7a874f020c3a686711ed6292c1d38355250e0d741a1833d0ce226549c086750f463a9c52d80e5061a169c34a8eab0352455405c83948b4f28b408c85a6949719c4041874d09361a6c34f866b0bbe1b9c186818f1b3a37844394a2da23e1a622d3c6750f46169c55a4a118b822992501d293014d111619d869f0a6e14e46c18444939708b409087b68e9b1d349ce4995932a28b45258a03054a2d7a4e3c61f24a50b7630682dd242a32a402c80750dbe0d449f5864d0b8604a481247fd910a10cc7a5474d810635bc8c546e9869e42ec81c46df845a1f5c61790e10912307230dc6370f1e3a9c8ef45d380222a3a27bc2a5049513c66b7939c896f07940f3898c89370cf4222c30d07190f0687683a79ade48fa121c0ef06a2090a16ac29d07210a4e8fb88ac846700441094083846615ac0579327010618449df86e90caa19c414983a705aa0cfc25b43a78c224efc2b59327213613dc188890718ed0b56915866f1efe00e41d383cf05aa09bc1d1806f05723cec10685d2852708cc2b580af264e18449df8e750dd219bc32a82c71f8200e490a8293058e19bc2b5865523710a4e88c84b6815f08cc1e084f10ce2020c1888233015e1ba42228293096d11163388fd8815f1824987909b0c3e14042588907015d0f06041867106220c062eb8c7a85f7147458f42938cf219bc14992b70a0e0aa2149c6790f521acc6739428851b0ce48e64233846619c414981b6846708cc180833f0c22020c3748671088a19b41e0930f264e0a3432685710622186c17d43c18ce2020c149849b14220f0230dc36b255e09d4137806f0571111618080830dd219c4188874c87830c44a01430181060a4c180930f07810c06041829306020f0622283c10ff9111633c87a30f52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79c465483180420b24898482f905a40747ef818b25660bf2412c0151d0a041a410c2c7069e4cb489047f98d1a0e523f6d12f0a7e434a3e5c53d21a51d5e33486530c96193c6ee47418122182c3e28071086247ba383c2c70aea0cdc8b683651be50fbe72d83ef08d1124e33684928aeb0b1c1b29006893f258c24f44b9886212e48668ab900224c6224fc575093e2ce236fc66d06ca4532357c61304c61d32353c05d00b209ca350d0690cda4d722e5c643210915de03c83c717dd13ee1dc8ada89c3003400f83d325a5128e968915d014d124e1b28756886701749d2440f80f60cfc81b86a102c908a619f92c4819b19c40b6830f019a02c4004857f045231ec19c85cb0bbd08a60b6800925ba395a0dcce0307c103360b68009016219c42bf84330032077424980cd11c23b4427040cd80f60c2c0668431219a103c94440cd80321b7403d833f258a3bd40b380cd024a06e47cc401980f60cfc30580190ff6505481b8165045208ac7dc80d30572119c880846a881f103c2088dfa8927179460a44338aee10cc0b686790f461c9c00480b106a2124c251898c89e33d7457244a38f5a1cf43d486b3142a3a8451a43518c160ce48958350892736940b689b102da00244d4816b22f510ce8d38da51f0910ae3238432845f14ec97041ef9cc23dec245879e83db33348bc416d816207bc19e86710afe08bc0b686131ea6422c6608643052a07b421583a78c26422c19e8cc11ea6190c14a8e7d1c7e01ec81b886501a60e9c2788390874f4ae48b8869720390a5619e8355238245b48f3910f0d3507b619e86131982422c0a08bc703d905068648141282907b619e861300f640dc43280d3074d05b6058816d0afe07bc11782950ce20c346bb833d104e06a40d184fb1bf6177c3358b3d09262f1c251882082ef05dc5c38d3082ef05cc0bb8d5282db02c40f6867102d9180e29d862521ad15de27088e1096e3b420f6c1ed016207bc19e85770c0601c473f80c11d5a1a960b486a181a64a02301c35d056915de0f7860b0afe15dc28085799b4a07947a245019ade26320f6c0b1067a19c40f644f199821a7434d818b05222ef49ad8eb08987140450e44ab8bbe2eb2215c33d104e068c1868d7709560ab46c184a308564a22255c61300f64324a0a822b045207ec1e39420885f1b7c7cc43a7a58a03cc0088f7e874306440c49132873310c4305807122aa4334255846686a310c441242958ce24be46d288e084c310c40938516845f02c40f781ad052a01ec309924103b221941308551031608bc431835120990a560588671052a01dc14385330a6e14e48268071217a407a14ac885067a182c72b863d04c214dc29c829500e212b475692cb27da4a0214ad0bd254e1a9a143c885035a0cf43cf90f910b612946254261910a1e7c87c84a5113d08be0d6807b10ca062c30988851bb2143c8648fff052a47ba0f7c02d03ba07bc117881b11c108be33c87a31d4e00b40ee822f0ee2439a117d23f03df02c42bf80c9005a19c40f741d983b20ab41d34227804a330a0f7c1ad067a0c34962826102b50786591890883b306b444290731ffe15149eb9034833b09ac96241998d4a0cc2077c0ef03b23ac20a0c1cb0fb903260fb802c816313c4064800903c2050405881990cba19d46d28ed103ba07bc3e587a90d661e8c3b8860b0f8a10c411793c1076e45d429189f08333197433a8da51da21e8c3d481dd0ee21acc0f787cb0c1610c411793c1076e45d449940b1816205040f0865d019200242788675278a1e8c3938199050e130c8b441998cba19d43d18727278a1f148be84c3236d02c60f080c9001213c40cc91a1028203246d280090bce07842788199050e15048b4865d0cea1e8438f87a30e4e4f141a282e31c3a1ad480686b1044e043c05887070d5e0672143c0c911f9066632e86750f461c9c3e2917d02d6470a0a0c1e10cba032433a84f1001205040cc89110f521acc3d187710c161f1421893c1045e0edc8ba8523149908be218860b097243349698491017618b430b94050d42180c29d822e833305040f0865d019219d43d6873d0f521acc2788009126a244430587c508620a1c9e089290332387c7fd80fe828303240f0800909e224e432e86750f461c9c1cc851f141a285c1a2814110910e6632e86750f461c9c3e28523141e05ac50c41ef8c160cdc116921500f201cc21780591956197c7768c53254e10ac30141e1929a032427880090f8a4cda064c7ed019207842b393370cba3d0a0f0d2690193032419a84f106aa171490181ef019217142bc81e083df49048f392a30a7214dc50141e18192171448840c98fda078493b80c9266d078693480c99ade032419d84f11c5e4904309908b122214cc8ae90f9113d03263f680c903c207bc6d2852313a507be46d82bf23c624ba0f0d26901931f643f6856709e211042bf87f91b4a15dc33c83a11fa21e8c3d487a103de078429989a90ee21c9c3ba871f21f2216c4ce81c71b2a0b0441790d50cba0e6406489cf10621d0413289d68ff313c43ec87ed0ace179c2bf85770cf224443d185330f0643e442d8b4d1122108421485eb1afa33fa3f6cd6f0fd90d4630990a91cca190c31f83508fdb28ec93487ed09e10a2619a8e570c7a190c305835517a24f9c8b691e70d36062c5f585fd1a8606bc8f784630512) (ReplayFast.packedGroup 6 0x7a439e837506864684336869d0a7a14ec08e861722360cdc21680e7275a2efc31780df0f1e25c46f989870f06432c14b829b04da108403c825b1a76009c28c80d9060507a60ba81e722ee039c88d91a10f2e18bc30b893f118d05d6063888f066e470c0438edf0e323a9c35987370cda25aa063c0e7275a031c043411f83c60a8c0ba40c783c60a8c08f9177018e05d63c886fd043d047e15186ef1ade49ec98e40c7a2364684a119245129225c2043d17d066a470c19d888f1b76039c9d68087060a4c740db81e30db5021e8be872f0c2e0d6c336833523860cec4478dbb01ce4eb488d84412342140c0438971086220bc3258cb12642074455c40878cda0b0416d85e7044615a483b8dbd1a6217b43958145018e1e143c48175023e3a1c38886eb1d8207a439686bf0696021c13f80670491039e073917d06760cd46dd888f238635946618970836b470c160888f223646840f58edf0e321da4859858323c60edc2b184b912e1039e34691a12236039c0da897081cf303c34691a101ce223c934833723860b0488d842d0cde1a2c9d791771dae15ac34288330baa323c8ee82eb03e22efc7894c0fa4d219bc88d931d1ade45dc76b89070cf21ea43d686b30e7a0aac4b5cee31b5a18ba0dac4312781039e9348dbf22ee039c4b593610e6e1e3c75040e7a4d2078c11e837103ee03c40da8c0f01cd36fe11e866f22363b5c40b85d5120e4c7428386789b770cf49344db98cce1a0a4adc90512b603a45114db58c2219543478db5153a184489c86ad25920cec9a48eef0c3235349488cac9a9b32b46a687aa9b6b2a7460cc0f117d9146628c91171e152f0e62d80070d352bf69ed8628953b19548424869a5122f0c28947d780122bf454e8345159d1dce32a8f52837706ec07287250e263a9c76a873710d23e0a0ddc07b067e40dc0b38193037504863eb8121183112f625e877289ef472c0f187190e1e13da6d5c19d03ed36a687280cd2765369e2cb83cc9ad335a42004ab7956e2a126aec4f51f89128e3e285330c261904345863d0a2a1c6c34e8189053a128c6a1807318164b6405e827281c7192c32680e29ab735743408d5a9b2b13d464f84a92139211681693d502d1201e42288069b27003400f83ce949f293c6264d778462045a4fcc37d0abd0cae725848f0abd08c619a903904620b1c6b2832b069e27e43368d46988b00ec0fa49f9869e0cd41638c4490f727e443d81e7133132f67938cbc93f321ec4fc4d578ce24cac04146858cce1a123ccc2bf040a1e648e54d538ad6175433391dd0efa029414d8e611d0135365a1898692c30c144b0493992724a726a3c33519bd35160ee802c9a6f0a941028ec7239534c611190eb0e4934561518c369a1300248e78f6c99ff19548074cdf858e4924532493992721c62665d3610f8d186e83a861b2439330e1528c36902f19bc2b592b123da0f2c8ee88171c1932a60f392230e1a3a1c3aa91df0c721d4a61dd41b010530de0f18c03a57e3d6c94e4be386ca1a6a3a5c2ab0e950ffe61e8c3b07fe30da4dbc3ff17c60444601474b854a26da3a1c4e718791af69ab90692796029a2e4c8591c8215621fdc1f303e2009a1dec0b722150bd614d82f50b8216ec17585c8872f0fec35e87430e960e5c13883bd0b4a4e8250dd3a71436078c4db4ca78baa35425c3d359170d32964ea81e3146d32760b680089913016402f846697072e0c1028a94885f0cdc1aa842f139526461a884311fba2642641c60f1939319619e9014961b2c347304c479b72351426a8db48b5b09842d645b18aca16c2617c091011e0dba60ec4651fe63d440b1807c982b16e48324c0d864a41125f9d2431cb9233e15282ab119d2ade55b8bf30432311c2678bf697e730dc2678bf497a7060c0c28c04979f4ad45e78ea3022a2fca5e7cbcf17a52ffe1558bfb854a26c25f5c3af258d2ade55b84cf17f52f7e20b8559091649b2147d051051e3bea07ec0fd15092f466028e930a724a9a5dec5530a521452382d34f227a1c122f7c2ab0bdd2ebe15191d28e53187c39446078c0e396ca044b879d263e848b34b5f956e0ff462f4b43814a3cb2464c8ad204122f646488bc96833e2c1fa88a925c52ce66418bdf02222ffa596cbed194e04446064485890a1b9c1364b05801e2c12593c8ad08712c8e1478e92963f0ffc6324ab7988e364a55acfb51bd1296e9d488231d2529367c590650d31292e24191668f4f09ec3d34a1d8cda0d6c17c90d29433123c77446858baa1a12382c48b0abd0a0626e8ec9036d070e0e182810e09096e16481f100e6096c053820923f1285e8c29166830306049488e92865742040c0832a8ae318442b881f10b41283e98a920a81bf19542b68c8f01bd2836207916a940701f40078037194927c633486848f7b19b43de49cd9f160eac1f983ad0a25265e1d588a91d6a118a3dec7bd0d424b624caca2f156e2d044e68b4305824d924c8c60f0ada4c3c218915092c7082c7854961867a39ba4a4c617127f15b48b849398d664872499c6690ca6008492b929a84230844921931092570f0c1e58d3a9253452420c49098bbe3662478c33723a123761db90cc91b706746d348cd8c3e1ee2465c4911a6d228e03980c2911f4d9c4e9479383ce07944c842fd9f961e4c83c82fd0142041a422cbb11a12091468a483d83ca)) (q (ReplayFast.packedGroup 6 0xb6476f80e5201607a2065c12b028202cc11e822302da4d3487680cb015d088e09580b3028219c411e80871aee06d40f487a31d4e4a7491f41b9816608f425b8ca482f3185c90e412b8492021c0bc80b3047a09fc0a08c6503722cf4301812b0fb205b455f8a7b16ca197416282231d22180c59e87270f060ac418d853d02324bfa095c33d0f960d6c39790d3104e029c0d48e7f00e24784095850f22aa392c9408464837331940dc860b086208bc2d68e7d1c7617fc302927d000d0926124808702f202cc11e827f028202cc1a5835114f621fc3d18ea704ae28da1a8c72f0c2e3ff483a434b816635bc0f2918d1471095e0598d6f253a2afa124cc65010d05061248a3d049248fc043833d1ede183c4208257049202cc51d8141146d0b8e15281e50dc1095e1248179010e02cc11e923f04fe282a124c179010e0cf4059823d0492195412b82831ede3d8c304811703d10a0e059823d010e48ec13f8ac484af05e412480b304ae48ec12d8b6d127e185c49c425b998602ca12bc0870caa0cf40598f6f1ec618246618b28849307845b3808721da21045b28179016608f413f8cc3157d08be0d4839883c302cc0f593610df61b2a0e4c087016608f408b8ac282f305e4043833d03923dbc90941c9a3aa021c2758c6516b505e68ea80b3010e182c307931b238e2d6c9288141854a079470b40b38392050490980b302f209243b984eb16b505060a0824902f202cc04390a7045e3d4c39781e10c82036403d8613067a0abc156838b218a4b14093886908523cca117c087016605e412b8248828305e41248087016608bc0a082578c260e9c7a9908b0352068c31f92a722e108be059817904921dcc0e4921302da2d6a0a0c1790492184c05980871ea6422c32086430c7a08bc6b982951b060502124c08702f207244ed80b3131a35bc63289d483c30cf44138e6e839307240bc80b30ca6021c19e8f6313aa46044d4884113b2263416084b71135072604392f102f302cc95281c9269a021c19e8179214243b499f824916510726043833d02f24284876933f165220840f493b1247d05e691d81b50f463a9c0bc81e9247e351476f4179a3aa021c853816d269a43b404180cb83ba3b4491f40b3810e05e48ea80b3223205e40f481c902f206d406587a2836b48ec33a86790cb607842908b4681973a9c91d923f1dbe077404183c0816705e48ea85030f86072491d80b3010e04ec004934d0bce197433a87a30f421c9c38f81b503d20d1435a8e1d10920b8c065900c836b04b43ed4179839202cc043833f02f206d49098aef04b62a0451e8257158a0d44096828309f22db212dc1c9036a02cc5778179147a0d2c56282c115de484c0bc808703ce0aac44d825b16d906d626d81c9016605e4043807b036a14040ee881b11c219e4718842c8a0305e42808d6f142914060439415053e12e20dac08709e23e1440d81b5097113e686280e52132064c84a81dd1d4e505439b8f1e89b7072426d8b6089d735bc7c244db839202cc0bc8d6f146910b62c488dd1e9105e60438a9d16ce2ba45ad8179001229ec1a88abf04ae28da0bcc087153a2d9c5748b5b085a505414f84db0cf205e43d683430e7a13647d78abf01ca368c51b44db97f22d9a216c087153a10b451b44b9897215342a48dce89731a8c2a58f36885b07740438a9d16ce2d6c88c8abf05822fe475e434ba476484c043833f025a0a0c26c90c501ca0d0c0c983770e6e3a9c0f382d884af0d140dd40b3a54a07244d8825713aa183c4ed898d010e469c13f89a901660f1485c89d70cb219d43d18ea71dbe07741a540b38392469c952808704fe276c4d8825713aa26344d482c109d63af40ee80b30697275c4ed92a5185a0aaca0b89d88167195433588130ad600245df80b3084a0f2c49581db1e25095e28089da8393095c04381c9254a09fc4d489b105560d2c4ce834511663b8c4eb87371d4e26340a488af13aa077430788328697095c15989b103922634155834b03ba12dc4ea92a50c1e20cc4eb842d0bb627344e984df139e26f41ef8dc70d023742216d14f26aa13e21a5c6690556021c952827f13523b7c38c8ea70d661cdc4b543218256131c416427f86a2045a12bc08725e2095a12dc07b003210c486681dd25120edc4654257810e0cfc32983e721422ca487685670f860aac93d8753247d092693b923e83d3136c55e41c9810e475497891a6836b07747d640d9a82a4e6c8644087a4d2021c99b911b23420afc06c917722a649dc9d6881312e1036604393372342446c32a860f0d1e03648be833b066a223c8e18d3719864eb44b8861f127d036632a91a12236183c04393370d1e0afc15580d9263a19940da91c3066e223c27b8d37194201849d68343270620cc2ea92ed0ad63b5c3be91dc836b446c3078087266e47a445981dd10664eb206fc25706420f0c06f834081b30aac1b8865d0012252482b408781b24c74043911b24d235bc80a917681cf07dc1598d9881b303648bb8653010e446c07383051cae49a48be89711cd60aac93d40e781ce03648bb81c9104206d493441c9911e0a9406c917703ca05d615981f71b1d039e32980871c5a446a06cc653010e3d8c88d40c78c1e19a43298e791dae15ac1e5892b0ca23c4c0e491ea810f49a406382ab010d031e063888f010e05d40ee81e722ee) (ReplayFast.packedGroup 6 0x674673879f0d92049c362835d06761714869842b1022360c0ad80f7035a0c3432988da833b076467385330f3e1b2409386c506ba0cec2e290d3085620446c1815b01ee2c2c0d691fd0c82191c8dd8b0d033a13f40798c8704da1a0400885cc885710ac9c446e18b8a128c7a946db8a66171436486cb0a260cec21d8023026614a4047933110b6312a365c647098e40a434e46c9867614cc4148517145a19042628e2f091246ec21d46c59ffe4d046c146c383ce2e0235fc66d066e3fda35bd2a71105124e118831109251ad6724838118090b861838a5b1885077e8d78365058e0b8406e81de8d4717546dc463f943a20c49484637a3ea021a2d7d06922ce3a4c47f853706d60d9469a45ad846205b22d4c4a906f116767aa87b507210ec69ab86650fa64584329856b0f0e0ec440b859d245e448c73a82eb01f116767fc8eb30992398417a91dc8a9715ac89c850f25410ec63c3861f0ad64d5c9e586650fa6458434190690ca6329c3088e791fe2448c17782f5180a006c81383b104d647ba08ec66520020d94163928524ca14dc08e89a30dc6024414b83608a9300449bc413f827e3f4a29ec2ed021114ee4ad934907be243228cc95b17d914560048a3b0fae3aec567450f97ca1672173cfd112220b9c4a645018ade168227ccbc1182e050c5ee44f1842a42048cf44eb9d663c34364435386a6449a1b0c361233d0c9e41e832689b721ec6ce44d9835e069c59e9357014d048e7739255024511fe30490d888634ecc980442d81d227fa01ac165006a078605d81e088531a64077840f8c8e1ff21ccc6550c3e2cf4150866b073107ce3388c2d010507c69de8082826315b499181f103e604c421b8026878312b475643a7840a310a1ccc56b0c12502c3dc8d33126221848309395282108de7988236871f19644b385ae86a3184473c8833260a00fc792434b86ca2992198ce97210e4622190c619055648f218dc0fb0f3106e681f818f03710ac62058eb485470acc0fb831b05620a9415142b186360c8415881f70566206c4c482ab05450c6e50d82ab06350c9e46a81e311c90c863a5831b85660c4462e42c588ea3ae2158c9b903ee21ec15982a38622363a141c249034909fe6b5825b9b02361c6c88f091a79095e9a38e76849314cc38d829d0d3908de15a8d7d230d000e10a866b000508be3d59363195907a6346838f0ff1078622f932920590726281843e8373495428a41b5864e08dc45b833f0022009485083d482d711fc772412b8b2e4a32017c44b1d1200ba065c1ad00f6103c5f740b38e36413a043c087016608f4095811702d6282c05981b5057e477c0da80b30196021c11e812b022e05ac55082a705b6002456287191d4e1acc39b837506863a4c30b924482d704ac0dc816b016606d41a292a882d707a40da812b01660a9c76e88a6825706d409580b3047a021c0e4827f049207840b58a0a83c302cc09581c9045e24fc124861703c1092609581c90166204c0da82571a6e07a2117c12b0392204c0da80cb016608bc162816b04ae2ba49c281e8845f04ac0e48813016608f4043827f036a0b6c1178abf019a2b141248a0a839306d406580b309e2096c92883450391096e0da82db0256021c12d9213019a475c5ad425b8ca646020b5c2a7068a1adc0b541b5836a27fc0da8087025602cc11e91ab04fe295416082831a2a078c8ef8a7f0e3210c438788132446096c11093851f1229ea141c1b50196297a12dc1b514f9095e0658aea84473acc7fc84c883c30a8c08f862e83934aa47c241b98372096c0f441b981962bb20dac12b016608f404381b5037219540e48a3d23023e140f48a0b177e0a9c0638a390eca28ec2b68991127e0c84990892b0c2e24c4362907103bf19b49f18c04839306e432a812b019602cc04381e12302077c5509251023e2efc063921d045e185c30c893f0391077e0ef812b01664a7438c86b3044605e449f4223819602cc27892a9246a48720efc0cb0166077c2788d15238d077e059823d0256032c1598bbf0c1e031c0f1929d0e321bfc38786b304b62da4152921d0c664a7c12584910b5201840ef9163240e260c6ea86c31caa371a063c5d5018d078605981e324260a0c0658aef04ae02ca0dcc0b303c2088c0dc921316ce0a0c0f58ef88373194c043812b2302092455f81b90166032c5748257854e3b7c38c8ea70d661cdc92286f106e9092632980870256460406580b303d640cc3bb871d1dbe37b45504223947a078451b81e9016606e46f6903283c3078451c8a3d146e04ac059823d010e194c4278f8503d212dc505881316a228ea0f0c1e1044508be043812b016608f45ae827f1581088e09580cb016608f40438ae916b62d8c13f8813157e34545b241b58cda06d411181e90a0e02ca111c8e10cf107a60658a14836b04ac06580b3047a021c0f181b509e209fc5508edf0e3a1eb49088678836b078c15184430cea18dc0a0ceeb23bd04ae05981b5247648fc0f1814102564d320dac0b3036a078c91f41b5a47e02cc06587c323aa021c0a0934d036a07a49548edf06861c6474986b302f106d619c82c7025a1364198834304422eba0a0c0b301961f0c15191d5010e472c8f48f790e3207a41a1870f067204b4941832e8257032c3e191d5016608f404386711b4a06d487687a30f5a02bc753873d03ba))) (q (q (ReplayFast.packedGroup 6 0x1d0414186d3189e4c34448865109da17cc2638f6f015a21e48158a96815b1a047e5907900cf09b41a0404799ce00bc4b7866d0492155c47f8533200241a443686290356122428b815302a238a47b7853311fe19b41248629091225bc800886d09ea4f3c02389f105de019c9789015011307dc3d5406793f633b496d80670b321eaa033d1a9001601465818aa71376330c51040479ede14cc47f866d049218a424485130c9e41a44b7900110da47f4083846d09ea27ec07b86811f9602b461c907904da011c30a8593235a111c55389bb15a22c043b28b02808f14cc289864f027613d432984dd0a82140c220901508ca3e3c63c8bc10052019c35c873f0ec614bc0bd8bbb08ee352a017c13101ee339c299810d180a1a7434f86470c2e144c4148421207e05fc0c192a719a600bc023849100122dac02885df1bc1014653f8a990fbd011e6028308805f14cc60280f70d3e1a74323882902fe339c95380090a26334c81f83ab0842185c09f802f09761774023830b1bc1011e5b58a7f151a099443584c0805f14cc34f869d0c8e144c244819d04f203dc414817f19ce4a9c0048cd3207e108430b8c050a82140c1fc81b103720c2c09d812d015a011c66e8df71bde377c51284710fae2a6c0178586808f310c02380ad0a82070c6a78cb51a9211cc028817d0111070e6218047015a15040e18deb106e335c239802f14fe161c54d41c382f611e426a88a10a59060e08685330d3a191c34f851309120eac6028131027e03dc04881ab017e18a418587c5086e34b42ef821508324524946410d826204fc07b85330306070c0488093015206ac44580bf016e30bc818810d048213d44fd8a1709761f141e685e12351090607b85330a82140c185827b0e36191c322851310520eac81e804905c24024004824085c303dc151424188624ecc0288d1f1a2e34646788d211a3a349423a824084f703dc3148f990545090613d817b0ed5070e0c180f719ce14cc0e18e23053a12241b7887d0361070e0c18131027e03dc299871b0c8e19142898829207a070c05281b10372090404d90c904da089c21d42418a6603dc8b382a2838714cc38d8647105203dc67381c3014d04fe07b8ce7027e2d0c369413f817a14cc34e869f0c8e0a442898489033904c607b8533026202f409f90a1066e388434f829125b633540ce413f9f563f22098c0f70a6604c428b851302fe191c34e8e7704921c6c81e812d1f123354314413181ee14cc098869f03061c6c3238829038606e48b3830b207a0b940048b6b207e04fc2ab8543276a4ccc1b392db11b2240c47c8765124d06e60a888e6827f14cc09891670ab21a7c07b871b0c8e20a481e82e509fa0c2c004903f075606e496d813e8387029466a812d19b506e607b85330262459c18580ad0ab21a7c38d8647105240f41728009207e0eac2a084fd07f204fc09d812d19b602949f889b918ea37146678d01005d04fe66a93b308624fc468f8d171a3233c46908d1d14c6346a098c655032603dc67385330c2e1224276813f034a18a42f387c50ada10dc2f983f70d1e06e40ce808f0152222c05f80b70262199427a8c051cee40ac18f900f0d0201240bb82e104822e7427c86d9263e24d2098c1b9009214cc05487c50bce185c07b8ce70a82140c1858429244a020c1cf8c430a2a10d411e8131185e31d463c8c6d08e605f429781c30e6633243678db28a2b33c4690817b048110d683a8b9c84832ec468f8d171a3234842398241038510a607b837b86160dea207d3b3137234621bdd3b317b90676673853318fa388c8c88828827f03dc04880a1027e4b6c0d8413f891202441248647105214cc979862305360a7405084ed0c2e108409f843b23ca008c009837b033a1eda1bdc11901ee00245b5819306164a3400481dd0a2a15a42f587850f123a1c39e837b143e3b7c552437b9e02276a0ceceb3101904fe07b901502a606c207bcce70a66171486980f7033a04fc0d681a71ace13640d78891014e301434e869f0842188c14882970c8e20a47eb85290042003c011807d08760dec2ac84fd22c613740fe8da9100e276c0b689f70d7627d21bdc19d0a6604fc0d685c5034e22446738d670d3e06bc05386230d3a191c4148529004610ec31e8c050aae12a42288c9b1b1631da09fc19d0a66151496c813f22ce1a7c85e84af09f904fe20792d9033a17142998429011e43e41bd82a1027e12fa1bdc533081e1714214808f112202440ce92d90c5217cc25790f90a8a434c0dc80f109fa194c602837b085744fc37644298a66067485e8c0508520e4c869830c88534b6407b82911ebd103e96c853308523ffc34e869f052203042074429a5b2067485e84af0a8a339c1ae833d0a660d7c40880c102b647f486984fd01e63bd4340801107072a3c3d5419d81ee14cc2e280a50126028c0ce92d908fa129424184291121067630180a30126029407b853321a617140d6889108fa12240f685590d3e191c5de8381070600849b68ff9251903de29985c519ce0cec85086c901ee1b2c3708513033a028c23e8435091204cc96c869f0042003c15b8383255e1b74136419d8a66171436480f70d96144c67386e106761b6c1f3863d0d3a092438d8eab1ace17f415792d901761eba07bc6c90a66434c673879f024e10ac6c1815b01ee199418640f78a66) (ReplayFast.packedGroup 6 0x4c22032c02f068e189c29982a1268a19ac07b8ce71052062473b8d430f1a0192020c02f068e189c673906900822c2c033406992c619ea033c033005e13f49db4041805e4e640784033805e4d5c3358ce700ce0a0c078802f0cd60d1c9ab85330542194c9db84f519ce189c01980a7008e4d140338ecd189e0a0c98680691286031c020861308d63e3c82e8548808301a40178ce70cd64d5c03382830a660a844a180c700664004448930d068e189c62793451d9a194c07b81ff068207dc0ed906b284e01047854069805e4edc07b8533068e13d467393570c4e00cc053804700ce19ac14193451d9a4c34329934f060e194c8b086850b7616dc25d84c5235a465c946406799ce00bc9ab83470c4e00cc0538047276e194c33580f725b2350c878801500ce1a0403480f1227e237c62e8bdd05564c7a034c02f276e019c2ea83470b761a040198ce70cd6189c96c8d4326ae14cc15084bf014e011c07b91fd025a4c243ab85132042089c9464067805e4d5c29982a1068e189c0198ce725b2350c25f90f1276e13d432993450cd603dc8b0806723fa04b498482e905de1c142e74067805e45840198ce7068e189c96c8d430a660a8407b8943060d011e05e80c125b100ce0178533268a03dc834812f051e00bc9db84f517a614d429993450312145c42584510ca61a1c4268829098e0a840979069068e03dc0198ef5060e45842dd928c806706240c68bd320c62edc0198681227e230a019d16123d63b0c6e48066805f14cc0868c05005e151427a8ce70cca194c04d92d900d203dc50b8047027e392c056814f0d0200cc346831f1cee0ba417786510a22181408087aa806704340178545029e13d429980f725b200cc6738069142e301409f809b25e63dbc40885f311222404183414f821a00bc2a284f50a664bcc96c8ce7180a01a450b813f1a8603dc01980470136392c05687e70ca6199400a8c0509ea18247b7831f1cee4dfc3408933227e04cc41a88cf18b902b604d810d0a6600bc96c8069142e145c2f9803319ce4bcc2a284f5180a04fc05380bb02c220a46a180470ca6199400a8e4b13f6185c07b80ad1f32053c340842a829f409c25d8c57176e058446f88b91112332c45f40ad821a026c299802f25b201a450b85170be63dbc2768829098e193c0198ce725e6151427a8c05027e029c05d8161008e194c33280151c9603dc73b834105b602b411e845a827f062444e884a808f00bc96c80690c8a1f04023410d805e4b642a28ce7021a41a433682490261043601792d90a8a043420a85e282632c2c27e410d81ee03661858c7a813714cc34f88ff01ee1c6c3238829207a19148b3810d0616144c1d593a90fa22dac004809b01b20a8a086c0d90a66459c01792d90a8a10542ee40d98a66459c47f80f706161a7c38d8647105240f40c48513075600bc96c854519ce0b9400484fd16d62c2c20a82990fa101a6299847d09061c5a019c03301e101963ca9020808f0924314871a806700bc2a292d90a6600cc323863d0cca144c414847d02ae3adc66080471ee210ea023c0f70c120f9c1514033805e4b642998ce704921c6c019851310524ce40ab8b0b190e17cc3478f6f0caa17745d24033805e4b6438d8483049214cc34e813b0a8a32cc07b8ce70c8200cc0ab818902aa04b43478b0b1a86392c0538e77190e02a42f385f50f5e13f44228ef5005202bc62e8bc11866362402380648067190401792d90e360924299869d027632cc2a280f70a2e321c27685f70be61a3c19f815f1a0600cc2578c2f0bce3bd427e8069015f0bbc34087aa80d331745e08c331e9a011e35c870303823152019c249005e4b6429985171ca6192c34e8cb325023bd47e683a119f20cfc2d0871b01ee00bc96c84830492339c2998c8704c212cc6ae82a2805f339c299802f006606ac0a788290a2e191c12481ed050500ce078802f8a6600bc800906919ce19b40348283261a4f3c1248c4f0da600cc02380f701b23f7c2948021015d0366299900120d2224498693cf11fe19b407b8829076619042638015062202bc7e582fd03a209b41a0868f10da18242ef40af86220bfa034c02f0066011c47f861712de155c29990010cda03dc244862119aa145c28991fd09fa04640a8864f15ce119418885df05fa111c96d80af132900ce023802f12de155c47f85330cda41a4673810d050606ac23684890c42123428b815302a238a429985130c821a3c28b86e3279e400407b803325b640540ff8069010616641888cd880d303dc29989db134a2bbc5a782a7188d00ce4b784fd07f214cc28b86e305b6150428180d908ca185411e8131027e34a47058e0f19c200cc034413f827e2ec46798d2f009634aa09fc03302f604fc6b08d6300d232da09fc0c5027d05ee7088ce500d2384a09fc4d508b2465429541319c0e38246938d5908de381206cc5330a2e144c33693cf049223fc80080f7026238dc06c81b48263131415180d9229209b2086c047005e25bc2ab88ff0a66400483480f70362224405e80b7021a04c42fe85f30f5e1a3c32a82a2826314cc800886c821b14cc800906911224c3447f866d12de03dc673868b06822fac456886d09da09b43e087410ca213f42638edb1251011e017866d049225bc2ab93cf11fe14cc800906901ee339c32984f513f6011c3e08621254e)) (q (ReplayFast.packedGroup 6 0x193400a802f195634ec822830705062f1c542808d156e010c77790e511da49dc46f415d8c861a3c64483871a760c1a09ec3ab199a105c22a93cd2045043e29b84a903aa006c321864d002a0af427a85530bbe043c188830d01fe3d4c6a3813d07c242a430590e906c504f600d84f509520af432181d50c9a00542ef810f01fe04f40ae80971be5043e0878d2282bb190c188830d05d63d4c0fb82370f55043e6aa84371af6043c50688df2692454c872413d8c8600bc2a08091015208446f9862927c2070c1918a5101fe35546918df9188635d46bd8e0102e6043c09e8ce3058903fe174830c803712a400d868d19121a2c0ea802f01fe05ec27a9199193e064c1c3853706f20c1c1db815d03623e9c1c480b7042250649a490e510c645d41d4877706861cf41bb88fc82bb1a34644802f202605740d5836b17a2218a1c4c0ff02f6006c8cc8387060e12a434684f506f20f1c64f85370d1632240ea802f071206c47d380b70422506443183a90d2e0d941a093e903f602321d4ce93060617e400a40ff80361a2c5f585df02ce0ea41db8bed27664d2407f90e4875312a43ff41678d161a3419f8e390545006e25481d50036059c1d4868f1cae177c3098825054610c421a8553086e0c341ad9264886f07dc6aa8d7b1b3a348c0878326886b1a7434c855f21f2434c8f392871c4510c629b912f050e10ae1868da91a450ea600d83998bbe2e920eac5391cf64ba20b3c4a90ab214dc2ef841c803712a4329817b0fa613d48cc8f6f17d6395c9f78613104a006c328941f082e0ea423083c70732075483d8167060e10ac147901282cf0edc0fb92fd27ce10c200dcf6f0c2607dc32984a909ea4fbc72b882517d64664017864b0036490c0c08417076e118407c80e102ce2bcc3ee842b08632f1c0468a85156e439402188f711be20f4437442b8c2607dc2938bb9173a0232214c0bf179d0f8e2fd862882072a1406b8ab709e61d843a383e30205010e04691470222010a20cc5b91f0e459a207c29116450f9e6298c0087430a94919439f843230d21ccc6530bb63dbc32883d50c1615f21bdc6672391083e19f83e6828315ac2ea8b3d2716054c2cf81411cd2083a1b7c6ef218248721a8c8d125e20d1e01784d0863f1dbc3ae85b086173a1c3d290d105a50bfe0a9883282f305e474942fd8cd20ce480083650dca46bc0ef8bb509e10b862b5814085af00bc04341c58ee2079c0e240eda1ca0fe41dc85a712be03a4515403d807a1e5407691b50b1603520cec8351a6a16bc2dd819c851f02441b5836324c90a0e74581ad0f62219213dc4f524bd09862ed826084f319149fc42658c825042130d1f51b290926368848484830cfc77f41ff846245ba0f6c02f20d9036e06d853c83a315ac65341c3831230320e0cacd278d06e61fc8b1a836b1914348419d8cda44b20c6d08f1075060e01f881882ff023c222417d84623b120bdc4f51c91055e2ea922e82ab17541d841538baa354c95883511d65054619e8f6e829f15a441f410587024ea460f8c4d022a044c5eb810517ed052e332870682933c9c08541418cce1754891859e827f4a9c17241318cea1e8c3d4870b025f1acc086ce190bd24912080c61f0cd61ce41cc40f784320e3a063c0c703d60a9c12580f7029a0b6207bcea70e6e052c78040c783d61c343878e870e762dbc16c40ad999a4b5c50c409ba4962992034cb431f49019e15281e3028101960f390db0b11011e62e868118d101060f382ab043e4d7c37d40338772079c5f38148805f019c0328533005e4d141a193b709ba0a8407b8ce7013600243de819321f600cc98f8a14806700bc07b806700664edc020882909fa3b5c151803301ee0c440344041813603dc299802f054200249db84dd0cf21e8c7538771268a0d0c0328ce700ce1ef40c990fb20d24d5c1a38627189e1af4023900111221a8498680410cd614440998fdf1816410c010800f015a184c251826d08d619442db85bf03ba0edc2b1885705b2161452140ad83fa201c4d8409b80ce01940208033005e0d1c313853305424d149db935701ee339c04d88290312029c6a1804725b2313c9d980ad018e2ef41a081ff0042003c80a81fd100e276a063c0f70066339c01783470a664d143138067105206246a1851300ca4c340208901063e0c2c80a8ba920d6509a056c0650066019c9d980f7008202b4480939706162ea2056c067013600bc1a38ce700ca00cc9d9930d0082128c2db8bec813700cc01793b7013602b427e806980ce19049cb84c7005e19ac07b8ce7095215dc96c93f71e2a01a2056c09b00ca0104019802f068e189c9ab80f719ce02b409780a7008e103a056c065006603dc0338533005e4d141a182a1068240549d98a3d13b62b1405681eb16cd02b616082d70e263b5494b8b6c813700cc07b831080cf00bc29982a101ee01944a18009008200cc1bd4065806600bc1a38627276e339c9cc80650c9e4ce40984065808200bc3358ce726ae0a0c89b9399276e03dc299806500ce1a842298f3880cf0194017939900820d1c313853305424d149ab866b19ce12fc46481890d162042032c02f276e14cc0199399068e189c67393450a2e0624098404181e2019c02080330a6600bc15093b70cd64e6403286410c9e48dc4644067808214cc659802f0cd603dc28b80f1025a) (q (ReplayFast.packedGroup 6 0x343a0a4c1e7194904ce08480871cb604cc2ac856109163e1c0d78f73077504ce7248109010a021c02a8ea500fa194c4548f7b0cce1e549ba83af0d060cd415e8f351cae08fc19389130247226c48b4109810e02140a881ad20e63a2c19e86530212199c42388851c7200d40c58ee11a8504262f0914e810b3a94043808500fb3d5403e40859c92021c02a860f04c200c435189971d4a194c7d98a5b156d015632981f71ff2183c71c8e491e463a9408480850b2e183c9b782610d46265c3688653202a326c1c388430ac22f3c099890500aa04f2042c2610c1e1a8c4cb8653010a38e408acc9717da2cb429d4113a1ca044493b8eee820b194c3328bea816b122c7c685d90f0102160788ef5210a3fe203ec18f0ab901ae752833d024606b45e74049854a262a018ca3100920b7401886670d0617540358ea500fa07dc0f38bd5022205cc5ce407d902a3a9403580310cce1a0c51880490ca646ec2ec8b0700fa159c93b91b305c623b203eca8b00662cd2024c0310cce1a0c2ea8b4880632d2c752806b006201240ee807d040a1b44166811500623a94112407d940223b41719183150d012603580f114623a94724806b00fa02140188105044a01241c080b5070e044c4bb8a87166203a484b8bb10e32018c3ba82c513bd044e08991d9128d044e2b280e9236502d64bc8a4515122ccc5bb80e903ce2ec46748d0d00c60b7c4f082491a0901267528e4900d600c41128105016a25e45228b7701d2079c02440b594623a94724806b00fa00c41128105016a0b8c07491d912ed02d602480b503ce0924543820519fa344c0898cea820b3b640c78c048063497c0184085806202142ed82790d050216042881503ed021640a8ea500fa0214082814905850416752807d010a08940e98ee71eaa04120e9cea500fa0b0c042ce1b0da21b9c1248bb913c209f44c7407d806201ac75281d3010a386c10986d1042a1b9c008809100fe3d5c03e41d38bb61a0c82c864527f247fc3088d51080e487c885408580d63a94042877f03ee1b740848815077a0bea042c06b010a074c161c06b1c9203c4486823f979e0e2c0d841d39d4a0424085800f011e205403e408580d63a940e98109047e003c19d808483a701ac75281d3192200e416180fd0449074e724803100d63a940e9831507162a140218224862b074c17dcbcf044908fe084859d001e0b0a112c8df11da247c8ec891c83a71e5468341bd8aaa12d2099c0bb006e3e4403e411191d610b44a2410f87fe256a082c29d184103162ca85e080ab2f3c5db88bc809333ec688811319d100c64868b4b00d63a9416682e3040a03945838e491d4a041408a8e1b03a6084c36882150dce043c9f28021037a024405080a5026604245e78b3900920e1c7b78111192630246338c59187a306c1ed80c500aa08fc01886ab044904460728b0702222f648a389b717e22fd411f8c07062a4ca44d54115989a04540888c1f1eaa2fda171ca0101d2251a16ec06b01e10b365a5806b1d4a03c453a820514b62f5a162d33f214249d45bc429d950a045404642838ae616e472185fe84ff3c9c1a94151835a4662035c06b02a2453c2ec8b4a82e70afc033406ba29e01ac04340b583ce02d2035c33d1ede01ac0d68e8b108e41cc442833d0c1e00d42f0818b167a350a035ce490cfa0cf404381ad1d16211c7b78ca3006a01ac96080d306aa07b20a8c6530b4a05cc0a8914f0bc2184471c41e1892e3ad420041519d4a05444e78d3714e901ae19e8e8b1ede4b2c259806b03c105ce0a88ea502e6453c2ed827d1a6e2a1c654915304420af416093e714ad09f64cf91d913bd05ee90187d882a3453c75285a514b63a9450082050b4a05442ed8a431d4a2804171898f02e7076404341518bc22c1c0a88593027a22a4597415d8ba2487209ecb7d1899043e1f983f5004a3b4a07fc1e7236618e48bf40b78da634fa05ac1e313bd01b6336833723a20d948e6900103161fcc34d4045810e00bc166806d1bfa147402280b7164a020c05a865503ba196c5158ed10cea29b43d18ea70f063b7c1698ab10c720ce43f8868e816f01b404384dd0ce244a46c5860f078a3b5c2d4406d9bfa01b46b792bc816b0bec5a2406d80da02d432d86750f461dc46f18e32816b28c46d289ce80db3274336808720d2011426e908500da0edc82f865b216d01b62e5807b067e184c9e9916b1fba4b4c1e084271bd22f0c1f3855521e9011616b8dd705ae13a4268401b8952006c31e866d0cca0c3402292e9021601b42159085086d01b600d86650bbd011600d86650bbe006c332866d0c7a12a402285370aa61072022c30d08560b7484282a2803712a41fc8441005e15040ea801b0c86193400a806d0d3a1a6464f855f03863e8c07f829d0bbe35d46e68d551bf237fc10880b5008a11cc62184a104fa1e743ac406d803612a429b810f0ac210742ef817b027a024405b81af060e0ba416482cb1be6182c6e1806d19a104f600d84a90a6e043c2b0841d0bbe05ec0e981d50c86193400a802f178604f40ae846508c63d4420b8c4f03ee3e340099105113204ec7708527060e0ba40b981b180862a120b9c1f7119e0c9c13f415d80361934254853703aa00bc5e1810f0ac2107409e8fb10bbe05ec0e983bf078e3edc0ae868d0c2605cc04b88271d7e37ca0b9c1f70c86) (ReplayFast.packedGroup 6 0xa9c38c8c030e1e1acc0868b848263077409889ad1dbe1c743d689b5040e09dc33a413183ba07bc551827d0262196c563427d95460a9c004866d097222543af41ef83ba0a94030cedf0e321acc3878c03049601843198491089a07bc57c8add0c12405a0f7cedf1d4e1cdc38e87ad1e0215340f7427789722252075ca33008203ac58441ef912a19d2075c1ef04ee09f407582c3058a319414242c5805a077476888ba85870c6433a82e70f463194753802d03ba3b7c7688a5881d709dc13e8355066a03ac80a802d03ba093476888e8849b0cd47cf8fff035a093467b8c4481d70d5413b827d050a319408b849b005a18242b6829f1e4e3cc467a84eb0c2e143c30d89e51392137c075428593a2078c768851a84fb195413c872f0c2e09dc13e861b135909f68978087063219d43d18ea71dbe077404181f1041a3c149d542778caa27b413b872f0c2e09e449c8aca84f3001c6bb832884ef27b4152822516d604045c28c3715960c346f841ef83de27b45c082a5195208849b086fb253e080413b8a95170649dc5c2861f07d6502213bcca9044240e456582c11986454c5c28d6516d507be0f78793103507be4f381e30c363b4430b872f1521015604386f3001101065198b090cca01541b8804103de2d4c2ed926a808315fc02040559612021c27a805515c909861ad914b060a176412242498ada0bf2122c6650d3a20c40c082f8847f0d6c39783050c7d081e15282ab136906fe10d8edf037e0a141a686f5040d011e0238c6684670ce47b7422d852610e2115c5df1906178a112ca951a6e27b210ec1dd03e5084e5b983a715050836641808283df021c33487d30bb6031e519804196a6031c55d82c103ce21bc76f808711361c6438e8b570ed21eb42c186350cea2d64329820d16120ee45908e5700ce01044e8833b15c9031e5a980c71ade2d62063cb5303ce031c0f78a77057e021c106d1f5184e2d52063cb53018e29dc0f7c82100822b92063cb090ca62d4c15f81e7113600cc5ab8b210c16213c4b490d9272e2b9406389d083a744a45bd41b386aa1a7c7259134800f41a4397835b21a644bc3368335207208c4163916d000e05fc90240b5826e04d400780b483470d5419e842f045a1edc870806f065e062c9534197836631020c7c68d08c21a9467c417b858e0a341998bb5268905ce2b586550cda0294313820d27923bc42eb934e82d7185c92941518c2239e20a4c2e91d2504ce812822d059e0cbc1b486b6824700bc90641158ce20a8a089c57f054504461ab8358821f0ffc5278219150a2c7c06b40b58cbe1efc19740b39e2e09da042c0250c1a15ec1158084811b2f8c8f940858c024eec302407f876a34ea03ec1a3258100c6018808680d7264c193819707b9012605a8f8680630154024807f035a3a2c42380310fc24b2a018ce4900aa00c4482807f035a211c19e8e8b20e601243298f7125d607bc5e48e39194619f401a839101a61a5c9eb80b2806301fc0d688471d4a00c403e833d00aa3a2c024865300d63dc471c8ca303de00d40698ef501e6174c55b407f80aa0124752807f02163d540c7808f014612cc2ad407f80aa01240188ea500fe1a8c1e686ed010a256c08880ed09ce1f52042c04900aa1bb407887e3010a00c203fc0550e46012403f859a810b139c5f4407f80921bb4724805501e2194c5e783870d1e01fc062811480ff3924078805500fe2f3c0d780491d4a08fc7e7821480ff39240788055009200c4752807f2456084c042890503c20f7c6d380d70716328a042ce49009208fc6d38b2c80ff01540248c850fc5015602a8561108e12bc13d807f03ee422419d8f9104c635f41c8407f80fe00c47528e4900fa47d48a7867d011a2adc1c2837f02f60212046cea514b5021602a8561095e1574724853923e208da03fc0550ac212bc024816b229d015613d8ea523ea296c7528e49006201f41c580851c92043c02a88df035a0e2c8fa80311d4a194c1ec807f0226089c046811126924394331820503ce0c7c8194113a3ea044a087c1ad1c920e2c752803100fa47d43ca87b30efe084c55b87ab016a4c0c2ac40559c923a9403e91f50ca6015403f810f022702d41fb84a70ab1043e7248227047d01fe10a80a509c501560d781ad1c920e2c752803100fa47d40248055221601fc1198ab680ab47d47248ea500aa09241c5803100fa021655b8ea51c920e1c1c0817b0092089c8a484170aaa357202ac1ad1c920e2c752803100fa47d4024858103ee01540a48d0f173a04449a48663063501560fb80551a1e04449a490e5040a087202ac87301f604245d88cef048a2632024c1131d4a3924043807d010a237c5e78387202a044c724808511be3a94018808700fa2f3c1c5881500aa01248fa801a8093043c024874313f9044e08980f0809303ec71a80491a79044e7528031010e01f440a8055010a237c19e8151035a219c80a810f90e638d4513898a82132e740f290e4810b194c7a98ea51c9200c4043807d0ca601540428109021e47d464f919909520e1c0d78e570292044c1d58f8d00260efc7a0411381e2044c687410f810e043c35a855c821f021c0878e490266042404280551d4a00c403e8e4701e205245e78d0f173a044487282bf054a048c61883850fdd043e0998109010a021c02a8ea5006201f40788149021e))))) (q (q (q (ReplayFast.packedGroup 6 0x370446640e18cde19440e987a90d6610940ed8f13004e03843fb86bd0dee431a0b5c18d01d2051454e81d31352110c6328aa0828b05140c681d30f463a9c04181dd1dbe2ac20a2c18d03a61e8c753808303ba3b7c105856b0caa19bc28e82d31552214455d82bd092a194426284c707f648244d440e9831a074c3d18ea701d2020c0ee8edf285e2ac2074c18d041a183c128860f0ad607742d0892b079619540e987ad0e7a1ea4359823101d2078c4978e6512b23b8c155834302d618ba074c51f0cde074c3d187271d4e1c940a280e9200a08840ed8f13121d09460ee865503c62024732923884630b5c8b4420d85ae06340e987a31d4e3b7c8b4420b84a2082c2b5820d0602175c76b818d0cde09d4163904301363acc7fc84c904620b0c739812d21fd0b0e32a8d851d06221a118c18d04a215ac10683010cde3b5c2eb820b04ea026c19c90fe81370b1c118834f066a026a13ac1d30f463a9c0ee82751dbe2a8213ac1d30f463a9c7fc8ef503ba3b7c47a82d904ea021c4a9833d035a48b43718c5684a30c0433890a30621082e18083712839063604381d30f521acc017818d0416494c7f086170c5a1244128860f1912218c35e80711221094601792bc84170d6c1a1802f03a61eb439e82c312224b6c7718988831b4d5c01786550cde1824a0589c7031a395c76b8729041640ec48841d3859e19e416686750cb619c41288d8b1dae074a128c2cf0cf2011412889c726ae00bc33a82cd0cb6195c5a4818d8c3e19545e2818d05ee2c9a167c6750cf219648fd42518cea196432d8b4b059a19e45fc8679008a187c2b986750cae19c4304940b120e12740f88ed70bae42e41f281cb04a10b362bf8679008a19d432c865b0ce235bc52282cd0cea196c33c80450cb229146b2882b0ce20a8c470836320d200bc18c81310a3e24ea166cd650e920a8a162c8af14a907be0ee861b0616185c38681ee858719b48a086790a0e2852145c365058e444c92582f306723a7c9329001176a171c17a4285826a22c405a40cf8caa033a13fc2f31795094632a84dd008a107c3049159178a0f241288f131c8509f6337856b058e19546ee42778b763a7a0f7c1ef05c90936347826b208d08ee6638001008a278a109c537178506562b8930f255d06261dc8a2a818f06240c58c04816f1a048d64047a532490c11d400b818e084c5b88047018e093457a88a50cca0acc7838b43016e092c329804107f22484273897b032a25f441a92f1067e2cec091868f04ce05a49a8800a808f031c126821315ea0aac0208b711242139c023424b9c9632fa109c24d04260554487824d042601041258af716e60aac27382770566011a13bca4925b6052c4bf89f31591092e020824b07f227ec126821304ee28fc57882ab04fa09fc15989dd03c631a402383fd1862165c62f427f947e4b6c0a5897513e62b1a13ec897049a2bc43328c6105662d0c05b92db184a06544ba42778082139c1ef839b1925092e02083f913f62d5463883df1689084e332887124d60c1c2ea8a5b042623bc1d389228427296c109804107f227ec33289b3049609f2126c03100820fe4063824d1242246c0a0892313f60f7c11f892311de296c1028276849b031c5a9803100820fe40a089fb049a08fc13eca9315060f7c64b868118e109de62186811b5d093602083f913f6199416d89b314b6092c1098b730d020814628424b81f62d5410283df1a81031e2bf80c6833b4f2c9ab90690339091e8a58d650bc1071620281c50ea108960188870840f393413f41bf9d3644d20a6c0f1003501861aa92db049901060308041029a021c519816f16124b6c0d1826903ba0c6433a87a31d4e3b7c4aa85251565068e32a81f1041a020c32686450ade4eac79492f482df184467f41678d7e00220a6c041146635bc5a941318122024c69a40eba24a1d32020c06101d6010458b80870197464c065897282430d540d1812081d7010458b8061022604c430688ab01d61b74113808712e6464c0b38577095201ec0fd85c301662834145875a826325cc00c9192822701040308a33170a03ac5c0811315f60aac22792771cd618643bb873d0e021c748af8ee302de06fa089c04114661b0c075c6110caa38f44b9406194660104075806102262c5c57d8131029a08941238b8513da2dac30c827d0442081a112c24b0bae0b945b5908109260892125c56d27f2464a0a6c9ed15f60a9c30b824704ee1f1c753870b03c622bc16c824b152a05341468980840f2dac5c282070ad20a143c185eb08424eac4b2828d04490a163e389ec84fb29043c48711246109de04384ed2756464a123ced72325081e5bf8117237904c602082a2822703ac0898a3300c2010409881e30c363b4430b8e9f14cd04c615182070262020c75982470632225425c8ade848f020c0ee867520ae1e8c30b870b048e08849568e9f001104c60f18ed71da2363482b81310c2e3a7c53041ef84424692098c4430ce9044e0758a33137e26d408989e7040e04c476b89e922ca505c3d489eb0dfe07c40ee821e82632724041852103ba225476886b120ae1bc44d0411381d601040894061808228cc58482a3026207bc04181f1040e3b5c03089eb282e27a2030c1e300c209f20f7c13113da2b2c57d82a703c6300c5c2856d1906464a098c1dd026227b45658afb1dbe) (ReplayFast.packedGroup 6 0x5cc0bec22722220f443ff417389061cc2035c09500d60cec429861302e60e2c5d6868e82e701ac309809506761a9c0b98e47090602fc920889e82e7025402f8853097619c40b990d31ad2154c27f417390a619c41868c7a812b0b5c035833b02de017c04a8629225e067204ac17300d6188404a874d02fa42246c1417d80d60cec16b839102f70d6c0ce40958c4201ac3068173012a0cec0b78c891b06228c0534173812a017c42984bb0ce241949748dda812b01ac19d809502df0a4416a409589060b5c03581df010d01ae02f806b02da4dc433a87a31d4e0b5c2a7817302da3294457408b85ae05ea035c8530ce2434c045809502de065c833890703ee35fc0358da082df022c429867102de004c26184ba82df12ec429912f00be0fc4338808b1bb5025604582d7012a1fb2045c05f10a6022c00e800d03fa420ca12408b80be41a4397912f10a612ec338808b1c52392c4c382910172032430581b923de34b45d2838520d5022e02f90690e5e214c25d80c903ee06840f0819f1a85017e338808703ca05bc045868d038a074c3d486b303ca1cbc30b801d001a016402f81fd0e9a3bcc233408b8cd60b5c0f281c502fa400c6b2907721a60d6c42984bb0ce207c400680590116420c1c880f50ece08ec00e81fc83e3021c0f2867102df1364064816f030d07960439357167a0b5c0efc19d03b70cec1ad906902fe029c84f86af2115071616b819d82da23ca0c6d357167a0d5453c927302fe207a0b5cd83055e05aa0bdc16d0e8905ce523851f127905be9ab8b3d0cd612b46a1816b8a72227a0aec293087d046e19e905a813f30a42f1866b0e5101a633880190455019e0098eb325624b3a02ac205140d00ce019806515de01a402a8aeb00ce03845744067942a01946b78aee80cb0154575863700ce00cc08d806900aa2bac337833706ca3a4c043834b00ca16ec04f411b80d200cc08d85750dbd019e033808682372a8450a8ad30ca601a402a8aeb0d0a2ba49e884fb210a03c498f8bdc80d301a457489b1054a079450a93610df6087a034c05515d600cc034801915dd01a64d8805515d600cc15285d50ad619549fe9161142a2bb461b8aa10516077a02ac03300aa2ba4034861702362bbc749836501fd046e08d89b100d2285430b805515d2186457682e50ada1824019866d0caa217c0f78083261e24fc495865111fa44249218238823701a450a861915da015457485a5006615d4550811b15de074c3d18ea7043a3b7a08dc06900661864576857500aa03fc574409f942a504c078931f17d901a604f8aef0cb2027c57780690c7215a4576803303a61e8c7538a1500aa2ba42d2906f03e5027e02a8ae90b4a00cc04f89b1029603fe043827b00cd027e50a8033243a078c0ae878f263e1c2c75391a5253a08841468aa080d30e3c82b8bfb0066074c3d18ea7142a086476f8aa10aea0cdc6848aec80ab159450a805515de19647a14055942a00cc02a86171d260d940b54055806616941b7816f029626c2019c0f715de0154574803315d603fc52f405580aa2b4c08d8adb092a03dc577803315d6297c3328a5b040a0e9c9358681013e01a457189fb07be035c6d3813c813f03dc577803315d601545698ae313f6027a08dc03315d6046c4d88a5f1a6e285208dca9d12b2183c07b8aef0ca600cc575805515a6297c332808714b600bc347820515ca0cdc4cb8ae31542400c1ef811b1ad903de52f8a15057e01540198aeb0ce203da019c03315de297c32e80550cea1e8438f87a30e4e3a9c0048a15057e271c1a192210402181c1108f8315421d2430e4033810e0154569814515d2297c50a82bf02e626c48f18ca900662bb4110854715b505ce0a28ae90de62bb450a927714bd05162ea866724d501560a28aef00aa176c900414580aa00240f881dd14be3b4450a4055828a2bbc5748a5f0cba19d43d08087005e28549fa82bf1b4a18ec4d8856500aa2baa0a2c1450c6e2baa0a2cae914be476450a40ff828a2852033ca1515420b040b991a301fe019c4d840ff95a62854978941315b62ba424a80fe82e700bc47e40f7a2a62ba42d28aef0bc645943d18ea705a6077461d86ad0ac62bb430c80f7282d05be50a816ba37e2a820a2c5650cc21f3c390877b1d2a48d47ce40ff8f920712032c02f00ca4fd45718ae90ca628540f380ff15a647d45758ad505822a84427814481ff285457481e7060e019442f8ae3005e23ec1fc84e701fe1a042f08c3d033a07da07fc3f9142a2ba40f38065187e07dc113919725e213ec6464065942a03c498f8bed15d2021c50a931f02d62b4c33291b30bc203fc31c85670402019457684fb0c161ca20b5ca1504f647d457485ab15d5051616b92b681d323cc2bc8fd0803319bc00c809b047a19542b582c70ca20d940b9817b05ae485c11a866f06ca1b3204dc0e1028a082c40b866f0032026c338831101d10516070818d0cde006404d81d30f5a1cf43d18ea7010607744d882d901ca253c80582a881d309dc13e409b813607fa070c16f0033082c0c681d30f463a9c07480e1008a1b547cf8edf03ba020c00c81e30e6903860c681d30f463a9c0b58edf03c603a40a28a9d041631940708f7d06922002070c1450c1e15ac0c681d30f463a9c0b58edf03ba168449580e904162a7404383cb1aae205c32a866f01c2)) (q (ReplayFast.packedGroup 6 0x195c1fc80410cea1e8c753851d257a49bc97d40618096021c0178b24809719b406691290cda00040668009146e29ec07b86570cee3f1c0e387a30f5a1c9c39e8061157e012c6524061992a0d14955896d03762752025c6450c92401c3499008804f3abc10b4021858e2842001c0310cca000c01091e6803300c43328ef70d02486a00bc0b72351000e018802122ce00c4602838122c2434c710837d25e6005c3328003042a1f6400c889f091a009c2ed841327f6459c8b08f2b0ca61a3c30a823d18ea31e49468c7117fa31bc135804b1781009e00b90d3180a0e048b092f3042a38841be928d018a3dba00cd16725e6005c00180930c51005e00b9167180a18941c090bd22c242fc34280bf0b7229bc25d4017804200c2001c0170cd62cf42b982a11aca187c34d83550702009c04980190ca642fc0018b0d1f85000e96b850b0005009e335861f0d360e041be835519760a842b98b3d015a3c6200cc0170cd6187c34d838106fa32ec26c8001003206a44c240198cd6187c34d835519760a840008f1907da13fc2588499120e37d200bc019002e009c0308001175a46ec033c1f709b5018600b80190bbd009e00b80190bbe005c013872f0619009e3108017061a434c0de86230c42005c18690d3030a313c1c3838b0032019c013942500c206bc953402783ee422411386dd02fa18340598027007e107a033c6230c42005c18690d3030a313c3368387071600642a9806103ee422411386dd0c1a02cc013803f258e1ffa030c6230c42005c18690d3030a313c00c838707160004985887b1b3e13bc3d59081198d005e00c80310cca005c410835524e63bdc52d8bc70d02048404440178032005c1308246802f01843118bd30cca00c400c87d910462f1c6af8017070e1a043d5862317a6188462781f7044e1b7430680b322920b4408287fe802f2f4c03087d9254e06a43118d5f0cca2f1c4118621189e00c400c91610bc2104c078928d03ee1b7419d860d141e14a41c684ed0d2e005c63a40618062459c010c553010d006604386090caa00040178e39003209ec4b24019834e06bc9ed915906c600bc30486552146134c34d869f17a206d404f80668003000485182d70002006463280ab00420b9c0348c3a804302d416b80010032319403080ab00fa01ec83b90030ce215ac074912f06b61cbc0108df3130e068c04b80910bc6280c27e823b0a3103a600082d700323194173402180c2008205ac0010032319407840ab9d66018400080190c1e01f432a82d717e607d41e580371f2501ee03080010032319403e865505ae0cd41aa91e71932070434d40618002006463282d70ce2040403081d30e5e1e8c3118c2d1d4e07747fc907907ae0af4169891080c3018400c800122b23194144835500fa0b5c1038f3e80c30004030810103e50186000856d0155006603e80010caa0b5c0418061003201ec304856d22a21fac1498e5d04724ab203dc08705ae018403d8093014603bc8a2407b80c200643ec8001010e020c03e865505ae01ec6b38bf3228a0cf462240ab80fa195416b808a80f7000404380610032020c03e865505ae1a6c055856b01150066000808705ae44bc1ad872f003201ec055c9871ffe451203dc06105ae01f4000865501062fcc11c807a81173fe45f982232159018603e80010106018404581170dca19c41aa91e70caa09e416b849b1cce0ad2045c00100fa0d5434d91e70caa0cd416b808a80c301f41aa869b23ce000432a833505ae0184045c1c108fe326203ec0ab00fa022a055c0ab000201f404180870cd6195416b833d1f3e1a3c030803b169a43cc81682bb0f3e1a547ff40ab810e01f40d6808b85ae451203ec00118ca0b5c33682e680f73acc956406d8d3a123c34d40018002021a003c33d01562192000c00700020cf416b8671110a06b4036807d00f61e7c29b8d83226a406c1c8407b8ce20004003806d00fa07640d6888505ae15440d9813100f64e2444f407b800e0004442806d03b21544338807d05ae06b40d990f500ea01ec19e863d049a00b203ec35f203d01b6000888505ae032402f806d06ba0d546a1904d0f3e01c496a406d8ce20004003901e80bf0d7c793807c800f000419e82d70cda44bc1ad90d30e5e021c44281ad1ffe001c834816f1b06032419e8f27046e31240388f032669000600081c500be01b40438d65029901b60e280010e5e188c89782d70e9a127c0ed81f680030004045800100da008616b836c800301b4010805f05ae19c45a68137038a19b4897835b21a61cbc6f98987008a177c0a6829701221d34064910b0efe0cec000876702dd025616b88f280db0b5c0bd934500da14e4043406d8cd61a6c036833b016a025487740b5a13e422435787cc812b19ac34d8625268a0b5c0bf853e80db0b5c02280e880d70e348418e8c80430b5c19a835500d600843358b3d14f21a6c30f8c9903160a12010c06b06aa0cd402f82d700da32640648095016a04d499e8021046a006c881409580d601b464c8355066a32f2036c06b0b5a0d5493982d701920a243a2406b86aa0b5c035866b031a3cfc34d806d037e185c0b69381273d01ae19a83551396011419a835513960b5c03586490cae19b49f3816d0ce608843d1878316c629045b2406ba5464fca02fc2d700be1cbc0ce405f80be214c04a806b0e9a) (q (ReplayFast.packedGroup 6 0x282419c87e3126e037c28f80408033288c028807b0d1a12ec30790a10c12006433887e300c600bc57f811280c72c6408b8cc31555014625d860f0d1a42844dd93130a4200bc4e04019803201443068b1080a3006403580510976182453589c51a6e0afc8e58b1d0e261c7c482807b160e054c07d866327fe0b82028c019010628ea00cc0190626179c035807b0976428c307805100c627f4043802f028201042118a2880c701ec25d80631986266c04a8141138502562b4876d08462704017804080c712ec03d86170c321e1c4e18cc3145100662f3806b0d1a01ec32984bb2142183c001809500c62dd41aa91351d26261c5d9801880c7294c50489a7154e254403184f6812b183c34690a10bce025408b8aaa812b183c03d86650bce00bc770814100824fcc28e8aa680d701ac30884ba80d71a3403d83050cd20d6c03540838c1212ea03dc001162501a63408bdc80cb0dc4022806503ce01a4a078653209230ca034cbff02e9019627a8045005e194c1b882ab1222019425b817480cb12ec84283cd031231ba02bc0f11b3603b46854045810e00bc0008b67146e223402b89d5008a12ec27a91f500622d8c0328d3714f623cc834802f164a047c809921d0c2e4e4a022c05713aa0a940fb8ca500022d9c5a480450566039c6cb84e71225011604a805703ee32940008b67111a00c44b08a7b008a30fa02bc08700022d9c017865311e64214592404585b600045b3804b0d022d244d987f51225002619c805900de01d40998129024a1ada000c0870002012c017806900ae0cfc413800920d201ec022809b013e1a243218083026202941a1836b014e14dc05640a5867e209c03d906925b6012c34d806d1be6499414b89871fb6041a04fc05700d20cfc4138009013601ec022906925b600040258825013e02940368537068602b6643819321f600ca04fc05700d20cfc413802f001241a40418131000219c4053939306d60a6c3c5409ba0d200bc9e59357010634d2004c06900ae002410780010de64b6c338830f0955020e00086710d7d01ee2ba9069005e04c41b1405780f6020c02b800101ee012c33a87ad0a0e02cc39e879b1339020e02b865b0cba29d203dc057001201a404180570002012c07b809b0cb601ec3af89d480f7015c01780cd0cea01ec3d1409b939e28c46d28b4881071954304910880af012c02b83650d36185c0e987a90d66000431782ab0065015e05681d3005e000405980b513a200040e9809f015a020c05980b50582276402b809b13ad015e0e987a30f06015c28290ca816b1e8c753929c8167012c4d485070065020e056809f03a61e8c75380690ce202cc04181dd03de3b7c4d440b3a2b20d8c04884ad00e21b1c8b184fc8163350c72c855f09123efc23340ad83a6000402586a90065027e000811480f74af45929361055101a6025807b000201a404f80ad202a0d041b2869b0c2e074c3d486b3005e00cc058851f248a2742058d245125d02b601788f300d201ec0e987a3005e24449b08fd080f702c401788f3013e002480a800100d20d0403d8547063a271a03dc00903e64894004800100d200bc0ee807b01ed027e017914480d300bc034914480fb051c2239317118101a603e860d00d241a401780010ce2012c8548363012212b4039846b23de0e9404f865501c215b4616821107f60c4494d409f80fa42a40348363000200bc0e987ad0e7a19c404f8343138e02b42568561029a13f2056c02f00d2000403e90a906c612b4039804b03a61eb439e860d08d641a404891ef074a027c1a1869b0d3a17f42fc89c70126318c13980eb0d1600fc00a8d3b24f1027e338809f032602b41bb928a815b43ec47e409f895a23f41ba829f114501f60228001005e01a4338807d01c24514407802f04d2068a03ec02f228a01f403486130156027c0a6407d80fa01a430980ab013e41a40008671009602cc05a8093015902d6309802f0c52029c9c88698816719c403e8001012202b627e8c8080fb01a430980ab013e01f4017804b200641a433886a1095212942568d431bd217741b58bc3251e45a2055c4e10952322204fd3572796184c834802f0d7a350c0398fed23dd01f6000867102cd01a603480b1005e23ca034c02f129a000400486f303e607740178ed1122101865e288590e12100c34f400980020022025c6650cda19ac030804b16d628f45408d3713b5012e043804b005e19b431e80010012182403e806922124512034c04b00fa020c0ee866d0002002403080f70cae19d43d187a90e163a9c359806880fb0184000804b0cda03dc004866b0cae18f433a87a30f521c2c75386b300fa3cbc10e806980d23b7c162407d810e012c00086650cae018433680f7001200bc03d81dd034619d43d6873d0f521acc7e88f011c3e064c248818680f719d43d187a90e161acc0348ed1129901a6086898c80c3021c025802f0cda19ac33292db00c2000400480f703e60c248a2901504d2097c2f1936880c3021c02592db005e19944b9404b810e00bc332866d0cd6012c5b5919b147a2a044028b668097021c017804b164a19b4000865700c219dc3d1804b0012021c017866b0c7a02c4034820f097601ec9b092bc80f705c44eb40618cda0004004863d00c202c410780690e6a369427240698096021c3368001001202c431e820f005e) (ReplayFast.packedGroup 6 0xe41e6922b0c2207449678181027b1a0494640798032199400b89fb00f24f2c09e816e80f3006400b89fb0cca044c03c81a725ca04c20d3c6810b7a4a3203cc66500f216e497b87aa80f301e498786288313000c7ba418589ea154405d8a4b0965042e27a866525b601bc9788185079a01fc2a8855709664bcc9ab8c8680ff13d400c866503aa01e49ab86bd21de029c7498b3d06ce0c1c0b791ac80f300642f08a4d2351011621980311c923f1429c85370216024402286bd060d01162198fc50a6e14e4085809100f219945e187fb03120614091807525b6453c72480310bc20114206816700fe0c1a022c07925b610cc7e285390cca06248a785e1030a3924018856102e2059c1838efd057a0bac542804311be01148a98914831301e419f84330cca3f1429c8537021602445e18e490062062459f8306831301e403a92db086619947e285390a6e042c0488bc30ff6069c33291f50d7a06220d3c079086600bc3328fc50a7214dc085809117861fec0c292db229e002c2f082b110ee3bf40b382250b5e0a6c5428ab70086068e28e890a827b0cdc951410b989e029c05d856081af04f454280d716be0ff41cf407988663f1429b8539006200bc33281a3156a11741f480bb014e069c1fc84b300f203c408586bd10e1042e1fc8e4900622d040d7810b04fe0bc463f8c21053a06a41b991a3150906be1fc8031168201fc43841a987f2318429d8bda80ff01fc14741a79f8a14e429b8031034602ec053802f07d219948a78e490ce2150400c85db060e0dec20683632726059c14d81028347252c2b04021844a41a401893b5005e453c010801906f6176c2a080a50b92068c7a38f1a834709b48408019081619c40814021844a41a4017866503460d94478833702963a4c7128020834708941fc866520d2156429b826d178602447b9914f1c92068c9bd8015034e187c2dd869703ae0c0a0d3ce9305de3f0a0d1c3f90ab214dc1368f732102043a07ac161160a4cd201ec0f5007a350c2b041a1a2ce14dc74981910c120b9462d8c2f063a3dba0cec6650c1220d401782330472235a0aec02f0015007600e815c832f00741164027803a009a045c01d0115008600e8020831b007498340b1803a02c20c5c01d2211011e00e8046831300747f5408d803a02320c3c01d164d061600e820e807b007401e417f803a08ba0bec01d0a9505ee00e82f482f300746d54175803a1c120b9c01d17e505c600e8bde82df0074586416d803a41720b3c01d1049054e00e821081f3007407c414d803a249209bc01d21f904ce00e8e56826300749b9412f803a38e200ac01d002904a600e884e824b00747a9411f803a3ea208ec01d1915045e00e8f2e822b00749d14113803a4d3a086c01d2695040600e85c081f7007441c40f7803a2152077c01d1af103ae00e8fbe81d300747c740e7803a3f0206ac01d01a9038600e8f2881bf007480740cd803a3d3a064c01d1cc9031600e83ae816f007483540b5803a09aa059c01d0d1d02b600e8650814b47d40a6409f803a38e40d6818e813b0074842400b810e002c0008b58812b125400c4041803a4e5a014c48d1eed007601480a5015a010400e86550d16194c344809d03ee09cc04f8b9f17222e5c5c98ba50bca0fe42d28653061a0b6c26b86f90e9e18ac5d385b9016500a600e8b950082025478781cb1fd200fc014865503ee08f40528653173e2e245cc862b1faa112c5d28ba7072e16e45cd40b397360e741388456813b027c04e8b8e815b19543298399013e01045d28b9f0b7618ac5d3409f803a2e52041c00110f501060418041082a2e92020c09f171e00745ca809d0106027c5c780ad003a195434586530d1202cc2548b97009e0bbc1378041061102ce04f8b8f215e2e82056c09f171e029400e863d172a2e9410c8b910b761a6a052cba50caa194c2ef409f8106027c2068ba4813f020c32a8b9b174a105436e8ba1013e2e3485b84cb1e362e8a04fc4cf216d020e8718ba480f7089c7304041819221ea00ec041001a017400e80590ef2420a020c63d00f601045e380bd1e41010603d92cd0ca60e2c020407b80f6020c04acb8f0002194c04a809b83ce28f204ac6550ca62d9a041c68b0e2a4b1203dc0f10ca62e2c035c0012765014e0008918808306b41408baa803301045878053003201ec17f84ba80a701040298b0f00f61a1425d405380f60c14043890514460104035887515ae12ec0178053162a2ab4534895d25b6270c1598cc3163a14741b18b01095a01c40d580c280d712ec03d808700c7175401783b080a719941b2811d048a092466f405197a61332020c5a5003201ec02084bb21463dbc19e89bd00a634dc11f80508083010416b84bb25b63f9a020c9bd0082288a029c9370812147c0178a328083010425d807b0ca60064347806300d62a7c800833912ae148c28f8053161101ae00c8cc3253a2b6438c856d0e1e1acc8d290b52439018e03d866900c6047c0f184bb243a508c30b869b06864aa45d7902f155d018e03d8365023e05e2020c01900f6194c020899b13fa297425d81e30d1e014419c8a5319864a7453587190e1e04ba028c941005e379a020c01900f6194c33284bb0d1e0e840208d37100626bc19088b3138a0c5c3f180df1259010603d865300321a3c25d8665103a284c19088b31476)))) (q (q (ReplayFast.packedGroup 6 0x3f455b81a2808b006425384af20d2150479e8e53020500fe9ab85b90292044a01dc18104124372015ce4900620c1c8a783f901ae09fc17782eb024617849879264805300bc33280c703da414c09a401da29e00340fb8597003a0114020401da29e003401881f7056609ec00c85971d661a8c7de88b51ff2424401786651f8a14e47278107003a394408e401d979e233a006c00d016a0034015801d0dba00ec8b38e93032200bc0148e4f020e1b741148048803b00a401d91670a6e3a4c015914f001a00bc33286110b2e428406f825505ca00fc25692d308d24e3400e403f807600a48b392db005e184406f827b005614dc7498e49006212cc61782f101e210a4268403b805200340158e49229e00c40178665090600fc023869700761a8c13d861125b616342cb90a11152006408f80df04aa400c0288f8922b22f442568187032e39b40264051823e006445484831c9200c43328629012212cc234801d01c2033c026c2ed179e2edc0d482ab117d00ee02386970a7200fc015800d005e089c36e81070076012609a818880770cfc87a80b30076096432f4047807e00ac2ae403f805600a4241800d17a6155405f92f31f8a42243518afc805300fc015800d229e011411380490052459a022c6a304f627ea01fc02b0082003401f802b229e165c0fd802f0cca05ca020cc85082e0062015c00d005e19940b9823d0a8201142a885570d3a459c97980b5090608a407880410c22428485180df04aa400c023906900c6285c57e8f890ada12b40c3802105d22edc89f81771782308c0158bdc808f03c49fd904b028a0c1c89f8c43028e22f2020c00d008a155c05a8229005e13d42a8866522ce120c0b98041009a1a0402384b301821fa40324047808a00342ab80b50452184c055804680830f34582816d0082184c05586a105a10136022823d183203c433285510d3a458476c855709ea006462b835100c1011e350804c808b13d402289fb26ae3dcc0a8800d09ea01144fd935700f50116006802f0cca05cc27a8019008a154c05a869d00a227e419b833f04be433c80180f1002e011c2cb806317da03fc1558bcd192e35c40a185a280a3003405a802f0cca05cc27a801921420142022c00d008a0cfc05a92c4808b003405a800d005e19940b984f50032011400b8047028201b60aa8144808b0034017866502e613d400c804500a3005c023c3cd007e2c143098cd0808b03c4006802f0cca05cc27a801909ba08f40c080170b2e16448b08c2b17da4d240108c570a764e3c6ad86d719c1008633293fb20d20052006c23d005e1994010800d011e024c05e80c10172011c27a8051013a184c1f7846b008a02cc07890f71c4e01b46da856d002a013a036c0f109ea1784582810700e5014602384f50042003405c80c1017a024c047805113f63dcc72d8e611f2a07440118f71195e13d400c802f026a01b4340807c80db2fb4030c0ed1919014602384f50032008400680b9018202f4157808f002e0f349158e752502074496d924d020e013c5f693490d5a353430c8eee809f1a045ee93170a7631c2023c021001a030405e8560801b0084207800d00620ae2006c021001a199404c80a30a6e01b412580470abe27e419f8cd4801b13d400c840f009e003400f8e6100a20f3c259801680a3049415c404f881e1994053816b1e0d013607893fb047a01e4340913f06a1011e97991670cca1a7405984f5008e029c711932925d1011e8b386650d3a028c7d1832a808b094c12780b2804300bc3328433008a09b4010803d1aba37a48b392f3003201343f28483091a011c2af912523ce01441e68016809b10cc022866504da008401e8de90d3a3574085889f18d64ba41b481a7096500f629c8212804300842578085008a10cc0268fc5229e39240188093011e0244136802f060e013c0a58d35004212bc026914f008a09b42198091011e024c7248fc5010a00c4183804f0bc222a40a59081017e00bc332900300c23a4c4d183e3261e005401e8bcf176e2adc4624061805e178434b819500c2011a027c665019a05340918697009e099404641238cca3a4c2d985bb002a4152066c02f05920ba496189c7222900860268e490062024c0488433008a09b401786650d8e0c1c01080cd0c22183409191f50032321408982c7008d048e8a78665029617840eb8170819b013421980910d8e01140108e4900620c1c042826d0cca03348408123082e05c496382ed1ee206c41a3412380321c8c6424085809a0114a0a8613095a0084235404d808a00bc0d7804504da00bc0058665010a154c0d5869d22ce0134091819f18f2305c2848c72833f1a040d940858126023c022826d005e199406185510d3a090c12080850d0206d2042c0f122ce002c3329161028e021450b85b3033e005498b40859a720214926928c824717f409141b584da45840d9c04f0f5501960328032835f12b445191250d81067e28e88c0831303c45db8bcf1185042e0538c5b11c503368fa801926ae453c0178665190a16e414185b50b7a3a4c1328323015901e6078807398ae0d42022c0450866199408580790082184c0398125034e0754066855f0a6e029c0c4926b033e4e4a0c4c68103121af49c68244834f1994350830724d606265c3928c80f310cc022810b09ea00bc332818503aa06242af853700f2) (ReplayFast.packedGroup 6 0x13d47be8015006a183c03f4035802a003c00384f50032009e23180219cb6005a00ac665001e000c0028091007a001c27a8f7d0aa614dc29c800d005e027c0c780b30466005401c815f221a056499d802107a6467407d938d0d7a4e4c30b829b05f21a046a64021800a0244007800709ea3df400185370cca14e400687bb081e00bc013938d12561af49c98245051e185c3408021020e03740e7817e804f19949fd9305004e00d4183808b251900d60718db0802b003c0018553031e08cc04f80050122001c27a8f7d005e19942338863074a188c1b1803f034203d2002c00f000e13d47be80030aa614dc29c802f0cca029c00a8071006a063c119846710c60e9401f816101ea4114002856d015900fe9bb92810ada035201ac07108ca27bc1e08f710c161bda00ac015006a003c340800d007707dc0788c3302122f7201ac015001a00ae0fb80f117da042461f401b81e2331200ac60f002a006c8b083cb001a00bc332817d02a600740b981f4803b1ab43d58df306fe0aca00dc00f00061eec078855309ea17542c58021009d0056307800f0006001c27a80191cf23e2c00b4003801e0054332869d000e13d4006801b00064e1c9a883cd0abe3eec00e926b060e4ee40348c3302123174094874a803b001c00d800f09ea000c1e6855f1efa199434e84d907021f9a001c6650d3a001c00e89f9202a000c2af401d805e199400a801d004e006c006926b060e0acc095401d801e13d40a081448037003c8b3800709ea006400d8681182a46b200dc00f002a459c332800709ea006493591e7002e12340b74015a2ce199434e8007001e13d400c8015002e199434e801b05de003c340801d25e6001c00681cf0abe39143d5401b803a4bcc8b3802f0cca4584021802b0b16006a015c01d0c9a003c27a937d160a006a00ec00f09ea199434e916706b64bcc006802f003600748b081830566010c946401d8d020ba405680f9044639d4a0d8b048037003c27a80070032199434e9167002e00563328c1523b6458417480c4800f003c006802f0cca154434e9167003600547b88e51003a001c01580d5015a3bd417482f7251900ae332800f0aa21a7400e8007005e00547b88e51001a459c00d84830c9a00ac01a85b30202022201ac00f09ea00547b8855122ce120c0178e51003a001c01593770cca1a7400680f701e204ec00d8a170bce17c42bd85f901663a3c0af8469096602a40578bc1186631743d38c5480571934821856d142d00760178015001e3dc472880f10aa2459c24192f30cca1a742ab84f5001a0da419c8233212600d46a181c3015a17c450b856b0c29001e0178015001e3dc472884f51ef615448b384830cca1a7400680f7003a1934003810d1c82163c9828f89142d001e07884830aa21a742ab800701a60ecc015868d006900ae059812f02be30bc23484b2800f03c434e802f03da3f3467c83b3000e11a46f2401d81aa02b4079801105a100560158015001e15448b392f30cca1a742ab801d095a00fc02c8f6500760d4200ec02b001e154400a800d0aae00bc00e81852002058409c88d1007744fc3408c568057005400785510cca1a741a185570076237c020801d200223d40c2816102323a6200ec665001e15448b38483002a00742ab8185005605a2020c00f0cca15448b38483002a007434e92f30aae13d4006803f00b21ec4426845f0d4202cc1198307008239e450b847b261d0106032800e80771994007855122ce120c00a801d25e61a742ab803b095a00fc02c86a11eca0c1c89f403f82c2418c02d8d4280771994007855122ce120c00a800d0d3a006c2ab84f5005e0614259816902c2090c19c81ed1ff22ee2015c3391e710076442889f01764b2a00ac665001e154434e8557002a458476c8c57068d0056007855122ce13d400686810029006e24180c1217a340a00ac11f18ba44ec5ee400f844a00ac8a7800f05620e8c2058418801f39248a7802b20d2199401f8e93003a0344083801501b6003c011858b0b6603a400d83d4803b010401d803f1d26453c018802f0cca3e9c00e80438b76054a00ece49007600fc749914f17c230142aa802b003a00bc3388541021e00642ed8046807700fc7498e49229e00ac834801d0cca01040c98be1035600ec1818a85156e0b2c02292810085011601880331d26185c00686d911a500ee74992710b7600ea020c03f1d2639248a7802b003a00c4006802f0cca15846818e410082237c4678c31064e078c351858b11a62adc14d8593210218146f9404181fa2f3c997817a807f453c020802b082215840068e49229e00ac020803105663b64177801d156e10442ed83f9007e459c29b836b20d200bc3388541189e01143638047814a1724081404580ba2ee44054041807e459c72482ef1db20d0c00e8031001a0064159802f021e2adc2488e4f006603f48e288d2807f00340188e4905de3b641a1801d0c2e1a5c2ac84911a062adc01985ef0c6100ae7248031060e453c332802b008200fc52640418056003401882b31c920c1c834801d229e00bc00586650bb60dec08292c705960b2417580db05d20b1c822801301e608e45428043064e233c608851f04b500ae0068031056639241839069003a453c017800b0cca19c4020802b0032176c1bd84a9095e129c01d8045012e4e4c3118ab502ce)) (q (ReplayFast.packedGroup 6 0xf405381c90c460b92005c0190061001608b801a8003002426e81b71b1642ac0178193095206b404e803300423c0439b8ea70016000400281eb1dbe007a005c60f01d6458a004c08700220572003c6990d3a185c1a18630800b021c00283390016004c00382a300820022005c12f0015004e002860b0035003e759801480170a8c002c33901660454007833923a2002c33682c7009e0d940098001000a159c3f8869b0f06185c3c7851d248e009a007c115010e003c00e869506d20d9c1aa8013000a179c19c815d0a6e00dc0148827014e01bc6578165064a04dc0158551061e111c01a402b8a6e029c03786951d3a328c0ba85e5083500a629b815d034a147401f401d8026021c0c5815d001e0da41b38355000200142f38339104e012c34c8617003a0c3c01481ab034a0154877848d008e00d40a787850eaa3d9c19c844700ea0adc12e81988053003c1aa830f010e0ce4413836906ce004c2af8b0b008a0f34637400f822a016c0158221002600040028567001e185c2f687850092002c28e802d097a00a2024c013000200142b3802b0442185c2f687851d0e003c19c832d057a02cc12e8f5880570ce4197800b00260004002800f0316184c28e92770059001600980170e9200142ba85df2112048406c401d89120162009c3392141004628e8034801300240928047000200442d585df00120004023808303ee007481982a500921ddc4848701070a3cc410d8133130e1cbc02640098012177c02e80110002011c04190330bbe1dc43c781f72306007493380130055017630b872f061a012202dc04b0d35004e0098083187d0026004802e8063012c29b8d7d211a029a008c011000601aa008c0e5006200240d6833d2596157c05d9073025e016c22f80811972004402e8013060a1a04502838280bb06b401880e5067a058c42e94330dc6315c029402b812a00aa018c00301ca06b496580310172046a018c0e5035a0cf40b1805d00621b8c029819b227d00de243805880630cf40d692cb00b6004c01881ad110a304c00492cb06fe0c14340867f025e00dc3d593a901de0a64098864b02ea398a01bc1f7006e183c040405d835a0cf40048391056a04bc0258ee0806306b419e81630062014c3718bce80b70e5405980b904ce07a202cc5030879002e096800a80af002402f40558aae2ad2028c0a104ad013e7b08294801f0cdc007802b0a3a0b5c00540418c3e19ac39c402f810e00bc020400180022d9a026c00100a901260008066808f00045b540458002372a021c001134901060008972807f0004440403b8002224a01cc001169d00d60008b2a805b0004539402b800228ba014c001166d009e0008ae0804b000451e402380022a02010c00113b5007e0008ac4803b00044cc401b800201dc8eb8b66803300bc05990f300e2185200bc00116d9005630783c30a01003e30980b2801b0cf40994009a14600247ff8015001e004c0ad809d110a006401680170902003200cc1ad067a05e200bc015002e14c4007801301950036257800c802f06b40048f691ffe22140888009001e004c80c4015801e00240098fff02b622143cf84af094e0036088830c8013003c15782ad035a0cf4064826702ca00549f682630026027400c801700124cd4a19800d187d00660068c32802f003c009830c802b221409387fd161614343cf401389ea00c2007c003013a0cf40d68179005a0f342f28dcb191900360ee802d01362d9a004c6e901bd001e30a80b2800b002490a4003801e13d400c8007002a005c002800f000613d40068f87004a004c1d6801b22c219940fa87ab14e203bc749401b801e000c27a8f87002600947c58005001a1a042ea85bd03f24a32002c0150006001c00784f50032005c002801f1f0d001620780030a7214dc05380b9002a003c2a9800709ea006400680171f163e1c012802300263dc40148161000a00ac0fa8156800b003c00184f5002a001c00c80171f0e3dc47c58005001a1a042ea8bdd03ee042402b4015801a001400a907d0122006a00ac015000a003c27a92ef1cea000c2a9802902c1006e007800509ea0f349158015033a364c00192ef0aa614dc29c8007001a00bc33280a700360acc061803901ce00840fa801c804300bc036401d8cca37cc0c081c3249e1a3409e81cc8037003c00284f5079a48ac00a819d1b264bbc33292cb028225849f9803903190056007800309ea001473a8f1b25de0f343dd8553000e00340178015012200740108eb300350086861925c803b024486183cd25de3e5c06182b3003719940a08153009e00748b04015801e13d40028d93000614dc29c80a7001e000c2a9800509ea003473a802f0a7204d43dd8665007a3c6c9158537012e103c00a868d00362cf41ae936f0726060411f868101f63e5c3d5401b8d1a0f34977834106c24c14027801a802b0014007800309ea39d478d83cd0aa600bc05985930035001600780030aa614dc00384f5001a00bc7be80050122103c00a80210406009c233868d0c1e11245828f1b006a4bb49b5801a806b0dac183803a804f008400a80050122003c00384f51efa000c006802f0cca408c05b86e517a20d741a04021802a0014007800709ea000c2a98537003200bc01380910032199434692a3200600840788019183a004c7308016802b0014048800f000e) (q (ReplayFast.packedGroup 2 0xcf4143805700150006004802f013a00041518009013a008401982a7000a00ec025860f001e1a640288007016212440ea400f80120274002803b00a6012c29c800f09fa404c048853900420a9c00f803b009600f409f801700860cc46db802305224e4a007c5390a6e183c04e815d09520f149d58ead001e) (ReplayFast.packedGroup 0 0x400180868003009401c8087001200bc04e803b000a0004632800d035a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32889 : (runProg 6 (evenMask 217) (s32889,get4 s32889 0) p32889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h42 h46 h52 h56 h64 h68 h76 h84 h90 h106 h107 h120 h127 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32889 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4204,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R Z5318 u90 90) u107 107),Z917,Z917⟩,⟨Z1829,(R (R Z6756 u4 4) u68 68),Z1829,Z1829⟩,⟨(R Z2767 u125 125),(R (R Z7768 u28 28) u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z296,Z4548,Z296,Z296⟩,⟨(R u7 Z1141 7),(R (R Z5471 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R (R Z6849 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3117⟩,⟨⟨Z515,(R Z4833 u76 76),Z515,Z515⟩,⟨Z1392,Z5658,Z1392,Z1392⟩,⟨(R (R Z2294 u76 76) u106 106),Z7075,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3515⟩,⟨⟨(R u71 Z736 71),Z5034,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,Z5826,Z1638,Z1638⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7490,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4273 u42 42) u90 90) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5352 u90 90),Z1023,Z1023⟩,⟨Z1871,(R (R Z6782 u4 4) u68 68),Z1871,Z1871⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z330 71),(R Z4615 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1187 20),(R (R Z5511 u42 42) u106 106),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2052,(R (R Z6874 u4 4) u68 68),Z2052,Z2052⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z625,(R Z4877 u76 76),Z625,Z625⟩,⟨Z1478,(R (R Z5709 u42 42) u106 106),Z1478,Z1478⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7134 u28 28),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3574⟩,⟨⟨Z783,Z5214,Z783,Z783⟩,⟨(R u1 Z1675 1),(R (R Z6014 u4 4) u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2611,(R Z7562 u52 52),Z2611,Z2611⟩,Z3858⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4334 u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1079,(R (R Z5383 u90 90) u107 107),Z1079,Z1079⟩,⟨Z1924,(R (R Z6807 u4 4) u68 68),Z1924,Z1924⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z370 71),(R Z4740 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R (R Z5546 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),Z6939,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3378⟩,⟨⟨(R u46 Z656 46),Z4954,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1547 u90 90),Z5745,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2454,Z7220,Z2454,Z2454⟩,Z3632⟩,⟨⟨(R u1 Z817 1),Z5251,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,(R (R (R Z6721 u4 4) u28 28) u68 68),Z1741,Z1741⟩,⟨Z2652,(R Z7683 u52 52),Z2652,Z2652⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4434 u107 107),Z247,Z247⟩,⟨Z1114,Z5435,Z1114,Z1114⟩,⟨Z1969,(R (R Z6832 u4 4) u68 68),Z1969,Z1969⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,Z5606,Z1361,Z1361⟩,⟨Z2248,(R Z7020 u52 52),Z2248,Z2248⟩,Z3433⟩,⟨⟨(R Z700 u110 110),Z5004,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1590,(R (R Z5772 u42 42) u106 106),Z1590,Z1590⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7281 u52 52),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3725⟩,⟨⟨Z873,(R Z5280 u107 107),Z873,Z873⟩,⟨Z1779,(R (R Z6740 u4 4) u68 68),Z1779,Z1779⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7739 u28 28) u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4216 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,(R Z5328 u90 90),Z954,Z954⟩,⟨Z1846,(R (R Z6760 u4 4) u68 68),Z1846,Z1846⟩,⟨(R u126 Z2803 126),(R Z7815 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4562 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5476 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R (R Z6858 u4 4) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4849 u42 42) u76 76) u106 106),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5664 u42 42) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2310,Z7084,Z2310,Z2310⟩,Z3524⟩,⟨⟨(R u71 Z745 71),(R Z5195 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1646,(R (R Z5954 u4 4) u68 68),Z1646,Z1646⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7502 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3809⟩⟩,⟨⟨⟨Z35,(R (R Z4278 u90 90) u107 107),Z35,Z35⟩,⟨Z1053,(R Z5358 u90 90),Z1053,Z1053⟩,⟨Z1899,(R (R Z6789 u4 4) u68 68),Z1899,Z1899⟩,(R Z2874 u120 120)⟩,⟨⟨Z334,Z4642,Z334,Z334⟩,⟨(R u20 Z1199 20),(R (R Z5522 u42 42) u106 106),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2067,(R (R Z6880 u4 4) u68 68),Z2067,Z2067⟩,Z3323⟩,⟨⟨Z631,(R Z4921 u90 90),Z631,Z631⟩,⟨Z1490,(R (R Z5713 u42 42) u106 106),Z1490,Z1490⟩,⟨Z2402,(R Z7156 u52 52),Z2402,Z2402⟩,Z3593⟩,⟨⟨Z798,(R (R Z5225 u42 42) u106 106),Z798,Z798⟩,⟨(R u65 Z1695 65),(R Z6130 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R (R Z7595 u28 28) u52 52),Z2632,Z2632⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4350,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5392 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1931,(R (R Z6812 u4 4) u68 68),Z1931,Z1931⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z396 1),(R Z4746 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),Z5561,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6972 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3385⟩,⟨⟨(R u46 Z665 46),Z4958,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1559,(R (R (R Z5755 u42 42) u106 106) u107 107),Z1559,Z1559⟩,⟨(R u46 Z2465 46),(R Z7248 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3644⟩,⟨⟨(R u65 Z840 65),Z5260,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,(R (R Z6726 u4 4) u68 68),Z1754,Z1754⟩,⟨Z2660,(R Z7692 u28 28),Z2660,Z2660⟩,(R Z3989 u76 76)⟩⟩,⟨⟨⟨Z270,Z4462,Z270,Z270⟩,⟨Z1119,Z5447,Z1119,Z1119⟩,⟨(R Z1975 u110 110),(R (R (R Z6837 u4 4) u52 52) u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z3048 121)⟩,⟨⟨Z452,(R Z4800 u76 76),Z452,Z452⟩,⟨Z1368,(R (R Z5611 u42 42) u106 106),Z1368,Z1368⟩,⟨Z2252,Z7039,Z2252,Z2252⟩,Z3446⟩,⟨⟨(R Z704 u110 110),(R (R Z5013 u42 42) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u127 Z1595 127),(R (R Z5779 u42 42) u106 106),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2518 57),Z7303,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3757⟩,⟨⟨Z881,Z5287,Z881,Z881⟩,⟨Z1791,(R (R Z6744 u4 4) u68 68),Z1791,Z1791⟩,⟨Z2735,(R (R Z7746 u28 28) u52 52),Z2735,Z2735⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4230,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z5335 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1856,(R (R Z6765 u4 4) u68 68),Z1856,Z1856⟩,⟨(R u126 Z2816 126),(R Z7840 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4582 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z5482,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R (R Z6864 u4 4) u68 68),Z2030,Z2030⟩,(R u127 Z3254 127)⟩,⟨⟨Z550,(R (R (R Z4861 u42 42) u76 76) u106 106),Z550,Z550⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5668 u42 42) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2339,Z7091,Z2339,Z2339⟩,Z3534⟩,⟨⟨(R u71 Z751 71),(R Z5200 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1656 u128 128),(R (R Z5978 u4 4) u68 68),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2596,Z7513,Z2596,Z2596⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4290 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1067,(R (R (R (R Z5373 u42 42) u90 90) u106 106) u107 107),Z1067,Z1067⟩,⟨Z1905,(R (R Z6795 u4 4) u68 68),Z1905,Z1905⟩,(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4666,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R (R Z5532 u42 42) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2077 u120 120),Z6894,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3333⟩,⟨⟨Z644,Z4931,Z644,Z644⟩,⟨(R Z1498 u125 125),(R Z5719 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,(R Z7178 u28 28),Z2429,Z2429⟩,Z3611⟩,⟨⟨(R Z805 u76 76),(R (R Z5237 u42 42) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z6713 u4 4) u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2637 u52 52),(R Z7628 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4384 u42 42) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5406 u90 90),Z1105,Z1105⟩,⟨Z1953,(R (R (R Z6816 u4 4) u52 52) u68 68),Z1953,Z1953⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4774 u42 42) u76 76) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u90 90),Z5587,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2202,Z6988,Z2202,Z2202⟩,Z3413⟩,⟨⟨Z680,Z4967,Z680,Z680⟩,⟨Z1581,(R (R Z5761 u42 42) u106 106),Z1581,Z1581⟩,⟨Z2485,(R Z7253 u28 28),Z2485,Z2485⟩,Z3653⟩,⟨⟨(R u65 Z849 65),(R (R Z5269 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R (R Z6732 u4 4) u68 68),Z1761,Z1761⟩,⟨Z2664,Z7714,Z2664,Z2664⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨Z288,Z4486,Z288,Z288⟩,⟨Z1125,Z5457,Z1125,Z1125⟩,⟨(R u7 Z1984 7),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3071⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4806 u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1373,(R Z5617 u107 107),Z1373,Z1373⟩,⟨Z2262,(R Z7043 u28 28),Z2262,Z2262⟩,Z3471⟩,⟨⟨(R u7 Z714 7),(R (R Z5017 u42 42) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5790 u107 107),Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z7351 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3776⟩,⟨⟨Z897,Z5293,Z897,Z897⟩,⟨Z1814,(R (R Z6748 u4 4) u68 68),Z1814,Z1814⟩,⟨Z2746,(R (R Z7752 u28 28) u52 52),Z2746,Z2746⟩,(R (R Z4084 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4258 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z971 20),(R Z5345 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1867 u68 68),(R (R Z6772 u4 4) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u56 Z2826 56)⟩,⟨⟨(R u71 Z326 71),(R Z4594 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z5495,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2044 56),(R (R Z6868 u4 4) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z599,(R (R (R Z4866 u42 42) u76 76) u106 106),Z599,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),Z5689,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7118 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3568⟩,⟨⟨Z774,(R Z5206 u90 90),Z774,Z774⟩,⟨(R u1 Z1668 1),(R (R Z5998 u4 4) u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2605,(R Z7520 u52 52),Z2605,Z2605⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1074,(R (R (R Z5377 u42 42) u90 90) u106 106),Z1074,Z1074⟩,⟨Z1919,(R (R Z6800 u4 4) u68 68),Z1919,Z1919⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z363 71),(R Z4734 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5542 u42 42) u106 106) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R Z6922 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3372⟩,⟨⟨Z651,(R (R (R Z4942 u42 42) u90 90) u106 106),Z651,Z651⟩,⟨(R u126 Z1536 126),Z5725,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2437 127),(R Z7200 u52 52),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3616⟩,⟨⟨(R Z809 u76 76),Z5245,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1724,(R (R Z6717 u4 4) u68 68),Z1724,Z1724⟩,⟨Z2645,Z7640,Z2645,Z2645⟩,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4406,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,Z5423,Z1109,Z1109⟩,⟨Z1960,(R (R Z6825 u4 4) u68 68),Z1960,Z1960⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z424 65),(R Z4782 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5594,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2209,(R Z6995 u28 28),Z2209,Z2209⟩,Z3424⟩,⟨⟨Z686,(R (R Z4981 u42 42) u106 106),Z686,Z686⟩,⟨Z1585,(R (R Z5766 u42 42) u106 106),Z1585,Z1585⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7270 u52 52),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3689⟩,⟨⟨(R u65 Z856 65),(R (R Z5273 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R (R Z6736 u4 4) u68 68),Z1765,Z1765⟩,⟨Z2700,(R Z7721 u52 52),Z2700,Z2700⟩,(R (R (R Z4012 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨Z292,(R (R Z4516 u42 42) u106 106),Z292,Z292⟩,⟨Z1129,(R (R Z5466 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z500,(R Z4824 u76 76),Z500,Z500⟩,⟨Z1388,Z5628,Z1388,Z1388⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z7064,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3506⟩,⟨⟨(R u7 Z722 7),(R Z5024 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5803 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z7446 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3784⟩,⟨⟨(R Z913 u84 84),Z5301,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,(R (R Z6752 u4 4) u68 68),Z1818,Z1818⟩,⟨Z2757,(R (R Z7761 u28 28) u52 52),Z2757,Z2757⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4208,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z922 20),(R Z5321 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R Z6757 u4 4) u68 68),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R Z2769 u125 125),(R Z7792 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z297,(R (R (R Z4554 u42 42) u106 106) u107 107),Z297,Z297⟩,⟨(R u7 Z1143 7),(R Z5473 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R (R Z6852 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3118 u128 128)⟩,⟨⟨Z519,(R Z4836 u76 76),Z519,Z519⟩,⟨Z1393,Z5659,Z1393,Z1393⟩,⟨Z2295,Z7078,Z2295,Z2295⟩,Z3517⟩,⟨⟨(R u71 Z739 71),Z5036,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,Z5830,Z1640,Z1640⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7494,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4274 u42 42) u90 90) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R (R (R Z5353 u42 42) u90 90) u106 106),Z1032,Z1032⟩,⟨Z1879,(R (R (R Z6783 u4 4) u28 28) u68 68),Z1879,Z1879⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z331 71),Z4626,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z1193 20),Z5513,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2057,(R (R (R Z6876 u4 4) u52 52) u68 68),Z2057,Z2057⟩,Z3317⟩,⟨⟨Z626,(R Z4878 u76 76),Z626,Z626⟩,⟨Z1484,(R (R Z5710 u42 42) u106 106),Z1484,Z1484⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z7135 u28 28) u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3579⟩,⟨⟨Z787,Z5216,Z787,Z787⟩,⟨(R u65 Z1689 65),(R (R Z6018 u4 4) u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2612,(R Z7578 u28 28),Z2612,Z2612⟩,Z3859⟩⟩,⟨⟨⟨Z88,Z4338,Z88,Z88⟩,⟨Z1082,(R (R Z5384 u90 90) u107 107),Z1082,Z1082⟩,⟨Z1925,(R (R (R Z6808 u4 4) u28 28) u68 68),Z1925,Z1925⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4741 u42 42) u76 76) u106 106),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u57 Z1245 57),(R (R Z5547 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2105 u42 42),Z6942,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3380⟩,⟨⟨Z657,Z4955,Z657,Z657⟩,⟨Z1553,Z5748,Z1553,Z1553⟩,⟨(R u46 Z2458 46),(R Z7225 u52 52),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3635⟩,⟨⟨(R u1 Z823 1),Z5253,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,(R (R Z6723 u4 4) u68 68),Z1744,Z1744⟩,⟨Z2656,(R Z7687 u52 52),Z2656,Z2656⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨Z267,Z4442,Z267,Z267⟩,⟨Z1115,Z5437,Z1115,Z1115⟩,⟨(R Z1971 u110 110),(R (R Z6833 u4 4) u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z3034 57)⟩,⟨⟨Z436,(R (R Z4792 u76 76) u90 90),Z436,Z436⟩,⟨(R Z1363 u28 28),(R (R (R Z5608 u42 42) u106 106) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2249,(R Z7032 u52 52),Z2249,Z2249⟩,Z3441⟩,⟨⟨(R Z701 u110 110),Z5005,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1591,(R (R Z5774 u42 42) u106 106),Z1591,Z1591⟩,⟨Z2507,(R Z7285 u52 52),Z2507,Z2507⟩,Z3750⟩,⟨⟨(R u20 Z875 20),(R Z5283 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1787,(R (R Z6741 u4 4) u68 68),Z1787,Z1787⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7740 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4220 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R (R (R Z5330 u42 42) u90 90) u106 106),Z958,Z958⟩,⟨Z1847,(R (R Z6761 u4 4) u68 68),Z1847,Z1847⟩,⟨(R u126 Z2806 126),(R Z7821 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4566 u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5477 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R (R Z6859 u4 4) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4850 u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5665 u42 42) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2332,(R Z7085 u28 28),Z2332,Z2332⟩,Z3528⟩,⟨⟨(R u71 Z746 71),(R Z5196 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,(R (R Z5958 u4 4) u68 68),Z1649,Z1649⟩,⟨Z2589,Z7508,Z2589,Z2589⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4280 u90 90) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1056,(R (R (R Z5363 u42 42) u90 90) u106 106),Z1056,Z1056⟩,⟨Z1900,(R (R (R Z6791 u4 4) u52 52) u68 68),Z1900,Z1900⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z336 7),Z4644,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5525,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2069,(R (R (R Z6881 u4 4) u52 52) u68 68),Z2069,Z2069⟩,Z3325⟩,⟨⟨Z632,Z4922,Z632,Z632⟩,⟨(R Z1495 u125 125),(R (R Z5715 u42 42) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2422 u63 63),(R Z7165 u52 52),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3594⟩,⟨⟨Z799,(R Z5226 u107 107),Z799,Z799⟩,⟨(R u65 Z1698 65),(R Z6554 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2633,Z7613,Z2633,Z2633⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4362,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5397 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1937,(R (R Z6813 u4 4) u68 68),Z1937,Z1937⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4768 u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z5564,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z6978,Z2194,Z2194⟩,Z3386⟩,⟨⟨(R u46 Z667 46),Z4959,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1578 u63 63),(R (R (R Z5756 u42 42) u106 106) u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u46 Z2467 46),(R Z7250 u28 28),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3645⟩,⟨⟨(R u65 Z843 65),Z5261,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R (R Z6727 u4 4) u68 68),Z1757,Z1757⟩,⟨Z2661,(R Z7693 u28 28),Z2661,Z2661⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨Z284,(R (R Z4474 u42 42) u106 106),Z284,Z284⟩,⟨Z1121,Z5450,Z1121,Z1121⟩,⟨(R Z1976 u110 110),(R (R Z6838 u4 4) u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4803 u42 42) u76 76) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1369,(R (R Z5612 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2259,Z7040,Z2259,Z2259⟩,Z3447⟩,⟨⟨(R u7 Z707 7),(R (R Z5014 u42 42) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1597 127),(R (R Z5781 u42 42) u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2535 121),Z7309,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3762⟩,⟨⟨Z882,Z5288,Z882,Z882⟩,⟨Z1794,(R (R Z6745 u4 4) u68 68),Z1794,Z1794⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7749 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4234,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z5340 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1858,(R (R Z6766 u4 4) u68 68),Z1858,Z1858⟩,⟨(R u126 Z2818 126),(R Z7846 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4584 u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5483,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2036 56),(R (R Z6865 u4 4) u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u127 Z3255 127)⟩,⟨⟨Z553,(R (R (R Z4862 u42 42) u76 76) u106 106),Z553,Z553⟩,⟨Z1447,(R (R Z5670 u42 42) u106 106),Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u125 125),Z7103,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3563⟩,⟨⟨Z758,(R Z5201 u90 90),Z758,Z758⟩,⟨(R Z1657 u128 128),(R (R Z5982 u4 4) u68 68),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2598,Z7515,Z2598,Z2598⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4298 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,(R (R (R Z5374 u42 42) u90 90) u106 106),Z1070,Z1070⟩,⟨Z1908,(R (R (R Z6796 u4 4) u28 28) u68 68),Z1908,Z1908⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4678,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5534,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),Z6897,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3335⟩,⟨⟨Z646,Z4932,Z646,Z646⟩,⟨(R Z1499 u125 125),(R Z5720 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2430 127),(R Z7192 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3613⟩,⟨⟨(R Z806 u76 76),(R Z5238 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1704 65),(R (R Z6714 u4 4) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,(R Z7633 u28 28),Z2640,Z2640⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4386 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,Z5419,Z1106,Z1106⟩,⟨Z1954,(R (R Z6818 u4 4) u68 68),Z1954,Z1954⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z4775 u76 76) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5588 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2204,(R Z6990 u52 52),Z2204,Z2204⟩,Z3415⟩,⟨⟨Z681,(R (R Z4969 u42 42) u106 106),Z681,Z681⟩,⟨Z1582,(R (R Z5762 u42 42) u106 106),Z1582,Z1582⟩,⟨Z2487,(R Z7254 u28 28),Z2487,Z2487⟩,Z3658⟩,⟨⟨(R u65 Z851 65),(R (R Z5270 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),(R (R Z6733 u4 4) u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,Z7715,Z2665,Z2665⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨Z289,Z4494,Z289,Z289⟩,⟨Z1126,Z5462,Z1126,Z1126⟩,⟨(R u7 Z1986 7),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4807 u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1375,Z5625,Z1375,Z1375⟩,⟨(R Z2263 u42 42),(R Z7051 u52 52),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3472⟩,⟨⟨(R u7 Z716 7),(R (R Z5019 u42 42) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R Z5791 u107 107),Z1614,Z1614⟩,⟨(R u121 Z2544 121),(R Z7359 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3778⟩,⟨⟨Z909,Z5296,Z909,Z909⟩,⟨(R Z1815 u107 107),(R (R Z6749 u4 4) u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2748,(R Z7754 u28 28),Z2748,Z2748⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4262 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5346 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1868 u68 68),(R (R Z6775 u4 4) u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,(R u56 Z2828 56)⟩,⟨⟨(R u71 Z327 71),(R Z4598 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),Z5497,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2047 56),(R (R Z6869 u4 4) u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z609,(R (R Z4868 u76 76) u107 107),Z609,Z609⟩,⟨(R (R Z1472 u30 30) u61 61),Z5691,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7129 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3569⟩,⟨⟨Z777,Z5210,Z777,Z777⟩,⟨(R u1 Z1669 1),(R (R Z6002 u4 4) u68 68),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2607,(R Z7523 u28 28),Z2607,Z2607⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4326,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,(R (R (R Z5378 u42 42) u90 90) u106 106),Z1075,Z1075⟩,⟨Z1920,(R (R Z6801 u4 4) u68 68),Z1920,Z1920⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z364 71),(R (R Z4735 u76 76) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5543 u42 42) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2083,Z6925,Z2083,Z2083⟩,Z3373⟩,⟨⟨Z652,(R (R Z4943 u90 90) u107 107),Z652,Z652⟩,⟨(R u126 Z1541 126),Z5726,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2441 127),Z7202,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3617⟩,⟨⟨(R Z810 u76 76),Z5247,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1734 u42 42),(R (R Z6718 u4 4) u68 68),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2646,(R Z7641 u52 52),Z2646,Z2646⟩,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4422,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1110,Z5425,Z1110,Z1110⟩,⟨Z1962,(R (R (R Z6827 u4 4) u52 52) u68 68),Z1962,Z1962⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4784 u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R (R Z5598 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2212,(R Z6996 u28 28),Z2212,Z2212⟩,Z3425⟩,⟨⟨Z689,(R (R Z4992 u42 42) u106 106),Z689,Z689⟩,⟨(R u127 Z1586 127),(R (R Z5768 u42 42) u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2502 u110 110),Z7274,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3696⟩,⟨⟨Z859,(R (R Z5275 u42 42) u106 106),Z859,Z859⟩,⟨Z1768,(R (R Z6737 u4 4) u68 68),Z1768,Z1768⟩,⟨Z2706,(R Z7728 u52 52),Z2706,Z2706⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨Z293,Z4522,Z293,Z293⟩,⟨(R u7 Z1132 7),(R (R Z5467 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R (R (R (R Z6846 u4 4) u28 28) u52 52) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3105⟩,⟨⟨Z503,(R (R (R Z4828 u42 42) u76 76) u106 106),Z503,Z503⟩,⟨Z1389,Z5630,Z1389,Z1389⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z7068,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3509⟩,⟨⟨(R u7 Z723 7),Z5029,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,(R Z5805 u107 107),Z1633,Z1633⟩,⟨(R u121 Z2551 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3786⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5314 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,(R (R Z6753 u4 4) u68 68),Z1819,Z1819⟩,⟨Z2758,(R (R Z7764 u28 28) u52 52),Z2758,Z2758⟩,(R Z4190 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4210,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z926 20),(R Z5322 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R Z6758 u4 4) u68 68),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R Z2770 u125 125),(R Z7801 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z298,(R (R (R Z4556 u42 42) u106 106) u107 107),Z298,Z298⟩,⟨(R u7 Z1146 7),(R Z5474 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R (R Z6856 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3119 u128 128)⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4839 u42 42) u76 76) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1427,Z5661,Z1427,Z1427⟩,⟨(R u46 Z2300 46),Z7082,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3519⟩,⟨⟨(R u71 Z740 71),Z5040,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1643,Z5833,Z1643,Z1643⟩,⟨(R (R Z2584 u52 52) u58 58),Z7497,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4275 u42 42) u90 90) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R Z5356 u90 90),Z1044,Z1044⟩,⟨Z1893,(R (R Z6786 u4 4) u68 68),Z1893,Z1893⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z332 71),Z4628,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5519,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2058,(R (R Z6878 u4 4) u68 68),Z2058,Z2058⟩,Z3319⟩,⟨⟨Z628,(R Z4889 u76 76),Z628,Z628⟩,⟨Z1485,(R (R Z5711 u42 42) u106 106),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7136 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3589⟩,⟨⟨Z788,Z5217,Z788,Z788⟩,⟨(R u65 Z1692 65),(R (R (R Z6022 u4 4) u52 52) u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z7590 u28 28),Z2613,Z2613⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4342,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z5385 u90 90) u107 107),Z1088,Z1088⟩,⟨(R u46 Z1926 46),(R (R Z6810 u4 4) u68 68),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4742 u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5549 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6955,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3382⟩,⟨⟨(R u46 Z659 46),(R (R Z4956 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1554,(R (R (R Z5753 u42 42) u106 106) u107 107),Z1554,Z1554⟩,⟨Z2461,Z7227,Z2461,Z2461⟩,Z3641⟩,⟨⟨(R u1 Z825 1),Z5254,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1750,(R (R Z6724 u4 4) u68 68),Z1750,Z1750⟩,⟨Z2657,(R Z7689 u28 28),Z2657,Z2657⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨Z268,Z4446,Z268,Z268⟩,⟨Z1116,(R (R Z5444 u42 42) u106 106),Z1116,Z1116⟩,⟨(R Z1972 u110 110),(R (R Z6834 u4 4) u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z440,(R (R Z4793 u76 76) u90 90),Z440,Z440⟩,⟨(R Z1364 u28 28),(R (R Z5609 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,(R Z7034 u52 52),Z2250,Z2250⟩,Z3443⟩,⟨⟨(R Z702 u110 110),Z5010,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u127 Z1592 127),(R (R Z5775 u42 42) u106 106),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2509 57),(R Z7297 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3754⟩,⟨⟨(R u20 Z877 20),Z5285,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1788,(R (R Z6742 u4 4) u68 68),Z1788,Z1788⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7742 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4034 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4222,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R Z5332 u90 90),Z961,Z961⟩,⟨Z1850,(R (R (R Z6762 u4 4) u52 52) u68 68),Z1850,Z1850⟩,⟨(R u126 Z2807 126),Z7823,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4568 u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5479 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R (R (R Z6861 u4 4) u52 52) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z545 u107 107),(R (R (R (R Z4859 u42 42) u76 76) u106 106) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5666 u42 42) u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2334,Z7086,Z2334,Z2334⟩,Z3530⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5198 u42 42) u90 90) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1654 u128 128),(R (R Z5962 u4 4) u68 68),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2590,(R Z7510 u52 52),Z2590,Z2590⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4282 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1058,(R Z5367 u90 90),Z1058,Z1058⟩,⟨Z1902,(R (R Z6793 u4 4) u68 68),Z1902,Z1902⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4650,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,Z5527,Z1210,Z1210⟩,⟨Z2071,(R (R (R Z6883 u4 4) u52 52) u68 68),Z2071,Z2071⟩,Z3326⟩,⟨⟨Z635,Z4925,Z635,Z635⟩,⟨(R Z1496 u125 125),(R Z5717 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2423,(R Z7168 u52 52),Z2423,Z2423⟩,Z3609⟩,⟨⟨Z800,Z5227,Z800,Z800⟩,⟨(R u65 Z1700 65),(R (R Z6562 u28 28) u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),Z7614,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5398 u90 90),Z1103,Z1103⟩,⟨(R u46 Z1939 46),(R (R Z6814 u4 4) u68 68),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z401 1),(R Z4769 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1279 121),Z5566,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z6980 u52 52),Z2196,Z2196⟩,Z3388⟩,⟨⟨(R u46 Z670 46),Z4960,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1579 u63 63),(R (R (R Z5757 u42 42) u106 106) u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u46 Z2469 46),(R Z7251 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3647⟩,⟨⟨(R u65 Z845 65),Z5266,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1759 u106 106),(R (R (R Z6729 u4 4) u52 52) u68 68),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2662,(R (R Z7695 u28 28) u52 52),Z2662,Z2662⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨Z286,(R (R Z4476 u42 42) u106 106),Z286,Z286⟩,⟨Z1123,(R (R Z5454 u42 42) u106 106),Z1123,Z1123⟩,⟨Z1977,(R (R (R Z6839 u4 4) u28 28) u68 68),Z1977,Z1977⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4804 u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1370,(R (R Z5613 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2260,Z7041,Z2260,Z2260⟩,Z3469⟩,⟨⟨(R u7 Z710 7),(R (R Z5015 u42 42) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1598 127),(R (R Z5784 u42 42) u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2538 121),Z7325,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3763⟩,⟨⟨Z883,Z5290,Z883,Z883⟩,⟨Z1797,(R (R (R Z6746 u4 4) u52 52) u68 68),Z1797,Z1797⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7750 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5342 u42 42) u90 90) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1861,(R (R Z6768 u4 4) u68 68),Z1861,Z1861⟩,(R Z2821 u120 120)⟩,⟨⟨(R u71 Z324 71),(R Z4590 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),Z5486,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2042 56),(R (R Z6866 u4 4) u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u127 Z3256 127)⟩,⟨⟨Z559,(R (R (R Z4863 u42 42) u76 76) u106 106),Z559,Z559⟩,⟨Z1461,Z5682,Z1461,Z1461⟩,⟨(R (R Z2344 u110 110) u125 125),Z7107,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3564⟩,⟨⟨Z770,(R Z5202 u90 90),Z770,Z770⟩,⟨(R Z1658 u128 128),(R (R Z5986 u4 4) u68 68),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2599,Z7517,Z2599,Z2599⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4306 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R (R (R Z5375 u42 42) u90 90) u106 106),Z1072,Z1072⟩,⟨Z1911,(R (R Z6798 u4 4) u68 68),Z1911,Z1911⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z344 7),Z4686,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5536,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),(R Z6907 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3339⟩,⟨⟨Z647,(R Z4939 u90 90),Z647,Z647⟩,⟨(R u126 Z1530 126),(R Z5721 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2431,Z7195,Z2431,Z2431⟩,Z3614⟩,⟨⟨(R Z807 u76 76),Z5239,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1706,(R (R Z6715 u4 4) u68 68),Z1706,Z1706⟩,⟨Z2642,Z7636,Z2642,Z2642⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4398,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R (R Z5421 u42 42) u106 106),Z1107,Z1107⟩,⟨Z1956,(R (R (R Z6819 u4 4) u28 28) u68 68),Z1956,Z1956⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z421 65),(R Z4778 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5591,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z6993 u28 28),Z2207,Z2207⟩,Z3417⟩,⟨⟨Z683,Z4971,Z683,Z683⟩,⟨(R u127 Z1583 127),(R (R Z5763 u42 42) u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2489,(R (R Z7255 u28 28) u52 52),Z2489,Z2489⟩,Z3661⟩,⟨⟨(R u65 Z853 65),(R (R Z5271 u42 42) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1763 u106 106),(R (R Z6734 u4 4) u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2694,(R Z7716 u52 52),Z2694,Z2694⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨Z290,Z4496,Z290,Z290⟩,⟨Z1127,(R (R (R Z5464 u42 42) u106 106) u107 107),Z1127,Z1127⟩,⟨(R u7 Z1987 7),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4816 u42 42) u76 76) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1376,Z5626,Z1376,Z1376⟩,⟨Z2285,(R Z7058 u28 28),Z2285,Z2285⟩,Z3501⟩,⟨⟨(R u7 Z719 7),(R Z5021 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5792 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5298,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),(R (R Z6750 u4 4) u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2749,(R Z7759 u28 28),Z2749,Z2749⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4268 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R Z5347 u90 90),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨(R Z1869 u68 68),(R (R Z6779 u4 4) u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u56 Z2829 56)⟩,⟨⟨(R u71 Z328 71),(R Z4602 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),Z5504,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,(R (R Z6870 u4 4) u68 68),Z2048,Z2048⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z620,(R (R Z4870 u76 76) u107 107),Z620,Z620⟩,⟨Z1475,Z5698,Z1475,Z1475⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7130 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3570⟩,⟨⟨Z780,(R (R Z5212 u42 42) u106 106),Z780,Z780⟩,⟨(R u1 Z1672 1),(R (R Z6006 u4 4) u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2608,(R (R Z7529 u28 28) u52 52),Z2608,Z2608⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4330 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R (R Z5380 u42 42) u90 90) u106 106),Z1076,Z1076⟩,⟨Z1921,(R (R Z6802 u4 4) u68 68),Z1921,Z1921⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z368 71),(R Z4736 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R (R Z5544 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6928,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375⟩,⟨⟨Z653,(R Z4946 u90 90),Z653,Z653⟩,⟨(R u126 Z1542 126),Z5730,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2443 127),Z7204,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3619⟩,⟨⟨Z811,(R (R Z5248 u42 42) u106 106),Z811,Z811⟩,⟨Z1735,(R (R Z6719 u4 4) u68 68),Z1735,Z1735⟩,⟨Z2649,(R Z7643 u28 28),Z2649,Z2649⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4430 u42 42) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,Z5431,Z1112,Z1112⟩,⟨Z1963,(R (R (R Z6829 u4 4) u28 28) u68 68),Z1963,Z1963⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4785 u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,Z5600,Z1355,Z1355⟩,⟨Z2242,(R Z6998 u28 28),Z2242,Z2242⟩,Z3427⟩,⟨⟨Z692,Z4997,Z692,Z692⟩,⟨(R u127 Z1588 127),(R (R Z5769 u42 42) u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7276 u52 52),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3703⟩,⟨⟨Z864,(R Z5277 u107 107),Z864,Z864⟩,⟨Z1770,(R (R (R Z6738 u4 4) u28 28) u68 68),Z1770,Z1770⟩,⟨(R Z2713 u120 120),(R Z7734 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨Z294,Z4526,Z294,Z294⟩,⟨(R u7 Z1135 7),(R (R Z5468 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3106⟩,⟨⟨Z512,(R Z4830 u76 76),Z512,Z512⟩,⟨Z1390,Z5648,Z1390,Z1390⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z7069,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3510⟩,⟨⟨(R u7 Z725 7),Z5030,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1635,Z5817,Z1635,Z1635⟩,⟨Z2556,Z7470,Z2556,Z2556⟩,Z3787⟩,⟨⟨(R Z915 u90 90),(R Z5315 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1820,(R (R (R Z6754 u4 4) u28 28) u68 68),Z1820,Z1820⟩,⟨Z2761,(R Z7765 u28 28),Z2761,Z2761⟩,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4214 u42 42) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R Z5325 u90 90),Z943,Z943⟩,⟨Z1845,(R (R Z6759 u4 4) u68 68),Z1845,Z1845⟩,⟨(R Z2771 u125 125),(R Z7806 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4558 u42 42) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z5475 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R (R Z6857 u4 4) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3120 u128 128)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4840 u76 76) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5663 u42 42) u106 106) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u46 Z2304 46),Z7083,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3522⟩,⟨⟨(R u71 Z742 71),(R Z5193 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1644,Z5855,Z1644,Z1644⟩,⟨(R (R Z2585 u54 54) u58 58),Z7501,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4276 u42 42) u90 90) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R Z5357 u90 90),Z1046,Z1046⟩,⟨Z1898,(R (R Z6788 u4 4) u68 68),Z1898,Z1898⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z333 71),Z4634,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1197 56),Z5521,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2061,(R (R (R Z6879 u4 4) u52 52) u68 68),Z2061,Z2061⟩,Z3321⟩,⟨⟨Z629,(R Z4899 u76 76),Z629,Z629⟩,⟨Z1487,(R (R Z5712 u42 42) u106 106),Z1487,Z1487⟩,⟨Z2401,(R Z7150 u52 52),Z2401,Z2401⟩,Z3591⟩,⟨⟨Z794,Z5223,Z794,Z794⟩,⟨(R u65 Z1694 65),(R (R Z6026 u4 4) u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,(R Z7594 u28 28),Z2629,Z2629⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4346,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5391 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1928,(R (R Z6811 u4 4) u68 68),Z1928,Z1928⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z392 1),(R Z4745 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5551 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z6957 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3384⟩,⟨⟨Z663,(R Z4957 u107 107),Z663,Z663⟩,⟨Z1558,(R (R (R Z5754 u42 42) u106 106) u107 107),Z1558,Z1558⟩,⟨Z2463,Z7245,Z2463,Z2463⟩,Z3642⟩,⟨⟨(R u1 Z827 1),(R (R Z5258 u42 42) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1751,(R (R Z6725 u4 4) u68 68),Z1751,Z1751⟩,⟨Z2658,(R Z7690 u28 28),Z2658,Z2658⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨Z269,Z4450,Z269,Z269⟩,⟨Z1118,Z5446,Z1118,Z1118⟩,⟨(R Z1974 u110 110),(R (R Z6835 u4 4) u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z3046 121)⟩,⟨⟨Z446,(R (R Z4794 u76 76) u90 90),Z446,Z446⟩,⟨(R Z1365 u28 28),(R (R Z5610 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2251,Z7037,Z2251,Z2251⟩,Z3445⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5012 u42 42) u106 106) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u127 Z1594 127),(R (R Z5777 u42 42) u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2512 57),Z7300,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩,⟨⟨(R u20 Z879 20),Z5286,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1790,(R (R Z6743 u4 4) u68 68),Z1790,Z1790⟩,⟨Z2719,(R Z7743 u28 28),Z2719,Z2719⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4228,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z5333 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1855,(R (R Z6764 u4 4) u68 68),Z1855,Z1855⟩,⟨(R u126 Z2815 126),(R Z7825 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4570 u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5481,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R (R Z6863 u4 4) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z547,(R (R (R Z4860 u42 42) u76 76) u106 106),Z547,Z547⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5667 u42 42) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2336,Z7088,Z2336,Z2336⟩,Z3531⟩,⟨⟨(R u71 Z749 71),(R (R Z5199 u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1655 u128 128),(R (R Z5974 u4 4) u68 68),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2592,(R Z7512 u28 28),Z2592,Z2592⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4286 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1064,(R Z5371 u90 90),Z1064,Z1064⟩,⟨Z1903,(R (R Z6794 u4 4) u68 68),Z1903,Z1903⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4654,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,Z5528,Z1222,Z1222⟩,⟨Z2074,(R Z6891 u28 28),Z2074,Z2074⟩,Z3327⟩,⟨⟨Z641,(R (R Z4927 u42 42) u106 106),Z641,Z641⟩,⟨(R Z1497 u125 125),(R Z5718 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2425 u63 63),(R Z7170 u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3610⟩,⟨⟨Z804,Z5235,Z804,Z804⟩,⟨(R u65 Z1701 65),(R Z6694 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),(R Z7616 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4382 u42 42) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1104,(R Z5403 u90 90),Z1104,Z1104⟩,⟨Z1951,(R (R Z6815 u4 4) u68 68),Z1951,Z1951⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z402 1),(R Z4771 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),Z5582,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z6982 u28 28),Z2198,Z2198⟩,Z3390⟩,⟨⟨Z679,Z4961,Z679,Z679⟩,⟨Z1580,(R (R (R Z5759 u42 42) u106 106) u107 107),Z1580,Z1580⟩,⟨(R Z2479 u64 64),(R Z7252 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3651⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5268 u42 42) u106 106) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1760 u106 106),(R (R Z6731 u4 4) u68 68),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2663,Z7698,Z2663,Z2663⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨Z287,(R Z4478 u107 107),Z287,Z287⟩,⟨Z1124,Z5456,Z1124,Z1124⟩,⟨(R u7 Z1981 7),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4805 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1372,(R (R Z5615 u42 42) u106 106),Z1372,Z1372⟩,⟨Z2261,Z7042,Z2261,Z2261⟩,Z3470⟩,⟨⟨(R u7 Z713 7),(R (R Z5016 u42 42) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,(R Z5789 u107 107),Z1600,Z1600⟩,⟨(R u121 Z2541 121),(R Z7341 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3775⟩,⟨⟨Z884,Z5292,Z884,Z884⟩,⟨(R Z1813 u107 107),(R (R Z6747 u4 4) u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7751 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4082 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4254 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5344 u90 90),Z969,Z969⟩,⟨(R Z1866 u68 68),(R (R (R Z6769 u4 4) u28 28) u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,Z2825⟩,⟨⟨(R u71 Z325 71),(R Z4592 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5494,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2043,(R (R (R Z6867 u4 4) u52 52) u68 68),Z2043,Z2043⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4864 u42 42) u76 76) u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5685,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7108 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3566⟩,⟨⟨Z771,(R Z5203 u90 90),Z771,Z771⟩,⟨(R u1 Z1663 1),(R (R (R Z5990 u4 4) u28 28) u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z7518,Z2602,Z2602⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4314,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1073,(R (R (R Z5376 u42 42) u90 90) u106 106),Z1073,Z1073⟩,⟨Z1914,(R (R Z6799 u4 4) u68 68),Z1914,Z1914⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z362 71),Z4702,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1232 u120 120),Z5540,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2081 u120 120),(R Z6915 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3341⟩,⟨⟨Z649,(R Z4940 u90 90),Z649,Z649⟩,⟨(R u126 Z1535 126),(R Z5723 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2435 127),Z7198,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3615⟩,⟨⟨Z808,Z5241,Z808,Z808⟩,⟨Z1712,(R (R Z6716 u4 4) u68 68),Z1712,Z1712⟩,⟨Z2644,Z7639,Z2644,Z2644⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4402,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z5422 u107 107),Z1108,Z1108⟩,⟨Z1957,(R (R Z6822 u4 4) u68 68),Z1957,Z1957⟩,Z3018⟩,⟨⟨(R u65 Z422 65),(R Z4779 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5593,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2208,(R Z6994 u28 28),Z2208,Z2208⟩,Z3422⟩,⟨⟨Z684,Z4979,Z684,Z684⟩,⟨Z1584,(R (R Z5764 u42 42) u106 106),Z1584,Z1584⟩,⟨Z2498,Z7268,Z2498,Z2498⟩,Z3666⟩,⟨⟨(R u65 Z854 65),(R (R Z5272 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1764 u106 106),(R (R Z6735 u4 4) u68 68),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2695,Z7717,Z2695,Z2695⟩,(R (R (R Z4010 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨Z291,(R (R Z4514 u42 42) u106 106),Z291,Z291⟩,⟨Z1128,(R (R Z5465 u42 42) u106 106),Z1128,Z1128⟩,⟨(R u7 Z1990 7),(R (R (R Z6844 u4 4) u28 28) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4817 u76 76) u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1378,Z5627,Z1378,Z1378⟩,⟨(R (R Z2289 u106 106) u107 107),Z7061,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3505⟩,⟨⟨(R u7 Z720 7),(R Z5023 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5802 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7393 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3783⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5299,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R (R Z6751 u4 4) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2755,(R Z7760 u28 28),Z2755,Z2755⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4270 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R Z5350 u90 90),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨(R Z1870 u68 68),(R (R Z6780 u4 4) u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z329 71),(R Z4614 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z5509,Z1182,Z1182⟩,⟨(R u56 Z2049 56),(R (R (R Z6872 u4 4) u52 52) u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z621,(R (R Z4871 u76 76) u107 107),Z621,Z621⟩,⟨Z1476,(R (R (R Z5708 u42 42) u106 106) u107 107),Z1476,Z1476⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7132 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3572⟩,⟨⟨Z782,(R Z5213 u107 107),Z782,Z782⟩,⟨(R u1 Z1674 1),(R (R Z6010 u4 4) u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2610,(R Z7559 u52 52),Z2610,Z2610⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4332 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5382 u90 90) u107 107),Z1077,Z1077⟩,⟨Z1923,(R (R (R Z6804 u4 4) u52 52) u68 68),Z1923,Z1923⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z369 71),(R Z4738 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R (R Z5545 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),(R Z6936 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3376⟩,⟨⟨Z654,(R Z4947 u90 90),Z654,Z654⟩,⟨(R u126 Z1546 126),Z5736,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u107 107),(R Z7217 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3620⟩,⟨⟨(R u1 Z814 1),Z5250,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,(R (R Z6720 u4 4) u68 68),Z1739,Z1739⟩,⟨Z2651,(R (R Z7650 u28 28) u52 52),Z2651,Z2651⟩,(R Z3973 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4432 u42 42) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,(R (R Z5433 u42 42) u106 106),Z1113,Z1113⟩,⟨Z1966,(R (R Z6831 u4 4) u68 68),Z1966,Z1966⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4789 u42 42) u76 76) u90 90) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5601,Z1358,Z1358⟩,⟨Z2247,(R (R Z6999 u28 28) u52 52),Z2247,Z2247⟩,Z3430⟩,⟨⟨Z695,(R (R Z5002 u42 42) u106 106),Z695,Z695⟩,⟨(R u127 Z1589 127),(R (R Z5770 u42 42) u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7279,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3716⟩,⟨⟨Z871,(R Z5279 u107 107),Z871,Z871⟩,⟨Z1773,(R (R Z6739 u4 4) u68 68),Z1773,Z1773⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7738 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨Z295,Z4538,Z295,Z295⟩,⟨(R u7 Z1137 7),(R (R Z5469 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R (R Z6848 u4 4) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3107⟩,⟨⟨Z514,(R Z4831 u76 76),Z514,Z514⟩,⟨Z1391,(R (R Z5653 u42 42) u106 106),Z1391,Z1391⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7072 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3512⟩,⟨⟨(R u71 Z733 71),Z5031,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,Z5821,Z1637,Z1637⟩,⟨Z2560,(R Z7484 u52 52),Z2560,Z2560⟩,Z3789⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5317 u42 42) u90 90) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1823,(R (R Z6755 u4 4) u68 68),Z1823,Z1823⟩,⟨(R Z2766 u125 125),(R (R Z7766 u28 28) u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32889 ok32889)
