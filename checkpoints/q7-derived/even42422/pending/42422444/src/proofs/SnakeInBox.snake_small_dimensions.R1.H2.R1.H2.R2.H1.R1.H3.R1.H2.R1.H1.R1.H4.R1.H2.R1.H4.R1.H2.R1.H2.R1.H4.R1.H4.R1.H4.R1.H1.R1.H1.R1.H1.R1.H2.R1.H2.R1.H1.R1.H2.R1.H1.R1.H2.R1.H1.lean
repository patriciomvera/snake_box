import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s41225 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 828752502127362080) (lf 90117)) (node (lf 106113677893777) (lf 123152416636939) (lf 106113677893777) (lf 106113677893777)) (node (lf 42336097181763) (lf 9150593961442522431532) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859747) (lf 7453160220494521352200) (lf 1859747) (lf 1859747))) (node (node (lf 79174032212100) (lf 3277151) (lf 972878685722574886) (lf 79174032212100)) (node (lf 10994466657705893576714) (lf 14630469684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1679437) (lf 900819989488533558) (lf 1679437) (lf 1679437)) (node (lf 59930564976683) (lf 1044909887320522760) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 3288473609) (lf 10470121500) (lf 118761215950936) (lf 3288473609)) (node (lf 3288703017) (lf 1116978477548240924) (lf 3288703017) (lf 3288703017)) (node (lf 12544308436063486623812) (lf 954873080621727816) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958517) (lf 891813890684928012) (lf 958517) (lf 958517))) (node (node (lf 14698127515) (lf 1035922481624170540) (lf 14698127515) (lf 14698127515)) (node (lf 104466222563482) (lf 1117004865827602472) (lf 104466222563482) (lf 104466222563482)) (node (lf 999920078253801626) (lf 1117019159881777254) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211529) (lf 972858889278619668) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597573) (lf 3408193) (lf 114359947264032) (lf 1597573)) (node (lf 6644097059) (lf 8456585227) (lf 6644097059) (lf 6644097059)) (node (lf 15503794375) (lf 900825483422728244) (lf 15503794375) (lf 15503794375)) (node (lf 57731273252903) (lf 8560009900915381501960) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 3359083) (lf 8191327237512327004198) (lf 42334217805837)) (node (lf 11068532857727317475340) (lf 109964048269376) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062970472298815628) (lf 981884781439172662) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1941677) (lf 6051198665889813790732) (lf 1941677) (lf 1941677))) (node (node (lf 1812111379) (lf 14227767307) (lf 999907975236206660) (lf 1812111379)) (node (lf 3557187619) (lf 900805694495195164) (lf 3557187619) (lf 3557187619)) (node (lf 16577716441) (lf 9150539935839179931724) (lf 16577716441) (lf 16577716441)) (node (lf 1693419988264583272) (lf 7305586274501646270484) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 86322065875085) (lf 864791193073483830) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 126452293746728) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825498701903) (lf 114361021456432) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326223) (lf 7305604289999667413014) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 936842191987621924) (lf 4630585349)) (node (lf 11611185285) (lf 136349911810076) (lf 11611185285) (lf 11611185285)) (node (lf 12101532535098123534404) (lf 1008918473160097844) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 128108608413863) (lf 7453232278088559411208) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 3424627) (lf 114361558761520) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 119860458373196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714439) (lf 8265060184905422045248) (lf 16040714439) (lf 16040714439)) (node (lf 131407076245678) (lf 6125012663782550487052) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801122323) (lf 1106046) (lf 1044949476316086346) (lf 46732801122323)) (node (lf 11437512780695877238806) (lf 918828887084204072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 8265123246295321624660) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007725) (lf 8560009907512451268628) (lf 1007725) (lf 1007725))) (node (node (lf 1302559) (lf 1035933476740448320) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 8264961094718503436332) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457315872) (lf 6051162634893771505672) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277083) (lf 7305766419586253045782) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3424597) (lf 1044936279626416164) (lf 188423)) (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262142083443769480) (lf 1035951066443415604) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274569) (lf 855785093397463048) (lf 7047274569) (lf 7047274569))) (node (node (lf 1695889) (lf 3473789) (lf 8781695110963702595632) (lf 1695889)) (node (lf 11879702699) (lf 14630764634) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1008911876761583680) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 936838891842076684) (lf 974899) (lf 974899))) (node (node (lf 1252017190627065862) (lf 3489988619) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9076626847213796245654) (lf 900819985864507432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 9150593986731289870426) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018049) (lf 7453250299084138692628) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095707) (lf 1008922873824018516) (lf 12819095707) (lf 12819095707)) (node (lf 7121298999747529801888) (lf 8265060173910305767468) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123709622460577) (lf 828743704423596040) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260711) (lf 936836693758312474) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155655) (lf 3473717) (lf 7305658338692754096160) (lf 155655)) (node (lf 864779649745649808) (lf 123153758814215) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11953832472922519257092) (lf 1116987273641803820) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638225061) (lf 5903651732698609958920) (lf 15638225061) (lf 15638225061))) (node (node (lf 109960827576454) (lf 3408225) (lf 891803990382641190) (lf 109960827576454)) (node (lf 11611234467) (lf 16643981364) (lf 11611234467) (lf 11611234467)) (node (lf 1495254455082893324) (lf 8486421108292781178934) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 109412288176133265261609002) (lf 7969885227341442498568) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10805715085) (lf 11543085067) (lf 1071975470918910040) (lf 10805715085)) (node (lf 3288670225) (lf 8486276978811053899804) (lf 3288670225) (lf 3288670225)) (node (lf 12544308436063486509076) (lf 1008916274808094792) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147447) (lf 7305766414088694906892) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043492070650799079562) (lf 94566456066059) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581245) (lf 116555346772008) (lf 1581245) (lf 1581245)) (node (lf 14832853205) (lf 114358337052680) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 7969885233938512265236) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3522881) (lf 7969885240535582031904) (lf 1597575)) (node (lf 15235063971) (lf 10469310492) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 1008911876090232884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 65427854647335) (lf 828752500516749320) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81000834017453136196747268) (lf 3506539) (lf 7969786166841337839658) (lf 81000834017453136196747268)) (node (lf 130304007577771) (lf 123158187999296) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 1008906379203444790) (lf 7449731147) (lf 7449731147)) (node (lf 8523735147) (lf 828743704692031500) (lf 8523735147) (lf 8523735147))) (node (node (lf 10134659219) (lf 14630871130) (lf 972888576092618820) (lf 10134659219)) (node (lf 12282388627) (lf 8486457122796149047324) (lf 12282388627) (lf 12282388627)) (node (lf 16577667223) (lf 981896876067078220) (lf 16577667223) (lf 16577667223)) (node (lf 136905775325369) (lf 828747003763834900) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88521223348365) (lf 1035927979182309430) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575607) (lf 900814488306352172) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393756454942) (lf 13960151157) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227925) (lf 7305631311597431685142) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 7010555471708161441828) (lf 2483200005)) (node (lf 56628003266595) (lf 12214255656) (lf 56628003266595) (lf 56628003266595)) (node (lf 114912455614601) (lf 112158642372660) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805726941383) (lf 8781397851398063046664) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385041) (lf 3408249) (lf 7305766433879904206896) (lf 385041)) (node (lf 8707709976289488437388) (lf 136353133035596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573321) (lf 8043735284817523802176) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315726385) (lf 7305604284502109274124) (lf 7315726385) (lf 7315726385))) (node (node (lf 10182836931262867980292) (lf 85770967089180) (lf 1071978771064406110) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 94565113888808) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054346960968) (lf 981901275455766612) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2105533) (lf 6493992585651732906004) (lf 2105533) (lf 2105533))) (node (node (lf 6375612447) (lf 105561572507659) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 819749698637578284) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025212121) (lf 828739306377019400) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440925) (lf 972859988790247446) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1237127) (lf 3178841) (lf 936857585150640164) (lf 1237127)) (node (lf 26940786663433) (lf 116559775957036) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979623499) (lf 126450951569460) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731273269289) (lf 114361558433800) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302663) (lf 3383707) (lf 108863999754308) (lf 1302663)) (node (lf 11745452199) (lf 15033417824) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 1035933475868033088) (lf 1745107) (lf 1745107)) (node (lf 811059) (lf 828753600296828940) (lf 811059) (lf 811059))) (node (node (lf 10671546515) (lf 126452897726504) (lf 10671546515) (lf 10671546515)) (node (lf 12886417590) (lf 100062672109608) (lf 12886417590) (lf 12886417590)) (node (lf 50033349713947) (lf 1035947769519194202) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 7453277320681902964756) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 116556688949259) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933327044768) (lf 918828890439909420) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8302034753247350751392) (lf 936830095480487944) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162411) (lf 936842191316533274) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 7305703374689027883040) (lf 286739)) (node (lf 1008911880453079184) (lf 126453166194790) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027628456416746422278) (lf 918834384642424884) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 129757943185572) (lf 7453178234893030866952) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 352267) (lf 3514795) (lf 1071947978161815590) (lf 352267)) (node (lf 26941055131685) (lf 112162400469046) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 8043735279319965663286) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 972891877848842248) (lf 1941613) (lf 1941613))) (node (node (lf 11879456905) (lf 12214919222) (lf 972881979022803006) (lf 11879456905)) (node (lf 106114751766673) (lf 7527091322972686172188) (lf 106114751766673) (lf 106114751766673)) (node (lf 990910679573217428) (lf 1035937873914544200) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712130791) (lf 972854491232108556) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 123154362794036) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 1035947767908483112) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 720657312494387220) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 972891878654148628) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3227973) (lf 999913477223727136) (lf 1335443)) (node (lf 15235113123) (lf 105563585773596) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 954873077803057204) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777123) (lf 7969732104954111623176) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112710479126669) (lf 3408241) (lf 1071957877793341482) (lf 112710479126669)) (node (lf 103915728511141) (lf 12885934144) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 1035927978309894198) (lf 14027448523) (lf 14027448523)) (node (lf 69826438324327) (lf 7453151215494289850380) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403111059) (lf 15435874315) (lf 999917870841004100) (lf 10403111059)) (node (lf 1387172460461703188) (lf 1008892085552283676) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14966907031) (lf 9150593979034708475980) (lf 14966907031) (lf 14966907031)) (node (lf 1153058410315186392) (lf 6051252713483388846100) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 103914386137229) (lf 1116992771199516683) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691372703) (lf 1008900880973856812) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321423) (lf 118761215451224) (lf 15101321423) (lf 15101321423)) (node (lf 3211543) (lf 828753600967917590) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 936845490522554404) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 14227767336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668971721) (lf 116555346772020) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266394310) (lf 7969759126551875895304) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385055) (lf 3506553) (lf 999895880608284720) (lf 385055)) (node (lf 4228259887) (lf 126458065109076) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 9150539929242110165056) (lf 123709085524113) (lf 123709085524113)) (node (lf 202317522337840) (lf 6125039685380314759180) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 85771907383428) (lf 981870486713761803) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 109955995041832) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 1008922873220038740) (lf 14564368585) (lf 14564368585)) (node (lf 140753327849660) (lf 6494001592850987663380) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 4228112407) (lf 1035937874786959432) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744801) (lf 9150449846254446313516) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025179297) (lf 7969624018563054534664) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178785) (lf 8191246163922941165590) (lf 3178785) (lf 3178785)))) (node (node (node (lf 40134925950981) (lf 3359067) (lf 828759099599880230) (lf 40134925950981)) (node (lf 57727649128485) (lf 11543593004) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 136347898544180) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 1071957875511640072) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695903) (lf 3506559) (lf 114362498351174) (lf 1695903)) (node (lf 16040452263) (lf 16643981418) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 8265060189303468556360) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 828755799320117260) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 136348502523944) (lf 1269787) (lf 1269787)) (node (lf 16644571321) (lf 105561572507688) (lf 16644571321) (lf 16644571321)) (node (lf 12765696388194831515674) (lf 1035951066711900256) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260675) (lf 8781442893991406600212) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293663) (lf 119855827992666) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033730115) (lf 954857687458938924) (lf 5033730115) (lf 5033730115)) (node (lf 9445746396616225063072) (lf 5682272789415183171592) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3326251) (lf 8191210137324945391642) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 114361558630432) (lf 1106053)) (node (lf 2885984291) (lf 136347495776263) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 1035927976698888244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 720650711733633032) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 3424615) (lf 8560181054193896308774) (lf 1400971)) (node (lf 26941055082509) (lf 126456051843126) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472298815690) (lf 9150539923744552026166) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 893005) (lf 8781695088973470040072) (lf 893005) (lf 893005))) (node (node (lf 14027202705) (lf 13691314252) (lf 972891881472720958) (lf 14027202705)) (node (lf 105564995960976) (lf 819740901202378780) (lf 105564995960976) (lf 105564995960976)) (node (lf 14967054547) (lf 8043735291414593568844) (lf 14967054547) (lf 14967054547)) (node (lf 16577781943) (lf 936859782563315724) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279038238836817932) (lf 136347495333899) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956087) (lf 1035951066443415592) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832738461) (lf 1071944680097038368) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 8781695095570539806740) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3211591) (lf 7305658340891777351716) (lf 1089541)) (node (lf 29140078338083) (lf 119857237147676) (lf 29140078338083) (lf 29140078338083)) (node (lf 57730333745221) (lf 1117002666804314164) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407277777095) (lf 6494001586253917896712) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552835717) (lf 3506545) (lf 999913477894815786) (lf 112711552835717)) (node (lf 130304007577741) (lf 13422641224) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 8043681241621995257920) (lf 13893198023) (lf 13893198023)) (node (lf 16040902862) (lf 8559955859918876213260) (lf 16040902862) (lf 16040902862))) (node (node (lf 14161240211) (lf 16643981319) (lf 1071971073811923014) (lf 14161240211)) (node (lf 34638307581975) (lf 85770363551772) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004269683425430) (lf 1035940072937799756) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1153058409375531192) (lf 720657308803399700) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8117414157133615939732) (lf 900825487650652224) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 7379517379178834346028) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 5460866824533992112136) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326231) (lf 792716002353086486) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 101166076166180) (lf 11074183301)) (node (lf 819750800901554310) (lf 868392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874766045382) (lf 1035947767908483124) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9076870068535266164902) (lf 936845488643506184) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187979) (lf 3375485) (lf 972891880533196848) (lf 1187979)) (node (lf 7449468971) (lf 123159932829786) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 981890278997311552) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958547) (lf 7305631306099873546252) (lf 958547) (lf 958547))) (node (node (lf 954848892909928580) (lf 1116978478555529244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322647) (lf 123151745187880) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885001) (lf 116556689129556) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529086) (lf 936839991890591764) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805829783) (lf 981896874993221643) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 900814490588217388) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890961617) (lf 5903624711100845686792) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227941) (lf 6272613645666841002010) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605864921497911300) (lf 3490139) (lf 101166210383910) (lf 79791760605864921497911300)) (node (lf 10920940888539839889416) (lf 12885426228) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 927853687049044106) (lf 8043681236124437119030) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835915977) (lf 891787497708224520) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140957193) (lf 9060024331) (lf 1071965575314260038) (lf 1140957193)) (node (lf 35737416622121) (lf 918820090991149084) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 8043735289215570313288) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 792710504794947596) (lf 1728691) (lf 1728691))) (node (node (lf 10671595675) (lf 8456044555) (lf 10671595675) (lf 10671595675)) (node (lf 12819259547) (lf 954875276826345512) (lf 12819259547) (lf 12819259547)) (node (lf 122610245066907) (lf 123153758896224) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 1071957876316946452) (lf 3482023) (lf 3482023))) (node (node (lf 10625756950164884652048) (lf 1117012563684425818) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235342531) (lf 9150566939844758159404) (lf 15235342531) (lf 15235342531)) (node (lf 7181459523) (lf 6493929528659879837704) (lf 7181459523) (lf 7181459523)) (node (lf 3457325) (lf 7969885237237047148570) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 7305649331493499338784) (lf 155653)) (node (lf 123705863938193) (lf 1117015860944044039) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734143692867) (lf 1008900882987483180) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007363) (lf 936831194992132104) (lf 15504007363) (lf 15504007363))) (node (node (lf 900799099506311300) (lf 3318163) (lf 999900283486847014) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 15033172020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 7822338321638029361206) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076801099) (lf 1071931485487398920) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3288604689) (lf 1105960) (lf 122059750834270) (lf 3288604689)) (node (lf 4362477613) (lf 774704901304713244) (lf 4362477613) (lf 4362477613)) (node (lf 12544308436063486623764) (lf 8265123239698251857992) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 114361558466572) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 94565113888779) (lf 10671579283) (lf 10671579283)) (node (lf 104466222497946) (lf 981901273039798312) (lf 104466222497946) (lf 104466222497946)) (node (lf 990912328639266970) (lf 136347898544234) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227913) (lf 999880487445495828) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138823) (lf 3440961) (lf 972865486348386336) (lf 1138823)) (node (lf 11208532131) (lf 136348502573176) (lf 11208532131) (lf 11208532131)) (node (lf 13893165251) (lf 918839882200645684) (lf 13893165251) (lf 13893165251)) (node (lf 56631493189671) (lf 6125057697579801018376) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 80999653353768227677749252) (lf 3391851) (lf 8781623047872106397734) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 112163071557696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 9150566945342316298294) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 6124985642184786214924) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812127763) (lf 14228217940) (lf 1044943972181000260) (lf 1812127763)) (node (lf 3557187603) (lf 8486421093999130017820) (lf 3557187603) (lf 3557187603)) (node (lf 14967054487) (lf 954875279644983372) (lf 14967054487) (lf 14967054487)) (node (lf 1693419988264583256) (lf 6051225691885624573972) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 121506572230805) (lf 900819990092513334) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732696719620923834398) (lf 136347495776296) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825498701855) (lf 972874284790382640) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457297) (lf 8191048005539336503318) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 7969759141945038684196) (lf 1409392645)) (node (lf 94569074278532) (lf 10470015004) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101532535098123517960) (lf 1035940071326974004) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 131407143526599) (lf 936839991085285384) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980976582794) (lf 3473779) (lf 972878686393663536) (lf 7527046286980976582794)) (node (lf 8707655931444491223180) (lf 123158993305676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 8486421113790339317824) (lf 16040845519) (lf 16040845519)) (node (lf 131407076245678) (lf 6272586616372495335436) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29139004465157) (lf 1032203) (lf 999917878491463768) (lf 29139004465157)) (node (lf 11437512784544503480342) (lf 954857684640038952) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769429) (lf 8486484175180238897236) (lf 66526963769429) (lf 66526963769429)) (node (lf 208915397509228) (lf 8781370836397368541204) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 2214846491) (lf 105560230330379) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 8486322023603420708908) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556818464) (lf 6124949611188743929864) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293467) (lf 8191210135125922136086) (lf 3293467) (lf 3293467)))) (node (node (node (lf 319495) (lf 3473749) (lf 1071957877390688292) (lf 319495)) (node (lf 26940786663461) (lf 105564659515436) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874766045320) (lf 123152416636980) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7047274537) (lf 101164197117960) (lf 7047274537) (lf 7047274537))) (node (node (lf 1302667) (lf 3506557) (lf 891817192172601406) (lf 1302667)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 9150593972437638709312) (lf 5704933443) (lf 5704933443)) (node (lf 1007699) (lf 7969732107153134878732) (lf 1007699) (lf 1007699))) (node (node (lf 1252030384766599174) (lf 100064618266664) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9076653869361651826838) (lf 918834384642424872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454554312) (lf 1008926171754922074) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17248821441) (lf 936842190913880084) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579355) (lf 116555346771979) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 8486421102795223040044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345441441) (lf 7010429355525432049672) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309863) (lf 7969714100451206758426) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3506485) (lf 7969741125347505913888) (lf 155659)) (node (lf 1008894837821505680) (lf 123154363039840) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11953868501719538221060) (lf 94566456573996) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906660517) (lf 6493947543058389352456) (lf 15906660517) (lf 15906660517))) (node (node (lf 1138699) (lf 3440993) (lf 114360349917222) (lf 1138699)) (node (lf 11745452195) (lf 1032244) (lf 11745452195) (lf 11745452195)) (node (lf 12249124496039062568972) (lf 918834386655871030) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 109412288176133265261412394) (lf 8781541966586139164680) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11879456909) (lf 11543863340) (lf 1071984267011932264) (lf 11879456909)) (node (lf 4362477585) (lf 774704904928591900) (lf 4362477585) (lf 4362477585)) (node (lf 119311307530389) (lf 9150593976835685220424) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800679) (lf 7453340366678639755276) (lf 8523800679) (lf 8523800679))) (node (node (lf 1286173) (lf 105562176487476) (lf 1286173) (lf 1286173)) (node (lf 1548461) (lf 1117009263874179112) (lf 1548461) (lf 1548461)) (node (lf 14832853197) (lf 114358337101832) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 8191246162823429537812) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3547567) (lf 8560181050895361425440) (lf 1204363)) (node (lf 11476983971) (lf 94568469331996) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 105560230330420) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 7305649318299359805448) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 86321394720901) (lf 3539307) (lf 8560081977201117233194) (lf 86321394720901)) (node (lf 95119232770189) (lf 126456722931776) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 9150593966940080570422) (lf 6375989319) (lf 6375989319)) (node (lf 8523735143) (lf 7010429357724455305228) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 15033491552) (lf 118761215164484) (lf 10403094675)) (node (lf 1466531) (lf 954848890023739420) (lf 1466531) (lf 1466531)) (node (lf 14967005383) (lf 9150566957436944203852) (lf 14967005383) (lf 14967005383)) (node (lf 141303956185305) (lf 693635711039127572) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 103914654638229) (lf 100062672109579) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575599) (lf 918828887084269612) (lf 12953575599) (lf 12953575599)) (node (lf 12913288357382577569822) (lf 13960151163) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277077) (lf 8191075027137100775446) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 792723698934480932) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 12885426216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906183) (lf 981901273039798324) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805726941351) (lf 6494019600652427411464) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 3424633) (lf 891809487940780080) (lf 647185)) (node (lf 1433647) (lf 13691240524) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 8265096213702441074752) (lf 123709085556937) (lf 123709085556937)) (node (lf 202317522370664) (lf 7453178237092054122508) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10182981046450943836164) (lf 900805696709787676) (lf 1071984268622545000) (lf 10182981046450943836164)) (node (lf 105015777091751) (lf 1116987273641295912) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549304248486494280) (lf 8486511196778003169364) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 1941725) (lf 828752501322055700) (lf 1941725) (lf 1941725))) (node (node (lf 2080595991) (lf 918844284475113544) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744825) (lf 7822284272944942678060) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025212113) (lf 630578719186059272) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473693) (lf 999881586957123606) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1368199) (lf 3227993) (lf 7969885242734605287460) (lf 1368199)) (node (lf 57727649128487) (lf 119858310889516) (lf 57727649128487) (lf 57727649128487)) (node (lf 99739700883462732043010058) (lf 126452293746740) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032777) (lf 972878683709308936) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433735) (lf 3408255) (lf 13960151108) (lf 1433735)) (node (lf 12819226795) (lf 15435907174) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 1116998268758081600) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 7305658327697637818380) (lf 679987) (lf 679987))) (node (node (lf 12282159251) (lf 126453166161960) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 981890277923356712) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844703002698) (lf 1117012562409242714) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195139) (lf 936845489448812564) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627843104918) (lf 1008926169741606923) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602263833815416992) (lf 8043735273822407524396) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397716005191840) (lf 7969660047360073564168) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195179) (lf 936845489851465754) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548883) (lf 3473719) (lf 101165807730720) (lf 548883)) (node (lf 1008911880453062800) (lf 1117019160485757030) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98531217785703672605851654) (lf 954863182198259764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15571108004) (lf 936833394015420424) (lf 15571108004) (lf 15571108004))) (node (node (lf 614411) (lf 3539297) (lf 936857585284857894) (lf 614411)) (node (lf 26941055131661) (lf 116560447045686) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 8265096208204882935862) (lf 114912724082829) (lf 114912724082829)) (node (lf 893035) (lf 999913475613114376) (lf 893035) (lf 893035))) (node (node (lf 14026940553) (lf 12886007872) (lf 999903577189679166) (lf 14026940553)) (node (lf 864788446912544912) (lf 8043600157037493141532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 118761551708308) (lf 1117002666804592712) (lf 118761551708308) (lf 118761551708308)) (node (lf 2040055) (lf 7453376395475658784780) (lf 2040055) (lf 2040055))) (node (node (lf 18143888187405) (lf 123154631229492) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 119853881704488) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 792714906532446228) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 999913476418420756) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3260741) (lf 8560262115688654241824) (lf 1597587)) (node (lf 8338730055520019054755) (lf 109961632350236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745223) (lf 981894675969933364) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608643271) (lf 8560027915313891016712) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552868493) (lf 3441009) (lf 891806189405896746) (lf 112711552868493)) (node (lf 97318390243469) (lf 116561655005256) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 1116992771199942710) (lf 14027448519) (lf 14027448519)) (node (lf 61030076833839) (lf 936830095748923404) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013723795) (lf 1106026) (lf 936859786455629894) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 1035913683316555804) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1108007568621060294) (lf 1008918475173527628) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1153058410315186360) (lf 6125039689778361270292) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506572181645) (lf 1116992772475125814) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292335) (lf 94565113954348) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 127557308424296) (lf 15101321375) (lf 15101321375)) (node (lf 3227927) (lf 747680006079299606) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 7969786163542802956324) (lf 11074084997)) (node (lf 100617059360931) (lf 14630469672) (lf 100617059360931) (lf 100617059360931)) (node (lf 119311039013001) (lf 1117009263874179124) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266394278) (lf 828759097586614280) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647199) (lf 3539321) (lf 936857585955946544) (lf 647199)) (node (lf 7449485359) (lf 14227947604) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 954868682575216704) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 202317388120112) (lf 6272613637970259607564) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 954848892909928580) (lf 1008892087498440732) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 112155286732840) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 1035944469642133588) (lf 16711885013) (lf 16711885013)) (node (lf 69826975096895) (lf 828753600833699860) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6375596055) (lf 1117002668079775816) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171377) (lf 7527172396562072010796) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490641) (lf 8559919828922833928200) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211553) (lf 972891878788366358) (lf 3211553) (lf 3211553)))) (node (node (node (lf 40134926016521) (lf 3391835) (lf 7305703377987562766374) (lf 40134926016521)) (node (lf 57727112224777) (lf 136350985551916) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410282221763) (lf 8043645207327418089526) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196222757367775272) (lf 7305766411889671651336) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1695919) (lf 3539327) (lf 972886383511928902) (lf 1695919)) (node (lf 16040583343) (lf 1032298) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 918844282260521032) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 7453250294686092181516) (lf 2023603) (lf 2023603))) (node (node (lf 10404098780955983101962) (lf 136347495235595) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819341483) (lf 954873077803057192) (lf 12819341483) (lf 12819341483)) (node (lf 122610379350219) (lf 9150621011627589025888) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 891813891221798932) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293661) (lf 119853881704459) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 8265123224305089069100) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 5903633718300100444168) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 891797393312874522) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 972878685319921696) (lf 1138821)) (node (lf 3422855203) (lf 136347495776267) (lf 3422855203) (lf 3422855203)) (node (lf 13490512067) (lf 100062672109620) (lf 13490512067) (lf 13490512067)) (node (lf 61029942616163) (lf 7305631303900850290696) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1663115) (lf 3457383) (lf 972891879862108198) (lf 1663115)) (node (lf 11068262641749675245580) (lf 12214681654) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 990906280989769868) (lf 954863185017077814) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 892973) (lf 5534689831825006821388) (lf 892973) (lf 892973))) (node (node (lf 7674638256168252833928) (lf 13690830859) (lf 909835981346619460) (lf 7674638256168252833928)) (node (lf 105564995944592) (lf 8043645193033766928412) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564352199) (lf 8265096220299510841420) (lf 14564352199) (lf 14564352199)) (node (lf 2023607) (lf 8191264172823892541452) (lf 2023607) (lf 2023607))) (node (node (lf 1279039888305586188) (lf 136348770959412) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956079) (lf 123152416636968) (lf 69823350956079) (lf 69823350956079)) (node (lf 8265136760400524181660) (lf 101166210785318) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244303) (lf 5903651740395191353366) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3227975) (lf 8560036937906308562980) (lf 872488965)) (node (lf 29140078370853) (lf 123155772080156) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166948361) (lf 109959619084340) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407277777063) (lf 828753600028393480) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552966797) (lf 3539313) (lf 855785096081817648) (lf 112711552966797)) (node (lf 103915460010125) (lf 136352864600136) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 900825487046672448) (lf 14966972619) (lf 14966972619)) (node (lf 16040902830) (lf 8781316788803793485836) (lf 16040902830) (lf 16040902830))) (node (node (lf 7748434236364146507923) (lf 16644104312) (lf 8191327255104513048646) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 94561490010152) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108007568620961942) (lf 1117004865827848268) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1040507) (lf 7305631310497920057364) (lf 1040507) (lf 1040507))) (node (node (lf 8117414157133615939724) (lf 918839882200645643) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356162593) (lf 7527091331768779194412) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 5534653800828964536328) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 101165136642070) (lf 3162395) (lf 3162395)))) (node (node (node (lf 738671712145571973) (lf 3490125) (lf 891813892295540772) (lf 738671712145571973)) (node (lf 1035923583015338118) (lf 16643981352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972891882211819656) (lf 119853881704500) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9076870067985174806694) (lf 7969786148149640167432) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 3391869) (lf 1071971072335527984) (lf 1187975)) (node (lf 4228243495) (lf 126458467762266) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 9150566950839874437184) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007735) (lf 7969714092754625363980) (lf 1007735) (lf 1007735))) (node (node (lf 116558702747780) (lf 1116978477548142603) (lf 116558702747780) (lf 116558702747780)) (node (lf 7010591510958326464662) (lf 126450682724392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 1117009264277127252) (lf 123709622493385) (lf 123709622493385)) (node (lf 14093884496544902398014) (lf 7969741118750436147220) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819112095) (lf 1035940073810214988) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695665) (lf 900814491930394668) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709890961569) (lf 6051198663690790535176) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162407) (lf 828750302701420570) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152082650513412) (lf 3539291) (lf 891813892429758502) (lf 9740205152082650513412)) (node (lf 10920940892388331913224) (lf 13422362676) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 981897982156300426) (lf 8265042165009354391606) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712016073) (lf 909801896486141960) (lf 16712016073) (lf 16712016073))) (node (node (lf 2214731789) (lf 10469212167) (lf 114362766786634) (lf 2214731789)) (node (lf 3288719401) (lf 981870486713860124) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 8265096218100487585864) (lf 1744981) (lf 1744981)) (node (lf 135255098540210) (lf 7305703363693911605260) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120407194837147) (lf 94561490010123) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819194011) (lf 981896874993221672) (lf 12819194011) (lf 12819194011)) (node (lf 122610245001371) (lf 1117015861346893920) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 7305766418486741418004) (lf 3514795) (lf 3514795))) (node (node (lf 10625756967207516225552) (lf 119855828156506) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161633475) (lf 981879285223211052) (lf 14161633475) (lf 14161633475)) (node (lf 7181459491) (lf 828744803935240200) (lf 7181459491) (lf 7181459491)) (node (lf 3522861) (lf 936859783502839834) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 828753601639006240) (lf 286725)) (node (lf 123708011454621) (lf 1117015861950873696) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734412161093) (lf 1035922479409578028) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 7969669054559328321544) (lf 15504007331) (lf 15504007331))) (node (node (lf 900799099506311300) (lf 3342687) (lf 1044936279760633894) (lf 900799099506311300)) (node (lf 10994736874783047434250) (lf 15435874356) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59928551661581) (lf 8043699250522946633782) (lf 59928551661581) (lf 59928551661581)) (node (lf 61030076604459) (lf 7453376393276635529224) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10035244966473436856328) (lf 327691) (lf 127557308973160) (lf 10035244966473436856328)) (node (lf 3288702993) (lf 6715389547731715719196) (lf 3288702993) (lf 3288702993)) (node (lf 102762974708232082422267924) (lf 981894677043822664) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523817079) (lf 972878683977744396) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698143899) (lf 1116987273641295883) (lf 14698143899) (lf 14698143899)) (node (lf 103366039781530) (lf 1008922871206674472) (lf 103366039781530) (lf 103366039781530)) (node (lf 999919527894007962) (lf 747672312786239496) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260681) (lf 1044916484390289428) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3473729) (lf 999887084515262496) (lf 1204359)) (node (lf 11476967587) (lf 136347898544139) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 954868679756480564) (lf 15503777987) (lf 15503777987)) (node (lf 65428391780423) (lf 6272631650169745866760) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000833945388945089052676) (lf 3441003) (lf 8781695105466144456742) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 116561118134336) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 981884782781349942) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 6272559594774731063308) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 14630838362) (lf 1071965570347876420) (lf 3422740499)) (node (lf 1499315) (lf 918820093004709916) (lf 1499315) (lf 1499315)) (node (lf 16577667271) (lf 8265123241897275113548) (lf 16577667271) (lf 16577667271)) (node (lf 1693419988130267224) (lf 6125012668180596998164) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 103914386186381) (lf 954863182198259719) (lf 103914386186381) (lf 103914386186381)) (node (lf 96114251527134608588390430) (lf 8456585256) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451407) (lf 1044931878425788464) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178773) (lf 7010483406417541988374) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 8560054952304818077732) (lf 2483134469)) (node (lf 56628003282983) (lf 11543085096) (lf 56628003282983) (lf 56628003282983)) (node (lf 119311039013063) (lf 112157300195380) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407143526567) (lf 7969741112153366380552) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 1044936280431722544) (lf 7527046286980775231620)) (node (lf 8707709976289488486540) (lf 126457528238156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858317001) (lf 918839884214009920) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449976881) (lf 828747003226963980) (lf 7449976881) (lf 7449976881))) (node (node (lf 46732801187861) (lf 85771235426332) (lf 1044953874765250648) (lf 46732801187861)) (node (lf 105015777091763) (lf 981879282806915112) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865737) (lf 981901274113589332) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105581) (lf 6125057704176870785044) (lf 2105581) (lf 2105581))) (node (node (lf 2214846487) (lf 1116998269764829248) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421881) (lf 819749697295401004) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457315872) (lf 6272523563778688778248) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375389) (lf 891795194289618966) (lf 3375389) (lf 3375389)))) (node (node (node (lf 581639) (lf 3490133) (lf 891802890871013412) (lf 581639)) (node (lf 22542605918217) (lf 109962706092076) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1117015860944044084) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 891813890416492552) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433739) (lf 3539325) (lf 1044939579503476798) (lf 1433739)) (node (lf 12819243183) (lf 15033253984) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 1008911878103760960) (lf 5704933395) (lf 5704933395)) (node (lf 1007667) (lf 8560027917512914272268) (lf 1007667) (lf 1007667))) (node (node (lf 1252030385236402182) (lf 100059182333963) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 9076653868811560468630) (lf 981884780365135912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1035947768177016922) (lf 1794139) (lf 1794139)) (node (lf 141303889002688) (lf 828759098391920660) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12819095703) (lf 1117009264881107028) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545760) (lf 918828889097732140) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345375905) (lf 666607516205088776) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326247) (lf 6493992588950267789338) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3522869) (lf 7305676353091263610912) (lf 286731)) (node (lf 1008911880453079196) (lf 123153758814219) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 1116987274044571692) (lf 1630279) (lf 1630279)) (node (lf 15906709669) (lf 828747002958528520) (lf 15906709669) (lf 15906709669))) (node (node (lf 106507) (lf 3473761) (lf 972868784883269670) (lf 106507)) (node (lf 783720904639398026) (lf 105565330604086) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495254455082844172) (lf 9150503894947532996662) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 109412288167125515646877738) (lf 936859782294880264) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14026940557) (lf 1105972) (lf 891817184522174526) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 819740897712701468) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237781) (lf 1008916276150272072) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800631) (lf 891789696731480076) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236565) (lf 105557411659787) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548445) (lf 116556688949288) (lf 1548445) (lf 1548445)) (node (lf 14832853149) (lf 666609718516678668) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 8560181044298291658772) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3178821) (lf 936859783905493024) (lf 1335435)) (node (lf 12013854883) (lf 10469408796) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 105561572507700) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118798886) (lf 7453223270889304653832) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112709673787525) (lf 3285391) (lf 114361558712362) (lf 112709673787525)) (node (lf 130303739125925) (lf 12885770304) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 1008906380545622070) (lf 7449731143) (lf 7449731143)) (node (lf 8523735119) (lf 666609715228344332) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 15033171979) (lf 122059750096964) (lf 12013707411)) (node (lf 1466515) (lf 981870487788011548) (lf 1466515) (lf 1466515)) (node (lf 14161600663) (lf 8486511192379956658252) (lf 14161600663) (lf 14161600663)) (node (lf 141303956185273) (lf 7305604288900155785236) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914654638221) (lf 1116992771199516679) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575583) (lf 954857684640104492) (lf 12953575583) (lf 12953575583)) (node (lf 15101321435) (lf 13959651396) (lf 15101321435) (lf 15101321435)) (node (lf 3326229) (lf 6125057705276382412822) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 7305703376888051138596) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 13422362664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125705) (lf 1008922871206674484) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143297191) (lf 828755799051681800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647179) (lf 3449251) (lf 114361021005872) (lf 647179)) (node (lf 3288719403) (lf 119860995244116) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 8486457142587358347328) (lf 114912724066449) (lf 114912724066449)) (node (lf 1657385143260479536) (lf 7969687071156861091852) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 117108525670547) (lf 918820090991050763) (lf 8781650096957661364312) (lf 117108525670547)) (node (lf 105015777091735) (lf 94566456066088) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549304248956297288) (lf 1008922871877861460) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 1941693) (lf 7453223277486374420500) (lf 1941693) (lf 1941693))) (node (node (lf 4228112411) (lf 954873077803057159) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 8043645201829859950636) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212065) (lf 7305541231908302716936) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490077) (lf 936857584211116054) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3277145) (lf 8781695104366632828964) (lf 1630343)) (node (lf 57727112241161) (lf 123156845821996) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 136347495776308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032745) (lf 999900281473581064) (lf 8121032745) (lf 8121032745))) (node (node (lf 1695879) (lf 3441023) (lf 118759604551748) (lf 1695879)) (node (lf 16040452267) (lf 136354877866086) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 105561572851776) (lf 14295916739) (lf 14295916739)) (node (lf 111830139851395718072385586) (lf 7453232280287582666764) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12282224791) (lf 7113867275) (lf 12282224791) (lf 12282224791)) (node (lf 16644513974) (lf 1008911876090232872) (lf 16644513974) (lf 16644513974)) (node (lf 12765696389844703002650) (lf 119855224012890) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227907) (lf 7969786154746709934100) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 1035947770391609434) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 8265096202707324796972) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005126304) (lf 8191020976244990836744) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244331) (lf 114361558581274) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548899) (lf 3162431) (lf 891813892027105312) (lf 548899)) (node (lf 1335331) (lf 1117019160754192486) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 981884780365135924) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15839543460) (lf 6493974564656153624584) (lf 15839543460) (lf 15839543460))) (node (node (lf 1155211) (lf 3359079) (lf 7969885243834116915238) (lf 1155211)) (node (lf 59926672416811) (lf 119858981978166) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301325) (lf 8486457137089800208438) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742797) (lf 1044949471886901256) (lf 7315742797) (lf 7315742797))) (node (node (lf 11879587985) (lf 12885426187) (lf 936857586895470654) (lf 11879587985)) (node (lf 105564995961004) (lf 8264961085922410414108) (lf 105564995961004) (lf 105564995961004)) (node (lf 120960574963860) (lf 109959619362888) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712130743) (lf 936857583540027404) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279039888305635348) (lf 7113965579) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 1117012562409111592) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 101165002874900) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 8560262109091584475156) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3342661) (lf 6494001601647080685604) (lf 1597603)) (node (lf 1351717) (lf 112160655638556) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 1008916274136809524) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608643239) (lf 8781388844198808289288) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 95118293049477) (lf 3457393) (lf 972870983906525226) (lf 95118293049477)) (node (lf 130304007577765) (lf 123158724870216) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 100064014712886) (lf 14966989007) (lf 14966989007)) (node (lf 69826438324271) (lf 7969660049559096819724) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161207443) (lf 868363) (lf 972891882009591878) (lf 14161207443)) (node (lf 1387172460461588500) (lf 1035913684658733084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999917878626533526) (lf 1035940071595622476) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1153058410315055288) (lf 6272613642368306118676) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6936696433977169445004) (lf 100064618856502) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819292319) (lf 1116987273641361452) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 127557308473448) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 7305658333195195957270) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 8560081973902582349860) (lf 10000375941)) (node (lf 127005875298467) (lf 15033172008) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035209) (lf 116556688949300) (lf 128107132035209) (lf 128107132035209)) (node (lf 8781695141208057757862) (lf 7305703361494888349704) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647215) (lf 3187075) (lf 7969885249331675054128) (lf 647215)) (node (lf 3154468903) (lf 136353669906516) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 8265123235300205346880) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974965) (lf 828750301761896460) (lf 974965) (lf 974965))) (node (node (lf 116558702747794) (lf 1035913685531148316) (lf 116558702747794) (lf 116558702747794)) (node (lf 100617327796375) (lf 116553870114856) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 1035944470984310868) (lf 15101272265) (lf 15101272265)) (node (lf 69826438225983) (lf 747678906567671828) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375858207) (lf 109960223506504) (lf 6375858207) (lf 6375858207)) (node (lf 106115557171361) (lf 8043681230626878980140) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025113761) (lf 5534689829625983565832) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244321) (lf 6051252716781923729434) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740061023700435124228) (lf 3440987) (lf 8560081975002093977638) (lf 9740061023700435124228)) (node (lf 57727649128457) (lf 11543756844) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416439491) (lf 7527172402059630149686) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712016103) (lf 7969849198544423469064) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574581133446) (lf 1105931) (lf 999907981276201030) (lf 7600842271574581133446)) (node (lf 8781505959783715651750) (lf 16644030584) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 9150503904843137646664) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 7969759128750899150860) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 136348770959400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819341467) (lf 1035937872303685672) (lf 12819341467) (lf 12819341467)) (node (lf 121510733439179) (lf 1035951068054077536) (lf 121510733439179) (lf 121510733439179)) (node (lf 3350935) (lf 114361558532116) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293649) (lf 1117012562409111559) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 8486484153190006341676) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 6051207670890045292552) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 114359544610842) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 7305766425083811184672) (lf 1204357)) (node (lf 2886000675) (lf 136348770959466) (lf 2886000675) (lf 2886000675)) (node (lf 13893181639) (lf 1116992771199516724) (lf 13893181639) (lf 13893181639)) (node (lf 61029942616135) (lf 936836692550352904) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155085) (lf 3178857) (lf 1044949473900167206) (lf 1155085)) (node (lf 11068532859376786292772) (lf 136351656640566) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062963875027697804) (lf 8265123229802647207990) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315497005) (lf 5682263784414951669772) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 14227767303) (lf 114362497417284) (lf 1204243)) (node (lf 1466419) (lf 864776897476165660) (lf 1466419) (lf 1466419)) (node (lf 14564352151) (lf 8486457149184428113996) (lf 14564352151) (lf 14564352151)) (node (lf 2039929) (lf 8781559983183671934988) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397525) (lf 9060728884) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956063) (lf 123153758814248) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 101166210834470) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 7010456384819777716246) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 8781397866791225835556) (lf 1409359877)) (node (lf 10773096719422698307588) (lf 126454307012636) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729259970569) (lf 954875276826345524) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805324288199) (lf 747672309497905160) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 6346382602072256233604) (lf 3359091) (lf 101166881472560) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 13422805064) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 7822338327135587500096) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 675616914483101708) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1220629) (lf 16643981323) (lf 8560262136579375169606) (lf 1220629)) (node (lf 11437512784544503578662) (lf 819749693805658152) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568218308758) (lf 112158642618444) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1007723) (lf 936836693355659284) (lf 1007723) (lf 1007723))) (node (node (lf 8117414155484147122316) (lf 981890277923356679) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926223028272) (lf 7822239236948668891180) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018337) (lf 5682227753418909384712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 114361558548502) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3375445) (lf 114361558663204) (lf 1105927)) (node (lf 1035927981061849222) (lf 1032232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044949476249747592) (lf 1117012562409111604) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 8560081958509419560968) (lf 1908841) (lf 1908841))) (node (node (lf 1302673) (lf 3416479) (lf 8191327243009885143088) (lf 1302673)) (node (lf 7449468967) (lf 14630600794) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 981890280339488832) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974947) (lf 8781370831999322030092) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 85770362912779) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 136347495333928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 8486511200076538052698) (lf 136904298930389) (lf 136904298930389)) (node (lf 14093884496544365527102) (lf 8560036929110215540756) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966595743) (lf 112157300195339) (lf 14966595743) (lf 14966595743)) (node (lf 141300197695649) (lf 7822338316140471222316) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709890896033) (lf 6124985639985762959368) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211559) (lf 720660607338283034) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205152083120300038) (lf 3162463) (lf 909828290939273254) (lf 9740205152083120300038)) (node (lf 1400875) (lf 13690830900) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 900819988146356278) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136355080093896) (lf 114358336651272) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288473613) (lf 10470088732) (lf 972888582535184458) (lf 3288473613)) (node (lf 4362477615) (lf 1035913683047612444) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 8486457146985404858440) (lf 46734814781461) (lf 46734814781461)) (node (lf 991349) (lf 7969786150348663422988) (lf 991349) (lf 991349))) (node (node (lf 10537361555) (lf 864785690750451719) (lf 10537361555) (lf 10537361555)) (node (lf 12013887643) (lf 1008918473160097832) (lf 12013887643) (lf 12013887643)) (node (lf 999920078253867210) (lf 1117019159479009382) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3383707) (lf 891794094777991188) (lf 3383707) (lf 3383707))) (node (node (lf 106113677910173) (lf 119855223881739) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 8486511174787770613804) (lf 15235375299) (lf 15235375299)) (node (lf 1892579) (lf 675614715459846152) (lf 1892579) (lf 1892579)) (node (lf 3211569) (lf 1044949473094860826) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 747685503637438496) (lf 548869)) (node (lf 123708011454609) (lf 1117015860944044043) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926090784102505085681668) (lf 1035922480751755308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709731) (lf 8191029983444245594120) (lf 15906709731) (lf 15906709731))) (node (node (lf 109960357789828) (lf 3375457) (lf 1071957877524906022) (lf 109960357789828)) (node (lf 11745468587) (lf 868404) (lf 11745468587) (lf 11745468587)) (node (lf 1495254455082893380) (lf 8265060179407863906358) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 109412288176133265261609034) (lf 936857583271591944) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 9731940489) (lf 1138728) (lf 1044953873154637912) (lf 9731940489)) (node (lf 4362477609) (lf 7527046286976412385308) (lf 4362477609) (lf 4362477609)) (node (lf 12544308434414017740820) (lf 9150566955237920948296) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147495) (lf 1044936278015803404) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 1116987274916986924) (lf 14698111123) (lf 14698111123)) (node (lf 104465551409306) (lf 1035944469373550632) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101305051) (lf 891787500862357512) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 936857584076898324) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3506497) (lf 936857584882204704) (lf 1335431)) (node (lf 12013838499) (lf 136348771008632) (lf 12013838499) (lf 12013838499)) (node (lf 15503843527) (lf 981890277923356724) (lf 15503843527) (lf 15503843527)) (node (lf 61029808136231) (lf 6493992579054663139336) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 3457387) (lf 7305703380186586021930) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 119859653066816) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 8486511180285328752694) (lf 6375989323) (lf 6375989323)) (node (lf 7449960551) (lf 6493920523659648335884) (lf 7449960551) (lf 7449960551))) (node (node (lf 5570224147) (lf 14630469643) (lf 114362765885508) (lf 5570224147)) (node (lf 12282388643) (lf 918820094346887196) (lf 12282388643) (lf 12282388643)) (node (lf 14564253847) (lf 8486484170782192386124) (lf 14564253847) (lf 14564253847)) (node (lf 141303956300009) (lf 6272586620770541846548) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 121506572230797) (lf 1035927978913873974) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732696719070564040734) (lf 819749693805723692) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364451359) (lf 1071953476190060592) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195157) (lf 720658408315027478) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 828759099465662500) (lf 4630618117)) (node (lf 56628540153895) (lf 426024) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035271) (lf 1117004865827602484) (lf 128107132035271) (lf 128107132035271)) (node (lf 127008828350631) (lf 8560036922513145774088) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 3375481) (lf 1071957878195994672) (lf 253969)) (node (lf 8707709974640019669132) (lf 13691076684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 918839885556187200) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449944113) (lf 693631312992616460) (lf 7449944113) (lf 7449944113))) (node (node (lf 46732801122309) (lf 774704907143184412) (lf 1071975472529522776) (lf 46732801122309)) (node (lf 101717107957927) (lf 1035922479140667432) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 9150566961834990714964) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105565) (lf 6272631656766815633428) (lf 2105565) (lf 2105565))) (node (node (lf 4228128799) (lf 105562176995392) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 9150404810258172526636) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556769312) (lf 6493884492663606050824) (lf 193520556769312) (lf 193520556769312)) (node (lf 3391773) (lf 114359276175382) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122439) (lf 3539285) (lf 114360215699492) (lf 1122439)) (node (lf 57727112241189) (lf 112161729380396) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829174317131) (lf 123153758814260) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500754985) (lf 909828288926007304) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695883) (lf 3359103) (lf 1071961177267748926) (lf 1695883)) (node (lf 16040468655) (lf 136354475212896) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 1035933474525855808) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 6494001588452941152268) (lf 811091) (lf 811091))) (node (node (lf 10256632915856606773254) (lf 105562176487464) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 1035927976698888232) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 9150621008329054142554) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 7305703368091958116372) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 1117009263874179083) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595480224) (lf 9150503889449974857772) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445746397716005191888) (lf 7305577260705321746440) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457321) (lf 828753601236353050) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 792721499911225376) (lf 548875)) (node (lf 8265006124671624773776) (lf 123154631475296) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630151028807) (lf 900819985864507444) (lf 56630151028807) (lf 56630151028807)) (node (lf 15839592674) (lf 7305604282303086018568) (lf 15839592674) (lf 15839592674))) (node (node (lf 221195) (lf 3490145) (lf 999890383050145830) (lf 221195)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 918834387998048310) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176132714901618730) (lf 7969903241739952013320) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 10805715081) (lf 1138740) (lf 114361960529982) (lf 10805715081)) (node (lf 106114751783085) (lf 954848888547082268) (lf 106114751783085) (lf 106114751783085)) (node (lf 120960776315090) (lf 1035937872572366920) (lf 120960776315090) (lf 120960776315090)) (node (lf 7986798647) (lf 114358605086732) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236557) (lf 119852807651339) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 1008926169741606952) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 666609718919331852) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 936859783100186644) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3195205) (lf 972891879459455008) (lf 1597579)) (node (lf 15235080355) (lf 100066027552796) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 918844280247222324) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214755541699262988326) (lf 936838891573641224) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 95118293082253) (lf 3375473) (lf 1044936280029069354) (lf 95118293082253)) (node (lf 130303739125901) (lf 136352327729216) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 1035927976967716918) (lf 7449862223) (lf 7449862223)) (node (lf 8523735087) (lf 7305577262904345001996) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 15436144742) (lf 127557308317764) (lf 14161191059)) (node (lf 1387172460461703204) (lf 9150566931048665137180) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16577716423) (lf 1008918473831350348) (lf 16577716423) (lf 16577716423)) (node (lf 136904835801273) (lf 7969687075554907602964) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506840682637) (lf 1116992772206690358) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691372719) (lf 981879282806980652) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195727) (lf 118761215402072) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162391) (lf 6493992586751244533782) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 7453277329477995986980) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 13690830888) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128106595147913) (lf 1035944469373550644) (lf 128106595147913) (lf 128106595147913)) (node (lf 135805189808295) (lf 7305676339897124077576) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385031) (lf 3473785) (lf 972874282441408560) (lf 385031)) (node (lf 3288719399) (lf 123159530176596) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 954868681233039424) (lf 123709085556881) (lf 123709085556881)) (node (lf 202317522370608) (lf 6051252709085342334988) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 117108525670533) (lf 954848891969896476) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 100059182432296) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 9150593983432754987092) (lf 15101272277) (lf 15101272277)) (node (lf 1810621) (lf 936838892378947604) (lf 1810621) (lf 1810621))) (node (node (lf 6375596059) (lf 1035937874518523976) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744817) (lf 864785693569187884) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025179345) (lf 936825697433911304) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522845) (lf 7969885235038023893014) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3342681) (lf 828755801064947750) (lf 1122313)) (node (lf 26940786647049) (lf 126455380754476) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455107) (lf 8456585268) (lf 113813212455107) (lf 113813212455107)) (node (lf 7047028777) (lf 1044936277747367944) (lf 7047028777) (lf 7047028777))) (node (node (lf 1433759) (lf 3473791) (lf 127555697705028) (lf 1433759)) (node (lf 12819226791) (lf 15436071014) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 7822338331533634011208) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 8560036924712169029644) (lf 2023651) (lf 2023651))) (node (node (lf 819742003734659206) (lf 9329000488) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 1116998268757737512) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844702937114) (lf 1117012562812010586) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3252619) (lf 8560081965106489327636) (lf 3252619) (lf 3252619))) (node (node (lf 35736342749213) (lf 119853881704455) (lf 35736342749213) (lf 35736342749213)) (node (lf 4765294659) (lf 954857686116761644) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397715736690848) (lf 8559955857719852957704) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3309867) (lf 972878684917268506) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 909828290536620064) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 126453166358630) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 1008906378532012084) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15839592612) (lf 828750301493461000) (lf 15839592612) (lf 15839592612))) (node (node (lf 1269899) (lf 3408231) (lf 8191246172719034187814) (lf 1269899)) (node (lf 24741897609229) (lf 123157516910646) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 954863183674900534) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742765) (lf 1071971069651173384) (lf 7315742765) (lf 7315742765))) (node (node (lf 14027071633) (lf 13422878792) (lf 7969885257028256448574) (lf 14027071633)) (node (lf 97318457409680) (lf 8486322014807327686684) (lf 97318457409680) (lf 97318457409680)) (node (lf 120960776315028) (lf 1117002667207360584) (lf 120960776315028) (lf 120960776315028)) (node (lf 2023655) (lf 7969885229540465754124) (lf 2023655) (lf 2023655))) (node (node (lf 1279039888305635340) (lf 136348502523956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356211759) (lf 119855223881768) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832803997) (lf 1044916485665652756) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 8781623037976501747732) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 828753601907441700) (lf 7158066364012550996100)) (node (lf 29139809902627) (lf 116558702215196) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729259986953) (lf 109958276907060) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726957799) (lf 6272640657369000624136) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112710479093893) (lf 3482023) (lf 936857585553293354) (lf 112710479093893)) (node (lf 103915728511117) (lf 126457259802696) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 1116992771602710582) (lf 16040730831) (lf 16040730831)) (node (lf 69826438291535) (lf 8191020978444014092300) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013756563) (lf 1138794) (lf 1044949476047650886) (lf 12013756563)) (node (lf 1499191) (lf 1116978477548781596) (lf 1499191) (lf 1499191)) (node (lf 1108007568621060246) (lf 9150621000632472748108) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1121531562716496056) (lf 828750302298767380) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8117288054694580748428) (lf 100064014286859) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 864796144030826654) (lf 94566456131628) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967070879) (lf 1071984262918291560) (lf 14967070879) (lf 14967070879)) (node (lf 3293463) (lf 828759098526138390) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3440973) (lf 8781442902787499622436) (lf 11074117765)) (node (lf 127005875364007) (lf 15435874344) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906121) (lf 1008926169741606964) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076843046387410583718) (lf 7453277314084833198088) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 8191246178216592326704) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 14228111444) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 8486484164185122619456) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958563) (lf 720652910756888588) (lf 958563) (lf 958563))) (node (node (lf 116558232961156) (lf 85769020735499) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642742935) (lf 119852807651368) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 1117009263874359380) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529118) (lf 7305658332095684329492) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805829787) (lf 109959619084299) (lf 10805829787) (lf 10805829787)) (node (lf 106115557105825) (lf 8265042159511796252716) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490593) (lf 5682263782215928414216) (lf 141302345490593) (lf 141302345490593)) (node (lf 3277089) (lf 6125039693076896153626) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205138888510980100) (lf 3473755) (lf 855785095410728998) (lf 9740205138888510980100)) (node (lf 10920940892388331929636) (lf 12214255668) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8043708269824413548682) (lf 7822320307239519846454) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638257865) (lf 8781505937789120135176) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 85771235328007) (lf 1044943977549987910) (lf 1187857)) (node (lf 1450033) (lf 819740897712603164) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 918844283602698312) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 8560054939110678544396) (lf 1859763) (lf 1859763))) (node (node (lf 10404368998033136959498) (lf 9060728872) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12684976283) (lf 109958276907048) (lf 12684976283) (lf 12684976283)) (node (lf 122610245066955) (lf 1117015860944126048) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 1044936278552674324) (lf 3449251) (lf 3449251))) (node (node (lf 10625612834976808796176) (lf 1117012562409111563) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161600707) (lf 981879283881033772) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 6124994647185017716744) (lf 6913024067) (lf 6913024067)) (node (lf 3440941) (lf 936857584479551514) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 891800691847757856) (lf 1335429)) (node (lf 3422871587) (lf 8456585223) (lf 3422871587) (lf 3422871587)) (node (lf 127007486189767) (lf 100064014286900) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616103) (lf 7969714090555602108424) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 42334217707533) (lf 3228009) (lf 1071971071664439334) (lf 42334217707533)) (node (lf 11068532859376786292748) (lf 12214845494) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1062970472097464460) (lf 8486484158687564480566) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941709) (lf 5903624713299868942348) (lf 1941709) (lf 1941709))) (node (node (lf 1543675923) (lf 14228185172) (lf 972886377069330500) (lf 1543675923)) (node (lf 3691421747) (lf 7527172387765978988572) (lf 3691421747) (lf 3691421747)) (node (lf 14967054535) (lf 954875278302806092) (lf 14967054535) (lf 14967054535)) (node (lf 13872496543863466164312) (lf 675621312529612820) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521223397517) (lf 8456142859) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216672815) (lf 126450951569448) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 101166881923120) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 693636810550755350) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 6494019616045590200356) (lf 2483101701)) (node (lf 11611185315) (lf 10469851164) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745161) (lf 981896874993221684) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805324288167) (lf 7305658325498614562824) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7526974222789667537028) (lf 3391859) (lf 891813893100847152) (lf 7526974222789667537028)) (node (lf 6936768500368374268044) (lf 116561923440716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972615) (lf 8043699256020504772672) (lf 14966972615) (lf 14966972615)) (node (lf 16040706222) (lf 6051225687487578062860) (lf 16040706222) (lf 16040706222))) (node (node (lf 29139004465171) (lf 16644137080) (lf 999913480042299466) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 900814488306286632) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1117004866230616140) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 7969714097152671875092) (lf 1007707) (lf 1007707))) (node (node (lf 8117414157133615890572) (lf 1035933476472012864) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 175926223028256) (lf 8043600165833586163756) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556818520) (lf 5903588682303826657288) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244315) (lf 1044936278686892054) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3391829) (lf 972878685588357156) (lf 73735)) (node (lf 1035927981531652230) (lf 11543150636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044953874296258696) (lf 119855223881780) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8121032807) (lf 8781442887394336833544) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433745) (lf 3441021) (lf 8781623053369664536624) (lf 1433745)) (node (lf 7449600047) (lf 136354072559706) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 8486511185782886891584) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 6493992581253686394892) (lf 974931) (lf 974931))) (node (node (lf 10256632915856606773254) (lf 94567060045864) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 8456142888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026697) (lf 1008926170412744794) (lf 136903762026697) (lf 136903762026697)) (node (lf 17249018081) (lf 6494019607249497178132) (lf 17249018081) (lf 17249018081))) (node (node (lf 10671579287) (lf 112158642372619) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 8043699245025388494892) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345441489) (lf 6493920521460625080328) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227943) (lf 7305631313796454940698) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110510650499205) (lf 3211615) (lf 114361558679590) (lf 110510650499205)) (node (lf 58826892337187) (lf 14227767348) (lf 58826892337187) (lf 58826892337187)) (node (lf 981897982089117834) (lf 9150485880549023481910) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030211084363) (lf 972852292208853000) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 2214731785) (lf 10469212171) (lf 1044946176573243466) (lf 2214731785)) (node (lf 35737416605737) (lf 85769020833820) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972254741) (lf 954873079279550536) (lf 48933972254741) (lf 48933972254741)) (node (lf 958549) (lf 8560081960708442816524) (lf 958549) (lf 958549))) (node (node (lf 120407060603027) (lf 864785695515344940) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466222563498) (lf 112157300195368) (lf 104466222563498) (lf 104466222563498)) (node (lf 999920078253867162) (lf 126452293779558) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178761) (lf 114359141957652) (lf 3178761) (lf 3178761))) (node (node (lf 123705863954589) (lf 1035951068926492768) (lf 123705863954589) (lf 123705863954589)) (node (lf 1017928978064261315) (lf 1008900881645305900) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1859779) (lf 7305586267904576503816) (lf 1859779) (lf 1859779)) (node (lf 3244337) (lf 1071971070859132954) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p41225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b8e3aa83a4903322b440c52e1851e0c4a96fd26f0f7d496600b80d724b21daa96ec8830fdd4b6e07984da9063231441852d9825248f2420c81d10814b5e1e383188fb71f6c06b52d580ae0aac969c22504851e663cc80d6a4b7035c92d8172a5a34a5c0fb52638446498a967c05f01f2028c03b92cd8f061e3a917c06b245d0a060488280a5571bf495552cb85fe0f0a964c11507b24af2963c05f01fe07140fb815f258b49bc3ea52c38cea1cca910c06700a24882960c11506314afe3f788830f254af61718318a577167c8f25287812a042c1599286a5732a1c95bcad3028a28fa95ac2e304b14ace39092b18e86232446e88daa55f20243f3c8b70fcd1dee3bd8864a45f0b8c91744dd89ba1702956c2350c214aae3828720a55323ac439c8dd10e54a9e33a8610a54b111c26b52a3860e0ef2465c8cd11951e7e3cf80d690bf237442f52a18a9e1442919c10924654a7e25b86be91cf23a447392148f4f1e9c46b8780a53b12dc07a4775820e1dd294dc2f30d7d4a661118242a47b01a40f2923c8d6f018c3ce87e101ae1adc12847e991aa1fa28e8c05323a11f7e46287dea52f1f543c1c8c50f054a2e031826925154a560308160a52701840b35291822e1784108528f8e020cbc9098720a51b0144041528b807a01d23c6c8d70f1945de376874322ee22f23adc77d0eb54a2637e877d24294a1e02b80bca50b235c3f5526ba4d61f7a93ec06324f949a60e1818f01ae02943edc79711aa1e2a3bac095009e02f23b9c84101ae1dd43d047698fb61f8c3b487730efe20fc93452838f36035a3b7c0d70f2e1e6c3b4876f0efe20ec934d26900f14a06462883aa4ff1f8c441883ea4fb0874126527b8352082293cc3f3083149de03a800302bd49d6029919aa4e701440405271813612c407a526da4da035a937c8c50f6549b63d9926b918a1e6a0b3c0d70f361dbc3d9816690031dcc4005269800e104a919c095035248ca3d7c8d50f5d494e0309252a4cf018401f80ff24cb01d491ac0d7246a1dfa931c2ef00d60d2c12c47c1915a1f02923d2470fb549860e5815ea4bf0bbc1b0525d91aa1f6a3dec8d70f7920de46a8836a4b71ef492cc8d70f3121363e088ad1099495e3e881f8a4ab040c0fb80d7246a1f42929c12324a3035c3cd876f0f660582927c10701014936094816e8f6b1ed445687e0a497057c03a92498f5e491e46a877ea48b1f4c921c8d70f4d46d604d91b4a4831dcc3f1523f91d6228e46e88a2a47b0d340b7523b85ca042c18b52398fc6035c3b9879ea46f0874125523591aa1e5a919c055017948c603582ef245f088c12c408780ce021a916c06b05de088c12d48b58d9a1de63bc88b4a4571c143ac9161a2c21c7a914c021006a090a913c70b244b1d643bec8e70efa236646c8742a447044418b5221821e02028b1c70522c547962a3866b23c9487e2ca850ea43b154c39a521b845a08bc37d477b8ef6234290cc0b10941485e38386650e3d48563829202a4272324402c8dd10091dde465877710460ef2902c7430b86481446d52118e2a1d841b38734a41f209c1df520da36e00da905c70d0eb5482640f880f91d2203a903c5bf10be481646e8888a4071cec3ad4807900e0efc3bb8822a403239c4748802a3ff0cc48dcc7432372201a391c6fd0e45230646086ec90c3233443051fd90ba21c64748870a3f721c447488c6a3f308142f851f787020e0c195828ca3eb233440351f38b3202c410181baa3e308c4176828ca3df0e443a851ed85d20a328f5c5950d3e12628f4c73b0eae1b2c8f3c8e711d222ba8f2c71f23c716fc26ec8cb119a222a269c4d301c213728f0c60f23bf1d2c28751dd8e1a0e6419e51db844e08941c251d987020e148ebc099044a0bac14651d58a6214ac09d51d380ce044404051cf8e8e1d3c2c791cea3a3019c22b8086a39f083410581db07c5473609681508a770fd429d51cb813612e41fa847ea39304a40a851c787160e128e2c0dd01c216e28e1c7130e6d205646a8814a3830e3c3a8408380ce043c04151bf907a46f645687b48c7b10a4319c6330c7a1bea8ddc0e701da00da8dcc8cd11bd46de11382290df546d625d847ea3671c4c39851b18e5e158a8d7c067022e114c04151ad898603d28d5c6ef0dea14da8d4c7610e71469e08791a583b2082a8d1c10f2343019c040487d91aa21f28cfc12902a546762c884a08427036c074820e841b084c06e820ca337019c22a8084a3331a8c3a851978baa465625a84daa327019c0888084a32304548c7c3d90631463617386c08a77026c25c84768a6b14ec37885348bcb17942ee8750a317174c2e58750a31312d426d80dd0b7117360ee820904161d8c2e68750a30712cc8c1518783ba175425a85b8a30b019c25984490851460e22484daa3031d0c1de88db11ba20828bfc59907261d428bec5990ea145ee39f84690d2a15ac8bcc74310e245de47488d8a2eb1cfc34a84690d1545ce39f869d22e30a748b7c7430ff222dc470516d8d4645ae2c88750a2d31cfc2348570a2cf19348a944c98992134407a51658dfa1c1439d86570cb6197435291638e421d648b0c8c722bf23a4473515d827206228adc6fd0ce2151c39251598dfa1c24391515789da13bc01b51558d360c0c369515384560ba413051518d32121a8a7c3030d360a7238fc6fd0e3d) (q (ReplayFast.packedGroup 6 0x1d0a161c4c101e90afe161874d057d4d968de9294a6c71ebc93053618f0601f29afc7af02c14d769379294a6b71d0c9acc829077d4d0603a924924c14cc617983b6a64701d4987c77f25f31ebc94a52f5865e0cf44078802a5e71df43ab52ed80a24682967c8db2513223c2df527f822e135293cc85b11b549ce3c18074a4d713842028500a4d304a4979526780aa06a499143638e360d721adc35b0de60d8a91cd27f08251e6e035879a8fb702343ed522b80c648e2905c06324d51d6e39d875a8d6f0b7435b51cf81f649a231ec06d0c79458e04992f88ed301943b448e9838a499a2d5c4af0b552396253927891c71cec94448e1811a4b3a46fc73b22c523762cb91ce91af07149a048d580da4cc20b0c1c502c123360e292ec918b023498748c380b2090a460c73b245522de39d920a80f3017c03c407580be01d203dc05f00f501de02f807680fb017c03e468f8e7a1a3a345c73d0d151a3639e868c8d131cf434446878e7a1a1a2b7c73f0add15ae39f856a82e7023c0b9424b80c6092a053c08d014d02a604680a8850702441414175811e05d20bbc08f02ed105603284148827019420940a3811a028a236c09308d9104603284108833019420c441780ca105a128c06304a10936031824c849f018c127416380c2058a0b2c06102c9057e030815e88d7024c23540a5811a0292199c70106650cc63808330866b1c0419a45058dfe1412284c6ff0a11141e37f85068a071bfc281432f8e020cba142c09105091c8637e87208eaf1cec3ab45718e7e15c22b6c73f0ad91c9637e87248a031bfc28047598e761d623aec73b0eb922b60349272914f23344604899919a2262421c8cd108520464668810913f2374461485591ba21523fac8dd0fe91f1e46e87c68edb23143b64891918a227a435c8c510d51f6646287d88f5323143d4484791aa4bd23b3c8d50ecd20ae46a8846905320ac414480d905620323fdc82b0ff51f3e41587ce911f22444474879912221e2432c89110c9216e448885a8f9b22443e64105916e0412450c8b7114d226e45b889a90b322dc42c4845916e21123b8c8e90ee1225647488a0910b23a444a481d903a2212437c81d10dd20d640e8834910322b4440486d915a21b23ebc8ad0fad1dae46b876a905f235c417474391ca1d0a46dc8e30e85230e46d8742917b23843a147a391be1d0a376c8c30dd91dc645e86ec820b1e8c08240178ee2005a3b6c76d002d1dae3b580168ecf1d9c00b52d181fe017c968523780c648da930c12300c249829a9c1c326a54ad603592b4a43b1c4c90e51f1813247c28f6c09923d9473602c91cca307044c8c15197822e465a23bc09b08ed031604a80c481830254060516780d6459a12cc06b04b111e604d847888fb026c23e426180d6098212ec06b04b9096e035825a84bf01ac12f428d81320a32214c06d085105be034816e8113019c04440bf812a02fa05ec0950179030e04a80c2810b019c042515d812e45720c4c0970311464e0299192a4eb044c93a515380d6454a9abc2f325394b469688074a6ab0764926c06924994d4e0478121031a05ca9a8c8090ff322dc3fc528b82024a2a9a7c4970bc94d3634f8750a647042404a80bf017a082499186a3071e0b02991c109012a02fc05e820b04121a8c15d876322d506de03481d902dd06d60db874f0369220e35182c08ffb15648d947ef85a2040c1dd830c8fd70a0c3f587ef11ae220c3fe8793061a028c1dc9322a2db1d8c1c7916ca697037c3605327839a018c9935349804a00cc2145347a4de205a9a2c5b9103713c42c143e99106206a1f0c3e90e920f82428c81d10a11eee46a87baa687023407e8299008a028a9a0c11f02bd4cfe163810b06314cf604b81e3265d1e7603581d9069e05ba06bc0d70f3a22b444085a8a3a7014c8e9533b85da1b0a99cc06700a602122b4c56922ed4c9e0919326a66f19848f453358f3a035a927c04f00ce493a999c05323454cc608c84b301e94cbe08c92fb896a03d2040c027003e02023edc7db014d1ece17383188f5722b43d5479b80be035c02f879b118a1ecc97d815ea62712f4989532d877607da995c1d10fc54ca60489292a64f0ce40af5325906e1dfa45dc8bb105620a41e1532383160822990c48109ad4b1696281faa4d749ac06b523785aa48da98fc11926354c7641c884991ae212298dc09905c203d223dc09b08f51e5e02f80d70f2e23543bf8079000a48e241dc0d70f2e1e6c46a88c50efe20ec03b8007082111fe04d847ea63301ac17180f4a62f1e0446b882f08114c5607080f3062d4c4e17886be8fc70ce43f15309a61211fa988c82d08114c3e01d80a6a61b038418c530b8f061fb297cc101094a4be2981d30301ad4c2601480f4a60f12f435f530585da1afa981c79b0f0601e2980c5e109b51e863d080d68b571d542d543a78eaa0e9a97fc28f062d058602f8160a5fb03740778316a5f70cdc12c52f984ea10dc3b7c05f0edd4bde3b98416a5eb1e5c06b5239a472093245fc8dd117e1bb2979c05902a14bc602f8265007e01d2977c0f101de1afa3ffc7830ffd4bb607f8269059e1f8a975c05f008210f403b52e9838203740778755074a0ee418c52e781e203bc925c63b0d851f8e02f927711061f8c1258011000a492a93bc05f0f0e1edc93b526ba4d6093a972c05f02c9) (ReplayFast.packedGroup 6 0x1ac491355138e920cac118c6fb04620e12a88c22304b5543ea498393017d543608a83d90625542e25483f30c4e1062a84c627082d541e23c847f0b16514aa82c093094e211aa81c2752109540616d81d5250553fe07e81031b7d53f602a94fb82160a9c06054f98e161d62a7bc11503b603d2a7ac3d9062953ce1708316a9e312cc26b54ef91ce231aa76c4e10ad953ae20d8036a9bf01a4a6f486f90de0dbaa74d2b122b1539e1819180a9cb50ec34454e38d9a53863bc88ce90df1c4c0ed886e9ee33da47b886851ebd503ea07841090df08442ab875f29c115362a6886f0f1153861b48734a9bf01b429a5425822e04247594343a84a105a19dc33b0dc20d0a95fc293257d537602c8156a57f028c95f8280a9b71a1423654d9911e236a9bec04b26f9535e04c82eb01e9535627f85488f4f10ec27f87a700ed534e08f81231d391e9e3d3814aa9a3125c26c54cf8ed61e02928c06124a14c2e9858280a99b087414054cb83964d743df8172a993180c38c86faa98f0b3410c829105055316256861d0825530e07980e104b6007c042549d89725272936c1c524da0592a60c689297f0e5413e837ea97b21e4478887711421aa434386dd0ead0c6e08580c0862b0c6c06f8314a97747d441154b987520c941bf54b78b3202ec0df54b1a9620faaa5ac6ab0cc61b32a59c6ab23d152c69d585f0a95f1d843a8415b8b1e143a0aac15b003a0552a56c6a90eb152ae3e38888a95319ec3fe54a7a8ea143aa52c2eb076d528e275850ea9431bfc45e549f821a1362a4ec3f50851526e3e78198a9331a843a854978e0222f2a4ac8bd0ef21b4aa49c10d0181524639886ef0c21523e18f880d065d523643288daa917167c2e045118b1213ac28852a189d24a82a38c69328e152262758514a90f1a643d1543d8d3250f2a42c1810379520e38d853ca9031c6c1af547f89d2144aa3ec7630bcd51ee2ce8756a8f30c7c1cc833ea8ef22f4450868ca8eb1bd4307547389d21442a38c6a90d1551be10283e4a8db0e541c0546b912a214aa34c8890b7d15be2cf856ea8cf023c049943509c2519643a946390c2140aa30c8c90e45517e2c5934ca8bb232c28186df0e45516e34c8488a8b3053c28a53f98c024fe2a2bc4eb0af951560c0945389e215faa28c09301221a4c345420387161d420ffc20303fe03d2a27c303053d51360a28198a897228445e5449872a0efaa23c7430db61c8aa22d2b10e3d510e4389434a883216443b543f844a0a32a1ec093011a1222a1dc8cb114950e69588722832f023c04681f3032d50de43a88cb0e4550d62708570a86721643e5543180c620fc940924125060034126542f812612a4423542d812a042407a542b803a090a9cfc58b0b051bb6316889b0dd93fc60fb939f01453e767ce81cb28553e76a168f9d03a63fc2a16c1d1039a07547d153b7822e4edaa15c1cf039a3f0aa14c78d1071509e2099425a64a01e2a11c1dd022e4bea472c06111ca46fc0af54218f5e1e2aa0fc1930145507616883bb0741506e020810104ea10f403c541985a20eec3cf83e90741505e07e8483008e029aa0ac0fd0906011c3ed54138b2606faa08c0410862104ca07d32500ed432e86790d50876432a867c431086a433a789cf1d0c4e3c4aa06c04f017d502e1739409896e1af2a03c131036d50162da84f10af9500e351849e8af315e48ae45ef81c2037c35f45e98bde1d1c2f4540185ca0c5a9ffc0a3273e07e29fec1df02dd4fee37d91b727f317fc01b53f783a20ce40af53f589e2161c2d6857ca7df0c5c07984d6a4f704549f7927aa7e7178c3a853f188a6022289fc119062d192689f84ab2265190e32186490df54fbe08a92330352015415c80bf02b616541eb53ed8b2e1d429f5c4cb01090fde1fc83f70df54fa691981a900aa0ae49f4525b81220b5c92d5247a48e0932993c339264e1ed412553e983660adc2f283d704194f9e17283c727b10f7e0d793e707af0f7c1eb8750a7cf06b42f28319063603cc05d84d8a7cb12cc21453e382ae165c0dd53e189d2143a9b6c2b926d94f7e0279287056603042cc81b907220c6a9eec2e5022a0f3418953db842e4bc4923824aa7b3046418c53d780d2079407a53d58baa08429e9c8c327a300c40a853cf87a61d429e6c07727974b3405253c983ce05ba9e3c01d2341495e3d79256a75f0edc1c693aea78b0b9c18953c385ce0c5a9e0c44901094efe0778208a77b0b6494153bb81e613529dcc56502ed4ede2ea820ea76b0ae43a853b38b2a1d429d8c3b7275f0c941c253ad875a03d29d5c2e503d24cba9d4c1e923594e9e2a893a589d2487a9d1c3ef08214d5e0f2806926ad4e860fc80a5273f1e343e9539d89864de21acc337049d0d4e1ac83530df546b617991aca7371ea43c75399a52e07e29cbc03b00e9466e089919aa72b1dfc3d79368a7274a543da8250a7234a549c7d1bd002d0aee15e82bb0ea106ce08681b3092a02fa9c6c6090df54e2e1e58750a71318e4360535fa6be1dfa9c3c33706d54e1612693838fca210420a5381908e495a9bfc5cf09b54df627f814aa6f7476c121537985e61b029bbd29525be05d297cd2f90f494dd601382428fd704041668091052600ec3f55373a48e48da9b8c0bf269e083a9b7c5e504214db624b80c0a6d7079492653698396048c94a53679052))) (q (ReplayFast.packedGroup 6 0x5944461836d06e2183419b838f0ea20f6c1ee84db21263f3481388cd21a5594607680db00da136c834564d885603b406d964d2c0e10ac39496390ac65914304836d2c9f0c94ace564d89b6419ab23c2db0fc5581eb038435086210ac07680db09b644aab03c7292c9a591c2a3854114262794b05899714461c0c38d89af2aa2581c40156478856591ab26c42b0e52591cb25c5470a822794b24c7172c15591e07680db00da592ab22c42b2c8a591c21e9648ac97136c89a564981da036c03684db2239591e21580ed01b601b426d9136ac8b10ac07680db086210dc26d912eac7758ec5094659900a0cd232ac6590dde1952b20c42b01da036c036964109b63e1ab21c59528e55906215963f886257747bf563d81d2036c108563ba3c61c92b1cc42b01da036c03684db2c6f43c4b1ac43121d558ce21595dca73706c405e4fdf83264e6a764cec91fbe064476c4ec983260634764563189d258be2ca8514ac5b1c143ab562b84ca240a15bc2b7062558a619c82db24d9589e35180bb094158963b98418ac470fcc23552538396494ab10c0eb01d20f141db561f919220141974e099b7e37646dc818f1bad36feb0f8dbf03223822b0fc193031a36f29cdc0a52736052aa67d4cf00ed587600a8005284d5806b0e9600abef0e34afb561d8ab2245ab0dc041262e01dab0cc82f0f01585e2ac9600ac2b1dfc41b8410ac271c541b39572ac231c4c3995411860e0f0a839c3ef282140e6036806b00ce38fc81c826f20e5583e18389a0ac1303b4074806d00d25822b06c7132c1701b403484e90a71582629c84f10b7143769ec90dcabe3240caf889108e531ca4b00d4df01da03a403680690b721c4c2788538abf71d84a945289804a00640ab47298e5214fc495894112271c2cb0447298e5219d449747298e5257ec48987132ae5244e488892b128214fc4898399251222daafdc06b00d21c5419283608e5324ac4a0853f0e52580448895fb2bc224bc385928924055806b008940ac1316fc4439607a2be58163558756ac031c34b009603a5121d5ab00c06d00d61a9432c86ab125d4a2694488f0abf701ac03495faabff0ef4afec82911e539761318e5cabf70e54afcc32506c952de1c994b6abef16340c081b8abeb47d444555f38c423772af8c247125d57be07580db063157b61c483e6abd716343a84f6f9ede377c1368f50abd309a41329046abcf005420c55e584d2240aaf1c6a10c2d5786036806b2bbf17f432b505b80da019c732826520b5577607680db09b5576e22b8088abb3468400f8258a83b071ca0e55d7a4920592aeac2cf24551da63b4824caba70e2c1c055d187de10b420855cf85ba0932ae6c15702a2572e2cb850eab93013cad655c7804200a4017803522ae144aae2d1bb085113062608428ab871904a8855c181e2038410855bf81c24d2a95fc2d301fa4a0a3e1c2930f8605cc0018011257d1f0e3e187c125ba1e441408005014556f605e80c122fb0e348be55bb8ace05da1d3c1d505be0e9a95fc2cd257d56e61e483d506fd56de27983fd0df556d62bd853aab670b5412855b183a2057aad7c1cb024606349bb55ad820e0212ad5c5550bce537c26455a9914221daa5cc3892971569e47e891f028a2432ad2c06b04b600b407a55a387121d42ad0c7070e3d567e34e8486ab3b13a4acdc71b0df547063b191c0ab33014404355978dbe1b84aa1559589e215f4a4e853cab271b84390558f8d26167cac786e70dbe1a1cac8d23f0ead563e2cf8693297a49e2ac6c7050e3d562e3a6874b037606e402a80c0aacf17f4ab35589917a216424655878e3614ca93cc59f0ad5454693c9150ab0b1a9c2fa8686ab070e4c35180bb058956061cc83beaaff38ec83c843120f555f6837907d0d0a421aabdca150cc625d2abcc7610ff955de2fe84210cad55be380956eaaeb1c44ab9c7610e6555c635082c6aadf1e8c8fa832eaadb1b8c2815247a48e01e27dbcfb720e20ce485d556b8a8e50e2ab4d0af1e0e0a4c86255678cee183aab2c70f0bea45daab1c5592a51558601682588b8353642e0555f8aae54a2aaed15f0eb1556e04a802b0036025c0ab81bcaab3223c2e35557831e171a794cf371e52063c7545555866220344698722a8bb04f4a2e5553812a026435082c48ab7156c2875551863e0cc2aa2c391012a025caa2554d84760c7caa6832ea543163c950554f9e62063c750549ba9361d0aaa6c80d11a6551aaa5c7091e6b1bf4aa54ed39196551a761c0991d863b4c0c781911e693b4e761809501323a940c68ed2aa974ac4aa355498a9e17c2aa3c66d0e4155162c982050375517637e854311b61e8c432945caa7b138428149238136025c2c4953c921f240448781451245550e2819541866254fe4068866a7c70254015801b012e4f8c0da553d89d6160aa9dc01b005a090a318c6310df53f6645e8f278ef21b2a45ac8b511793b0e04a8099012e3b0c7ec81931e4d54e6162953781ca036418c55358bfa1beaa99d44b0d1154c645e87790d9d5476406951caa5f23448ac552d8b3e15b2966c03b00ee4b34462552b8ef6140aa94c7130e69549e07280d9062d54963bc88bca8c7518c3d15523a91a1402a90c73f113d547e3a783eaaa3b234c3904edb83223b6aa8dc2e90456096aa8cd2eb2a2f49240af551585c65442913c73b0d2e) (q (ReplayFast.packedGroup 6 0xcd2835c5e12bb940be379853ca053408c732843b21d1408e21a842d1cc51dee3bd85009fa703347c4c59d29bd3a4e390897fa4260cc23b8c10104d20b3c2e9c84724a21dfc001807484f343c421a91008443088488f843f2245088621d843d2279033607587711d2609e42e980cd086210d44bf82211f1244048c885f09f1310ac218843512fe174c07680eb01b643b49ec8f8909ad25fe89885cb2255088611087711d2609e4066897f086a10c403580690356408c8768fc9211a433c07f81c5119a09a416787e3066e58848884f11843a48aa74bc025003257d24bfc5d312d210d4218842b01da03ac06d806b00d20174013875122623f2484690cf0baa3a5c08082cf2046135c89481c509021a8c24b84a5051a3c444bf90b492d310d4218912a819b3a4c13c806d019a25a47e7c43b223925a6036913486e70b5493e40cd84f23a4c03683730ee208844b485d5205203fc035909521e6172c2e980cd01d6009c88f80411f9e4bc403a906b04d2230c86586a12c761d427e7c06900da3f3c2ea9029038a03fc035909501d603a43c287d703f60ee49ec90d5119a0eec19b83b7222d0dce13c806d08760dcc8744fc584ca4f6a1b9c27908761dc41108e9312d217542e585d3019a10ac07680eb01b601b426b901f06e6432c9ec8f8987a6466418b437380da01a47e281c501fe01ac84480db01da135c4668269066e0ce4886837307720f140fd87510faa125c3c193971e190dce036806b21120b3c06d80ed09ae120407580e900ba009c998912506e61d4474b86a3092e446c1468f0d095242cc4bfc03b1f110dce036838b06e6257c4bf90b305263c327c5c025003205424b8c2f704d240e24b4c06d227610ec89045d381d601b43b1896912e23e2c2e993d921ad3e2e03695ef21a525c63b180eb086a25c42e995ef21b125c686e914292d301ac4b48431086a25c4898876301d603a403485d70ba640bc7e988cd066e0ce41db911892e342842e9909a92d301b40358f8b12e2425c2e989689f1743d42e990f092e30b3c134915b02021d7c3b1806d12e23e2c9c388cc92e310fc995875f12ee38c44b8515b80da01a47e885d31f993e2e89d85d7205109e6749806d00ce09e474380671d22019c740c42d1cf938c6a7792aa8357009400c81ab02a109e63b88e9329be01b403580670ba609e47328e3b1cd610ccaaf894112761c149558545118e247c8af96490eae189c4974279885603b406d84d70ee20884749827929bd257e06d8019273509e6af084810baa174c2e5842b01d6036c036806900ce01740138e811d12381470f8e311cfe071402682790ea23a5c35184971d1e0c5c1468dd1094a396c8ad80fb1f161f6a13cc0671c6201ac72280eb004a0064b1d8e5b04c609e44b3830312be57d61c9815084f3009400c82789d0357842e985cb01d601b40338e811c5657d48c5960d1caa58ee1e993d8ac1b01ac03680671c7e098c48155f580ce01b4715806b1c7e03ac06d80270d46125c18b828d1b9a39547c5826312bd3a062158067085a10cc74095f52699581e13195d4abeb1d34093838d004a0064b068158abc3009400c80270d3e230c8c5839302b2056e274815aa2b701ac03382cf059a38da4bfc97f060e257a889d51d2aa1434634991b89f170a4c14c8e249f130a4c3ed4f8381d6036c18b4f8183023df619283809d2f03b406d849109ad3a4e1108e5d0ee13a3689685e1204939762a792889c27444c9f390d09bdb1a7c26b4deb885619f2509c6e1066126be19c911492d301b403590928ee303344954221844201b47c3806700da08846f38f8b2c66173c7c4843b1ef90886110842b2c7e088421884351f063dfc2e78f808443019c6f68067044210b46f2422180ce37ac11085cf1bd108860338968843f088410f877092d358cc6f4488b907a4a048de928300164a52066c5bb2c0e10ac07680db00da019c06684db1d0d09e61c88150819b581c39480cd111614fc2a384330a82592c4f28a132c16265c38d89af12e20cd412388090fce09e2445d60708561ca472e89691c26189c44549698d4a01b4035865d0c3a1954509867112d1397621580ed01d6036c03384db0d7e3a5a723c42f1cf938beb2687509c2703b406d806b00ce136c721488b8d4a1ca4b0380cd085603b406d806d00d6019c44584db1d2638bc748867d0a42182432d488b8d4a1ca4036806b0caa58ea2e2c93b0e46485c3928703125e1974af040cd8e5203342e2853f0a8e15044f2960b132e1c6c4d785c32bea55422e2c5c51116232c481915b12750336b03842b01da036c26d80cc9b1717f43084d898dea1bbc29c46299cba391a066c72901da03ac03580671c86033474885472c96284c311c6270d823a5a066c0671d2608d421587290a7e39f41f7804d085e3a5447a80cd1cb20494093c67d0bfa1852092c0eb01b61a8418b40cd80d2019c70181c500d6390c10b8d891b16098c08180cd059e01743cc95d50ed618a43118125024e1dc4463871f1275033603580671c860b3c0348e0301da03a402e80cd081e12941268e8d0fba1dac0918e132c5715ec2dc5607885601acb03964108625774b15908aa39f023c8e7564d82a259161c88370ac8303b406d806d00d6136cb159092ac0f5904b03842b0e5258e42b1850d2c8a03b406d806d00d601a4013964d0862) (ReplayFast.packedGroup 6 0x1b42158ff31d2e10ec7fc41a780da019c066842b01d6036c0348e651bfe047c0d38e890426386c0e2929524de1f541ee8e870bb2387407d81031b9a395474b8f85219e0ada70ec5d90b76019c03680691bfe07140fc8e1d03263a5c6e643dd80ce01b421583dc93cb064c4f24e0f812208743b549e581f60292109c06d00ce10ac10983ddabba3a1a109c06d00ce069c74485e11c41069e033806d034e13fc73c41a780ce01b429f813d01d200944f28e731b9a084c7078189034e51cc48f421380ce01b409e89e51ce6373429f80db00323e2c05f80bd1fa63f7c351806d00d214d41c5875107ba175c1094fdf80da019c24a8e869fa7019c0368e1b031a23f27c5c53f027a247c7abc59728e539ce033806d00d237fc08f8e731c1e072c97c8f209ce7010c033806d00d237fc08f806b1c7e03ac07480250312062c0a587a50f521ebc3c793f7252a39cc06381c506f6028c70d8e4f051e0a4ca868e5493cb14fc03680690a2214d42ce85ad0e5227864f0854713c93c860218191029539763d487be9c43019c0368e869c3b019c03680691bfe071408f806b1c7e38740fc87d50fa649bc3de93f71ce60dd49a98e0e9c3b01b403381931b9a383606d8019031637ae1c580bc92bf064c9d047db890602923cac04301f63f7a0d5c6f50a29033621580ed01b606ac26d80cc8c4758c42b1444189d21452066c44100ce39a422080cd00da019c74385059c8e3a52066c0cd0b3a01a42208f571fa606ac215806d0e5e46c428590dc835711047e980cd00da019c28287950fb606ac70d85e11d0d06ae03381ab1c32178473e41ab80ce06ac2f08dd9085e37ac71041ab87de12ac72e80ed01d603a4033805d1eae380c70e81d30356257c6e791911cb2383442084190c32188a706c08d059e03f43d0495fa4f648cc15792668fb71e542208fd300ce385c2f08e688f2b14142208fd3019a10ac036806703921f6c6f08e651cc612ac1f78e690bb223e43ca8dc912be3a5a3cac79501da036c033805d011a03ec02387a105b60b5426b8e611c9a1204052818f06f6383247cc06700da399425580ed01d6210420c86190c4e1b0473847db8a0a11047e980cd00da019c72e88f91cf21f6c6f34e978bbe3e143a847db80da019c2158e870bbe1f6c6e68f850ea2257e74b895e8fb7019c0368e870bbe072421580fb008e1f6c79087508fb703b407580db00da019c02e802709ae12043518491051a3a1472784a705aa1f6c14983171ca93e1607680db092e135a47cc0cd0b3a07b47e984411cba23e42158dec9ef701b403587170cad397601280190bb2163c2c981531ead380e03480671c0523e62208fd311f21d442ef8e5d1eaf019c6f44ded8e8a1d2c6f685ec9c5f53843654de5885601a40338e030bb2177c71748f991f2019c2178de51e433e2c790928891f3019c7ab88f90e9e1d3400c80270e5e090c8e083709ecf0cdc0b24f578e9a10ac7ab872f024d3d5e03388f99cba37ba324d0cf27b114162208fd300d6019c72e8ddc88833f4c066859d085601b40358505088210f4324907b1eae23e484c4e2f9bda1d42324c441008210f42828fd3019a1674215806d0c92444488b85bb0bb217842ef902b039238bc7b987511f1603fc00c802703160e4c7c2824320b538be2ef85d900da009400c8e2f1f1a1d4494481511e431574b224e2f81fe177c2ec85bb01d601b40348e2f1e421d441c58f7b27b23d9c1348f85031642d27bdd0cf078a3d9c8868f7aa16b01b406d8019017a3abc0348f21216a03fc07593d91ece09a47c287e3031e3dec1ba8f2c9c5f1cbc01280191c5d40ae0368f3b202a23e48155117ac664446220843d0a0a3f4c066859d085601b48788f8711f244da886c339119906ae0d593f29f0b4e6403a48f98e5e01b403480250032055c285867d0fd71c5c29e46498a0a10ac03680270fd6192410e82171bda42dc7c290688fd701b46f68f868c931414066859d085603b40368069005204946f68fcd21a644340e9810104d21fac47c86192baa1a7c25384790c9137b607680db1bd944363a587450b3a01b4034805d1f9a434c2f681d311ea24ac3b885a1128143d614c80a68fd703b407580e901b601b40148019004e1a7c35084d708f21af414680c1226644e485b87eb1e293e1615688c28fd71a143f5444180da14140359089088209b44814f1f8bfa183a220c50500da3f4c874853f2246110439788451276233c39245059f0a10dc21880cd1fa610ac07680db00da3c7c87a963709b612ac28250f5819a10ac7e98431086e3e1478f84ab01da036c28284db1efe10c421b80ed01b610ac0668fd309563e1478f850509b644bc6f5c59d21ea37aa282c1d30a7e16ec2ab854f1276247c39288c910be141427284e1252a16a440e87b8a1eb01b403487170a7a142c9444f1f81da036c034802500323f1c78f84db0b22177c0a8838d26993e16218842b1f0a03b406d84d71efd3e16066859d1f0a10c47e9842b00da01a487a90eb0e5e44342b1850b0a7a1c5c6f5c72f1bd5443672e8fd2a1eb03b406d90f49f0b10dc2188fd3085603b406d8f85225e43d672e84d4a1bb14f438d836ca1af01a403381c903a637ca86ad5ef219f0f6c9e750b580d601b47ab82cf05b63d9c7bd90b3878e57ba315c6ab0c55428603680690dea1bbc29e5097901a)))) (q (q (ReplayFast.packedGroup 6 0x36f41bb8dc492a7023c04980db00ce00640d2950f092638424a7c19301f63fc23bdc0ed01d6036c9ec812509b637b418b4729838a047c394926f0faa07e40fd819307724f6477c42bb8b76071407f80eb01b60064394926f237a1f543c281f903f64bc40c583b9017a0c6415d904a8e5308849fb8e128493069c21b843102ce14fc10980cd01d20094897872f049216642c5859503123fd4ad7818d12b2253c207c72509c21dea124c1a7086201ac84581c501fe033401e811f01da0174014840f0b1a11dc8938093094a0fcc0b092510f621ee43b5884104921062207c1670426069c2188437225e1cbc035908b038a03fc29f80cd01b6017400c80bf1e1e02340c9895312b21c94468888f0b7e12acb148771221e42cc8664167834e059c21a84312256103c0668167034e10c401e8435023e04f4035805d0e5223d47c48969254216b448f8941124a1bfc270873b0a022174438856b0ada12941f981cb252a1ec43dc87bd0ed6210420c870b043e4d4c80549af832606347664969834e10d421891308e5326bc207c42b01da036c26d816712d2069a0b3c1a700ce059c2168e7d019a059c0d3813d081e26bc21580ed01b6135403680690a6a590c2ce872913c215042a28a04881f10b408f80671c32071494a87b10f721e34420840f085a10ac07680eb00d6019c71e8dcb125e189c3608e829b9703b406d80670c32106426b800707e612044f28e7b0926372a207c06900da01ac207892f2c921c5c48f85390a8a1bd449d86750cad059e066811f034e019c6f58e1f038a059c20784a51d2224bc94a8e8f2c921ec448f878d1cfe1014025891913ca124c6e8416780ce03346f588f51c3e01ac7228213034e059c19c8e751c1e019c7484e0f838a01ac0338e45023e4f9c72d82cf11af040c928416791ea0714033806b1c8a047c07580db00ba235c3d88e2102ce03ec0818dd11cb639fc1f7804b1c1e394415383169c4301ac0338e45059e0b6c72d90b31ce937ae0338deb1d2138761e185c7111e209a47cc6f906c9084e03382131cd2019c109806b1c76069c8118e631cd60fbc70e87b92c66173c47c8e6c9c3b069c03382130856408c735906b00ce084c06680691bf6047c70b81c52529084e10980731205084e0369637019a084c0d38431086a10ac07680eb01b601ac876907925e24a2c82c90bd062e4f6415a84db1bdb17648e0479387a2568a2f1c1c504f3047c94a422183a64a52109c77f0f5e069c2188435019a01a487690eb1f76047cb1c85e102c2404a0d3c1a700da0884109842b20d643c20d3c1a700da0884109842b04f226bcaee45db8532028a1eec1d302bd088610981a700da10ac1ee822120d623121eec213034e033409e842b01d2036c0368ded0f260f748d8820b0883165c22043dd834e01b41098ded0f2603a406d85db0bc60f743a883d5071a0822200c69d113d0f760d382130802240c30683dc9c370c0c1e14ded885641ac6f5d633135f1754a6f48c5a23a10f489b47ed856238323c9cfcf226910061ec95ee856f06b43a84213834e03340368213202a0adc80884011f060ae43c980db003202fc036842b01da43542c984d5204d1e4e7c182b900da435424a9026880301b40348fa9023e01ac804803d00ba3b6404680f90f261fb43c780a3014a0a3c706900325e2085c3c084010ed51fb603680691f52047c035900924de4fdc80e93e7204d1e4e0368ed901f201a47d4811f00d6402401e80eb01b63b243f6901d03a20b6c19c93f70fc61edc13283e920060e841dc8313051e0a943c9900c8fdb03ac06d806d078e0dec80692e10f2701ac0369009043a0b5407c808d00ba0a043f692dd0eda1e4c46284018802407a15bc1a7042601b403595e52011084e10982b7034e0334036806b00d2424c7e690d312e3047c4b842b7856e084c0d380cd00da01ac03490f121263f3408f95ef07720f1c4d792c6856f084c0d380cd01fe036c036806b00d200640c58193031a424c7e68f151fee071405e828f056e4a1c1539069216e4bc410b82d526150ade034806d1f9a01ac84990d3056e4a2c13487e30efe44543f4837b299a42da4b8d35f25150ade03682cf05b60b54864837b214d069606d8019034a37aa109c06d00d2084c0e281c3038e3e847e0837504260714034806d03923f44066813d085658cc8c585cb056e3e140df88fc842710ac07680db0426136a1eec97100da40e4132904c8427069c06680ff007a04f406d80191bda1f543c1807507ba084c70e950f11fa03ac06d806d0032009ca5b83170486386a70ec78300da01ac0348e1d1f6a047c9ae4e1d842604f421580ed01b64a2c32488fd09ae03ac06d806d296e0c5c86546498bb23a5a1eec0cd027a0f74a0982b711f90f760d380cd01fe00f43ea87830fa61e3421580ed01b60f7432493210149386e4b8903925e24132706c01926e937fe07580db219e0c4a324c74f0e9a01b4075806b1e023bac94586491df50f7607580db00da01ac0c98eeb25160e241c583dc9bdb16ec0d380cd01fe03ac06d806d03f207ec0c983b904263b2415b838b06ea3c241dd83dd86263bea15bc0e90316009403680cd034e084c76481890b0e064c21582b71e1a10ec78b85cf1bd90ade8c587510bbe537a109c18d031603a406d8025003202fc2c884931c1a084c9fa81888427) (q (ReplayFast.packedGroup 6 0x5542813c89f11924aaa812c06124d928ee0a28a3aa0471cf4a3b50218e76227c464958ca03f1cec80ec7051e6940562a085431a254046a3886932895403e1839494a01b1c4c37d500b85c20c62804c7170cf9400e0a29002a00f50eca3850038a1254fc19a4ff983e606527fbc1f30b8e52ac0ca4ff5825605627f9c1d7041d3fc64508f149fc7140c7efc6eb06613f4e37f814529353f4639d870528713f3e95887249e7b3cf489685bd20413f360ef853c9f9715042a18c389f271cec39e8c6e9e7b13fc7c985bd1e793f260f989e08f870b443e14fc781f64ffa7e1c1cd24b53f0608593de819b040c066462b8e1618aa7ddc10f01113ee604692be9f6b018ca804fb381fe07e2472c1d311c93eb616d93269c331bdc70c48f5812a23d2790c1211e41011602290f49c8f10dc7234fab8d52563a7d4c1cf2b753e9e08694d09f4b1a4ca5e4fa3895a54227d0c11929e13e7e17294f69f37048ca654f8b8086507a7c4c2d7050116ae0ea85aa91c300ec47048df8dfa237a2adc58f0ab53a362c68e8c8d77162435d4e13845a384a2e2c1e30b893e160f1896893cb010c4f24f838b32589a78bc2e723213c5634995849e1f0404a7f4f0d873222da784c1e926613bee086950e9df31634a2a4eeb82624ff276dc1dd276d3b66086936c86eb18d41ba4ecd8ebe557a2bcc1e30af106ce02a81b29caf395c0608ebd803e008414680f308f13a5e31387689d1f1b9c2b84e8d83021602744c1811d0715fc73fc6f9070939ee2a893e09caf037c070828d006a11e2716c4c305da03d24cac9951c5a09a4827499584c6099472b4961932a258273cc73b0e7e27f273ac6f306fd26564ca89349ce71a844c14e51827a0cd235dc1810d7526563488e511329396e43885709cab088c12c4e518e7a1c04049808d1c4322f442c8488932b1c04348809301221a7c4ee873d289651c44ef497b864a0d724b0c9950d4225ec1808960932b2654350897b0d22024c0468091053e1fcc44a9471133d387e171825e907720ec000800f281d38661c08387071647c2709c34704b9383e111825c9c1b1bdc32b4e078da653843924e0582021da2701c6f906c13806924807690df0f244374dff80a64a626fec3ef082937e608680c29bef0a443f74df5897a4cea3b4d61d0ed137ce2618df183d216e26f5c21d2b65379687f910b0d0a42ba6ddc69b17dd346668c869d17d52dd651b8a330a8a29024d7c9af1db63f8a4b8c9711a221a9c68a49718d561aa4687495f8e3217f432849198cbe19b45ba48f580ce041c8d6484d8f6a0592422c04f08aa56b240ec4532b911dee10b82db04951ca6083940c8d7713ac2bf46b98c0a00da324c70522c21d5a2edc3b707120e122e8c6390981172611591ec8b8b12ecb1544fd826248f2207c7170ca10dde35c80f30d750dd637786f524360aee171825a84934b7c0bb42138222576a0d3c31f22ed069649585432c0224ea092c6272b9d0176034805d024a069c0d2843508623f220d2c06900ce38142168dfc82cf16640df405d80ba04940d3963302cd03360c985da80bb049410981a7019a10ac12482bb086206943a6805c834b00f42e785e10b7601a407680db0c923e9c7e58ebd01fe0724990895e80bb173c2f0806900ba06940e181c703923e8c1ba8fc2834b01a47d581cf03aa3e6c1ba8fa480bb10c42f080691f4e10c42e7842b00d601a402e80ff06ee3f2c7d98ebd09561dec0d28fb91f3e0b3c945808f24690dde07f803d0bb216ec034806b032607e49ff87d5051e1e0c03a8dff1c1a0ddc134826f1f590dde21880691f710aee12485cf0bc201a40338125034e03346f98e0721ae0aec4a984fd06ee103c6dd44fd895601a403380db0032543c0d28dfd0902124c6f883ef1c0204840c6856708d621340ba440f80d2019c0928249034e17842e78e0721ae12ac6f980cd0856010c07d819300ce01a40358df700ba1dec6fc82cf0f321e342ed80a31bea0a3c70642bb8e9a3792124c1a7024a059e0348e0308623f1a092c1a702ce13f421882bb0492049481085d11d1a074c20741258492059c10981a709fa10c421b82bb225e1cbc035908b019a07144b8840f219a44b409285c9140909260b38213034e13f42188437057644bc39780cd0a7e04f421585630b8a13a44688515111e092470742bb82ce10ac835842b01da036c26d80cd09fa23d40d3843102ce047c109842b01d601ac2dd85df0b9e176442281c501fe103c847897105761ca2207c5bb019a13f40d384370862059c29f811f027a12ac11092a10f72155c48f881d1276103c2d4484580d60174812900703a612ac3bd8771201d14160cf80be89fb059c10981a7019a10ac27e88450a0a158a422c13d01d2036c0338025003213a428a85970b2a162410588fd031202fc6df45058856019c39795dd0a0913f60b384fd0aae24ea27ec1670a7e19ac39288cf108a231c066813d2542247c37e88f5023e069c035806700ba110c1f7804b080a13f448c869f12821c147098e431bd6254a709c73b22be087c00b91bd04424fdc9014e1189c21402707c53f0b8e24aa6f6d55911a137ae066838d2b4d374610b96069b9716649a64dbd827a4a82502d0cf06e12786a6c85c692d315ec0c449538bb2254a46bc1c511ad2566121861492a7177c3a84377811e0234048806712a6) (ReplayFast.packedGroup 6 0x5a861ca838294271bf43d191f50a1e145429f813d14265432b4fc53f27c15a7626e8722ad3704f4aa85699980608ec5ce5069aa1a1e8c3709068ad2f1bbc38186150e4608d489656958e0a1c1c69c53fba42a4feab49c0a1033204f428a520f8f9a483ab48c32507660dfab0ecd7b2c3a35caa36c1f32b0148562c484eb00b21452476c59f10ea23b42b7921502e251b2b47c701291d5a361cc9180ad170bfc8c0523f8d62587491f94f8ad130c9438a86faa1a7434c14656878de6195ab42c697113d5a0e380889ead031ddc390567f8e7a35446918d551a021a5438385472a1959f619283868ca31c5c3d188cb28721c8429f865d0ca214cab3dc73f287148662cc9218a4671cec37f8bf724662ffab3cc73b0dfe34bc9198d28a1a71804869560d8136119446488d310e620a4a1a83bd02e25832b3bc46526d959d604d84651ada31bc6c18d79167235fc67685430e0e4c9c391813d1192234c4398829286a05c40dc944923ed59a64069668ace71bfc9b69288accb096432b565d89c21cf437f85f50d621c2cb0e965d114a23ac45396650eb1596e43888952cb559762fa84e10e7a1bfc43988a3117e50d4b2e868eace31ac43858756acdf10142a0966d89c2548aa30c31f117e5182b35d1f52cd31b84197566791b2460443887550ad559961ca831d06fd598e079803505194afe0f992bea4fb2fdc93e8bfeacbb09f4b2e56618e7a1bfc6b78c0d1af6345c27086970a82518ab2fc755230159760b8831d070940be0c4902eacb7587462c912518c140be8178382aa8355042845659864a52e41d4871506ce17241ae56578e2a0d9c1ae5655910a231ab29c2350c2d51260f694489123224494156518e761c14a86564dabfe4f3ab25c38d0b1606042bf86f50df2476430a56498dee4762b22c53f236559062789586ac7f1c6ca9a55238dfe548ab1dc3950eb553fea7f9158ac731bfc6c18d770e76563a97cd2f9066558de04e819aab1f563c3a1563383e62a0ab15cc670d623182b14c0570189589e35293ceac430c7c1974e898b1a0e347445097a12e1d0ab0fc389295d58762fa86b10d0d2eae34b8695175558361ca91f6a91f523c3a1560787120c941d48380ac0b150cb00c145264d57d602e89a2abdf015c05f55e5863e56829adc1f326b557861cc935aabbb0bdc16055db8a864c9aae7c4b10bcd4c9eacb93269f9b14fcac34e758a7e561c7e68533076e39d2ad9c4f129054afe1cc92beab5f0bdc16255ad8e7a312460f869529d1484e909871eab4308d4197558f8f9e56167fc817128a5557e27c81870afd44463899110aab312c423c55439016203443287430dc6141aa87cfdf0a0d54363809438a2771a5489d54c9864a53229d8c3f5097211e29acd61f255523ce9ac88f2a05f06249d84fcda05e3f32a84cc9107323522a80c325076a0dfa817c1e103ca40bc1c24fcd86fe0e0c3798fcca9ff0c7cb0f54f78bfa53c638b86faa9df1654258850f09da13ac23f54d98962136aa68c09b299b455c28754cb829a00da460cc6d18de230463454bd88fe12c425054bb83e628faa2cc59528b152ae1c794aea93704ac0a8548d80ba27524dcc05d137151de0938616a8cb1bf43808996a8ab1c4c8e592110a6614d427984f508fe50ee078816ea86f23c48f8541f82260212a07c0330042055aa06d5a118d54ffe2a18724970b51c45c28ed39da62292668ccd11992334c9ef8fab19954ff609e8330a7ef19bc36553f3863e0cca9dbc4cd01e900a601493b6a7bf1d7c3a846518dea194293dd27b18c94f6e44a88aea79f1c341cc8758a76f03b423f539b87fa11fa9ccc7170cb54e1e38985329d1f3a3c36b86d90d1a56a42b84e8f91b2408c4388e8ea6eb0ff430751ed989647b4628536d8e0a150ca1b9124a6cf197c8f890a7a14e23b2684c5430a8a34229afc65f2b414d7637a86ef0a654d36335871e91831aac32f88c0a6770d7c998c1df02620622995c54328714c9e3918fe39192201442f8fe2a5f31bac28152e18a7e550a96fc2350c294b1e08b84daa57f201caa852a98e76409a94cd1430a054a2e4648720a513360c6b5873b246549f689284e10a8651928f6d1ed18a949ee62e8fab18e149b64648724a4cf227c3d188c923ea284c39051998cea17f48cc4f1f8cea3c7a92dd48d0a0d48ce8bc9124a3fb228c45886caa3f7167c89292a923e146c633a91b0a3e31c2cb0251b1ac2646c28f6cfab189946c612c8654a35b1c4c2ac8532a3331c4432851618d56339a8adc6ab1aa545268fa8334a2870514521513d87f600cc389853d2b6e0c940b7513b8bea408a899c16f0a7944c62cf9148a25b196446451299b0635b459c85430e4a13840a2952aa24f33846758ccf19da443c66c512589c249e2887c4e124f21c148875115828a4452891c037065a448627a86faa23f1384a1a91fd0a01446e0a28b2ca2330514518511789ea04ea88ac1f32aa252ec1e151118a7e14ca887d1fb0e410f069b383c0a1eb03bc10850dd8d4e355286bd4ef0e451a3e2fa86b10d1d434e1128614a1931aa446050b7899a1282815c145205525fe4bf9158a16b51c435488a111de1d62859c2410c29429e46592aaa133155422d508f828a1d0c811880d0dd20cc2835c73b202141a68fa8330a0b71bf437f8c52a0b31aaca7c503983ae03d2815c7a323ea))) (q (ReplayFast.packedGroup 6 0x360cb0f8b39028a162c3808ced03e6563c0aa820d1b2133ae2378e7520562b942c5869f09ce33ac1c494af15e133ae572846f1cea40ac2c584e7224e1c0439d889f1162236c3e68ceb256e44a4a2981711fbd44a634f8f1f16162c74ade8b3299d72cdc67581452c71449e34f858b0e0235646ab873b11b61f34893961f199d449ea29817116564adc7fc502b9cea11bc23291cb205611ec23e8be501c203c425884bd0066008405e815923f6449cb3a96791ab235b494c8d82a24f11ec079847d006a0a341fe8033096203c45f291cb0e021c749fd902f0e9a449c3078d590cba44a28fdcd4d17fe2cc4697814501423aca815c4650d3e4e1c8158dbb2cce47ec34d8bf71812167c8928f1f10f250dc60251fb9b761a6c585814524f940ae34f938723961c0423284e7246647ec9449659253235b45968ca10e7640aa94cc70108ca1cfc27087a311b221844389455224a14fc94c51fb9ab2355c8fd8f1f06ed48ce380967b25123c7c9198af2acf735646ab8f1f2465139e38084e71ab259deb028b38a70f1c042328d4d1abe2ffc6bc8b310e7e1a6c3d188d923ea21c4a1a8171028a4e1caa89607195142e632e86129ceb3be4237846523962b9473a90b908f611f45f280f1097a59d4b3b96798e0247ecb3c873b11b24a248a888710ec2101489294a91a0947ee39d87010efa47eab3ad1cb08ca59d4b3bd13d1b0559d6380873b11b2457c8fd9289233248ca8fdcd572332443a85ccae5071a1a7c2cc8751217236ec8fd87612ce71a6c60451fbacce47ec3b256678d36302a8fdcf1f08ca1a6c5fb91fb180942e623290b90ec2355c6b596731b0542e68e5870108ca1d9478f92331ab235b46058ced1afe1cfc46c889f10e222c4a1a8171217246b468a960d8cc24552919c7010e76236444f915f10e222c48879233224a359466c95bd8d56557e18186cea21f351450c8d529ceb11bc5728e75221e4fee8e5870108f611f45f280f3096200d414694b92d824fec6ac8d6d0a8659ea9fdc701224f3f44954853f0a86151c32e845919fd443e232910f1b761a6c5fb96771815443e38084e71ab235b42a1873f11b250e443896c289cf1a7c9548fd10cbe139c2a195671aa539d6237838d15ca472c380910f0e96166423d847d17ca03cc1fd83fd21a6183c73a865d1fa2449c605510f88de443c1c68ae50e3a472c38087650ea21a4434f847b08fa03cc25e803507fa0a3473a965118161c748e5838d0316449c32e8fd11ab2103cb3a51278e3a11948938303255235646b685432c1a1c92887c71d15ca0e3423286f50df20fec23f847d01e612c434f90d30ea2183c1bf87650cba0f3c1e583a92d824fec5f78bf7221e302a9fdc72121822324180887317122e4c8928ba4a70f1c0434d873f113e22c42708ce10606599c36751dbad3606e285cc6f50df20fec8ec847d1fef1a7c30a4fdf9ff22ab2687cb2516721cec8a8446f88de1aec2c484eb0afe343c0b887010a1e3f7c7fb85531b053fde5f2873b11b61f3485c8ac72d2629c27efc46f0b1213ac287853f0a2a04f435d857f1a1e3f7c0b8869f23b6360c59c8ff72c3e33b28edc46f08e213ac2c4850f0d7615fc687955f0136476c34d93faa3b713ac2c4850f0e761a7c28a813d02e21c0446d87cd23b6066404e84a1274e4e1c9fdc55318114e1e2c484eb0a2a04f426d80db270e197430786170dee1bbc9fd53878e021e8c8fa949505320cd28edc50f2173154c59b4fdf8b1213acb5e8d76973708ec5cd4d0f88de343c7e1c69b14e1343e2c484eb2d7d139e32e866b0cbe183c2fe8d0e88df11bc8e584652d8e3f7c23d847d01e6128c258803507f6139c9c38d6a89cf0a3438084e717cb1a6434d8be489cf4e1c2734a198b3e47c2273c73f11b6216c46c88711812286469d8d830b3e49e42b7848921721b7c273809f01423f0c3ad4fdfad8e472c7ef96c51ad53f7e2ca91cb23b6145409e95bd0d363f7aaded38718113f7e8e58fdf270e360a7efc73f0e02236443887a323ea11947ef9278a3b7165434f80292396026c23284df0de21bd437c84ed0c2a183c23f80f301c212c425e90d30942015c05e91572b7a0e3411191db06fe196c0b881a1072a15c428b88790e5623c46c190591af95b1e6bb91cb2d8b13a49c356c38dbe5b042b881712c0d5b06382870919695afe28a850f027a14fc834446f88de5afc23e803500420fec1fe89590e96544ab5fc69f0b2a0e2427485150a1e04f429f912d2d2f165428a869f0dee18041fe96a908fe04ac07884b12d560622237c46f08f611f407980f1006a00cc1fd83fd051a5afca89c5150a1e04f429f912d0d2241a683486db0dca5552896c615225a183a237c69f0b2a11bc23f83fb07fa145428786150c1e04f429f912d846a1974896446f8d3e165425884a108de0384014809b09d21454287813d00aa14fcb4b95bd017a05340d09513006d4d6618f869f0c2a183c11a865d26b15afe3a78597205d44b68968724a70f154c9c356bd8aa6143ab5dcca319b60e646b74e5b8e7a236472d96b4ad73167c78656b78dd60c7c93c8cb69ae748fc6b956b59ace48fc6b756b38b920dfab58c17123ed5abe0d09630ad5b1cf43d156ab8b2a12840d08514ad530e141c082eb051941a637e9068ad4f1bf4a1c56a58de60e02b51d07f04d239a2a22c6fd2889) (q (ReplayFast.packedGroup 6 0xc7c5be91b184760cba8d6c6010bfa57127e6cae51f9a19448d686930e761c042cb838d117a2364450915f10e245d45eb8d30a2eb1aa423491751cea1a1c13e83950dce0e0c0b89168998333049e78c86a35b1c0434f8597093e1a4c39d838d0d525abc45e87790d961974896c60f2c92185a888c4b706ee352c26d4ff1812a165cb0394b90342434c28a828b22ad3f7e28b85150e5651d27e6c6931c413d0e39d846920d622f446c827d1142457c1bf83951ce938862cb8d4389d25afa668d4e325552e6e5cd832e9923165c5ebc4e92d792e16355865f0d95284e8af967091571c8c390853f0cba529a328c38d0136284c25d85c50b7211be07781e923ed0f061e0846514263be42378beb17da3eac5f8446f87821a5c509873d0e0211948e58b850ca211bc45e88a11e2a35543888bd688df472c34b838d0e7a1c0423291290d5222ac6068cc90ec22f24237847b006a03cc25e91b1117a3fc46a14c0d99220c0ca84964c9157472c19296590e2a33245eb8d43115656dc23746518782284c8e586970e7a1c042328c0d1a92356c45e87a311b2228446588711e2a35542fe871719a2326c38487210ca219747e64cd188ca0c9437d95b709be11bc2b88bc902e2581c3b24c0d8782284c5c28697071a1c0423291291a8e1aa460685fd19a233e433b8d4b08de00d40108dff8486184a6a5c69f2acd33463358f42981b350c32f92a897931a7c8be4b858d2e0e3438084651aa21aa45e4869f0b322e14a57871d19a20c0c6068c93279e0e64aff4c0d8d3e11941c685990e3a52bc6688d5123961c544558d4b17af17f433a8fde91570c94181869f0d521a5c1c684651e2a48fc45588a3072a1fec458837f0d9a09f432e9653229d2f263548d410e7a026c232847b1a3603cc45e88d91142457c43886871cea1b9c1ca96b122d12e166a88d4f0d521a5c1c687010d3e16643a88765170a324c18f8bc91a96559c67d866b25562324467880511461de4197947105221b325e4c73d28963c525c2c705297209f45c24a138d76472cb628bd70d7600a48e58597071a0f042328a13181a37fc7108bc9063e1c24888847b08fa03c401a803300420feca68853f0e4605bc46488a31e2a1fac60351118d3e444430a860f046a197439088c9100a0ccc09e96309bff30343b287510d3e11f41fd83fd2a25284e5eb8a130d7600a42cb838d078237fc5fc87050d261aa4896847d006a0084a68853f0e46233c2a8877917aa19ac365512d8d521a4c34f91110c1e19747a14dff88ca3eaa5ebc6bb23965b141e08a1317ae1a5c35d873d0e0237fc45e87431142203435d91cb0b2e119478a912d08f611f4078803307f6145409e816f2aa21fac658512d871a1a7c8888615046a588465884e90e2e51648934dff8d2e165c1c6873d0e02119445e874311421de440691290d5241ac6ff868708fa17cc37483fb0a2a04f419982350522184c32e86cca2531cf446c8871117a22842cf856f24f205c437386df0d1a1d6c13e96a09bff1aa42cb838d0d3e444430a860f046a197427496310a1e04f429f8dff063e0ccc79388089bff44b46514bd78d76472cb628e210b2e0e343b287510d3e11f41fe964e94271aec8e583c11426300c5eb96c518012f5e8e591290cba19ac32f8bd717fa17f4ab386130d3e11ec25884bd08ba37fc32a51298d521a4c7a1ce2f2555284e35d83c1142638848e586972d8a1c0439e8743101a165c7a18d7b195a1c2418f9439066214fc09e85169e871cf438088d910e2457c3a1880d117a22842cb838d08ca3fe418f91291e8544c69fe8514a2530c7c34f91112b4218527fccff91939449e8db82429c4352e4710847b2cc611f2888c6f52d2d388634f85972c0e52e486980df01e611fc1fd83fd0a1e5aac307845109b5284e35d80292396165c1c686931c4211f401a802129a2154c5094e218d3e38843a84ff98d5251c473a868704fa0e54373838302e215c27efd1991f9b4c4c32b4a138e7a1c043a1880d0eca284c3a8831f0d3e3d0e198847d027a0fec28a4a138e7a1c0445e88a108ca1d943a8869f08fa0fec509961d299232aa3fbd1490fed39d635486870dba1d62710d6c50ec9364639d873f1ad9343e8a787f9104a0ef2675c13d03da06e259bccb317462cae11d962096431c24a8648578e7e59b22bacced19b2458489844e7913e20841e1446f9df211f21e0ce7508de1c04232902b15ca139c9d88be5165633ac1e08c0b1672360c69e81451c42215c42c8861117a1b8c28184f122210f065f293b10e02119439d87a311b647d442d83c10aea05147a1965916424544710840517b213c48d64b21aaa2322a2bacb37164a343c3b0840529522c821e0c7010e76227c45888db111e216c3e687a323ea4ec42328d91028a3f7c0f995511ff256140cd81710e9e15d41e08bc51f9a555a1e0c701060602841e08c8b1efb0e547be4fdf979e38846624f43981234ec710c0a1091136465858b1d166e0c0c36786a50d5646645994ceb8e0211942a1965118162ce469e81450142122442b885910c255b445e4b2b97ca2fbc6ac8d1f16561cec0508e2089cf2b948158e7508de162c34f84e71b76599c675869b18123c7c1bb8c050d56587c5858145179e07cc0aa820d1e8533ae6dd85430d36580458544e7a056162c34f8ae51cea11bc273912719d6) (ReplayFast.packedGroup 6 0xf062e283c0816302c419fc17d02f2060404b86010bfe46ecb1d95568163598c1d483ab02f2060404b85990d3e18541219231004e00d4a2a80b1034203d4888833f084e4e6219fc65d0cfa1074262869f0b3212642e284651792598c1e8837b030214841c688c10a7e14d40ae833f23da3cf46308c5718ce318c349965c867f171423283a9072a06040b8902b07823cf4349833f1ae635ea19fcdff0e42232446388731146203ca1a897f067e3272460c465072a06040b88521132623048f6927b281a43244648c5f10e650d24c9c5c508ca598c1d48395030205c4380902b0782264c98996b509c2396a4c9cdff1325444634f9111260e1262b31c7651791594e37b86012d5153260ab94c8ac971c1c6354fcb9ac213846a745078a0e353a618cc31187231942a08c529863592c7e585471861592e61a854518995926649854518f5580e5738abb0a822b52affd5ff0a86151c55955ff956a1514567446f81c611baad6c4710931567e34f964a922f017448b52bb812e008cac75233aaaa0dfa834c097005a5aa2804c117243100a606d80289bff1c1438487071961264e38f88c910e650d48648ae0805303b401484db093126464c989912aad2676637859f18b5265e37e889e91cf17d435386888ca31cfc39e8c5a8c932ebc62d8c2718b20c0c35390da8a4319442cb838d201213ac49186bb0302143c28a859d0b0614fc0a6814f17ae14842a88d432d521bdc19288e717ca265c324865d1bfd19264ce8c391876192461b499d933a41a46388c1d0d521c348f450698c9241a460f499d98da5b048f2499798ca57fcad648e7ad5211ccaaa899d11ce265a804cc910ca2165c274850f0a7e1544804959f24664aecb0195ff0cd630ec61788ab18654aee5f292bb2b5948ce274838d064a1c6cb278d432466025cb5452bb97ca4aec7178a8aa5775b0461b8c6f2576316aad6cc6318ce38be3548e2ea9a31bf4ad650098b2e13a428a869f29a2183c30a814f20120cac12154d18b2e13a428a814f29a2008c91950098b2e13a4287855120121bea919c59709d214540a7814d0c0217fc91991bb01d258ee2dc90a0ac730e34b5481b9037a007c10080c0a9930e34a64838103b606e25a8c66b0cda2d42b01c66b186d57fe3358c34ab3f31b462e8c4708d249ea7e7c6fd1f9d19263548648ab1b1a74622540dab1a5032ac7c38107060264aaa5585812e02641c1556d81b2038c10893e2aaaf0e34aaa803702fa5aa2600cc011ac15556195832d006d544e3008232aa130e348fb838301be395ca7cc2110375534634f85970bfe48cc04a9454a3ff1c048ff543ba39611eca1d853ca9971cf4a7354c9837206f40848210a97b1cfc39e8d6aa94f1cfc39e8ca0a88f234ca2354598dca1b84a865455a97a127aa25c49f021a136aa1bc30307794e1e170828ca48b2f945ff8d5f19c20c0c39f91809fe3052c92281f892ff1ba418f86870d4e329a328c7010b2e0e3432884eb0d7606042c18bd70a1e145429f85210aa204f40a6814f1a865aa418e83251fe227ec9c3897f1b061cf48ff497f93f61194491948d006e11cca1b873d12fd41a638491e492ff41a44bf8c8ea86f5b04aaa53879af625fc6564ff18e761944275859703021aec28a838d0a1e14846a1813d0a7e2f5c2ce93871fe24fea9fec6a90e1a580a9fdd3130e024b3a7f8d6a9063a3fc2473d6a90dee1a7c239860f006e1974075958d23ee231c1ca88e6a70f165c32886bb09d606041c68bd70b3a143c28a853f0a4204f46a196a9063a0c947f88d7719561aa4386875724020cc27f8c7052aa93f7e354962c9c4311a48944d438656180437d4c018e0234c47938c00915711a47d54651915627ec3284a2394461a5434b8be89447302c34e8d3c93f71a4cb3346519156350c71085970ca227ec5eb8d6e93f71cfc3808597117a1d0c46c88a1101a21c44fd8a2308d22f5c2cb8f1509d2360428a85fd2c9e04f4b5b833094472f5c69f49fb97ae360a328ce210ca2165c34f849f13f61cfc34f8597093e02dc04a8bc90e020e343a1880d1fbe52bc51192331fe258c430a8cb7027a08d49f94fdf8b2e2f5c3b249fb816e02545e4869f0b2e0e346b789fb1fbd41a638088bd10b2165c4f0848903da02740df813d20d138be717958c93e317d435894c129f122ae45589f119224c4a9acc6930d362fda989c6932ce54a6694c86950d2e2f9a94ccc090d3a34ea4f8c9f11156165c94c86a90e762f5c3808bf9117a1de4367830117293f7e9198fdf0c2a06849bd529997ae35aa4f8c9f11a853f3633a873693e31cec38088d910e2167c2cb8743101a3f342b6817111b6223c1c692050b7e07b429f81b90a1e04f437c833107021b84b1d48ab9a8619442cb838d0e3a388434887510eca22ac4f88be58d262f924f8c6910b2e127c34989f091571a4445552898d362f1293ec77d2c5949e610083e6a2631c6c4bd49f1816e025434f89f11fe248cc9ac8ca09157165c1c6859f0e0a22ac46488c7100a21cc8af9203072a3f342b6817107021be437b95129f9b137c37591309e4f22f423488592b3d350e79385971a862f5c6bd4d438b2e300c6bc86971a853c9e5728fcd0b2e3c9c5eb8d60a47f57fc3ac4f278d261aa4382859709d2143c29f85510e46340c467866b1e4d48ce2cb86f50c0217fca658514a3f7))))) (q (q (q (ReplayFast.packedGroup 6 0x1c241a0832f02e647fa10fc7010e7e236c43c9169011e11a43d191f511b22254407915f071a062c3828ff9063e0d0419791ff00c605ce10f804902e5303e3808cfd0f4647d45f091fb190d281e192873f0e0233f446d887915ca13841c68ac308d245a40b8838504fa408c36e86e9071a5aa400f87010f46232c39091ff0cba04f490b926c9407489c35885f52981229e1ca924489bf16f41e1448789be121c2908bdd15a611a456b8701071a44a226fc4870a421c04691873f17ba23648af8d1f0e0a167c3548756890f14845ee873f0e02346c46d88d910f2457c44a84871aa105ce39f917b114e45a40e785f9024205ca243c5211a9a0e348ba409f8162027cac685211862137c6238c3918a6317463684e108d2121a26fc09f0162148426f958d1862194482d8a03140e53a460a4a07ab1a194482d8a0718fa53a46074c7d89c210142438e1108d22194a978c1a9827138420284871c2211a442f899d28d1281eac694e91821280e04f80b10a42137cac68c310ca2416c95891591825027e26f80b1013d1ad62a08487880a1404243885910c5139611a90b889c71cf4590448b8d22281c3848c7c813f14841c68c9309163644380838d14064a6446d874311b2216c432888f101a22546788d07194635ac4fa89f717f234ac6b78541080a0c7ca9185092b1216fc24386e709c613940a3809f094e168c1978239052e1db434486b5250533c638088d922be236c43c96510d0633c467ac541221d33c668b96931a251a0e3808d3b1a7e3234894870d0b3e0c7c2b486830ead280e5f28a02940f281c34e8695178931f62708701063e1c8c4648805117e0cbc2f992de940f322c34b8bba9407150c6c887011642280c7e88ca494071c0446d888f0a862c8442b8a03080a32049b68c7c9407323c283c59f0b7d122e1c685211926062c67e8d910e02236c42d886510f233c46558d311a1635ec5038a031f9635846bb8993063e1014386917b22ee11a42458507039e17ec2fc8043028205ce0b987c1002d33c63808d9111b222548af88db10f259b467a85451a1233c48ba8d0299eb1c0446d88651642321c63d926b1939324e6c8870119262f7467a8d4919f2351c382956a99eb2f743808d2119ea151c7938d0099eb36443808cf51642325c7108c9a99eb1c047938d2297bb2f7434e869517dd2f7668f869717b9324e6c887011a36353c6498d5119f635046a6967508d21c24a1c88db2552216c21c8486973b45e4a7644df8a42137c61880b119ea47b482d8b9cad2711a48924b9dab1a194419288db113e219443c88c92cfe2e7462e567f871a1384b30850302e204f4b3dd65323b25aa430a801f242f1d2cb394b9d987e30cc20292172a462e7462c558d975656345d95661aa5a50d4624846918dd47b66208c3518ae33f4887c40510ad33d62908c01987a312c332cc5108d247b226fc0b10cca137a4c9cd311f9635848b48d7689bf1484ac994bd25321c04192838d11b62364432887922be225460084df1326594c8ec96a9003e0a2c86986130e96197488784e12ce604f428190150a8259848ba8cf4ace706e40de81090181264ea5e88db10f205c4b288ade89bf4a6438094bd11b621e4192838506fe05c41ca96511a56341c4c984050a8258fc26f9522aca354b4a1a8d3f08d2360a600d299297a34c46858d77080a3002ac9d2990e020e346a38d4f1a43355c69084692252356a9ffd4b90b924cae1d491309a3313848b448ed8d521b2a36fc73f0e7a357a332c325016214841c686650d221b7c4764d119972101465f4b9d89be58fa36fcd910e021d0c4068d190cba2e74b36854328721b7c37087072a460cbc11a86130bfa5a542028d10973b3f442a185451a1233c47a18d0291db364438088ed173a19ac6804b9d8e022e747939651087233ea936d65323b2184268ccd912b26288c9ff4b9d8e022e747938d1923c6151c677869519fd478e2cf870523c61c8a793cfd10a8e33bc67c8e2119fd2e763808d1b17da35046a696751e4d23b66c888ed144634046a8889f0a8e49b2476c70525524aac68c9675118e232c2cf88ed22be1d5c33f8bef0d3a347a332c0b10cca3644380852117ca1d0cb3d880d0cba185c11a9673065e2e74370932aa6db11a49b6567b9b22564c9ffc89f2cda23249ff4d918e7a3642b36cd0d1ac659b42a28856acf3511c406832f0dca1b84a1c4b9d973a19c4686567397ca1c04aff8fd0ab272f94954552d89c254b267eccfd0d2a1a5c5f04cfd9a5e1a745ff46658e021484b1d8be50e86227c40688c92b2617f4b3992a90cca33f2b3acd1b0d2a3532332c6650cce2dcab39d67f1ab159b669984051a19555e30085ff2aad564e30a860f046a1974ac9832eaccf34a42028d04acbb36ec36554e5a9ca1c8267eccfd0ce22e1ab1dc73f0e7a3512a06c60f0c2e1804121537ba39614ca058c38d0162594c2cc869f0c2a4dec05b805903794c1e2cc869f016e128293dd37b0c2902c634f8181222202c419fc33f0c1d44462cc869f004202dca2a510fa97a4c4c3808d6f1ad635ce3548fd8816302c419f8d72a0571aa49fb4f3d9aa2151c6804dbb8d2636ea72dc3010539196e38b85b90a56130c32d4d738d3e0e3430a92d304860cac1bf4d679956150463f49938e0235bc6b58bf9244e359a4bfd10f1ab1230618f87090679) (q (ReplayFast.packedGroup 6 0x3c7c3a287fc97db34cc68c8d62978f13848b48ac29417350468d91751aa126b60c086df0e0202c44d68bc70d26227c3a188db11621fec43c8bed14152ed666a93cf1939282e0c091110d3e05c404b8ce51416300c6b183032aae50d45da86a70d0a35d48a7867525592fb60c08bc70dbe1c04349889f11621aa45368bed176a2db61808b6c97db1aa41818bb4978f060436f81710e02357c5ff8d7919c21384181869b113e236c45888790ada597c5dac69b0d9d282635286ab1ae219d412a8652935b060436f87010a422fb46a68ccb1aa236ec272c3030d5254c2058c09f030202c426e84e518da2ed45f28c711df21aa42ce89ad2c0e30744d888ef0ef21b3c1808b5c935b148426e84e518ca416c67144e589ca14841c6809f030202c426e905b0b1a3be42ce8f9317ca26b46988f93135a150c2e049ad9f2631446908c5489cb148405884dd18c61cf482d8be5113e23ac04f84dd18c63be46048c6689bb02c4290809f03021374b038ef90b3a13946558cf10e022f941c681812ca61634685889f11b623ac42d8a09135a26c469f920503da06ec278809d0b06119424449b18d521c343ab49ad91b2225444f88eb1162323465b89ad178e26c435492050eba1d5c36781c70dba0c14a0c84670d0d28266788d8319664fec8f8870d202a35f450487569a1733c46ab8c991a16356a655ccf10e022f946bb8cab1af6342e38686a925e5139604f84dd1df2167405884e5071a0604b03870117ca16342908d0b0a86344c39e85c11a6307b4a2e81b89a27150c3808be51fa22bca685c7011a161cf444f87a311d647d47ef9205193607b48ed4d0b8e02356464b873b063e342c90244e5871a027c0c080b117ca1374b0387012ca63be42ce8ae50e7a227c3d188c911d647d47ef8cad063e1c242728720992708d430944dd8e0213746718c929a1733ac8ff49e1913e22240c0858d071a27842df81ed0b3a06ec7418e570b01338e058809f1df233c41c6858d0eca1d440c0846f0b3a4a64671920503da562c06c80df076e47da678c73b0e7a360a671c38d03020c94b5484f10e36350a649c4dd01624a643808d7719c61cf444f88eb013e35dc0c0838d1df235ec2ce86a91e1a1d747be8caa941f12ec23c48e3870a0e0417590d289bb0e3404f81812ca6163405885211df216743b28751141e2f94649839509ba2f9438088e317e23564a658cd299270e342c6818108de0e0c1c080990df254242c14a0f871a06043808cfd1926283c6728d7918061cf4181889f230220841ca83c323ee07b406f958a992733f40c0858d071a1cec471839507060e0437c831d0b063af48ff813d2ce513762a1870128b24c9ca23813d101a06e40f684dd1925311e39e889e981316747ef4b378d520c0c6684173870609f4344409f8162148404f817320b656346048c4b18ae3174623854318b60e3462f8cf118b217f433b87170842195c20785c905e21afc26194b9166e03c41c286f9065a44ca59bc6770bfa108420784c30e2e0e340bc817d166e0e54864866d16ad33c65c294e126bd311e62b85211896150c5d78651184e22f43d1877911960c0c8aa935f0d9e19746788c58981305cc6048c6d0162311c2348c650a42563482d838d225231c2678c6a5140f17f45034c09816205cc290905b18125634328838d19e2342c2a18d13064a53442cf8d218d5249f2689c38d0a4202c40b9905b2b1a342c32888db10ca21e4b3f4d0b987a388462a4cf198a231bc2a18fd098130e344c98c66966f0dfc37c91329327318c620958d0ca2087e46d88d910f2457c44a917482e702c404f8173043e2b7a448d62104762e52341c40f0cb70bc412c4507912219ca243c31f23fd087ea5e84870a0e2cdc29f84e10e024a6446c915f11b621e41c689932ca205c410f868308d245ec89296b70b3a344c65b421fa97a4a6446d88792ca205c4192838504fa196c10f8be68cb71384234917b224a44ec2ce8d0a843f0c941c083b5070a1724b2994bd2532236444a8d3f14061c6c69b86fb0cb6087a4c9c521297a4a6446c889511b621e41c68d31132611a48bd81712c3a167410f4b37a5321c043d191f511b2457c46d8879166e35da26fc4df29d92cde604838d1b0659442cf8171166e30241928381072a480c370832f04762e8a283c4870e0252f494c88db10ca1384281813d11b222548af8879071a141c678965102e230c4192868308d2449457a4d13aaca342e10f8d8099e334c48ba8d7a8a0f52f446d888f1aee141c6c144878a42564a0b9c0b102e62b6467884869a0f1d1430b4d0384762e4a67dcbcd1406335a678cbe50a861c046c887a3119647d46788cfb0dc21c1c6b485fd192533ee6c8950c99e31c045f28fd08ecf08949c344878a422b320b9c0b102e6121a245c767262105ce245817299271c94272c4e5065d30e62fe86128917150c39f87011872122c46d8b21111e2a7c2a1850689171cfc2454c398a8630e45f28c7d864a138439f870111b6219443c8503027a30c40b8952d22d22bca61ccbe5064a150c270873f0e02236c43288790a0604f46188171181d30c61c6967a981f54b45654a098d4a19dc503c421081d087eb29867708421c5c32b85330b9239fa0b9cae519fa1cfc5038c0f0e021cfc46d887909c245a404787a323ea2364407818b1f36087c5048cad063e) (ReplayFast.packedGroup 6 0x5032014d1110b321a7c0148bc683e344a4a96859f08d232f47868c82834f364405b81730e0202c438e8521071a069c30c85fd0e222f5430d8be5113e1d0c46d88211162203443c8b6d08562d346ac8ced1816287c6b68cb50606588436986cf176a0f0c11d91810ce605c40fa81f1072e2274a179434969b1c0446d88790e86203444f88eb10421c442fe838d169a30145a6952d084233646509627081d2db65f28d9117361c045f28743101a227c4758821071a2d345b68c0582e2170466c8bf7186232822e0c7010f4621843a1880d071a13842cf8c050e8a1d2c398853f0a0633ac2e04c05a4da184418e95a097ab02c42fe9689064a1c441c694750e8a1ccc398851b0cae2f2e2e48a1986960dfa30dc5fd09bf1a7c30741a78a42364438084df17962f9444f874311b6208445888eb101a21e44bf8a1919da302c6bf8d6d196a0c0c38784e10da61b3c30d81a694330e345ea8a19180a05c466c8bf72ca630c61818bb4980b167c6384bcb8d3e444419f8bec89bf14846c88701071a2f2c5f28cb3113e236c0b88821116223ac43c897f17aa33b46058d3d1ada0c0c26f8c7c97ab2f94a968d6519b256f45fb4bcb871a0c9434f9111067e49b25e3d5570c1d2e6e6ac8d3d1a2a59bc6b64b6d8e02236c43c889f11d62d34a968d2919b22fdc650966707325a3cac4829923012d366a28ccf2d72325a501c6f9065a160c25d857588f200840ab9672816f02c405b8be50aea1cf433a867b0cba1c0444f88b114062db48aa8b4c94071cf43808be51ae525666918d491aaa0cae2348f14816f02c433d838d0d3e0cac0c0959f2ca649ec2cc80b7260e465c0dd48f1870a52941c0432b816219ec34f85750cea19740b98521071a4444501817111e21bdc19589589407444465548f18d261cf438088f1113e236c458887914062dc45a6cbdb169a2d0c6034b71aa5a2f548158b4494071cf4380889f1162280c8aa8b6d96e232ec6748b438d4e4fda501c73d11b2225446d8879113e22c4501952d172233ec3548b6c91e31cf4380889f116223c45e58bf116861aa418386cc91e31cf444f88b111e2355466986a711c523c639e88d9112a227c4588a030d523334471c3030d9915d605883150cea19ec32e870111e22f9426985751df216745e388e3113e2e6a4d6d6a909f226b25e3c73b19da302c1818da0973722c44758cc091c70e340c096530a4202c419296892d5213e400f8157186115d6058867b11e2134c5f286750cba05cc38085211b22227c475897f195a05c447188b1196e23ac5e3837718e228642ce83990ae9238e1c68521064a238cb54874b003e3012478c0b1062a19d433d81730e0214841c68bc90e561cb45cd88f10302567c2ce8cdf19961a6c5e78bd91692150418390c299bf1cec6768c0b1a2a0c0c2a08da2999719d432e889f116223ac5058cc1996e31c6638870d1e1a45843ab4c71a3e232ba478c1730a4202c433a8bc90e5a2e6c34f867b0cba0e3488888f102e231c25e3c8eb178e2fdc5e78c0b2d722f125e3c8eb11622f1c50c870d0eb245548b04a19994228646574c05871a0c94b548031299123c63808cad13f64d64a96859f10f223c434d91f1180932b66c8889f11b622c443c8cad196f2f1c6054cadaa5a35945c98d0518db1aac9fb4bc7a2aa33b25cdc377062a333c5f78d591aa60c0c35590c6935b007ca64475da9ba184a0b9c70101621d743b09659179233f40b98d79195a1cf43a1880d063e5a641974173871a02c44d6875d0ec22f245cd873b19fa1c0444f88db11b223ac43c88950d522f1c8ba8ad91df216740b94bc7871a148405889ad0eba1d845e48b9b0d521cec3808cfd113e23acb2c8d1b190e1c344d887590b3a0e5477c83831a4a09f45e3856720d52e6e39d8cfd2cb21c045ff8ca9063e1d0c4068b9a914f2214457475d871a26b4b29870118da33f43ae8ce51af2300c39e889f0e862084458880d0606229c5da8cb319592ed618f962107860cc411a81ed027a18443a581b8914f19748aa475d98da33f44d68701071a1cec4538a09113e236c46c88eb10f222545da8ef90b3a1aa40b9c7570eba1b741ca8172976b0e3467e86a9196633048ba8bb49967594c1928bfda3b2184a504c73b19fa02c41c6865d0cea1aa444f88db11b222c44758879112a282477c859d2ce22e6466f8bfd16db0bfc3664a098d521b345b68be122ea2fca453c73b18da33f41c689ad2ca61c040588bff19c2227c47583031966229c77c859d23e23c346b88ca90e220c941c096a9072a28243ae48a797fe33841818d2f071a594c3808d5f114e09f46499172914f1c04453838299671974a4a4c6d935a1c040588c6d0e7a1a4c44f88b1196633946018bed0606197433a86cd0d4e35d2659c0b10e0226b4636873d071a1a4c44f88eb1966567c2ce8a0b2ce22fb435486750eae1c346534cb3a22226b4655c38d0d3e31c6b29927a98db2ffc6bc8ce106062fb439d869b0cba19d444f8d7111621aac3664bed8d3e0e348964b6d86062db2505d65309e25a224d6c0b10a420e340c086df135a1d845e48cfd15ca282c0b88ad9178f1c0446d8879178d282e380889f11b623644758879112a282a4d6c1810dbe05c43808521071a26b467e889f11b6236445888eb10f222545728a0b17da2f1c5f98cd5183b0c0c35486ce9813))) (q (ReplayFast.packedGroup 6 0x5c43a2912c8ce7027c01480b70a4230046c886ff09c219cc1928bab0b3e23648bd915f13623042339c67b071a1bfc5d5859f1b223d0c46c8c2322be21c47869661182205c46594665897611ea014c029013d192618086cc8b8313cc37d44e5896211ea26ec66d0602381a1cfc6a919a107d6921883882e7228c8af89f0805302dc29080290cba19d40b987612cb22f245f284d3180207d46208c6318ae319c234962b2cb622bc36541f583ea26746228c3703e2316a0facbe506ee07d462f8baf18b22d5c60a86a90602091c86d8e1f213d07d60fa8c3b073e31220fac6a90b3e07d41cf8c430e1647a20fac8ab185d05ce01486750cba364405b852102e62f2439581f518c630a46268bb10d2658ac37f846f860622d20fac31506ee36440fa8c55184a36ec5d68c510d520c0c6d3949483eb0c541bb83c103ea30cc6138c5b175e1504354830321bd0f061bb8c6f176e30ec6168c6b0a820c0c35390de83eb0c541bb859f03ea2ecc61b8c2b18d2150418186ab21bd07d61bb8d910d52069c2a0914d2312451a0d3c6ff1752308434b952522a905ce01486750cba02dc290838d02e6318c6268c670dfe28220b9c4d317ca0c541bb864902e6308c61e8c450dfe069a014c02903e9087e181953083eb087c05b8c410a42087c05b8c3d043e02dc61f86ff043e07d46c880b707821504ac68c491846167c46c88db22be21c44328f0d2cfe0c9460843c1816e30ba10fc1f5016e14841c684811b2256341e08c6718c6313462b86ff043d0f06240958d1b2205cc62d8c5f175e312c61386ff09c905ce33284812b1a0e7c0b98c3683eb02dc290838d0ec22f24ac681f518ce30d46208c4d18ae1014b228c631c22218c42e88a122be21c48ba41f5ac2607d46248c11185e30fc61e8c450b3e15049fe41f5ab1a2a040fa8665073f150460941f5987622ac61b417388d21bfc27091290d6a30ea05bc521071a137405b8761179205cc0c0858d1df207d4b549639072f007c018815683eb16340c0838d140507c62028541240e38420b9c1f10a42137405b8761072e05cc1cf87fd1b221d845e483c102e22f940fa43c19b221d8438083c117ba35646a2889f0b3e2224b2285be878336443808add07821a745118bd92a5a10142a0887510c238421e0c8d910e254b467a8d14873f137405b8761072e1ff40f886951b220e5c0fa81710e02364429084dd016e1d845e481f10d2a227c45888d9112a21c48af839702e60e34269839f078211bc8ba86a919f24fdc5c1446f9a02352423491410cde2e321cfc7010d2a23644388d1915c2227c4588b710d521b3c1808a5283e3148426e80b7072e05cc3b08bc92c2636440f88d3d1a3e322c694870d063e2f942cf84e10e020e348bb875b11b217cc1ca88712a5a05c4b5285c083e31d845e4961317ca364438088d90e8607d48af8871101a05c40f88c0f1a4611bc6414397816202dc3b08bc92cb205cc38085210cba19ec33a84d3072e3be42ce839f17ca19cc39e889f11621d7436586a921b919ce5f286730e7636b468a84051ab119ce3ae949517120c045f7439f8e022f94339873d113e22c41cf875d913e22c44f086cb0a8225c2339cd3d1a6a322c38694b28a0f223c45c43978a421d845e4867b0cea19745f287011b22227c45883970a0e1b4c36586a90d4e2e841808c068a0f1c046c8889f11d622c44bf86cb12e21504202885715b90e5e1cb86cb0d521a9c69c446f8b3e26c21cfcd230d522de49fb8cee872f34f46798b7f18da34d2195c307168907d63808743101a0e34b298a1f063a324c19741f197be3214b10823b16f5069e39e88d9112a227c45881a708d23c548aa9495060e2d1a0d3d15517a62f8c5a18b40816f14841c680b7034e16340c08ef92ca611bc5f681f111e21be41968583097611e4010875d2ce507c60c0838d016216342909653064a26b4b4441a79b2202dc0b98701016214840d381f50c3217f43888bd50c362f943a1880d03e20cac6528bfb2c4208ec5cb432b8c3217f438881f11b222f9460487010e862034195846922a2184c11a96211902101464d432b8e021d0c4068c8f192658820f8cd910e022f9446c8895113e23ac458871d03e20cac35494510ce610ac1cb8bcd18e626f438689b10eb2168c2d086cb0d9e0e7c18283010a0d19ce35488d9112a227c47588b1072e2f3465c8cbf1a221504ac495230d9e1b9c1498688872f4f3caaf8bbe86572fac66486a9181907c63808be511b621e444f88eb071a07c4894859f02e211a42e089b1190507d60d38d91016e05cc38080b10a4207d45f2889f11b222c444a83970ce6256444e870117ca236c43c8743101a227c410838d09c20cac69c8c0719d232c468c830302e2594c5da432b8e02236444a8b4d063e0caa5a6c8d9112a5594195c32b191d287eb298bfc8ce71c041cb8d9117ca236444a889f11d622c41c68a1f0ce61bdc5a687fd17371d143074b4d9736134c5a64b9b993e335c5b6c6a9279d2d361bb86b1169a32e4330914a969b4f3c5df960d18f1287e894859f08d259c46618f0d19110e5e6c88be50a42236444a88db10f2227c47588b1071a0c946598171072e19cc44ecd6917f63374353955e8ce733ec4f88c1d17e90e5e1cb89591a322b2a1cbd1290b3e54b423496711a3900a65f68097005107d6888869f016e) (q (ReplayFast.packedGroup 6 0xfcc20850438242070c0ba502b8876120c9e64fb38b7a07247d9502182623e1280ac0bf004211e23d3c03d0f4d3fe622981130b9e31a27e8c10d0962124c05f802108ed3f2e08080789f371e1403b4f8b8d3245427bec1810df20e027a1c71313893cf625682171ac53c9e0a295509dfb5a6c2894ef5886244ba771c0ed01d21544a6f8d6d0b713b4e2a1969c92671c4c49d8717125e1c4ca32865f12824aa434989329d071544b054e7fa9c21c8272bc06b00d2388637b86ef06c136b6a95871e8caf17f4036806b0cad369e17b83e29af71a840d586149aef19b4180869b19a135d63268c62819b010c0664d4d8e26353261bc0bb186d2fae2c68bea9ae71a8c85948f583d223d2022c0fd008935c62238fa09adf03ec7c54cf98b0e33e2615c58d1855342e3508d0a9adb1624a514d69821a4dc26b3c2df25d1222e0e3941887bf04341ef449d80c2222a24dc49d0e96126a6b1c627247204926adc7e10f0a01d4002824c9aa3023c9294d4f80a64832188c311061e03d26a6c5570e61352602880849a870c1c8c04d09822e4a7267fcd0919fe151c6a64d3b8d261a6469d4ce5812e02546724d41812a026c24f4d3f812e026c2c14d37a93a4f9424c4d3382d614e465285369a6305ac1b04d25894e159cb114c7d98da31f2690c6f92901346e1c680970132038c07293af2575345e08380c09a2717fc3074c338b1a30ca688c6f70dde0d7a686c64b0df531de1c88205282530ce6198583280a078c07a4c4d98ee3132685c601047e1842682c0df21e934060df81bb0256537267dc03702fa563a2e0c71b0b8133e62d6945299eb13b428a4cf18e2e4482677c09701320e12675c749037d339606c80e329f1338e0f4838099bf337c8548efd052e414a66fccdf05220a6477a4cdf9dc60a4c8214cdd86e20d72615c17f1855333e278959a999b4d142c048f181ba23c2665c39511bd332637b860e998300c4a154cbf88ee12ec29a4cbd8dfa408265dc47d197317fc30a4cb78016211a141c68505050fee1fd847698ef59242a38c76900f201c1974cb39cd6430c1349080995b5824a6f4cab85de096a652c4bf085131fe386947898f7163427c817f18f6283c2c14c7b8b1a30cc2bf847902fe46ea0bdc17b0afd31de63b8c7b0a8631fa64cc03d00ed324e34e82a2988b311471495e9206d09de11d8276990307a429a4c7d8e364482636c32718d931e61a486fa98e303c42144c6f8a52317e28e86fa988b317c6224c6d865200da634c4b509a9318e178825a8ee3018c3b84c5f84de098c71d4c5ba84614d262bce6f1897431413490849893312c6248f3c98a3561c38d86f906b931366b38c989897345c6ad85411af531262a285431a19311683895e91ca520ee032883a987b164c9ef412d825a04bc37d46578cea1c4432b4c1d983a41c41368e52986f1664a014c338b1a15f2618c4f307fd26764ce93ce985f04ac0dd4c2d8df604cc29c41f18b3e07c2057c0af037530ae27c857e8cb319644584c238d325252610c7212556592a60ec26b04ea38ea60dc6991e69304e20285412255303e18388b4981b429cb164c0987564eb2603c6a923d13016534854514c92ff6569854515712fb629c93c90a652fae0c0858297c7037c06e83b697ab007c0ab9412978f10842aa845e977f1cec39e8d58976b0e641de4bb38b5a3be25d5c3b3076a2eaa5d6c3990efa41625d5c38d20d200a40c096a923e6009c07a84710b5e3a325d0c4cf098e03d25c6c09d037d2e0e332943a96f34e9c5ef4b718e2e1bec35cc6030d712d3638290d6968b1aa43444b438842116250fc70928c1284eaae88ae94170e64354964c94130c94b59897a940732741cc8d6293c3026c98449bd82e206e24d8c55328e51cde2ac8736935b227c4108e1a933b4804b10475b8e021d6c37091fe846308c4b5449938e7e1cf45fb48bb91761b4a4c8c959077925fe123909c92e317d438786a70aeb091c31644c5898a4eda290d5a90d0d0b0e03682c287830da4ab141a78a6e14e425f85b8816f06e40dd80b180aa055a014c1a70052060405b85210162314477c857518aa16745f686a90cba19d4b2e8c4f142622ba0d3c029030202dc1c686ff034e02c46318bb10aea319c5e48bed14161d8433a8c17185231841cc9226834f1bfc0148181016e0e340d380b117661a6c4b88bc92b3e2fb43b0859d1f26332a0d3c029030202dc39e80b112e22f243b08bed0cba1cb433a872b0cf60ddc0d383150a820f04354910892e300a42bac5211df202c41c681812ca6163438984f10b6a1bec2c1832d0ae925663bc882491e303c426a489d8e0e3b4c78a48758cda0c1c703485d8cda2d82339c82125950cfe279841b07fd027e37e8fd0805302dc3398c6300520cfc339809f005219ec05b8be5133a55e405b852118a21bfc5d98c6f1b2230ac10f889f0d5623ac6348f0d17aa306a339c029067e19cc04f8be50a4200a46c880b70cf6312c62f86ff0d5255e45d7821f184d1d76181830116d519ce01480b70ce61d74888885d013d05ce36688b102e622ba42ec69f0cf6183c30085ff13211d763398521016e0e346268c670dfe264a339c09f0ce600a435ac67b2af119ce0148673067f444434f809f071a19ec19f912c8ce719cc04f80b70a423154014867b1446364405b838d0dfe236443896610ffa) (ReplayFast.packedGroup 6 0x36fcaf98d869b8306447684a1581ca036432e83192c2655ea4aac94b0cba25544af4a11858a090a4aac0e701ca1afa4a5c65d2982252c5089526928f025404c809712aa28543108e4f1c56251c6f34a15812a026404b8e371c4637744a3c2971b7e251a508c94b13da026404b865d1b82392c8e383c714221bccab98a149b8354dc4a5c9ed1295361e7648f2c9b0b025404c86a1296525566e686211b85252e6c2894b01ce039407180950132025c32e83b70bb64de450883890de63a1450a8e412ae60f244b593e304d625546e38e0b031e38526c2c94b01ca00b432e825901ca038c04c80971c1a176a50bc095013226a66e289a91b820a446e349a985260a5c713494b8cba27b44d48a1701ca026404b83831c321d344a54a17943a1cf44d980e5013200b404b865d142a098450b83870706392c4cd86f70e9a261c3088697046a523a4d4c9ed1e1e19744d48d85142227026c2c0e5005a17f43889664942f361c3108d84935327b48cc89a91423039407386c3005a0984a6494789353039407386c3142e26a450886a9073239da8ccc0e701ca1afc8cc54c98c4239024a5ce551b1525164a289550cd2252aa60c0d90046038c07380e525521afc32a54b387160b12706c6f31c19386632a8099012e0e1c70c9686a94b025404c8ea51d420a4475354a381ce038c04d80970e2643d43988747199927fe2c3858293db036400d91a093b727fc5088a1713da22ac4ed4e4181ca039c36080e5005a098404d8e410132528c724861d1421528e71b86851c91527e0c781f89e1f026404b8e249c97026404b838b070538961c483828f87063c3e14dcf81c602547128dc71e1e4a446e74e2581fa03ec72c92911c2937166e28e250532392aa3cce8b0c3e38fa742c0991c9e026c7428e8b0d0a28748cc8a109aef1aa46bb41ab8b2a06ac7fb54698e7a1a5444f546587160a9c172838503c203d22d7c38b0b5e0a2491945af806e061cac7447188e216bc2be50b38d4242caa30c10b017d1aee300823f1fed177e3508203071602ec7c18c3729de12c42ef86bb28aa4e6c2768d1308a21cac33e84db022e046438b81bb058a0df437d46bb9f0602ec1c586bb030206ec9d39196a8bb1cf434996a6a8b30a9c3ba5447a3a60faa53bca7728772a4c0a28a2ea8731c24a8e9620a45748ac03b542b906e21a2a0cc1812c0d50369929052a80b124c08684b109ad4ff610285eaa7f71e344f253f1a64a01ea9e6c1d104f14ede2a18ae2a1cb1c641b245758e1e15d27dfd0851f7e0ce487252af8bea1a9c32f94e484ef4abc13b53af87264fb29d6c289238d4e3e02a80c4a6f71cfc3d150758d42184281dc10f041531f663e803699c7078c6714e3389e20fea314d03b0c5238ca81dd03b04d2099482a503ba07609bc83a5371806a00b4013801f071a48ca3ffd23904de1ffa9b6c5890ea14d7e2cf962c9fe3047c0e28ff0a68b161c2c98188a64f1d2c3a782c4a62f165ca664d17809e345a988c05729254c262c7854f0a1d4bee3849546a537130c94d4fdb8dfe1c0453f4ec5a5f63f6c76253078d3e185a981c5970a29342604c82ed1a114bee0c98ec49d83064c0c68ec0a5e7438c3109076a5d30b6c1274e97895a3a5a73ac04107e2120c98b88ef81f201e23bec73d0d2623bc45086871cea1b5c3be48ef91de22f436a8758a5bf4b7c83090c504c6421296fd2df04e2099c83852dfa08e09ac81b4e8f8e7a3a3a965d5fd2b01179e2f381170bd53f7637f889e9daf1d7c2ae87309d8f3b1c0c8818d1dad3b1e76381931fb93cb67968eae9e4b3c947514f3f80420212797ceb51e5e063c79f4f339e56063c79c4f2d9e76063c7964f259e4a063c79952c59d5a3a8c75784ad042e0fbc2168d629d8b3b540c68ec4a57710b41f7821d095a358a7edc1911fb539fe73f86d2a55b1a6ca4a52a9aac203d2777c2691ddd48e601f9238a54f09d403e52998d42470293ec2691ab50d4612f825b06a2486a93dc03b014549b61c881ba9f2b10d421b8f94a4d715940c447ff8ffe0c32922c6350df548e61378074a4571e144368548a44f00ec03b52178ec6163caa45207814229ca901d31b29720db23adc73b0eb548060e292c502bd47f610b824ca3f7044c9f851f780a6090c8f9c6a10c1d47b608781d9042147a6089845509b6572426984b1093d476e2fe92a6a3b308ac1748258a393395402980df234146d602891c8a31301440ab5181821e08428bed431082645ee0078015245545e65588ae903e6290a8bbc2e7261a46328bac3752a2a18528b9d1610c25454625785be8683018403183408eaf0d048a88061271d1ab635685a10ead45a62d795cf0af9287e3808a1e9a9b1d7c6a647378e261cda8b0c6f50afe160c1fe8a0ea2a30cf41a081d12529453625d8476a2831be43798536a27716a40ba87bd10fd369e46f8cd1072a369a899c89b11dd44b627a8538a2531bf49544ccb8d52332c1f382f719a144968fe8686a24346d49bd510f8926527a87ac75f0ac21cc2625c06f183a312a86fc0692b1e04c401b50db8c4e187c87b4e05859e38125bfc6930d322dfa86bc38d070602648be86a323ed0ade0d782b6a1931a8c18a401787e2013400b50b983420622854c05f2605429e90d825ca13b074c13c506b89565742834c11300ce07a497d505b81320ba407a5053894a)))) (q (q (ReplayFast.packedGroup 6 0x10f4756425183a2018419c939325064a4c3ef801104a14e4e005800d27254bde30c842b08423abc03292f6a967024410e8dd12baa3a8413493391b71529675d80df095a12bc2548eb31d5e3adc7588421239616b48ca548fa37a05928fec26523f92cfe15f829104de2cfaa3cc79f07d20cdca0e5407838a071c993ce9b06ae3aaa98fc21905aa099412652f582323aca966c16f1d354b2e166829105014aa60e981cf03923a6c74e94071d3d491e21580f71d66044c2238db9254e3ae28d9c013002a4a543da824ca33320f441f91bd24824a548bfc0110499450e2278641298610a287ac067022203d2849c1c705a2211a827c09105ae4a0a826c2cf05aa3a9c98f8ea4a0930994754834f1d45411e03a903f80823ab281ac1d11fcb3aa41a78e9a9fab148c75a4faf84463e7400f8085089e08bc3094f9d82263aca7c7c10f1c553dbe22a80889e634b04797c3d91d51020e00e80829e5b0d3c7544f2980f609b41398ea31e4739547504f11a3b23c3e1a58ea89ddf02447884ee79d4a0dec74e4edf8a463a6a768c09101263a9475884b129ad3b3e93a8ec98d8e3ae2762c26b04c609a475c8ea11b7249d47594ec38c4e12b494087df082600540924e858af6472a3cbc61f1d0a1e5a745ce9b0a623ada27ec4fd1d513a16000800d248d1f8e3f18e9a82cf0e340b34e7790de3aa2727c26f1d4139060f2816f0a46007475a843508663acc6dc919b1d7121be7208e9f036e04c474e81cd1d5650944374e4183863bac74e4e379c6e3ae471cc26723a63a8271bc1111c57022422a8eb29c53008c3638eb31d4e0b9446a46378c4e0fbc25684188c6318dc3184e27a25610c47484e23abfe580a70ccec51e513856295852f2435383607f81f69383270456b4def98da52026f1c16d1bb31c6c29b4dd794d228ac0a28a5e82f716340bd4dd38b3212626e7cf8f09063aca6e6c3ef2989371e01084289b8707140b24dbf81f24b320acc05502b136163aa8cf68f2f0b7413687969a83291c5288145145133961b89480999b12bc4744c6989264ec262bd251093a312e0098410983b3074830908504ca39ba60ecc1d04da099c7144c1da06e09cc71d4a17942e30746e3826b1b85307613682751dcd285e77f8eef1ba5285660e8c569383450c5454495821a125463449af84ce09b471a499b94aa292c0f98a28862716e418980f492d73dbc4b58def04d23d724b5c99b04d63772314c629138225ac4d78629138225ac7134a11822635224e9c4ff085a2aca4e0c62904e209cc1338e38935f09ac71149818222022249fc4e929e1243e11a9096921713642314907828a47fa2b5c69f0ad5065646d87cd032923164d78f2e8047008c33689068ad716546a04521a5963c32011c023127d0d1623486950a4215aa189c0e701c6026c04b8ccc80470394071865d0626006c017802d0056008cae285590ffa1d84a5180990e92231481787611215008e46280d9068a006c07180230cba084404a8097036a00ac48591b30aa6055a485c7470e9233921a2c7110cba0d142a989018e621d1c9f047c3812a02643a28749058d0d1600d802b02a6008c06c88c50e22039404a8099005a19744878901068a1ccc3a2874906322844485434580460364072831900460da4462801b0056054c48789011302036404280e3041e0c4c04a802d012e197448582432aa61d248d985270a36147cb1f8345068e241c7ce899b1bae37646ef8dcf1bc61f0c6dc499b84da09d47a8490b812a026415f890b12ea5292480c0e301b2083c7618900804700bc4c080e500460364015801b005a025c32e96130ec255d41c4808504b246ccac7855307920f1c0ab93e31b0a243c121890712d6376c1388dde930310841894975852e0a4c7a448c58cba35344624955871233ba4a2c6a322fd2316abd83130842274c33789748ee71a6ca7345db8cba10dc4624313928a039406c89550bb6270418983192aa50c4e48389810bb60364072831304e609d402f809b012a022c00d8099005a025c121899b208e413c7f2904d1dbe40fc12d834f069612941f9843701f218647d790490826072c16b87729383241c4c087150bb619743a489c10e6527b6aa78f2293a33b3c7ea81911e6127066e28099012e266c1a5967c9303176c1b489809337039406c801b005a0c4c121896a9303038c07285db0cba0edcb088023005e006c04b87492b1d176e01180e301ce0364072865d2c264aa400d8099005a025c78785db0de655cc1e38d850486241c4b5c26d04ea09cc81a4955928a25d4139827504da039406c801b013200b404b895512d659f46e28313048640d41a5904692d725144ba826d04e6255407380e501c6008c06c865d25520dac18c8c4a92ab266c04b96071e1e26cc1ca8a27063e1c3497a494b83e6139a4a3d28120a525164aa802d01ca096c50a894b01ce0254015801b012e197435e957b0e2a27b44a3875f21ea3b5c398815712d637342f081b51b7e25124b5c96b0cde27424a3c65d13da584c07380e50d7a00b412d80e301b20254015801b013227046f393270b321654107824302b2285c4a389809bcf1a7c6a049c1805a039412d80e701b213646e6896b13820c1c72c4dcd9bce37347244e0b864a33ba6f3c61f0c3a424a6e6c6211d1528564aa8a151295371604c8097064a471a6dfc095012e) (q (ReplayFast.packedGroup 6 0x204751826d2982032c7158eb709563abc4748f8f8efe01f2715c0811d4607040f381e91d36591c7554df781aa020475186210956093c75b81e703d23a6c6bac3391d5532de9dc847e91d31ebc06580811d4607044748eab093a3adc0f396471d3523a60ed81e503c23a7c74d94d302c1127606580d501023a8c0e080f10b3a129c75883f50fc6077ca83434b8206040474f82571b7108b60e081e503c24bbc74d422ba98201ea0f5c1d903ae32dc74d4081810207ac6dc8f2d1fc907ae81f808103b23a7c07f81e51d560d2c06e80ef00ea1dfc3c387e9100207ac12c91d9042a088c7528ea11bee3e2497f8ea683d73cb4040c34b1d3608ac75d80811b7207ac474822c810338ac24e80811d5d127675c8fe504563aec7d79048810338ac7f2833704ae3a7c1158ebb1d3602047c78ea7020612746b3cf0f1d55020606e80808f37190412d41eb9d360d2c0e080ef1b7208b407f81eb1d6a05948de878500fa01d421f8435007e3ae475795c31d4108ae6ba80dd003e46841158e9b03d64b9c75a422d9d3e076c75581dd1d6e075c74e80ef045609646ba83371d76498425782df0f6e1e6c1f481011acd08ae74f81db03ae08b4115838683d736e41a580ff231e3aec6ba82231d4200fc03a877f0f5e49dc0f5954ea4ef070493b52efa9a64a528c7cdb901fe0d2c0e0953111d2463c0008003007e4a4c75082d32a3253bc753518f869623a407f81c1231e01d40059516a31f017c1a581c101fe23a49a092651d3a0b7c0f08eaaa0933e3ca704fe581ba03bcaec434b81ba03bc1a595d91fca463c824834aa31f03bc12c801f01ba0d2c042938525de463a93bd29503c2534a8c7c0ef04b2007c06e834b010a08bca95825ea09341248c78e2b81ba38aa8c7c25502ba3ae47c78ea704e23a842fe91f6a0930374077808104b53c462568eba869703bc6dc834b2a22097c750826f20923a9c74d918f27b23aca1a5c34b1d7236e430c863b0c823aec75784ad1e223a6c0ec8e9f234703fc93b4f1186963ae431d8ebb0c823abc2568db91e2236e406e80ef04b2088c750826f1d4e0c648c7cdb91d5209bc75383d9078e542474f4f119d5e3aec30c81c1066e05943dc8841082e1064039800f00264a4c16f82d91e223aaa1a5cdb901ba03bc13982751d423aa47538e55069e0d2c74d81eb231e3a7a6bac0ef04b618ec75c8d751d5e096419b861903820374aab8db9086e557475b84ab1e5a3a6c8d18416aabb079c0f481dd1d3607ac74f5557a342014c61c53239bfa3ab2640c1e519014b9e6dc81c104463a8401f955725ce3aac0ed81e503c23a7c74d94d301fe4c8a973c22b045a0e549738e9f03ae0e1a973c22b1d4a0b5c1ca8db90446555c0488ea1007e017c0e080ff00ea49943c287870fae20046fb8ea72aba4b9c75b8eb903ce07ac74d555d838216f42558eaf03f619341dc9176aaaf3a84139954fa5ce3ae2aa4c881107954de2c78514aa6312b42578eaf2a5f147c75b4d679ace3a9a666c451260123a619b80dd01de09648ec82231d4a3a8404882d911d233340408db891d30cdc8ec8ea505b20244077825904463a84117801f04be1a9406e88e9010a3ebca95ceb308aa103a474cdb903d623a475c84ad0c823abaa84c1eb1d7236e407f80ef2a560cdc12f86190c8218eca848eaeaa5707ac75c8db901fe3aac07792e71d760b7c24e8eaf0c82096ca8d8ea51c2a024475b84af204912760e082df095a127481280912a47003c75284190c32546aa8cc1eb1d7236e407f80ef2b86544475786190c76542675d84ad24ef41cc7564cb7a4c23a720f5c1eb25de3aea3ffcdb91d560eec16880ff1caa3a843ff828f05223a94115828c83d753846dc80ff03d63a740f18eb7095e54240e080ef00be49dc1398ea11caa0cdc75692eb2a3232dc3bf52779d6e12bc93b8337245e3a84474950da3b2024475252779d563adc07f81c124ee0fa46b354f9854a0c5a0f5d509038236e404781eb1d5e187425684370ede1e6c13982231d4107ae0f6815d02e207ac70a812301de36e4a7c81c101de36e472a83372a323ab23cdc123011e0704077879aaa1303bc6dc80c905b20b7c1698ea51d563a9c11581e503c23a6c74e94ef29f33a8401f8273268253c619b8258a9df0ed491754ed80da008c07a82e529c133360ed81e91d3e333475b54e5859a534697a8ea6a997008ca658eab29a23c467888ea4a9970b4416f94caa9a30b3416c94cb9d4e3aec08c84b72631523e8ec8ea49f1f0b8c7c7825aa347523c41e4f8f9d363acc756861904ae3a7c0888eb9066e47ec75a8439011211247578dc3237e37f262dc3f108d910ce2278eb884af53442198f8f1d72008c03394cb1d663aa48d1801f003a1e74a72825704b6318c17194e11d75095e12b8c5aa9cb468c00f8f8f266610cc61c825ca9a35344a7254e988923cfc8c254e5a9ce10cca7494e51d7553a62198faf1ae9539e2598eb2a9cb3e3c75c8023021e4c64a70c6c71d4d5346219810f01de3ebc12d8421011153263f288411bf910ce7518f8f1d72043c2198ebb29923a9c8e980891d42099ca658eb5270a4b12a64cf8f1d9110ce751810f29923a9c2198eaf299b02249c2c4491d6510ce7c78eb904d6532c75a8ead07de10cc31082cf26663a8410b9384a99747ec75954c985ce043c7978318a983) (ReplayFast.packedGroup 6 0x4cd43e08cb68d7f3ae42238eb282ef16ac75d84a90056009400283cd01ea03dc73b8ea300c604c474e808f0266359c08e81771d5e47544378eb682ef16ac75d8e771d46189c0bb45ab879a1afa0bbc5ab0056009400283cd01ea03dc0bb8eab1cee3a8c0988e9d1ace04742528b911d6e37dc0e18e41a84a3a7a6fbc08f241645f419b8e409723018c047886f839e4cd43e08fa88b5700ac0128005079a03d40bb8eab1cee3a8c7628ea71d520d341e38be2879b16ac0bb8eab1cee3a8c0988135000a46447598ebb096612d42588eaf0b0a21bc5c88db9020203fc7538e9f079a4a446fb8eb497233a7475984b11d6212d475b856709663aec12b8e9f02063a9c5c88faf0ca92e467518eb309663abc3138b9090df3b147538631a7ce3aa22d5c1771d5616ac754834d10dd16ae2d584b11d6516ae0988e9d011e359c2518e771d46018c99a87c1023a3ac47d48eb7098312d4759417782623a7408e85ab09821f040bb84c3097a3adc7d48eb082ef13043e085ab232204c474e83951cee3a8c09a8133005600c492386190c8618c47578eb924a6466c0e68d67023a00cc7778177094a159423f8eb0a4a70014135826d1d4e43d46dc52478d8216aa260c033026604d42d5878502623a740e6808f1ace39dc751806323224cd40158025000a128c07a84c11d6e1f841ca80311d664cbc0898ea71b7209a4360861906e6466a260c4ab1d663abc08c86430982491c7535191804a00ac00280f71103464407a45ab82623a7473b8ea3004a00ac0028ebb110203dc07a8eb3096612d42588eaf1d6e3ac42b385aaa337413475245abaa1655242d548819d7604c474e81cd1cee3a8c031808f1ace466c8c793352506220494092531d5e18de31b8eaca4a704c474e8033004a00ac00285311d6e16ac2b285671d663ac49f284c50a75466e38b8135026654d28c7c133026212bc2568eb723aa3aba826d5d3051939de796904c8c9f191c32786fa9a1b343475d84ad0c32023c38b86fb0c6a3ae421b8e770edd413601882589acf4134165803104b241348c78ebb05be359a8c8c4b71d65463e01582cb004a4134019801d0062555427a825b1a1b1914686504d9d46009475982dd1d76001425b904c89fb074c0e781d51d363a7427e8eaaa30b12b42548eb31d5e3ac404d88d49fcb1dfc41b842b27ce111c7558eaf1d5a0b6c1f781eb1d4a08747f282e71d7612b431384129fcb07ac752877f0fd244fc147828083d70b840f54fcb84d23f2a798cf311d3d3ebe22a811901113eb6173929c9c73098c1358ea124ea3ae2715c3ef095a10b430c841310821e240208e011d3e38ac7518df71d8a3a9a715c04107de12b42168619082621043c48e2b1d4e040403b4e2b885a010470092c91d3d380607f80769bef095c6dc8119000a3a8c6fb82651d523a84a7a83d91bfb0ad4158936e9bef3a8c754919105c23a9495d8eac8f3b1e74754428385b20a0a6e1d51b1d4535d675388e99d7221363638eba893b044c044422d9d72466c759422b800a0b2c16990f51d4d076e19c884d25d10706133826b1d42464c7534081a48237aa002ceb301023a8c0028db904563ae40e08ea71c7200146dc82571d3e076c3dc849d1d3602047518dc3045a35d224ec1c11d4e00146dc88e904563ae40408ea301ba07948e98eab1d42468416d82170042127412648e98fca076e42081db04563ae40028db901023a8c21584491d5e3ab43108dfc838308ac75c80051b72095c74f80811d46070413582cf0206076c21584491d5e3ab431083ef22fa4e0c6fb449d8c3218848c28eae83b700140ed8db8874b12ac7008eae845700146dc845503b703740444005874a3aac0ed81e503c23a7c74d94d3000a46f40b04005800a3ae41d28eab03d23adc0f28e9b03c2534c0ed8e9f01fe12744748eaf1c023a7404780811d46018c0e0878525e23a8411593349c0312bc2538ebb1f5a3ac2115c0811d4603bc16a82cf045523a61d28eab03c23a7404781db1d3e03fc0f48eb703ca3a6ca6980811d46070407784ab04421dc492991bd1d4e0b543c28ea525e207ac750449d88563ab40208e0104410e960028eb901023a8c0e080f101ba03bc16d83a51d36077c0f381d91d3a3adc74f808f01fe12747538e2b1f5e1f444744faf81023a8c03181c12a0a211c75884af09563aec75784471f5b0fd42e84e2b87724f6224ec3a51d36076474f80ff03ce3adc0028eb901023a8c0e080f101ba09a41dd849d11d307ec2dd85bd09b6114475a449d874a3a6c0ec8e9f01fe077c74e808f03ce3adc0408ea305b6018c0e087d1108e12ac24e8eae8ef71fbc35bc69b1fb10e960408ea3067207040b280811d460ce416d81c101e203bc3db91bd07d249043bd826504d23a847538ea9227e4f648c882a507723a7c75283a501fe024410e8deb0d6e18648c68eba8ef702047518339038203bcb23877b246e0404750822b9d4a3a9c0f5c2a5227d00160408ea304da23a407f8e9f03b2075c0ed8e9b1d3a3aac19c81eb1f5a46f40028785045523a647480811d4609b40e08e2b1d5e188421b917d05b63aac116924900f938ae7d78eb101023a8c1368e2b1d6e23a47f29049a5d63ab27f2c09301023a8c0e0877f0f061eec7da8eab03ca078474d8e9d29a656ea7d7c3f501023a8c1368e2b01e2472c0c2950691d3))) (q (ReplayFast.packedGroup 6 0x359c08e82f305da3aac75281d106724ca209ac63f1d3e095c6dc81350c32049474d806107ba0b8c753834b1ace0ba4752809105de3aac0e89283250210cc74e8139026e058c75784170e2e10dc260463f87ba04d41748ea50122359c1718ea70696049474d806105de3aac0e8928324de047400e81611b724bdc043413587ba0b8c753834b024a3a6c1778eab03a20ba475280910269130637d86351d710f761168eb704c2049474d8025005600147599423096a3a7c07a81c5022636e40b18eaf1ace20ec1c3c4311d590986012802b000a03dc26080f4845b00c41c38ea304c20bbca7883871d46098417781251d36074c2198e9d1ace0474116929301220dec752422d806208b2130c3871d4600c431f826106963a9c171822d845a186412d42619d561ed40b18eaf023a049474d863f07ba1ee4420926f070e3a8c0e984331d3a04dc0308d6700624a4c827800f1d4a10641748619290209823dac1631d5e04740928e9b0c7e0f743dc884124de0e1c75181d300c2359c3da9293209e548a3dac4331d3a04e41a58ea705c60d4430c822c8c7f0e1c7518337024a058c2ce84331d3a04e401887eb04b90e1e0928e9b070e0ce44378eaa870f1ed475381631d5e18fc75d8627070e049474d81d31ace04741169393252521be3da8ea702c63abc31f8ebb0c4e0e1c002833710de3aa21c3c1251d36047417082e51d4a3aac19c838707b923963188eaa8c7f18fc327c4331d3a00cc327463f8f6a3a9c17391910c7d1ed60928e9b03a6359c08e834b0f6a36e412b8e9f24a202444728ea49723189c76285aa91cb10cc74e81251d3604741bd8eab06720f743e0d34728391ed61a581251d36074c0b18eaf08663a746b3803304d216ac3138ebb0c7e193e0498eb1097a061c23f463f824a3a6c6b381d3023a49422d5d43122f61062219c02b004a04940b88033003a555488b422d82c63abc0928e9b023a0094015800501ee03d475984b509623adc4728eb082c716ac6dc822d0c32058c0928e9b1ace00cc012802b0c7e3a8c19c8eab0866031c0e981c503963adc74f8e9d097e04dc09c837b1f3e3a94753821d04d2093492e877f00fa10ac31e851f0f823ae2219c1251d36058c31f8ea31d520ce475585ab1b7210cc1168619066e359c002864f0f6a3a9c437c3c7076d1ed60928e9b0b5636e411686191ace04741a5826926ca356a327c2e505d63a9c752834b04d23bba31fc22d02c60cdc018864d0c824ad46ba45ab845a108400e8086886716ac2198eaa8b5708b40b18337024a3a6c01883391d461934a528258886710cc6dc84a3045a009401580051f3a03d417994a4886710cc251822d02c60cdc0928e9b005600c400285ab01be18fc75c827504da3a9c98c8ea28c7f1904751833904d23aac75386311d6516ae00282591d4609b41348eb91d4e18e48c28eba886710cc06580d3045a18640928e9b1ace047403e9295237a356c751864d0c823aec75c95310f8110ce06981251d36047498743cd824a3a6c012802b000a16aa116c1251d36047401994e708523acc2248db9045a034c065929524920f32116c03329ce10a475984491b723ab40208125088e3ae42158e9b023a0094015800508663adc0e99295045a46f407b81010f0a03d4753807b05c609b475144339d66539c0b181251d360094015800508663a9c2d5d3ab02323aac98c83391d4510ce01994e708523acc2248db9088e3ae40928e9b004a00ac002834b045a07140e88e9f1d5650949d494ed1d7508b601994e7085210ac0928e9b1ace047494a9251237a00047cd4163a9ce00742198eb302c6507c6dc4163845a3a9c019843309ea10a40928e9b023a058c28f8eb703a6057c8de834b0c32049474d8d6724fa3a8c327864d026e3aec74e84af1aa1058e1168ea7069600cc21984290c32359c75a8163237a1e1493e8ea30c823ae421f92a68867058c8de8785270a36e41168ea706963acc1e6c44720923ae20b1c1251d3604740b1422d824a3a6c08e8033045a0b9c17182e505c23aec7518eab1d4a3acc21984471d72187c1e64433885218641e6d5b1070f1ed46f5422d805600140bbc8d51d6504d66b3811d00624a4c19b825c824b05dc0928ebb05da04c41798134824b05dc0928ea702620b94170813582660e1a092c135026600c40928ea3045a3abc327816b04b908b60928ea3069608b46dc8031026604d41e68ea902623a7409981351ace00c41a78d0d04b90f3613a8eb91d520d3c12e863f248908b60bb80df278d0496762834b0b5605dc07981311d3a023c019822d1d6e12bc0928db9079a3abc43786190c3e10cc214486f879a3abc1a580df1ba23a84363843326710f361a586271ba23a847678eb2824b16ac03181311d3a023c6b3928325021e7c92083cd1d5e189caf38124879b16ac0988e9d011e359c0bb80f3026a04cc01983cd085618f475c85270f8310fc75a43cda07e42a2116d18f069600741e68db90d8e08b21e6c5ab00c604c474e808f1ace4a0c2988eaf079a3b0a2d5c17701e6037c0988e9d1ace009401580c7039e070c0e68eb71d3e3aac9d482571f3e0bbc75d8db91d4e3a8c13485311d5e3a5c1e6c4351fa905de0158025000a0f3407a8e410b563aec8c781311d3a070c0bb8eb10056009400283cd01ea03dc73b8ea300c6023c6b3811d0066) (q (ReplayFast.packedGroup 6 0xb4c94141c1a9ce1dec75c802300ce020411581c11d4e09ac1388ea31d42014c111803707f247da0e0c22b0ef63ae4011800502224c647519385038108ae3bd8eb9004600141158ea305023a9c088931885031dec764422b8ef63ae412b8e9f000a08ac0e38e291d5508ae3bd8eb929c21dec75c80230456019c0028111263643d475282e506e63aac3f0881905020ce415a8e9a85030dcc3f0881907420ee41b987dd250a0874140828f06291dee759845509391ade0e48e9e8c974aa431fc1d303aa4c9a31cc00525ea4c621d2cea9074a3a9c16b809101fe0cdc1a78e9b1d66409408c82e3000a128c8c29319005a3aea1d2c2d70122501c07f833700be0bdc31c82751d7251e431f903f00ee0e94756463f8efe2054a0e43a5885610c421d83a51d5e54bc75a46399d4e3c3c75583370696507440b8783208d14a6134834b26c1130674d81d10fc50f762568eb505a60d2c21a83dd1d4a02442608ea31d8a3a5a260ceb5086a498c7078eab069e3a6c0e88c5687bb0b4c1a583dd2a363b1475144339d4a071c82743dd886a3a5c6e1429582de14742948c78826f0a540898db907ba3a9c75c84b7086613047518269059e0d2c31f86190c723abc3258eb5026e193e1c38768826f04dc75b80d51dbd192e75c86391d5e186414a81131b720f7475384b7086613047518269059e3a7c1a586a51b1a363c261807d1c0a1dfc3c3813724ba20043258eb7049e0ee41dd83371e123aaa31fc295096e4d2a260c0df24950a5625b8eb9000a18fc1ee8ea7059e3ae42608ea908663a7c1a584b7052a3ad4228872f09b619f42e786190c723adc7578137039216aa14aceb907ba3a9c2608f6f1b720b3c03184331d3e0d2c25b86a5000a36346c784c300fa1e1c4008ead00820a543bd8eab120603d4327809703863a72327c4b7000a03d4768802d24c9192e35b830c852b1a946c68d8f05e60bb47558ea50fde0a547ec44c1896e00142608ea304d238e46dc4433896e001412b81171b7210cc134863f9d461306178863b2b4910ce3218eb5069612dc219863f1d4a1dfc2608ea305e2492a321c117096e333231fc2571b72130c31bd03f00f1130e21d8eac8983020492e8373246e186419b81b71d360ce49bc8eaa8867095c6dc80051a1201b402e8eaf00fa4c948298eb11bea186499143dd9d7212dc08c82e728160f7426b83cd082f3aa408c93d9219e1a8c18b43dd8c763a8c7d78db90c3210ac75680411d523c5c9f38e9f1d56380416d877f1fca49748fe8ea0879b135c2c884da874f3aac1dc92e282cb3a6c011834b1d4e3acc002806f03b6235475784370196031c06481651d6e4cbc25a806b1d46494c31091b32332104a0b2ce9b00460d2c7538eb3000a01bc0ed88d51d5e10dc06580c702ca098420b806b0c423a8a0b2c437107a21048de878902ca088419b80031e510bae7978e9e83b736e41a58ea705ce0b8c1708ebb1d463a9430f826d06e61f9442081db1d5e10dc7d141db9b720d2c75382e31d4609b41738ebb0c3e0b8475283730fc220641728eab03b60ad6040800502de14c419b83a71d6d076e74d834b1d4e0b8c75182e51d5609b41738ebb0c3e031c0ed4261800a03dc759802306963a9c7d68ebb11aa03d475784b1045a0fcc7584249906e414a116c4372989058e0e495048273111c75c8023000a2354a70413789563abc22383a4826b035475b84ab1d5e36e409a8445074a3ae4756843d149904d674f8eb50b7a2952092c1191f59035674f8db9024a04d475388e500da3abc2528eb1019603540358ea31d5203ac06d84a306723f1475083170fda0ad486a918b091e1362092c02d000a0494173932e805b0204016801b005e026c0118eb11d7212947578639088e571209ac0cb01a60204035806d1d463abc466910d04d2129402e83371d563ac403e8f090f0a0ee409a87d729a63a740fd85bb0271049674f8db91d4e049406580d3094604dc75181631d560eec1168337049216ec2e7920103f61b0400187d50c9a18ec3c18eaf1f2a3802124c3371d3e36e409280d3094600142dc82610aca534c74e824925c908b66dc81250ffd058e74f8db9026e3a8c0928163045a09862e28eb1094a3abc3268e1504b508b6a6981391d39058e0ae84a3000a173c5d0939d0c9a192c75784a51d6238cc29c4137824a032c06980d5119a443419b8eab1e120ee409b94d31d3a04e42dd81fb273a1f5c30c927c8273034c6f985650492058209bc4a3000a03d40408379026a3ac42528eaf0a56190cadf41358b8a31dc7c2412585e20bcc751910d1d550206002802b004a00cc0928e9b02c63abc2198e9d0102128c25684ab094a3aec75b8eb11d6615ec23b91870b8a3a7c5d084cb05e20b9c1798ea31d4e3aac24e910d1b7102062198e9d024a3a6c6b3811d004a00ac002822d1d6e020409a8ebb0c9e130c07a8eb3284a4cf474f88d71d4d04d61168eb7010210cc74e8025026a3a9c99e8eb2826b058c75781351d46189c1168eb7010209840928e9b1ace00940158ec50b56071474f94231d65020609a8ea302c63abc0928e9b1ace020409b8ebb0c4e094475582e505d63a9c7528ec506e61f944208636810303cc09a8ea3045a3adc0b18eaf024a3a6c08e80c706963acc75383cd05ce0b840af8ebb1d4a1edc3138080826f04d475181251d36) (ReplayFast.packedGroup 6 0x3a8c167834b02ca3aec0bbc4ad17210596759807d00f23a8c16781c11b7209a41a581370c4210dc8b18eb11bea3a941b9925d1f1d01e6759816505d23a941788ebb059601f41a581c11b7205dc21581db1d4201e413a8eb91d52111c2288eaf1d6a3ab471583dc80f310ac1788ebb069607046dc86c71d72111c7578ead095a0fbc020961500f1076e01f826f05220864985807882ef05941788ebb00fa3b240b282e91d4a0bc475d807d02ee3abc32093e5293a0fe4758868503b6383c2e08e131d51076e75282f7038236e475082bf04de076a0bbc1c11b723ab4218817702ca0ba4752807d05ee07ac7078b3f1d4107ae0e08db91d5a10c4020817702ca0bc475d84ad05d23a9404882ef1d560b2c079807d074a3a7c0f5826f1d423aa41ee872f0bc2188c26a41eb869607046dc9035215105de0b282f11d7612b41748ea501220bbc75582cb00fa0d2c0e08db90c3218d4756804107de10c40bb942683b70a445a441778c3212b41a581c11b72017c04080051d523ab42188e2b08263ad494082952506074474d416580d601f41a581c11b72017c0028eb324e23ac404981771d5e059425283f304ea09bc09b8ea11d523aeca8892631caa0d3c16986191d563a6c0e8962482ef3acc0358005096603d401780231d72190422393e482cb3acc035800502ee3adc25a905b01ea3a94011813702c905de759807d038236e4040800502ee10dc09b8ebb03b60b4c1f984a501260d2c0e08db900be4a0c940841905a60d2c0e08db900be50bc3bf86192a2248e47504177894a024c759806b00fa0d2c0e08db902ee04dc75d82d30c961dbc8548619007e544475041db8c7e074c966417780fa07046dc8005004603d425b8ebb0c3a0b4c27e916280fb01f475941659d761a144b7407d9d4e001403e8eb903b612cc0f58ea302ee01b498d8ea5043a111c26d83cd1ae2059418c831521920b941478eab045a1f749428f88845b0c540e08db9263e37ac750833705623aa49ef836a83d70b8c32095a482ef01f475c81db0966111c09b8ebb000a01b498d8ea505b20f346b88481043a05dc2488eb11d5a12a434283f108da213c96e828483b7059403e8eaf045a3acc09b8ebb03d6076c26b83cd04ae105c24084ad038236e41708ea502ee12447588ead0d0a10c4236931d0825095e1f78eac83b73ab41f781c11b723ab4020842b095a104c420878903b5092626b83cd09b61a8c8e041eb84923abc0e08db91d5a10c4757807d1d663ab41f781371d7612b40b281c11b72017c20981eb250218c412b83191d563a7c17080ff0865095e75981c11b72001413283151bfa3a820f5c4ad1ac63cf410e8ea103d63a92124d2bd1d4508b67578165094603cc79881c1234636e20bbd0cf1d5105960b28ea30c3201f475c81770f663aec3138eaf045a52747598d7109660c541e6940282ef0594751861900fa3ae40bb93c3062e3aec07986271d5e08b4a4e8eb31ae20f3434f849e845b01f435f41db9c020baa0bbc1651d4601f41878eb30c323ae400281371d76189c75784b311aa111c017842882cb186417195152a363acc9ec8317071e55c203ec1c11b72008c03e861904ae059475186392a2a180c750803f29ce3abc30e84371d7601e425e877f04923ac20b2c07d0046001430f86211d763abc17382c280fb3aa403e816501d64b5a0b2c1c11b7201ac751826d00d2059475582db098101f601181c11b720014135807d04da09cc12b8ea31d423aa498c922f069e498c25181651d5a10f40bb90731d5d05de7568eab1d7612fc25c84b3083e3adc24d8dcf1b0901f61358ebb004619740e08db9000a05dc1168ea30caa098498d80f51d4a076c172809106e63aac3ef925d0efe01f40e08db9087e3ad428f95311f6a3ada116c17704d63aec01181c11b72020400293190946109c7578eb3096212d4a658eb11d6e08b49178ea1068605bc0b2422d838236e41f9822d107a2064049843705c60cdc31f876f01fe059474f8357074e4b020bbc023000a0d64751863905c654547508603068605da301c1c11b72020407f81650f3a3a7a207d21b04b50d0e0e08db9086e00fc251834286b309ac75d802303820014130931b01ea3a940ed837324ba1dfc0e08db92982070403e8db884c30b7401181c11b72001407984a304c20ad40bbc1771d5d0ad621b876884c307046dc8081000a0594130883f24820d640b7426b8046103a12bc1c11b7209b41398ea32a2a3a820e0cf9d04ae3abc3bd8eb9056a3a8c31081c11d76008c03380050c063a9c1358eb3096e03d475682ed085e3a94a6483728c07070475d877b1d72008c033840f800a049475942b583823aec3bd8eb90046019c00282f11f3a220212bcf9d299907063bd8eb90382186430e8eaf04ae3aca140c0852986371a12bc11329d107063bd8eb903823acc8fd8eb504ae3a8c1408ea104ce4b12140ceb303823abc256877b1d723ab421783ef082620fc92082571d46044c7678ea705023a9471b837285030b84a7c4257850224c40e08eaf095a1dec75c8eb31d5a10bc1f784131082044c03282571d3e546c75282d9056a501c3d0834b1d4e0b8c12d8d0b062d0ad6a8d8ea50ef63ae470f8e0f1d4e0afc750827105222d1a140c1c10ef63ae4352802300ce020432a828100a6088c01b8603081d0a063bd8c388457)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a9c1e382d5005a3a92001c00105a23aac1668ea505a63aec1678ea31e1e459a000c007000650940004003801e3a9c0e08db904d2000c75140018002070400780070236002c7588e9f01aa3abc0028e9b01be36e403e8ea3001a1dfc3d7925d02ca134409c81351d750596a4e861922fe0582005c0051d36070425484a7001500360068eac80fb059400380df1e4607046dc800f1d4e001c07b92390efe1fa40bb807d1d4905de0078ea702ca000406a8eaf22a6459c32088e88007003c7538001038236e40018e4e82cb000419b81651d46001474d8007038236e4759942502323a7c4668ea682cb0cdc06980051d36001c07b81c11b7205947508eb302323a9caeb923882cb001c06f80d51d5e570c75c822304b6003c753864d109903560028e9b000e070425684ab1d665094005cebb01aa3ada001c223000e037c0e08db904b6003c75382751d72570c31d8f111d5d0006000800b1d46000c7878007038236e49188ea104de5342001c0051d36000c12b8081a84a001a03ec2192595000e000800b1d4602040028e9b000e03dc0e08db900be4994001803f25263a8419b8164801700040028e9b000e020400581c51c81002e0058ea7000a3a6c0e087711b71002e005800100fa0206048808f1dcd01f60028e9b000e045474f81c501ee07046dc805f0ba5002e00381c100fa36e2000c00729a2002c0e08db9000209bc13481771d42088c7514001800e03dc0e08db900be001474d8eab03a2000494187df24de0204751833903b60044ad84081801607046dc8081007e3a840b2c223000e037c12c4081800a3a6c75581d1038236e402f800701ee0004932400d838236e402081648003002c75580051d36001c06f80910002003475280811d4208940bb81650efe49740ed8e551d45076e19c824a82ef001c06f81c11b7209a412c8ea282cb001c07b81c100ea36e2040c00b000a3a6c75581c11b7209bc0408ea306722592040d50d00173aac00394d10102002c19b80051d36074400394251d3e1f040af4081866e001c07b81c11b72017c759942502323a7c4458ea680fb09a4a6840798ab20dc2016c2a50629003e97a8006800b001c97a800f1d5e149c75a81c11b72130c0e08db91d4e001475185290faa3acc0078eaf0a623adc2938eb51d4e001c07b81171d3e07242de81fb1d520ee41dd8eab069a2f8a007cea7000a3a8c16781c11b7209a4016877f106e49740078eb302ca093400a8414801f00b43bf8ea7000a3a8c16781c11b7210d47598eb502ca148c0078eb6805b07046dc8ea7000a3a8c134800701ee00b475b85231d6a10d431b402d859e07046dc8269000e12ac01681c91c8100b600380f70b560594759400581020014796816e801f12ac41b800701ee07046dc805f0832003ca1286b7108d001e759802d000e3abc036807d00f23a8c16781c11b720d2c02f80050966076c09b802301ea0bb4752809103d64a0c3c1817683d7076c0038eaf00da12cc0028137004603d4179822c83b707046dc807d00f23a8c134834b1d5a01040ed92731095076e0f580071d5e12cc10e861908520fb40ed8eb11d7600140368251045a535c7528685005a4c842364257838a3a7a10ec1db1d623aec0038eaf096600140368251045a535c752868500f23a8c10e807d059e07046dc826906e61f74942828484a301f403c8ea3059e0d2c0ed8eb1012607046dc805f005a09a4756804124c908b675581d103aa3a2a0f5cebb000e3abc03e84471d91076e75d802d000e3abc03e80791d460b3c0e08db904d20d2c0ed8eab03d6527421584471d7213043cb853103aa3ada0f5c0071d5e18642108079000e3abc03e8ebb03b63aac0168ea3059e07046dc82690696094474d85270a623ad475b81d503d63ae421f879683d7076c75580071d5e00b403e834b00f23a8c16782511d3614b41fa84b30c7a0204002816f06923aa20edc0071d5e12cc016806d038236e403e80791d4609a41a5800529ae53b47528eb9088e527430c837329663ab492e80410efe3f2c21d8eb50a4e147c74d81d31d6d00b60038eaf00da01f403c8ea3059e07046dc82690696001425181db09823aaca6b8ea51d6600b40f58ebb09523ab47588041293a01d4223877f1d72497430f837283d700140038eaf00da00b475d84a91d625294938402d83d63adc03e80791d460b3c1a581c11b7209a40ed84c11d56001c757806d005a4ea20f5c07d00f23a8c167834b038236e413481db09823aac0038eaf00da001425784a71d663aec75882f324e1076e0038eaf00da07046dc807d00f23a8c1348081000a05bc19b85311d6e12bc2538eb31d763ac409b927105da3a9491b925d0efe05dea0d8eac800f05dc069800682ef3acc0e08db900fa0d2c03c8ea3059e09a432781658c4e05da003c16500d2076c25280071d61076e759807d00f23a8c16781c11b7209a41a585ab172205de31081371d75001e75981c11b72001493883871d6601f403c8ea3059e07046dc826906963a5c75d813705da188475283730fca4974420877f082a001c7e541659d6601f403c8ea3059e07046dc826906963a6c75481650c3205dc75d8137004610dc15a84ab1d6e03542ea81db1d564ea41e4963c83b709a419c92e90fc249748de877f2b62000c7e5417780fa01e475182cf069605da0b2c07d00f2) (q (ReplayFast.packedGroup 6 0x27444f64eb9812e40e24e8c9d10326063475f45eb8ec617aa75bc0a100013aae14082d48aef02340498eca87f715dc25d83fa8efb1aa43be4c7d87160dfa323c58f0a2d19168ab85148c77170463e44f989fe0e9a205c4ff0096102a27bc6fb09f213dc01b428180a6468406f951104460a0431d864523ed0a0675582810c8d3aae8e480532342037c75595108c8f014c8d080df2a22088c32391f69d6b1a8c1284b6f96960c0c5b74eb3a7b203cc3b445e78b0e1d7c27887130b5a179c29b43458bea1a9c1a24eb18e0e4aba757c701028a425a756c67b0e6d3aae33b895e897b12f423c4ea9830e13e409d4281889e450c32080350502037c12d4e2d813238b2753c0dd01e2136a752d0411dc20a4c8284ea387120dfa6e1cdc323553a8627885369d3f442c86d908492eb25d40004e9da28e1b1c86c4075807a03fc03a4e8b88623a2a74dc31521811da608c84da8d7f1da435f4e8ba74601049f84e81995a4c7482948f391e6416273bc69911b1396e90f86f51fed0cf619e83be9c9f54fca9e4e4194f62a0c2a08a7e9c73154c9d24e378e123a4a715c6fd24cd38a638386670e41389e0f994109c2b19dc6c54e0da0be430c13190809c0b17f40bb4e038d263f3a6fec5f50ae937de2d885ea9be71a4c7ee45b38b66378a6f7c02b02a137ae33a8d4c9b9b1aa43498fd89b8732946c44db98d2647fa2f3c5eb03b2179a690cd2105de213a6c7c0e518da1c6c92f8dee9b1b03e49cb4d85959a051454045e78bce08242f54d838cd63f3a6c0cad5148205145444d7d8eaa4b3a6bac6ab04a935c637b86309acf1bfc3808b549ac71a4c68f4d5ba2322a926a8c69316710b6e3498a8685af0b6c16b906e9a9f17f433e4d1b90322b92466c1c31199343634d88e28cab1c2c32a42b186520ac21acc04106b134261c89278968b1a4c5a24cfb838a3832675c1dd27a933362c3916892df00c44b74cb784d2540a656c4a52c45192e222864a98f7046435b47a18ec61e8224ac5cb092931e608c93c488e3161c2384c5f81f2489a477c03b11dd315e258910e986712f49824c0d831a410a5f1c55128fd25960178964975b1624a2b433983520ce2508c45314210d0e0ce8342973b13a49844b918e7657825a3c73b2d1d2cfe0338d4e94270e3467d49bd89e230ca4d7c7012cf1087e34d821e93230fd489e49718dfe550a4b7c01d18f5137634d84dc92cb006c68d48e98bfe46b2056c0ad216d192e259864a91cf1bf43808c5c8a0b042428248e580b24832466c0fb293d22ee6b6815491170a4c93d488180b2054498b94dc90df0784a6b42ed85da50fa435c42f1b99213e3788e02909b213471384351d01213689a911d08763a1a41fc5910d3e132c24c483b85de097a40cd4bb1559205e0f98e1c8fff251401447ef8b1239ea3f6c6ab1fb11fae12d95150c0218423f4c44b0ba11f962cb8e7a8fc71fe415147e18d4a3032290c1f30a41095634c86ca8467095411947df8ec6164c1c894b104991f76a7187208f83164c8fc456d89c254f42b687b5827a26f23d9c5fd1fed1dde3bb95468f4f340416447598eb2479c36747a18b264ff23cec7110cea1cc21dec6c507791e5e35182028ef71a6c3d1477182e233e23b7c69b1cb51da635486ab1af91afe6c086a71b051ade25b84da8cab17d4358862c82f716dc0bd464f814245bc151464d94261b2a325c5e124fd18fe08a82108c7314e40948bec8c6f198c4b84635871a0604b54463186be0d84177840e8c071bfca31433da4120cf22e9d21b18c516ae38485a98dfa4aca294c1f3117513f639d8bac89a322cc44c857489871aa4ac844c188a2134a251c1c503f110ce0e292d0884f3764ac3816b29d500162548004883f037c9df4417947a2b440a28a848827042406143fd8942162c23f849a87bb1d8cad143cd8a9221a443588370faa104406980cb03f10e9e25585bd082250ac2a443a590721e0420880cb00ed0dd629d837508b50e1e139807b2c32102a1bac4b108ed0dce25385bd0b510d6621d8fb3252e38021abc1210f4d0d2e0958188868704ac0eb818886730424179c055017d0bae695869d17f10ba62988e8c85ab014c04342c3a7f2184a15fc3fd08f90ad615a90a520da099474c42b5935e3924139903c8563581ca5c83a90262546c1b2429b8bfa19dc30942978e0a2b8214ac9910d990a162e490e484d700cc010815084c312c4249847a84b34edc568400b80163bfc77282911ded095e3a2874d07c50946265919c849b1d8c1c8946e845b1c543b096132422595c1af83e306ea317a115c6a309ad087608c919483d70a6c9a8832e83b71a4c47341c18d4e198436541778d4218520b2c39302fa0e1415581b4827346e4595413782464dda09ac7470e8a126424f811b821a02f206ac38d27d9034639f86ff1739020637b86ef06b901f64998cac805b04ac85c400f820608aa006c39107cd002e00590ab052e4152005c29905264112003c74719d500161f894da8007042c15394f28003000c19b800b1d46000400394e5291d000e0028e9b038236e40408001000e03dc0078ea702360b4c16682d100063aec7528eab1d5e04dc21b92a706f61dfc9b18e9c80173aa40038001059e3a9c16d8eab078e2f8c0028e9b038236e400380f700163a84978877f0f5e00040688f668017000416d8eab059e) (ReplayFast.packedGroup 6 0xd42107c0e101e2083a77bceab08bd3bd60a286029d9f3b3c4da4eef8b0e1d42773c543170d05ee278817a850b0c941d4802905093b9619283a9050b581ca5c933105090a06140845c9dc70ecc1da80f49dbf0e2c1634ed38a8a29ea768c8e50a2931b62648c6d01e93b3ea2495f69d730c941d4933b2c0d3a5e2d696408c9f1a743274e1d8d923872741c39504fa31f2730c73b24490ec61d880f496e313cc5b84e5786da441a71bc6a904a938b64a0893e9c532014b4d92a09bdb0e4c6efc0bb0b3206ea006c763040a00323efc2052a8a1f7c3d04025804a38c26e9d33106c918f61fb863c9b7313a45b8420981c203c41044dad9e0643ec24190ea8c230e4c3084d8fa67e0b0268ac31f1b7123f647e8a3298db081c2f846458216030a00cc0190c89302600c8e2c97d7006475c44f7803213da31dc0190c75239600c88e4974300646c7486f803221ba3efc0190fbd220600c88808587006416146b980321ae25b8c01916e1109e00c8426969b006493841258032049250fc01928c916be00c85ae942700649fc431380320c4a4eac0192245273e00c9202938f0064919431180320c424e2c019142526f600c89bc93430064604495980322e824a4c01918d9131600c84c492830064aaa493b8032563a499c01929ad24ae00c8f9e924b0064a1641ff803207fa48fc0192751245e00c93aa9223006499740f5803203d2264c019099100de00c8036921b00648ab49039146225a47ec14514f523e69d885848fc319747ec47778d4652aa3b7c7f90edd184635180bb058d141e099923c87b7150c7e743cf8e0e16a21e5c73d0e7634521dbc38d1efa2faa19cc18107050aae33e8610834b0e34a4240ed83e62ad2075c3070eed03a670d89591a19036e283825480fb010407f94ce80db1a7c8ce406b867206a40a88155025e487a034c1152015017608c93188033006402e87612952245a033c3ef080d006600c8902804f1b6c3718dac8033006448b40258b3a1e8200cc0270fc224cc495842b06da24ec7418019123e24940d291e31281006674180190fc200942c68066804f1f8449980190e9e1d1c495805d1d06243448f893b0a86580447e858d124a1cfc270802707ca0e54034891122b2287c46385f3101e2304af886771ef501a607680e90b720eda013c92b01da03a40f68069122216e401340698a8637b48ac401980321f8477140679256582429f893b2b4e247c03395db129100663f0801900fa14fc47e893b123e019eb00890c803300640f687e1125624ec48f894100ce16742cf8ef91249019e3828ed2804f0174036806b00d20edc38d9483079223e2012c06d00d256ca00cc7e1125610ac0128019004e055c49d891f122206944a09159119221cc02e8391037205c4a9695f71249009e3f080250032055c155807d08a203b407580db00d6019c00c802709b252dc18b89a0855701741c88019004a055c0df87e1126627141e582ab29710f2e02e8391037e0f2c9da83a900190f2e02e806b00d20f2c1ed83cf06b50f2e02e806b00d23b7c1e595f8938b01741c88019004a055c0df80b7126603ac06d806d00d601a418b80c1138a0f9c1b287450df2520c2e28dd2938b0ea402e49bf9ea2377c1328f48925f1c2473f47e18aaa24eca6f89410b3a4d9c3f0892e93731624a4449a1848618a202ec9a100ba245cb0b83709343245c76789a0936b0e347c049678cbe259a4d3c6a1275d268e2d695948fc301b403494df1b1216743f049a186e201724c5c1b91df606d24b3c70712cd25de3538a8692cf1a4c35387dc92c70c7c71b4737872602ec35182c8818f0e4c3508c3c80f3031c03b405d922e017448f80790caf163c73d407980ba247c771891680bb243448b842b00ba01e439b8933127606944b1859d0cae1c144a046578e46231c8af86571281258e37f806d00d20edc29e90a1122213c4a7f9159124a08d4464873f113e1a4430a47378aaa1cda32bc06b00d22d3478683950cad1cde036806b00d224eca6f8d890b3a25043f0892f0cbe38c41ca83990caf0d6c48843b780da01ac034884f29050176035806900ba213c72b968880bb258c07580e9076e1cdc03c80ed01b6195c18c86c1291a0e6402e896692c757d439bc0eb01b60c6403c80e900d601a41db89770e6e19e407580ed0d82036c18c898b134e258c355960f218d262e03c87370cf203ac07483b701da1b0406d831908560e644b34977936a25dc1838fb692cf01b403580672176439c8718e6120ee0c1c17e830b1d2d1cde39b80eb01d20edc03c805d00da01ac4d189d50732195c76892f3139d01e64dc807912ce3ab44e249679dca26fc03c80eb01b601ac034806712ce0c647148c451192231c11a880522be262c4d0835b072a41644e3498bac42262a772c67700f203ac06d806b00ce259c18c8a149dbf01ac0338c449da301ac0348fbe9d971a4c35386ca80f3271c7688ecb00f226e2765c06d00d2537c6c4859d2c123b2c7a14ed1937215544dc806d00d2537c6c4859d1d962714767c67b1a993b2e3f09367137d1f86036806b1ef64e6432e87e0815f08040574ec99d2a3bd489b4ec58e0e1c245b34da19b425252761c235260d25c64b883310dca1bac92d455f8cf6157c48048a78c6e229c3664ebf8cf6341c33d87311d771bbc30949ed8dde1bc42af91e093a3))) (q (ReplayFast.packedGroup 6 0x38ea244c67709113df62fa86b10ae93d266b1889e9e7b1c7433e4f318e7a5a12796c6930b513b9e34f8127260d2ed67738a9b1dce027c3848aad0e42231c469915f10522bcc9e78bb50d8a44a2773c09f1dce1a4c792d129153d3be68948c9a9dcf027c39e86930b553ac653f85431505392e37e8e478d26311a714c5fd127d380ea5b8ceb8e6e01a43084cb18e121c7c71488c8995f25bc653c181016d327e39e8e0299131cf42d54bc7829e05345094bc38d4e0952492c4311cdd107e20f8924977b58cc51645df8b2e177a584c0f91611060e0158182973f17f477c4b998e0251a2057c38f015d179e2ab85e6911703e44454b878d263ac2333c6930ccd281e33b8a068c3719dc30d47c18ec61f020d2c58d034927b633d89ec96cf045c675496f806625ba5aac5ff09bd15de047857689db13b4b174b438e7a54ca116c36704590e1e02f9264807f00fc1c34a1f812a287a594c69322492c26023902a8fd7073c89d432d85c61faa0b2c32d02c9070634981c086e707241b949a58206424a00bc093002d2466ac290de8ccf199c89445af9c9616ba46dcaa50a8a2a82013c09f1f9e009cb1d46838a8a2b5a32dc73d15e5116601984251c8d056e210871709d218e4a3f40d7a666511a04fc4590cbe19b40ad828116ce035c04f82810cba196a0adc09f02b6197422c828101ae196e34180288913186c32d8a0682b7197404f865f0cda236c22c8281173e1cf479e815b0911236e3498b9f1a962dfa22cc66d0cbe027c32e845914ad1226384865d17321224a7f8ec31e9112265cc96a688cf1d143a482c082ff05fc67c44598aaa1084178845886370acc18d43058cda291a06bc0d7060a3cf206bc0d70cda197c04f82810cba0c149d38c5902b50c1604f80d72ace1d2c73d809e81af035c18280d70cda2d642a18b54860b2a1c33682811f1e2d3a06bc91901ae352c04f40d7923219b406b809f050219745bf8a49060a14fc5a143059efa2c820adcb67173e1cf418240d781ae197426f8601260e1a7c792815b0b2a3cb20adc09f01ae132c79840d79e4a2f9404f80d70fde197c6c8809f0cba119c1828a870aa20bc40ad8bc718c1119e32f809f050219742a882f102b6327c6538caf191222ac65843058dfa1d0c590831f101a14fc773832e81af027c32e80d705e23cf206bc66d0cbe3c945f2809f0dfa197417880d71886236c45e87431642121c42d8779101a58841828b3316462cd45948b090d5213fc367829909190c167938b8681af197404f82f11f12197c7928be5050232d458b8caf01ae32c2178ca070c360bc494f40d78e0a1bf445e877911b6216c46c889522be16ec32f82810cba1aa47ef94ad0d9e51440ea82d117862ef44d28c83060a0284244846708d2035a5e1ceaf120e08d43748b4518720a445e14f898ca64a7c7c44f8f8e1251727c4c09f0cba281c48c4f7d8e761cf45df96771af12e9639d8ba49e63352c48c4f259e620a0404f865d0d07108468585fd0d06186a4e3c17d006d060e1c58033003a271c49d8287030603d26e0cf251d8237047eb4f2d9e5a090a7a1c73d177e150c6bc4f11994e150c64a4ea9865a3aa2743c0331c8f13cc5f64c81872207f464083e69c5b008405e4cb58e761cf465a461b8e2e55da04fc09f0c35344e78882c096a30514aa0485d863e241a04fc85d013e197401186a11a2617f48598e2c90bb19ac1e586fd1efa1d0c406885d1e8608d4b108b5090bb19ac42e4cf382e206625ecccf317a61a545ec4cf38d2e1a746794b778d464eca2edc5db1c8e3a1a5b9c36d0a9e1f7a04fc5fd013e19745a8866b079641d411a82810dfa19b45b08b7721a2588204fc09f0cd619b45b94f8182aa000204fc09f0a8a3df432e885d1f022d44af28c389f0315141e586fd23712176140885c9efb1a4c34d8bd8813f3d0c11a82810cd63df47c08a8718761a5c04f4f81846a0a04a7f885c9efb2ee4a7f8ba89ef708140144f6f872652627b3c10b05e52bf6a8d8afc9def3bdcaef4d638d32358a7a8c05700b206fa2e0c0371426170279ec66d1e793cc63368f309e93197c62c49198cda2462699c4f51a653b9e11a8ee69d2f164c3b191ee9aff0c944f84ccda7ea4ec474b4c598d261a6469a4c438e761cf46bf4bc7988631644558c6a850319b41408f308bdf15549fa8ccd08f10a06140865d0e3217f47a18f490bde2f1a7a4c66b14990a0633682811e613cf632f8b5a9dcf184c30b86f523bd2e66336865f1dce2e62798c65f14ad3c8e3778364974b1cf45d24ed18066008491486a11e452bf612d82e30581246632f8afd1731194e06f80f309b1186e33589188503186c1408ed08bdf014c8d08eab0bde194a140c5fd0e32197421095df0502184a768cf310bfa1c647a18cc124523cf427480230cba183c3a58ed0878b0f149c54f3d9e861c74711823516a217f432e8f3d0c1d3d0e32e8c38850b333c1424f3d8d2226ba798c65d12bf17f48f9461b8cba3cc430d8d4b09b217bc210895e9e6312cc25b895e8c37197430d84d29e5f17bc35b4f2d803a3c26784865d1a26008c30786f50dde3b4278bce7b0aa2162478b85369e53375c34b92b89e47008c32e8a130c1d3c5e0f481a69a671c6c6994afd96b62bf4b028b869e2357bc1624f0f92925672784c65d0c2d3bfe16a86169df317fc6e1435185c6) (q (ReplayFast.packedGroup 6 0x255c1a54401950e1a4c04f87091f2616a21e7cc830d323be21a5c5431f39097e1a5829b013e097c29f8d6d08020f3c0bb85f3152a2a6454890a915350f3e12f809f0696100414d853f1ada529c5f283cf15311006384840104be14fc6b6809f0e4223244028b5309c61c2439088c9100a2cac5f289930b512d4e384853f1ada027c54386511e59100612f853f06960a6c04f8ec50e422324467877916a62d6c402809f0802138e0bb86f51df9097e1a5829b013e1c7412f86a102ee185c37a86ef214e138c5d482f70e4a233c3bc8b690d261b4a5b4cac716c71a643694b61993e2a1a271c34b0536027c39288c9119e1de45a984e316b72d8c5cc8b6889c7027c1a5829b0e4a233c3bc8b531aa6138c52c4b5396a62a1c5e18b5a84bf027c5ce834b167a1c2438f88c908022f043a6874517ca0a6c5da871d21e243e45b08bb904bd2d866b689931f9d097e1b6825f16c24b7a59ecbe50dfa1c944648b3d18ea43e45e28b99177531d65d38f31150d2cf659e8f3116d12f061a58e150c2a1bd437790a70c2e027c38e87090e3e23242008ba917730bdc384871f119e1de45f286d297532d841b68e0c96c3115c1b68c44880320143848be50dfa1004aa885a9027a1cfc39e8b6096770444164434b869624be350871d28ed049e16482c12b92476409386288fc71f8c404434b973a36845d482f7013e1bf4497854707960d2c6118c748697151c1e5834b0b5524be5ce84d3167636845d4864505ee027c4978bb91782321c58a823b01423b825dcc53f0e121c844648805165633f45dc492fa1ce24bc60b4da1813e2e745f284d3220e36826d8c70924262caa5d4cb3b173a027c8858be5175236846d88bb9a0a2151c1e585ab177141465e08709222616ac09e873f0a222fca6d8cb9d09a60c0411d90509b43134c6d88fce9753134c04f86fd21ea36841808ba90a8e2ec2885cb9d09a6027c5f291078a7e1c747e7836d1b5543e611d89aea1eb027c878d58d1b1d439e34c8c4096c326e45c94b3b813e2e7459d44019f26100259dcb410e3a0db459d903f079616ac5b04b3b9682439a200cb3b08022d4a873c4d31b563f3a872c6a10591438e1c79498a1bf44a452e50dd8d423f526c7cf931f9d354e3498bf18d322b1a5e9c6fd113e32f439e8d3c86971a6434d834b17a52e5e9bd8b968a0314045ee8cbd17e1094ea8d82531b1d2e268228d630d12325c6a985751711334e6e995d297e3334c8aa8bf0a1b32bbc5c38af29433546c50c46838d062af25eccbd90a8a2f7286ac67d0c2543463b18eeea19b4e1c1e3837e8bdf1d8c2f750cb8d264a227e1c5870afd2f463498fc2887f134c21f4b6f97a22dba85dd0bb1f9d432626284a0845f08bc50980e504b5430e50984f6a1770f3c12c50b995be11a456442a98552003285bcb01170202845a54bd1860e2f4218dc05706352e365c682a2a157138445f4f119f9e3c442d450a98d4e11a4594490388d2240a5e8c30117a1240e78a89030c6d428697d96550c6d14a61838528a07b13242f842ef91fe3e7451a40199372006212fce1f04be0bbc81e83e681b7036c2e34b418d361a645a046ed8bea1a9c376446f8d3611ba84dc6930d4e2d0a799c0d901093b1e7638f33000142565f28fce9e8f25d47a35093879e44a45774885910a2362846ccbd288a422e3838aee9e231c1c3848f10a0cb3f3c5f0c54715d1280e5018cd48697151c5f041e1870a07841a5505b81de0a340f0c37f03c20e1282acaf10d522bd2827c773155d2e0e5c18a40a0931154250420f841e4b1a823d4d9093d4036279900ca08b4114354915aa08b43746ac50298d362fc247cc51f11f12e0e57381f3155d1cd63af873481db03b455043ff97060ffa7c3cca522813d0e775936b070126f639d8f4282f705ec81489bc9eff0fdc29c4f3b8a5a0d824e5c09b012a36b44e54e95a08a14da73eca91048e2b12721ce432135396686c8e59087643325c1cb83006611f26e0c1e30a69324e0508c9293a32744704443f9d2a370421f84391cf93cae21d8e089bb7091c51e4cf19b0e38242188ec70002376c0c78f2a96e333c45b880369e733dfc2188f869b9f373c7bf4ddb9e7210c479d42639bb6098c6ee4e959b8244bc21d8e94a08b03c49264499893252742ed50438a1e1d2c30a503f94b6151c52a4e918966136a6e0d12b1d2210f48a249d193a209946e0502988ea03d27eac58f238138fe8148fd49c7b38fc2168e3c8c3b187430f862121f1187683d861d210d390e721843b2115391681f8e44a08348bc91883e2a07f42342189094a07b037c077820a8ecf0a943b3476989661da2764c03d007600022edc5db1d9140e629f843b086a432c1379064a06b04649f7464d8d521932815d0f12c6a39a2812c69f27653a7674e9144a0172e042348b949fab3f548764fe58cea55d27ebd0f9210e18848854fd59cd610c48794fcb99560d827e2d05d1cd2099483f4fbfa20a39a421e90ea89a3134412a4fb78aaa33327dac58d29313c3e5098f0e99eb59543904019835615ac2ca869f19ea515402b80190d7602f4070810d08fe47aa7d9c70515153ebe34c8c8a9f5b0c1c6684fa981320254a9c4fa3880a0f2a7cfcbbf0b513e7634c82550b8e16fc369915105a6072492a4f9b83561aec12080189f2b1d943cb4f8f813202541634f89ab92) (ReplayFast.packedGroup 6 0x38ac61d489d8e7a171c6bc465186e21f0a227c3951139009e012809f1aa6009a161cd851471009e01390bb0db61b9439e8a87256e3a4a013c0270a7e33342274027804e3edc1614027804e3f3c39f873d0ca2446cb1d444f9b2216a43828707166a31ac54d8d54858732f47e786db0dca1cf47c98bbf05862d4459c42e19f9e1b6c161c71f119251145e98fa3177d081e103829b040e0b843f282c285df1bd45e3930285c300941d482e111f61a841618391040e009404f8e0b2972581ca0c82ef11823a5c13e8003219e05dc30b81a300b6084c227935d0b3a264c12c936721b1264e6c88d531f9d23ee16182e10d420e441609553059202d4460c289138a17fc0bb42e1804a0ea446082c3040e0094014855505c12306161800d00510b0e01283a905851f0e37a8d708de31c84315d2ab21150b0e10382c305360094177829b064a0e24b038a190aa235b499883650de21bbc82145eda972581ca8d85ec8587081c14d82c28a331aac3538af28587146416189bd013e18aa161c5190772027c39288cf11a21de444782c30f850bbea5c951b22610b0e6b182db0586580451d88fb05dd22fe3558b388a3300941d48518913b3164349869920b234f228cc5190536081a28cc09f0a321a841c790d11b2218ae6a990928a33009410385190a7e0b8410385190a7e1d8c04f889d0d420e3c16082c907ce09f439490d90c2a4aac2f985e5119e116c44d840d225218ac62c489d804a2f9404f94b904fa44a486c4519804a0ea401282070a320e3c35090d11c2a0c94a5c951b0e36334a170c3891c1652e4b03938705c200c43b1931525fa4d1463647c39f9e32f432d4519840e009404f8fb70827364484a42078a32104c2cb969f040d104e38e84010a32009438d832507121f0c71484128a3324bc1038bd9013e44a43414341827a3f3c161cd6306820b6a103c71d0802081a155c6a11d2d081e1558029040e0aac81a802505861c642fe82050b261d8c19284e30df50aae28c85fd02ee009415585188f870c941c483a914121bbcace45eda6620d6a28cc71d08020b0e10380250e3a52e49c3860121a9081e10385fd02ee0b0c10385fd02ee009410382ab8bfa0aaa271c5ed0a3217c2119c32704650aae1928ccf1dc9081e10382ab0f860aac161c025058600a2155c71d08021c7401282ab004a081c38d838908270c941d48e0b2972581c50c8dd3030e1624192964f0e364f8450983651d7a148c5d64207840e027c38e856309a619f48a242ab87120ea450482570dde0aaa200c6a128ed081e103802505870ea400642078e3a009420081550e9a1a843b183a91c160f9c20982070cfa435404486ef00b60ac416144698b0e268a200cf3d0c2d049e1928cce804b009404f83db1e49009601281270e12027c37e872111922dfc44f873f0e7a2e4a093c4e3024e00a4093859308d2027c20080250e121c8446586fd168244a45cb4401880214fc0938bb51ada2a62200c1270b2611a40128127176a0e441028401113a027c658489d8ec62f9404f8a8719962d7a200cbe5013e1c2438f88cb0dfa10046c887a28803049c54c8bb4804b1004093802500521f0e4d387c30dbf165c0bb8bc71af510060938bb5004a1c745b9402588020c7c3848127004a1a8444e8bb5117e551c4648e9702ee17cc2fe89930e121bf42a186df2156265245fc02502ee17f42f9809f0e121c7c467889b1192228c44e86a1024e0e4c6c888bf1ac62e24822827d2bba1f7245fc09f0e121c7c46486fd08020c7c01281770be622fc2fe889d09c2230469490a11a4d26566af90a11ab9264e6b1963b1e6923063848c1a913b0094271c89d024d11a635091c11769009620087092a9a049c0148bb5132614fc3e08a990f421994aa2839117ca1004384809f0e42231c40784e31cfe0bdc0068395075623040129069132a2fa42348c0a9327049c5da8a9917ca100404f8db113262c82271cbf709c62fea54cc029040a164c1c88cae913b16340c0916102ed1ed668c87b52a790f3e0a28341ab2e3f8c38f425f8dc63f3a093c25f013e0d0409383cf196a0f6c5da809f15322a6c5a78c11150e027c54d889d174e35dc60f489d871e1a848688c1508d2381444e8c18953705147154a99996a0f6c04f86fd16322c345888af715322c143d185a9047659aa54ccbb5071e1a848688b1308d2381444e8b16824f0d041ed825f013e1c7437e8127192e1cf47ec8f111f9e1a945038c4c87b71a4c7d74127824e0d0404f8a99182e3e4c1ed4a99828a5814715873d1951049e1a08bb5013e1c7458c8b1515ee1a4c2a18725167a381c467838f0d420bdc3bc81271d96385458b434184be027c37e87090e42232c1a08d63177e1e8a1a0c09f0e121c84464880508023c9c1a58401013e1c2439088c9100a3c9c46586fd06825ab457f43418802027c3848721119220147938bb506821d8c465831f0dfa46c454c8b0b071e1a84777937b16592a6604f8c8889c71d8c38e86a906da369a1a0c09f0e12097c1a08d631f3d0d0604f87090e42232440284011e4e0d041a5c6930d322c921a0c401013e1c2439088c9100a3c9c467877911360c7c1a08af9164a46c431b8b0716461a8470a8b1f27ee1aa459343418802027c384872111922014793831f118e203c1a088d1111e233c3bc88cb176a0ee437e96ad1662)))) (q (q (ReplayFast.packedGroup 6 0x11fe37983112b063e0c59c93d88827104c1c986a10bca3e0a209c3112cc60c44ae08c37185e2d542cc8de70e6e0c44ae0841308fd30be33d92c71f051cde1888ba119d5104e1888c2b16ce3e0a188cc2f186e3e0c2588413040207f418880f5050e560a209c413072652dc6ef812b0bbf177ca6e4413985e166439b86df186252dc1c98ddf017616643508181082530c635083d6985f026c61b49718dfe25c2612c5951f351f8e34d8301165608ec3f14c218e765a3260dc0ff27013066299853509ea06da09dc6f50dee04ea328c6511e8d304600f93d0980b02449de44df9426137a3f5c5670fd530065858d8113823ca41408cd097fb3d441214bfb8e3a3b9c0124be98b260814006837b24d92f762c98d0097b31c447e646498d3619225e9c28712b23e0a5e3c7432cd216a25e1c31d18f917ae2ab85ea97831c449614bbb841a3cda13bc6630602091c13b8b2a97731dcca5f91709753027c894439f8d26027c1cf4ba780363cca5d0c241047e00da5ccc3690e2a0dc25cbc73b138236525c4cec900ed02d637786f7016a34425b9c06501261294941426784ce42da5b4c1bf037604ac8c44b5f8cea41d244ec09f11392d6e33786d296a71d8c59046cb8d261b2a5a8c701212d2d3e04f8720969329442a18a548bd716b42c385ea8a5f14bc29591b6857b015c77d9311057a462a096c12d29b912ae3d788370956312c1104b4186020c1c5314b3d81e64c3259dcddb145d18fe31f80ef25812ce61728c7c966f493c59d8088966b57049634b27a0b60624b544b2581be4eea591c7450e5a185a590c69f22d51cd638a8734962f57248c4928d185d2c563a48747000e06f40eb918091bb2374588c7472a3d2c3683d84ab2105237e14088de961727043558416960f29141818a4a8f871bbc3e14233851208ca29ec4f3186214f425d85b88f4f0e4c3d34b059d8e23142168d8695ff1a84a8d825b22ea037c6894af9aa3632ac1bf4af78d32236a54dc6f50bfe0eca54ccd0b006e090498343b38e3625241d98036943f05ac3028ba104b52826350824128ed24363508601047e1852460c6f52166243245dc26b2b8d199610688bb1181181638d8604884f199421349ed8dfa1c94464880510be227c5ee958d1e524be24e5c54f2749268e4d18a72934f19846ba49a3959205546c080c31d6e290238fc71f119e1de47654995916202743fa82a2932713ac90a912692cb1a6c33186ab12c925d634d8965aa4a1922497c59f122523ee355933691b7198428c48c186ee1bfc8228d9891771bfc3808bbd18491ade37f86b68fdb1a6c3498b488d6f1c0460045ed875217b438c8eb88cef411c2694651800225d414c8f5e8c0b0ca469845d79e7237a2116c32507520e2411644ed84d613b22d9c7450e9a0faa2d5c14f2605146639d87ec83073b8c0c1451181320254162450182261282264c0b91d69131637c863a88af12cc963444fab7e1ada209d40f28a90f4607a84c52b5902de1e880b6880316ac64d43b596160f3c5f7435d8a9e03521a8c5650a750d0639d87a285e33b4c53f417b805e05ea170c0331a6508ce302823285bb27b42af42b789d23c5a154c699259d097e33b82f0840f19dc77b406b80aa01aa01fc43d007d07fe0858a1e81ab22ec28840b586a20d92040c545079d01fe3b180d507520aa4a5c407d872257aa013c3931f69009601385fd02ee0092034d02b1395009601380690bfa593c0124069804e0a6c103809f17ca0d745f282e10e4a2324467885f0ef2097c280405b8d322fa2013c027040e01fc0ff839300b655b436f405b80b6009c0ff83930d4201fc1038025013e1c746e2817704a61bbc12c865106e205ac4bd8a130a320e5405a88df058e09f486c405b83fe00946e280270e3a081c03f809f07261a84040842b06ee1d947da8cbb1b2205dc30b82530dde19441b8897b00d2115c0b58a13016a0d0402d406982ee0e4c35090ed20be43f4840910907e2085c04984a900c60b7403480b5056e493c509901b1cd6047403e4069a0be013416382c91e0a0dec03484831fde473c80d43b382d618c20ffc02700fe00a2040c71d00fe009c200802880ff2e74013807f082614fc22782070e3a0094350859304060e4caad871b02ee1bd412983710ca202040b583b3142607fc05a85d7058e0dec05b407f882614fc2278027040e009438e8965071a0c9438d83b50dea08c40be8a130dea16cc38d838d06e2194450483b3099207fc2d8853127ae01fc22d41ff8b6613242f49587083a07fa1dac71b071a164c30a874506e228241da83b3207a56ac2d881fe84a7094c57e4413840e009c4b2838d004a113c04f871d0aaa3edc20986a102ee1bd430083710b662bf404083b30992440244ec7050b51113e49780271766081c04f8be508260d765fe88db0d062cdc602402791f62274013809f0dfa0d742278be30fde04f46c88e2b113e2324610444f8a7e027c9f085891b2251fc09e912920ca23021aec0250e36009c274889d0a7e081c38e809f0d222f9462c838b0e0e1c84463915f20861bdc3008afd06e2113c1ae489d91f6081c04f8027113a1c743b2872511922f4c39288cf0ef21a445f28c5907164db44c98ecb1a79264e3498d2f23c634a244ec8fb040e027c39288d1111e1a644c99179113a42324c9c73b211923ee5ce80269183) (q (ReplayFast.packedGroup 6 0x3d2179c05500ce467c016d07d20f241fc22b842b01463ec427d8451088e1154840907b1c760104445830d20a63ba441e884105e646f43c4848126d238047408fe7200a15940eb802c89f73ec483e907908ae10ac31e908109f6015402880591dd238ec3edcc1d1ce918f683c907f08ae10ac50884451c7641ec252830d20a63a2c774883d142a30748de863d250d13ee7d8907d20f241fc22b842b09f6112483d9053107220f43c691bd26d23f9c478818b033a06848028ee9008e03ec3ed48f188ae10ac83f844920f6414c41e91bd26d23f9c0338ff489f73ec483e907908ae10ac0338e3b0082222c46b877f0f5e4da427d48d79c7601ec62f8a15183a4a1c774488ba0f2010422b842b03162c2477481a9034240147f393951c0118f60d081608a9b0c347744013906e1ebc20880132529115e83f863d0a9a401483c80a31a9238ec0208e9120f6115c3bf88372746465c586463d8146352431e40ed81da28ca2a6c54d1003019c0aa454da0fe15340518a111c7603fc4458fe71002235c3bf882b232a134c26d8c57210612cc83e907b0902349246bd0790a9a284471d80410c7a01da400d0790a9a284471d804103162002445d0790a9a284471d804103160684400cee9100202943c787830c7a317a400c0a30902120c4788b25169a41f23c3cb0d274518f6051957f1d2241fa2a6c0670a9a388c840454d8a9a028c8ca907e8a9b1c7405195290e8a1d1c3a487610a9a352471d454da106420483c80a3008210ec2a6900520fe19dc7538055035235a22a6c5bd0a9a380227dcff51fcd1336209802880cf41fc03384d3099a41f4215907907e213ec73d81b31dd2011c2418407105a20d441b878920a6317c83d8525889238ea266c067097b028c25884d8889750ac2a5406780ce4e920b0d3691fcd019e24084fb142238ec83c804102c2112c83d957f00ce20d43c4845798be01dc774810127d241c2225c44508ad058683c8a111c76028c0b09004861b0fcc252961518bd058607f830d02c23a44abf416181fe010403b877f0f021ebc4178067080e41ec009852702c23ec2186c0410856111403b907b0f0220bc03342fda4424012097c15502a204bc28742ed814602220fbc06f0a4e55fa091c1231f61063e2988fb082c7112c292851b0c79028e051907e814f064c92b85e2814703dc08681131dd238ec01d80a300ee55fc0539087023241c40898e3b021a3ba40518d8d196e038406f93888147029c84381131c76038406f80a32afe41e421e93892109033621d90788147029c8438117200a028c0e481c721064a6c83b40a38f0a1f5c3c0878d0efe1eec0898e3b022e40140868ee9023241c407b80a31ea6064c0fb888b077641bc83b837b26a63f9a051c0cd21021e043c6877f106e029c84381131c760434774803b022e401408c907101ee03740b182fd20f641e48359083031e028c9a18786831f062c0c78fe7025625a2022cdbf008a0a3c14982ed206d0bf60539087022604641fa82fd07ea029c84384cd0979058e0898e3b021a3ba408c907d281a41ec0b18447142a39d483c4163a0fa1e043c6810d1dd204648388a4d061a41e2066c0cd100241f40b183869003046408980a7210e033422283f505fb174450a8a4c82c7045c8028b3901ee0464838810d1dd2044c71d87850fae1dfc02f816305a20b3483b906f05fa07dc0c7837b1fcd0bf608c82fd20e11e1e4459037051e0bb6176906e819b41ec3bf87af019a1294586907d0b9e148c7d8936903df17147f340cd8efe20dc9d19078814f044c71d810d1dd200ec07b80cd2afe01dc066907b095a07bc841811920e20b4c0898e3b00be0434774808d022e401407b877f014e211c0e18fe6819b033484081ef070f147c841430d8602505a0f7c11920e20b4c0898e3b00be0434774803b011a045c80280f7095e07243cc88470f1a1f441c381ef1ea6064c6b782ff03ed07be08b900503920434774808d022638ec25780f7023241c416980cd210241e402f8fb90f0607bcabf8bd301b201642938fb10a36149446b91b7023a00dc1fa907d282a0a3c91441ef98be38ea066d079023241c416981131c76017c0868ee90076023408b900501ee10ec700877f019a420c25781c9108d033607b8119022604347748117200a41e471d803b0876380406687810f1a41c406f80a71fce063c44580a320de0a3ca1f40a78f021e343bf9079023241c416981131c76017c0868ee90076023408b900501ee07bc4d2884720ee07147d880a7090641f4810818b11160a62053c0a705260a661bd906e83df037406f80d9095a12a483d907d2b6a15ec4ac91c4819b1e1c40087810f1a1e0c83882d31c76017c6229037019a01149a182991ea6120c0c5818f061a41f47f381ef02563ee47c284af21052f4e0468e3b007631141c34b39839207148418a378a463ec24a2cacf03e628da47ec23f0482430a39bc69f1e3d1c9e2fe8cce8c2323f455945e5856a45dc31445df8bea426a23fcd81082e2e1c95c436392920d8a209c945082652dc1c98ddf025611fc2ef861088ff11fc20994b70726377c09580970bca2e8461b837d2b6d179620994b70726377c09580970bca444450981768de70a2401b45e58726104c0c08dde88ff1bbc0bb8413296e0e4c6ef812b012e2e845aa872708fe0c440bc8bd30ec9) (ReplayFast.packedGroup 6 0x6a47f3812126fa1ea40ac41a9a0fe059c77480a30962124c0d4818b202906a605181671dd2124c258901502ce3ba40d49083092612c4840819f200a11e42de802d1ea60fb41fa907920f613fc21683cc835315ec1304167a10200b47a980a3013a010c0fb900501f6064c0ea907f210606a47f381e3169a41e427f81671f623fc42dd85c482cf15ec8108167071a504c32941a983ee40140ac87a9035107de1598e3b210207dc83d843518be1e04417802d1ea641e41f7840a83ef119415981f7210638ec84082f31d0a3f9a179c0f9005a3d4c0c8813685670acc83f82ed88920bb2159d07b05660af6840802d1ea641e4a3f89d2856741ec840802d1ea610ac83f845520f2421427f82b31f620af4841906b107220f4921886d1e42152c7f382811dd50af62ea8b67234e46a47ab809f15a90ace83d83ef005a3d4c0f68d9b1b3a0acc15e95d101a609e43d8882f08150af627f8043107220f4417886d080e15242429204856742748df906a83ab11940fb802d1ea6010c84080a301f607240c985bd274241fc0fc84810faa41e4940906b20f611240ea41f79c7603e402241d58972135a022d07d20fe420471d80a3096207dc26c84b1005a3d4c01e80a30902124c24784911dd241e421d807702a61dfc3c0818b0326064440a878d200a3f9c5f58ff305960ee41eb879320e241dc02281d507461d54843423d89fe2aca0fbce3b0b7642040168f53007a41e421d84ff245507d6a06807683df1e3c9378047805a3d4c293804682cf059c99841e79f6206ce0168f530bc61ec43c689e5090641e20d8c5e31f61032e25880a3019638ec22984d68197032c83d802d1ea601bc07f81b10efe1e1441b87d70366062c0c98ee91fa215ec83c957f0f0d06ce25880a309b216ec2e781f90392420a0d8c0ff005a3d4c01e84b1014601dc21584d6819741ec0f6802d1ea6032c71d803d01fe06c43ea87832afe01da0d8c1ed20f6032c71d80ff005a3d4c01e8fe70386063425880a303f216ec26a842b00ee1e0c0ac40cb9fce12c401680a308a63fe426a90830bb2032c774804f131602fa0d4c02d1ea60634090908126fa41e20b0c02d1ea6120424989e51dd105660168f530f7e4d4a09bc35720f1048e081932c819700b47a985bb0322032c84085e1200a23343e987bd26a5032e0168f530242030683c8067a0d607d49be4047a13a3ec2016c047005a2e740aa404180823802023d07f20f2011c77481a9200a06847f381c3036200b40c585bb0146019c71d804101fe07e43ea878300ee10ac21d957f210212cc26b849712a5019e0238ee900aa028c9e080471dd2015401680a320f64fac83c83ef1422420403280471dd206a480281a11fce070c04781b100aa062c01680a30182019c76c82b329f6462c81b906f2106013410c906b10721dac456812280cf0a3c2dd80a320e2040c0fc87d525021f648359083057a12d48c5903709ae0abc026845520de4b7c10c823c808f41e402380f901f60bf471d4047805a019c84080cb1f62011c508907e808f011c0c585bb014638ec83f85e1200a128c3ea87d30f061e3462f92eb014a55fc842848109664a92065c067210200b40c585bb0146148c84188ad1c7641fc2f09005039207e43ea878303ee317a033c18b0146019c7d880cb026e3f9c29f8047005a16ec21d81531612317c240907f20fa1e1425887d7119a40142ea93550e3638cc67c853b0a65032e0338fb10316028c0ce9005019641ec21681590902120c83f907d115a38ec1ac90830af613920acc0470146054c09bc8ad1c75032e0ce900500ce3ec4023818b005a16ec0658481014a1e443eb81f9039213ea065c19d200a025c023818b005a16ec05180cb014a1e2c3c8882b0fae07e406981c9038e420c83b84bf2b6a21bc48f907d2afa316a065c48320fe056483e4067805a14fc3ef80470316032c41e879100ce029483d907f0902120c83e853b0aca05647f381cb026d0566259818b014656d40ce9083200a0d6429284d68197062c01685bb237a1f5c9b484a31fce0674802406787de10b402385bb20d61054208905320fe420c30c80d3095a41f42ea9087200a3f1c1478c7920e20a4c6fa906e805b028c22b842b20fe41e401688010316019c24084931dd2011c0a98e3b089222b483d8fb1019602943c7878b24de12ac9b481ef2105032e22b907f085620040c58067090200b42498ee920f2011c0a98e3b089241ec5089081014622b47d880cb01f65744802883d033a46f40b0415398be03e49e54067a0fe12f4016d07920fe115c2158067014641f40168129115a38ec0ac908108a206cc0a9805500b21f6c77441b3a0f2028c01688ad1c76010483e84570856062c0d98ee918be03e424193ca836700b40ac90810a46420c83e907f08ae111483d84a508a2421405188ad1c7641e40d981a9034240147f3858101fe159c839866314a505661798ee900ce00b40ac81e7014600b4456853f08ae117c1798ee91c7641e40c581a9200a0d6427dc53121050566094815885e7028c01688ad08ae38ec83c907d07e210ac07c84832c35079e051802d115a38ec83e907f08ae10ac223907b0a9a41f422b907f088e41ec2529079014600b44568e3b0082017c049842b012a0bcc0c581a9034240147f380ff1c020d640e1877f2106211c25a81e70596))) (q (ReplayFast.packedGroup 6 0x10ac2a440a7a102019c434802d1ea6011483e800520f2129c27f85bd07e2028c1b9854910fe10b4424907b08d612cc9904067808a41f4002887d06e5005e090818d0ace4df472e8c0c801303240168f5320f2012c022907d00123ec400b8e3b00ce029c293907b2afe07d2053ce3b20f200140168f53210216f427f843b156a191c5594067805a3d4c83c804b008a41f400284a7085601dc3bf8785106e21b49d1907b088a42042de94d4802f011483e907907e200140168f53002e10ac224845320f613e4840401780123ec40168f53002e04840538fe6802f00247d880c120e2464c81b80cf019241e400281c9008a41f40168f530146019c83782d705b2086483b9087002e4d5c63d87d7012e02542dd8ec103f1019e0048fb1018241c41659079000a011483e802d1ea6026407d908705be41dc0f288d520f6040c0339081103a3ba41098483210a2794a14886a820700b47a9818b0326516477440fb808a41f400284a7005a3d4c0928c7b03be16ec7f3818d0fd5030605182d1059a0b4c83b906f210e02649ab4009808a41f483c802d1ea600142f180091c7606cc77495c9005a3d4c08f804520fa129c2158449018241ea004d1bd0f0a49bc3ea80c9059600b47a99079009600140e480a300de01dc03a957f085612cc26d85bb001207ea066c7ff09a5029e0ef809701460b2c07a84b7210e0b7c16c829920ed00261dc82f927b241c2002c04520fa00b47a99083014e001425284a920f6421c00480cd1c7600f4700877f0f5e14c40d840cda106029c022907d000a129483d907f089241e42988011805a3d4c84084ff008a41f47d8811f2b92054c7744009a102028c21580cd1c7641e421c90851e7e1742002d079014e420400280cd1c76420c022907d085a41ec0ba8ee90a62079a002c009210e001483b81c7014e4204841804520fa024c0168f53014603ec71d803d01fe004416b8c0903c63f9c0c6813681f70024843800520ee029c8409083008a41f40168f53014603ec081812305ae30240f18fe70242063483c83f126fa102c41a87ac8207420c032907b00c2063a07dd08303da00b407d810320fe3ba48388095009e04944228ed903c63f0430b4123800a41dc0539081038e011483e8093250620c409190788013002483c401180be48d47004009800a41dc16f81c7014e4204022907d012600b47a984ff008238ec0088061001201947d8907b02a63ba40ba815909021ca483f8f57089227320acc04520fa0fc40168f530096101c416883310561eac235814b0aca062c0c693311fcd054e24187948023011483e8093014e42040029077038e0b7c0208e3b005a3d4c00881751dd203ec24193fb0f310046022907d0126029c840800520ee071c16f80411c76004407d810320fe3ba4838804f108a3b648428123105a20dc435907b0892464c30b4123808a41f41f8802d08163d4a008c04520fa024c0e382df008238ec1f8802d1ea613fc02592830f3250bc3d48831250a1f44203848109063ba402787291a2e062c147812326fa41c400894fb050641ba020c05f087603fc91a8040800b029c8409083008a41f40168f53014607a483f84b5126641bc83c804b09fe0fc40028e3b00be10ec07f80410f021e0c417840709063ba404a891f210e30140e181c51fce3ec40988ee3279100160168f53014e420483c84ff2106011483e80a3000a421c47a891f1dd2025c241879501a704847f34005805a3d4c83c804b210607a4051907f096a24cc83781ed008a41f416c8005122e025c04a8fe7036a386477488f70906473a002c04520fa41bc3429079014641c4069845524ea40dca6387f110a24c8400240d3a0e21b1c84240a7a0fe420c05380a3096a4dfa065c0fb01fe3e2477440a78a3e41ec022907d005a3d4c215852320a6059c7d84045808a032c05383868197056477480d3200a00b47a9819320fe41e40258045019612048fd8e3b2afe054a053c0d3200a07240ac8ee9005a3d4c83f84b101f6011405184450a4e011c7d887b1014e1e342dd816109a905660d7815882eb10acae4415982b241fa0b3d1bf0bc505660699005008a032c222940481a7011405180d31dd241fc25884930bc21362069c04501a647ec83f40d3813a023483c8045005a3d4c0518e3b01f205640c88fe701a612e41fa851f0a4e2fac8418fb10596011c08f81d3237a49443c284af25d6421c3f4908481a738ec83c8045005a3d4c83d957f17121dfc41b87af2746034c5868279146d056671d80f9005a3d4c83c804b008a028c83f84b10bc20564abf8153090213620acd07f005a3d4c83c804b008a192c28f8481210607bc05240c184421ee442093a2808b41e4022818b01820fd425c81a91fce056484181cf005a3d4c09081671dd242049be87a50f7605d42b281af08ed01160b38ee9008a013c05181cc8183059c7748045009e028c06081cd835e02fa060c1592106420483d802d1ea606a47f3812103160302022c1592106059c774908108ca38ec022810120fe41c42498c69063641ec21a802d1ea6009483c84ff089641aa0acc1671dd205640d7c49320fd05660ac8021141d056683c83fb097600b47a981a91fce04840b38ee92102028c05f818b26fa1e943dd8159200a06bc23d896f22c215940ba81cb039a3ec483b8353036d05660168f532102) (q (ReplayFast.packedGroup 6 0x3aac08980411622493c22685511a0205540218045813e11fc7bb404395da1afc7eb4041a49e2ed457680111b5a2e041238c8c807b1afc5b790c6805700cc0158eab00a6004c01e871b02d625241b2803f87520dc201ec01306d900b604f8aed0cc6296a009c5590ffa470c3898761002600b4896816b06d100b600985590ffa1d140168d890c1d00b62ac8d4d23861c4c2af87fd0e8a00b48c487490ec247b492780070c2e014c8d080d901be0374509816f23e60d249698ccf205d00b6009855908bd004e2ac87fd0e8e1c4c009802d1d42514c77580130ffa1d1c01684f10afa119438985591d42514c0ef81312946108420d841d1a9a157c3a2876123860d3c1a4834d199e17cc509837708f22c8c54c80ad11ca2cfc02b831501ea084400382f50cca09f401e87ed20462962016c5590ffa004c20d87492386353401683251c1601040b5816d069a0e040c4803f164501063fe85590e8a46ac307403f974200a2016c7fd0ec215641b491c2802f31cc31b8cd88027004c2958421083610746a687130abe15643fe87490e8e1d143b0860f0dee005c02c805300ae09042318b67000e00b401f849f0af608c201fc665062a183c37b86532a22434c1bf803d072a2e94004402da38a515426c40178ab21c4c3fe8013083a1d1c2af8d4d005a005c09794dd082625bc8e292ed1215005e3fe8559002600b43a28713083614ac30786f70a5e14c46a68747002e069c69f8ea911f900f64b584172572270433186930a3100b6009852f0485005e07181e3027600da009cd070ff9002652287731495001683c80172102004c215802d1ea6004471d803d00120014802804520fa0fc427f907f0966111c842803f206e01043c08c5f00f6235c7748a15035a0f7c18d934f1f4d01060168f53002e420427f80111c76011483e83f10012004c01e842b20fe111c842803f206e001480280a3105e490c203848109063ba4af7818b033e034c9be401780260024222907e8027004471d8009000a40140519079002610ec00b90808027002400290050146004c00bd07f09664c02009d079005a3d4c840947f0479004683f82ed00130014802804520fa00b47a9907b094a0024008818b20fe004c83c91fb21020af47ab84ff2ba2115441c90852386490c56a937d050204740db40139c7655fc0168f53007a41fc008818b008a41f483d83f300ca00148028093061a414c1d28ee91082490c0cf87891fce01ec64c812102021dac0a49071046e0f7c81b80571db1004683f8009000a401400885e10baa17748418013008a41f40168f531dd651cc9fa8fe70ace0b0a009c005200a00442ea802d0bc21cd42ee8f5326ba51cc628871b138236041ca88df22ca2c2a008c005200a00240ec80a3041500260088009005a3d4c7d8811f008a41f483d83f3094a019400290050126005c82980130f6221243c68cad08da159402090830ace3f9c023818b033e3ba402180a501fa02a43b59071051e085413f938720dd011e002900503ae10ac0418188808341ec022907d07e612947d88009002e1064020861906ed010683d804520fa0fcc2528fb10012005c20c80130f62212423685f5195a1edc1f49053085600440168f53023e019404980a31b363674843957d0d66189433f86b1267240dc024876b043601042b48fe680830194022907d012600b47a9811f07e601243b58005200a0dec83b81d10082011c76d907e808f00b47a9804924861e3400290050316067c0a48ee9047202a2020c3b90745004e022907d20f63ec4004801720a610ac1f984a5002200b47a9811f00ca024c051822126d24f348418fe720ee4ce481b8049002611b4425876d04320a62009c0a3012e247c0228012802f00b47a9811f008a41f41f984a5014620e441e8849237a11b41109369279a420c7f39077012e247c009c37b2af900467d8907b008a41f40168f531c7600f4009801120a5004e0168f531c7600f40048fb1023e011483e907b07e612940328005200a024c215907f086a10dc84090850c86421c009908303a608849c887b10f720854424884108da1064abe86b324a2040407c90711dd20a9c9c34013800a465c8024009805a3d4c7d8804520fa41ec252848120fe41e42418ee9001238ecabf804b2746004641e8841237a1e2403c8278801300b47a9811f008a41f42528005200a013c3948505235e062c7f39081039610b49be80130f49001683f80050392011483e802d1ea641e402580090022005c2158453088a38ec83d80ff00ee1e0c5b94017802241e4002804520fa00b47a980171dd2120c4f2878f0f1a49bc020804720f5005e008801720f6029c40e957e802f0044004804520fa001425381c90126149c0238fb1237a018400b9334814f002400281c9008a41f4065894716e5019e24b822b29250106004804520fa001425381c9012601940658798802f03fc7c440118012011483e9079000a129c0e48093005a3d4c84084ff008238ec00b8fe700ce1594053801126623d5c559842d20f6460c8409079008a41f40168f5309fe001400b8fe7014e024c25381c90012010471d801100ce15949988f57156610e4842838d03da2114a0940a7808a41f40499079000a129c0e48009008238ec0168f5309fe0fc42158449074e41ea033d079000a42040168f5309fe16f40338869014e) (ReplayFast.packedGroup 6 0x2a0c7e48a790ec2568c2c58a810b3e4b3a09dca8b026f2a1c354869f0e7616446a6865d148e25d409b93de8273120453f8a8b0e762a24382810314f604549a688c91be62a1a09bc38b14bd04c61b8800a824b16443cb4123871635fa08ec09f1f2629f454186990dfa04747ec412194fa1a6432b8a7b151619ac894411d94fa1a6408e8a7b0cd6151c6c7411d8d4a281c4bb8a84822b14fc9d282f08223104c52f8a8b1aee2a1a081ca7d0206352c542870702221c7c54341119a962a1438381030e42234c414853f274e3ac42c884cb15164d9c2ce947d0bd2291c53c81ed2821040e335865f14f6352c5424101828a25c207fd0b915e103f61928cd281f7431c831826f1ce1039607280e70d8503e634e87a281a72b249038a40819f0eb4af640cb8e363372064c61d1d3d0306b3891330ca902a61c582c908ce02e437940a79b023e02033c10d00cd02961c4828707560e0a051c58b064a581ca5c8187030a0a2414385c10d3e008405c8d73153243246a740998d3e104c0148e97176a0c945d589b48107133c90c407b8d2638ba03cc247000901de3838cf50c59011e140804680cb16449ef405d85aa2cda028c6931169013e11f804984821702023c8df2556234c41483bc808b1c0409c40418d4e0c1c453403985fe00d61cc923e802b10ec82540118d261a6c5ff400b808a186c0058011002610ac19b8605000a011c020801505023b445768621009e01440248ef11b923c0491b803524ba00dc3bf803900f5014600a8045000a004c30d828115da188430f8011142a09b47328e71083a4632027c0450c0a002c02380151da22e8438d91d712f5012602286050016011c008861b002a3b445d0828100262d2c0028aed0c42187c0248e651c9a39c420e8293231a394a024c015008a0014009861b05022bb430f8337085601241bb90b0806b1c6c1138f3b236d00560208045000a0cdc008842b1cde00d400a8f07009242ba020c011008a002c02386050e36015c50991f32452090c4a491b706c231bc296845e802b00d40088e6f008a186c0058005066e10ac96a8f0721de00ec47787671cea1dfc3c090c521fe497441782cf049e092c00a840909024ec46fa8040806b01140058011142a1d9c027804500222854023871b0016014400f80350452089c68591b706c631bc98a852d05ca4f5c08c846080a3011c022861b001601441208a9b23e501460228011142a52e418a404f808a00140088e6f04d2285430d800b0e36004c710836106b647cc1938cc904864f743a5874d00b22ff473d8c011eed01269b988ee808f0264011809b008e379449b404781ce0394022861b0d81011602280110842097c22e40458016088c008801308565454a8d8e0f2a220394023804906aa05ac2e0805700b209045f180450502296a024c00b1c1e48b41929480808f002c70795112a36011c307874d2d21011e0058e0f0022544407282232a365454009842b1536015c02c824117c60114140866315d901167838e6f1eee55a46eb818b11c1002e9838025002634ec0058ba30e7a0a6c57686170e9639ec5c5804520163c5445094a0808b4c1c01280130016185c3a58e7b1716184c30086f72bc634ec8b981710c6a00945d1873d216e2c047e98b5c80170a6c005402b9e963d941378de080174c1c01280110026002c27886bf06ee0ad40158e1f05c61c6c207402d8c52174c015400ba60e009400986bf0022002c1bb802a80174c1c0128013297a2bb4af1800b00224bf498a918d056a387c98c832d05c6017438d81150e8a1d2c2078e7b09c61adc331802c805700ac0228e9904de41b2022c27504e238d2015d0e11cbe09cc82b400b8132025400586a11dbd002e01180950132549c00589868023004400983710056185c3a58e7b260e578c68b8013004a0a6c3a687450c26180437b8011008e4684976804907920dfc00e8ebd008901261b68aed037e360400090b700920c5c17386bf0cc63e62024c3a907cd011e30085ff004a037c07081130222043c14684791a2e2da40aa8d811b9e19445f34045a0b63dec59393f5207500f63a687450b6650041f2401180564c1c01280130022184c30b829b2bc6180463182bb1956095c01e404387164392008d24f00564c1c01280130c36004402191a10c2e578c3a5874d1cf601440228b69008e4b7c52d40479ef60c52022cd8100023d2c1338f7680872bb406f80e10226044435e92df008a2e049d88dac805b2f947ec402b8056014c8d080d91426183c3a58e7b0e8a47cc06f84df17ca3aac30d80e10d7a044c99991d30026011c02185f1005a1c1c74e89bd1e6a2d22016c6bf005a452a021c0470056014c8d080d91426183c3a58e7b23e6037c26f8be51d56186c07086bd02264ccc92780130a7e1134a6e80490d7e010c8a540498e0e027c024809f0c1e1d343a581bf16163e343138f5c809336dca2240478056014c8d080d91426183c3a58e7b0e9a1d148f980df09be3aac30d80e10d7a044c99991d3249e08d40098aed008e14fc04f8c4316d227b2023c5f104b23a72022c0410021010e84f86212271010686d8fd680573aac01586050066186c0298013249e46848e9933301be03840898cc107161a8416283fd04fa11e40208b110d7a010c73d8d01025e011435f8d811ef1010e02991a101be038435e91d32666))))) (q (q (q (ReplayFast.packedGroup 6 0x98c13782691e89095e1808307179d093e2748638849728ac53181f314d9090e4a28aa484135664a3f419f8c82383a08ac115033e082211ec5610ebe19ec3988b990e7103b600c8e5b00b203b211cc6e104630a04390422f860e2d8a114c4050059087e4658b4e825f392c382809f251501063498663008103b60978516805b00b455c40398d360112016c12b005a299411880ed151e087c55080391579087e10f865d005a08a4532421f81da2a3c118812b005a299432488b1100a2cac08140ed846208bc10f8715025600b453283010d260f2c32e96131542040c380823b2d1645c43d1839504fa0c9407691f506fe2ad419a838d1dae1842117c02d14ca087c1e5822d1542040c380846e805b087c016822d045d08c63548abc845f2a3c08187010d2604ac10f83cb04562adc4428636845719d44af402d805a19740958aa1060e1a4c10f83cb0cea2adc35386cd11625a0c081402d82562a841838693043e257c55b86630bea1a9c36688b11166201445188990d1218dc13e8a8f0e2a040c14a83950d423bfc016823517860cba016c6a120ea179437a832d005903b60958aa114ca16ec01480ed1e6219ca114c6970256087c1e5961302060114547421f95760f2c10f8abc8443396c012421f8d26227210cc307073d06d6622812a83231cec44f88eb10421e8c408839918420efc1858190827726c43a3921c825700245ce812b14b6027c10c90de8257294437f82190012353433a8a570cba06d2004c12b0276002433a865d14a21bfc10c8a57036b146452e4009836a133452e800904331a4c52c40098e7628a4004853f0276294437f8a5504323f2452542198276294410c812a836b2954004853f0276294437f812b149e1a640da8a2914b21cf47e48a4b0433584c524885d020506d60da86a1005106d6527813b14a204ac0098a4d080a295437f947514ba1cec0f88a530b1a08642ce81b50af9086652a813b14a2293c39d80090a7e1bfc154400994ba29540958013149a04ec52885410e261bfc39d82190cea1cc43a287611dfe292c1108a2904520024209843e8013292c39d8a45001235f410f42298d321a6c5278413148908860c581f31f92205c10686c920650866526871314ae244c2ce859f14a613c4299949d0afa162c57b8a4e827704ac16e8a4d044229742a984e91c72293c26986991b5e04ec10c422194ba04ac16e8a4d1c72293c29f869909d2040c09d87010433236c52b412b94aa296c10c82210a7e40fc27493a5149a009404f8be31cf61fbc3f280590e9e294c52e859f14b657341358e3102560e5449d422194b608640818227046a08845278699135d088652d8219020608a44648805044108a639187250e120a045244227804a4c1c3d98e5b0aa219f2110ce512c861544311421994b62d2410c8a4f004a08d434c8a5b135e040a10cca5d14b62d241108a4d1a96295c04f8218844319ac03d8a5884331c1438f8a5883af393caa8411583ae045201cc70d007108562fe822e842317f45af42078ad630920fcc42b093107de27885ee83eb0f4c86641ef89e63dfa0f4c66309a1079e5ce82b683cb0d1c50c41df8d36513a0eac51b11f10746349864c82b715440ad41cf840e0a6a03fc205075252e403f800d270e0a2c89f9216839b19d461c41cb8d36360a0e3c6fd178d06d62328f8a83670e3467789c72d5106c61c6837e835f3b0c75741ad8e021dec11d914883530a049554191863e4f3c7868b4723ba12bc0e48dd0831f1a84a4c849505890636349954a82eb0c1c5058a8682db05d46328b59031e06346148389032205d4632876102da2ec45ac8301150e1a5c39e86cd11623f7456782dd204a19d462084d31b66308a0c8cb5918c2198c0ba8c65031a30a40b68a87176208b460b8637113222cc324418d82da2ec45ac818d18c2198c0748029177906365ac817518ca06340c7c66f002630d20c6ca87176205b45ac817518ca19d41dc831506021cf46d2897482db05b4543417597622a1c34b8ba918cd05b63548c6682cf09a4002416187161a849b687511faa3e3c486861528ee230457e86f70dde05841b6815997c614340ac4161875203f20acd32b1e8614dc67181a682a7178459a414996822c1a09ac135164104e6ae48501011104de7ba872f1f2104861838b5a823b0dc47e54115833e107a088cff70049040e09b80d51512040c090811c820703545458a89026e12042ca869f020651dc08a81110272052454091e3173a2a0a0a4c4eb0afe26e490a949a827303545448a8b0e0a291caa388c722be16747ef8a8681ab03545418b9d026d035638981370aa613a4545813914fa1a6416e8a7b02762a1438588fb0b3a167cb6285371502527417480d4827719d42fe91e0827338e409bc139026e0bc47208a890276056209bc013148e04dc53e869915161cec80e8a88827304dc53e815314f61a647ed8a8b0272236c5424139829204e45238fdb15161cec78f86a1150e297c354897482b305646f58a8482b304dc53e86991fb614645454153802604e20a4c139027705243378a4682732a241828a8b15121c1409b8a7d0d321ceca2241118222291a09bc137002604e209bc13902763f6c54581371c81052653d80138cf6004a09dc69f027204ec2cc8413071a4f7c014413b95162a1c349869f02723f6c39d8a2d0276) (q (ReplayFast.packedGroup 6 0x400470b90171daa09942418b80817b05ac19480310e36047467240ab8bfa180412083711535025638d80898842073a043cd3b08264c4a033c01506d901968ec8e1f0581017606f92da802b005409540578312093a00ac0ab0d6a01749088057027a022400a82d528fe105c3088a77048e390c13184b327ca48a495c82490d4e56fc8518e490876424200ac13d0ec21c4c398865d010e0e2c00a82f728fe105c0bb92b90d261a9c4e086cd116222bc451915f0dee27c200ac13d28fe02540448015010e484420b861114ee05743b087130e6257ec927838b0cba4844123870f00ca0f9c1ca923d067613d409988130df6226c2f9862f081a098a032c38b021206dc8d2801d00ce02fc1578064812b021c3508b9f0c29021e09e921128fe105c6eb810304ee50ea00ac13d2422005404a80bd28fe105c6eb8103010e09f4afd83c71d460c748a091b10b3a200c8af91f1138102f604a95fb002a0f1c1e9871324223bac1c183810df204cc5f681fb29e5025609e947f1fb6105c3508edf04fa177c95c4015808604f4908801504fa51fc043cdd7020608ec3b78809165650ea00ad5fb242200547758389070a141c1c14015827a1c4ca3f8dd719be1844081823b012a1be48a08539194a008404389a90602005204ac7132bf61d841c495b9019e0e140f78dc30df613c48ae4089abf648440444057abf6484402b8089a2a6384c41d8ea280cf02f405f838b1105015e3b087130e620174908812d00ce093c04480dd012a183402b8bed033614e202bc057250e4844389824f09ea04d41c7811b021d04d690895fb0ec252bc09a81b7247a0f9a09ad2110e26093c29a8495021f175c016409581ba4844afd8713049e022412c83d3078e02545f686f50df2043c29a85790701043e12c921102de03bc0858177062d025608580950e26007427a912d017a14cc0b4830f1222213401640dda42257ec389824f011203740ab83c707b20f4c08786a1061e0b1c09a8bed031e13c459d89d12662370209ac031225a04cc775904c821f4844afd8713049e022406e815707a60f643b08731262a4bf40c7801d09ea44b408785331dd6181c4e890cf026a15cc2f5939f043a070a09ad39b0b7204d42e581c3909a373c58f418f97da13c48ae89d11675055e90895fb07a60f1cac283d90e26093c74387610e6218240878bed174213c497e915d031d043e27a8c2c81bb4844389824f01121d84398825901ba18340ab81c30a6a14cc37c810e83871c4c908824f038633045f68579031d070e3b087130e6218249088e870716554c486824113a9055e38995fb2422055c60c418f805a0a0c59d415787aa1732087c7130ec21cc4908938d09ea05bc0db80ce81bb093c12c80dd021e05bc27a819a821f037429c84f122ba00b459d85d7022e33c2044d5c90112021c06e810f003a2fb4278915d005a2c1459d40678e260174908818902ae019a0c4c26b02aa10a465284e91d29019e02e87610e261cc4afd921128fe0624775852d0a62019c1c581d9031e070c1e382a71c49076690895fb0ec21cc403381fb03b23baca4e8585041600c401981330df6182412c83c71231082e3b0921102de06dc07882492932126c2f4859a80cf1d84105816f036e019a105c033198210a498a825883f70374070934902dd076600e802118e205ba0e1c25907ce48f40cdc1332719063e1ec81d9036e042412c820b003a33048b680be83130174a4e812d2bf648440818b3b03120f6412c8235066a202c3e6818f04f24f942598117049248a20c7c1ed2c6d0626afd8103242201740968b3b005a52743b0871307720e2413f802f00660084279842307ee14dc18e833110161f340c4809d19e60a2c0cc819b038609d412c83e7052a48a496a89a10b76063c07b81fb1cb21f54134926f26d2375213ac389078e09d214ac3891be20f9a145c537005a160c9cf849528c239641348de88313484459d802d0e261d8413c828306f2078caf68189023211a426d42839d8e3cac462427fa42257ec3898b3b071200b49f28429194a3e1c07885371d4245741c28381078e096472c92d504d2382213ccdcf093639f213ac10b070238947c382a71c5907c621a802c825b017409681f104c600b2127c24f02a907c6acc849d1eb104b609681578112021c0708dc6825b00b472193e504d63d546ee843b1eb50176055805c80cf4bf4067405d80ba1ad43b08c910182019c57180b1156e2b445628aef03e22b6a058c0270051019e57786b50ec2030408187a10f8216c42ce84d718b204646848067072a04f43ad40ab8ec21e7202ec6b50c3248443898c9100ba02c406080ab281e18e413a8ca5249a14da060c3910ec2372a058c6b500ba0304afd871309ea1be437a8c9104f2566409681570162007c01481f50f422fa466f89a90a5640e401642798ec20e446e580ab80521e84033c5b10722164c3e093df18ee135c055806684eb1d8407892fd0852320202ec6190ec2009c9088c910826243412e83910d420174063802d09a609d41238a9315222a5454b81f1153d09d6721802c818348443b08c91072200b45348a61048e03045368dcb14ce134c60940c18ec21c4c398865d0f4229d42ce80c114e109ce39d896484e3097c03c42678cb21922131ce451c7a10ec21a908884c30c04649425f9076387c1f14259937e) (ReplayFast.packedGroup 6 0x1b5c3a140d18d561a9c51040bb8826038c06e80bb011a039c0718393011e024c0488ef30aee0dec78580e52b8206fc2cb80d701e2249c48d8921126a1a5406840f1812602343aa8f1d096e3c62072c0bb011a024c2bb80911de60dec785817901c60392073c0e30176024c046809101ce3bcc2bb837b02f23c2c07880e5811a024c0488ef3260a16e478e8f1b0eaa0392078c0bb0aee068c049808d01c60d0c0488ef306f605f4143828906fa022c07889c5029e258459e87a681e30234049808b0042403435c83f912620ddc789825b1dd9039e07180dd88f603c425d80dc81c702ec1c9858d030206ecae08c910826022c0d281810aee2584a078a0f0b1a0e4c0c081bb034a30ac2bf94dd0df20b2449595d281af39e4047809313fa277c4f486ff286a21c446c8695144102ee05d80d701c60396047809313fa277ca1e8c9110a6510c4f440e381ae02ec04780930122038c4f580e51401038e04980e313b23eac4ee40d781ae16340738393011e024c0488ffb1fd20abc1538c332bd63fac7ff86c71fda1cb47fe40e798ae206a06bc181011e024c04880d7140228344f580e5a8e222a443c943519222b3a06bc0bb011e024c04680d71922038c4fe89e928b65104a1a40e381c601a44f940e3811e024c2b7887710b250f206ec99108f9035e04989df13ba3eac0c089d8810b0e3404240bf811a02440ef869b22dd02164b08c3c80d701ac04280b58aae0052042c08512b6286c05a89e713321a4c39e808f011a3f4a05ac06b12c2163c1ee4085943602140358763011e024c0488027010e3a3c4fb4085930a286c4b989990d2e0234048823b010a1fcc15040858126024444a9471144901ae042806b144a0214496806b13ee023c049856f0b3e286c0498fa480d70054493806b0aa62482035c961011e024c048943510ee22840358a87133e1a3c78f893080d7024c04780150a7e447ca338761028a23fc3ff806a810b00dc3b0808512c201f447f408587121d844b0961f26da162c0818921002a14fc047808d028a51343e488610a1201ae2ac8229123501a6049808d0122516ca359470806f26643808a250e76024c04890111435006e00d8dee805f0ebc1d84023888213a4ae5854f00d2165c01f80230d4637b480480848047053464884e9071601a42d5800b017e00bc49d8037072a008c50e8a27016a26ca017cc91007e153c05f84d30716165c03484e90b5601ac0a6800b01ae00bc1bb867d0d7e452c3508f08805f00bc38b86b9084a0ffa06bc1d501ae0dbc06cd02b0059035e05780a502f5032660386a90dba2ca205fc53f013e2d84064814d09d201a42d58597001602fa064c09f0a7e1c944648805005e1a840a6813d192213a42d5803f0dbe0bbc30782350cfa0ccc18e8db8817f2ed41c5893b006e4f8c3508792816b1c340e84085817619dc7c1406ba51a021408381ba80d3324403480970882053c0a686b9001624fc04b814f029a1ae438b8eeb030205e44a08459084a153c29e4069888200fcacc8069007e01ac0164069973a0164220819d0342165c01f838b09a601a4ac18b7706f60372035c03f0cfa01647df40698232134c351867680b3002c1b640558716526201fc05517c600fc02c85511ada1f949d3800b09d209acae6812900d214ec65f40699cf61d1c1e08b9d0fca15446b693a700d101562a88015016a1f945f1803f239a08d409e8e7b0e8e002c0ad84e91ada4e9c1c5826b06da097c58880d711ba01ac1ba811708c636b432e86090df61c0c6c880bf101a234c390805515d902fe56480ab0b5102d65f1803f0fca47342a88d6d07160a940f040ab866a0b6a034c36f041a2ed407f8b83202d00fe73d8747001602d41e0800b02b639ec3a593a717c61f940558f671dbe454c5ce80b50aa235b413580690a76453423b8375007e14d2034cf67004a01a405f811925d902d63f28e7b0e8e002c0ad8551002a0582055c38b1cf61d2c3f293a70e8e002c0ad855105820b248a98729036a02ac00a836d036902ae1e0836e80d30dac5768dad00ab2e0403c8c8c807f03844564037806e25049d6400b807e002c350810928ed002e192959d173a1824120803f001617fc30084e929ee04241c5837105aa01a402a963101562e848dd88e901b213542ed802c81571c6c15840698d42165c1778a050a210156005803f05aa04241b883252b3a182427494f70d421c6c1c59269173e143450283c506ca5444a8d80df01e6092468981f9005900fe192959d09d253dc084871b07162f8c2a8855b1cf61fbc3f28747007e49a40d381e71bb2038c0ee80b507ce02aa01fc7e50fde002c192959d0c0213a4a7b86a102121c6c1c58afd007e03f2005c3252b3a180427494f702121c6c1c58069274e2f8c2ad8e7b0fde1f94318800b057e05ac8da81510c122bfc02a8159017d01a6192959d0bfe180427494f702121c6c318816b0192163c2ca806914120eca034c01b01b2039c5d388e909aa01a2064c38b064a13a4a7b959d0c0217fc3508109141203241d992991f51032638d832509d253dc318816b2b3a18042ff81090cfa28241d9821511d2248c6f389db01ca0322084c553064a1c6c2748bd7192251fc6b6874b0e8e4874398959d1822182445d871b071653dc75f8afd1b864b6407e40dd87c21d9205fc025041a0dc45c180052026))) (q (ReplayFast.packedGroup 6 0x3d3414682911ec1021602a8aaf21ba02640498a41011a0154557810315aa3604350808523ea3c9c1988a9d063a0ea4b0394b90c2a3814a8d93311e4502662c38055155e1d8c8718771012602440698ac91482040c3808af10d2a1cf43a187cf1fa6066456a813d09d654da049caf101222b2434a808d00aa2abc2c98205012625bc57a809909d606044ff8fc322e611942ce865d0191026602a8aaf0722329a049c091159202345788055155e040c56f80ff173a2b540498aed053638140168a7302561014180823b209640d4833409389c208142c983911e2a0d1445288a90b3a218443c87a10a7e1ed2048c055155e023e1c48b52811b02348fa8084811b040c047808d046a0154557838916a60244306860b065e588418e8a9d075252e49ff8bcb0ece089400691f702564b540698a168123015455783dd1d2e163c6c0408f811a015455786a11d2e3f546c0408d846a040c8a4808582062bc4349870106822bd202ac05515be1cfc0818085011a2bc4349808f23fe1b8418e86e90e0222f4450889f11d62bd45a28e832959023e209813d040e3602046c0850d422bc4349805515be1cfc0818701159203fc73b889f112a22c478a8aed02560c1c5ad956715750216539830315e21a4c02a8adf0e7e040c1dc8701011a1d0c8278b5122e220a43fd880d072a09f470d82a3065e064c042408d8116040a042ca41063a06c202acaf5077201540428765016102165d980558772021404680550b163e5202ac08d20aa2bc452080550e76040c380889f11620d7456a81af0cba1b2a046c0850716015439d81030e022b2473b8af122be22545b68a9d064a27c43938aec810b290439d81030e0229cc18180851592193c045c23b14b5021604588b114e6040c520873b00aa02141ae8ad5035e197482a8d0c811729cc39d8055010a3f741ae8ad4810b040c1dc8701170626b2035c66302e501563498af0806f00dc02a83b9176a021451081a911921fd404580dd130601ac00589e28117022c4988037010a277402a8a210e0a027c06886990fba0c1c4b6408b806e021401289dd00aa0ee45da8a210352232419287f511961bf404587190bfa037434c8983048208fc27b937b13e5021601b805507722ed404f8093011a021445288a91196216c0d482310e4a1c1c498808f28b6277a047c53f006e352c9d289d70a8a27a2042c73d006e01541dc8bb50dfa024c04886930d1a1b74958823080ab00dc02a8b4f006e1c144a1405580aa02144648099150e232405687c7011e023434c80a312ae51340cc813d13c6081c4ee40ad919600dc37e83411285028e20989dc81331cf43498997006d02164648085114602440499471100a26244cf8979165626da042c037119220143fa808d012226ac4c1869b150e5544150813d046a009403581ab13c501ae049808f10e650d44f987c7006e0234543944d0132255a034c8c90dfa548202ac055119201a4464887314420e240358e731306021450090d101ad02164398855006e1c74045808f01260234a2d856f13ba028c4f9406b91921fd404680910d360a7c180896c80d3228c43988050f8e00dc045808f012602340488693170e01a434689310dd2267c4bc91b113120c94a5c83a9051258fc46089e9289a50d44ae89b513f901a601b80930122401c0d440558126024402a88c911462724a3889c280ab00dc02a81a9139101565da803780d6245402a803712110156482806900aa040a034c23b020501563808303011a02440f586e5017d00de0348085011e024c04680bb13fa257401b89e9286a21ec3e780ac806f00dc05c80bb141a1d7c02a40bb817224b403480370ebe39e405d88a910b6038ca1e812513b1038e0348e79017622a443c80d7112a023c04985710db21a4c46c40bb80d2024c04880bb28e2035e047809313e650d45ce89e2817721c401b875f0d42035c1c582031642163c4ee80bb13c5035e049809128e101562c780548173021406b895d12ae021403480b912a1035e4a180691cf2023c04980d7032e1f143e788710ade263c38087430d2627ca06bc06b122902e60498faa80d301a44cf80d700d200dc03589c901721d7c506819703e61f34413941112f102e6034838b00d6272406b803701c628340cb80b912c21f244f4820323ea21840a2858b2a1e277c20294a913ad038e1c580e3006d035e034808512b902e64b0936c815b51344cf4069806e02141c580ad017201a406b8a0101c7161c4b093de81af024c04894711152216ca1e891a80d31cec071869300d2035c4a640e392ae27740cb94332879035e0498091032e1f2c3e788a101ad02e6056806b138601a44dd40ad8e7601ac0498091015a270c34994711142525c4c640ad89e2038c056859d006e162c1c586a327be0214049809101ca130ca3840ad806e162c042838b0d464f7c2be857f030a02e407180ad01cb255c50081f3032e1f3c44985c281c71c2c4988737006d02e62c58085071600dc35193df012602e43a9877d12ae28040f9920f032d02e62c5857f030a15f449a80ad88e6162c1c586a30116024c048869328e242d435488a3072a22c42d780b901c602b41e882872b5e1b3a071c037010a0e2c35193df017201ac04684a1041e3cbc36783bb1db902ee37f8e76810b24f40358085017600a206ec08d0122077c4e140d78d1a) (q (ReplayFast.packedGroup 6 0x2b606a808905b6016c46486fd1c8e002c05640d595c21cec02d88c90dfa4d6444f407b81aa05ac473804d00b62b84465873b00f605b40b7877b17e505be0b7816b009a035402d88c911ce391a0b9c22519822c9a0b7c08f02da05ac0268ae10e76035402d88cb11ce2fdc07c8d2882db05ac0268ae10e76035402d88cb11ce05b43b1812502de03540b694b902d6013402d88c9100a2b8439d88e7004a08d415683351faa36141a5889e82df521c61f416d80f605ac47380d5009a016c4648e471abd01ee0b685bb02d60134570873b01aa0a040b7802d0a8e01ec0e580ad01aa002c535416f82d6013406a805b1192239c0448e470d361a6406a816f00162de20b7c16b015a01320b6c16b009a2b84382873b01aa0a0416d85a882d708b406a41698d262b7206ac0d502d2317465188e702d62fe434d8b95165647d41a08ae082d72b8406a816902d634ac34c86a118ba328c18f88e70e760d0445e91f511321de45ca832f046a35ac31b8aed1b16197471b416b81aa05a45978c5d02da05ac570416d827a05141038d4682d71cec06a81691946317468a8d6a82d3040c57087050e760354473816902d619b45bd821f290d05a60b6816915c245b404f87050e7616a434980ac82db05a457087050e76027c0b5856b0b2a081c35d88c1027a143c29f94450d26040c4b18ca082d7009411a85a90d3230fca1c8c8482d3027c570873b14d61a6c06a88e7204d058634d869917bd035657080150aa61ad4016853f01aa28e45668a951b0a04ac39d8f27090e202440586911136219478f850315b61b9c33486ab0ae901de2fb807682bb2b3c51d810282b7178ca1089e482b3186413841578d56238a0a8c24700f21cbc7ae40378e0213f401b414f8722372a0a6cb311e4e32a2065c395019504d602d88c9020f1bf444f87410e7a041c5434133825604b6b5190c0802300442a18dba82530b6c349823b0769047634c80ee82370b6ca7f90ca82331c7472b40d383a6034a08bc5470a82351a027c04f04fa045c08c85f3177e047408d8a86823b2efc6b188a3113e1a243808c4f0d62315208cc1270231013e08c83251b8a471c0c3804f18fa0e2c35082c1058e2cf40ff411b8e023d2208cc3252c76045c1c58aa51ac6411444f87011ace313c5438c55060e01aa08bc10f022e08ac6294117821e1c0408b82410422358c6238d56822f0c9404a85fd1b8a2dc2087c0950bfa0c946e281170c7501a6034805a819f033c1d040ffa3fe1bac30140d18fae034204ac23f0465022602d88c905021bf444f91290e7e2b8202dc089012a0a04392853f1396088411a808900160a0495580ff176e016c07740ff84623ecc11886db0dfa03fc3bd40958112002c14087250a7e4aac04a8c0304421a6c11a80ef02d9025614087250a8e0464044800b05021c9429f82310db64aac37e93a50442025467b823517b6043c61d4119850218ac1184117848235cc01240cf87d2033a044c2810e4a14fc11887070e064aac341808915dd043e07f80f8821348547874107850203ba07fd1f5119608e419740f1846a03be0e386db0dca4a3a01bc0370321039e01b939081cb00dc60d40e3806e3e72007c037001d037601b875681af00dc92c40d3806e4942068c0372669033e01b879e819343bc49290f680cb383c03240bf8e0219bc05c40bb8476098205cc301255902de55381f315b102c66b0894b19b502b66af8b2d2c0a3512053c6630c91028e3ae832b1799024e0a28335052e5472045cfbb0115024634d81f31359023686783148117493c1c7898105aa16cc1644055872203bc1d68179019e06e40dd90d729fa3892026c05515922bc434a873d02061c0444f88bd116221644508af520aa23b4367865d009a1194a2d94710d0e0a4c2f991f314e50136578873d010a2b9c02a8ac902061c04026808b175a1674154853f1ad9022e0428ae700aa2b245788adf11562bd202ac085099a2bc4349804d0b2a1cf40818701003203b444f8743027a1544458880d005a0cd40e082350f662bb2026c08d090201546c08a410116021456a8ae715e21cf408189390d2600dc4b88b51120e0fc402686eb04360c8c77a8541091502365788ac90d2a040c02a8d810e7a1c04487808d14e62bc4564869502061cf438095e320aa1f82046cac900aa05546c08a41051e02844d180a701be042c6fc9629018a007c1468f4f1ed60a447b1405580aa0214014405580aa2abc1c8808b08ca104c07f80270b1a25bc0c080b7076d022e046827d01162b54578873d02061c043498091211e2902048c41302562bc413e8ac901222bb482a80930cde2aec04cc6a12acd024e349868b27b60952048c5f50d4e198c594408d80aa2abc045808d046a2bc4349838f15aa1cf435082c7013a02442098ac928b62164a50409195aa2bc439e81031482241c7e9831d02e2471a046c08b15aa2bc439e8103011a29043498eae811b2bc42098ac90d2a0154557838f010a2b9ca5c8a9d011a0bdc57a90550e1a1d647d5839506722b7a046c055155e52e454e841315921a841c7808515ce2bc4162809d15ea1c3482a945b1f56214c56f915f28f63a22045ca730206022c5788a730d2e040c042873d0e0200a46c09096810b02340488093013203fc0428a7301a62e746c081551346029c06f80e1018a042c23d801f1ed2) (ReplayFast.packedGroup 6 0x18e34f8bb51d2e1332020cdbb113d00de01685452052100201ac58b0001007e37087050e120cbc60f400d8dfa00b42a38be114da2b0c39d8705043e03e2004d0f704da3992000c009154e0034000812a801b007c54a4001806a00dc2408041001a00540008391003e00b426981030cde018c3978db5017e29ac3508f1f00ca25fc56d4063801a1d840008391003e05645e08ada806f02d40064035801a00542ab8001001a1d843ff8ac0803f00341168aa70013040c00f8a6b0012003406380008013007c5358ae1008200b400084130e761c0456080090d3200d200fc01f006d0106009800c806f0a3c0148000803f0034000859315c2007c32e86750d360c0c000812b15b608ec355815701d2099c45881ed027a1fd41c68b8c803f3534006401784760bfc3808bb8801b005c0068001176a027c02d88cf0ef2007c209803719b234a41178b92806f2b84349800d002e2ed402d88cf0ef2027c476401f803e003400b8bb500b62324725800d002e2ed402d88d3105223243fa800119b22fdca1b914f071a0c94a5f401f803e005c051800d15c20e7c6818bf6803f003400b8c27150e2ebc181839f15c1005e0068ae1013e4aac46580170dfa4d641a040178d42000474b800d15c2027c95588cf0ef200042098017012234a200bc00d15c2027c95588cf0ef2005c71b8d5e802f0034570809f2556233c3bc8e370d322e146b289ef11a2223c00083b90316008c04c8cff01c5003600680011ad62b84354801f1a561a8400b8e971ac20ee4043828f172a00dc47688b1116622e442a885f1086223c0118d4700822bb404c802d022e101406d85bf0886123428485a300e2253a020cae1001a00040438d6b006e23b4457915f1166226445888a3172a18dc0918ca2806f2e54006865d0cc6257c5764017802e2b8201ac66f201d005e66d8d6b0d52005c651870d006e00d200bc017001a00046b586a919b6021ca5e88e70d42227c46c88eb112a048c5768d8b172a19746074017801a00046b586a919b6021c62e839313f208d411f8241133a2e546518307064a01ac57685fd16e100365fc800115c252f46b586a9001a005c0018cdb060648fc36a877280070ea40014017801a2b846b58ca30e1a52b44758805002e2fe2006c001297a2fe41ca80410006328c62e80391729000e014824d001a3dec1c683252972581c0fa800302fa01fc5ea4041872a5aec000838d064a0dfc2e48bf919b60c0c5708d6b0d52007c175804115da01ac5ca40418e32337200fc0012222104c00f86f70bfe18040d9401f803e1a7c307865d0c2a08d45708d6b0d5200042098bf90d3600a474b84c719b601b418189951a19007e34f860f0cba185411a8ae11ad61aa4000841317f21a6c2cc838d00523a5c0418cdb0606343445888af0fea457c151829d16da027413e8ca3093e5a44a8089e0802f224462e400182d2005c0208085000229ac350875f003e2b342c78202803f01ec0818017008202140008a6b047a00b43af8a390202101403140018082005c04281030e021d7c34d80010aba0b743ce802d15b6198428c8ae0800328e40468ac1014201ec5538041002e0214181828f02aa36140008645018658a406280df01c2073456e801f00420a3423b86bd1ee102360208017010a155c51c801700820214494828f012636140aa869f0b2201ec55383030d36040c380875f015a0234a48865d1b225252056c041002e3b34042408d846a2d440468d92812716442ae921f1cb6145c2778c111101018e0928ac0808302b402d88c90dfa01047238b2c8083010402d806311921bf47238d4480c70a0403180172c02024c29f8545046a00b40128111107e1bd437785ff224102c637a9120815b01ec5da406395c20a5c03d8c2700c630541cc80eb16ad018e16d80888083040c02080630ad61aec460809f243e14fc39288cf0ef22b8456e80918d521b2a031c025046a2b0404f811c808301040128235013e058407740419396005a01bc3071729005e05680b701ae005c5c7807b19aa040c01b9621165608d45f982111abe01046ae403780f63354402882114064a8a00bcae10e7602c406b80b7015a01ec07e8701006e2dac01c8bcd0456335c00b8cd91c8e225a01bc31f0e021c3439d807b03e60e6495f809128da00dc29088f3067a201c0a1813f1046209440f86910b42168c0318217046a20448af8c7f279e039c35786c501a646cc07b8265020a02740b5838b058e0b24143831882d7476c5fa40fd80f6309c0ba8b5681af02c4056807b182a31cc64e8b650e02389c4108e47194102de03d88e7016202b45da8d6b1946336c6b0869303e62e4457040b1815a01ec58d8afb060e2c4c5968a0b15c102b651c8ae100f602b405b81030162336c5e680fd072a3364380873b00f61a4c3548e610dc2241c06ac00b154902c605680b701622fcc6b081030e022b8439d80fd072a357c3498d43171d02c60818701015a02dc570873b00f60c940f980d502d60e541ce839b2ba631f40b8827d01fa27d46b586930d52391c5a18195016223ac36e85f90bf6050c09f830b0d5a035a07ec3252ba64cc4350838b0e2a03f41af8f1f03c905ae35081f30e7623cc9ad86931ad63c7c6b240d583e603541e188211c8e2fda06ac07b014502de57081030e761a6c380889f104201ec05b8e1b154d)))) (q (q (ReplayFast.packedGroup 6 0x8dc03b80dc8023008400c809f02561bc44648029013e1bf4011889f002204a40424023900a1cec0114033813e16a40778f928063027c37e86f1119200c45df80408063027c37888cf0ef2226c010812b208a00cc018841304aa34746fe8d1e8067326c64a8667192d00c604f86f1119e226c1bb90450042027c095871d02aa0db47bc8417257227047be8a768043006400d8021004f0c942fe810f0509008600d94b904fa0c944aa83a92c0e0e24010812b0e3a546c0aa847f2656009c01281110d3e1bbc2ff82b106ca4c1c998867d0b16517c86780a904b21dd482440278e3a09f423f805b1192201411a80ab0269008600c801b00520c94a5c960712aa104c144817d0092009200ec031003a00cc50f401f80360e4400c8029064a01fc57c932a80371c7400c8bb50eca006c350801f008e02242c58202803f006c00c82db00422ed4349801f163a3384b0280d48043006c00c8bb500b6234c414812b0d26504468d801f8d321a4c38e8765176a016c463915f004e104c0008d3d1a5e167c9af870526ce47943528c59140e00b200dcbd117522ed402d88c9100a04ac37e89fb006d006600c89cb0036007c4fd801902561bf401088c9100a00de44f80238dca1cf460591b11f25008604f805b0de21c843928d4b0db600da00fc01922da2ed402d88c9013e020c00c916d176a016c46488050126006c20986fd1aa20b6c00f8e471ab1006600c804f021e00842c3804f2532006402d88cf0ef2006c09580230d323edc016812119da0704674404f8036288c00c804780b623240128235020d00660108587176a4a640129229176a07dc00c4021804a08d400d812b1b2200840278699008e552c60f40478d32011a027cc8f031a34f2023c09f038d008e02d88c9114634f469c896703b60c1c13e94b9198d008602d88c900361bf40108e471a79008634c80888037008c023801b00022ed45e880688037006c012871d1dce006c05880248037006c3048047024e2ed200dc047176a1c74027802100a604c4023809f0e3a00b49fa83711f7e006c2489558809f011c5da80232a7648a466089491426333a023c0230e0a1cec04f838916a62f942d440238046027c95588c9100a1a84023916d004a08d47ea804f00f644a2027c09f1ac644a200fc10f00fe0c946e286a1013e02040a283cf005a02ac29f84c9107e094411a871b003e170465c80b3010e11c40c1404782562ed408783250716013c049808d0d2601fc57c8aad0e3a2ed40658046811b027c95588c90e763f7404f8aa5208a3eb203dc0ab05b605141a5404f976a027c382873b015a2fc42d440238256023c05186a107260aac7d4808d005a0aac5da809f2556232403d80ad01321514011804e815b4aac46787790432199c71b810f198502665da809f2556233c3bc8875198a269c0878ce680f70aac5da8025047e0e4c11a85930316027c95588d31052233c3f388c910e6217c40285bb01561a4c34c813d198a01ec183804728220e6c7678d6304f60e740f680ad000215142d2856c811b028c1558bb5011e009438e80990d420e4c1558fa9048208fc04685550262182405e8ba1067e13cc21340a3811e04ac5f2901e811f027c95588cf0ef204ac04783010d361b4a047c0a3005a062c209808f13961a7c2c9812b07ba000404f92ab11a620a4463915f119221cc42f80b71fbe095c5f78bcf078615140f6838d0ad902de05b8bb5066e00042d385a5017e08641cf897d06120bec06740bf816e1d5404f92ab119e1de412b86d0816f027c95588c722be1c14a5682572d022f3a051c18b0826023c34f883f04a2132c8e5924f2131023e051808f1769028e05180b189961a7c12885870b5a33e42aa85e928fa0452051c71d01463b9a056c05f01c9028e34f85870e3a04e40518e9706e208d434f809f2556233c3bc88c9100a006c3048ccf063a0cbc16d88ed150d028e278871d01462dd42c3869f027208d404f92ab1192201409580ad2c7e0c7419784dd160502b62c3809f0e3a19f41ee83710035028e0518093274e003438d89930141024e9d380928147162473d809301460094914892312de48542c48e7b1e1e0032051c025242a13ac2c493d30a29028638e82268127002c006408d88261a840bf85ad1d1a2e849ba8fb70cf9021e34f80b10c290216008811a80fb01f400040838dfa227c894865a80ff1a841c58325047e0a24a8994b904a501ee460930280e3179c000406d8e02303a031c84d08b600b200fc6f50989006e016860f1f7e03242ff85fd27c900660068bfb0e3a00b45da812b0ce20b541b6801b0032040c03181190ac61d8c00f874d0d3e41047df80c91f42285200fc671046a007a031c71d17f60034095802d0ce20db400d801902060b545da82350c1a007c2b191011c7e1da40cf8cb2803f0f3c74b9439145d0066081800d005a04ac5fd82350ce2006200dc02d17f619ac00682350a8a0bc400cd439152500365fd82d5173a006c00c800d003d006e38e836d176a00640318bfb005a4374269806d0cfa40ac00d8e290df2144c29f801e803708fc00d91cd118218ca036c4d3013e441200cc06317f61c74016869f0b2a13b404f801901da4734285836d29ee19f469b80c8803f2fec11a8103013e1c94464880529fe007c65a83db0b51018e011810300c62f945fd809f01e1) (q (ReplayFast.packedGroup 6 0x1f43a5838f001a00dc00081b9037a1be415795b88007008c0958003005200e2013c01b004604ac3b08027029e00e600d800b001a0d9c0818a770072375a013c01b0046040c0a28777006a138400d8103001a0d9c005831114ee0c7c095870104564ae459d8a3d0cc61c3c3764023803600341b380230d361a4c0138bc500361a4400a81030a7e075c5f280350109009e00d800d001600543978691295614fc08186930d32009c0eb803302aa00d41b38d0b003e097469a808916fd009e00d8103002a14fc01380352a7a219c4068335046a00ee00d800d002a1cbc9834027803600341b38c8a8047006c00a853f01fe040a00fcf1f0035000600d8033007e1d8418880370046029405780490002011c07a400d80361d84006800b007604ac5688389045a0564549400d80361ad4095800d02060514039801b004e002c4e080150aae057401d84170ec21c4c399865d003e040c29f8077122628ac2cf86a1295600d426090ea80e7006c013800b001a270400a855702ba00ec20b8103028a1d8438987330cba007c29f8229146a1a7c03b89131456167c03f400d80361d843898733002a155c013800b02aa00ec081853f00be378409b8389045a097c002826504d22cec7b290030ed2003202fd1fb1ee9015e766801a80773f9400d4027803600ec10281ed002a14fc3b087ff0106009c02f80732916167c444891310be022c02b8fe51589022e00d803b001608143b087ff2c22197400a802700be01cc2cf853f122607b4a45888d0ef20244443915f045a0e4468f8b6305ee0f8c1ca88b71fca3252039c073003600ec102800b159e1d84041822d0ffe0e441148c871fca34b40ac8b7c80e7006c01d820500162b3c02f8015004e1d84b08865d0a7e3844431877901222b9202fc03b040a2ba400d803b040a002c00a8083004e1d84b08865d0ffe07b429f85c71112217c02f8d2301b63f94822405f80ae2b2a013c201040a3dec0198037014a009a01dc01b07221d841f5808f0106022c18d805f09a600ea02fc39100162f7201dc01b07221d841f5808f01160c6c041919303160ee402f8e6920323c0c01d84331f7a006c049801480bf006c1c8876107d6023c045831b0106464c1f282e50316005400583b91cd2406402f80732c22340401980d90a3e149c1a895c31fca440c7de8dad21f6001456281c9094e33ec12280d08117006c04a82ab0ec2020c1c883eb0116023c00d84d30ec2584409582110d4245d47e2408b812a020c045409580361d841c883e507d60b949118094812f504c0144095803602547f2808f07221d841f58083206a4c541f2923b0016025c30a874b037e503c21480d8812f006c00a83910ec20fac98a808f010640d437b816301b1025600d8ebb2ae5024e29380d8811f030400d408d816a006a044c66302a1021e35a804c810b587c00d40838d6a006a022ca771a82375c794804502050206a2584d280ff00d4a554041803600c638880310e6500260028009142a3acc02040778e0202e201fc097007d019e73590ed005a43ca031c23b0fee02ea02bc229009e3842020d10500ee39a2000c049141e0002005c01b00820b743898553001613a403195cb00ad018e2a9801500160da409d40418aa61e74018c6750bfa2e6a005c01b05ba154c033867505c2002c00a83151c7213a41048b9d19222f5c45d947f09a608349c78c110e9600c403188c306a232942148de301e649ac86980410496040c4cd823b1d49019e00d85530e362402020d031205a159c7f0402f845200ba01fc09b009100f61818385070209f41ca8d0e805f013c42b4027804e000401f8041062500366f0802d1ee5000e6de8003016a0032001c13d005e0aac63b87a10aae000c1c882050b261d8c1b6803c805f04f400d8557040a0e443b1802f07ce31dc3e082050b260e440dc81e30ec637dc08687df002a273a017cc770f8204343b18593040a37dcaa2802f00ce1f7a01ec3eb0ea2042c15c803c80f71c6c00c402d886200b2039c073005901de21b802c80d310ec016405b885e00b202cc43d00590156201802c80a710b4016404f8a8200b2026c66f005900062bf80008093160c000404788ea0002020c5b5000100fe2db8000806f060400040338b1a0002018c5890001009e2788000804b025403f402383fa0152010c06101cd007e0aa8b96801b00346c0401b801a013200cc3250df500468ec825d10764dc2006c0190022006c013800c80230044010800d00321c740148059003d008600680110016004401080a10022248c0068cc124520422010c00d0022002c006801b064a52e41c49607075217b45e5933106ca1bbc0b98110801b0044006803f004237fc008800d274e009411a8be500650086008800d274e00c4012401182060084008802300821a8401b8235013e1a4c07740418d4200dc11a809f2d822a1c39088c9100a03bca1c8335192e0f6c0a28413163100de70a8bfa804700840088019004601042fe803680832fec5438235013e021407740238e7a00442fe80210032027c349812f004600de08880318912088c30d40238e3a31247e74011804237fc04f80110046104c012823500660f6ca1c82da8047027c00c86f111922014018802102561bf47238a87029a027c37888c7101e37fc2a195db2c0a051c0a08b19166622fca7f8247063e) (ReplayFast.packedGroup 6 0x55403a92b9012a3d0470e8023009d003639d88bd0ef2257c0958aeb060e52d2002c00b0e763f6c35486930256008c0268c0e80030034002838b0d420154023812b064a0164354869312be008c000804b06ee013477f90a500d609a474c4005801600e434d80550e763f6c08188bd0ff204ac11d80ab04e606b400482a3009604f404e838d000a025a009c0850249003619b800c800307940004011810e0002007c03b0001001601f85fd23e60014014800e800b009c002400f800a009c03a400580fe0014044400d80620002004c103051e0024095800d05fe05540218d9303590036004812b0206015439d81ac801300940008d410062002495c873d0d2e040c19280170e9a007a004cd41082e002413989c0800f1a9c053400180ae000405080058bfa00fc5cd40018036022c00680012672044c0034001800a006c045800b002237840098005000200446f0801b01160cdc00c85270a3e52746fd8e6d1cce018408f81d302be129c93780070ed202cc02e94091ca6385c0078e708033006c04580d9000a398c002801b0116134c732805b1cde00d43ff401180020034005801d29b90036002801b011600340228e65002239bc02d8e6280230114006801b0116002c01a801102aa033406c4011808a001400d808b001637840088013961639c4227800680230014022801b0116001c26980a3014a02c4729400d8036146c29380010f8601ea002c007025601bc00d808b0016000402e80a3281200143e1800d01f6311412d83970056004c58540058036022c00080830a4e1474207800504d200b2006c001010600640008d212a22213a000c00100ae04ac006801b009a001c8fd80a300ba00fc7378a15218a09bc72a9060801b012402040018036022c02b805302560114006805700361ffc0088035000228545aa80ad085100b685f802d2179014e2698006808b006c8fd8006801b002c02b80530132006c29f804d001a29dc0ae80070146040c04f8307218a205c6cf803f147a011403c890d04b9003604c8155003601347bb803f00be37840818d95001a01dc00380af01460e2c3508f6500ca059a029c05702aa01d46a080931e6d009604f81028037026404687470e8a015c00d80070152014c01280668037015c046874500361d1c8f4800680a712cca4e8080804b0094732806921d1009602981f11cc5004e012802880131bfc38080128003000400440b38002054a058c001029102be000824a815b000459e401ba386006a055c001168102a65ec801a814b000470140a380023aca050cbc10035027e0008d5a8137031c00d40999d5a006a04ac0011031024e000899a812300048bb408f800245e2046d5290035022e2ac801a81131cc400d40878e5a006a042c75f0035020e38a801a80ff1c4400d407d80022a9203ac001041901ce0008aa280e30004518406380022aa202cc001155901560008ab08097000455540498cf2006a023c0011519010e000831480771cbc00d40398002298a01ac72b003500c600083688043353400d401380062c3a003c01b0026006c0008021000e002c0188e692b923b34a9487470e922c5c58a4031800e440403490ea804300040109019000e44040818057001605541218f75009e28ea010c00100363b3410640078036000400380210cea015c7dd80351a0a18fc486825b026500868758007220a01647dd8e68800f000400580311eea040c6d48dab000e356c010865d0256403c34992b680434414026812a800f062c80c80311eea040c6d590eb0096001c73480d900b2149c28f91051f7a440c08f81c50bc61ec48de884924861e140a58075045201540ad8021007e3c0c1908237293a4174ab790fb25aa129c856868108d9001e00d95c9000e58448e88213008600d2018c01b008e00c40239105007200ec0708d491cd201648754047800200e4acc812b00160e5c01f803b01e603843cd8319025900fe33a801a807710a4005940e8073566406c40358002052474d402f8d3200ba013c5570035008e009801a802b013434c900e800704ac00d8013009a0054001873f1fb62b5c6e68ad2802b00045528acf004e0134294400d803600047668bba8007006c03880018036000c005800d06ce040c380812b152600d455f86990002008c3d18487113200e456986370d42007c56840018036002c001800d006a2afc1b38a930256040c3b08001046a08ec5348ad31ede0844019890315a1000600d818b0256000404380148003006c00681030016000c01a8abf06ce2a4c0958b2b27e629a409e822b00022b444818ad2802b006c0058003006a2afc48e808d159e005429f83b91012202c3bc888f01c500d600d869f001a0d9c001800b1526040c3808085006a1cfc01d82352c4220343a180278d262b4a001c01b001a0d9c08180030e761cfc013803f027a04ac1c88033006e00040de809d14ea1f8c54f403f8006009c39d800b1381009e00d86e50dc6040c97080148047008c095873d0206002c95c8a7100c628fa011c01b001a04ac00581550e7a005439786a1003e4ae457586631b2d000e00d800d06ce005439781030016008c0a2812b004e000c350801f007e29dc51a8a3d0c1e4ae42f986a703d100fe0018023027a006c3508015001a1cbc685838f0c2e183c12086f70bfe33bc50989c507920592000c01b0ec2))) (q (q (ReplayFast.packedGroup 4 0x1c0058103000601f40a28001001e0014011861902aa002400686ab00a90026005801100fa013c1c58063164201cc34c82290201001e03880038256001400181030e02002c00880230012001c5218ae915ae104c7b78acb005e00ca003c0110e76000432e86a100460c1c00a8007040628fc2cc8ac68013000432e809b060e001c51f40038016040c09580050c321c040c58003028a000432e800f02aa0c1c00380091eda02447cb86ab15e5002638080010cba0c1c0038af300160044380818b0006000432e8307000e008c0278ae50e761aac03681251aa5001e3498016800b04ac00580070012000432e81030e0202ac53a800514e1001e00d8a750206006c095823b0d36001c0818809065e1b94a4b40078ef2001c579401b82560044355873b02061c0400d80010cba2f245f28c0e8037000432e86ab0e76040c38089750071006638080148023004400040178e7a1a9c45a400d86ee3e5a002c73b0d520142000c021000a00043498af28003002c0008005001a3f6c09583070cb6139c04784131596008c00a400d8016040c53a869b00322a7c095800904760c941c68017001a00f200cc00b14ea0c0c5748ad7222a00a4521400d8e7e00da002c00b0e7600047ed812b004601348078bd1000200140058fdb15a62b940068d530826) (ReplayFast.packedGroup 2 0x401f800315c6000401f800300960014000803f020604ac3808003060e205c0038aef147a1cec20980151589001e0028001007e003c32e81030256000c0218da300ee29ba002c001007e000c027800b15a1000e0088005000e008c001800901363dbc0198055125e018a004c00b00fa013c04d8062800f)) (q (ReplayFast.packedGroup 1 0x14000803f0006001c0048013158900260018001007e2bbc39d810300960064095400780062bbc39d81030256012c18380010cba1c049568a6e800b) (ReplayFast.packedGroup 0 0x46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41225 : (runProg 6 (evenMask 217) (s41225,get4 s41225 0) p41225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h64 h76 h84 h90 h93 h98 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41225 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R Z7401 u28 28),(R u1 Z4 1)⟩,⟨Z798,(R Z4659 u117 117),Z798,Z798⟩,⟨Z1713,Z5296,Z1713,Z1713⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6758,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3754,(R Z7593 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1044 u29 29),(R (R (R Z4791 u12 12) u76 76) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1924,(R Z5453 u127 127),Z1924,Z1924⟩,⟨Z2729,(R Z6861 u98 98),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z3976 u12 12) u76 76),(R (R Z7759 u28 28) u40 40),(R u7 Z340 7)⟩,⟨(R u56 Z1195 56),(R Z4919 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2157 u46 46),(R Z5671 u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6994 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u93 Z635 93),Z4236,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5146 u84 84),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2345 u125 125),(R Z5868 u127 127),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3352,(R Z7148 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3615,(R (R Z7463 u40 40) u98 98),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R (R Z4719 u117 117) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u107 Z1799 107),(R Z5340 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2623,Z6791,Z2623,Z2623⟩⟩,⟨⟨Z267,Z3801,Z7627,Z267⟩,⟨(R Z1101 u30 30),(R (R Z4826 u12 12) u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1976 u98 98),(R Z5484 u117 117),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6887,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4011 u12 12) u76 76),(R Z7800 u98 98),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R Z4998 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2221 107),Z5715,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7046,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z683,Z4318,Z683,Z683⟩,⟨(R Z1574 u29 29),(R (R Z5186 u84 84) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2409,(R Z6515 u40 40),Z2409,Z2409⟩,⟨Z3390,Z7181,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R Z7507 u40 40),(R u1 Z39 1)⟩,⟨(R u114 Z909 114),(R (R Z4749 u12 12) u76 76),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1839 u40 40),(R Z5366 u90 90),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2649,Z6812,Z2649,Z2649⟩⟩,⟨⟨Z296,Z3837,(R (R Z7692 u28 28) u40 40),Z296⟩,⟨Z1124,(R (R Z4851 u12 12) u76 76),Z1124,Z1124⟩,⟨(R u71 Z2022 71),Z5601,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6919,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z450,(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7835 u40 40),Z450⟩,⟨(R Z1365 u28 28),(R Z5062 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,Z5761,Z2253,Z2253⟩,⟨(R u62 Z3181 62),Z7080,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z705,Z4452,Z705,Z705⟩,⟨(R (R Z1630 u30 30) u64 64),Z5215,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6717,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3446,Z7258,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,(R Z7529 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R (R Z4769 u12 12) u76 76),Z969,Z969⟩,⟨Z1869,(R Z5398 u90 90),Z1869,Z1869⟩,⟨(R u56 Z2672 56),(R Z6839 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z322 71),Z3877,Z7732,(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z5634 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),(R Z6954 u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4127 u84 84) u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1391,(R Z5090 u84 84),Z1391,Z1391⟩,⟨Z2285,Z5821,Z2285,Z2285⟩,⟨(R u126 Z3303 126),Z7112,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4562,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1653,Z5261,Z1653,Z1653⟩,⟨Z2498,(R Z6738 u28 28),Z2498,Z2498⟩,⟨Z3503,(R Z7302 u40 40),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3568,Z7416,(R u1 Z9 1)⟩,⟨(R Z805 u76 76),(R Z4669 u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1735 u50 50),(R Z5308 u117 117),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2590 114),Z6764,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3759,(R Z7605 u98 98),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1054 93),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5459,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2741,Z6865,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z3983 u12 12) u76 76),(R Z7765 u28 28),(R u71 Z362 71)⟩,⟨(R u56 Z1201 56),Z4932,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2162 u46 46),(R Z5689 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3022 57),Z7002,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z647,(R Z4251 u127 127),Z647,Z647⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5153 u84 84) u117 117),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 Z2380 126),(R Z6009 u40 40),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3359,Z7154,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,Z7470,(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,(R Z5345 u90 90),Z1814,Z1814⟩,⟨Z2633,(R Z6796 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z272,Z3808,Z7639,Z272⟩,⟨Z1106,(R (R Z4831 u12 12) u76 76),Z1106,Z1106⟩,⟨(R u7 Z1993 7),(R Z5490 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 Z2827 56),(R Z6891 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4020 u12 12) u76 76),(R Z7804 u98 98),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),Z5016,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2225 107),(R Z5728 u117 117),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3107,(R Z7058 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z689,Z4352,Z689,Z689⟩,⟨(R u93 Z1580 93),(R Z5196 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2423 u43 43),(R (R Z6549 u28 28) u40 40),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3415,Z7195,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,Z7513,(R u1 Z43 1)⟩,⟨Z930,(R (R (R Z4753 u12 12) u76 76) u84 84),Z930,Z930⟩,⟨Z1851,(R (R Z5372 u90 90) u127 127),Z1851,Z1851⟩,⟨Z2656,Z6817,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z305 7),Z3859,Z7698,(R u7 Z305 7)⟩,⟨Z1128,(R (R Z4857 u12 12) u76 76),Z1128,Z1128⟩,⟨Z2061,Z5609,Z2061,Z2061⟩,⟨(R u56 Z2891 56),Z6925,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4058 u90 90),(R Z7847 u40 40),(R Z461 u12 12)⟩,⟨Z1370,(R (R Z5069 u84 84) u117 117),Z1370,Z1370⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5767 u127 127),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3203 126),Z7084,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4467 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,(R Z5221 u127 127),Z1638,Z1638⟩,⟨Z2481,(R Z6721 u28 28),Z2481,Z2481⟩,⟨Z3454,(R Z7268 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3725,(R Z7547 u40 40),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R Z4774 u12 12) u76 76),Z976,Z976⟩,⟨Z1879,(R (R Z5408 u90 90) u117 117),Z1879,Z1879⟩,⟨Z2676,(R (R Z6843 u28 28) u40 40),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z327 71),Z3881,(R (R Z7741 u28 28) u98 98),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5646 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2946 57),(R Z6961 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4170 u84 84),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5098 u84 84) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2313,(R Z5831 u127 127),Z2313,Z2313⟩,⟨Z3318,Z7122,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),(R Z4587 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1657,(R Z5267 u127 127),Z1657,Z1657⟩,⟨Z2502,(R Z6743 u40 40),Z2502,Z2502⟩,⟨Z3517,(R Z7338 u40 40),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z7437,(R u1 Z15 1)⟩,⟨(R Z809 u76 76),(R Z4696 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1787 u43 43),(R Z5316 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6773,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,(R Z7611 u98 98),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z4802 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1953,Z5465,Z1953,Z1953⟩,⟨Z2772,(R Z6874 u40 40),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z3990 u12 12) u76 76),(R Z7772 u98 98),(R u71 Z366 71)⟩,⟨Z1222,Z4955,Z1222,Z1222⟩,⟨(R Z2185 u122 122),(R Z5701 u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3046 121),(R Z7012 u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,(R Z4286 u90 90),Z657,Z657⟩,⟨(R u126 Z1542 126),(R Z5167 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2388 126),Z6111,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,(R Z7163 u40 40),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z7480 u40 40),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R Z4738 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R Z5353 u90 90),Z1822,Z1822⟩,⟨Z2640,Z6802,Z2640,Z2640⟩⟩,⟨⟨Z288,Z3827,(R Z7651 u28 28),Z288⟩,⟨Z1113,(R (R (R Z4837 u12 12) u76 76) u127 127),Z1113,Z1113⟩,⟨(R u71 Z2007 71),(R Z5502 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2836,Z6895,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4031 u12 12) u76 76),(R Z7812 u98 98),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5038 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2233 107),Z5736,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3118 u122 122),Z7068,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z695,Z4363,Z695,Z695⟩,⟨Z1585,(R Z5201 u90 90),Z1585,Z1585⟩,⟨(R u107 Z2432 107),(R Z6675 u40 40),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3424,(R Z7217 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R Z7517 u40 40),(R u65 Z63 65)⟩,⟨Z943,(R (R (R Z4758 u12 12) u76 76) u84 84),Z943,Z943⟩,⟨Z1861,(R (R Z5378 u90 90) u117 117),Z1861,Z1861⟩,⟨Z2660,Z6825,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R Z7709 u98 98),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R Z4863 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,Z5615,Z2074,Z2074⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z6933,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4091,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1376,(R (R Z5076 u84 84) u90 90),Z1376,Z1376⟩,⟨(R u107 Z2270 107),(R Z5773 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),Z7096,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4496,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1642,Z5245,Z1642,Z1642⟩,⟨Z2487,Z6727,Z2487,Z2487⟩,⟨Z3469,Z7275,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z157,Z3733,(R Z7578 u28 28),Z157⟩,⟨Z983,(R (R (R Z4780 u12 12) u76 76) u117 117),Z983,Z983⟩,⟨Z1899,(R (R Z5417 u90 90) u127 127),Z1899,Z1899⟩,⟨Z2686,(R Z6847 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z331 71),Z3885,(R (R Z7749 u28 28) u40 40),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5656,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2956 121),(R Z6972 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,(R Z4182 u84 84),Z599,Z599⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5126 u84 84) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2320 u46 46),(R Z5843 u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3323,Z7127,Z3323,Z3323⟩⟩,⟨⟨Z768,(R Z4634 u117 117),Z768,Z768⟩,⟨(R u1 Z1666 1),(R Z5276 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2506,Z6748,Z2506,Z2506⟩,⟨Z3525,Z7367,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R (R Z7448 u28 28) u40 40),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4713 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),(R Z5322 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2613,(R Z6785 u98 98),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3787,Z7616,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R Z4808 u12 12) u76 76),Z1088,Z1088⟩,⟨(R Z1971 u98 98),Z5471,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6883,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4006 u12 12) u76 76),(R Z7787 u40 40),(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4962 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2216 107),Z5709,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3059 121),(R Z7022 u40 40),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4307 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1560,(R Z5173 u84 84),Z1560,Z1560⟩,⟨(R u126 Z2394 126),Z6345,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3384,Z7172,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7494,Z35⟩,⟨Z869,(R (R Z4743 u12 12) u76 76),Z869,Z869⟩,⟨Z1832,(R Z5361 u90 90),Z1832,Z1832⟩,⟨Z2645,Z6807,Z2645,Z2645⟩⟩,⟨⟨Z292,Z3831,(R Z7679 u40 40),Z292⟩,⟨Z1118,(R (R (R Z4845 u12 12) u76 76) u117 117),Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z5590,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6899,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4041 u12 12) u76 76),(R Z7826 u40 40),(R u65 Z431 65)⟩,⟨Z1358,(R (R Z5053 u117 117) u127 127),Z1358,Z1358⟩,⟨(R u107 Z2239 107),(R Z5746 u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3123 u122 122),(R Z7074 u98 98),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z701,Z4422,Z701,Z701⟩,⟨Z1606,Z5210,Z1606,Z1606⟩,⟨(R Z2451 u127 127),Z6713,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3430,(R Z7240 u98 98),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R (R Z7523 u28 28) u98 98),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1865 u98 98),(R Z5392 u90 90),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2664,(R Z6834 u40 40),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z318 71),Z3873,(R Z7723 u40 40),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z4876 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),(R Z5628 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2936 57),Z6939,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4114,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1386,(R (R Z5081 u84 84) u90 90),Z1386,Z1386⟩,⟨(R u107 Z2276 107),(R (R Z5785 u117 117) u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3233 u64 64),(R Z7102 u40 40),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4523,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,(R Z5254 u117 117),Z1649,Z1649⟩,⟨Z2491,Z6733,Z2491,Z2491⟩,⟨Z3491,Z7295,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,Z3739,(R (R Z7589 u28 28) u98 98),Z164⟩,⟨(R Z994 u28 28),(R (R (R Z4786 u12 12) u76 76) u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1920 u117 117),Z5446,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2700,(R Z6856 u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z335 7),(R Z3903 u84 84),(R Z7753 u28 28),(R u7 Z335 7)⟩,⟨Z1187,(R Z4910 u84 84),Z1187,Z1187⟩,⟨(R u121 Z2128 121),Z5664,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),(R Z6984 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4187 u84 84) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1485 93),(R Z5138 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2334,(R (R Z5849 u117 117) u127 127),Z2334,Z2334⟩,⟨Z3335,(R Z7136 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z780 u12 12),Z4644,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1701 65),Z5290,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2524 57),Z6753,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3531,Z7379,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,Z7404,(R u1 Z5 1)⟩,⟨Z799,Z4665,Z799,Z799⟩,⟨Z1714,(R Z5297 u127 127),Z1714,Z1714⟩,⟨(R u121 Z2547 121),(R Z6759 u40 40),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z189 u76 76),Z3756,(R Z7594 u28 28),(R Z189 u76 76)⟩,⟨Z1046,(R (R (R Z4792 u12 12) u76 76) u90 90),Z1046,Z1046⟩,⟨Z1931,Z5454,Z1931,Z1931⟩,⟨Z2731,(R Z6862 u98 98),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R Z7760 u28 28) u40 40),(R u7 Z342 7)⟩,⟨(R u56 Z1197 56),(R Z4921 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2159 u46 46),Z5680,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3018,(R (R Z6996 u28 28) u40 40),Z3018,Z3018⟩⟩,⟨⟨(R u93 Z637 93),(R Z4239 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5149 u84 84),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2346 u125 125),(R (R Z5871 u117 117) u127 127),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3353,(R Z7149 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3616,(R Z7464 u98 98),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R Z4730 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1802 107),(R Z5341 u90 90),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2629,Z6793,Z2629,Z2629⟩⟩,⟨⟨Z268,Z3803,Z7629,Z268⟩,⟨(R Z1102 u30 30),(R (R Z4827 u12 12) u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1977,Z5486,Z1977,Z1977⟩,⟨(R u126 Z2818 126),Z6888,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4012 u12 12) u76 76),(R Z7801 u98 98),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),Z5007,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2222 107),(R Z5716 u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7054,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z685,Z4322,Z685,Z685⟩,⟨(R Z1577 u29 29),(R (R Z5188 u84 84) u117 117),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2411,Z6519,Z2411,Z2411⟩,⟨Z3395,Z7185,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,Z7508,(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4750 u12 12) u76 76) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1844 u40 40),(R Z5368 u90 90),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2651,(R Z6813 u40 40),Z2651,Z2651⟩⟩,⟨⟨Z297,Z3839,(R Z7693 u28 28),Z297⟩,⟨Z1125,(R (R Z4852 u12 12) u76 76),Z1125,Z1125⟩,⟨(R u71 Z2023 71),Z5603,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6920,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z457,(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z7843 u40 40),Z457⟩,⟨(R Z1366 u28 28),(R Z5063 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2254,Z5763,Z2254,Z2254⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7081,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4455 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5217,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6718,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3447,Z7262,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,(R Z7530 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R (R Z4771 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1870 u98 98),(R (R Z5399 u90 90) u117 117),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u56 Z2673 56),(R (R Z6840 u28 28) u98 98),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z324 71),Z3878,(R Z7734 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R Z4884 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),Z5636,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2943 57),Z6955,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4130 u84 84),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1392,(R Z5091 u84 84),Z1392,Z1392⟩,⟨(R Z2294 u76 76),(R Z5822 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3306 126),(R Z7113 u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4575 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1654,Z5263,Z1654,Z1654⟩,⟨Z2499,Z6739,Z2499,Z2499⟩,⟨Z3505,Z7303,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3569,Z7419,(R u1 Z12 1)⟩,⟨(R Z806 u76 76),(R Z4670 u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1736 u50 50),(R (R Z5309 u117 117) u127 127),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2593 114),Z6768,(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨Z194,Z3760,(R (R Z7607 u40 40) u98 98),Z194⟩,⟨(R u93 Z1060 93),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1949 u46 46),(R Z5460 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2743,Z6868,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3984 u12 12) u76 76),(R Z7768 u28 28),(R u71 Z363 71)⟩,⟨(R u56 Z1202 56),(R Z4933 u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2166,Z5691,Z2166,Z2166⟩,⟨(R u57 Z3029 57),Z7003,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z652,(R Z4262 u90 90),Z652,Z652⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5155 u84 84),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2382 126),(R Z6011 u40 40),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,Z7155,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7472,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z4734 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R (R Z5348 u90 90) u117 117),Z1818,Z1818⟩,⟨Z2634,Z6799,Z2634,Z2634⟩⟩,⟨⟨Z284,Z3809,Z7641,Z284⟩,⟨Z1108,(R (R Z4833 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5492,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2830 56),Z6892,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4022 u12 12) u76 76),(R (R Z7808 u40 40) u98 98),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5017 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2226 107),Z5730,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3114,(R Z7060 u98 98),Z3114,Z3114⟩⟩,⟨⟨Z690,(R Z4355 u117 117),Z690,Z690⟩,⟨(R u93 Z1581 93),(R Z5197 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2427 u43 43),(R (R Z6551 u28 28) u40 40),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3417,Z7199,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R Z7514 u98 98),(R u1 Z44 1)⟩,⟨Z938,(R (R (R Z4755 u12 12) u76 76) u84 84),Z938,Z938⟩,⟨Z1852,(R Z5374 u90 90),Z1852,Z1852⟩,⟨Z2657,Z6818,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),Z3860,(R Z7705 u98 98),(R u7 Z306 7)⟩,⟨Z1129,(R (R (R Z4858 u12 12) u76 76) u127 127),Z1129,Z1129⟩,⟨Z2067,Z5610,Z2067,Z2067⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6926,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4076,(R Z7848 u40 40),(R Z462 u12 12)⟩,⟨Z1372,(R Z5071 u84 84),Z1372,Z1372⟩,⟨(R (R Z2266 u12 12) u43 43),Z5769,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R u126 Z3207 126),(R Z7085 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4472,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1639,Z5237,Z1639,Z1639⟩,⟨Z2482,(R Z6723 u98 98),Z2482,Z2482⟩,⟨Z3455,(R Z7269 u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3727,Z7548,(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,(R (R Z4776 u12 12) u76 76),Z977,Z977⟩,⟨Z1893,(R (R Z5411 u90 90) u127 127),Z1893,Z1893⟩,⟨(R u56 Z2683 56),(R Z6844 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z328 71),Z3882,(R (R (R Z7743 u28 28) u40 40) u98 98),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R Z5648 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2947 57),Z6964,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4172 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5119 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2316 u46 46),(R Z5833 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3319,(R Z7123 u40 40),Z3319,Z3319⟩⟩,⟨⟨Z754,Z4623,Z754,Z754⟩,⟨Z1658,Z5269,Z1658,Z1658⟩,⟨Z2503,Z6744,Z2503,Z2503⟩,⟨Z3519,(R Z7348 u40 40),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R (R Z7445 u28 28) u98 98),(R u1 Z16 1)⟩,⟨(R Z810 u76 76),Z4702,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1788,(R Z5317 u90 90),Z1788,Z1788⟩,⟨(R (R u114 (R Z2610 u98 98) 114) u122 122),(R Z6774 u40 40),(R (R u114 (R Z2610 u98 98) 114) u122 122),(R (R u114 (R Z2610 u98 98) 114) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3764,(R Z7613 u40 40),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R Z4803 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1954,Z5466,Z1954,Z1954⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6875 u40 40),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z3998 u12 12) u76 76),(R Z7773 u98 98),(R u71 Z367 71)⟩,⟨(R Z1229 u84 84),Z4958,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z5703 u117 117),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7016,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z663,(R Z4288 u90 90),Z663,Z663⟩,⟨(R u126 Z1546 126),(R (R Z5168 u84 84) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2390 126),Z6127,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3378,(R Z7164 u40 40),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,Z7484,(R u65 Z32 65)⟩,⟨Z859,(R (R Z4739 u12 12) u76 76),Z859,Z859⟩,⟨Z1826,(R Z5355 u90 90),Z1826,Z1826⟩,⟨Z2642,Z6804,Z2642,Z2642⟩⟩,⟨⟨Z289,Z3828,(R Z7660 u98 98),Z289⟩,⟨Z1114,(R (R Z4839 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R Z5504 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2838,(R Z6896 u40 40),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4034 u12 12) u76 76) u117 117),(R Z7818 u40 40),(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),(R Z5047 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2236 107),(R Z5737 u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3119 u122 122),Z7069,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z696,Z4364,Z696,Z696⟩,⟨(R u93 Z1590 93),(R (R Z5204 u90 90) u117 117),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2434 107),(R Z6681 u40 40),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3425,(R Z7219 u98 98),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,Z7518,(R u65 Z64 65)⟩,⟨Z954,(R (R (R Z4760 u12 12) u76 76) u84 84),Z954,Z954⟩,⟨Z1862,(R Z5380 u90 90),Z1862,Z1862⟩,⟨Z2661,(R Z6829 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z315 7),Z3864,(R Z7713 u40 40),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u120 120),(R Z5616 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6934,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4094,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1379,(R (R Z5077 u84 84) u90 90),Z1379,Z1379⟩,⟨(R u107 Z2271 107),(R Z5779 u117 117),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3230,(R Z7097 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z723 7),Z4508,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1643,Z5247,Z1643,Z1643⟩,⟨Z2488,Z6729,Z2488,Z2488⟩,⟨Z3470,(R Z7283 u40 40),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z160,Z3735,Z7581,Z160⟩,⟨Z986,(R (R Z4782 u12 12) u76 76),Z986,Z986⟩,⟨Z1902,Z5435,Z1902,Z1902⟩,⟨(R Z2690 u50 50),Z6849,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u71 Z332 71),Z3886,(R Z7750 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5659 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2957 121),Z6976,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4183 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1475 93),(R Z5128 u84 84),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2323,Z5845,Z2323,Z2323⟩,⟨Z3326,(R Z7130 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z774,(R Z4635 u117 117),Z774,Z774⟩,⟨(R u1 Z1672 1),Z5285,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6749,Z2507,Z2507⟩,⟨Z3527,(R Z7370 u98 98),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,(R Z7449 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z819 1),(R Z4715 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u107 Z1793 107),(R (R Z5323 u90 90) u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2614,Z6786,Z2614,Z2614⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3789,(R Z7623 u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z4809 u12 12) u76 76) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1972 u98 98),(R Z5472 u127 127),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6884,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z386,(R (R Z4007 u12 12) u76 76),(R Z7797 u98 98),Z386⟩,⟨(R (R Z1234 u84 84) u120 120),Z4983,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2217 107),Z5710,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7024,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4308 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1562,(R (R Z5174 u84 84) u117 117),Z1562,Z1562⟩,⟨Z2396,(R Z6409 u28 28),Z2396,Z2396⟩,⟨Z3385,Z7173,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,Z7499,(R u1 Z36 1)⟩,⟨Z875,(R (R Z4744 u12 12) u76 76),Z875,Z875⟩,⟨Z1833,(R (R Z5362 u90 90) u127 127),Z1833,Z1833⟩,⟨Z2646,(R Z6808 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z293,Z3832,(R Z7688 u28 28),Z293⟩,⟨Z1119,(R (R Z4847 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R Z5597 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6900,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z436,(R (R Z4042 u12 12) u76 76),Z7827,Z436⟩,⟨(R Z1362 u28 28),(R (R Z5057 u84 84) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2240 107),(R Z5748 u117 117),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7075,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z702,Z4427,Z702,Z702⟩,⟨Z1614,Z5211,Z1614,Z1614⟩,⟨Z2454,Z6714,Z2454,Z2454⟩,⟨Z3441,(R (R Z7249 u28 28) u98 98),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3677,(R Z7524 u28 28),(R Z87 u98 98)⟩,⟨(R Z966 u84 84),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1866 u98 98),(R (R Z5393 u90 90) u117 117),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2665,Z6835,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),Z3874,(R Z7726 u40 40),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z4878 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u120 120),Z5630,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2938 57),Z6942,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4115,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1388,(R (R Z5083 u84 84) u90 90),Z1388,Z1388⟩,⟨Z2279,(R Z5788 u127 127),Z2279,Z2279⟩,⟨(R Z3234 u64 64),Z7103,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4536,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1650,(R Z5257 u127 127),Z1650,Z1650⟩,⟨Z2493,Z6734,Z2493,Z2493⟩,⟨Z3498,(R Z7297 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3741,(R Z7590 u28 28),(R Z165 u12 12)⟩,⟨(R Z996 u28 28),(R (R (R Z4787 u12 12) u76 76) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1921 u117 117),Z5447,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u114 Z2706 114),(R Z6857 u98 98),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3973 u12 12) u76 76),(R (R Z7754 u28 28) u40 40),(R u7 Z336 7)⟩,⟨(R u56 Z1189 56),(R Z4913 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2136,Z5665,Z2136,Z2136⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6985,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z629,(R Z4191 u90 90),Z629,Z629⟩,⟨(R u93 Z1487 93),(R Z5140 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2336,(R Z5852 u127 127),Z2336,Z2336⟩,⟨Z3337,Z7138,Z3337,Z3337⟩⟩,⟨⟨(R Z783 u12 12),(R Z4646 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5291 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2525 57),(R Z6754 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3534,(R Z7383 u40 40),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R Z7413 u28 28),(R u1 Z6 1)⟩,⟨Z800,Z4666,Z800,Z800⟩,⟨Z1723,(R Z5303 u117 117),Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z6760,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3757,(R Z7595 u28 28),(R Z190 u84 84)⟩,⟨(R Z1049 u29 29),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1943,Z5456,Z1943,Z1943⟩,⟨Z2735,Z6863,Z2735,Z2735⟩⟩,⟨⟨(R Z360 u40 40),(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R Z7761 u28 28) u40 40),(R Z360 u40 40)⟩,⟨(R u56 Z1198 56),Z4922,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2160,(R Z5683 u117 117),Z2160,Z2160⟩,⟨(R u57 Z3019 57),(R Z6997 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4247,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5150 u84 84),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2347 u125 125),Z5977,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3355,(R Z7150 u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3617,(R Z7465 u98 98),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z4731 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1805 107),(R Z5342 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2630,Z6794,Z2630,Z2630⟩⟩,⟨⟨Z269,Z3805,Z7632,Z269⟩,⟨Z1103,(R (R Z4828 u12 12) u76 76),Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R Z5487 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z6889,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4018 u12 12) u76 76),(R Z7802 u98 98),(R u1 Z401 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5008 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2223 107),Z5725,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7055,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z686,Z4329,Z686,Z686⟩,⟨Z1578,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1578,Z1578⟩,⟨Z2415,Z6525,Z2415,Z2415⟩,⟨Z3412,Z7193,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,Z7510,(R u1 Z41 1)⟩,⟨Z924,(R (R (R Z4751 u12 12) u76 76) u84 84),Z924,Z924⟩,⟨Z1849,(R (R Z5369 u90 90) u117 117),Z1849,Z1849⟩,⟨Z2652,Z6814,Z2652,Z2652⟩⟩,⟨⟨Z298,Z3854,(R Z7695 u28 28),Z298⟩,⟨Z1126,(R (R Z4854 u12 12) u76 76),Z1126,Z1126⟩,⟨Z2057,(R Z5604 u117 117),Z2057,Z2057⟩,⟨(R u56 Z2882 56),(R Z6922 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z459,(R Z4052 u84 84),(R Z7844 u40 40),Z459⟩,⟨Z1368,(R Z5065 u84 84),Z1368,Z1368⟩,⟨Z2256,(R Z5764 u117 117),Z2256,Z2256⟩,⟨(R u126 Z3201 126),Z7082,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4462,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1633,(R Z5218 u117 117),Z1633,Z1633⟩,⟨(R (R Z2479 u40 40) u64 64),Z6719,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3451,(R Z7265 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,(R Z7539 u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R (R Z4772 u12 12) u76 76),Z973,Z973⟩,⟨Z1871,(R Z5401 u90 90),Z1871,Z1871⟩,⟨Z2674,(R Z6841 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z325 71),Z3879,(R Z7739 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),(R Z5637 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2944 57),Z6957,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4131 u84 84),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1393,(R Z5094 u84 84),Z1393,Z1393⟩,⟨Z2295,(R Z5828 u117 117),Z2295,Z2295⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7118 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4582,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1655,(R Z5264 u117 117),Z1655,Z1655⟩,⟨Z2500,(R Z6740 u98 98),Z2500,Z2500⟩,⟨Z3506,Z7309,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,Z7427,(R u1 Z13 1)⟩,⟨(R Z807 u76 76),(R Z4671 u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1765,(R Z5312 u127 127),Z1765,Z1765⟩,⟨(R u114 Z2599 114),(R Z6769 u28 28),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3761,(R Z7608 u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z4800 u12 12) u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5462,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2744,(R Z6869 u40 40),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7769 u98 98),(R u71 Z364 71)⟩,⟨Z1203,(R Z4937 u90 90),Z1203,Z1203⟩,⟨Z2175,(R Z5692 u127 127),Z2175,Z2175⟩,⟨(R u57 Z3031 57),(R Z7009 u98 98),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z653,(R Z4263 u90 90),Z653,Z653⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5156 u84 84) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 Z2384 126),Z6029,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,Z7156,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7474 u40 40),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,(R (R Z5351 u90 90) u127 127),Z1820,Z1820⟩,⟨Z2635,Z6800,Z2635,Z2635⟩⟩,⟨⟨Z286,Z3823,(R (R Z7647 u28 28) u40 40),Z286⟩,⟨Z1109,(R (R (R Z4834 u12 12) u76 76) u117 117),Z1109,Z1109⟩,⟨(R u7 Z1996 7),(R Z5493 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2833 56),(R Z6893 u98 98),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4023 u12 12) u76 76),(R (R Z7809 u40 40) u98 98),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5032 u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2230 107),Z5733,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3115,Z7061,Z3115,Z3115⟩⟩,⟨⟨Z692,Z4361,Z692,Z692⟩,⟨(R u93 Z1582 93),(R Z5198 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2428 107),(R (R Z6611 u40 40) u98 98),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3420,Z7202,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,Z7515,(R u1 Z45 1)⟩,⟨Z940,(R (R (R Z4756 u12 12) u76 76) u84 84),Z940,Z940⟩,⟨Z1853,(R Z5375 u90 90),Z1853,Z1853⟩,⟨Z2658,(R Z6819 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z310 7),Z3861,(R (R Z7707 u40 40) u98 98),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R (R Z4860 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,Z5612,Z2069,Z2069⟩,⟨(R (R u56 Z2900 56) u64 64),Z6928,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z473,Z4079,Z7850,Z473⟩,⟨Z1373,(R (R Z5072 u84 84) u127 127),Z1373,Z1373⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z5770 u117 117),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R u126 Z3208 126),Z7089,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4473,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,Z5239,Z1640,Z1640⟩,⟨Z2484,Z6724,Z2484,Z2484⟩,⟨Z3456,(R Z7273 u40 40),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3729,Z7566,(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,(R (R Z4777 u12 12) u76 76),Z980,Z980⟩,⟨Z1894,(R (R Z5413 u90 90) u117 117),Z1894,Z1894⟩,⟨(R u56 Z2684 56),(R Z6845 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z329 71),Z3883,(R (R Z7744 u28 28) u98 98),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R Z4896 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R (R Z5649 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2948 57),Z6965,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4175 u84 84) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5120 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2318 u46 46),(R (R Z5834 u117 117) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3321,Z7124,Z3321,Z3321⟩⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨Z1659,Z5270,Z1659,Z1659⟩,⟨Z2504,Z6745,Z2504,Z2504⟩,⟨Z3521,(R (R Z7357 u28 28) u40 40),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,(R Z7446 u28 28),(R u1 Z17 1)⟩,⟨Z811,Z4704,Z811,Z811⟩,⟨(R Z1789 u43 43),(R Z5319 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R u114 (R Z2611 u98 98) 114) u122 122),Z6782,(R (R u114 (R Z2611 u98 98) 114) u122 122),(R (R u114 (R Z2611 u98 98) 114) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3784,Z7614,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1080,(R (R Z4805 u12 12) u76 76),Z1080,Z1080⟩,⟨Z1965,Z5468,Z1965,Z1965⟩,⟨(R u62 Z2780 62),(R Z6876 u40 40),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3999 u12 12) u76 76),(R Z7777 u40 40),(R u71 Z368 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4959,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R Z5704 u117 117) u127 127),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R u121 Z3048 121),(R Z7017 u40 40),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4299 u90 90) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,(R Z5170 u84 84),Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R Z6131 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3380,Z7168,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,Z7490,(R u65 Z33 65)⟩,⟨Z864,(R (R Z4740 u12 12) u76 76),Z864,Z864⟩,⟨Z1827,(R Z5356 u90 90),Z1827,Z1827⟩,⟨Z2643,Z6805,Z2643,Z2643⟩⟩,⟨⟨Z290,Z3829,(R Z7663 u98 98),Z290⟩,⟨Z1115,(R (R Z4842 u12 12) u76 76),Z1115,Z1115⟩,⟨(R u71 Z2012 71),(R (R Z5505 u117 117) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2840,Z6897,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7823 u40 40),(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5050 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2237 107),(R Z5743 u117 117),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3120 u122 122),Z7070,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z699,(R Z4366 u127 127),Z699,Z699⟩,⟨(R u93 Z1591 93),(R Z5206 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2438 107),(R Z6683 u40 40),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3427,Z7220,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,Z7520,(R u65 Z66 65)⟩,⟨Z958,(R (R (R Z4761 u12 12) u76 76) u84 84),Z958,Z958⟩,⟨Z1863,(R (R Z5381 u90 90) u127 127),Z1863,Z1863⟩,⟨Z2662,Z6832,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z316 7),Z3866,Z7714,(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R Z4866 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,Z5625,Z2078,Z2078⟩,⟨(R u57 Z2933 57),(R Z6936 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4104,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1381,(R (R Z5078 u84 84) u90 90),Z1381,Z1381⟩,⟨(R u107 Z2273 107),(R Z5782 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3231,(R Z7099 u98 98),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z725 7),(R Z4510 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1644,Z5250,Z1644,Z1644⟩,⟨Z2489,Z6731,Z2489,Z2489⟩,⟨Z3471,Z7293,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3737,Z7586,(R Z162 u12 12)⟩,⟨Z989,(R (R (R Z4783 u12 12) u76 76) u127 127),Z989,Z989⟩,⟨Z1908,Z5443,Z1908,Z1908⟩,⟨(R u114 Z2694 114),Z6852,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3895 u12 12) u76 76),(R Z7751 u28 28),(R u71 Z333 71)⟩,⟨Z1177,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1177,Z1177⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5661,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2961 121),Z6978,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,(R Z4184 u84 84),Z621,Z621⟩,⟨(R u93 Z1476 93),(R Z5133 u84 84),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2326,(R Z5846 u127 127),Z2326,Z2326⟩,⟨Z3328,(R (R Z7132 u28 28) u40 40),Z3328,Z3328⟩⟩,⟨⟨Z778,Z4641,Z778,Z778⟩,⟨(R u65 Z1698 65),Z5287,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6750,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,(R (R Z7372 u40 40) u98 98),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7454,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4716 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1796 107),(R Z5325 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2619,(R Z6788 u40 40),Z2619,Z2619⟩⟩,⟨⟨Z247,Z3793,(R Z7625 u40 40),Z247⟩,⟨(R Z1098 u30 30),(R (R Z4811 u12 12) u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1973 u98 98),Z5481,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u62 Z2792 62),Z6885,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z387,(R (R Z4009 u12 12) u76 76),(R (R Z7798 u40 40) u98 98),Z387⟩,⟨Z1235,(R Z4987 u117 117),Z1235,Z1235⟩,⟨(R u107 Z2219 107),Z5712,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3071,Z7026,Z3071,Z3071⟩⟩,⟨⟨Z679,(R (R Z4310 u90 90) u127 127),Z679,Z679⟩,⟨Z1563,(R (R Z5177 u84 84) u127 127),Z1563,Z1563⟩,⟨Z2401,(R Z6411 u28 28),Z2401,Z2401⟩,⟨Z3386,Z7179,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,Z7500,(R u1 Z37 1)⟩,⟨(R Z887 u50 50),(R (R Z4746 u12 12) u76 76),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1834,(R Z5363 u90 90),Z1834,Z1834⟩,⟨Z2647,(R Z6810 u98 98),Z2647,Z2647⟩⟩,⟨⟨Z294,Z3833,(R (R Z7689 u28 28) u98 98),Z294⟩,⟨Z1121,(R (R (R Z4848 u12 12) u76 76) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z5598,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6909 u98 98),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z440,(R (R Z4043 u12 12) u76 76),Z7828,Z440⟩,⟨(R Z1363 u28 28),(R Z5058 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2241 107),(R (R Z5749 u117 117) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7077 u40 40),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z703,Z4437,Z703,Z703⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5212,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2461,Z6715,Z2461,Z2461⟩,⟨Z3443,(R (R Z7252 u28 28) u40 40),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R (R Z7526 u28 28) u40 40),Z88⟩,⟨(R Z967 u84 84),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1867 u98 98),(R Z5395 u90 90),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2666,Z6837,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z320 71),Z3875,Z7727,(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u120 120),(R Z5631 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2939 57),Z6945,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R Z4119 u127 127),Z493,Z493⟩,⟨Z1389,(R (R Z5086 u84 84) u90 90),Z1389,Z1389⟩,⟨Z2280,Z5818,Z2280,Z2280⟩,⟨(R Z3235 u64 64),Z7105,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4539 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1651,Z5258,Z1651,Z1651⟩,⟨Z2495,Z6735,Z2495,Z2495⟩,⟨Z3500,(R Z7299 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3750,(R Z7591 u28 28),(R Z166 u12 12)⟩,⟨Z1023,(R (R (R Z4788 u12 12) u76 76) u90 90),Z1023,Z1023⟩,⟨(R Z1922 u117 117),(R Z5450 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6858 u40 40) u98 98),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3974 u12 12) u76 76),(R Z7755 u28 28),(R u7 Z337 7)⟩,⟨(R u56 Z1191 56),(R Z4916 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2145,Z5667,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6988,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u93 Z631 93),Z4201,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1490 93),(R Z5141 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2342 u125 125),(R Z5864 u117 117),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3341,(R Z7145 u98 98),Z3341,Z3341⟩⟩,⟨⟨Z787,(R Z4647 u127 127),Z787,Z787⟩,⟨(R u65 Z1704 65),Z5293,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6756 u98 98),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3546,(R Z7390 u40 40),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R Z7415 u98 98),(R u1 Z7 1)⟩,⟨Z804,Z4667,Z804,Z804⟩,⟨Z1734,(R Z5306 u127 127),Z1734,Z1734⟩,⟨(R u114 Z2587 114),Z6761,(R u114 Z2587 114),(R u114 Z2587 114)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3758,(R Z7596 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1051 93),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5457,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z2740,(R Z6864 u40 40),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7764 u28 28),(R u71 Z361 71)⟩,⟨(R u56 Z1200 56),Z4926,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2161 u46 46),Z5685,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3020 57),(R Z6999 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u93 Z644 93),Z4248,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5152 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2377 126),Z6001,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3357,(R Z7153 u40 40),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3618,(R Z7469 u40 40),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z4732 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1808 107),(R Z5344 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2632,Z6795,Z2632,Z2632⟩⟩,⟨⟨Z270,Z3806,Z7636,Z270⟩,⟨Z1105,(R (R Z4830 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5489,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2826 56),Z6890,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4019 u12 12) u76 76),(R (R Z7803 u40 40) u98 98),(R u1 Z402 1)⟩,⟨(R u121 Z1276 121),(R Z5011 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2224 107),Z5727,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3102,Z7056,Z3102,Z3102⟩⟩,⟨⟨Z687,Z4350,Z687,Z687⟩,⟨(R Z1579 u29 29),(R Z5193 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2417,Z6529,Z2417,Z2417⟩,⟨Z3413,(R Z7194 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R Z7512 u28 28),(R u1 Z42 1)⟩,⟨Z926,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z926,Z926⟩,⟨Z1850,(R Z5371 u90 90),Z1850,Z1850⟩,⟨Z2655,Z6816,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z3858,(R Z7696 u28 28),(R u7 Z304 7)⟩,⟨Z1127,(R (R (R Z4855 u12 12) u76 76) u117 117),Z1127,Z1127⟩,⟨Z2058,(R Z5607 u127 127),Z2058,Z2058⟩,⟨(R u56 Z2885 56),(R Z6924 u98 98),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z460,Z4056,(R Z7845 u40 40),Z460⟩,⟨Z1369,(R Z5068 u84 84),Z1369,Z1369⟩,⟨Z2259,Z5766,Z2259,Z2259⟩,⟨(R u126 Z3202 126),Z7083,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4466 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,Z5220,Z1637,Z1637⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6720,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3452,(R (R Z7267 u40 40) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3715,(R (R Z7541 u40 40) u98 98),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,(R (R Z4773 u12 12) u76 76),Z974,Z974⟩,⟨Z1874,(R (R Z5402 u90 90) u127 127),Z1874,Z1874⟩,⟨Z2675,(R Z6842 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z326 71),Z3880,(R Z7740 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R Z4887 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),(R Z5643 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2945 57),Z6960,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4138 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1427,(R Z5097 u84 84),Z1427,Z1427⟩,⟨Z2310,Z5830,Z2310,Z2310⟩,⟨Z3317,Z7121,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),Z4583,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1656,Z5266,Z1656,Z1656⟩,⟨Z2501,Z6741,Z2501,Z2501⟩,⟨Z3512,(R Z7322 u28 28),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,(R Z7436 u98 98),(R u1 Z14 1)⟩,⟨Z808,(R Z4672 u127 127),Z808,Z808⟩,⟨Z1771,(R Z5315 u90 90),Z1771,Z1771⟩,⟨(R (R u114 (R Z2607 u98 98) 114) u122 122),Z6772,(R (R u114 (R Z2607 u98 98) 114) u122 122),(R (R u114 (R Z2607 u98 98) 114) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3762,(R Z7609 u98 98),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R Z4801 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1952,(R Z5463 u127 127),Z1952,Z1952⟩,⟨Z2745,Z6870,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z3988 u12 12) u76 76) u90 90),(R (R Z7771 u40 40) u98 98),(R u71 Z365 71)⟩,⟨Z1210,(R Z4942 u90 90),Z1210,Z1210⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z5698 u117 117),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R u57 Z3033 57),(R (R Z7011 u40 40) u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z654,(R Z4283 u90 90),Z654,Z654⟩,⟨(R u126 Z1541 126),(R Z5165 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2386 126),Z6031,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,(R Z7158 u40 40),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R Z7479 u40 40),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R (R Z4736 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,(R Z5352 u90 90),Z1821,Z1821⟩,⟨Z2637,(R Z6801 u40 40),Z2637,Z2637⟩⟩,⟨⟨Z287,Z3826,(R Z7650 u28 28),Z287⟩,⟨Z1112,(R (R Z4836 u12 12) u76 76),Z1112,Z1112⟩,⟨(R u7 Z1997 7),(R Z5499 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2834 56),Z6894,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4030 u12 12) u76 76),(R (R Z7810 u40 40) u98 98),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5034,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2232 107),(R Z5734 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3117,Z7064,Z3117,Z3117⟩⟩,⟨⟨Z693,Z4362,Z693,Z693⟩,⟨Z1584,(R Z5200 u90 90),Z1584,Z1584⟩,⟨Z2429,(R Z6673 u40 40),Z2429,Z2429⟩,⟨Z3422,Z7204,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,Z7516,(R u65 Z62 65)⟩,⟨Z942,(R (R (R Z4757 u12 12) u76 76) u84 84),Z942,Z942⟩,⟨Z1854,(R Z5377 u90 90),Z1854,Z1854⟩,⟨Z2659,Z6822,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z312 7),Z3862,(R Z7708 u98 98),(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),(R (R Z4861 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,(R Z5613 u117 117),Z2071,Z2071⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6932,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨Z484,Z4082,Z484,Z484⟩,⟨Z1375,(R (R Z5073 u84 84) u90 90),Z1375,Z1375⟩,⟨(R u107 Z2269 107),Z5772,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3209 126),(R Z7090 u40 40),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4494,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1641,(R Z5243 u117 117),Z1641,Z1641⟩,⟨Z2485,(R Z6726 u40 40),Z2485,Z2485⟩,⟨Z3458,Z7274,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3732,(R Z7568 u28 28),Z141⟩,⟨Z982,(R (R Z4779 u12 12) u76 76),Z982,Z982⟩,⟨Z1898,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1898,Z1898⟩,⟨(R u56 Z2685 56),(R Z6846 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z330 71),Z3884,(R (R Z7746 u28 28) u98 98),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z5653,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),Z6969,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4176 u84 84) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5125 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2319 u46 46),(R Z5837 u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3322,Z7126,Z3322,Z3322⟩⟩,⟨⟨Z761,(R Z4633 u117 117),Z761,Z761⟩,⟨(R u1 Z1663 1),(R Z5273 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2505,Z6746,Z2505,Z2505⟩,⟨Z3524,(R Z7358 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R Z7447 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4708 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),(R Z5320 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R u114 (R Z2612 u98 98) 114) u122 122),(R Z6783 u28 28),(R (R u114 (R Z2612 u98 98) 114) u122 122),(R (R u114 (R Z2612 u98 98) 114) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3786,Z7615,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z4806 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1966,(R Z5469 u117 117),Z1966,Z1966⟩,⟨(R u62 Z2781 62),(R Z6877 u40 40),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4002 u12 12) u76 76),Z7778,(R u71 Z369 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4961,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z5707 u127 127),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7018,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4306 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1558,(R (R Z5171 u84 84) u127 127),Z1558,Z1558⟩,⟨(R u126 Z2393 126),Z6163,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3382,Z7169,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z7491 u28 28),(R u65 Z34 65)⟩,⟨Z866,(R (R Z4741 u12 12) u76 76),Z866,Z866⟩,⟨Z1828,(R (R Z5359 u90 90) u117 117),Z1828,Z1828⟩,⟨Z2644,Z6806,Z2644,Z2644⟩⟩,⟨⟨Z291,Z3830,(R Z7668 u40 40),Z291⟩,⟨Z1116,(R (R Z4844 u12 12) u76 76),Z1116,Z1116⟩,⟨(R u71 Z2013 71),(R Z5508 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2842,Z6898,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7825 u40 40),(R u65 Z430 65)⟩,⟨Z1341,(R Z5052 u117 117),Z1341,Z1341⟩,⟨(R u107 Z2238 107),Z5745,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3121 u122 122),(R Z7072 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z700,(R Z4367 u127 127),Z700,Z700⟩,⟨(R Z1604 u127 127),(R (R Z5207 u90 90) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2440 107),Z6711,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3428,(R Z7238 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,Z7521,(R u65 Z67 65)⟩,⟨Z961,(R (R (R Z4763 u12 12) u76 76) u84 84),Z961,Z961⟩,⟨Z1864,(R Z5390 u90 90),Z1864,Z1864⟩,⟨Z2663,Z6833,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z317 7),Z3868,Z7715,(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u120 120),Z5627,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2935 57),(R Z6938 u98 98),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4107 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1384,(R (R Z5080 u84 84) u90 90),Z1384,Z1384⟩,⟨(R u107 Z2274 107),(R Z5784 u117 117),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3232 u64 64),Z7100,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4511 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1646,Z5251,Z1646,Z1646⟩,⟨Z2490,Z6732,Z2490,Z2490⟩,⟨Z3472,Z7294,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3738,(R Z7588 u28 28),(R Z163 u12 12)⟩,⟨(R Z992 u28 28),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1919,Z5444,Z1919,Z1919⟩,⟨(R u114 Z2695 114),Z6855,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z334,Z3898,(R Z7752 u28 28),Z334⟩,⟨Z1182,(R Z4906 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z5662 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z6980,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4186 u84 84) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1481 93),(R (R Z5134 u84 84) u117 117),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2332,(R Z5848 u117 117),Z2332,Z2332⟩,⟨Z3333,(R Z7135 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z779 u12 12),Z4643,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1700 65),(R Z5288 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),Z6751,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3530,(R Z7378 u40 40),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R Z7461 u98 98),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R Z4717 u117 117) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1797,(R (R Z5326 u90 90) u127 127),Z1797,Z1797⟩,⟨Z2620,Z6789,Z2620,Z2620⟩⟩,⟨⟨Z263,Z3795,(R Z7626 u40 40),Z263⟩,⟨(R Z1100 u30 30),(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1975 u98 98),Z5483,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6886,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4010 u12 12) u76 76),(R Z7799 u98 98),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z4991,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2220 107),(R Z5713 u117 117),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z3092 u64 64),(R Z7045 u98 98),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z680,(R (R Z4311 u90 90) u127 127),Z680,Z680⟩,⟨Z1571,(R (R Z5183 u84 84) u117 117),Z1571,Z1571⟩,⟨Z2404,(R Z6495 u28 28),Z2404,Z2404⟩,⟨Z3388,(R Z7180 u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,Z7501,(R u1 Z38 1)⟩,⟨(R u114 Z897 114),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1838,(R Z5365 u90 90),Z1838,Z1838⟩,⟨Z2648,Z6811,Z2648,Z2648⟩⟩,⟨⟨Z295,Z3835,(R Z7690 u28 28),Z295⟩,⟨Z1123,(R (R Z4849 u12 12) u76 76),Z1123,Z1123⟩,⟨(R u71 Z2021 71),Z5600,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6918,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z446,(R (R Z4044 u12 12) u76 76),(R Z7834 u40 40),Z446⟩,⟨(R Z1364 u28 28),(R Z5061 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,(R Z5752 u127 127),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7078,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z704,Z4450,Z704,Z704⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5214,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6716,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3445,(R Z7255 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R Z7527 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R (R (R Z4768 u12 12) u76 76) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1868 u98 98),(R (R Z5396 u90 90) u127 127),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u56 Z2671 56),Z6838,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z321 71),Z3876,Z7729,(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z4881 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z5633,Z2083,Z2083⟩,⟨(R u57 Z2940 57),Z6948,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4122 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1390,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1390,Z1390⟩,⟨Z2282,(R Z5819 u117 117),Z2282,Z2282⟩,⟨(R u126 Z3302 126),Z7107,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4551 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,Z5260,Z1652,Z1652⟩,⟨Z2497,Z6737,Z2497,Z2497⟩,⟨Z3501,Z7300,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z180,Z3752,(R (R Z7592 u28 28) u40 40),Z180⟩,⟨Z1030,(R (R (R Z4789 u12 12) u76 76) u90 90),Z1030,Z1030⟩,⟨(R Z1923 u117 117),Z5452,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2722,(R Z6859 u98 98),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z3975 u12 12) u76 76),(R Z7757 u28 28),(R u7 Z339 7)⟩,⟨Z1193,(R (R Z4917 u84 84) u117 117),Z1193,Z1193⟩,⟨Z2151,(R Z5668 u117 117),Z2151,Z2151⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6990,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z632,Z4202,Z632,Z632⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5144 u84 84) u117 117),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2344 u125 125),(R (R Z5865 u117 117) u127 127),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3351,(R (R Z7147 u40 40) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z788,Z4656,Z788,Z788⟩,⟨(R Z1706 u98 98),(R Z5294 u117 117),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6757,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3547,(R Z7391 u40 40),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41225 ok41225)
